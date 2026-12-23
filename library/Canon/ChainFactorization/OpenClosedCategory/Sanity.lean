/-
Tests for the cellular category of open–closed surfaces.
-/
import Canon.ChainFactorization.ChangeOfBranes
import Canon.ChainFactorization.OpenCategory
import Canon.ChainFactorization.OpenClosedCategory
import Canon.ChainFactorization.OpenClosedMonoidal
import Canon.ChainFactorization.CalabiYau.Extended.Sanity
import Canon.ChainFactorization.CellularChains.Sanity
import Canon.ChainFactorization.SurfaceCells.Sanity
import Canon.ChainFactorization.SurfaceCells.Witnesses.CellularChains
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.CutGraft
import Canon.Lemmas.ChainFactorization.Cellular.CappedTriangle
import Canon.Lemmas.ChainFactorization.Cellular.TriangleBranes
import Canon.Lemmas.ChainFactorization.CellularUnion.Coherence
import Canon.Lemmas.ChainFactorization.ConstantTheory.PointCount
import Canon.Lemmas.ChainFactorization.OpenPresentation.GenerationMoves
import Canon.Lemmas.ChainFactorization.OpenPresentation.GeneratorValues
import Canon.Lemmas.ChainFactorization.TheoryCalabiYau.Zigzag

/-!
# Tests for `OC^d_Λ` in the cellular model

* the complexes `D^d(α, β)` consist of the cellular chains of the space of surfaces made of discs and
  annuli, with coefficients in the powers of the determinant line of their cohomology;
* in the complexes `D^d(α, β)` a surface is zero exactly if a symmetry reverses its orientation and
  has a well-defined coefficient otherwise; the surfaces of degree `m` span the chains of that
  degree;
* over `m` branes there are `m ^ (2 O)` objects with `C` closed and `O` open boundaries, their union
  is strictly associative and depends on the order;
* without branes nothing runs from the empty boundary to a circle, which can be capped though;
* the identity of one closed boundary is the thin annulus, that of one open boundary the thin
  strip, and that of the empty boundary is not zero;
* composition glues: an annulus with one open boundary followed by a cap is the disc, a merging
  disc followed by a disc with one incoming boundary is the pairing, the copairing followed by
  the pairing is the annulus with two free boundaries;
* the square has degree `1 + d`, is cyclically symmetric up to sign and its boundary is the sum of
  its two nodal cells with opposite signs, not zero over `ℚ`;
* pairing, copairing and cap have degrees `d`, `-d` and `d`;
* the differential is not zero: the annulus with two open boundaries on two branes has a nonzero
  boundary, and the triangle has none;
* disjoint union adds boundaries with their branes and keeps the open and the closed subcategory;
  the complexes of the open one are those of the whole;
* the two nodal cells of the square are homologous cycles and no boundaries, for `d = 0`;
* the identities are not zero for `d = 0`, nor those of a circle and an interval for `d = 1`, and
  the turning circle is a cycle of degree one;
* the annuli between two circles have the homology of a circle, with its product;
* without branes a circle bounds a disc of degree `d` and, for `d ≥ 2`, nothing of higher degree, and
  nothing runs from the empty boundary to a circle;
* a disc with two outgoing and a disc with two incoming intervals, glued along one, are the strip;
* a map of sets of branes gives a functor, which applies it to the branes of the surfaces.
-/

noncomputable section

namespace ChainFactorization.OpenClosedTests

open CategoryTheory CellularChainsTests DGSymmetricMonoidalCategory
open CellList (boundaryChain)

section Complexes

variable {L : Type*} {d : ℤ} {α β : OpenClosedBoundary L}

/-- The sign of a change of orientation is `1` or `-1`. -/
theorem exists_unit {l l' : CellList α β} {c : ℤ} (hl : l.IsSurface) (h : CellRelation d l c l') :
    ∃ b : ℤˣ, c = b := by
  obtain ⟨_, rfl, -⟩ | ⟨_, _, _, _, -, -, rfl⟩ | ⟨_, _, _, _, -, -, rfl⟩ |
    ⟨_, _, _, _, -, -, rfl⟩ := (SurfaceCellsSanity.relation_iff_of_isSurface hl).1 h
  exacts [⟨1, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩]

/-- A function that changes with the orientation by its sign extends linearly to the chains. -/
theorem extendToChains_chainClass {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    {f : CellList α β → M} (hf : ∀ {l l' : CellList α β} {c : ℤ}, l.IsSurface → l'.IsSurface →
      CellRelation d l c l' → f l = (c : K) • f l') {l : CellList α β} (hl : l.IsSurface) :
    extendToChains K d f (chainClass K d l) = f l := by
  have h (m : ℤ) : reorientations K d α β m ≤
      LinearMap.ker (Finsupp.linearCombination K fun l : SurfaceCell d α β m => f l.1) := by
    rw [reorientations, Submodule.span_le]
    rintro _ ⟨x, y, c, h, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, one_smul, one_smul, sub_eq_zero]
    exact hf x.2.1 y.2.1 h
  rw [extendToChains, dif_pos h, chainClass, cellClass_eq_mk ⟨l, hl, rfl⟩, DirectSum.toModule_lof]
  refine (Submodule.liftQ_apply _ _ _).trans ?_
  rw [Finsupp.linearCombination_single, one_smul]

/-- Two presentations of one surface, the sign comparing their orientations. -/
inductive SameSurface (d : ℤ) (x : {l : CellList α β // l.IsSurface}) :
    ℤˣ → {l : CellList α β // l.IsSurface} → Prop
  | refl : SameSurface d x 1 x
  | step {y z a b} : SameSurface d x a y → CellRelation d y.1 (b : ℤˣ) z.1 →
      SameSurface d x (a * b) z
  | back {y z a b} : SameSurface d x a y → CellRelation d z.1 (b : ℤˣ) y.1 →
      SameSurface d x (a * b) z

theorem SameSurface.trans {x y z : {l : CellList α β // l.IsSurface}} {a b : ℤˣ}
    (h : SameSurface d x a y) (h' : SameSurface d y b z) : SameSurface d x (a * b) z := by
  induction h' with
  | refl => rwa [mul_one]
  | step _ hr ih => exact mul_assoc a _ _ ▸ ih.step hr
  | back _ hr ih => exact mul_assoc a _ _ ▸ ih.back hr

theorem SameSurface.symm {x y : {l : CellList α β // l.IsSurface}} {a : ℤˣ}
    (h : SameSurface d x a y) : SameSurface d y a x := by
  induction h with
  | refl => exact .refl
  | @step y z a b _ hr ih =>
    have := (SameSurface.refl.back hr).trans ih
    rwa [one_mul, mul_comm] at this
  | @back y z a b _ hr ih =>
    have := (SameSurface.refl.step hr).trans ih
    rwa [one_mul, mul_comm] at this

variable (K : Type*) [Field K]

theorem SameSurface.chainClass_eq {x y : {l : CellList α β // l.IsSurface}} {a : ℤˣ}
    (h : SameSurface d x a y) : chainClass K d x.1 = ((a : ℤ) : K) • chainClass K d y.1 := by
  have step {y z : {l : CellList α β // l.IsSurface}} {b : ℤˣ}
      (hr : CellRelation d y.1 b z.1) :
      chainClass K d y.1 = ((b : ℤ) : K) • chainClass K d z.1 :=
    chainClass_eq_smul y.2.toIsNodal (hr.degree_eq b.ne_zero) hr
  induction h with
  | refl => rw [Units.val_one, Int.cast_one, chains_one_smul]
  | step _ hr ih => rw [ih, step hr, chains_smul_smul, ← Int.cast_mul, ← Units.val_mul]
  | @back y z a b _ hr ih =>
    rw [ih, Units.val_mul, Int.cast_mul, ← chains_smul_smul, step hr,
      chains_smul_smul _ _ (chainClass K d y.1), ← Int.cast_mul, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, Int.cast_one, chains_one_smul]

variable [CharZero K]

/-- A surface without a symmetry that reverses its orientation is a basis element of the complex:
its coefficient in a chain is well defined. -/
theorem exists_coefficient {x : {l : CellList α β // l.IsSurface}} (hx : ¬ SameSurface d x (-1) x) :
    ∃ F : (CellChains K d L).obj (α, β) →ₗ[K] K, ∀ y : {l : CellList α β // l.IsSurface},
      (∀ a, SameSurface d x a y → F (chainClass K d y.1) = ((a : ℤ) : K)) ∧
        ((¬ ∃ a, SameSurface d x a y) → F (chainClass K d y.1) = 0) := by
  classical
  have key {y : {l : CellList α β // l.IsSurface}} {a b : ℤˣ} (ha : SameSurface d x a y)
      (hb : SameSurface d x b y) : a = b := by
    by_contra hab
    have := ha.trans hb.symm
    rw [Int.units_ne_iff_eq_neg.1 hab, neg_mul, Int.units_mul_self] at this
    exact hx this
  let f (l : CellList α β) : K := if h : ∃ (hl : l.IsSurface) (a : ℤˣ), SameSurface d x a ⟨l, hl⟩
    then ((h.choose_spec.choose : ℤ) : K) else 0
  have hf {l : CellList α β} (hl : l.IsSurface) {a : ℤˣ} (h : SameSurface d x a ⟨l, hl⟩) :
      f l = ((a : ℤ) : K) := by
    have h' : ∃ (hl : l.IsSurface) (a : ℤˣ), SameSurface d x a ⟨l, hl⟩ := ⟨hl, a, h⟩
    rw [show f l = _ from dif_pos h', key h'.choose_spec.choose_spec h]
  have h0 {l : CellList α β} (hl : l.IsSurface) (h : ¬ ∃ a : ℤˣ, SameSurface d x a ⟨l, hl⟩) :
      f l = 0 := dif_neg fun ⟨_, h'⟩ => h h'
  have hF {l : CellList α β} (hl : l.IsSurface) : extendToChains K d f (chainClass K d l) = f l :=
    extendToChains_chainClass (fun {l l' c} hl hl' hr => by
      obtain ⟨b, rfl⟩ := exists_unit hl hr
      by_cases h : ∃ a : ℤˣ, SameSurface d x a ⟨l, hl⟩
      · obtain ⟨a, ha⟩ := h
        rw [hf hl ha, hf hl' (ha.step hr), smul_eq_mul, ← Int.cast_mul, ← Units.val_mul,
          mul_left_comm, Int.units_mul_self, mul_one]
      · rw [h0 hl h, h0 hl' fun ⟨a, h'⟩ => h ⟨_, h'.back hr⟩, smul_zero]) hl
  exact ⟨extendToChains K d f, fun y => ⟨fun a ha => (hF y.2).trans (hf y.2 ha),
    fun h => (hF y.2).trans (h0 y.2 h)⟩⟩

/-- A surface is zero in the complex exactly if one of its symmetries reverses its orientation, as
in the chains of an orbi-cell complex with coefficients in a local system. -/
theorem chainClass_eq_zero_iff (x : {l : CellList α β // l.IsSurface}) :
    (chainClass K d x.1 : (CellChains K d L).obj (α, β)) = 0 ↔ SameSurface d x (-1) x := by
  refine ⟨fun h => by_contra fun hn => ?_, fun h => ?_⟩
  · obtain ⟨F, hF⟩ := exists_coefficient K hn
    have := (hF x).1 1 .refl
    rw [h, map_zero] at this
    simp at this
  · have e : chainClass K d x.1 = -chainClass K d x.1 := (h.chainClass_eq K).trans (by
      rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      exact neg_one_smul K (M := SurfaceChains K d α β) _)
    have h2 : (2 : K) • chainClass K d x.1 = 0 :=
      (two_smul K (M := SurfaceChains K d α β) _).trans (eq_neg_iff_add_eq_zero.1 e)
    have h3 := congrArg (fun y : SurfaceChains K d α β => (2 : K)⁻¹ • y) h2
    rwa [chains_smul_smul, inv_mul_cancel₀ two_ne_zero, chains_one_smul, chains_smul_zero] at h3

omit [CharZero K] in
/-- The chain of a nodal surface is a combination of surfaces of its degree. -/
theorem chainClass_mem_span (l : CellList α β) : chainClass K d l ∈ Submodule.span K
    {x : SurfaceChains K d α β |
      ∃ l' : CellList α β, l'.IsSurface ∧ l'.degree d = l.degree d ∧ x = chainClass K d l'} := by
  obtain h | ⟨l', ⟨⟨hl, hd⟩, hs⟩, u, hu⟩ :=
    cellClass_eq_zero_or_exists_isStable (K := K) (d := d) (m := l.degree d) l
  · rw [chainClass, h, map_zero]
    exact Submodule.zero_mem _
  · rw [chainClass, hu, map_smul, ← chainClass_eq_lof hd]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l', hl.isSurface hs, hd, rfl⟩)

/-- The chains of degree `m` are the combinations of the surfaces of degree `m`. -/
theorem span_surfaces (m : ℤ) : Submodule.span K {x : (CellChains K d L).obj (α, β) |
    ∃ l : CellList α β, l.IsSurface ∧ l.degree d = m ∧ x = chainClass K d l} =
      (CellChains K d L).deg (α, β) m := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun x hx =>
    mem_of_mem_chainsOfDegree LinearMap.id _ (fun l _ hm => ?_) hx
  · rintro _ ⟨l, -, rfl, rfl⟩
    exact chainClass_mem l
  · subst hm
    exact chainClass_mem_span K l

section Space

open Supplements.CellularSpace

attribute [local instance] fibreAddCommGroup fibreModule

/-- The chains of degree `m` are the cellular chains of the space `G(α, β)` of surfaces made of
discs and annuli, with coefficients in the local system `det^d`.  The chain of a surface is its
cell, which is an open ball, with a frame and a generator of the fibre. -/
theorem exists_cellularChains_equiv (m : ℤ) :
    ∃ e : CellularChains K d α β m ≃ₗ[K] (CellChains K d L).deg (α, β) m,
      ∀ l : CellList α β, l.IsSurface → l.degree d = m →
        ∃ (X : FramedCell d α β m) (s : Fibre K d X.surface), X.surface = l ∧
          Nonempty (OpenCell l ≃ₜ EuclideanSpace ℝ (Fin X.dim)) ∧ Submodule.span K {s} = ⊤ ∧
            (e (Submodule.Quotient.mk (framedChain K X s)) : (CellChains K d L).obj (α, β)) =
              chainClass K d l := by
  obtain ⟨e, he⟩ := Supplements.CellularSpace.exists_cellularChains_equiv K d m α β
  refine ⟨e.symm.trans (.ofInjective (DirectSum.lof K ℤ (fun m => CellGroup K d α β m) m)
    (DirectSum.of_injective m)), fun l hl hm => ?_⟩
  obtain ⟨X, s, hX, hs, h⟩ := he ⟨l, hl, hm⟩
  refine ⟨X, s, hX, ?_, hs, ?_⟩
  · obtain rfl : X.surface = l := hX
    exact (nonempty_openCell_homeomorph hl.toIsNodal X.frame).map
      (·.trans (EuclideanSpace.equiv (Fin X.dim) ℝ).symm.toHomeomorph)
  subst hm
  rw [chainClass, cellClass_eq_mk ⟨l, hl, rfl⟩, ← h, LinearEquiv.trans_apply, e.symm_apply_apply]
  rfl

end Space

/-- The empty surface has one orientation. -/
theorem sign_nil {l' : CellList α β} {c : ℤ} (h : CellRelation d [] c l') : c = 1 := by
  generalize hl : ([] : CellList α β) = l at h
  cases h with
  | rename => rfl
  | _ => simp at hl

/-- Without branes there are no surfaces but the empty one, so the complex is `K` in degree `0`. -/
theorem finrank_no_brane (d : ℤ) :
    Module.finrank K ((CellChains K d Empty).obj
      (⟨0, 0, Fin.elim0, Fin.elim0⟩, ⟨0, 0, Fin.elim0, Fin.elim0⟩)) = 1 ∧
    (CellChains K d Empty).deg
      (⟨0, 0, Fin.elim0, Fin.elim0⟩, ⟨0, 0, Fin.elim0, Fin.elim0⟩) 0 = ⊤ := by
  let o : OpenClosedBoundary Empty := ⟨0, 0, Fin.elim0, Fin.elim0⟩
  have nil {l : CellList o o} (h : l.IsSurface) : l = [] :=
    (SurfaceCellsSanity.isSurface_of_no_brane l).1 h
  let e : {l : CellList o o // l.IsSurface} :=
    ⟨[], (SurfaceCellsSanity.isSurface_of_no_brane _).2 rfl⟩
  let v : (CellChains K d Empty).obj (o, o) := chainClass K d e.1
  have hv : v ≠ 0 := fun h => by
    have key {a : ℤˣ} {y} (h : SameSurface d e a y) : a = 1 := by
      induction h with
      | refl => rfl
      | @step y z a b _ hr ih =>
        rw [ih, one_mul]
        exact Units.ext (sign_nil (nil y.2 ▸ hr))
      | @back y z a b _ hr ih =>
        rw [ih, one_mul]
        exact Units.ext (sign_nil (nil z.2 ▸ hr))
    exact absurd (key ((chainClass_eq_zero_iff K e).1 h)) (by decide)
  have hs : Submodule.span K {v} = ⊤ := by
    have h0 : (Submodule.span K {v}).mkQ = 0 := surfaceChains_ext fun l _ => by
      rw [LinearMap.zero_apply, ← LinearMap.mem_ker, Submodule.ker_mkQ]
      refine Submodule.span_mono ?_ (chainClass_mem_span K l)
      rintro _ ⟨l', hl', -, rfl⟩
      rw [nil hl']
      rfl
    rw [← Submodule.ker_mkQ (Submodule.span K {v}), h0, LinearMap.ker_zero]
  refine ⟨(finrank_eq_one_iff_of_nonzero v hv).2 hs, top_le_iff.1 (hs ▸ Submodule.span_le.2 ?_)⟩
  rintro _ rfl
  exact chainClass_mem e.1

end Complexes

/-- A cell as a morphism. -/
abbrev cellHom (K : Type) [Field K] [CharZero K] (d : ℤ) {α β : OpenClosedBoundary Bool}
    (l : CellList α β) :
    (⟨α⟩ : OpenClosed K d Bool) ⟶ ⟨β⟩ :=
  chainClass K d l

/-- The identity of one closed boundary is the thin annulus. -/
theorem id_circle (K : Type) [Field K] [CharZero K] (d : ℤ) :
    𝟙 (⟨circle⟩ : OpenClosed K d Bool) =
      cellHom K d ([.annulus 0 [(1, none)], .closedIn 0 1] : CellList circle circle) :=
  rfl

/-- The identity of one open boundary is the thin strip. -/
theorem id_loop (K : Type) [Field K] [CharZero K] (d : ℤ) :
    𝟙 (⟨loop⟩ : OpenClosed K d Bool) =
      cellHom K d
        ([.disc [(0, some true), (2, some true)], .openOut 0 2, .openIn 0 0] :
          CellList loop loop) :=
  rfl

/-- The identity of the empty boundary is the empty surface, with sign `+1`. -/
theorem id_nothing (d : ℤ) :
    𝟙 (⟨⟨0, 0, Fin.elim0, Fin.elim0⟩⟩ : OpenClosed ℚ d Bool) =
      chainClass ℚ d ([] : CellList (⟨0, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary Bool)
        ⟨0, 0, Fin.elim0, Fin.elim0⟩) :=
  rfl

/-- The identity of the empty boundary is not zero. -/
theorem id_nothing_ne_zero (d : ℤ) : 𝟙 (⟨nothing⟩ : OpenClosed ℚ d Bool) ≠ 0 :=
  chainClass_empty_ne_zero d

/-- The category is not the zero category. -/
theorem exists_id_ne_zero (d : ℤ) : ∃ X : OpenClosed ℚ d Bool, 𝟙 X ≠ 0 :=
  ⟨⟨nothing⟩, id_nothing_ne_zero d⟩

/-- An object is exactly a boundary type `(C, O, s, t)`. -/
theorem bijective_boundary (K : Type) (d : ℤ) :
    Function.Bijective (OpenClosed.boundary : OpenClosed K d Bool → OpenClosedBoundary Bool) :=
  ⟨fun ⟨_⟩ ⟨_⟩ h => by cases h; rfl, fun b => ⟨⟨b⟩, rfl⟩⟩

/-- Over `m` branes there are `m ^ (2 O)` objects with `C` closed and `O` open boundaries: a closed
boundary carries no choice, an open one a brane at each end. -/
theorem card_objects (K : Type) (d : ℤ) (m C O : ℕ) :
    Nat.card {X : OpenClosed K d (Fin m) //
      X.boundary.numClosed = C ∧ X.boundary.numOpen = O} = m ^ (2 * O) := by
  let f : (Fin O → Fin m) × (Fin O → Fin m) → {X : OpenClosed K d (Fin m) //
      X.boundary.numClosed = C ∧ X.boundary.numOpen = O} :=
    fun st => ⟨⟨⟨C, O, st.1, st.2⟩⟩, rfl, rfl⟩
  have hf : Function.Bijective f := by
    refine ⟨fun ⟨s, t⟩ ⟨s', t'⟩ h => ?_, ?_⟩
    · simpa [f] using h
    · rintro ⟨⟨⟨C', O', s, t⟩⟩, rfl, rfl⟩
      exact ⟨(s, t), rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf)]
  simp [two_mul, pow_add]

/-- The branes belong to an object: for uncountably many branes there are uncountably many
objects. -/
theorem uncountable_objects (K : Type) (d : ℤ) (L : Type) [Uncountable L] :
    Uncountable (OpenClosed K d L) :=
  Function.Injective.uncountable (f := fun a : L =>
      (⟨⟨0, 1, fun _ => a, fun _ => a⟩⟩ : OpenClosed K d L)) fun a b h => by
    simp only [OpenClosed.mk.injEq, OpenClosedBoundary.mk.injEq, heq_eq_eq, true_and] at h
    exact congrFun h.1 0

/-- Union of objects is strictly associative but depends on the order of its factors. -/
theorem tensorObj_assoc_and_ne_swap (K : Type) [Field K] [CharZero K] (d : ℤ) :
    (∀ X Y Z : OpenClosed K d Bool,
      tensorObj (R := K) (tensorObj (R := K) X Y) Z =
        tensorObj (R := K) X (tensorObj (R := K) Y Z)) ∧
    ∃ X Y : OpenClosed K d Bool, tensorObj (R := K) X Y ≠ tensorObj (R := K) Y X := by
  refine ⟨fun X Y Z => (OpenClosed.associator_eq_eqToHom X Y Z).fst,
    ⟨⟨0, 1, fun _ => false, fun _ => true⟩⟩, ⟨loop⟩, fun h => ?_⟩
  exact Bool.false_ne_true (congrArg (fun X : OpenClosed K d Bool =>
    if h : 0 < X.boundary.numOpen then X.boundary.src ⟨0, h⟩ else true) h)

theorem isNodal_cap : CellList.IsNodal cap :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by simp, by simp, by simp,
    by simp, by simp, fun c a h => by
    obtain ⟨rfl, rfl⟩ : c = 0 ∧ a = 0 := by simpa using h
    exact ⟨rfl, rfl⟩, fun a ha _ => ⟨0, by decide, by
    simp [CellList.slots, CellItem.word] at ha
    subst ha
    exact .refl _ _⟩, fun a ha b hb _ => by
    simp [CellList.closedInSlots, CellItem.closedInIndex] at ha hb
    omega⟩

/-- The annulus with one incoming open boundary. -/
abbrev annulusOne : CellList loop circle := [.annulus 0 [(0, some true)], .openIn 0 0]

theorem isNodal_annulusOne : CellList.IsNodal annulusOne :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by simp, by simp, by simp,
    fun o a h => by
    obtain ⟨rfl, rfl⟩ : o = 0 ∧ a = 0 := by simpa using h
    exact ⟨rfl, rfl⟩, by simp, by simp, fun a ha h => by
    simp [CellList.slots, CellItem.word] at ha
    subst ha
    exact absurd h (by decide), by simp [CellList.closedInSlots, CellItem.closedInIndex]⟩

/-- An annulus with one open boundary followed by a cap is the disc with that boundary, with sign
`+1` for the twists `0` and `1`. -/
theorem annulus_comp_cap (K : Type) [Field K] [CharZero K] :
    cellHom K 0 annulusOne ≫ cellHom K 0 cap =
        cellHom K 0 ([.disc [(0, some true)], .openIn 0 0] : CellList loop nothing) ∧
      cellHom K 1 annulusOne ≫ cellHom K 1 cap =
        cellHom K 1 ([.disc [(0, some true)], .openIn 0 0] : CellList loop nothing) := by
  refine ⟨(glueChain_chainClass isNodal_annulusOne isNodal_cap).trans ?_,
    (glueChain_chainClass isNodal_annulusOne isNodal_cap).trans
      (glueSum_cap_boundarySum_triangle K).1⟩
  rw [CellList.glueSum, show CellList.glueTerms 0 annulusOne cap =
    [(0, ([.disc [(0, some true)], .openIn 0 0] : CellList loop nothing))] from rfl]
  simp [signedSum]

/-- The pairing and the cap have degree `d`, and so has the identity degree `0`. -/
theorem degrees (K : Type) [Field K] [CharZero K] (d : ℤ) :
    cellHom K d pairing ∈ ChainDGCategory.homDeg (⟨pair⟩ : OpenClosed K d Bool) ⟨nothing⟩ d ∧
      cellHom K d cap ∈ ChainDGCategory.homDeg (⟨circle⟩ : OpenClosed K d Bool) ⟨nothing⟩ d ∧
      𝟙 (⟨circle⟩ : OpenClosed K d Bool) ∈
        ChainDGCategory.homDeg (⟨circle⟩ : OpenClosed K d Bool) ⟨circle⟩ 0 :=
  ⟨(chainClass_mem_degree K d).1, (chainClass_mem_degree K d).2, ChainDGCategory.id_mem _⟩

/-- The copairing, the disc with two outgoing boundaries, has degree `-d`. -/
theorem degree_copairing (K : Type) [Field K] [CharZero K] (d : ℤ) :
    cellHom K d ([.disc [(0, some true), (1, some true)], .openOut 0 0, .openOut 1 1] :
        CellList nothing pair) ∈
      ChainDGCategory.homDeg (⟨nothing⟩ : OpenClosed K d Bool) ⟨pair⟩ (-d) := by
  have h := chainClass_mem (K := K) (d := d)
    ([.disc [(0, some true), (1, some true)], .openOut 0 0, .openOut 1 1] : CellList nothing pair)
  have e : CellList.degree ([.disc [(0, some true), (1, some true)], .openOut 0 0,
      .openOut 1 1] : CellList nothing pair) d = -d := by
    simp [CellList.degree, CellItem.degree, CellItem.cellDim, CellItem.detCount]
  rw [e] at h
  exact h

/-- The annulus with two incoming open boundaries between the branes. -/
abbrev annulusTwo : CellList loops circle :=
  [.annulus 0 [(0, some true), (1, some false)], .openIn 0 0, .openIn 1 1]

theorem isNodal_annulusTwo : CellList.IsNodal annulusTwo := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by simp, by simp,
    by simp, ?_, by simp, by simp, ?_,
    by simp [CellList.closedInSlots, CellItem.closedInIndex]⟩
  · intro o a h
    have : o = 0 ∧ a = 0 ∨ o = 1 ∧ a = 1 := by simpa using h
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  · intro a ha h
    simp [CellList.slots, CellItem.word] at ha
    rcases ha with rfl | rfl <;> exact absurd h (by decide)

/-- The differential does not kill the annulus with two branes. -/
theorem d_annulusTwo_ne_zero (K : Type) [Field K] [CharZero K] :
    ChainDGCategory.d (⟨loops⟩ : OpenClosed K 0 Bool) ⟨circle⟩ (cellHom K 0 annulusTwo) ≠ 0 :=
  fun h => boundarySum_annulusTwo_ne_zero K
    ((boundaryChain_chainClass isNodal_annulusTwo).symm.trans h)

/-- The differential is not zero. -/
theorem exists_d_ne_zero (K : Type) [Field K] [CharZero K] :
    ∃ (X Y : OpenClosed K 0 Bool) (f : X ⟶ Y), ChainDGCategory.d X Y f ≠ 0 :=
  ⟨⟨loops⟩, ⟨circle⟩, cellHom K 0 annulusTwo, d_annulusTwo_ne_zero K⟩

/-- The thin annulus is not zero, nor are the strips at two open boundaries. -/
theorem id_circle_loops_ne_zero (K : Type) [Field K] [CharZero K] :
    𝟙 (⟨circle⟩ : OpenClosed K 0 Bool) ≠ 0 ∧ 𝟙 (⟨loops⟩ : OpenClosed K 0 Bool) ≠ 0 := by
  constructor <;> intro h <;> refine d_annulusTwo_ne_zero K ?_
  · rw [← Category.comp_id (cellHom K 0 annulusTwo), h, Limits.comp_zero, map_zero]
  · rw [← Category.id_comp (cellHom K 0 annulusTwo), h, Limits.zero_comp, map_zero]

/-- The strips at four open boundaries between four branes are not zero over `ℚ`: the square is a
nonzero morphism of degree one out of them. -/
theorem id_fourBranes_ne_zero : 𝟙 (⟨fourBranes⟩ : OpenClosed ℚ 0 (Fin 4)) ≠ 0 := fun h => by
  have e : (chainClass ℚ 0 squareDisc : (⟨fourBranes⟩ : OpenClosed ℚ 0 (Fin 4)) ⟶ ⟨noBranes⟩) =
      0 := by
    rw [← Category.id_comp (X := (⟨fourBranes⟩ : OpenClosed ℚ 0 (Fin 4))) (Y := ⟨noBranes⟩)
      (chainClass ℚ 0 squareDisc), h, Limits.zero_comp]
  exact chainClass_squareDisc_ne_zero.1 e

/-- The annulus between an incoming closed boundary and a free boundary on the brane `true`. -/
abbrev rim : CellList circle nothing :=
  [.disc [(0, none), (1, some true), (2, none)], .edge 1 2, .closedIn 0 0]

theorem isNodal_rim : CellList.IsNodal rim := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by simp, by simp,
    ?_, by simp, by simp, ?_, ?_, ?_⟩
  · intro a b h
    obtain ⟨rfl, rfl⟩ : a = 1 ∧ b = 2 := by simpa using h
    exact ⟨rfl, rfl⟩
  · intro c a h
    obtain ⟨rfl, rfl⟩ : c = 0 ∧ a = 0 := by simpa using h
    exact ⟨rfl, rfl⟩
  · intro a ha h
    simp [CellList.slots, CellItem.word] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨0, by decide, .refl _ _⟩
    · exact absurd h (by decide)
    · exact ⟨0, by decide, ⟨1, by decide⟩⟩
  · intro a ha b hb _
    simp [CellList.closedInSlots, CellItem.closedInIndex] at ha hb
    omega

/-- The annulus with two open boundaries followed by the rim is the sum, both with sign `+1`, of
the two places of the second boundary. -/
theorem annulus_comp_rim (K : Type) [Field K] [CharZero K] :
    cellHom K 1 annulusTwo ≫ cellHom K 1 rim =
      cellHom K 1 ([.disc [(0, some true), (3, some true), (5, some true), (2, some false)],
          .edge 3 5, .openIn 0 0, .openIn 1 2] : CellList loops nothing) +
        cellHom K 1 ([.disc [(0, some true), (2, some false), (3, some true), (5, some false)],
          .edge 3 5, .openIn 0 0, .openIn 1 2] : CellList loops nothing) := by
  refine (glueChain_chainClass isNodal_annulusTwo isNodal_rim).trans ?_
  rw [CellList.glueSum, show CellList.glueTerms 1 annulusTwo rim =
      [(4, [.disc [(0, some true), (3, some true), (5, some true), (2, some false)],
          .edge 3 5, .openIn 0 0, .openIn 1 2]),
       (2, [.disc [(0, some true), (2, some false), (3, some true), (5, some false)],
          .edge 3 5, .openIn 0 0, .openIn 1 2])] from rfl]
  simp [signedSum, Int.negOnePow_def]

/-- The disc with three boundaries is closed for the differential. -/
theorem d_triangle (K : Type) [Field K] [CharZero K] :
    ChainDGCategory.d (⟨three⟩ : OpenClosed K 1 Bool) ⟨nothing⟩
      (cellHom K 1 ([.disc [(0, some true), (1, some true), (2, some true)],
        .openIn 0 0, .openIn 1 1, .openIn 2 2] : CellList three nothing)) = 0 := by
  suffices hs : CellList.IsNodal ([.disc [(0, some true), (1, some true), (2, some true)],
      .openIn 0 0, .openIn 1 1, .openIn 2 2] : CellList three nothing) from
    (boundaryChain_chainClass hs).trans (glueSum_cap_boundarySum_triangle K).2
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by simp, by simp,
    by simp, ?_, by simp, by simp, ?_,
    by simp [CellList.closedInSlots, CellItem.closedInIndex]⟩
  · intro o a h
    have : o = 0 ∧ a = 0 ∨ o = 1 ∧ a = 1 ∨ o = 2 ∧ a = 2 := by simpa using h
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  · intro a ha h
    simp [CellList.slots, CellItem.word] at ha
    rcases ha with rfl | rfl | rfl <;> exact absurd h (by decide)

/-- The disc with one incoming interval between equal branes. -/
abbrev counit (a : Bool) : CellList (openBoundary [(a, a)]) (openBoundary []) :=
  [.disc [(0, some a)], .openIn ⟨0, Nat.one_pos⟩ 0]

/-- Open gluing: merging `(a, b)` with `(b, a)` and capping the result is the pairing, with sign
`+1` for every twist. -/
theorem mult_comp_counit (K : Type) [Field K] [CharZero K] (d : ℤ) (a b : Bool) :
    cellHom K d (Disc.mult [a, b, a] (by simp)).cell ≫ cellHom K d (counit a) =
      cellHom K d (Disc.pairing a b).cell :=
  (glueChain_chainClass (Disc.isNodal_cell _) (isNodal_counit a)).trans
    (glueSum_mult_counit K d a b)

/-- The disc with two outgoing boundaries between two branes. -/
abbrev copairingTwo : CellList nothing loops :=
  [.disc [(0, some false), (1, some true)], .openOut 0 0, .openOut 1 1]

/-- The disc with two incoming boundaries between two branes. -/
abbrev pairingTwo : CellList loops nothing :=
  [.disc [(0, some true), (1, some false)], .openIn 0 0, .openIn 1 1]

theorem isNodal_copairingTwo : CellList.IsNodal copairingTwo := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by simp, by simp,
    by simp, by simp, ?_, by simp, ?_, by simp [CellList.closedInSlots, CellItem.closedInIndex]⟩
  · intro o a h
    have : o = 0 ∧ a = 0 ∨ o = 1 ∧ a = 1 := by simpa using h
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  · intro a ha h
    simp [CellList.slots, CellItem.word] at ha
    rcases ha with rfl | rfl <;> exact absurd h (by decide)

theorem isNodal_pairingTwo : CellList.IsNodal pairingTwo := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by simp, by simp,
    by simp, ?_, by simp, by simp, ?_, by simp [CellList.closedInSlots, CellItem.closedInIndex]⟩
  · intro o a h
    have : o = 0 ∧ a = 0 ∨ o = 1 ∧ a = 1 := by simpa using h
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  · intro a ha h
    simp [CellList.slots, CellItem.word] at ha
    rcases ha with rfl | rfl <;> exact absurd h (by decide)

/-- Gluing two strips into a loop: the copairing followed by the pairing is the annulus whose two
free boundaries carry the two branes, with sign `+1` for every twist. -/
theorem copairing_comp_pairing (K : Type) [Field K] [CharZero K] (d : ℤ) :
    cellHom K d copairingTwo ≫ cellHom K d pairingTwo =
      cellHom K d ([.disc [(0, some false), (1, some true)], .edge 0 1] :
        CellList nothing nothing) := by
  let D₂ : CellItem Bool (Fin nothing.numClosed) (Fin nothing.numClosed) (Fin nothing.numOpen)
      (Fin nothing.numOpen) := .disc [(1, some true), (3, some false)]
  let D₁ : CellItem Bool (Fin nothing.numClosed) (Fin nothing.numClosed) (Fin nothing.numOpen)
      (Fin nothing.numOpen) := .disc [(0, some false), (2, some true)]
  let l₀ : CellList nothing nothing := [D₂, D₁, .edge 1 0, .edge 3 2]
  have e : CellList.glueTerms d copairingTwo pairingTwo = [(0, l₀)] := rfl
  have s₀ : l₀.IsNodal := CellList.isNodal_glueTerms isNodal_copairingTwo
    isNodal_pairingTwo d (t := ((0 : ℤ), l₀)) (e ▸ List.mem_singleton_self _)
  have r₁ := CellRelation.exchange (d := d) (α := nothing) (β := nothing) []
    [.edge 1 0, .edge 3 2] D₂ D₁
  have s₁ := r₁.isNodal (l := l₀) s₀ (Units.ne_zero _)
  have r₂ := CellRelation.reverse (d := d) (α := nothing) (β := nothing) [D₁, D₂] [.edge 3 2] 1 0
  have s₂ := r₂.isNodal (l := _) s₁ (Units.ne_zero _)
  have r₃ := CellRelation.absorbBivalent (d := d) (α := nothing) (β := nothing) [D₁]
    [.edge 3 2] 1 3 0 (some true) (some false) (by decide)
  have s₃ := r₃.isNodal (l := _) s₂ one_ne_zero
  refine (glueChain_chainClass isNodal_copairingTwo isNodal_pairingTwo).trans ?_
  rw [CellList.glueSum, e]
  refine Eq.trans (show _ = chainClass K d l₀ by
    rw [signedSum_cons, signedSum_nil, add_zero]; simp) ?_
  erw [chainClass_eq_smul s₀ (r₁.degree_eq (Units.ne_zero _)) r₁,
    chainClass_eq_smul s₁ (r₂.degree_eq (Units.ne_zero _)) r₂,
    chainClass_eq_smul s₂ (r₃.degree_eq one_ne_zero) r₃]
  rw [← chainClass_map_mapSlots_of_injOn (g := fun n => n / 2) s₃
    (by intro x hx y hy
        simp [D₁, CellList.slots, CellItem.word, CellItem.mapEnds] at hx hy
        omega)]
  rcases Int.even_or_odd d with hd | hd <;>
    simp [D₁, D₂, CellItem.degree, CellItem.cellDim, CellItem.detCount, Int.negOnePow_even,
      Int.negOnePow_odd, hd, chains_one_smul]
  · rfl
  · erw [neg_one_smul K (M := SurfaceChains K d nothing nothing),
      neg_one_smul K (M := SurfaceChains K d nothing nothing), neg_neg]
    rfl

/-- For `d = 0` that annulus is not zero. -/
theorem copairing_comp_pairing_ne_zero :
    cellHom ℚ 0 copairingTwo ≫ cellHom ℚ 0 pairingTwo ≠ 0 := fun h => by
  have h' := congrArg (pointChainCount ℚ nothing nothing)
    ((glueChain_chainClass isNodal_copairingTwo isNodal_pairingTwo).symm.trans h)
  rw [pointChainCount_glueSum (by rfl) isNodal_copairingTwo isNodal_pairingTwo,
    map_zero] at h'
  simp [pointWeight, CellList.degree, CellItem.degree, CellItem.cellDim] at h'

/-- The disc `D(λ₀, …, λ₃)` has degree `1 + d`. -/
theorem degree_square (K : Type) [Field K] [CharZero K] (d : ℤ) :
    (chainClass K d squareDisc : (⟨fourBranes⟩ : OpenClosed K d (Fin 4)) ⟶ ⟨noBranes⟩) ∈
      ChainDGCategory.homDeg (⟨fourBranes⟩ : OpenClosed K d (Fin 4)) ⟨noBranes⟩ (1 + d) := by
  have h := chainClass_mem (K := K) (d := d) squareDisc
  rwa [show CellList.degree squareDisc d = 1 + d by
    simp [CellList.degree, CellItem.degree, CellItem.cellDim, CellItem.detCount]] at h

/-- Turning the square once changes its sign: `D(λ₁, λ₂, λ₃, λ₀) = -D(λ₀, λ₁, λ₂, λ₃)`. -/
theorem square_cyclic (K : Type) [Field K] [CharZero K] (d : ℤ) :
    (chainClass K d ([.disc [(1, some 1), (2, some 2), (3, some 3), (0, some 0)],
      .openIn 0 0, .openIn 1 1, .openIn 2 2, .openIn 3 3] : CellList fourBranes noBranes) :
        (⟨fourBranes⟩ : OpenClosed K d (Fin 4)) ⟶ ⟨noBranes⟩) = -chainClass K d squareDisc := by
  have r := CellRelation.rotate (d := d) (α := fourBranes) (β := noBranes) []
    [.openIn 0 0, .openIn 1 1, .openIn 2 2, .openIn 3 3] (0, some (0 : Fin 4))
    [(1, some 1), (2, some 2), (3, some 3)]
  have hc : CellItem.rotationSign [(0, some (0 : Fin 4)), (1, some 1), (2, some 2), (3, some 3)] =
      -1 := by simp [CellItem.rotationSign]
  have h := chainClass_eq_smul (K := K) isNodal_squareDisc (r.degree_eq (by rw [hc]; decide)) r
  rw [hc, Int.cast_neg, Int.cast_one] at h
  rw [h]
  erw [neg_one_smul K (M := SurfaceChains K d fourBranes noBranes), neg_neg]
  rfl

/-- The node cell of the square in which a new boundary runs between the branes `0` and `2`. -/
abbrev nodalA : CellList fourBranes noBranes :=
  [.disc [(2, some 0), (0, some 2), (5, some 3)], .disc [(3, some 1), (4, some 2), (1, some 0)],
    .edge 0 1, .openIn 0 2, .openIn 1 3, .openIn 2 4, .openIn 3 5]

/-- The node cell of the square in which a new boundary runs between the branes `1` and `3`. -/
abbrev nodalB : CellList fourBranes noBranes :=
  [.disc [(2, some 0), (3, some 1), (0, some 3)], .disc [(4, some 2), (5, some 3), (1, some 1)],
    .edge 0 1, .openIn 0 2, .openIn 1 3, .openIn 2 4, .openIn 3 5]

theorem boundaryTerms_squareDisc (d : ℤ) :
    CellList.boundaryTerms d squareDisc = [(5 + d * 2, nodalA), (4 + d * 2, nodalB)] := by
  simp [CellList.boundaryTerms, CellList.splitList, CellItem.splitTerms, CellItem.splitWord,
    lastBrane, cuts, CellItem.mapSlots, List.range_succ]

/-- The boundary of the square is the difference of its two degenerations into triangles. -/
theorem d_square (K : Type) [Field K] [CharZero K] (d : ℤ) :
    ChainDGCategory.d (⟨fourBranes⟩ : OpenClosed K d (Fin 4)) ⟨noBranes⟩
        (chainClass K d squareDisc) = chainClass K d nodalB - chainClass K d nodalA := by
  refine (boundaryChain_chainClass isNodal_squareDisc).trans ?_
  rw [CellList.boundarySum, boundaryTerms_squareDisc, signedSum_cons, signedSum_cons,
    signedSum_nil, add_zero, Int.negOnePow_odd _ ⟨2 + d, by ring⟩,
    Int.negOnePow_even _ ⟨2 + d, by ring⟩]
  simp
  abel

/-- The boundary of the square is not zero over `ℚ`, and neither are its two cells. -/
theorem d_square_ne_zero :
    ChainDGCategory.d (⟨fourBranes⟩ : OpenClosed ℚ 0 (Fin 4)) ⟨noBranes⟩
        (chainClass ℚ 0 squareDisc) ≠ 0 ∧
      chainClass ℚ 0 nodalA ≠ 0 ∧ chainClass ℚ 0 nodalB ≠ 0 := by
  have hs := fun t ht => (CellList.isNodal_boundaryTerms 0 isNodal_squareDisc (t := t) ht).1
  rw [boundaryTerms_squareDisc] at hs
  have hA : nodalA.IsNodal := hs (5 + 0 * 2, nodalA) (List.mem_cons_self ..)
  have hB : nodalB.IsNodal := hs (4 + 0 * 2, nodalB) (by simp)
  have hp : ∀ l : CellList fourBranes noBranes, l.IsNodal → l.degree 0 = 0 →
      chainClass ℚ 0 l ≠ 0 := fun l hl h0 h => by
    have h' := pointChainCount_chainClass (K := ℚ) hl
    rw [h, map_zero, pointWeight, if_pos h0] at h'
    exact zero_ne_one h'
  refine ⟨fun h => ?_, hp _ hA rfl, hp _ hB rfl⟩
  have h' := congrArg (liftChains cornerValue (respectsRelations_cornerValue rfl))
    ((d_square ℚ 0).symm.trans h)
  rw [map_sub, liftChains_chainClass _ hA, liftChains_chainClass _ hB, map_zero] at h'
  simp [cornerValue, corner012, CellList.degree, CellItem.degree, CellItem.cellDim] at h'

/-- The same in the complex `D^d(α, β)`: the square lies in degree `1 + d` and its boundary is the
difference of its two degenerations. -/
theorem square_complex (K : Type) [Field K] [CharZero K] (d : ℤ) :
    chainClass K d squareDisc ∈ (CellChains K d (Fin 4)).deg (fourBranes, noBranes) (1 + d) ∧
      (CellChains K d (Fin 4)).d (fourBranes, noBranes) (chainClass K d squareDisc) =
        chainClass K d nodalB - chainClass K d nodalA :=
  ⟨degree_square K d, d_square K d⟩

/-- The circle turning once: an annulus with a free first slot and the incoming point second. -/
abbrev rotation : CellList circle circle :=
  [.annulus 0 [(2, none), (1, none)], .disc [(0, none)], .edge 2 0, .closedIn 0 1]

theorem isNodal_rotation : CellList.IsNodal rotation := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by simp, by simp,
    ?_, by simp, by simp, ?_, ?_, by simp [CellList.closedInSlots, CellItem.closedInIndex]⟩
  · intro a b h
    obtain ⟨rfl, rfl⟩ : a = 2 ∧ b = 0 := by simpa using h
    exact ⟨by decide, by decide⟩
  · intro c a h
    obtain ⟨rfl, rfl⟩ : c = 0 ∧ a = 1 := by simpa using h
    exact ⟨by decide, by decide⟩
  · intro a ha h
    refine ⟨1, by decide, ?_⟩
    simp [CellList.slots, CellItem.word] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨1, by rw [zpow_one]; decide⟩
    · exact .refl _ _
    · exact ⟨2, by decide⟩

/-- The faces of the turning circle. -/
abbrev turned (w : List (ℕ × Option Bool)) : CellList circle circle :=
  [.annulus 0 [(0, none)], .disc w, .edge 0 1, .disc [(2, none)], .edge 4 2, .closedIn 0 3]

theorem isNodal_turned :
    (turned [(3, none), (4, none), (1, none)]).IsNodal ∧
      (turned [(4, none), (1, none), (3, none)]).IsNodal ∧
      (turned [(4, none), (3, none), (1, none)]).IsNodal ∧
      CellList.IsNodal ([.annulus 0 [(0, none)], .edge 0 1, .disc [(3, none), (1, none)],
        .closedIn 0 3] : CellList circle circle) := by
  have h := fun t ht => CellList.isNodal_boundaryTerms 1 isNodal_rotation (t := t) ht
  have e : CellList.boundaryTerms 1 rotation = [(3, turned [(3, none), (4, none), (1, none)]),
    (2, turned [(4, none), (3, none), (1, none)])] := rfl
  rw [e] at h
  have hA := (h (3, turned [(3, none), (4, none), (1, none)]) (by simp)).1
  have hB := (h (2, turned [(4, none), (3, none), (1, none)]) (by simp)).1
  refine ⟨hA, (CellRelation.rotate (d := 1) [.annulus 0 [(0, none)]]
      [.edge 0 1, .disc [(2, none)], .edge 4 2, .closedIn 0 3] (3, none)
      [(4, none), (1, none)]).isNodal hA (by simp [CellItem.rotationSign]), hB, ?_⟩
  refine (CellRelation.absorbUnit (d := 1) [.annulus 0 [(0, none)], .edge 0 1] [.closedIn 0 3]
    4 2 none none (3, none) (1, none) rfl rfl).isNodal (hB.of_perm ?_) one_ne_zero
  exact (List.perm_middle (l₁ := [_, _, _])).symm.cons _

/-- For `d = 0` no identity is zero. -/
theorem id_ne_zero (X : OpenClosed ℚ 0 Bool) : 𝟙 X ≠ 0 := fun h => by
  have h' := (pointChainCount_chainClass (K := ℚ) (isNodal_relabelling_refl X.boundary)).symm
  rw [show chainClass ℚ 0 (CellList.relabelling X.boundary X.boundary (Equiv.refl _)
    (Equiv.refl _)) = 0 from h, map_zero, pointWeight, CellList.degree_relabelling] at h'
  simp at h'

/-- Without branes no surface runs from the empty boundary to a circle, but a circle can be capped:
every component has a free or an incoming boundary. -/
theorem hom_no_brane (K : Type) [Field K] [CharZero K] :
    (∀ (d : ℤ) (x : (⟨⟨0, 0, Fin.elim0, Fin.elim0⟩⟩ : OpenClosed K d Empty) ⟶
        ⟨⟨1, 0, Fin.elim0, Fin.elim0⟩⟩), x = 0) ∧
      ∃ x : (⟨⟨1, 0, Fin.elim0, Fin.elim0⟩⟩ : OpenClosed K 0 Empty) ⟶
        ⟨⟨0, 0, Fin.elim0, Fin.elim0⟩⟩, x ≠ 0 := by
  let o : OpenClosedBoundary Empty := ⟨0, 0, Fin.elim0, Fin.elim0⟩
  let c : OpenClosedBoundary Empty := ⟨1, 0, Fin.elim0, Fin.elim0⟩
  refine ⟨fun d x => ?_, ?_⟩
  · refine DFunLike.congr_fun (f := LinearMap.id) (g := (0 : SurfaceChains K d o c →ₗ[K] _))
      (surfaceChains_ext fun l hl => ?_) x
    obtain ⟨x, hx, hc⟩ := List.mem_filterMap.1 (hl.annulus_perm.mem_iff.2 (List.mem_finRange 0))
    cases x with
    | annulus b w =>
      obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil w (hl.annulus_ne_nil b w hx)
      have hs : p.1 ∈ l.slots := List.mem_map.2 ⟨p, List.mem_flatMap.2 ⟨_, hx, hp⟩, rfl⟩
      cases h : l.labelAfter p.1 with
      | none =>
        obtain ⟨b, hb, -⟩ := hl.closed_face p.1 hs h
        obtain ⟨c, -, -⟩ := List.mem_map.1 hb
        exact c.1.elim0
      | some y => exact y.elim
    | _ => simp [CellItem.annulusIndex] at hc
  · let l : CellList c o := [.disc [(0, none)], .closedIn 0 0]
    have hl : l.IsNodal := by
      refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by simp [l],
        by simp [l], by simp [l], by simp [l], by simp [l], ?_, ?_,
        by simp [l, CellList.closedInSlots, CellItem.closedInIndex]⟩
      · intro c a h
        obtain ⟨rfl, rfl⟩ : c = 0 ∧ a = 0 := by simpa [l] using h
        exact ⟨rfl, rfl⟩
      · intro a ha _
        simp [l, CellList.slots, CellItem.word] at ha
        subst ha
        exact ⟨0, by decide, .refl _ _⟩
    refine ⟨chainClass K 0 l, fun h => ?_⟩
    have h' := pointChainCount_chainClass (K := K) hl
    rw [h, map_zero, pointWeight, if_pos (by rfl)] at h'
    exact zero_ne_one h'

/-- The turning circle has degree one, whatever `d`, and is closed for the differential: its two
degenerations are the thin annulus with opposite signs. -/
theorem d_rotation (K : Type) [Field K] [CharZero K] :
    cellHom K 1 rotation ∈
        ChainDGCategory.homDeg (⟨circle⟩ : OpenClosed K 1 Bool) ⟨circle⟩ 1 ∧
      ChainDGCategory.d (⟨circle⟩ : OpenClosed K 1 Bool) ⟨circle⟩ (cellHom K 1 rotation) = 0 := by
  refine ⟨?_, (boundaryChain_chainClass isNodal_rotation).trans ?_⟩
  · have h := chainClass_mem (K := K) (d := 1) rotation
    rwa [show CellList.degree rotation 1 = 1 from rfl] at h
  rw [CellList.boundarySum, show CellList.boundaryTerms 1 rotation =
    [(3, turned [(3, none), (4, none), (1, none)]), (2, turned [(4, none), (3, none), (1, none)])]
      from rfl]
  have hsign : ∀ w : List (ℕ × Option Bool),
      CellList.degree ([.disc w] : CellList circle circle) 1 *
        CellList.degree ([.edge 0 1, .disc [(2, none)], .edge 4 2] : CellList circle circle) 1 =
        -CellList.degree ([.disc w] : CellList circle circle) 1 := fun w => by
    rw [show CellList.degree ([.edge 0 1, .disc [(2, none)], .edge 4 2] :
      CellList circle circle) 1 = -1 from rfl, mul_neg_one]
  -- each face: the free point moves next to its disc and is forgotten
  have step : ∀ q r : ℕ × Option Bool, (turned [(4, none), q, r]).IsNodal →
      chainClass K 1 (turned [(4, none), q, r]) = -chainClass K 1
        ([.annulus 0 [(0, none)], .edge 0 1, .disc [q, r], .closedIn 0 3] :
          CellList circle circle) := fun q r hs => by
    refine (chainClass_block_swap [.annulus 0 [(0, none)]] [.disc [(4, none), q, r]]
      [.edge 0 1, .disc [(2, none)], .edge 4 2] [.closedIn 0 3]).trans ?_
    rw [hsign, show CellList.degree ([.disc [(4, none), q, r]] : CellList circle circle) 1 = 1
      from rfl]
    have hs' : CellList.IsNodal ([.annulus 0 [(0, none)], .edge 0 1, .disc [(2, none)],
        .edge 4 2, .disc [(4, none), q, r], .closedIn 0 3] : CellList circle circle) :=
      hs.of_perm ((List.perm_middle (l₁ := [_, _, _])).symm.cons _)
    have ht := hs'.unit_labels (v := []) (a := 4) (la := none) (lb := none) (b := 2) (w := [q, r])
      (x := .disc [(4, none), q, r]) (by simp) (by simp) (by simp) rfl (by simp)
    have r' := CellRelation.absorbUnit (d := 1) (α := circle) (β := circle)
      [.annulus 0 [(0, none)], .edge 0 1] [.closedIn 0 3] 4 2 none none q r rfl
      (by simpa using ht.2)
    refine (congrArg (fun x : SurfaceChains K 1 circle circle =>
      (((-1 : ℤ).negOnePow : ℤ) : K) • x)
      (chainClass_eq_smul (hs' : CellList.IsNodal _) (r'.degree_eq one_ne_zero) r')).trans ?_
    simp [Int.negOnePow_def, chains_one_smul]
    exact neg_one_smul K (M := SurfaceChains K 1 circle circle) _
  have h₁ : chainClass K 1 (turned [(3, none), (4, none), (1, none)]) =
      chainClass K 1 (turned [(4, none), (1, none), (3, none)]) := by
    have r := CellRelation.rotate (d := 1) (β := circle) (α := circle) [.annulus 0 [(0, none)]]
      [.edge 0 1, .disc [(2, none)], .edge 4 2, .closedIn 0 3] (3, none) [(4, none), (1, none)]
    exact (chainClass_eq_smul isNodal_turned.1 (r.degree_eq (by simp [CellItem.rotationSign]))
      r).trans (by simp [CellItem.rotationSign, chains_one_smul])
  have h₂ : chainClass K 1 ([.annulus 0 [(0, none)], .edge 0 1, .disc [(3, none), (1, none)],
      .closedIn 0 3] : CellList circle circle) = chainClass K 1 ([.annulus 0 [(0, none)],
        .edge 0 1, .disc [(1, none), (3, none)], .closedIn 0 3] : CellList circle circle) := by
    have r := CellRelation.rotate (d := 1) (β := circle) (α := circle)
      [.annulus 0 [(0, none)], .edge 0 1] [.closedIn 0 3] (3, none) [(1, none)]
    exact (chainClass_eq_smul isNodal_turned.2.2.2 (r.degree_eq (by simp [CellItem.rotationSign]))
      r).trans (by simp [CellItem.rotationSign, chains_one_smul])
  simp [signedSum, Int.negOnePow_def, h₁, step _ _ isNodal_turned.2.1,
    step _ _ isNodal_turned.2.2.1, h₂]

/-- The source of the pairing. -/
abbrev pairingSource : OpenClosedBoundary Bool :=
  openBoundary ([] ++ (Disc.pairing true true).source)

/-- The target of the pairing. -/
abbrev pairingTarget : OpenClosedBoundary Bool :=
  openBoundary ([] ++ (Disc.pairing true true).target)

/-- If the identity of the circle were zero, so would the pairing of two intervals be: it is the
merging disc followed by the disc of one interval, which is an annulus followed by a cap. -/
theorem pairing_cell_eq_zero (h : 𝟙 (⟨circle⟩ : OpenClosed ℚ 1 Bool) = 0) :
    chainClass ℚ 1 ((Disc.pairing true true).cellBeside []) = 0 := by
  let cap' : CellList circle pairingTarget := [.disc [(0, none)], .closedIn 0 0]
  let counit : CellList loop pairingTarget := [.disc [(0, some true)], .openIn 0 0]
  let merge : CellList pairingSource loop :=
    [.disc [(0, some true), (1, some true), (2, some true)], .openOut 0 2,
      .openIn ⟨0, by decide⟩ 0, .openIn ⟨1, by decide⟩ 1]
  have hcap : cap'.IsNodal := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by simp [cap'],
      by simp [cap'], by simp [cap'], by simp [cap'], by simp [cap'], ?_, ?_,
      by simp [cap', CellList.closedInSlots, CellItem.closedInIndex]⟩
    · intro c a h
      obtain ⟨rfl, rfl⟩ : c = 0 ∧ a = 0 := by simpa [cap'] using h
      exact ⟨rfl, rfl⟩
    · intro a ha _
      simp [cap', CellList.slots, CellItem.word] at ha
      subst ha
      exact ⟨0, by decide, .refl _ _⟩
  have hcounit : counit.IsNodal := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by simp [counit],
      by simp [counit], by simp [counit], ?_, by simp [counit], by simp [counit], ?_,
      by simp [counit, CellList.closedInSlots, CellItem.closedInIndex]⟩
    · intro o a h
      obtain ⟨rfl, rfl⟩ : o = 0 ∧ a = 0 := by simpa [counit] using h
      exact ⟨rfl, rfl⟩
    · intro a ha h
      simp [counit, CellList.slots, CellItem.word] at ha
      subst ha
      exact absurd h (by decide)
  have hmerge : merge.IsNodal := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by simp [merge],
      by simp [merge], by simp [merge], ?_, ?_, by simp [merge], ?_,
      by simp [merge, CellList.closedInSlots, CellItem.closedInIndex]⟩
    · intro o a h
      have : o = ⟨0, by decide⟩ ∧ a = 0 ∨ o = ⟨1, by decide⟩ ∧ a = 1 := by simpa [merge] using h
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
    · intro o a h
      obtain ⟨rfl, rfl⟩ : o = 0 ∧ a = 2 := by simpa [merge] using h
      exact ⟨rfl, rfl⟩
    · intro a ha h
      simp [merge, CellList.slots, CellItem.word] at ha
      rcases ha with rfl | rfl | rfl <;> exact absurd h (by decide)
  -- the disc of one interval factors through the circle
  have hc : chainClass ℚ 1 counit = 0 := by
    have e : cellHom ℚ 1 annulusOne ≫ cellHom ℚ 1 cap' = cellHom ℚ 1 counit := by
      refine (glueChain_chainClass isNodal_annulusOne hcap).trans ?_
      rw [CellList.glueSum, show CellList.glueTerms 1 annulusOne cap' = [(0, counit)] from rfl]
      simp [signedSum]
    rw [← Category.comp_id (cellHom ℚ 1 annulusOne), h, Limits.comp_zero, Limits.zero_comp] at e
    exact e.symm
  -- so its composite with the merging disc is zero
  let pre : CellList pairingSource pairingTarget := [.disc [(1, some true)]]
  let post : CellList pairingSource pairingTarget :=
    [.openIn ⟨0, by decide⟩ 0, .openIn ⟨1, by decide⟩ 2]
  have hl : chainClass ℚ 1 (pre ++ .disc [(0, some true), (2, some true), (4, some true)] ::
      .edge 1 4 :: post) = 0 := by
    have e := glueChain_chainClass (K := ℚ) (d := 1) hmerge hcounit
    rw [hc, map_zero, CellList.glueSum, show CellList.glueTerms 1 merge counit =
      [(0, pre ++ .disc [(0, some true), (2, some true), (4, some true)] :: .edge 1 4 :: post)]
        from rfl] at e
    simpa [signedSum, chains_one_smul] using e.symm
  have s₀ : CellList.IsNodal (pre ++ .disc [(0, some true), (2, some true), (4, some true)] ::
      .edge 1 4 :: post) :=
    (CellList.isNodal_glueTerms hmerge hcounit 1 (t := (0, _)) (by
      rw [show CellList.glueTerms 1 merge counit = [(0, pre ++ .disc [(0, some true),
        (2, some true), (4, some true)] :: .edge 1 4 :: post)] from rfl]; simp))
  -- moving and turning its items leaves the pairing
  have r₁ := CellRelation.exchange (d := 1) pre post
    (.disc [(0, some true), (2, some true), (4, some true)]) (.edge 1 4)
  have s₁ := r₁.isNodal s₀ (Units.ne_zero _)
  have r₂ := CellRelation.reverse (d := 1) pre
    (.disc [(0, some true), (2, some true), (4, some true)] :: post) 1 4
  have s₂ := r₂.isNodal s₁ (Units.ne_zero _)
  have r₃ := CellRelation.rotate (d := 1) (pre ++ [.edge 4 1]) post (0, some true)
    [(2, some true), (4, some true)]
  have s₃ := r₃.isNodal (l := _) s₂ (by simp [CellItem.rotationSign])
  have r₄ := CellRelation.rotate (d := 1) (pre ++ [.edge 4 1]) post (2, some true)
    [(4, some true), (0, some true)]
  have s₄ := r₄.isNodal (l := _) s₃ (by simp [CellItem.rotationSign])
  have r₅ := CellRelation.absorbUnit (d := 1) (α := pairingSource) (β := pairingTarget) [] post
    4 1 (some true) (some true) (0, some true) (2, some true) rfl rfl
  have s₅ := r₅.isNodal s₄ one_ne_zero
  rw [chainClass_eq_smul s₀ (r₁.degree_eq (Units.ne_zero _)) r₁,
    chainClass_eq_smul s₁ (r₂.degree_eq (Units.ne_zero _)) r₂] at hl
  erw [chainClass_eq_smul s₂ (r₃.degree_eq (by simp [CellItem.rotationSign])) r₃,
    chainClass_eq_smul s₃ (r₄.degree_eq (by simp [CellItem.rotationSign])) r₄,
    chainClass_eq_smul s₄ (r₅.degree_eq one_ne_zero) r₅] at hl
  rw [show (Disc.pairing true true).cellBeside [] =
    ([] ++ .disc [(0, some true), (2, some true)] :: post : CellList pairingSource
      pairingTarget).map (CellItem.mapSlots (· + 1)) from rfl,
    chainClass_map_mapSlots_of_injOn s₅ fun a _ b _ => by simp]
  simpa [CellItem.rotationSign, smul_smul, Int.negOnePow_def, chains_one_smul] using hl

/-- With `d = 1` and over `ℚ` the identities of an interval and of a circle are not zero: the
theory of the cohomology of the circle sees the first, and the second is a factor of the pairing of
two intervals, which that theory sends to its trace. -/
theorem id_ne_zero_dim_one :
    𝟙 (⟨loop⟩ : OpenClosed ℚ 1 Bool) ≠ 0 ∧ 𝟙 (⟨circle⟩ : OpenClosed ℚ 1 Bool) ≠ 0 := by
  let Φ := CircleCohomology.circle ℚ Bool
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine ExtendedSanity.circle_gen_ne_zero ℚ (true, true) ?_
    have hv := valueChains_relabelling Φ rfl rfl (BoundaryIso.refl loop)
      (ExteriorAlgebra.ι ℚ (CircleCohomology.gen ℚ [(true, true)] 0))
    erw [show chainClass ℚ 1 (CellList.relabelling loop loop (Equiv.refl _) (Equiv.refl _)) = 0
      from h, map_zero, LinearMap.zero_apply] at hv
    erw [show (BoundaryIso.refl loop).intervalPerm = IntervalPerm.ofEq rfl from
      IntervalPerm.ext_val fun _ => rfl] at hv
    exact (Φ.perm_ofEq_self _ _).symm.trans hv.symm
  · have hg := valueChains_cellBeside Φ (Disc.pairing true true) []
      (ExteriorAlgebra.ι ℚ (CircleCohomology.gen ℚ [(true, true), (true, true)] 0))
    erw [pairing_cell_eq_zero h, map_zero, LinearMap.zero_apply,
      ExtendedSanity.circle_pairing ℚ true true,
      show (Disc.pairing true true).weight = 1 from rfl, one_smul] at hg
    exact one_ne_zero (α := CircleCohomology.Value ℚ ([] : List (Bool × Bool)))
      ((Φ.perm_ofEq_self _ _).symm.trans hg.symm)

/-- A union has the closed and the open boundaries of both, and each open boundary keeps its
branes. -/
theorem tensorObj_boundaries (K L : Type) [Field K] [CharZero K] (d : ℤ) (X Y : OpenClosed K d L) :
    (tensorObj (R := K) X Y).boundary.numClosed = X.boundary.numClosed + Y.boundary.numClosed ∧
      (tensorObj (R := K) X Y).boundary.numOpen = X.boundary.numOpen + Y.boundary.numOpen ∧
      (∀ o, (tensorObj (R := K) X Y).boundary.src (Fin.castAdd _ o) = X.boundary.src o ∧
        (tensorObj (R := K) X Y).boundary.tgt (Fin.castAdd _ o) = X.boundary.tgt o) ∧
      ∀ o, (tensorObj (R := K) X Y).boundary.src (Fin.natAdd _ o) = Y.boundary.src o ∧
        (tensorObj (R := K) X Y).boundary.tgt (Fin.natAdd _ o) = Y.boundary.tgt o :=
  ⟨rfl, rfl, fun o => ⟨(Fin.addCases_left (motive := fun _ => L)
        (left := X.boundary.src) (right := Y.boundary.src) o :),
      (Fin.addCases_left (motive := fun _ => L)
        (left := X.boundary.tgt) (right := Y.boundary.tgt) o :)⟩,
    fun o => ⟨(Fin.addCases_right (motive := fun _ => L)
        (left := X.boundary.src) (right := Y.boundary.src) o :),
      (Fin.addCases_right (motive := fun _ => L)
        (left := X.boundary.tgt) (right := Y.boundary.tgt) o :)⟩⟩

/-- Disjoint union keeps the subcategory `O_Λ` of open boundary types and the subcategory `C` of
closed ones, the numbers `n` of circles, which are added. -/
theorem subcategories_union (K L : Type) [Field K] [CharZero K] (d : ℤ) :
    (∀ X Y : OpenClosed K d L, OpenClosed.hasNoClosed K d L X → OpenClosed.hasNoClosed K d L Y →
        OpenClosed.hasNoClosed K d L (tensorObj (R := K) X Y)) ∧
      ∀ m n : ℕ,
        tensorObj (R := K) (⟨⟨m, 0, Fin.elim0, Fin.elim0⟩⟩ : OpenClosed K d L)
          ⟨⟨n, 0, Fin.elim0, Fin.elim0⟩⟩ = ⟨⟨m + n, 0, Fin.elim0, Fin.elim0⟩⟩ := by
  refine ⟨OpenClosed.hasNoClosed_tensorObj, fun m n => ?_⟩
  show (⟨_⟩ : OpenClosed K d L) = _
  exact congrArg (OpenClosed.mk (K := K) (d := d)) (congrArg₂ (OpenClosedBoundary.mk (m + n) 0)
    (funext fun i => i.elim0) (funext fun i => i.elim0))

/-- The union of two identities is the identity of the union, and for `d = 0` it is not zero. -/
theorem union_id_ne_zero (X Y : OpenClosed ℚ 0 Bool) :
    tensorHom (R := ℚ) (𝟙 X) (𝟙 Y) = 𝟙 (tensorObj (R := ℚ) X Y) ∧
      tensorHom (R := ℚ) (𝟙 X) (𝟙 Y) ≠ 0 :=
  ⟨tensorHom_id X Y, fun h => id_ne_zero _ ((tensorHom_id X Y).symm.trans h)⟩

/-- Between open types the complexes of `O_Λ` are those of `OC_Λ`. -/
theorem open_complex (K : Type) [Field K] [CharZero K] (d : ℤ) (X Y : Open K d Bool) (f : X ⟶ Y) :
    (ChainDGCategory.d (R := K) X Y f).hom = boundaryChain K d _ _ f.hom :=
  rfl

/-- As in the moduli space of discs with four marked points, which is connected and not empty, the
two nodal discs are homologous but neither is a boundary: for `d = 0` over `ℚ` the homology of
degree zero is not zero. -/
theorem nodal_homologous_not_boundary :
    ChainDGCategory.d (⟨fourBranes⟩ : OpenClosed ℚ 0 (Fin 4)) ⟨noBranes⟩
        (chainClass ℚ 0 nodalA) = 0 ∧
      (∃ x, ChainDGCategory.d (⟨fourBranes⟩ : OpenClosed ℚ 0 (Fin 4)) ⟨noBranes⟩ x =
        chainClass ℚ 0 nodalB - chainClass ℚ 0 nodalA) ∧
      ∀ x, ChainDGCategory.d (⟨fourBranes⟩ : OpenClosed ℚ 0 (Fin 4)) ⟨noBranes⟩ x ≠
        chainClass ℚ 0 nodalA := by
  have hs : nodalA.IsNodal := (CellList.isNodal_boundaryTerms 0 isNodal_squareDisc
    (t := (5 + 0 * 2, nodalA)) (by rw [boundaryTerms_squareDisc]; exact List.mem_cons_self ..)).1
  refine ⟨?_, ⟨_, d_square ℚ 0⟩, fun x hx => ?_⟩
  · refine (boundaryChain_chainClass hs).trans ?_
    rw [CellList.boundarySum, show CellList.boundaryTerms 0 nodalA = [] from rfl, signedSum_nil]
  have hd : pointChainCount ℚ fourBranes noBranes ∘ₗ boundaryChain ℚ 0 fourBranes noBranes = 0 :=
    surfaceChains_ext fun l hl => by
      rw [LinearMap.comp_apply, boundaryChain_chainClass hl,
        pointChainCount_boundarySum rfl hl, LinearMap.zero_apply]
  have h := (congrArg (pointChainCount ℚ fourBranes noBranes) hx).symm.trans
    (DFunLike.congr_fun hd x)
  rw [pointChainCount_chainClass hs] at h
  exact one_ne_zero ((if_pos rfl).symm.trans h)

end ChainFactorization.OpenClosedTests

/-! ### The annuli between two circles

Without branes a surface from a circle to a circle has no free boundary.  For `d = 4` the surfaces of
positive genus have negative degrees, and those of degree at least zero are the annuli. -/

namespace Supplements.OpenClosedSanity

open CategoryTheory ChainFactorization
open CellList (boundaryChain)

/-- One circle, without branes. -/
abbrev one : OpenClosedBoundary Empty := ⟨1, 0, Fin.elim0, Fin.elim0⟩

/-- An item of a surface from a circle to a circle without branes. -/
abbrev Item := CellItem Empty (Fin 1) (Fin 1) (Fin 0) (Fin 0)

/-- The degree of an item for `d = 4` less twice its slots, each end counting against a slot. -/
def excess (x : Item) : ℤ := x.degree 4 - 2 * (x.word.length - x.ends.length)

section

variable {l : CellList one one}

/-- A surface has as many ends as slots, so its degree is the sum of the excesses. -/
theorem degree_eq_sum_excess (hl : l.IsNodal) : l.degree 4 = (l.map excess).sum := by
  have h := hl.ends_perm.length_eq
  rw [CellList.slots, List.length_map] at h
  have key (l : List Item) : (l.map excess).sum = (l.map (CellItem.degree 4)).sum -
      2 * ((l.flatMap CellItem.word).length - (l.flatMap CellItem.ends).length : ℤ) := by
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.map_cons, List.sum_cons, ih, excess, List.flatMap_cons, List.length_append]
      push_cast
      ring
  rw [key, h, sub_self, mul_zero, sub_zero]
  rfl

/-- There are no branes. -/
theorem label_eq_none (x : Option Empty) : x = none := by
  cases x with
  | none => rfl
  | some a => exact a.elim

/-- A slot has the marked point of the incoming circle or an edge. -/
theorem end_cases (hl : l.IsNodal) {a : ℕ} (ha : a ∈ l.slots) :
    CellItem.closedIn 0 a ∈ l ∨ ∃ b, CellItem.edge a b ∈ l ∨ CellItem.edge b a ∈ l := by
  obtain ⟨x, hx, hax⟩ := hl.exists_end ha
  cases x with
  | closedIn c b =>
    obtain rfl : a = b := by simpa [CellItem.ends] using hax
    obtain rfl : c = 0 := Subsingleton.elim _ _
    exact .inl hx
  | edge b c =>
    obtain rfl | rfl : a = b ∨ a = c := by simpa [CellItem.ends] using hax
    exacts [.inr ⟨_, .inl hx⟩, .inr ⟨_, .inr hx⟩]
  | openIn o => exact o.elim0
  | openOut o => exact o.elim0
  | _ => simp [CellItem.ends] at hax

/-- A boundary circle that is met by one or two slots contains the marked point. -/
theorem closedIn_of_period (hl : l.IsNodal) {a : ℕ} (ha : a ∈ l.slots)
    (h : l.faceStep (l.faceStep a) = a) :
    CellItem.closedIn 0 a ∈ l ∨ CellItem.closedIn 0 (l.faceStep a) ∈ l := by
  obtain ⟨b, hb, i, hi⟩ := hl.closed_face a ha (label_eq_none _)
  obtain ⟨c, hc⟩ := CellList.mem_closedInSlots.1 hb
  obtain rfl : c = 0 := Subsingleton.elim _ _
  rcases Equiv.Perm.zpow_apply_eq_of_apply_apply_eq_self h i with h' | h'
  · exact .inl (h' ▸ hi ▸ hc)
  · exact .inr (h' ▸ hi ▸ hc)

/-- The incoming circle has one marked point. -/
theorem closedIn_unique (hl : l.IsNodal) {a b : ℕ} (ha : CellItem.closedIn 0 a ∈ l)
    (hb : CellItem.closedIn 0 b ∈ l) : a = b := by
  have h := hl.closedIn_perm.length_eq
  rw [List.length_map, List.length_finRange] at h
  obtain ⟨z, hz⟩ := List.length_eq_one_iff.1 h
  have ha' : ((0 : Fin 1), a) ∈ l.filterMap CellItem.closedInIndex :=
    List.mem_filterMap.2 ⟨_, ha, rfl⟩
  have hb' : ((0 : Fin 1), b) ∈ l.filterMap CellItem.closedInIndex :=
    List.mem_filterMap.2 ⟨_, hb, rfl⟩
  rw [hz, List.mem_singleton] at ha' hb'
  exact congrArg Prod.snd (ha'.trans hb'.symm)

/-- The outgoing circle is the boundary of an annulus. -/
theorem exists_annulus (hl : l.IsNodal) : ∃ p t, CellItem.annulus 0 ((p, none) :: t) ∈ l := by
  have h : (0 : Fin 1) ∈ l.filterMap CellItem.annulusIndex :=
    hl.annulus_perm.mem_iff.2 (List.mem_finRange _)
  obtain ⟨x, hx, h⟩ := List.mem_filterMap.1 h
  cases x with
  | annulus c w =>
    obtain rfl : c = 0 := Subsingleton.elim _ _
    rcases w with _ | ⟨⟨p, x⟩, t⟩
    · exact absurd rfl (hl.annulus_ne_nil _ _ hx)
    · obtain rfl := label_eq_none x
      exact ⟨p, t, hx⟩
  | _ => simp [CellItem.annulusIndex] at h

/-- The slots of an item are slots. -/
theorem mem_slots {x : Item} (hx : x ∈ l) {a : ℕ} (ha : a ∈ x.word.map Prod.fst) :
    a ∈ l.slots := by
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
  exact List.mem_map_of_mem (List.mem_flatMap.2 ⟨x, hx, hz⟩)

/-- Items that share a slot are equal. -/
theorem eq_of_mem_word' (hl : l.IsNodal) {x y : Item} (hx : x ∈ l) (hy : y ∈ l) {a : ℕ}
    (hxa : a ∈ x.word.map Prod.fst) (hya : a ∈ y.word.map Prod.fst) : x = y :=
  eq_of_mem_word (by simpa [CellList.slots, List.map_flatMap] using hl.nodup_slots) hx hy hxa hya

/-- An edge joins two different slots. -/
theorem edge_ne (hl : l.IsNodal) {a b : ℕ} (h : CellItem.edge a b ∈ l) : a ≠ b := by
  rintro rfl
  obtain ⟨A, B, rfl⟩ := List.append_of_mem h
  have := hl.nodup_ends
  simp [List.nodup_append, CellItem.ends] at this

/-- A small disc has one slot and faces the first slot of the annulus. -/
theorem small_disc (hl : l.IsSurface) {w : List (ℕ × Option Empty)} (hw : CellItem.disc w ∈ l)
    (h2 : w.length ≤ 2) : ∃ c p t, w = [(c, none)] ∧ CellItem.annulus 0 ((p, none) :: t) ∈ l ∧
      (CellItem.edge c p ∈ l ∨ CellItem.edge p c ∈ l) := by
  have hn := hl.toIsNodal
  rcases w with _ | ⟨⟨c, x⟩, _ | ⟨⟨b, y⟩, _ | _⟩⟩
  · exact absurd rfl (hn.disc_ne_nil _ hw)
  · obtain rfl := label_eq_none x
    have hc : c ∈ l.slots := mem_slots hw (by simp [CellItem.word])
    have hnext : l.next c = c := by
      rw [CellList.next_apply_of_mem_word hn.nodup_slots hw (by simp [CellItem.word])]
      simp [CellItem.word]
    rcases end_cases hn hc with h | ⟨a, h⟩
    · obtain ⟨p, t, hp⟩ := exists_annulus hn
      have hps : p ∈ ((CellItem.annulus 0 ((p, none) :: t) : Item)).word.map Prod.fst := by
        simp [CellItem.word]
      obtain ⟨b, hb, hpb⟩ := hn.closed_face p (mem_slots hp hps) (label_eq_none _)
      obtain ⟨k, hk⟩ := CellList.mem_closedInSlots.1 hb
      obtain rfl : k = 0 := Subsingleton.elim _ _
      obtain rfl := closedIn_unique hn hk h
      have hfix : l.faceStep b = b := by
        rw [CellList.faceStep, Equiv.Perm.mul_apply, hnext]
        exact hn.opposite_eq_self h rfl
      obtain ⟨i, hi⟩ := hpb.symm
      rw [Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hfix] at hi
      have := eq_of_mem_word' hn hw hp (a := b) (by simp [CellItem.word]) (hi ▸ hps)
      cases this
    · rcases hl.stable _ hw (Nat.lt_succ_of_le h2) a c h.symm (by simp) with h' | ⟨-, k, ⟨p, x⟩, t, hq, h'⟩
      · obtain rfl : a = c := by simpa using h'
        exact absurd rfl (h.elim (edge_ne hn) (edge_ne hn))
      · obtain rfl : k = 0 := Subsingleton.elim _ _
        obtain rfl := label_eq_none x
        obtain rfl : p = a := h'
        exact ⟨c, p, t, rfl, hq, h⟩
  · have hc : c ∈ l.slots := mem_slots hw (by simp [CellItem.word])
    have hb : b ∈ l.slots := mem_slots hw (by simp [CellItem.word])
    have hcb : c ≠ b := by
      have h := hn.nodup_slots
      rintro rfl
      obtain ⟨A, B, rfl⟩ := List.append_of_mem hw
      simp [CellList.slots, List.nodup_append, CellItem.word] at h
    -- an edge at one of the slots leads to the other
    have key {u v : ℕ} (hu : u ∈ [c, b]) (h : CellItem.edge u v ∈ l ∨ CellItem.edge v u ∈ l) :
        v ∈ [c, b] ∧ u ≠ v := by
      refine ⟨?_, h.elim (edge_ne hn) fun h => (edge_ne hn h).symm⟩
      simpa using hl.stable _ hw (Nat.lt_succ_of_le h2) v u h.symm (by simpa using hu)
    have hcc : CellItem.closedIn 0 c ∉ l := fun h => by
      rcases end_cases hn hb with h' | ⟨z, h'⟩
      · exact hcb (closedIn_unique hn h h')
      · obtain ⟨hz, hne⟩ := key (by simp) h'
        obtain rfl : z = c := by simpa [hne.symm] using hz
        rcases h' with h' | h' <;>
          exact absurd (hn.eq_of_mem_ends h h' (a := z) (by simp [CellItem.ends])
            (by simp [CellItem.ends])) (by simp)
    obtain h | ⟨z, h⟩ := end_cases hn hc
    · exact absurd h hcc
    obtain ⟨hz, hne⟩ := key (by simp) h
    obtain rfl : z = b := by simpa [hne.symm] using hz
    have hface : l.faceStep c = c := by
      rw [CellList.faceStep, Equiv.Perm.mul_apply,
        CellList.next_apply_of_mem_word hn.nodup_slots hw (by simp [CellItem.word])]
      have : ((CellItem.disc [(c, x), (z, y)] : Item).word.map Prod.fst).formPerm c = z := by
        simp [CellItem.word]
      rw [this]
      exact h.elim (fun h => (hn.opposite_edge h).2) fun h => (hn.opposite_edge h).1
    have := closedIn_of_period hn hc (by rw [hface, hface])
    rw [hface, or_self] at this
    exact absurd this hcc
  · simp at h2

/-- Discs with three slots or more lower the excess by two at least, edges keep it. -/
theorem sum_excess_le {g : List Item} (h : ∀ x ∈ g, (∃ w, x = .disc w ∧ 3 ≤ w.length) ∨
    ∃ a b, x = .edge a b) : (g.map excess).sum ≤ 0 ∧
      (-2 < (g.map excess).sum → ∀ x ∈ g, ∃ a b, x = .edge a b) := by
  induction g with
  | nil => simp
  | cons x g ih =>
    obtain ⟨h₁, h₂⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [List.map_cons, List.sum_cons]
    rcases h x List.mem_cons_self with ⟨w, rfl, hw⟩ | ⟨a, b, rfl⟩
    · have : excess (.disc w) ≤ -2 := by
        simp only [excess, CellItem.degree, CellItem.cellDim, CellItem.detCount, CellItem.word,
          CellItem.ends, List.length_nil]
        omega
      exact ⟨by omega, fun h => by omega⟩
    · have : excess (.edge a b) = 0 := by
        simp [excess, CellItem.degree, CellItem.cellDim, CellItem.detCount, CellItem.word,
          CellItem.ends]
      refine ⟨by omega, fun h y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      exacts [⟨a, b, rfl⟩, h₂ (by omega) y hy]

/-- A list of edges has no slots and twice as many ends as edges. -/
theorem length_edges {g : List Item} (h : ∀ x ∈ g, ∃ a b, x = CellItem.edge a b) :
    (g.flatMap CellItem.word).length = 0 ∧ (g.flatMap CellItem.ends).length = 2 * g.length ∧
      (g.map excess).sum = 0 := by
  induction g with
  | nil => simp
  | cons x g ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    obtain ⟨a, b, rfl⟩ := h x List.mem_cons_self
    refine ⟨by simpa [CellItem.word] using h₁, ?_, ?_⟩
    · rw [List.flatMap_cons, List.length_append, h₂]
      simp [CellItem.ends]
      ring
    · rw [List.map_cons, List.sum_cons, h₃]
      simp [excess, CellItem.degree, CellItem.cellDim, CellItem.detCount, CellItem.word,
        CellItem.ends]

/-- For `d = 4` the surfaces of degree at least zero are the annuli. -/
theorem perm_annulus (hl : l.IsSurface) (h0 : 0 ≤ l.degree 4) :
    (∃ a, l.Perm [.annulus 0 [(a, none)], .closedIn 0 a]) ∨ ∃ a b c e,
      (e = .edge a c ∨ e = .edge c a) ∧
        l.Perm [.annulus 0 [(a, none), (b, none)], .disc [(c, none)], e, .closedIn 0 b] := by
  have hn := hl.toIsNodal
  obtain ⟨p, t, hp⟩ := exists_annulus hn
  obtain ⟨b, hb⟩ : ∃ b, CellItem.closedIn 0 b ∈ l := by
    obtain ⟨b, hb, -⟩ := hn.closed_face p (mem_slots hp (by simp [CellItem.word]))
      (label_eq_none _)
    obtain ⟨k, hk⟩ := CellList.mem_closedInSlots.1 hb
    obtain rfl : k = 0 := Subsingleton.elim _ _
    exact ⟨b, hk⟩
  obtain ⟨g, hg⟩ : ∃ g, l.Perm (.annulus 0 ((p, none) :: t) :: .closedIn 0 b :: g) := by
    obtain ⟨A, B, rfl⟩ := List.append_of_mem hp
    have h : CellItem.closedIn 0 b ∈ A ++ B := by
      simpa [List.mem_append] using hb
    obtain ⟨A', B', h⟩ := List.append_of_mem h
    exact ⟨A' ++ B', List.perm_middle.trans (.cons _ (by rw [h]; exact List.perm_middle))⟩
  have hn' := hn.of_perm hg
  -- the other items are discs and edges
  have hitem : ∀ x ∈ g, (∃ w, x = CellItem.disc w) ∨ ∃ a b, x = .edge a b := fun x hx => by
    have h₁ := hn'.annulus_perm.length_eq
    have h₂ := hn'.closedIn_perm.length_eq
    simp [CellItem.annulusIndex, CellItem.closedInIndex, List.filterMap_cons] at h₁ h₂
    cases x with
    | freeDisc a => exact a.elim
    | disc w => exact .inl ⟨w, rfl⟩
    | edge a b => exact .inr ⟨a, b, rfl⟩
    | openIn o => exact o.elim0
    | openOut o => exact o.elim0
    | annulus c w => exact absurd (h₁ _ hx) (by simp)
    | closedIn c a => exact absurd (h₂ _ hx) (by simp)
  have hdeg : l.degree 4 = -t.length + (g.map excess).sum := by
    rw [degree_eq_sum_excess hn, (hg.map excess).sum_eq, List.map_cons, List.map_cons,
      List.sum_cons, List.sum_cons]
    simp [excess, CellItem.degree, CellItem.cellDim, CellItem.detCount, CellItem.word,
      CellItem.ends]
    ring
  have hlen := hn'.ends_perm.length_eq
  simp only [CellList.slots, List.length_map, List.flatMap_cons, List.length_append] at hlen
  by_cases hsm : ∃ w, CellItem.disc w ∈ g ∧ w.length ≤ 2
  · obtain ⟨w, hw, h2⟩ := hsm
    have facing {w} (hw : CellItem.disc w ∈ g) (h2 : w.length ≤ 2) :
        ∃ c e, w = [(c, none)] ∧ (e = .edge p c ∨ e = .edge c p) ∧ e ∈ g := by
      obtain ⟨c, p', t', rfl, hp', he⟩ := small_disc hl (hg.mem_iff.2 (by simp [hw])) h2
      obtain rfl : p' = p := by
        rcases List.mem_cons.1 (hg.mem_iff.1 hp') with h | h
        · simp only [CellItem.annulus.injEq, List.cons.injEq, Prod.mk.injEq] at h
          exact h.2.1.1
        · rcases List.mem_cons.1 h with h | h
          · cases h
          · rcases hitem _ h with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
      rcases he with he | he
      · exact ⟨c, _, rfl, .inr rfl, by simpa using hg.mem_iff.1 he⟩
      · exact ⟨c, _, rfl, .inl rfl, by simpa using hg.mem_iff.1 he⟩
    obtain ⟨c, e, rfl, he, heg⟩ := facing hw h2
    obtain ⟨g', hg'⟩ : ∃ g', g.Perm (.disc [(c, none)] :: e :: g') := by
      obtain ⟨A, B, rfl⟩ := List.append_of_mem hw
      have h : e ∈ A ++ B := by
        rcases he with rfl | rfl <;> simpa [List.mem_append] using heg
      obtain ⟨A', B', h⟩ := List.append_of_mem h
      exact ⟨A' ++ B', List.perm_middle.trans (.cons _ (by rw [h]; exact List.perm_middle))⟩
    have hl' := hg.trans ((hg'.cons _).cons _)
    have hn'' := hn.of_perm hl'
    have hbig : ∀ x ∈ g', (∃ w, x = CellItem.disc w ∧ 3 ≤ w.length) ∨ ∃ a b, x = .edge a b :=
      fun x hx => (hitem x (hg'.mem_iff.2 (by simp [hx]))).imp_left fun ⟨w, h⟩ => ⟨w, h, by
        subst h
        by_contra h3
        obtain ⟨c', e', rfl, he', heg'⟩ := facing (w := w) (hg'.mem_iff.2 (by simp [hx])) (by omega)
        have hee : e = e' := hn.eq_of_mem_ends (a := p) (hg.mem_iff.2 (by simp [heg]))
          (hg.mem_iff.2 (by simp [heg'])) (by rcases he with rfl | rfl <;> simp [CellItem.ends])
          (by rcases he' with rfl | rfl <;> simp [CellItem.ends])
        have hcc : c = c' := by
          rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> simp_all
        subst hcc
        obtain ⟨A, B, rfl⟩ := List.append_of_mem hx
        simpa [CellList.slots, CellItem.word, List.nodup_cons, List.nodup_append] using
          hn''.nodup_slots⟩
    have hpc : CellItem.edge p c ∈ l ∨ CellItem.edge c p ∈ l := by
      rcases he with rfl | rfl
      exacts [.inl (hg.mem_iff.2 (by simp [heg])), .inr (hg.mem_iff.2 (by simp [heg]))]
    have hopp : l.opposite p = c ∧ l.opposite c = p :=
      hpc.elim hn.opposite_edge fun h => (hn.opposite_edge h).symm
    have hnot : CellItem.closedIn 0 p ∉ l ∧ CellItem.closedIn 0 c ∉ l := by
      constructor <;> intro h <;> rcases hpc with h' | h' <;>
        exact absurd (hn.eq_of_mem_ends h h' (List.mem_singleton_self _)
          (by simp [CellItem.ends])) (by simp)
    have hnc : l.next c = c := by
      rw [CellList.next_apply_of_mem_word hn.nodup_slots (hg.mem_iff.2 (by simp [hw]))
        (x := .disc [(c, none)]) (by simp [CellItem.word])]
      simp [CellItem.word]
    have ht : t ≠ [] := by
      rintro rfl
      have hnp : l.next p = p := by
        rw [CellList.next_apply_of_mem_word hn.nodup_slots hp (by simp [CellItem.word])]
        simp [CellItem.word]
      have hf : l.faceStep p = c ∧ l.faceStep c = p := by
        simp [CellList.faceStep, hnp, hnc, hopp]
      have := closedIn_of_period hn (a := p) (mem_slots hp (by simp [CellItem.word]))
        (by rw [hf.1, hf.2])
      rw [hf.1] at this
      exact this.elim hnot.1 hnot.2
    have ht := List.length_pos_iff.2 ht
    have hsum : (g.map excess).sum = 2 + (g'.map excess).sum := by
      rw [(hg'.map excess).sum_eq, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
      rcases he with rfl | rfl <;> simp [excess, CellItem.degree, CellItem.cellDim,
        CellItem.detCount, CellItem.word, CellItem.ends]
    obtain ⟨h₁, h₂⟩ := sum_excess_le hbig
    obtain ⟨h₃, h₄, -⟩ := length_edges (h₂ (by omega))
    have hlen := hn''.ends_perm.length_eq
    simp only [CellList.slots, List.length_map, List.flatMap_cons, List.length_append, h₃,
      h₄] at hlen
    have he2 : e.ends.length = 2 ∧ e.word.length = 0 := by
      rcases he with rfl | rfl <;> exact ⟨rfl, rfl⟩
    rw [he2.1, he2.2] at hlen
    simp only [CellItem.word, CellItem.ends, List.length_cons, List.length_nil] at hlen
    obtain rfl : g' = [] := List.length_eq_zero_iff.1 (by omega)
    obtain ⟨⟨q, x⟩, rfl⟩ := List.length_eq_one_iff.1 (show t.length = 1 by omega)
    obtain rfl := label_eq_none x
    obtain rfl : b = q := by
      have h := hn''.end_mem_slots (x := .closedIn 0 b) (by simp) (a := b) (by simp [CellItem.ends])
      have hbp : b ≠ p := fun h => hnot.1 (h ▸ hb)
      have hbc : b ≠ c := fun h => hnot.2 (h ▸ hb)
      rcases he with rfl | rfl <;> simpa [CellList.slots, CellItem.word, hbp, hbc] using h
    exact .inr ⟨p, b, c, e, he, hl'.trans
      (.cons _ ((List.Perm.swap _ _ _).trans (.cons _ (.swap _ _ _))))⟩
  · have hbig : ∀ x ∈ g, (∃ w, x = CellItem.disc w ∧ 3 ≤ w.length) ∨ ∃ a b, x = .edge a b :=
      fun x hx => (hitem x hx).imp_left fun ⟨w, h⟩ => ⟨w, h, by
        by_contra h3
        exact hsm ⟨w, h ▸ hx, by omega⟩⟩
    obtain ⟨h₁, h₂⟩ := sum_excess_le hbig
    obtain ⟨h₃, h₄, -⟩ := length_edges (h₂ (by omega))
    obtain rfl : t = [] := List.length_eq_zero_iff.1 (by omega)
    rw [h₃, h₄] at hlen
    simp [CellItem.word, CellItem.ends] at hlen
    subst hlen
    obtain rfl : b = p := by
      have := hn'.end_mem_slots (x := .closedIn 0 b) (by simp) (a := b) (by simp [CellItem.ends])
      simpa [CellList.slots, CellItem.word] using this
    exact .inl ⟨_, hg⟩

end

variable (K : Type) [Field K] [CharZero K]

/-- The thin annulus. -/
abbrev thin : CellList one one := [.annulus 0 [(1, none)], .closedIn 0 1]

/-- The thin annulus turning once: a free slot faces the marked point of the outgoing circle. -/
abbrev turn : CellList one one :=
  [.annulus 0 [(0, none), (1, none)], .disc [(2, none)], .edge 0 2, .closedIn 0 1]

variable {K} in
omit [CharZero K] in
/-- A surface of degree at least zero is, up to orientation, the thin annulus or the turning one. -/
theorem upToSign_of_nonneg {l : CellList one one} (hl : l.IsSurface) (h0 : 0 ≤ l.degree 4) :
    UpToSign K 4 l thin ∧ l.degree 4 = 0 ∨ UpToSign K 4 l turn ∧ l.degree 4 = 1 := by
  rcases perm_annulus hl h0 with ⟨a, p⟩ | ⟨a, b, c, e, he, p⟩
  · have h := UpToSign.of_perm (K := K) (d := 4) hl.toIsNodal p
    refine .inl ⟨h.trans (UpToSign.of_rename h.1 (f := fun _ => 1) ?_), ?_⟩
    · simp [CellList.slots, CellItem.word]
    · rw [CellList.degree, (p.map _).sum_eq]
      simp [CellItem.degree, CellItem.cellDim, CellItem.detCount]
  · have h := UpToSign.of_perm (K := K) (d := 4) hl.toIsNodal p
    have hn := h.1.nodup_slots
    have hab : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
      rcases he with rfl | rfl <;> simp [CellList.slots, CellItem.word] at hn <;> tauto
    have h' : UpToSign K 4 l [.annulus 0 [(a, none), (b, none)], .disc [(c, none)], .edge a c,
        .closedIn 0 b] := by
      rcases he with rfl | rfl
      · exact h
      · exact h.trans (UpToSign.of_relation (c := (4 : ℤ).negOnePow) h.1 (CellRelation.reverse
          [.annulus 0 [(a, none), (b, none)], .disc [(c, none)]] [.closedIn 0 b] c a))
    refine .inr ⟨h'.trans ?_, ?_⟩
    · have := UpToSign.of_rename (K := K) (d := 4) h'.1
        (f := fun x => if x = a then 0 else if x = b then 1 else 2)
        (by simp [CellList.slots, CellItem.word, hab, hab.1.symm, hab.2.1.symm, hab.2.2.symm])
      simpa [CellItem.mapSlots, hab, hab.1.symm, hab.2.1.symm, hab.2.2.symm] using this
    · rw [CellList.degree, (p.map _).sum_eq]
      rcases he with rfl | rfl <;>
        simp [CellItem.degree, CellItem.cellDim, CellItem.detCount]

/-- Of the items of a surface only the annulus has odd degree for `d = 4`. -/
def IsRigid (l : CellList one one) : Prop :=
  ∀ x ∈ l, Odd (x.degree 4) → x.annulusIndex = some 0

/-- No change of presentation of a rigid surface changes its sign. -/
theorem isRigid_relation {l l' : CellList one one} {c : ℤ} (hl : l.IsSurface)
    (h : CellRelation 4 l c l') : (IsRigid l ↔ IsRigid l') ∧ (IsRigid l → c = 1) := by
  rcases (ChainFactorization.SurfaceCellsSanity.relation_iff_of_isSurface hl).1 h with
    ⟨f, rfl, rfl⟩ | ⟨A, B, x, y, rfl, rfl, rfl⟩ | ⟨A, B, x, t, rfl, rfl, rfl⟩ |
    ⟨A, B, a, b, rfl, rfl, rfl⟩
  · refine ⟨?_, fun _ => rfl⟩
    simp only [IsRigid, List.forall_mem_map, CellItem.degree_mapSlots]
    refine forall₂_congr fun x hx => ?_
    cases x <;> simp [CellItem.mapSlots, CellItem.annulusIndex]
  · refine ⟨by simp only [IsRigid, List.forall_mem_append, List.forall_mem_cons]; tauto,
      fun h => ?_⟩
    by_contra hc
    have hodd : Odd (x.degree 4 * y.degree 4) := by
      by_contra he
      rw [Int.not_odd_iff_even] at he
      exact hc (by rw [Int.negOnePow_even _ he]; rfl)
    rw [Int.odd_mul] at hodd
    have := hl.toIsNodal.annulus_perm.length_eq
    simp [List.filterMap_append, h x (by simp) hodd.1, h y (by simp) hodd.2] at this
    omega
  · have he : (CellItem.disc (t ++ [x]) : Item).degree 4 =
        (CellItem.disc (x :: t) : Item).degree 4 := by
      simp [CellItem.degree, CellItem.cellDim, CellItem.detCount]
    refine ⟨by simp only [IsRigid, List.forall_mem_append, List.forall_mem_cons, he,
      CellItem.annulusIndex], fun h => ?_⟩
    have h := h (.disc (x :: t)) (by simp)
    simp only [CellItem.annulusIndex, reduceCtorEq, imp_false, Int.not_odd_iff_even,
      CellItem.degree, CellItem.cellDim, CellItem.detCount] at h
    have h' : Even (((x :: t).length - 3 : ℕ) : ℤ) := by
      rw [Int.even_add] at h
      exact h.2 ⟨2, rfl⟩
    rw [CellItem.rotationSign, Int.negOnePow_even _ h']
    rfl
  · have he : (CellItem.edge b a : Item).degree 4 = (CellItem.edge a b : Item).degree 4 := rfl
    exact ⟨by simp only [IsRigid, List.forall_mem_append, List.forall_mem_cons, he,
      CellItem.annulusIndex], fun _ => rfl⟩

/-- A rigid surface is not zero: it has no symmetry that reverses its orientation. -/
theorem chainClass_ne_zero {l : CellList one one} (hl : l.IsSurface) (hr : IsRigid l) :
    chainClass K 4 l ≠ 0 := fun h => by
  have key {a : ℤˣ} {y} (h : OpenClosedTests.SameSurface 4 ⟨l, hl⟩ a y) : a = 1 ∧ IsRigid y.1 := by
    induction h with
    | refl => exact ⟨rfl, hr⟩
    | @step y z a b _ hr ih =>
      have := isRigid_relation y.2 hr
      exact ⟨by rw [ih.1, one_mul]; exact Units.ext (this.2 ih.2), this.1.1 ih.2⟩
    | @back y z a b _ hr ih =>
      have := isRigid_relation z.2 hr
      exact ⟨by rw [ih.1, one_mul]; exact Units.ext (this.2 (this.1.2 ih.2)), this.1.2 ih.2⟩
  exact absurd (key ((OpenClosedTests.chainClass_eq_zero_iff K ⟨l, hl⟩).1 h)).1 (by decide)

/-- The thin annulus is a surface. -/
theorem isSurface_thin : CellList.IsSurface thin :=
  CellList.IsNodal.isSurface (l := thin) (isNodal_relabelling_refl one) fun w hw => by simp at hw

/-- The turning annulus is a surface. -/
theorem isSurface_turn : CellList.IsSurface turn := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by simp, by simp,
    by simp [label_eq_none], by simp, by simp, by simp [label_eq_none], fun a ha _ => ?_, ?_⟩, ?_⟩
  · refine ⟨1, by decide, ?_⟩
    simp [CellList.slots, CellItem.word] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨1, by rw [zpow_one]; decide⟩
    · exact .refl _ _
    · exact ⟨2, by decide⟩
  · simp [CellList.closedInSlots, CellItem.closedInIndex]
  · intro w hw _ a b hab hb
    obtain rfl : w = [(2, none)] := by simpa using hw
    obtain rfl : b = 2 := by simpa using hb
    refine .inr ⟨rfl, 0, (0, none), [(1, none)], by simp, ?_⟩
    simpa [eq_comm] using hab

open Classical in
/-- The number of cells of dimension zero, for `d = 4`. -/
def count : SurfaceChains K 4 one one →ₗ[K] K :=
  liftChains (fun l => if SurfaceCellsSanity.IsPointCell l then 1 else 0) fun l c l' hl h => by
    obtain ⟨h₁, h₂⟩ := SurfaceCellsSanity.relation_pointCell h
    by_cases hp : SurfaceCellsSanity.IsPointCell l
    · have hc := SurfaceCellsSanity.relation_sign (R := K)
        (SurfaceCellsSanity.signs_even ⟨2, rfl⟩) h hp
      have hc0 : c ≠ 0 := by
        rintro rfl
        simp at hc
      refine ⟨fun _ _ => by simpa [hp, h₁ hp] using hc, fun hn => ?_⟩
      exact absurd ⟨h.isNodal hl hc0, h.degree_eq hc0⟩ hn
    · refine ⟨fun _ _ => ?_, fun _ => if_neg hp⟩
      rcases h₂ hp with rfl | h' <;> simp [*]

/-- The chains of degree zero, one and more. -/
theorem chains_nonneg : chainsOfDegree K 4 one one 0 = Submodule.span K {chainClass K 4 thin} ∧
    chainsOfDegree K 4 one one 1 = Submodule.span K {chainClass K 4 turn} ∧
      ∀ m, 2 ≤ m → chainsOfDegree K 4 one one m = ⊥ := by
  have hs (m : ℤ) := OpenClosedTests.span_surfaces (α := one) (β := one) (d := 4) K m
  have key {m : ℤ} {x : SurfaceChains K 4 one one} (h : ∀ l : CellList one one, l.IsSurface →
      l.degree 4 = m → ∃ s : ℤˣ, chainClass K 4 l = ((s : ℤ) : K) • x)
      (hx : x ∈ chainsOfDegree K 4 one one m) :
      chainsOfDegree K 4 one one m = Submodule.span K {x} := by
    refine le_antisymm ((hs m).symm.le.trans (Submodule.span_le.2 ?_)) (Submodule.span_le.2 ?_)
    · rintro _ ⟨l, hl, hm, rfl⟩
      obtain ⟨s, hs⟩ := h l hl hm
      exact hs ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)
    · simpa using hx
  refine ⟨key (fun l hl hm => ?_) (chainClass_mem thin), key (fun l hl hm => ?_)
    (chainClass_mem turn), fun m hm => ?_⟩
  · rcases upToSign_of_nonneg (K := K) hl hm.ge with h | h
    exacts [h.1.2, by omega]
  · rcases upToSign_of_nonneg (K := K) hl (by omega) with h | h
    exacts [by omega, h.1.2]
  · refine le_bot_iff.1 ((hs m).symm.le.trans (Submodule.span_le.2 ?_))
    rintro _ ⟨l, hl, hm', rfl⟩
    rcases upToSign_of_nonneg (K := K) hl (by omega) with h | h <;> omega

/-- The turning circle is closed: its two degenerations cancel. -/
theorem boundary_turn : boundaryChain K 4 one one (chainClass K 4 turn) = 0 := by
  have hn := isSurface_turn.toIsNodal
  have hmem := boundaryChain_mem (K := K) (chainClass_mem (K := K) (d := 4) turn)
  rw [show turn.degree 4 - 1 = 0 from rfl, (chains_nonneg K).1] at hmem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
  have hpt {l : CellList one one} (hl : l.IsNodal) (hp : SurfaceCellsSanity.IsPointCell l) :
      count K (chainClass K 4 l) = 1 := (liftChains_chainClass _ hl).trans (if_pos hp)
  have ht := fun t ht => (CellList.isNodal_boundaryTerms 4 hn (t := t) ht).1
  let A (p q : ℕ) : CellList one one := [.annulus 0 [(0, none)],
    .disc [(p, none), (q, none), (1, none)], .edge 0 1, .disc [(4, none)], .edge 2 4, .closedIn 0 3]
  have e : CellList.boundaryTerms 4 turn = [(3, A 3 2), (2, A 2 3)] := rfl
  have hA (n : ℤ) (p q : ℕ) (h : (n, A p q) ∈ CellList.boundaryTerms 4 turn) :
      count K (chainClass K 4 (A p q)) = 1 :=
    hpt (ht _ h) (by simp [A, SurfaceCellsSanity.IsPointCell, CellItem.cellDim])
  have h := congrArg (count K) hc
  rw [map_smul, hpt isSurface_thin.toIsNodal (by simp [SurfaceCellsSanity.IsPointCell,
    CellItem.cellDim]), boundaryChain_chainClass hn, CellList.boundarySum, map_signedSum, e,
    signedSum_cons, signedSum_cons, signedSum_nil, Function.comp_apply, Function.comp_apply,
    hA 3 3 2 (by simp [e]), hA 2 2 3 (by simp [e])] at h
  simp [Int.negOnePow_def] at h
  rw [← hc, h]
  exact zero_smul K (chainClass K 4 thin)

/-- No chain has a boundary with a part of degree zero or one. -/
theorem boundary_part (x : SurfaceChains K 4 one one) {m : ℤ} (hm : m = 0 ∨ m = 1) :
    DirectSum.component K ℤ _ m (boundaryChain K 4 one one x) = 0 := by
  refine DFunLike.congr_fun (f := DirectSum.component K ℤ _ m ∘ₗ boundaryChain K 4 one one)
    (g := 0) (surfaceChains_ext fun l hl => ?_) x
  obtain ⟨h₀, h₁, h₂⟩ := chains_nonneg K
  have hmem := chainClass_mem (K := K) (d := 4) l
  rw [LinearMap.comp_apply, LinearMap.zero_apply]
  rcases lt_or_ge (l.degree 4) 1 with h | h
  · obtain ⟨y, hy⟩ := boundaryChain_mem hmem
    rw [← hy, DirectSum.component.of, dif_neg (by omega)]
  · have : boundaryChain K 4 one one (chainClass K 4 l) = 0 := by
      rcases h.lt_or_eq with h | h
      · rw [h₂ _ (by omega), Submodule.mem_bot] at hmem
        exact (congrArg _ hmem).trans (map_zero _)
      · rw [← h, h₁] at hmem
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
        rw [← hc, map_smul, boundary_turn]
        exact chains_smul_zero c
    exact (congrArg _ this).trans (map_zero _)

/-- The circle as an object of the category without branes, for `d = 4`. -/
abbrev circle : OpenClosed K 4 Empty := ⟨one⟩

/-- The circle turning once, as a morphism. -/
abbrev rotation : circle K ⟶ circle K := chainClass K 4 turn

/-- The thin annuli between two circles form a space `Diff₊ S¹`, a circle up to homotopy, and so do
their chains: for `d = 4`, where surfaces of higher genus have negative degrees, the identity spans
degree zero and the turning circle `Δ` degree one, there is nothing above, and `d Δ = 0 = Δ ≫ Δ`. -/
theorem annuli_complex :
    ChainDGCategory.homDeg (circle K) (circle K) 0 = Submodule.span K {𝟙 (circle K)} ∧
      ChainDGCategory.homDeg (circle K) (circle K) 1 = Submodule.span K {rotation K} ∧
      (∀ m, 2 ≤ m → ChainDGCategory.homDeg (circle K) (circle K) m = ⊥) ∧
      ChainDGCategory.d _ _ (rotation K) = 0 ∧ rotation K ≫ rotation K = 0 := by
  obtain ⟨h₀, h₁, h₂⟩ := chains_nonneg K
  refine ⟨h₀, h₁, h₂, boundary_turn K, ?_⟩
  have h := ChainDGCategory.comp_mem (f := rotation K) (g := rotation K)
    (h₁.ge (Submodule.mem_span_singleton_self _)) (h₁.ge (Submodule.mem_span_singleton_self _))
  exact (Submodule.mem_bot K).1 ((h₂ _ le_rfl).le h)

/-- The identity and the turning circle are no boundaries, so in degrees zero and one the homology
of the annuli is that of a circle. -/
theorem annuli_homology (x : circle K ⟶ circle K) :
    ChainDGCategory.d _ _ x ≠ 𝟙 (circle K) ∧ ChainDGCategory.d _ _ x ≠ rotation K := by
  have key {l : CellList one one} (hm : l.degree 4 = 0 ∨ l.degree 4 = 1) (hl : l.IsSurface)
      (hr : IsRigid l) : boundaryChain K 4 one one x ≠ chainClass K 4 l := fun h => by
    obtain ⟨y, hy⟩ := chainClass_mem (K := K) (d := 4) l
    have h' := boundary_part K x hm
    rw [h, ← hy, DirectSum.component.lof_self] at h'
    exact chainClass_ne_zero K hl hr (hy.symm.trans (by rw [h', map_zero]))
  refine ⟨key (l := thin) (.inl rfl) isSurface_thin ?_, key (l := turn) (.inr rfl)
    isSurface_turn ?_⟩
  · simp [IsRigid, CellItem.annulusIndex, CellItem.degree, CellItem.cellDim, CellItem.detCount]
  · simp [IsRigid, CellItem.annulusIndex, CellItem.degree, CellItem.cellDim, CellItem.detCount]
    exact ⟨2, rfl⟩

/-- A strip beside a disc with two outgoing intervals. -/
abbrev stripCopairing {L : Type} (a b : L) :
    CellList (openBoundary [(a, b)]) (openBoundary [(a, b), (b, a), (a, b)]) :=
  [.disc [(0, some b), (4, some a)], .openOut (0 : Fin 3) 4, .openIn (0 : Fin 1) 0,
    .disc [(1, some b), (3, some a)], .openOut (1 : Fin 3) 1, .openOut (2 : Fin 3) 3]

/-- A disc with two incoming intervals, the first two, beside a strip. -/
abbrev pairingStrip {L : Type} (a b : L) :
    CellList (openBoundary [(a, b), (b, a), (a, b)]) (openBoundary [(a, b)]) :=
  [.disc [(0, some b), (4, some a)], .openOut (0 : Fin 1) 4, .openIn (2 : Fin 3) 0,
    .disc [(1, some b), (3, some a)], .openIn (0 : Fin 3) 1, .openIn (1 : Fin 3) 3]

/-- The first relation of the source, figure 8: a disc with two outgoing intervals and a disc with
two incoming ones, glued along one interval, are the strip, with sign `+1` for every twist. -/
theorem figure_eight (d : ℤ) (a b : Bool) :
    OpenClosedTests.cellHom K d (stripCopairing a b) ≫
      OpenClosedTests.cellHom K d (pairingStrip a b) = 𝟙 _ := by
  have hl : (stripCopairing a b).IsNodal := (Disc.copairing b a).isNodal_cellBeside [(a, b)]
  have hr : (pairingStrip a b).IsNodal :=
    ((Disc.pairing a b).isNodal_cellBeside [(a, b)]).reindex
      (IntervalPerm.swapLast ([] : List (Bool × Bool)) [(a, b), (b, a)] [(a, b)]).boundaryIso.symm
      (IntervalPerm.swapLast ([] : List (Bool × Bool)) [(a, b)] []).boundaryIso
  exact (glueChain_chainClass hl hr).trans ((glueSum_eq_chainClass K d rfl _ _).trans
    ((TheoryCalabiYau.zigzagHom_hom a b).1.symm.trans
      (congrArg InducedCategory.Hom.hom (TheoryCalabiYau.zigzagHom_eq_id a b))))

/-- A map of sets of branes gives a functor of differential graded categories, which applies it to
the branes of objects and of surfaces. -/
theorem branesFunctor_spec (d : ℤ) {L L' : Type} (f : L → L') {α β : OpenClosedBoundary L} :
    ((OpenClosed.branesFunctor f).obj (⟨α⟩ : OpenClosed K d L)).boundary =
        ⟨α.numClosed, α.numOpen, f ∘ α.src, f ∘ α.tgt⟩ ∧
      (∀ x : (⟨α⟩ : OpenClosed K d L) ⟶ ⟨β⟩, (OpenClosed.branesFunctor f).map
        (ChainDGCategory.d _ _ x) = ChainDGCategory.d _ _ ((OpenClosed.branesFunctor f).map x)) ∧
      ∀ l : CellList α β, l.IsSurface →
        (OpenClosed.branesFunctor f).map (chainClass K d l : (⟨α⟩ : OpenClosed K d L) ⟶ ⟨β⟩) =
          chainClass K d (l.mapBranes f) :=
  ⟨rfl, fun x => mapChains_boundaryChain f x, fun _ hl => mapChains_chainClass f hl.toIsNodal⟩

/-- No boundary, without branes. -/
abbrev zero : OpenClosedBoundary Empty := ⟨0, 0, Fin.elim0, Fin.elim0⟩

/-- A list whose items have at most one slot and at most one end, at most one of them being of odd
degree. -/
def IsSmall (d : ℤ) (l : CellList one zero) : Prop :=
  l.countP (fun x => Odd (x.degree d)) ≤ 1 ∧ ∀ x ∈ l, x.word.length ≤ 1 ∧ x.ends.length ≤ 1

/-- No change of presentation of a small surface changes its sign. -/
theorem isSmall_relation {d : ℤ} {l l' : CellList one zero} {c : ℤ} (hl : l.IsSurface)
    (h : CellRelation d l c l') : (IsSmall d l ↔ IsSmall d l') ∧ (IsSmall d l → c = 1) := by
  rcases (ChainFactorization.SurfaceCellsSanity.relation_iff_of_isSurface hl).1 h with
    ⟨f, rfl, rfl⟩ | ⟨A, B, x, y, rfl, rfl, rfl⟩ | ⟨A, B, x, t, rfl, rfl, rfl⟩ |
    ⟨A, B, a, b, rfl, rfl, rfl⟩
  · refine ⟨?_, fun _ => rfl⟩
    rw [IsSmall, IsSmall, List.forall_mem_map, List.countP_map]
    refine and_congr (by simp [Function.comp_def, CellItem.degree_mapSlots])
      (forall₂_congr fun x _ => ?_)
    cases x <;> simp [CellItem.mapSlots, CellItem.word, CellItem.ends]
  · have hp := (List.Perm.swap x y B).symm.append_left A
    refine ⟨by rw [IsSmall, IsSmall, hp.countP_eq]; simp only [hp.mem_iff], fun h => ?_⟩
    rw [Int.negOnePow_even _ ?_, Units.val_one]
    by_contra hodd
    rw [Int.not_even_iff_odd, Int.odd_mul] at hodd
    have := h.1
    simp [hodd.1, hodd.2] at this
    omega
  · have he : (CellItem.disc (t ++ [x]) : CellItem Empty (Fin 0) (Fin 1) (Fin 0) (Fin 0)).degree d =
        (CellItem.disc (x :: t) : CellItem Empty (Fin 0) (Fin 1) (Fin 0) (Fin 0)).degree d := by
      simp [CellItem.degree, CellItem.cellDim, CellItem.detCount]
    refine ⟨?_, fun h => ?_⟩
    · simp only [IsSmall, List.countP_append, List.countP_cons, List.forall_mem_append,
        List.forall_mem_cons]
      simp [he, CellItem.word, CellItem.ends]
    · have := (h.2 (.disc (x :: t)) (by simp)).1
      obtain rfl : t = [] := List.length_eq_zero_iff.1 (by simpa [CellItem.word] using this)
      simp [CellItem.rotationSign]
  · have h (a b : ℕ) : ¬ IsSmall d (A ++ .edge a b :: B : CellList one zero) := fun h => by
      simpa [CellItem.ends] using (h.2 (.edge a b) (by simp)).2
    exact ⟨iff_of_false (h a b) (h b a), fun h' => (h a b h').elim⟩

/-- The disc whose boundary is the incoming circle. -/
abbrev capCell : CellList one zero := [.disc [(0, none)], .closedIn 0 0]

/-- The cap is a surface. -/
theorem isSurface_capCell : CellList.IsSurface capCell := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by simp, by simp,
    by simp, by simp, by simp, by simp [label_eq_none], fun a ha _ => ⟨0, by decide, ?_⟩, ?_⟩, ?_⟩
  · obtain rfl : a = 0 := by simpa [CellList.slots, CellItem.word] using ha
    exact .refl _ _
  · simp [CellList.closedInSlots, CellItem.closedInIndex]
  · simp [CellList.IsStable]

/-- The cap is not zero, whatever `d`. -/
theorem chainClass_capCell_ne_zero (d : ℤ) : chainClass K d capCell ≠ 0 := fun h => by
  have h0 : IsSmall d capCell := by
    refine ⟨?_, by simp [CellItem.word, CellItem.ends]⟩
    rw [List.countP_cons, List.countP_singleton]
    simp [CellItem.degree, CellItem.cellDim, CellItem.detCount]
    split <;> simp
  have key {a : ℤˣ} {y} (h : OpenClosedTests.SameSurface d ⟨capCell, isSurface_capCell⟩ a y) :
      a = 1 ∧ IsSmall d y.1 := by
    induction h with
    | refl => exact ⟨rfl, h0⟩
    | @step y z a b _ hr ih =>
      have := isSmall_relation y.2 hr
      exact ⟨by rw [ih.1, one_mul]; exact Units.ext (this.2 ih.2), this.1.1 ih.2⟩
    | @back y z a b _ hr ih =>
      have := isSmall_relation z.2 hr
      exact ⟨by rw [ih.1, one_mul]; exact Units.ext (this.2 (this.1.2 ih.2)), this.1.2 ih.2⟩
  exact absurd (key ((OpenClosedTests.chainClass_eq_zero_iff K ⟨capCell, isSurface_capCell⟩).1 h)).1
    (by decide)

/-- Twice the degree of an item less `d` for each of its slots, each end counting against a slot. -/
def doubleExcess (d : ℤ) (x : CellItem Empty (Fin 0) (Fin 1) (Fin 0) (Fin 0)) : ℤ :=
  2 * x.degree d - d * (x.word.length - x.ends.length)

/-- The slot of a disc with one slot. -/
def unitSlot : CellItem Empty (Fin 0) (Fin 1) (Fin 0) (Fin 0) → Option ℕ
  | .disc [q] => some q.1
  | _ => none

/-- Only discs with one slot and incoming circles have a positive excess, which is `d`. -/
theorem sum_doubleExcess_le {d : ℤ} (hd : 2 ≤ d) {l : CellList one zero}
    (h : ∀ w, CellItem.disc w ∈ l → w ≠ []) : (l.map (doubleExcess d)).sum ≤
      d * ((l.filterMap CellItem.closedInIndex).length + (l.filterMap unitSlot).length) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have ih := ih fun w hw => h w (List.mem_cons_of_mem _ hw)
    rw [List.map_cons, List.sum_cons]
    cases x with
    | freeDisc a => exact a.elim
    | annulus c => exact c.elim0
    | openIn o => exact o.elim0
    | openOut o => exact o.elim0
    | edge a b =>
      rw [List.filterMap_cons_none rfl, List.filterMap_cons_none rfl]
      have : doubleExcess d (.edge a b) = 0 := by
        simp [doubleExcess, CellItem.degree, CellItem.cellDim, CellItem.detCount, CellItem.word,
          CellItem.ends]
        ring
      omega
    | closedIn c a =>
      rw [List.filterMap_cons_some (f := CellItem.closedInIndex) rfl,
        List.filterMap_cons_none rfl]
      have : doubleExcess d (.closedIn c a) = d := by
        simp [doubleExcess, CellItem.degree, CellItem.cellDim, CellItem.detCount, CellItem.word,
          CellItem.ends]
      rw [this, List.length_cons]
      push_cast
      linarith
    | disc w =>
      rcases w with _ | ⟨q, _ | ⟨r, w⟩⟩
      · exact absurd rfl (h _ List.mem_cons_self)
      · rw [List.filterMap_cons_none rfl, List.filterMap_cons_some (f := unitSlot) rfl]
        have : doubleExcess d (.disc [q]) = d := by
          simp [doubleExcess, CellItem.degree, CellItem.cellDim, CellItem.detCount, CellItem.word,
            CellItem.ends]
          ring
        rw [this, List.length_cons]
        push_cast
        linarith
      · rw [List.filterMap_cons_none rfl, List.filterMap_cons_none rfl]
        have : doubleExcess d (.disc (q :: r :: w)) ≤ 0 := by
          rcases w with _ | ⟨s, w⟩
          · simp [doubleExcess, CellItem.degree, CellItem.cellDim, CellItem.detCount, CellItem.word,
              CellItem.ends]
            linarith
          · simp [doubleExcess, CellItem.degree, CellItem.cellDim, CellItem.detCount, CellItem.word,
              CellItem.ends]
            nlinarith
        linarith

/-- A disc with one slot has the marked point of the incoming circle there. -/
theorem closedIn_of_unitSlot {l : CellList one zero} (hl : l.IsSurface) {a : ℕ}
    (ha : a ∈ l.filterMap unitSlot) : CellItem.closedIn 0 a ∈ l := by
  have hn := hl.toIsNodal
  obtain ⟨x, hx, hxa⟩ := List.mem_filterMap.1 ha
  obtain ⟨q, rfl, rfl⟩ : ∃ q, x = .disc [q] ∧ q.1 = a := by
    rcases x with _ | ⟨_ | ⟨q, _ | _⟩⟩ | _ | _ | _ | _ | _ <;> simp [unitSlot] at hxa
    exact ⟨q, rfl, hxa⟩
  have hs : q.1 ∈ l.slots :=
    List.mem_map_of_mem (List.mem_flatMap.2 ⟨_, hx, by simp [CellItem.word]⟩)
  obtain ⟨y, hy, hay⟩ := hn.exists_end hs
  have key {b : ℕ} (h : CellItem.edge b q.1 ∈ l ∨ CellItem.edge q.1 b ∈ l) : False := by
    rcases hl.stable _ hx (by simp) b q.1 h (by simp) with h' | ⟨-, c, -⟩
    · obtain rfl : b = q.1 := by simpa using h'
      obtain ⟨A, B, rfl⟩ := List.append_of_mem (h.elim id id)
      have := hn.nodup_ends
      simp [List.nodup_append, CellItem.ends] at this
    · exact c.elim0
  cases y with
  | closedIn c b =>
    obtain rfl : q.1 = b := by simpa [CellItem.ends] using hay
    obtain rfl : c = 0 := Subsingleton.elim _ _
    exact hy
  | edge b c =>
    obtain h | h : q.1 = b ∨ q.1 = c := by simpa [CellItem.ends] using hay
    · exact (key (.inr (h ▸ hy))).elim
    · exact (key (.inl (h ▸ hy))).elim
  | openIn o => exact o.elim0
  | openOut o => exact o.elim0
  | _ => simp [CellItem.ends] at hay

/-- For `d ≥ 2` no surface that a circle bounds has a higher degree than the disc. -/
theorem degree_le {d : ℤ} (hd : 2 ≤ d) {l : CellList one zero} (hl : l.IsSurface) :
    l.degree d ≤ d := by
  have hn := hl.toIsNodal
  have hsum : (l.map (doubleExcess d)).sum = 2 * l.degree d := by
    have h := hn.ends_perm.length_eq
    rw [CellList.slots, List.length_map] at h
    have key (l : CellList one zero) : (l.map (doubleExcess d)).sum =
        2 * (l.map (CellItem.degree d)).sum -
          d * ((l.flatMap CellItem.word).length - (l.flatMap CellItem.ends).length : ℤ) := by
      induction l with
      | nil => simp
      | cons x l ih =>
        simp only [List.map_cons, List.sum_cons, ih, doubleExcess, List.flatMap_cons,
          List.length_append]
        push_cast
        ring
    rw [key, h, sub_self, mul_zero, sub_zero]
    rfl
  have hc : (l.filterMap CellItem.closedInIndex).length = 1 := by
    simpa using hn.closedIn_perm.length_eq
  have hu : (l.filterMap unitSlot).length ≤ 1 := by
    obtain ⟨z, hz⟩ := List.length_eq_one_iff.1 hc
    have hsub : (l.filterMap unitSlot).Sublist l.slots := by
      have key (l : CellList one zero) :
          (l.filterMap unitSlot).Sublist ((l.flatMap CellItem.word).map Prod.fst) := by
        induction l with
        | nil => simp
        | cons x l ih =>
          rw [List.flatMap_cons, List.map_append]
          cases h : unitSlot x with
          | none =>
            rw [List.filterMap_cons_none h]
            exact ih.trans (List.sublist_append_right _ _)
          | some a =>
            rw [List.filterMap_cons_some h]
            refine List.Sublist.append (l₁ := [a]) (List.singleton_sublist.2 ?_) ih
            rcases x with _ | ⟨_ | ⟨q, _ | _⟩⟩ | _ | _ | _ | _ | _ <;> simp [unitSlot] at h
            simp [CellItem.word, h]
      exact key l
    refine (List.subperm_of_subset (hsub.nodup hn.nodup_slots)
      (l₂ := [z.2]) fun a ha => ?_).length_le
    have : ((0 : Fin 1), a) ∈ l.filterMap CellItem.closedInIndex :=
      List.mem_filterMap.2 ⟨_, closedIn_of_unitSlot hl ha, rfl⟩
    rw [hz, List.mem_singleton] at this
    simp [← this]
  have h := sum_doubleExcess_le hd hn.disc_ne_nil
  rw [hsum, hc] at h
  have : d * ((1 : ℕ) + ((l.filterMap unitSlot).length : ℤ)) ≤ d * 2 :=
    mul_le_mul_of_nonneg_left (by push_cast; omega) (by omega)
  linarith

/-- Without branes a circle bounds a disc, which has degree `d`, and surfaces of higher genus, which
for `d ≥ 2` have smaller degrees.  No surface runs from nothing to a circle. -/
theorem circle_complexes :
    (∀ d : ℤ, (CellChains K d Empty).deg (one, zero) d ≠ ⊥) ∧
      (∀ d m : ℤ, 2 ≤ d → d < m → (CellChains K d Empty).deg (one, zero) m = ⊥) ∧
      ∀ d m : ℤ, (CellChains K d Empty).deg (zero, one) m = ⊥ := by
  refine ⟨fun d h => chainClass_capCell_ne_zero K d ((Submodule.eq_bot_iff _).1 h _ ?_),
    fun d m hd hm => ?_, fun d m => (Submodule.eq_bot_iff _).2 fun x _ =>
      (OpenClosedTests.hom_no_brane K).1 d x⟩
  · have h := chainClass_mem (K := K) (d := d) capCell
    rwa [show capCell.degree d = d by
      simp [CellList.degree, CellItem.degree, CellItem.cellDim, CellItem.detCount]] at h
  · refine le_bot_iff.1 ((OpenClosedTests.span_surfaces K m).symm.le.trans (Submodule.span_le.2 ?_))
    rintro _ ⟨l, hl, hm', rfl⟩
    have := degree_le hd hl
    omega

end Supplements.OpenClosedSanity

end
