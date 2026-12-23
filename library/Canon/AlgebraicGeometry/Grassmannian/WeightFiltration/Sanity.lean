/-
Tests for smooth projective varieties and the semi-simplicial ones.
-/
import Canon.AlgebraicGeometry.Grassmannian.PairVariety.Sanity
import Canon.Lemmas.Checks.NonsingularPairs
import Canon.Lemmas.Grassmannian.ProjectiveLine
import Canon.Lemmas.Grassmannian.Triangle
import Canon.Lemmas.SingularCohomology.One
import Canon.Models.FurtherTheory.CechNerve
import Canon.Models.FurtherTheory.TriangleResolution
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Tests for semi-simplicial smooth projective varieties

* A whole product of two Grassmannians, such as a projective space, the empty variety and a point
  are nonsingular, so projective spaces are smooth projective varieties: a point, the line, and on.
* A closed variety is nonsingular exactly when its coframes have regular local rings.  Two disjoint
  closed nonsingular varieties form one, whatever their dimensions.
* The Jacobian criterion: the zeros of a homogeneous polynomial whose gradient vanishes at none of
  them are nonsingular.  So the Fermat hypersurfaces are smooth projective varieties, among them the
  smooth conic.  Two crossing lines and the cuspidal cubic are singular, though the latter is a
  topological manifold.
* The affine line is homeomorphic to no smooth projective variety, and the triangle is isomorphic
  to none.
* A smooth projective variety is closed: it contains the limits of its points along a curve.
* The class of the loop of the triangle of lines in the plane vanishes on every smooth projective
  variety over it, which stays in one line near each of its points.  So the triangle is singular.
* The triangle is resolved by its three sides over its three corners.  The class of its loop does
  not vanish on this resolution with two levels.
* A variety in every level with identity maps is a truncation, and so is a point as level `1`
  with its two faces at different points of a projective line, all over a point.
* The maps of a truncation to its base and its faces pull closed sets back to closed sets.
* The three sides of a triangle of a truncation have at most three ends.
* A semi-simplicial smooth projective variety, a contravariant functor on the injective increasing
  maps, has a truncation of each length.
* A union of smooth varieties with smooth intersections has a Čech nerve.
* The realisation of a single level `S` is `S`, mapped to the base by the identity.
* In a realisation the ends of an edge are the points given by its two faces, and its inner points
  are glued to no point of the level `0`.  Without levels the realisation is empty.
-/

namespace Module.Grassmannian.WeightFiltrationSanity

open AlgebraicTopology Set Topology Filter MvPolynomial

attribute [local instance] Grassmannian.classicalTopology

variable {V : Type} [AddCommGroup V] [Module ℂ V] {a b : ℕ}

/-- The constant truncation on a smooth variety: the variety in every level, with identity maps. -/
def constant (S : SmoothProjectiveVariety) (r : ℕ) : SmoothTruncation S.points r where
  obj _ := S
  face _ _ _ := id
  isRegular_face _ _ _ := PairVarietySanity.isRegularPairMap_id _
  continuous_face _ _ _ := continuous_id
  face_face _ _ _ _ _ _ := rfl
  toBase _ := id
  isRegular_toBase _ := PairVarietySanity.isRegularPairMap_id _
  continuous_toBase _ := continuous_id
  toBase_face _ _ _ _ := rfl

/-- The realisation of the single level `S` is `S`, by the map to the base. -/
theorem realisation_single (S : SmoothProjectiveVariety) :
    ∃ e : (constant S 1).Realisation ≃ₜ S.points, ⇑e = (constant S 1).realisationMap := by
  let s : C(S.points, (constant S 1).Realisation) :=
    ⟨fun x => Quot.mk _ ⟨0, x, stdSimplex.vertex 0⟩, by
      refine continuous_quot_mk.comp ?_
      exact continuous_sigmaMk.comp (continuous_id.prodMk continuous_const)⟩
  refine ⟨⟨⟨(constant S 1).realisationMap, s, fun u => ?_, fun _ => rfl⟩,
    (constant S 1).realisationMap.continuous, s.continuous⟩, rfl⟩
  induction u using Quot.ind with | mk u => ?_
  obtain ⟨p, x, t⟩ := u
  obtain rfl : p = 0 := Subsingleton.elim _ _
  have : Subsingleton (stdSimplex ℝ (Fin ((0 : Fin 1).1 + 1))) :=
    inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))
  obtain rfl : t = stdSimplex.vertex (0 : Fin 1) := Subsingleton.elim _ _
  rfl

/-- The forms of the rows of a matrix are those of the standard basis. -/
theorem rowForm_eq {n c : ℕ} (f : Fin c → Fin n → ℂ) :
    rowForm f = fun i => (Pi.basisFun ℂ (Fin n)).constr ℂ (f i) :=
  funext fun i => (Pi.basisFun ℂ (Fin n)).ext fun k => by
    simp [rowForm, Pi.basisFun_apply, Pi.single_apply]

/-- A whole product of two Grassmannians of `ℂ^n`, such as a projective space, is nonsingular. -/
theorem isNonsingularPair_univ (n a b : ℕ) :
    IsNonsingularPair
      (univ : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)) := by
  intro A hA
  have hopen : ∀ c : ℕ, IsOpen {f : Fin c → Fin n → ℂ | LinearIndependent ℂ (rowForm f)} := by
    intro c
    have h : {f : Fin c → Fin n → ℂ | LinearIndependent ℂ (rowForm f)} =
        {f : Fin c → Fin n → ℂ | LinearIndependent ℂ f} := by
      ext f
      rw [mem_ofPred_eq, mem_ofPred_eq, rowForm_eq]
      exact LinearMap.linearIndependent_iff _ (LinearMap.ker_eq_bot.2 (LinearEquiv.injective _))
    rw [h]
    exact isOpen_setOfPred_linearIndependent
  refine ⟨{B | LinearIndependent ℂ (rowForm (B ∘ Sum.inl))} ∩
    {B | LinearIndependent ℂ (rowForm (B ∘ Sum.inr))}, 0, fun _ => 0,
    ?_,
    ?_, contDiffOn_const, fun B _ => Function.surjective_to_subsingleton _, ?_⟩
  · have hl : Continuous fun (B : Fin a ⊕ Fin b → Fin n → ℂ) => B ∘ (Sum.inl : Fin a → _) :=
      continuous_pi fun i => continuous_apply (Sum.inl i)
    have hr : Continuous fun (B : Fin a ⊕ Fin b → Fin n → ℂ) => B ∘ (Sum.inr : Fin b → _) :=
      continuous_pi fun i => continuous_apply (Sum.inr i)
    exact ((hopen a).preimage hl).inter ((hopen b).preimage hr)
  · obtain ⟨W, -, h₁, h₂⟩ := hA
    exact ⟨h₁.linearIndependent, h₂.linearIndependent⟩
  ext B
  refine ⟨fun h => ⟨h.2, rfl⟩, fun h => ⟨?_, h.1⟩⟩
  have key : ∀ {c : ℕ} (f : Fin c → Fin n → ℂ), LinearIndependent ℂ (rowForm f) →
      ∃ W : Grassmannian ℂ (Fin n → ℂ) c, W.IsCoframe (rowForm f) := fun f hf => by
    rw [rowForm_eq] at hf ⊢
    exact exists_isCoframe_rowForms (B := Pi.basisFun ℂ (Fin n)) (A := Matrix.of f) hf
  obtain ⟨W, hW⟩ := key _ h.1.1
  obtain ⟨W', hW'⟩ := key _ h.1.2
  exact ⟨(W, W'), mem_univ _, hW, hW'⟩

/-- The empty variety is nonsingular. -/
theorem isNonsingularPair_empty (n a b : ℕ) :
    IsNonsingularPair (∅ : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)) :=
  fun _ ⟨_, hW, _⟩ => hW.elim

/-- The projective space of the lines through the origin of the dual of `ℂ ^ (n + 1)`, a smooth
projective variety. -/
abbrev projectiveSpace (n : ℕ) : SmoothProjectiveVariety :=
  ⟨n + 1, 1, 0, univ, PairVarietySanity.isZariskiClosedPair_univ,
    isNonsingularPair_univ (n + 1) 1 0⟩

/-- The point of projective space that is the coordinate hyperplane `x_j = 0`. -/
theorem exists_coordinatePoint (n : ℕ) (j : Fin (n + 1)) :
    ∃ W : (projectiveSpace n).points, ∀ v : Fin (n + 1) → ℂ,
      v ∈ W.1.1.toSubmodule ↔ v j = 0 := by
  have h₁ : LinearIndependent ℂ
      (rowForms (Pi.basisFun ℂ (Fin (n + 1)))
        (Matrix.of fun _ : Fin 1 => (Pi.single j 1 : Fin (n + 1) → ℂ))) := by
    refine (linearIndependent_unique_iff).2 fun h => ?_
    have := LinearMap.congr_fun h (Pi.single j 1)
    simp [rowForms, Pi.single_apply] at this
  obtain ⟨W, hW⟩ := exists_isCoframe_rowForms h₁
  obtain ⟨W', -⟩ := exists_isCoframe_rowForms (B := Pi.basisFun ℂ (Fin (n + 1)))
    (A := (Matrix.of fun i : Fin 0 => i.elim0 : Matrix (Fin 0) (Fin (n + 1)) ℂ))
    linearIndependent_empty_type
  refine ⟨⟨(W, W'), mem_univ _⟩, fun v => ?_⟩
  rw [hW.mem_iff]
  simp [rowForms, Module.Basis.constr_apply_fintype, Pi.single_apply]

/-- Projective spaces are smooth projective varieties with points: `P^0` is one point and `P^1`
has two points apart. -/
theorem projectiveSpace_points :
    (∀ n, Nonempty (projectiveSpace n).points) ∧ Subsingleton (projectiveSpace 0).points ∧
      ¬ Subsingleton (projectiveSpace 1).points := by
  refine ⟨fun n => ⟨(exists_coordinatePoint n 0).choose⟩, ⟨fun U W => ?_⟩, fun h => ?_⟩
  · have key : ∀ {l : ℕ} (A B : Grassmannian ℂ (Fin 1 → ℂ) l), A = B := fun {l} A B => by
      refine Grassmannian.ext ?_
      have hA := A.toSubmodule.finrank_quotient_add_finrank
      have hB := B.toSubmodule.finrank_quotient_add_finrank
      rw [Grassmannian.finrank_quotient, finrank_fin_fun] at hA hB
      rcases Nat.eq_zero_or_pos l with rfl | hl
      · rw [Submodule.eq_top_of_finrank_eq (show _ = finrank ℂ (Fin 1 → ℂ) by
          rw [finrank_fin_fun]; omega : finrank ℂ A.toSubmodule = _),
          Submodule.eq_top_of_finrank_eq (show _ = finrank ℂ (Fin 1 → ℂ) by
          rw [finrank_fin_fun]; omega : finrank ℂ B.toSubmodule = _)]
      · rw [Submodule.finrank_eq_zero.1 (by omega : finrank ℂ A.toSubmodule = 0),
          Submodule.finrank_eq_zero.1 (by omega : finrank ℂ B.toSubmodule = 0)]
    exact Subtype.ext (Prod.ext (key _ _) (key _ _))
  · obtain ⟨U, hU⟩ := exists_coordinatePoint 1 0
    obtain ⟨W, hW⟩ := exists_coordinatePoint 1 1
    have := (hU ![0, 1]).2 rfl
    rw [Subsingleton.elim U W, hW] at this
    simp at this

/-- A truncation with two levels whose two faces differ: a point as the level `1`, the projective
line as the level `0` and the ends of the edge at two different points, all lying over a point. -/
theorem exists_truncation_two_ends :
    ∃ (D : SmoothTruncation (projectiveSpace 0).points 2) (x : (D.obj 1).points),
      D.face 0 one_lt_two 0 x ≠ D.face 0 one_lt_two 1 x := by
  choose P hP using exists_coordinatePoint
  let D : SmoothTruncation (projectiveSpace 0).points 2 :=
    { obj := fun p => projectiveSpace (1 - p.val)
      face := fun p _ i _ => P (1 - p) (if i = 0 then 0 else Fin.last _)
      isRegular_face := fun _ _ _ => PairVarietySanity.isRegularPairMap_const _ _ _
      continuous_face := fun _ _ _ => continuous_const
      face_face := fun _ hp => absurd hp (by omega)
      toBase := fun _ _ => P 0 0
      isRegular_toBase := fun _ => PairVarietySanity.isRegularPairMap_const _ _ _
      continuous_toBase := fun _ => continuous_const
      toBase_face := fun _ _ _ _ => rfl }
  refine ⟨D, P 0 0, fun h => ?_⟩
  have h' : P 1 0 = P 1 (Fin.last 1) := h
  have := (hP 1 0 ![0, 1]).2 rfl
  rw [h', hP] at this
  simp at this

/-- The Plücker coordinates of a family of pairs of coframes depend continuously on it. -/
theorem continuous_pairCoord {n a b : ℕ} :
    Continuous fun A : Fin a ⊕ Fin b → Fin n → ℂ =>
      pairCoord (rowForm (A ∘ Sum.inl)) (rowForm (A ∘ Sum.inr)) := by
  refine continuous_pi fun v => ?_
  rcases v with v | v <;>
  · refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
    simp only [Matrix.of_apply, rowForm, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, Function.comp_apply]
    fun_prop

/-- A smooth projective variety contains the limit of a curve of its points, as the projective
line does and the affine line does not. -/
theorem mem_coframeSpace_of_curve (S : SmoothProjectiveVariety)
    (γ : ℂ → Fin S.codimFst ⊕ Fin S.codimSnd → Fin S.dim → ℂ) (hγ : Continuous γ)
    (hmem : ∀ t ≠ 0, γ t ∈ coframeSpace S.points)
    (h₀ : LinearIndependent ℂ (rowForm (γ 0 ∘ Sum.inl)) ∧
      LinearIndependent ℂ (rowForm (γ 0 ∘ Sum.inr))) :
    γ 0 ∈ coframeSpace S.points := by
  obtain ⟨P, hP⟩ := S.isZariskiClosed
  have key : ∀ {c : ℕ} (f : Fin c → Fin S.dim → ℂ), LinearIndependent ℂ (rowForm f) →
      ∃ W : Grassmannian ℂ (Fin S.dim → ℂ) c, W.IsCoframe (rowForm f) := fun f hf => by
    rw [rowForm_eq] at hf ⊢
    exact exists_isCoframe_rowForms (B := Pi.basisFun ℂ (Fin S.dim)) (A := Matrix.of f) hf
  obtain ⟨W, hW⟩ := key _ h₀.1
  obtain ⟨W', hW'⟩ := key _ h₀.2
  refine ⟨(W, W'), (hP (W, W') _ _ hW hW').2 fun p hp => ?_, hW, hW'⟩
  have hc : Continuous fun t => MvPolynomial.eval
      (pairCoord (rowForm (γ t ∘ Sum.inl)) (rowForm (γ t ∘ Sum.inr))) p :=
    (MvPolynomial.continuous_eval p).comp (continuous_pairCoord.comp hγ)
  have hz : EqOn (fun t => MvPolynomial.eval
      (pairCoord (rowForm (γ t ∘ Sum.inl)) (rowForm (γ t ∘ Sum.inr))) p) 0 {0}ᶜ := fun t ht => by
    obtain ⟨U, hU, h₁, h₂⟩ := hmem t ht
    exact (hP U _ _ h₁ h₂).1 hU p hp
  exact congrFun (Continuous.ext_on (dense_compl_singleton 0) hc continuous_const hz) 0

/-- If finitely many closed sets cover a space and their interiors are closed, those interiors
cover it. -/
theorem exists_mem_interior {X : Type*} [TopologicalSpace X] (C : Fin 3 → Set X)
    (hclosed : ∀ k, IsClosed (C k)) (hint : ∀ k, IsClosed (interior (C k)))
    (hcover : ∀ x, ∃ k, x ∈ C k) (x : X) : ∃ k, x ∈ interior (C k) := by
  by_contra! hx
  set U : Set X := ⋂ k, (interior (C k))ᶜ
  have hU : IsOpen U := isOpen_iInter_of_finite fun k => (hint k).isOpen_compl
  have key : ∀ (k : Fin 3) (O : Set X), IsOpen O → O ⊆ U → O ⊆ C k → O = ∅ := fun k O hO hOU hOC =>
    eq_empty_of_forall_notMem fun y hy =>
      mem_iInter.1 (hOU hy) k (mem_interior.2 ⟨O, hOC, hO, hy⟩)
  have h2 : (U \ C 0) \ C 1 = ∅ := key 2 _ ((hU.sdiff (hclosed 0)).sdiff (hclosed 1))
    (fun y hy => hy.1.1) fun y hy => by
      obtain ⟨k, hk⟩ := hcover y
      fin_cases k <;> first | exact absurd hk hy.1.2 | exact absurd hk hy.2 | exact hk
  have h1 : U \ C 0 = ∅ := key 1 _ (hU.sdiff (hclosed 0)) (fun y hy => hy.1)
    (sdiff_eq_empty.1 h2)
  have h0 : U = ∅ := key 0 _ hU Subset.rfl (sdiff_eq_empty.1 h1)
  exact eq_empty_iff_forall_notMem.1 h0 x (mem_iInter.2 hx)

/-- The angle of a smooth projective variety over the triangle lifts to `ℝ`: near each point the
variety stays in one of the lines. -/
theorem exists_lift_of_smooth (S : SmoothProjectiveVariety) (g : C(S.points, triangle))
    (hg : IsRegularPairMap S.points triangle g) :
    ∃ L : C(S.points, ℝ), ∀ y, Circle.exp (L y) = Triangle.toCircle (g y) := by
  let C : Fin 3 → Set S.points := fun k => {y | Triangle.weight (g y).1.1 k = 0}
  have hclosed : ∀ k, IsClosed (C k) := fun k => isClosed_eq ((Triangle.continuous_weight k).comp
    (continuous_fst.comp (continuous_subtype_val.comp g.continuous))) continuous_const
  have hint : ∀ k, IsClosed (interior (C k)) := fun k => isClosed_of_closure_subset fun y hy =>
    hg.mem_interior_of_mem_closure S.isNonsingular (basisPair k)
      (fun _ => Triangle.weight_eq_zero_iff) hy
  exact Triangle.exists_lift g (fun k => interior (C k)) (fun k => ⟨hint k, isOpen_interior⟩)
    (exists_mem_interior C hclosed hint fun y => Triangle.exists_weight_eq_zero (g y))
    fun k y hy => (interior_subset hy : y ∈ C k)

/-- The class of the loop of the triangle. -/
noncomputable def loopClass : singularCohomologyB ℚ triangle ℚ 1 :=
  singularCohomologyB.map ℚ ℚ 1 Triangle.toCircle ((singularCohomologyOneCircle ℚ ℚ).symm 1)

theorem loopClass_ne_zero : loopClass ≠ 0 := by
  intro h
  have h' := congrArg (singularCohomologyB.map ℚ ℚ 1 Triangle.ofCircle) h
  rw [loopClass, map_zero, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
    Triangle.toCircle_comp_ofCircle, singularCohomologyB.map_id, LinearMap.id_apply,
    LinearEquiv.map_eq_zero_iff] at h'
  exact one_ne_zero h'

/-- The class of the loop of the triangle vanishes on every smooth projective variety over it. -/
theorem map_loopClass_eq_zero (S : SmoothProjectiveVariety) (g : C(S.points, triangle))
    (hg : IsRegularPairMap S.points triangle g) :
    singularCohomologyB.map ℚ ℚ 1 g loopClass = 0 := by
  obtain ⟨L, hL⟩ := exists_lift_of_smooth S g hg
  have hcomp : Triangle.toCircle.comp g = Circle.exp.comp L :=
    ContinuousMap.ext fun y => (hL y).symm
  have := subsingleton_singularCohomology_one ℚ ℝ ℚ
  rw [loopClass, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp, hcomp,
    singularCohomologyB.map_comp, LinearMap.comp_apply,
    Subsingleton.elim (singularCohomologyB.map ℚ ℚ 1 Circle.exp _) 0, map_zero]

/-- The triangle is singular. -/
theorem not_isNonsingularPair_triangle : ¬ IsNonsingularPair triangle := fun h =>
  loopClass_ne_zero (by
    simpa [singularCohomologyB.map_id] using
      map_loopClass_eq_zero ⟨3, 2, 0, triangle, isZariskiClosedPair_triangle, h⟩ (.id _)
        (PairVarietySanity.isRegularPairMap_id _))

/-- A truncation without levels has an empty realisation. -/
theorem isEmpty_realisation {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)}
    (D : SmoothTruncation Z 0) : IsEmpty D.Realisation :=
  ⟨Quot.ind fun u => u.1.elim0⟩

/-- In a realisation the last end of an edge is its first face and the first end its last face. -/
theorem realisation_edge_ends {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)}
    (D : SmoothTruncation Z 2) (x : (D.obj 1).points) :
    Quot.mk D.Glue ⟨1, x, stdSimplex.vertex (1 : Fin 2)⟩ =
        Quot.mk D.Glue ⟨0, D.face 0 one_lt_two 0 x, stdSimplex.vertex (0 : Fin 1)⟩ ∧
      Quot.mk D.Glue ⟨1, x, stdSimplex.vertex (0 : Fin 2)⟩ =
        Quot.mk D.Glue ⟨0, D.face 0 one_lt_two 1 x, stdSimplex.vertex (0 : Fin 1)⟩ :=
  ⟨Quot.sound ⟨0, one_lt_two, 0, x, stdSimplex.vertex 0, by rw [stdSimplex.map_vertex]; rfl, rfl⟩,
    Quot.sound ⟨0, one_lt_two, 1, x, stdSimplex.vertex 0, by rw [stdSimplex.map_vertex]; rfl, rfl⟩⟩

/-- In a realisation an inner point of an edge is glued to no point of the level `0`. -/
theorem realisation_edge_inner_ne {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)}
    (D : SmoothTruncation Z 2) (x : (D.obj 1).points) (t : stdSimplex ℝ (Fin 2))
    (ht : ∀ j, t j ≠ 0) (y : (D.obj 0).points) (s : stdSimplex ℝ (Fin 1)) :
    Quot.mk D.Glue ⟨1, x, t⟩ ≠ Quot.mk D.Glue ⟨0, y, s⟩ := by
  let f : (Σ p : Fin 2, (D.obj p).points × stdSimplex ℝ (Fin (p.1 + 1))) → Prop :=
    fun u => u.1 = 1 ∧ ∀ j, u.2.2 j ≠ 0
  intro h
  have hg : ∀ u v, D.Glue u v → f u = f v := by
    rintro u v ⟨p, hp, i, z, w, rfl, rfl⟩
    obtain rfl : p = 0 := by omega
    refine propext ⟨fun hu => absurd ?_ (hu.2 i), fun hv => absurd hv.1 (by simp)⟩
    show FunOnFinite.linearMap ℝ ℝ i.succAbove w i = 0
    rw [FunOnFinite.linearMap_apply_apply]
    refine Finset.sum_eq_zero fun k hk => absurd (Finset.mem_filter.1 hk).2 (Fin.succAbove_ne i k)
  have h' : f ⟨1, x, t⟩ = f ⟨0, y, s⟩ := congrArg (Quot.lift f hg) h
  exact zero_ne_one (h'.mp ⟨rfl, ht⟩).1

/-- A point is nonsingular. -/
theorem isNonsingularPair_singleton {n a b : ℕ}
    (W : Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b) : IsNonsingularPair {W} :=
  FurtherTheory.isNonsingularPair_singleton W

/-- **Regular local rings.** A closed variety is nonsingular exactly when the local rings of the
variety of the coframes of its points, a principal bundle over it, are regular. -/
theorem isNonsingularPair_iff_isRegularLocalRing {n a b : ℕ}
    {S : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)}
    (hS : IsZariskiClosedPair S) : IsNonsingularPair S ↔
      ∀ x ∈ Checks.SmoothPoints.coframePoints S,
        ∀ (m : Ideal (MvPolynomial ((Fin a ⊕ Fin b) × Fin n) ℂ ⧸
          vanishingIdeal ℂ (Checks.SmoothPoints.coframePoints S))) [m.IsPrime],
          m.comap (Ideal.Quotient.mk _) = RingHom.ker (eval x) →
            IsRegularLocalRing (Localization.AtPrime m) :=
  Checks.SmoothPoints.isNonsingularPair_iff_isRegularLocalRing hS

/-- Two disjoint closed nonsingular varieties form one, for example a line and a point. -/
theorem isNonsingularPair_union {n a b : ℕ}
    {S T : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)}
    (hS : IsNonsingularPair S) (hT : IsNonsingularPair T) (hS' : IsZariskiClosedPair S)
    (hT' : IsZariskiClosedPair T) (h : Disjoint S T) : IsNonsingularPair (S ∪ T) :=
  FurtherTheory.isNonsingularPair_union hS hT hS' hT' h

/-- **The Jacobian criterion.** The zeros of a homogeneous polynomial whose gradient vanishes at
none of them form a nonsingular variety. -/
theorem isNonsingularPair_of_gradient {n d : ℕ} {F : MvPolynomial (Fin n) ℂ}
    (hF : F.IsHomogeneous d)
    (h : ∀ x : Fin n → ℂ, x ≠ 0 → eval x F = 0 → ∃ j, eval x (pderiv j F) ≠ 0) :
    IsNonsingularPair {W : Grassmannian ℂ (Fin n → ℂ) 1 × Grassmannian ℂ (Fin n → ℂ) 0 |
      ∀ φ, W.1.IsCoframe φ → eval (fun j => φ 0 (Pi.single j 1)) F = 0} :=
  FurtherTheory.isNonsingularPair_hypersurface hF h

/-- The Fermat hypersurface `x_1^d + … + x_n^d = 0`, for example a smooth conic or a smooth cubic
curve in the plane. -/
noncomputable def fermat (n d : ℕ) (hd : d ≠ 0) : SmoothProjectiveVariety :=
  have hF : (∑ i, X i ^ d : MvPolynomial (Fin n) ℂ).IsHomogeneous d :=
    IsHomogeneous.sum _ _ _ fun i _ => by simpa using (isHomogeneous_X ℂ i).pow d
  { dim := n
    codimFst := 1
    codimSnd := 0
    points := {W | ∀ φ, W.1.IsCoframe φ → ∑ j, φ 0 (Pi.single j 1) ^ d = 0}
    isZariskiClosed := by
      simpa [FurtherTheory.hypersurface, FurtherTheory.homogeneousCoord] using
        FurtherTheory.isZariskiClosedPair_hypersurface hF
    isNonsingular := by
      have := isNonsingularPair_of_gradient hF fun x hx _ => by
        obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
        exact ⟨j, by simpa [pderiv_X, Pi.single_apply, hd] using fun h => absurd h hj⟩
      simpa using this }

theorem frequently_nhds_zero {P : ℂ → Prop} (h : ∀ t ≠ 0, P t) : ∃ᶠ t in 𝓝 (0 : ℂ), P t :=
  (eventually_mem_nhdsWithin.mono h : ∀ᶠ t in 𝓝[≠] (0 : ℂ), P t).frequently.filter_mono
    nhdsWithin_le_nhds

/-- Two lines in the plane are singular where they cross. -/
theorem not_isNonsingularPair_node :
    ¬ IsNonsingularPair {W : Grassmannian ℂ (Fin 3 → ℂ) 1 × Grassmannian ℂ (Fin 3 → ℂ) 0 |
      ∀ φ, W.1.IsCoframe φ → φ 0 (Pi.single 0 1) * φ 0 (Pi.single 1 1) = 0} := by
  have hF : (X 0 * X 1 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 2 :=
    (isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _)
  have h := FurtherTheory.not_isNonsingularPair_hypersurface hF (x := ![0, 0, 1]) (v := ![1, 1, 0])
    (fun h => one_ne_zero (congrFun h 2)) (by simp)
    (frequently_nhds_zero fun t ht => by simpa using ht) fun j => by
      have hc : ∀ p : ℂ → Fin 3 → ℂ, Continuous p → p 0 = ![0, 0, 1] →
          Tendsto p (𝓝[≠] 0) (𝓝 ![0, 0, 1]) := fun p hp h0 =>
        h0 ▸ (hp.tendsto 0).mono_left nhdsWithin_le_nhds
      refine ⟨fun t => ![0, 0, 1] + t • Pi.single j 1, fun _ => ![0, 0, 1], fun t => t⁻¹,
        hc _ (by fun_prop) (by simp), tendsto_const_nhds, ?_, fun t => ?_⟩
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht, one_smul]
      · simp only [map_mul, eval_X, Pi.add_apply, Pi.smul_apply]
        fin_cases j <;> simp
  simpa [FurtherTheory.hypersurface, FurtherTheory.homogeneousCoord] using h

/-- The cuspidal cubic `x_1² x_2 = x_0³` is singular, though it is a topological manifold. -/
theorem not_isNonsingularPair_cusp :
    ¬ IsNonsingularPair {W : Grassmannian ℂ (Fin 3 → ℂ) 1 × Grassmannian ℂ (Fin 3 → ℂ) 0 |
      ∀ φ, W.1.IsCoframe φ →
        φ 0 (Pi.single 1 1) ^ 2 * φ 0 (Pi.single 2 1) - φ 0 (Pi.single 0 1) ^ 3 = 0} := by
  have hF : (X 1 ^ 2 * X 2 - X 0 ^ 3 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 3 := by
    refine IsHomogeneous.sub ?_ ?_
    · simpa using ((isHomogeneous_X ℂ (1 : Fin 3)).pow 2).mul (isHomogeneous_X ℂ (2 : Fin 3))
    · simpa using (isHomogeneous_X ℂ (0 : Fin 3)).pow 3
  have h := FurtherTheory.not_isNonsingularPair_hypersurface hF (x := ![0, 0, 1]) (v := ![1, 0, 0])
    (fun h => one_ne_zero (congrFun h 2)) (by simp)
    (frequently_nhds_zero fun t ht => by simpa using ht) fun j => by
      have hc' : ∀ {p : ℂ → Fin 3 → ℂ} {x : Fin 3 → ℂ}, Continuous p → p 0 = x →
          Tendsto p (𝓝[≠] 0) (𝓝 x) := fun hp h0 =>
        h0 ▸ (hp.tendsto 0).mono_left nhdsWithin_le_nhds
      fin_cases j
      · refine ⟨fun t => ![t ^ 2, t ^ 3, 1], fun _ => ![0, 0, 1], fun t => (t ^ 2)⁻¹,
          hc' (by fun_prop) (by simp), tendsto_const_nhds,
          (hc' (p := fun t => ![1, t, 0]) (by fun_prop) ?_).congr' ?_, fun t => by simp; ring⟩
        · ext k
          fin_cases k <;> simp
        · filter_upwards [self_mem_nhdsWithin] with t ht
          have ht' : t ≠ 0 := ht
          ext k
          fin_cases k <;> simp
          all_goals field_simp
      · refine ⟨fun t => ![t ^ 2, t ^ 3, 1], fun t => ![t ^ 2, -t ^ 3, 1], fun t => (2 * t ^ 3)⁻¹,
          hc' (by fun_prop) (by simp), hc' (by fun_prop) (by simp), tendsto_const_nhds.congr' ?_,
          fun t => ⟨by simp; ring, by simp; ring⟩⟩
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht' : t ≠ 0 := ht
        ext k
        fin_cases k <;> simp
        field_simp
        ring
      · refine ⟨fun t => ![0, 0, 1 + t], fun _ => ![0, 0, 1], fun t => t⁻¹,
          hc' (by fun_prop) (by simp), tendsto_const_nhds, tendsto_const_nhds.congr' ?_,
          fun t => by simp⟩
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht' : t ≠ 0 := ht
        ext k
        fin_cases k <;> simp [ht']
  simpa [FurtherTheory.hypersurface, FurtherTheory.homogeneousCoord] using h

/-- A smooth projective variety is compact, so the affine line is none. -/
theorem isEmpty_homeomorph_affineLine (S : SmoothProjectiveVariety) : IsEmpty (S.points ≃ₜ ℂ) :=
  ⟨fun e => by
    have := S.isZariskiClosed.compactSpace
    have := e.compactSpace
    exact NoncompactSpace.noncompact_univ (X := ℂ) |>.elim isCompact_univ⟩

/-- The triangle is no retract of a smooth projective variety along a regular map, so in particular
it is not isomorphic to one. -/
theorem not_exists_retraction_triangle :
    ¬ ∃ (S : SmoothProjectiveVariety) (g : C(S.points, triangle)) (h : C(triangle, S.points)),
      IsRegularPairMap _ _ g ∧ g.comp h = ContinuousMap.id triangle := by
  rintro ⟨S, g, h, hg, hgh⟩
  refine loopClass_ne_zero ?_
  have := congrArg (singularCohomologyB.map ℚ ℚ 1 h) (map_loopClass_eq_zero S g hg)
  rwa [map_zero, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp, hgh,
    singularCohomologyB.map_id] at this

/-- The maps of a truncation to the base pull closed sets back to closed sets. -/
theorem isZariskiClosedPair_preimage_toBase {V : Type} [AddCommGroup V] [Module ℂ V] {a b : ℕ}
    {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)} {r : ℕ} (D : SmoothTruncation Z r)
    (p : Fin r) {T : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)} (hT : IsZariskiClosedPair T) :
    IsZariskiClosedPair {W | ∃ h : W ∈ (D.obj p).points, (D.toBase p ⟨W, h⟩).1 ∈ T} :=
  PairVarietySanity.isZariskiClosedPair_preimage (D.isRegular_toBase p) (D.obj p).isZariskiClosed hT

/-- The faces of a truncation pull closed sets back to closed sets. -/
theorem isZariskiClosedPair_preimage_face {V : Type} [AddCommGroup V] [Module ℂ V] {a b : ℕ}
    {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)} {r : ℕ} (D : SmoothTruncation Z r)
    (p : ℕ) (hp : p + 1 < r) (i : Fin (p + 2))
    {T : Set (Grassmannian ℂ (Fin (D.obj ⟨p, Nat.lt_of_succ_lt hp⟩).dim → ℂ)
        (D.obj ⟨p, Nat.lt_of_succ_lt hp⟩).codimFst ×
      Grassmannian ℂ (Fin (D.obj ⟨p, Nat.lt_of_succ_lt hp⟩).dim → ℂ)
        (D.obj ⟨p, Nat.lt_of_succ_lt hp⟩).codimSnd)} (hT : IsZariskiClosedPair T) :
    IsZariskiClosedPair
      {W | ∃ h : W ∈ (D.obj ⟨p + 1, hp⟩).points, (D.face p hp i ⟨W, h⟩).1 ∈ T} :=
  PairVarietySanity.isZariskiClosedPair_preimage (D.isRegular_face p hp i)
    (D.obj ⟨p + 1, hp⟩).isZariskiClosed hT

/-- The three sides of a triangle have at most three ends. -/
theorem ncard_vertices_le {V : Type} [AddCommGroup V] [Module ℂ V] {a b : ℕ}
    {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)} (D : SmoothTruncation Z 3)
    (x : (D.obj 2).points) :
    (range fun k : Fin 3 × Fin 2 =>
      D.face 0 (by norm_num) k.2 (D.face 1 (by norm_num) k.1 x)).ncard ≤ 3 := by
  have h := fun i j hij => D.face_face 0 (by norm_num) i j hij x
  refine (ncard_le_ncard (t := {D.face 0 (by norm_num) 0 (D.face 1 (by norm_num) 0 x),
    D.face 0 (by norm_num) 1 (D.face 1 (by norm_num) 0 x),
    D.face 0 (by norm_num) 1 (D.face 1 (by norm_num) 1 x)}) ?_).trans
    ((ncard_insert_le _ _).trans (Nat.succ_le_succ ((ncard_insert_le _ _).trans
      (Nat.succ_le_succ (ncard_singleton _).le))))
  rintro _ ⟨⟨i, j⟩, rfl⟩
  fin_cases i <;> fin_cases j
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (h 0 0 le_rfl)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl (h 0 1 (Fin.zero_le _)))
  · exact Or.inr (Or.inr (h 1 1 le_rfl))

/-- **The Čech nerve of a union of smooth varieties.**  When all the intersections of the closed
varieties `Z i` are nonsingular, those of `p + 1` of them make up the level `p` of a semi-simplicial
smooth projective variety over their union, and each face leaves out one of them. -/
theorem exists_cechNerve {n a m : ℕ} (hn : 2 ≤ n)
    (Z : Fin m → Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) 0))
    (hZ : ∀ i, IsZariskiClosedPair (Z i))
    (hZ' : ∀ (p : ℕ) (I : Fin (p + 1) → Fin m), IsNonsingularPair (⋂ k, Z (I k))) (r : ℕ) :
    ∃ (D : SmoothTruncation (⋃ i, Z i) r)
      (e : ∀ p, (D.obj p).points ≃ Σ I : Fin (p.1 + 1) → Fin m, ↥(⋂ k, Z (I k))),
      (∀ p x, (D.toBase p x).1 = (e p x).2.1) ∧
        ∀ p hp i x, (e _ (D.face p hp i x)).1 = (e _ x).1 ∘ i.succAbove := by
  choose lab hlab using fun p : ℕ => FurtherTheory.exists_labels hn (Fin (p + 1) → Fin m)
  let e (p : ℕ) : FurtherTheory.coverLevel Z lab (fun _ => univ) p ≃
      Σ I : Fin (p + 1) → Fin m, ↥(⋂ k, Z (I k)) :=
    (FurtherTheory.coverEquiv hlab p).trans
      ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, mem_univ _⟩, x.2⟩, fun _ => rfl, fun _ => rfl⟩
  exact ⟨FurtherTheory.cechNerve hZ hZ' hlab r, fun p => e p, fun _ _ => rfl, fun p _ i x =>
    FurtherTheory.coverIndex_coverFace (fun _ _ _ _ => mem_univ _) hlab p i x⟩

/-- A point taken three times gives a truncation with a triangle whose vertices are apart. -/
theorem exists_truncation_three_vertices :
    ∃ (D : SmoothTruncation
        (univ : Set (Grassmannian ℂ (Fin 2 → ℂ) 0 × Grassmannian ℂ (Fin 2 → ℂ) 0)) 3)
      (x : (D.obj 2).points),
      D.face 0 (by norm_num) 1 (D.face 1 (by norm_num) 1 x) ≠
          D.face 0 (by norm_num) 0 (D.face 1 (by norm_num) 2 x) ∧
        D.face 0 (by norm_num) 0 (D.face 1 (by norm_num) 2 x) ≠
          D.face 0 (by norm_num) 0 (D.face 1 (by norm_num) 0 x) ∧
        D.face 0 (by norm_num) 1 (D.face 1 (by norm_num) 1 x) ≠
          D.face 0 (by norm_num) 0 (D.face 1 (by norm_num) 0 x) := by
  choose lab hlab using fun p : ℕ =>
    FurtherTheory.exists_labels (n := 2) le_rfl (Fin (p + 1) → Fin 3)
  let Z : Fin 3 → Set (Grassmannian ℂ (Fin 2 → ℂ) 0 × Grassmannian ℂ (Fin 2 → ℂ) 0) := fun _ => univ
  have hC : ∀ (p : ℕ) (i : Fin (p + 2)), ∀ I ∈ (univ : Set (Fin (p + 2) → Fin 3)),
      I ∘ i.succAbove ∈ (univ : Set (Fin (p + 1) → Fin 3)) := fun _ _ _ _ => mem_univ _
  let x : FurtherTheory.coverLevel Z lab (fun _ => univ) 2 :=
    (FurtherTheory.coverEquiv hlab 2).symm ⟨⟨id, mem_univ _⟩,
      (FurtherTheory.wholeSpace 2, FurtherTheory.wholeSpace 2), mem_iInter.2 fun _ => mem_univ _⟩
  have hx : (FurtherTheory.coverIndex x).1 = id := FurtherTheory.coverIndex_eq hlab rfl
  -- the vertex that is left after two faces
  have hidx : ∀ (i : Fin 2) (j : Fin 3), (FurtherTheory.coverIndex
      (FurtherTheory.coverFace hC 0 i (FurtherTheory.coverFace hC 1 j x))).1 0 =
        j.succAbove (i.succAbove 0) := fun i j => by
    rw [FurtherTheory.coverIndex_coverFace hC hlab, FurtherTheory.coverIndex_coverFace hC hlab, hx]
    rfl
  have hne : ∀ (i i' : Fin 2) (j j' : Fin 3),
      j.succAbove (i.succAbove 0) ≠ j'.succAbove (i'.succAbove 0) →
        FurtherTheory.coverFace hC 0 i (FurtherTheory.coverFace hC 1 j x) ≠
          FurtherTheory.coverFace hC 0 i' (FurtherTheory.coverFace hC 1 j' x) :=
            fun i i' j j' h h' =>
    h (by rw [← hidx, ← hidx, h'])
  exact ⟨FurtherTheory.coverTruncation (Z := Z) (C := fun _ => univ)
    (fun _ => PairVarietySanity.isZariskiClosedPair_univ)
    (fun p I _ => by simpa [Z] using isNonsingularPair_univ 2 0 0) hC hlab
      (fun _ => subset_univ _) 3,
    x, hne 1 0 1 2 (by decide), hne 0 0 2 0 (by decide), hne 1 0 1 0 (by decide)⟩

/-- A semi-simplicial smooth projective variety over `Z`, that is a contravariant functor on the
injective increasing maps of the sets `{0, …, p}`, has a truncation of each length. -/
noncomputable def ofFunctor {V : Type} [AddCommGroup V] [Module ℂ V] {a b : ℕ}
    {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)} (X : ℕ → SmoothProjectiveVariety)
    (map : ∀ {p q : ℕ}, (Fin (p + 1) ↪o Fin (q + 1)) → C((X q).points, (X p).points))
    (hmap : ∀ {p q : ℕ} (θ : Fin (p + 1) ↪o Fin (q + 1)), IsRegularPairMap _ _ (map θ))
    (hcomp : ∀ {p q s : ℕ} (θ : Fin (p + 1) ↪o Fin (q + 1)) (η : Fin (q + 1) ↪o Fin (s + 1)) x,
      map θ (map η x) = map (θ.trans η) x)
    (ε : ∀ p, C((X p).points, Z)) (hε : ∀ p, IsRegularPairMap _ _ (ε p))
    (hεmap : ∀ {p q : ℕ} (θ : Fin (p + 1) ↪o Fin (q + 1)) x, ε p (map θ x) = ε q x) (r : ℕ) :
    SmoothTruncation Z r where
  obj p := X p
  face p _ i := map (Fin.succAboveOrderEmb i)
  isRegular_face p _ i := hmap _
  continuous_face p _ i := (map _).continuous
  face_face p _ i j hij x := by
    rw [hcomp, hcomp]
    exact congrArg (map · x)
      (RelEmbedding.ext fun k => FurtherTheory.succAbove_succAbove_of_le hij k)
  toBase p := ε p
  isRegular_toBase p := hε p
  continuous_toBase p := (ε p).continuous
  toBase_face p _ i x := hεmap _ x

/-- **The resolution of the triangle.**  The three sides are the level `0` and the three corners the
level `1`, the two faces of a corner lying on two sides.  The class of the loop does not vanish on
the realisation, so a truncation with two levels detects it and one with a single level does not. -/
theorem exists_resolution_triangle :
    ∃ D : SmoothTruncation triangle 2, Function.Surjective (D.toBase 0) ∧
      Nat.card (D.obj 1).points = 3 ∧ (∀ x, D.face 0 one_lt_two 0 x ≠ D.face 0 one_lt_two 1 x) ∧
        singularCohomologyB.map ℚ ℚ 1 D.realisationMap loopClass ≠ 0 := by
  refine ⟨FurtherTheory.triangleResolution 2, fun y => ?_,
    FurtherTheory.card_triangleResolution_one, fun x h => ?_, ?_⟩
  · obtain ⟨k, hk⟩ := mem_iUnion.1 (FurtherTheory.iUnion_side.ge y.2)
    exact FurtherTheory.exists_coverBase_eq FurtherTheory.side_subset_triangle
      (Subsingleton.strictMono fun _ : Fin 1 => k) hk
  · exact FurtherTheory.coverFace_ne FurtherTheory.comp_succAbove_mem_sideChoices
      FurtherTheory.exists_sideLabels.choose_spec 0 Fin.zero_ne_one
        (StrictMono.injective (FurtherTheory.coverIndex x).2) h
  · rw [loopClass, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
    exact FurtherTheory.map_resolutionToCircle_ne_zero

end Module.Grassmannian.WeightFiltrationSanity
