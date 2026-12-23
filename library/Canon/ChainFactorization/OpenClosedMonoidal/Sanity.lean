/-
Tests for disjoint union on the category of open–closed surfaces.
-/
import Canon.ChainFactorization.OpenClosedMonoidal
import Canon.ChainFactorization.OpenClosedCategory.Sanity
import Canon.Lemmas.ChainFactorization.OpenPresentation.CalabiYauModule

/-!
# Tests for disjoint union on `OC^d_Λ`

* a union of objects lists the boundaries of the first factor first, the empty one is neutral,
  naturally in surfaces;
* the union of two caps is the surface of two discs, numbered in that order;
* exchange and rebracketing are strips and thin annuli between corresponding boundaries, the
  latter the identity of two equal objects, and the empty object is a strict two-sided unit;
* the union of two discs with one outgoing interval each carries no sign, nor does that of a disc
  with an incoming interval and a cap;
* objects without open, and objects without closed boundaries are closed under unions, and each
  object is the union of one of each kind;
* for odd `d` exchanging two caps costs the sign `-1`; hence the exchange of two circles, and that
  of two intervals, is not an identity, and the union depends on the order of its factors;
* the union of identities of the empty object is not zero.
-/

noncomputable section

namespace ChainFactorization.OpenClosedMonoidalTests

open CategoryTheory DGSymmetricMonoidalCategory CellularChainsTests CellList
open OpenClosedTests (annulusOne annulus_comp_cap cellHom)
open CircleCohomology hiding circle
open scoped TensorProduct

/-- An object on two branes. -/
abbrev obj (K : Type) [Field K] [CharZero K] (d : ℤ) (α : OpenClosedBoundary Bool) :
    OpenClosed K d Bool :=
  ⟨α⟩

/-- One open boundary from `false` to `true`. -/
abbrev chord : OpenClosedBoundary Bool := ⟨0, 1, fun _ => false, fun _ => true⟩

/-- A union has the closed and the open boundaries of both, those of the first factor first. -/
theorem tensorObj_boundary (K : Type) [Field K] [CharZero K] (d : ℤ) :
    (tensorObj (R := K) (obj K d circle) (obj K d loops)).boundary.numClosed = 1 ∧
      (tensorObj (R := K) (obj K d circle) (obj K d loops)).boundary.numOpen = 2 ∧
      (tensorObj (R := K) (obj K d chord) (obj K d loop)).boundary.src ⟨0, Nat.two_pos⟩ = false ∧
      (tensorObj (R := K) (obj K d chord) (obj K d loop)).boundary.src ⟨1, Nat.one_lt_two⟩ = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The empty boundary is neutral. -/
theorem tensorObj_nothing (K : Type) [Field K] [CharZero K] (d : ℤ) :
    tensorObj (R := K) (obj K d nothing) (obj K d nothing) = obj K d nothing := by
  have h : nothing.union nothing = nothing := by
    show (⟨_, _, _, _⟩ : OpenClosedBoundary Bool) = _
    exact congrArg₂ (fun s t => (⟨0, 0, s, t⟩ : OpenClosedBoundary Bool))
      (funext fun i => i.elim0) (funext fun i => i.elim0)
  exact congrArg (fun b => (⟨b⟩ : OpenClosed K d Bool)) h

/-- The union of two caps is two discs, that of the first factor first. -/
theorem tensorHom_cap (K : Type) [Field K] [CharZero K] (d : ℤ) :
    (tensorHom (chainClass K d cap : obj K d circle ⟶ obj K d nothing)
        (chainClass K d cap : obj K d circle ⟶ obj K d nothing) :
      tensorObj (R := K) (obj K d circle) (obj K d circle) ⟶
        tensorObj (R := K) (obj K d nothing) (obj K d nothing)) =
    chainClass K d ([.disc [(0, none)], .closedIn ⟨0, by decide⟩ 0,
        .disc [(1, none)], .closedIn ⟨1, by decide⟩ 1] :
      CellList (circle.union circle) (nothing.union nothing)) :=
  (CellList.unionChains_chainClass cap cap).trans rfl

/-- The disc with one outgoing interval. -/
abbrev openDisc : CellList nothing loop := [.disc [(0, some true)], .openOut 0 0]

/-- The union of two discs with an outgoing interval each is two such discs, with no sign. -/
theorem tensorHom_openDisc (K : Type) [Field K] [CharZero K] (d : ℤ) :
    (tensorHom (chainClass K d openDisc : obj K d nothing ⟶ obj K d loop)
        (chainClass K d openDisc : obj K d nothing ⟶ obj K d loop) :
      tensorObj (R := K) (obj K d nothing) (obj K d nothing) ⟶
        tensorObj (R := K) (obj K d loop) (obj K d loop)) =
    chainClass K d ([.disc [(0, some true)], .openOut ⟨0, by decide⟩ 0,
        .disc [(1, some true)], .openOut ⟨1, by decide⟩ 1] :
      CellList (nothing.union nothing) (loop.union loop)) :=
  (CellList.unionChains_chainClass openDisc openDisc).trans rfl

/-- The exchange of two open boundaries is two strips that cross over. -/
theorem braiding_open (K : Type) [Field K] [CharZero K] (d : ℤ) :
    (braiding (R := K) (obj K d chord) (obj K d loop)).hom =
      chainClass K d ([.disc [(0, some true), (2, some false)], .openOut ⟨1, by decide⟩ 2,
          .openIn ⟨0, by decide⟩ 0, .disc [(4, some true), (6, some true)],
          .openOut ⟨0, by decide⟩ 6, .openIn ⟨1, by decide⟩ 4] :
        CellList (chord.union loop) (loop.union chord)) :=
  rfl

/-- The exchange of two circles is two thin annuli that cross over, rebracketing keeps the
order. -/
theorem braiding_associator_closed (K : Type) [Field K] [CharZero K] (d : ℤ) :
    (braiding (R := K) (obj K d circle) (obj K d circle)).hom =
        chainClass K d ([.annulus ⟨1, by decide⟩ [(1, none)], .closedIn ⟨0, by decide⟩ 1,
            .annulus ⟨0, by decide⟩ [(3, none)], .closedIn ⟨1, by decide⟩ 3] :
          CellList (circle.union circle) (circle.union circle)) ∧
      (associator (R := K) (obj K d circle) (obj K d nothing) (obj K d circle)).hom =
        chainClass K d ([.annulus ⟨0, by decide⟩ [(1, none)], .closedIn ⟨0, by decide⟩ 1,
            .annulus ⟨1, by decide⟩ [(3, none)], .closedIn ⟨1, by decide⟩ 3] :
          CellList ((circle.union nothing).union circle) (circle.union (nothing.union circle))) :=
  ⟨rfl, rfl⟩

/-- Exchanging two caps of odd degree costs a sign. -/
theorem tensorHom_cap_swap (K : Type) [Field K] [CharZero K] (d : ℤ) (hd : Odd d) :
    tensorHom (chainClass K d cap : obj K d circle ⟶ obj K d nothing)
        (chainClass K d cap : obj K d circle ⟶ obj K d nothing) ≫
        (braiding (R := K) (obj K d nothing) (obj K d nothing)).hom =
      -((braiding (R := K) (obj K d circle) (obj K d circle)).hom ≫
        tensorHom (chainClass K d cap : obj K d circle ⟶ obj K d nothing)
          (chainClass K d cap : obj K d circle ⟶ obj K d nothing)) := by
  have hc : (chainClass K d cap : obj K d circle ⟶ obj K d nothing) ∈
      ChainDGCategory.homDeg (obj K d circle) (obj K d nothing) d :=
    (chainClass_mem_degree K d).2
  refine (braiding_naturality (R := K) hc hc).trans ?_
  rw [Int.negOnePow_odd _ (hd.mul hd), Units.neg_smul, one_smul]

/-- The union of the identities of the empty object is not zero. -/
theorem tensorHom_id_ne_zero (d : ℤ) :
    tensorHom (R := ℚ) (𝟙 (obj ℚ d nothing)) (𝟙 (obj ℚ d nothing)) ≠ 0 := by
  rw [tensorHom_id, tensorObj_nothing]
  exact chainClass_empty_ne_zero d

/-- Union is strictly associative, as in the source: the two bracketings are one object and the
associator is its identity. -/
theorem associator_eq_eqToHom (K L : Type) [Field K] [CharZero K] (d : ℤ)
    (X Y Z : OpenClosed K d L) :
    ∃ h : tensorObj (R := K) (tensorObj (R := K) X Y) Z =
        tensorObj (R := K) X (tensorObj (R := K) Y Z),
      (associator (R := K) X Y Z).hom = eqToHom h :=
  OpenClosed.associator_eq_eqToHom X Y Z

/-- The empty boundary type is a strict unit on both sides, naturally in all chains of surfaces. -/
theorem nothing_strict_unit (K : Type) [Field K] [CharZero K] (d : ℤ) :
    ∃ (l : ∀ X : OpenClosed K d Bool, tensorObj (R := K) (obj K d nothing) X = X)
      (r : ∀ X : OpenClosed K d Bool, tensorObj (R := K) X (obj K d nothing) = X),
      ∀ (X Y : OpenClosed K d Bool) (f : X ⟶ Y),
        tensorHom (R := K) (𝟙 (obj K d nothing)) f ≫ eqToHom (l Y) = eqToHom (l X) ≫ f ∧
          tensorHom (R := K) f (𝟙 (obj K d nothing)) ≫ eqToHom (r Y) = eqToHom (r X) ≫ f := by
  exact ⟨StrictUnitalDGSymmetricMonoidalCategory.unit_tensor (R := K),
    StrictUnitalDGSymmetricMonoidalCategory.tensor_unit (R := K), fun _ _ f =>
      ⟨StrictUnitalDGSymmetricMonoidalCategory.unit_tensorHom f,
        StrictUnitalDGSymmetricMonoidalCategory.tensorHom_unit f⟩⟩

/-- The unit of the strict structure is the boundary type without boundaries; no union with a
circle is equal to it. -/
theorem unit_eq_nothing (K : Type) [Field K] [CharZero K] (d : ℤ) :
    (StrictUnitalDGSymmetricMonoidalCategory.unit : OpenClosed K d Bool) = obj K d nothing ∧
      ∀ X : OpenClosed K d Bool,
        tensorObj (R := K) (obj K d circle) X ≠ StrictUnitalDGSymmetricMonoidalCategory.unit := by
  refine ⟨rfl, fun X h => ?_⟩
  have := congrArg (fun Y : OpenClosed K d Bool => Y.boundary.numClosed) h
  change 1 + X.boundary.numClosed = 0 at this
  omega

/-- The exchange of a boundary type with the empty one is the identity of that type. -/
theorem braiding_nothing (K : Type) [Field K] [CharZero K] (d : ℤ) (X : OpenClosed K d Bool) :
    ∃ h : tensorObj (R := K) X (obj K d nothing) = tensorObj (R := K) (obj K d nothing) X,
      (braiding (R := K) X (obj K d nothing)).hom = eqToHom h :=
  ⟨_, StrictUnitalDGSymmetricMonoidalCategory.braiding_unit X⟩

/-- The objects without closed boundaries, those of `O_Λ`, and those without open boundaries,
those of `C`, are closed under union, and every object is a union of one of each kind. -/
theorem closed_open_parts (K : Type) [Field K] [CharZero K] (d : ℤ) :
    (∀ X Y : OpenClosed K d Bool,
      ((tensorObj (R := K) X Y).boundary.numClosed = 0 ↔
          X.boundary.numClosed = 0 ∧ Y.boundary.numClosed = 0) ∧
        ((tensorObj (R := K) X Y).boundary.numOpen = 0 ↔
          X.boundary.numOpen = 0 ∧ Y.boundary.numOpen = 0)) ∧
      ∀ X : OpenClosed K d Bool, X = tensorObj (R := K)
        (obj K d ⟨X.boundary.numClosed, 0, Fin.elim0, Fin.elim0⟩)
        (obj K d ⟨0, X.boundary.numOpen, X.boundary.src, X.boundary.tgt⟩) := by
  refine ⟨fun X Y => ⟨Nat.add_eq_zero_iff, Nat.add_eq_zero_iff⟩, fun X => ?_⟩
  let e : BoundaryIso X.boundary ((⟨X.boundary.numClosed, 0, Fin.elim0, Fin.elim0⟩ :
      OpenClosedBoundary Bool).union ⟨0, X.boundary.numOpen, X.boundary.src, X.boundary.tgt⟩) :=
    { closed := finCongr (Nat.add_zero _).symm
      intervals := finCongr (Nat.zero_add _).symm
      src_eq := fun o => by simp [OpenClosedBoundary.union]; rfl
      tgt_eq := fun o => by simp [OpenClosedBoundary.union]; rfl }
  exact (OpenClosed.relabelIso_eq_eqToHom e (fun _ => rfl) fun _ => rfl).fst

/-- The union depends on the order of its factors. -/
theorem tensorObj_ne_swap (K : Type) [Field K] [CharZero K] (d : ℤ) :
    tensorObj (R := K) (obj K d chord) (obj K d loop) ≠
      tensorObj (R := K) (obj K d loop) (obj K d chord) := fun h =>
  Bool.false_ne_true (congrArg (fun X : OpenClosed K d Bool =>
    if h : 0 < X.boundary.numOpen then X.boundary.src ⟨0, h⟩ else true) h)

/-- Exchanging two copies of a surface without outgoing boundary costs the Koszul sign. -/
theorem braiding_comp_tensorHom {K : Type} [Field K] [CharZero K] {d p : ℤ}
    {X : OpenClosed K d Bool} {f : X ⟶ obj K d nothing} (hf : f ∈ ChainDGCategory.homDeg X _ p) :
    (braiding (R := K) X X).hom ≫ tensorHom f f = p.negOnePow • tensorHom f f := by
  have h := braiding_naturality (R := K) hf hf
  have hp : (p * p).negOnePow = p.negOnePow := by
    rcases Int.even_or_odd p with hp | hp
    · rw [Int.negOnePow_even _ hp, Int.negOnePow_even _ (hp.mul_left p)]
    · rw [Int.negOnePow_odd _ hp, Int.negOnePow_odd _ (hp.mul hp)]
  rw [show (braiding (R := K) (obj K d nothing) (obj K d nothing)).hom = 𝟙 _ from rfl,
    Category.comp_id, hp] at h
  refine Eq.trans ?_ (congrArg (p.negOnePow • ·) h.symm)
  rw [smul_smul, Int.units_mul_self, one_smul]

/-- The disc with one incoming interval, as a cell between sequences of intervals. -/
abbrev counit : CellList (openBoundary [(true, true)]) (openBoundary []) :=
  [.disc [(0, some true)], .openIn ⟨0, Nat.one_pos⟩ 0]

/-- In the cohomology of the circle that disc takes some element of degree `-1` to the unit. -/
theorem exists_value_counit :
    ∃ x ∈ (CircleCohomology.circle ℚ Bool).deg (openIntervals (openBoundary [(true, true)])) (-1),
      valueChains (CircleCohomology.circle ℚ Bool) rfl rfl (chainClass ℚ 1 counit) x =
        (1 : Value ℚ (openIntervals (openBoundary ([] : List (Bool × Bool))))) := by
  let Φ := CircleCohomology.circle ℚ Bool
  let g : Disc Bool := .mult [true, true, true] (by simp)
  let y : Φ.obj (openIntervals (openBoundary g.source)) :=
    Φ.perm (IntervalPerm.ofEq (openIntervals_openBoundary g.source).symm)
      (ExteriorAlgebra.ι ℚ (gen ℚ [(true, true), (true, true)] 0))
  have hy : y ∈ Φ.deg _ (-1) := Φ.perm_mem _ (mem_degree_of_mem (k := 1) (by
    show _ ∈ LinearMap.range (ExteriorAlgebra.ι ℚ) ^ 1
    rw [pow_one]; exact ⟨_, rfl⟩))
  refine ⟨valueChains Φ rfl rfl (chainClass ℚ 1 g.cell) y, ?_, ?_⟩
  · have h := valueChains_mem Φ rfl rfl (chainClass_mem (K := ℚ) (d := 1) g.cell) hy
    rwa [Disc.degree_cell] at h
  · refine (valueChains_glueChain Φ (α := openBoundary g.source)
      (β := openBoundary [(true, true)]) (γ := openBoundary []) rfl rfl rfl
      (chainClass ℚ 1 g.cell) (chainClass ℚ 1 counit) y).symm.trans ?_
    refine (congrArg (fun c => valueChains Φ (α := openBoundary g.source) (β := openBoundary [])
      rfl rfl c y) ((glueChain_chainClass (Disc.isNodal_cell g) (isNodal_counit true)).trans
        (glueSum_mult_counit ℚ 1 true true))).trans ?_
    have h := valueChains_cellBeside Φ (Disc.pairing true true) []
      (ExteriorAlgebra.ι ℚ (gen ℚ [(true, true), (true, true)] 0))
    rw [show (Disc.pairing true true).cellBeside [] = (Disc.pairing true true).cell.map
      (CellItem.mapSlots (2 * · + 1)) from rfl, chainClass_map_mapSlots_of_injOn
        (Disc.isNodal_cell _) fun a _ b _ e => by simpa using e] at h
    refine h.trans ?_
    erw [ExtendedSanity.circle_pairing ℚ true true,
      show (Disc.pairing true true).weight = 1 from rfl, one_smul]
    exact Φ.perm_ofEq_self _ _

/-- The disc with one incoming interval. -/
abbrev openCap : CellList loop nothing := [.disc [(0, some true)], .openIn 0 0]

/-- The union of a disc with an incoming interval and a cap is two discs, with no sign for the
interval that stands before the circle. -/
theorem tensorHom_openCap_cap (K : Type) [Field K] [CharZero K] (d : ℤ) :
    (tensorHom (chainClass K d openCap : obj K d loop ⟶ obj K d nothing)
        (chainClass K d cap : obj K d circle ⟶ obj K d nothing) :
      tensorObj (R := K) (obj K d loop) (obj K d circle) ⟶
        tensorObj (R := K) (obj K d nothing) (obj K d nothing)) =
    chainClass K d ([.disc [(0, some true)], .openIn ⟨0, by decide⟩ 0,
        .disc [(1, none)], .closedIn ⟨0, by decide⟩ 1] :
      CellList (loop.union circle) (nothing.union nothing)) :=
  (CellList.unionChains_chainClass openCap cap).trans rfl

/-- The union in the other order is two discs as well, with no sign for the circle that stands
before the interval. -/
theorem tensorHom_cap_openCap (K : Type) [Field K] [CharZero K] (d : ℤ) :
    (tensorHom (chainClass K d cap : obj K d circle ⟶ obj K d nothing)
        (chainClass K d openCap : obj K d loop ⟶ obj K d nothing) :
      tensorObj (R := K) (obj K d circle) (obj K d loop) ⟶
        tensorObj (R := K) (obj K d nothing) (obj K d nothing)) =
    chainClass K d ([.disc [(0, none)], .closedIn ⟨0, by decide⟩ 0,
        .disc [(1, some true)], .openIn ⟨0, by decide⟩ 1] :
      CellList (circle.union loop) (nothing.union nothing)) :=
  (CellList.unionChains_chainClass cap openCap).trans rfl

/-- The union of two discs with an incoming interval each is not zero for `d = 1`. -/
theorem tensorHom_openCap_ne_zero :
    tensorHom (cellHom ℚ 1 openCap) (cellHom ℚ 1 openCap) ≠ 0 := by
  suffices h : ∀ (α β : OpenClosedBoundary Bool), openBoundary [(true, true)] = α →
      openBoundary [] = β → ∀ o : Fin α.numOpen, o.val = 0 →
      unionChains ℚ 1 α β α β (chainClass ℚ 1 [.disc [(0, some true)], .openIn o 0])
        (chainClass ℚ 1 [.disc [(0, some true)], .openIn o 0]) ≠ 0 from
    h loop nothing (congrArg₂ (OpenClosedBoundary.mk 0 1) (funext fun i => by fin_cases i; rfl)
      (funext fun i => by fin_cases i; rfl)) (congrArg₂ (OpenClosedBoundary.mk 0 0)
        (funext fun i => i.elim0) (funext fun i => i.elim0)) 0 rfl
  rintro _ _ rfl rfl o ho
  obtain rfl : o = ⟨0, Nat.one_pos⟩ := Fin.ext ho
  intro h
  let Φ := CircleCohomology.circle ℚ Bool
  obtain ⟨x, hx, e⟩ := exists_value_counit
  have key := unionMap_valueChains Φ (α := openBoundary [(true, true)]) (β := openBoundary [])
    (α' := openBoundary [(true, true)]) (β' := openBoundary []) rfl rfl rfl rfl rfl rfl
    (chainClass ℚ 1 counit) (chainClass_mem counit) hx x
  rw [h, map_zero, LinearMap.zero_apply, smul_zero, e] at key
  have h₁ : Φ.comparison (openIntervals (openBoundary [])) (openIntervals (openBoundary []))
      ((1 : Value ℚ _) ⊗ₜ (1 : Value ℚ _)) = (1 : Value ℚ _) :=
    (product_tmul (1 : Value ℚ _) (1 : Value ℚ _)).trans (by rw [map_one, map_one, one_mul])
  exact one_ne_zero (α := Value ℚ ([] : List (Bool × Bool))) ((Φ.perm_ofEq_self _ _).symm.trans
    ((congrArg (Φ.perm (IntervalPerm.ofEq
      (openIntervals_union (openBoundary []) (openBoundary [])).symm)) h₁.symm).trans key))

/-- The union of two caps is not zero for `d = 1`: on two annuli it gives two discs. -/
theorem tensorHom_cap_ne_zero :
    tensorHom (cellHom ℚ 1 cap) (cellHom ℚ 1 cap) ≠ 0 := fun h => by
  have ha : cellHom ℚ 1 annulusOne ∈
    ChainDGCategory.homDeg (obj ℚ 1 loop) (obj ℚ 1 circle) 0 := chainClass_mem annulusOne
  have key := tensorHom_comp (cellHom ℚ 1 cap) (cellHom ℚ 1 annulusOne) ha
    (chainClass_mem_degree ℚ 1).2
  rw [h, Limits.comp_zero, zero_mul, Int.negOnePow_zero, one_smul] at key
  have e := (annulus_comp_cap ℚ).2
  exact tensorHom_openCap_ne_zero ((congrArg₂ (fun f g : obj ℚ 1 loop ⟶ obj ℚ 1 nothing =>
    tensorHom (R := ℚ) f g) e e).symm.trans key.symm)

/-- The exchange is not an identity, for intervals and for circles: with `d = 1` it changes the
sign of two discs, respectively of two caps. -/
theorem braiding_ne_id :
    (braiding (R := ℚ) (obj ℚ 1 loop) (obj ℚ 1 loop)).hom ≠ 𝟙 _ ∧
      (braiding (R := ℚ) (obj ℚ 1 circle) (obj ℚ 1 circle)).hom ≠ 𝟙 _ := by
  have key : ∀ {X : OpenClosed ℚ 1 Bool} {f : X ⟶ obj ℚ 1 nothing},
      f ∈ ChainDGCategory.homDeg X _ 1 → tensorHom (R := ℚ) f f ≠ 0 →
        (braiding (R := ℚ) X X).hom ≠ 𝟙 _ := fun {X f} hf h₀ h => by
    have h' := braiding_comp_tensorHom hf
    rw [h, Category.id_comp, Int.negOnePow_one, Units.neg_smul, one_smul] at h'
    have h₂ : (2 : ℚ) • tensorHom (R := ℚ) f f = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.2 h'
    exact h₀ ((smul_eq_zero.1 h₂).resolve_left two_ne_zero)
  exact ⟨key (chainClass_mem openCap)
    tensorHom_openCap_ne_zero, key (chainClass_mem_degree ℚ 1).2 tensorHom_cap_ne_zero⟩

end ChainFactorization.OpenClosedMonoidalTests

end
