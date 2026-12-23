/-
Dimensions of objects of a prefusion 2-category: unit, products, duals, and the sum over classes.
-/
import Canon.Lemmas.Bicategory.Presemisimple.DimNonzero
import Canon.Lemmas.Bicategory.Semistrict.TraceNondegenerate
import Canon.Lemmas.Bicategory.Semistrict.SphericalTrace
import Canon.Lemmas.Bicategory.SimpleClassCount

/-!
# Dimensions of objects in a prefusion 2-category

In a prefusion 2-category with a pivotal structure the dimension of the unit object is `1` and
the dimension of a tensor product is the product of the dimensions; when the structure is
spherical, an object and its dual have the same dimension.  In characteristic zero the quotient
`dim X / d X` of the simple objects, one from each class, sums to the dimension of the underlying
2-category, as each component then counts once: this is the normalisation in the proof of
Corollary B.5 of Douglas and Reutter.

## Main results

* `CategoryTheory.Bicategory.SemistrictMonoidal.IsPrefusion.isFinitePresemisimple`: a prefusion
  2-category is finite presemisimple.
* `CategoryTheory.Bicategory.SemistrictMonoidal.IsPrefusion.objDim_tensorUnit`, `objDim_tensorObj`,
  `objDim_dualObj`: the dimensions of the unit, of a product and of a dual.
* `CategoryTheory.Bicategory.SemistrictMonoidal.IsPrefusion.sum_objDim_div_simpleDim`: the sum
  over classes of simple objects.
* `CategoryTheory.Bicategory.SemistrictMonoidal.IsPrefusion.bicategoryDim_ne_zero`: the dimension
  of the underlying 2-category is not zero (Proposition 1.2.29).
-/

universe w' w v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- The right planar trace of an identity 2-morphism depends only on the 1-morphism. -/
theorem PlanarPivotal.rightTrace_id_congr (P : PlanarPivotal B) {a b : B} {f g : a ⟶ b}
    (h : f = g) : P.rightTrace (𝟙 f) = P.rightTrace (𝟙 g) := by
  subst h
  rfl

/-- The right planar trace of the identity of a transported 1-morphism. -/
theorem PlanarPivotal.rightTrace_id_eqToHom_comp [Bicategory.Strict B] (P : PlanarPivotal B)
    {a a' b : B} (h : a = a') (f : a' ⟶ b) :
    P.rightTrace (𝟙 (eqToHom h ≫ f)) = P.rightTrace (𝟙 f) := by
  subst h
  exact P.rightTrace_id_congr (Bicategory.Strict.id_comp f)

/-- The right planar trace of the identity of an identity 1-morphism is the identity. -/
theorem PlanarPivotal.rightTrace_id_id (P : PlanarPivotal B) (a : B) :
    P.rightTrace (𝟙 (𝟙 a)) = 𝟙 (𝟙 a) := by
  have hu := P.unit_id a
  have hc := P.counit_id a
  have h1 : P.unitL (𝟙 a) = (ρ_ (𝟙 a)).inv ≫
      eqToHom (congrArg (· ≫ 𝟙 a) (P.dual_id a)).symm := by
    have h2 : (P.adj (P.dual (𝟙 a))).unit = (P.adj (𝟙 a)).unit ≫
        eqToHom (by rw [P.dual_id, P.dual_id]) :=
      P.adj_unit_congr (P.dual_id a)
    have h3 : (P.adj (𝟙 a)).unit = (ρ_ (𝟙 a)).inv ≫
        eqToHom (congrArg (𝟙 a ≫ ·) (P.dual_id a)).symm := by
      rw [show (ρ_ (𝟙 a)).inv = (Adjunction.id a).unit from rfl, ← hu]
      simp
    rw [PlanarPivotal.unitL, h2, h3]
    simp
  have h4 : (P.adj (𝟙 a)).counit = eqToHom (congrArg (· ≫ 𝟙 a) (P.dual_id a)) ≫
      (ρ_ (𝟙 a)).hom := by
    rw [show (ρ_ (𝟙 a)).hom = (Adjunction.id a).counit from rfl, ← hc]
    simp
  rw [P.rightTrace_eq_loopTrace, h1, h4, loopTrace]
  simp

/-- Equivalent simple objects lie in one component. -/
theorem simpleComponents_mk_eq_of_equivalence [∀ a b : B, Preadditive (a ⟶ b)]
    [IsLocallyAdditive B] {X Y : {X : B // IsSimple X}}
    (he : Nonempty (Bicategory.Equivalence X.1 Y.1)) :
    (Quot.mk SameComponent X : SimpleComponents B) = Quot.mk _ Y := by
  obtain ⟨e⟩ := he
  refine Quot.sound ⟨e.hom, fun hz => X.2.1 ?_⟩
  refine (IsLocallyAdditive.isZeroObject_iff_isZero_id X.1).2 ?_
  exact (IsLocallyAdditive.isZero_comp_of_isZero_left hz e.inv).of_iso e.unit

namespace SemistrictMonoidal.IsPrefusion

variable [Bicategory.Strict B] {k : Type w'} [Field k] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)] {M : SemistrictMonoidal B} (h : M.IsPrefusion k)

include h in
/-- The underlying 2-category of a prefusion 2-category is finite presemisimple. -/
theorem isFinitePresemisimple :
    letI := h.locallyLinear
    IsFinitePresemisimple k B :=
  letI := h.locallyLinear
  { presemisimple := h.isPresemisimple
    isFiniteSemisimple := fun a b =>
      have hab := h.isFiniteSemisimpleCategory a b
      Linear.IsFiniteSemisimple.mk_of_finite_simpleClasses hab.toIsSemisimpleCategory
        (fun f g => hab.finiteDimensional_hom f g) hab.finite_simpleClasses
    finite_equivalenceClasses := h.finite_simple }

variable [IsAlgClosed k] {P : M.PlanarPivotal} (V : Pivotal P)

/-- The dimension of an object is the trace of the identity of its fold. -/
theorem objDim_eq_rightTrace_ev (A : B) :
    h.objDim V A = h.endUnitEquiv (P.rightTrace (𝟙 (V.ev A))) := by
  change h.endUnitEquiv (P.rightTrace ((M.tensorRight _).map (𝟙 (𝟙 A)) ▷ V.ev A)) = _
  rw [Functor.map_id, id_whiskerRight, P.rightTrace_id_congr
    (show (M.tensorRight (V.dualObj A)).obj (𝟙 A) ≫ V.ev A = V.ev A by
      rw [M.tensorRight_id, Bicategory.Strict.id_comp])]

/-- The trace of the identity of the fold of an object is its dimension times the identity. -/
theorem rightTrace_id_ev (A : B) :
    P.rightTrace (𝟙 (V.ev A)) = h.objDim V A • 𝟙 (𝟙 M.tensorUnit) := by
  refine h.endUnitEquiv.injective ?_
  rw [map_smul, ← h.objDim_eq_rightTrace_ev V A]
  change _ = h.objDim V A • h.endUnitEquiv 1
  rw [map_one, smul_eq_mul, mul_one]

/-- The unit object has dimension `1`. -/
theorem objDim_tensorUnit : h.objDim V M.tensorUnit = 1 := by
  have key : ∀ {a b : B} (e : a = b), P.rightTrace (𝟙 (eqToHom e)) = 𝟙 (𝟙 b) := by
    intro a b e
    subst e
    exact P.rightTrace_id_id a
  rw [h.objDim_eq_rightTrace_ev, P.rightTrace_id_congr V.ev_unit, key]
  exact map_one h.endUnitEquiv

/-- The dimension of a tensor product is the product of the dimensions. -/
theorem objDim_tensorObj (A X : B) :
    h.objDim V (M.tensorObj A X) = h.objDim V A * h.objDim V X := by
  have := h.locallyLinear
  rw [h.objDim_eq_rightTrace_ev V (M.tensorObj A X), P.rightTrace_id_congr (V.ev_tensorObj A X),
    P.rightTrace_id_eqToHom_comp, ← id_whiskerRight,
    P.toPlanarPivotal.rightTrace_whiskerRight, ← Functor.map_id, P.rightTrace_tensorLeft,
    ← Functor.map_id, P.rightTrace_tensorRight, h.rightTrace_id_ev V X]
  simp only [h.tensorRight_map_smul, Functor.map_id, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, eqToHom_trans, eqToHom_refl, h.tensorLeft_map_smul,
    LocallyLinear.smul_whiskerRight, id_whiskerRight, Iso.inv_hom_id]
  have hsmul : ∀ {a b : B} {f : a ⟶ b} (c : k) (α : f ⟶ f),
      P.rightTrace (c • α) = c • P.rightTrace α := fun c α => by
    simp [Bicategory.PlanarPivotal.rightTrace, LocallyLinear.whiskerLeft_smul, Linear.smul_comp,
      Linear.comp_smul]
  rw [hsmul, P.rightTrace_id_eqToHom_comp, map_smul, ← h.objDim_eq_rightTrace_ev, smul_eq_mul,
    mul_comm]

/-- In a spherical prefusion 2-category an object and its dual have the same dimension. -/
theorem objDim_dualObj (hV : V.IsSpherical) (A : B) :
    h.objDim V (V.dualObj A) = h.objDim V A := by
  have hfront : h.endUnitEquiv (V.frontTrace (𝟙 (𝟙 A))) = h.objDim V (V.dualObj A) := by
    rw [h.objDim_eq_rightTrace_ev]
    change h.endUnitEquiv (P.rightTrace ((M.tensorLeft _).map (𝟙 (𝟙 A)) ▷ V.evDual A)) = _
    rw [Functor.map_id, id_whiskerRight, P.rightTrace_id_congr
      (show (M.tensorLeft (V.dualObj A)).obj (𝟙 A) ≫ V.evDual A = V.evDual A by
        rw [M.tensorLeft_id, Bicategory.Strict.id_comp]),
      Pivotal.evDual, P.rightTrace_id_eqToHom_comp]
  rw [← hfront, hV.frontTrace_eq_backTrace]
  rfl

/-- Over an algebraically closed field of characteristic zero, the quotients `dim X / d X` over
one simple object `X` of each class sum to the dimension of the underlying 2-category: in each
component the `n` summands are equal, so each component counts once. -/
theorem sum_objDim_div_simpleDim [CharZero k] {ι : Type*} [Fintype ι]
    (s : ι → {X : B // IsSimple X})
    (hinj : ∀ i j, Nonempty (Bicategory.Equivalence (s i).1 (s j).1) → i = j)
    (hsurj : ∀ X : {X : B // IsSimple X}, ∃ i, Nonempty (Bicategory.Equivalence X.1 (s i).1)) :
    ∑ i, h.objDim V (s i).1 / h.simpleDim V (s i) = Bicategory.dim B k := by
  classical
  have := h.locallyLinear
  have := h.isFinitePresemisimple
  have := h.isPresemisimple.isLocallySemisimple
  let c : ι → SimpleComponents B := fun i => Quot.mk _ (s i)
  have hc : Function.Surjective c := fun q => by
    induction q using Quot.ind with
    | mk X =>
      obtain ⟨i, hi⟩ := hsurj X
      exact ⟨i, (simpleComponents_mk_eq_of_equivalence hi).symm⟩
  have : Fintype (SimpleComponents B) := Fintype.ofSurjective c hc
  have hn : ∀ i, numSimpleClassesInComponent (s i) =
      (Finset.univ.filter fun j => c j = c i).card := fun i =>
    numSimpleClassesInComponent_eq_card s hinj hsurj simpleComponents_mk_eq_of_equivalence (s i)
  rw [Bicategory.dim, finsum_eq_sum_of_fintype,
    ← Finset.sum_fiberwise_of_maps_to (g := c) (fun i _ => Finset.mem_univ (c i))]
  refine Finset.sum_congr rfl fun q _ => ?_
  obtain ⟨i₀, rfl⟩ := hc q
  have hterm : ∀ j ∈ Finset.univ.filter (fun j => c j = c i₀),
      h.objDim V (s j).1 / h.simpleDim V (s j) = (componentDim k (c i₀))⁻¹ *
        ((Finset.univ.filter fun j => c j = c i₀).card : k)⁻¹ := fun j hj => by
    have hj' : c j = c i₀ := (Finset.mem_filter.1 hj).2
    have hne := h.objDim_ne_zero V (s j).2
    rw [IsPrefusion.simpleDim, hn j, hj', ← hj', IsFinitePresemisimple.componentDim_mk, hj']
    field_simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hpos : ((Finset.univ.filter fun j => c j = c i₀).card : k) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨i₀, by simp⟩)
  field_simp

omit [IsAlgClosed k] in
include h in
/-- Over an algebraically closed field of characteristic zero the dimension of the underlying
2-category of a planar pivotal prefusion 2-category is not zero. -/
theorem bicategoryDim_ne_zero [IsAlgClosed k] [CharZero k] (P : M.PlanarPivotal) :
    Bicategory.dim B k ≠ 0 :=
  letI := h.locallyLinear
  letI := h.isFinitePresemisimple
  IsFinitePresemisimple.dim_ne_zero P.toPlanarPivotal ⟨_, h.isSimple_tensorUnit⟩

end SemistrictMonoidal.IsPrefusion

end CategoryTheory.Bicategory
