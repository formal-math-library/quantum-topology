/-
Tests for the monoidality of the graded theory through the pants products.
-/
import Canon.CGP.CobordismFunctor
import Canon.CGP.GradedMonoidality
import Canon.CGP.GradedStateSpace.Sanity
import Canon.Lemmas.CGP.EmptyUnion
import Canon.Lemmas.CGP.PantsProductNatural
import Canon.Lemmas.CGP.UnitBall.Witness

/-!
# Tests for monoidality through the pants products

On toy graded spaces the three conditions hold for the unit, and each of them can fail while the
others hold: a product may be surjective or injective only, may lose a multidegree, or may fail
to be natural.

For the graded theory the maps `𝕍(M)` and the products `P^⊔` exist, no others can have the property,
and they have it exactly when the products are bijective: the equations (21) and (22) of the source
hold for them.  The products are then isomorphisms, identity cylinders act as identities, and
multidegrees and degrees add, which is checked on vectors of three-pointed spheres of nonzero
degrees; a monoidal functor given by `𝕍` and `P^⊔` which respects the multidegrees has the property.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff
open CategoryTheory MonoidalCategory Limits

namespace CGP

namespace GradedMonoidalitySanity

variable {r : ℕ} [NeZero r]

/-- The unit of graded vector spaces, `ℂ` in degree `0`. -/
abbrev one : GradedObject ℤ (ModuleCat.{1} (ULift.{1} ℂ)) := 𝟙_ _

/-- The generator `1` of the unit in degree `0`. -/
def one₀ : one 0 :=
  (GradedObject.Monoidal.tensorUnit₀ (I := ℤ) (C := ModuleCat.{1} (ULift.{1} ℂ))).inv.hom 1

/-- The generator of the unit is not zero. -/
theorem one₀_ne_zero : one₀ ≠ 0 := by
  intro h
  have := congrArg
    (GradedObject.Monoidal.tensorUnit₀ (I := ℤ) (C := ModuleCat.{1} (ULift.{1} ℂ))).hom.hom h
  rw [map_zero] at this
  simp [one₀] at this
  exact (ULift.up_injective.ne (one_ne_zero (α := ℂ))) this

/-- An isomorphism of graded vector spaces is bijective in every degree. -/
theorem bijective_of_isIso {X Y : GradedObject ℤ (ModuleCat.{1} (ULift.{1} ℂ))} (f : X ⟶ Y)
    [IsIso f] (j : ℤ) : Function.Bijective (f j).hom := by
  have : IsIso (f j) := GradedObject.isIso_apply_of_isIso f j
  exact ConcreteCategory.bijective_of_isIso (f j)

/-- The product of the unit with itself takes `1 ⊗ 1` to `1`. -/
theorem leftUnitor_one₀ :
    (GradedObject.Monoidal.ιTensorObj one one 0 0 0 (add_zero 0) ≫ (λ_ one).hom 0).hom
      (one₀ ⊗ₜ[ULift.{1} ℂ] one₀) = one₀ := by
  have h : ((λ_ one).hom 0).hom (((λ_ one).inv 0).hom one₀) = one₀ :=
    congrArg (fun g : one 0 ⟶ one 0 => g.hom one₀) (congrFun (λ_ one).inv_hom_id 0)
  have hi : ((λ_ one).inv 0).hom one₀ =
      (GradedObject.Monoidal.ιTensorObj one one 0 0 0 (add_zero 0)).hom
        (one₀ ⊗ₜ[ULift.{1} ℂ] one₀) := by
    rfl
  exact (congrArg (fun z => ((λ_ one).hom 0).hom z) hi).symm.trans h

/-- An example: the unit with its unit product, the identity maps and the whole space in every
multidegree. -/
theorem isMultigradedMonoidal_unit :
    IsMultigradedMonoidal (r := r) (fun _ => one) (fun _ _ _ => Set.univ)
      (fun _ _ => True) (fun _ _ _ => True) (fun _ => 𝟙 one)
      (fun _ _ => (λ_ one).hom) :=
  ⟨fun _ => trivial, fun _ _ => trivial, fun _ _ j => bijective_of_isIso _ j,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial, fun _ _ _ _ => by simp⟩

/-- Something that fails: the zero products are not bijective. -/
theorem not_isMultigradedMonoidal_zero :
    ¬ IsMultigradedMonoidal (r := r) (fun _ => one) (fun _ _ _ => Set.univ)
      (fun _ _ => True) (fun _ _ _ => True) (fun _ => 𝟙 one)
      (fun _ _ _ => 0) := fun h => by
  obtain ⟨z, hz⟩ := (h.2.2.1 (DecoratedSurface.empty r) (DecoratedSurface.empty r) 0).2 one₀
  exact one₀_ne_zero hz.symm

/-- Something that fails: with parts which are everything on connected surfaces and in the
multidegrees which are not zero, and `0` in the multidegree zero of the other surfaces, the
product of two spheres does not respect the multidegrees, although it respects the degrees, is
bijective and is natural. -/
theorem not_isMultigradedMonoidal_part :
    ¬ IsMultigradedMonoidal (r := r) (fun _ => one)
      (fun S k m => {x : one m | x = 0 ∨ S.numComponentsB ≤ 1 ∨ ∃ i, k i ≠ 0})
      (fun _ _ => True) (fun _ _ _ => True) (fun _ => 𝟙 one)
      (fun _ _ => (λ_ one).hom) := fun h => by
  have hk : ∑ _i : Fin (sphere r 0).numComponentsB, (0 : ℤ) = 0 := Finset.sum_const_zero
  have := h.2.2.2.1 (sphere r 0) (sphere r 0) (fun _ => 0) (fun _ => 0) 0 0 0 (add_zero 0) hk hk
    one₀ (Or.inr (Or.inl le_rfl)) one₀ (Or.inr (Or.inl le_rfl))
  rcases this with h0 | h2 | ⟨i, hi⟩
  · exact one₀_ne_zero (leftUnitor_one₀.symm.trans h0)
  · exact absurd (show 1 + 1 ≤ 1 from h2) (by omega)
  · have h00 : ∀ i, Fin.append (fun _ : Fin 1 => (0 : ℤ)) (fun _ : Fin 1 => (0 : ℤ)) i = 0 := by
      decide
    exact hi (h00 i)

/-- Something that fails: the maps `2 • id` do not commute with bijective products, as both
factors are doubled on one side. -/
theorem not_isMultigradedMonoidal_scalar :
    ¬ IsMultigradedMonoidal (r := r) (fun _ => one) (fun _ _ _ => Set.univ)
      (fun _ _ => True) (fun _ _ _ => True)
      (fun _ i => (2 : ULift.{1} ℂ) • 𝟙 (one i))
      (fun _ _ => (λ_ one).hom) := fun h => by
  obtain ⟨I, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl (DecoratedSurface.empty r)
  have hIe : IsEmpty I.toBordismB.carrier := hI.isEmpty
  obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isDisjointUnion_of_isEmpty I I
  have h1 := congrArg (fun g : one ⊗ one ⟶ one =>
    (GradedObject.Monoidal.ιTensorObj one one 0 0 0 (add_zero 0) ≫ g 0).hom
      (one₀ ⊗ₜ[ULift.{1} ℂ] one₀)) (h.2.2.2.2 I I X hX)
  erw [GradedObject.Monoidal.ι_tensorHom_assoc] at h1
  have h2 : (GradedObject.Monoidal.ιTensorObj one one 0 0 0 (add_zero 0) ≫ (λ_ one).hom 0).hom
      ((((2 : ULift.{1} ℂ) • one₀) ⊗ₜ[ULift.{1} ℂ] ((2 : ULift.{1} ℂ) • one₀))) =
      (2 : ULift.{1} ℂ) • ((GradedObject.Monoidal.ιTensorObj one one 0 0 0 (add_zero 0) ≫
        (λ_ one).hom 0).hom (one₀ ⊗ₜ[ULift.{1} ℂ] one₀)) := h1
  rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, map_smul, leftUnitor_one₀,
    ← sub_eq_zero, ← sub_smul, smul_eq_zero] at h2
  rcases h2 with h2 | h2
  · exact absurd (congrArg ULift.down h2) (by norm_num [ULift.sub_down, ULift.mul_down])
  · exact one₀_ne_zero h2

/-- Something that fails: maps which are asked to be zero cannot be identities. -/
theorem not_isMultigradedMonoidal_map :
    ¬ IsMultigradedMonoidal (r := r) (fun _ => one) (fun _ _ _ => Set.univ)
      (fun _ f => f = fun _ => 0) (fun _ _ _ => True) (fun _ => 𝟙 one)
      (fun _ _ => (λ_ one).hom) := fun h => by
  obtain ⟨I, -⟩ := DecoratedCobordism.exists_isMappingCylinder_refl (DecoratedSurface.empty r)
  exact one₀_ne_zero (congrArg (fun g : one ⟶ one => (g 0).hom one₀) (h.1 I))

/-- Something that fails: products which are asked to be zero cannot be the unit product. -/
theorem not_isMultigradedMonoidal_product :
    ¬ IsMultigradedMonoidal (r := r) (fun _ => one) (fun _ _ _ => Set.univ)
      (fun _ _ => True) (fun _ _ f => f = fun _ => 0) (fun _ => 𝟙 one)
      (fun _ _ => (λ_ one).hom) := fun h => by
  have h0 := congrArg (fun g : one ⊗ one ⟶ one =>
    (GradedObject.Monoidal.ιTensorObj one one 0 0 0 (add_zero 0) ≫ g 0).hom
      (one₀ ⊗ₜ[ULift.{1} ℂ] one₀)) (h.2.1 (sphere r 0) (sphere r 0))
  exact one₀_ne_zero ((leftUnitor_one₀.symm.trans h0).trans (by simp))

/-! ### A product that is surjective and not injective -/

/-- `ℂ` in every degree. -/
abbrev allDegrees : GradedObject ℤ (ModuleCat.{1} (ULift.{1} ℂ)) :=
  fun _ => ModuleCat.of (ULift.{1} ℂ) (ULift.{1} ℂ)

/-- The multiplication of Laurent polynomials, degree by degree. -/
def mulDegrees : allDegrees ⊗ allDegrees ⟶ allDegrees := fun _ =>
  GradedObject.Monoidal.tensorObjDesc (X₁ := allDegrees) (X₂ := allDegrees) fun _ _ _ =>
    ModuleCat.ofHom (TensorProduct.lid (ULift.{1} ℂ) (ULift.{1} ℂ)).toLinearMap

/-- The multiplication on a homogeneous summand. -/
theorem mulDegrees_apply (a b j : ℤ) (h : a + b = j) (x y : ULift.{1} ℂ) :
    (mulDegrees j).hom ((GradedObject.Monoidal.ιTensorObj allDegrees allDegrees a b j h).hom
      (x ⊗ₜ[ULift.{1} ℂ] y)) = x * y := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, mulDegrees,
    GradedObject.Monoidal.ι_tensorObjDesc]
  rfl

/-- Surjectivity is not enough: the multiplication of Laurent polynomials is surjective in every
degree, sends `1 ⊗ 1` in the degrees `(0, 0)` and `(1, -1)` to the same vector, and is not
multigraded monoidal. -/
theorem not_isMultigradedMonoidal_mul :
    (∀ j, Function.Surjective (mulDegrees j).hom) ∧
      ¬ IsMultigradedMonoidal (r := r) (fun _ => allDegrees) (fun _ _ _ => Set.univ)
      (fun _ _ => True) (fun _ _ _ => True)
        (fun _ => 𝟙 allDegrees) (fun _ _ => mulDegrees) := by
  refine ⟨fun j x =>
    ⟨(GradedObject.Monoidal.ιTensorObj allDegrees allDegrees 0 j j (zero_add j)).hom
    ((1 : ULift.{1} ℂ) ⊗ₜ[ULift.{1} ℂ] x), (mulDegrees_apply 0 j j _ 1 x).trans (one_mul x)⟩,
    fun h => ?_⟩
  have he := (h.2.2.1 (DecoratedSurface.empty r) (DecoratedSurface.empty r) 0).1
    ((mulDegrees_apply 0 0 0 (zero_add 0) 1 1).trans
      (mulDegrees_apply 1 (-1) 0 (by norm_num) 1 1).symm)
  let φ : (allDegrees ⊗ allDegrees : GradedObject ℤ (ModuleCat.{1} (ULift.{1} ℂ))) 0 ⟶
      allDegrees 0 :=
    GradedObject.Monoidal.tensorObjDesc (X₁ := allDegrees) (X₂ := allDegrees) fun a _ _ =>
      if a = 0 then ModuleCat.ofHom (TensorProduct.lid (ULift.{1} ℂ) (ULift.{1} ℂ)).toLinearMap
      else 0
  have h1 := congrArg φ.hom he
  simp only [φ] at h1
  erw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, GradedObject.Monoidal.ι_tensorObjDesc,
    ← LinearMap.comp_apply, ← ModuleCat.hom_comp, GradedObject.Monoidal.ι_tensorObjDesc,
    if_pos rfl, if_neg one_ne_zero] at h1
  exact one_ne_zero ((one_mul (1 : ULift.{1} ℂ)).symm.trans h1)

/-! ### A product that is injective and not surjective -/

/-- `0` for connected surfaces and the unit otherwise. -/
def skipConnected (S : DecoratedSurface r) : GradedObject ℤ (ModuleCat.{1} (ULift.{1} ℂ)) :=
  if S.numComponentsB = 1 then fun _ => ModuleCat.of (ULift.{1} ℂ) PUnit else one

/-- The product which is the unit product where no factor is connected, and `0` elsewhere. -/
def skipProduct (S T : DecoratedSurface r) :
    skipConnected S ⊗ skipConnected T ⟶ skipConnected (S.sum T) :=
  if h : S.numComponentsB ≠ 1 ∧ T.numComponentsB ≠ 1 then
    (eqToHom (if_neg h.1) ⊗ₘ eqToHom (if_neg h.2)) ≫ (λ_ one).hom ≫
      eqToHom (if_neg (show (S.sum T).numComponentsB ≠ 1 from fun hc => by
        change S.numComponentsB + T.numComponentsB = 1 at hc
        omega)).symm
  else fun _ => 0

omit [NeZero r] in
/-- A graded tensor product with a connected factor is zero in every degree. -/
theorem subsingleton_skip {S T : DecoratedSurface r}
    (h : S.numComponentsB = 1 ∨ T.numComponentsB = 1) (j : ℤ) :
    Subsingleton ↑((skipConnected S ⊗ skipConnected T) j) := by
  have h0 : 𝟙 ((skipConnected S ⊗ skipConnected T) j) = 0 := by
    refine GradedObject.Monoidal.tensorObj_ext _ _ fun a b hab => ?_
    refine ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
    have hxy : x ⊗ₜ[ULift.{1} ℂ] y = 0 := by
      rcases h with h | h
      · have : Subsingleton ↑(skipConnected S a) := by
          rw [skipConnected, if_pos h]
          infer_instance
        rw [Subsingleton.elim x 0, TensorProduct.zero_tmul]
      · have : Subsingleton ↑(skipConnected T b) := by
          rw [skipConnected, if_pos h]
          infer_instance
        rw [Subsingleton.elim y 0, TensorProduct.tmul_zero]
    rw [hxy, map_zero, map_zero]
  refine ⟨fun x y => ?_⟩
  have hz : ∀ z : ↑((skipConnected S ⊗ skipConnected T) j), z = 0 := fun z =>
    congrArg (fun g : (skipConnected S ⊗ skipConnected T) j ⟶
      (skipConnected S ⊗ skipConnected T) j => g.hom z) h0
  rw [hz x, hz y]

/-- Injectivity is not enough: these products are injective and commute with the zero maps, and
are not bijective on two spheres, whose spaces are zero and whose union has a non-zero one. -/
theorem not_isMultigradedMonoidal_skip :
    (∀ (S T : DecoratedSurface r) (j : ℤ), Function.Injective (skipProduct S T j).hom) ∧
      ¬ IsMultigradedMonoidal (r := r) skipConnected (fun _ _ _ => Set.univ)
      (fun _ _ => True) (fun _ _ _ => True)
        (fun _ _ => 0) skipProduct := by
  refine ⟨fun S T j => ?_, fun h => ?_⟩
  · by_cases hc : S.numComponentsB ≠ 1 ∧ T.numComponentsB ≠ 1
    · rw [skipProduct, dif_pos hc]
      exact (bijective_of_isIso
        ((MonoidalCategory.tensorIso (eqToIso (if_neg hc.1)) (eqToIso (if_neg hc.2))) ≪≫ λ_ one ≪≫
          eqToIso (if_neg (show (S.sum T).numComponentsB ≠ 1 from fun h1 => by
            change S.numComponentsB + T.numComponentsB = 1 at h1
            omega)).symm).hom j).1
    · have := subsingleton_skip (S := S) (T := T) (by omega) j
      exact fun x y _ => Subsingleton.elim x y
  · have hs : (sphere r 0).numComponentsB = 1 := rfl
    have := subsingleton_skip (S := sphere r 0) (T := sphere r 0) (Or.inl hs) 0
    have hsub : Subsingleton ↑(skipConnected ((sphere r 0).sum (sphere r 0)) 0) :=
      (h.2.2.1 (sphere r 0) (sphere r 0) 0).2.subsingleton
    have he : skipConnected ((sphere r 0).sum (sphere r 0)) = one :=
      if_neg (show ¬ (1 + 1 = 1) by omega)
    rw [he] at hsub
    exact one₀_ne_zero (Subsingleton.elim _ _)

/-! ### A product that is bijective in one degree only -/

/-- `ℂ` in the degree `1`. -/
def degreeOne : GradedObject ℤ (ModuleCat.{1} (ULift.{1} ℂ)) := fun j =>
  if j = 1 then ModuleCat.of (ULift.{1} ℂ) (ULift.{1} ℂ) else ModuleCat.of (ULift.{1} ℂ) PUnit

theorem subsingleton_degreeOne {j : ℤ} (hj : j ≠ 1) : Subsingleton ↑(degreeOne j) := by
  rw [degreeOne, if_neg hj]
  infer_instance

/-- The zero product of `ℂ` in the degree `1` with itself is bijective in the degree `0`, where
source and target vanish. -/
theorem bijective_degreeOne_zero :
    Function.Bijective ((0 : (degreeOne ⊗ degreeOne) 0 ⟶ degreeOne 0)).hom := by
  have h0 : 𝟙 ((degreeOne ⊗ degreeOne) 0) = 0 := by
    refine GradedObject.Monoidal.tensorObj_ext _ _ fun a b hab => ?_
    refine ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
    have hxy : x ⊗ₜ[ULift.{1} ℂ] y = 0 := by
      by_cases ha : a = 1
      · have := subsingleton_degreeOne (j := b) (by omega)
        rw [Subsingleton.elim y 0, TensorProduct.tmul_zero]
      · have := subsingleton_degreeOne ha
        rw [Subsingleton.elim x 0, TensorProduct.zero_tmul]
    rw [hxy, map_zero, map_zero]
  have hz : ∀ z : ↑((degreeOne ⊗ degreeOne) 0), z = 0 := fun z =>
    congrArg (fun g : (degreeOne ⊗ degreeOne) 0 ⟶ (degreeOne ⊗ degreeOne) 0 => g.hom z) h0
  have := subsingleton_degreeOne (j := 0) (by norm_num)
  exact ⟨fun x y _ => (hz x).trans (hz y).symm, fun x => ⟨0, Subsingleton.elim _ _⟩⟩

/-- The degree `0` is not enough: the zero products of `ℂ` in the degree `1` are natural and
bijective in the degree `0`, and miss the degree `1`. -/
theorem not_isMultigradedMonoidal_degreeOne :
    ¬ IsMultigradedMonoidal (r := r) (fun _ => degreeOne) (fun _ _ _ => Set.univ)
      (fun _ _ => True) (fun _ _ _ => True) (fun _ => 𝟙 degreeOne) (fun _ _ _ => 0) := fun h => by
  have hs : Subsingleton ↑(degreeOne 1) := ⟨fun x y => by
    obtain ⟨u, hu⟩ := (h.2.2.1 (DecoratedSurface.empty r) (DecoratedSurface.empty r) 1).2 x
    obtain ⟨v, hv⟩ := (h.2.2.1 (DecoratedSurface.empty r) (DecoratedSurface.empty r) 1).2 y
    exact hu.symm.trans hv⟩
  rw [degreeOne, if_pos rfl] at hs
  exact zero_ne_one (Subsingleton.elim (0 : ULift.{1} ℂ) 1)

/-! ### The graded theory -/

/-- The products of a monoidal `𝕍` are isomorphisms of graded vector spaces. -/
theorem IsMonoidalThroughPants.isIso
    {map : ∀ {S T : DecoratedSurface r}, DecoratedCobordism S T →
      (GradedStateSpace S ⟶ GradedStateSpace T)}
    {P : ∀ S T : DecoratedSurface r,
      GradedStateSpace S ⊗ GradedStateSpace T ⟶ GradedStateSpace (S.sum T)}
    (h : CGP.IsMonoidalThroughPants map P) (S T : DecoratedSurface r) : IsIso (P S T) := by
  have : ∀ j, IsIso (P S T j) := fun j =>
    (ConcreteCategory.isIso_iff_bijective _).2 (h.2.2.1 S T j)
  exact GradedObject.isIso_of_isIso_apply (P S T)

/-- A value: `𝕍` of an identity cylinder is the identity, whatever the data are. -/
theorem IsMonoidalThroughPants.map_eq_id
    {map : ∀ {S T : DecoratedSurface r}, DecoratedCobordism S T →
      (GradedStateSpace S ⟶ GradedStateSpace T)}
    {P : ∀ S T : DecoratedSurface r,
      GradedStateSpace S ⊗ GradedStateSpace T ⟶ GradedStateSpace (S.sum T)}
    (h : CGP.IsMonoidalThroughPants map P) {S : DecoratedSurface r}
    {M : DecoratedCobordism S S}
    (hM : M.IsMappingCylinder (Diffeomorph.refl _ S.surface.carrier _)) :
    map M = 𝟙 (GradedStateSpace S) :=
  (h.1 M).eq_id hM

/-- A property: vectors of multidegrees `k` and `k'` multiply to one of multidegree `(k, k')`,
whose degree is the sum of the degrees. -/
theorem IsMonoidalThroughPants.mem_gradedMultidegreePart
    {map : ∀ {S T : DecoratedSurface r}, DecoratedCobordism S T →
      (GradedStateSpace S ⟶ GradedStateSpace T)}
    {P : ∀ S T : DecoratedSurface r,
      GradedStateSpace S ⊗ GradedStateSpace T ⟶ GradedStateSpace (S.sum T)}
    (h : CGP.IsMonoidalThroughPants map P) {S T : DecoratedSurface r}
    (k : Fin S.numComponentsB → ℤ) (k' : Fin T.numComponentsB → ℤ) {d : ℤ}
    (hd : ∑ i, k i + ∑ i, k' i = d) (hd' : ∑ i, Fin.append k k' i = d)
    {x : StateSpace r (S.sum (sphere r (-∑ i, k i)))}
    (hx : x ∈ gradedMultidegreePart S k _ rfl)
    {y : StateSpace r (T.sum (sphere r (-∑ i, k' i)))}
    (hy : y ∈ gradedMultidegreePart T k' _ rfl) :
    ((GradedObject.Monoidal.ιTensorObj (GradedStateSpace S) (GradedStateSpace T)
      (∑ i, k i) (∑ i, k' i) d hd ≫ P S T d).hom (x ⊗ₜ[ULift.{1} ℂ] y) :
        StateSpace r ((S.sum T).sum (sphere r (-d)))) ∈
      gradedMultidegreePart (S.sum T) (Fin.append k k') d hd' :=
  (h.2.2.2.1 S T k k' _ _ d hd rfl rfl x ⟨rfl, hx⟩ y ⟨rfl, hy⟩).2

/-- A monoidal functor from decorated cobordisms given by `𝕍` and `P^⊔` which respects the
multidegrees is monoidal through `P^⊔`. -/
theorem isMonoidalThroughPants_of_isMonoidalCobordismFunctor
    {map : ∀ {S T : DecoratedSurface r}, DecoratedCobordism S T →
      (GradedStateSpace S ⟶ GradedStateSpace T)}
    {μ : ∀ S T : DecoratedSurface r,
      GradedStateSpace S ⊗ GradedStateSpace T ≅ GradedStateSpace (S.sum T)}
    {ε : 𝟙_ (GradedObject ℤ (ModuleCat.{1} (ULift.{1} ℂ))) ≅
      GradedStateSpace (DecoratedSurface.empty r)}
    (hF : IsMonoidalCobordismFunctor GradedStateSpace map μ ε)
    (hmap : ∀ {S T : DecoratedSurface r} (M : DecoratedCobordism S T), IsGradedStateMap M (map M))
    (hμ : ∀ S T : DecoratedSurface r, IsTensorMap S T (μ S T).hom)
    (hk : ∀ (S T : DecoratedSurface r) (k : Fin S.numComponentsB → ℤ)
      (k' : Fin T.numComponentsB → ℤ) (m n j : ℤ) (h : m + n = j) (hm : ∑ i, k i = m)
      (hn : ∑ i, k' i = n) (hj : ∑ i, Fin.append k k' i = j)
      (x : StateSpace r (S.sum (sphere r (-m)))) (y : StateSpace r (T.sum (sphere r (-n)))),
      x ∈ gradedMultidegreePart S k m hm → y ∈ gradedMultidegreePart T k' n hn →
        ((GradedObject.Monoidal.ιTensorObj (GradedStateSpace S) (GradedStateSpace T) m n j h ≫
          (μ S T).hom j).hom (x ⊗ₜ[ULift.{1} ℂ] y) :
            StateSpace r ((S.sum T).sum (sphere r (-j)))) ∈
          gradedMultidegreePart (S.sum T) (Fin.append k k') j hj) :
    CGP.IsMonoidalThroughPants map fun S T => (μ S T).hom := by
  refine ⟨hmap, hμ, fun S T j => bijective_of_isIso _ j, ?_,
    fun M M' X hX => hF.μ_natural M M' X hX⟩
  intro S T k k' m n j h hm hn x hx y hy
  obtain ⟨hm, hx⟩ := hx
  obtain ⟨hn, hy⟩ := hy
  have hj : ∑ i, Fin.append k k' i = j := by
    rw [Fin.sum_univ_add]
    simp [hm, hn, h]
  exact ⟨hj, hk S T k k' m n j h hm hn hj x y hx hy⟩

/-- The map `𝕍(M)` is, in every degree, one linear map which is the map `V` of all the unions. -/
theorem exists_linearMap_of_isGradedStateMap {S T : DecoratedSurface r}
    {M : DecoratedCobordism S T} {F : GradedStateSpace S ⟶ GradedStateSpace T}
    (hF : IsGradedStateMap M F) (m : ℤ) :
    ∃ g : StateSpace r (S.sum (sphere r (-m))) →ₗ[ℂ] StateSpace r (T.sum (sphere r (-m))),
      (∀ (I : DecoratedCobordism (sphere r (-m)) (sphere r (-m)))
        (X : DecoratedCobordism (S.sum (sphere r (-m))) (T.sum (sphere r (-m)))),
        I.IsMappingCylinder (Diffeomorph.refl (𝓡 2) (sphere r (-m)).surface.carrier ∞) →
          M.IsDisjointUnion I X → IsStateMap X g) ∧
      ∀ x : StateSpace r (S.sum (sphere r (-m))), (F m).hom x = g x := by
  obtain ⟨I, X, hI, hX⟩ := (hF m).1
  obtain ⟨g, -, hg⟩ := (hF m).2 I X hI hX
  refine ⟨g, fun I' X' hI' hX' => ?_, hg⟩
  obtain ⟨g', hg', h'⟩ := (hF m).2 I' X' hI' hX'
  rwa [show g = g' from LinearMap.ext fun x => (hg x).symm.trans (h' x)]

/-- Equation (21) of the source: the maps `𝕍(M)` commute with the products `P^⊔`. -/
theorem tensorHom_comp_of_isTensorMap {S T S' T' : DecoratedSurface r}
    {M : DecoratedCobordism S T} {M' : DecoratedCobordism S' T'}
    {X : DecoratedCobordism (S.sum S') (T.sum T')} (hX : M.IsDisjointUnion M' X)
    {F : GradedStateSpace S ⟶ GradedStateSpace T} (hF : IsGradedStateMap M F)
    {G : GradedStateSpace S' ⟶ GradedStateSpace T'} (hG : IsGradedStateMap M' G)
    {H : GradedStateSpace (S.sum S') ⟶ GradedStateSpace (T.sum T')} (hH : IsGradedStateMap X H)
    {P : GradedStateSpace S ⊗ GradedStateSpace S' ⟶ GradedStateSpace (S.sum S')}
    (hP : IsTensorMap S S' P)
    {Q : GradedStateSpace T ⊗ GradedStateSpace T' ⟶ GradedStateSpace (T.sum T')}
    (hQ : IsTensorMap T T' Q) : (F ⊗ₘ G) ≫ Q = P ≫ H := by
  funext j
  refine GradedObject.Monoidal.tensorObj_ext _ _ fun m n h => ?_
  refine ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
  obtain ⟨p, hp, hp'⟩ := hP m n j h
  obtain ⟨q, hq, hq'⟩ := hQ m n j h
  obtain ⟨f, hf, hf'⟩ := exists_linearMap_of_isGradedStateMap hF m
  obtain ⟨g, hg, hg'⟩ := exists_linearMap_of_isGradedStateMap hG n
  obtain ⟨k, hk, hk'⟩ := exists_linearMap_of_isGradedStateMap hH j
  have key := hp.naturality hq hX hf hg hk x y
  have e1 : (GradedObject.Monoidal.ιTensorObj (GradedStateSpace S) (GradedStateSpace S') m n j h ≫
      (P ≫ H) j).hom (x ⊗ₜ[ULift.{1} ℂ] y) = k (p x y) :=
    (congrArg (H j).hom (hp' x y)).trans (hk' _)
  have e2 : (GradedObject.Monoidal.ιTensorObj (GradedStateSpace S) (GradedStateSpace S') m n j h ≫
      ((F ⊗ₘ G) ≫ Q) j).hom (x ⊗ₜ[ULift.{1} ℂ] y) = q (f x) (g y) := by
    have := GradedObject.Monoidal.ι_tensorHom_assoc F G m n j h (Q j)
    refine (congrArg (fun u => ModuleCat.Hom.hom u (x ⊗ₜ[ULift.{1} ℂ] y)) this).trans ?_
    refine Eq.trans ?_ (hq' (f x) (g y))
    exact congrArg₂ (fun a b => (GradedObject.Monoidal.ιTensorObj (GradedStateSpace T)
      (GradedStateSpace T') m n j h ≫ Q j).hom (a ⊗ₜ[ULift.{1} ℂ] b)) (hf' x) (hg' y)
  exact (e2.trans key.symm).trans e1.symm

/-- The multidegrees and the commutation with the maps `𝕍(M)` come for free, by the equations
(21) and (22) of the source: the maps `𝕍(M)` and the products `P^⊔` have the property exactly
when the products are bijective. -/
theorem isMonoidalThroughPants_iff_bijective
    {map : ∀ {S T : DecoratedSurface r}, DecoratedCobordism S T →
      (GradedStateSpace S ⟶ GradedStateSpace T)}
    {P : ∀ S T : DecoratedSurface r,
      GradedStateSpace S ⊗ GradedStateSpace T ⟶ GradedStateSpace (S.sum T)}
    (hmap : ∀ {S T : DecoratedSurface r} (M : DecoratedCobordism S T), IsGradedStateMap M (map M))
    (hP : ∀ S T : DecoratedSurface r, IsTensorMap S T (P S T)) :
    CGP.IsMonoidalThroughPants map P ↔
      ∀ (S T : DecoratedSurface r) (j : ℤ), Function.Bijective ((P S T) j).hom := by
  refine ⟨fun h => h.2.2.1, fun hb => ⟨hmap, hP, hb, ?_, fun M M' X hX =>
    tensorHom_comp_of_isTensorMap hX (hmap M) (hmap M') (hmap X) (hP _ _) (hP _ _)⟩⟩
  rintro S T k k' m n j h - - x ⟨hm, hx⟩ y ⟨hn, hy⟩
  have hj : ∑ i, Fin.append k k' i = j := by
    rw [Fin.sum_univ_add]
    simp [hm, hn, h]
  exact ⟨hj, (hP S T).mem_gradedMultidegreePart hm hn h hj hx hy⟩

/-- The summand of the degrees `(m, n)` in a graded tensor product is embedded, and a tensor in it
with a factor which is not zero vanishes only if the other factor does. -/
theorem eq_zero_of_ιTensorObj_tmul {X Y : GradedObject ℤ (ModuleCat.{1} (ULift.{1} ℂ))}
    {m n j : ℤ} (h : m + n = j) {u : X m} {y : Y n} (hy : y ≠ 0)
    (h0 : (GradedObject.Monoidal.ιTensorObj X Y m n j h).hom (u ⊗ₜ[ULift.{1} ℂ] y) = 0) :
    u = 0 := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual (ULift.{1} ℂ) (Y n), f y ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hy ((Module.forall_dual_apply_eq_zero_iff (ULift.{1} ℂ) y).1 hc)
  let c : X m ⊗ Y n ⟶ X m := ModuleCat.ofHom
    (TensorProduct.lift ((LinearMap.lsmul (ULift.{1} ℂ) (X m)).flip.compl₂ f))
  let φ : (X ⊗ Y : GradedObject ℤ (ModuleCat.{1} (ULift.{1} ℂ))) j ⟶ X m :=
    GradedObject.Monoidal.tensorObjDesc fun a b _ =>
      if e : a = m ∧ b = n then eqToHom (by rw [e.1, e.2]) ≫ c else 0
  have h1 := congrArg φ.hom h0
  rw [map_zero] at h1
  simp only [φ] at h1
  erw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, GradedObject.Monoidal.ι_tensorObjDesc,
    dif_pos ⟨rfl, rfl⟩, eqToHom_refl, Category.id_comp] at h1
  have h2 : f y • u = 0 := h1
  exact (smul_eq_zero.1 h2).resolve_left hf

/-- The multidegree is read off a product: if the product of `x` with a vector which is not zero
has the multidegree `(k, l)`, then `x` has the multidegree `k` on the components of its surface and
the opposite degree on the added sphere. -/
theorem IsMonoidalThroughPants.mem_multidegreePart_left
    {map : ∀ {S T : DecoratedSurface r}, DecoratedCobordism S T →
      (GradedStateSpace S ⟶ GradedStateSpace T)}
    {P : ∀ S T : DecoratedSurface r,
      GradedStateSpace S ⊗ GradedStateSpace T ⟶ GradedStateSpace (S.sum T)}
    (h : CGP.IsMonoidalThroughPants map P) {S T : DecoratedSurface r} {m n j : ℤ} (hj : m + n = j)
    {x : StateSpace r (S.sum (sphere r (-m)))} {y : StateSpace r (T.sum (sphere r (-n)))}
    (hy : y ≠ 0) (k : Fin S.numComponentsB → ℤ) (l : Fin T.numComponentsB → ℤ)
    (hkl : ∑ i, Fin.append k l i = j)
    (hxy : (GradedObject.Monoidal.ιTensorObj (GradedStateSpace S) (GradedStateSpace T) m n j hj ≫
      P S T j).hom (x ⊗ₜ[ULift.{1} ℂ] y) ∈ gradedMultidegreePart (S.sum T) (Fin.append k l) j hkl) :
    x ∈ multidegreePart (S.sum (sphere r (-m))) (sphereMultidegree k (∑ i, k i)) := by
  obtain ⟨p, hp, hp'⟩ := h.2.1 S T m n j hj
  rw [hp'] at hxy
  refine (mem_multidegreePart_iff (S.sum (sphere r (-m))) _ x).2 fun φ => ?_
  change Fin (S.numComponentsB + 1) → ℂ at φ
  let α : Fin S.numComponentsB → ℂ := fun i => φ (Fin.castAdd 1 i)
  let a : ℂ := φ (Fin.natAdd S.numComponentsB 0)
  let c : ℂ := qPow r (-(2 * (if Even r then r / 2 else r : ℕ) : ℂ) *
    ∑ i : Fin (S.numComponentsB + 1), sphereMultidegree k (∑ i, k i) i * φ i)
  let x' := StateSpace.degreeMap (S.sum (sphere r (-m)))
    (fun i => (φ i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) x
  -- the class with the values of `φ` on `S` and the value on the sphere everywhere else
  have h1 := (mem_gradedMultidegreePart_iff (S.sum T) _ j hkl _).1 hxy
    (Fin.append (Fin.append α fun _ => a) fun _ => a)
  have h2 := hp.degreeMap_apply (fun i => (α i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    (fun _ => (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) x y
  have e1 : Fin.append (fun i => (α i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
      (fun _ : Fin 1 => (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) =
        fun i => (φ i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · exact Fin.append_left _ _ i
    · rw [Subsingleton.elim i 0]
      exact Fin.append_right _ _ 0
  have e2 : Fin.append (fun _ : Fin T.numComponentsB => (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
      (fun _ : Fin 1 => (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) = fun _ => (a : ℂ ⧸ _) := by
    funext i
    exact Fin.addCases (fun i => Fin.append_left _ _ i) (fun i => Fin.append_right _ _ i) i
  have e3 : (fun i => ((Fin.append (Fin.append α fun _ : Fin T.numComponentsB => a)
      fun _ : Fin 1 => a) i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) =
        Fin.append (Fin.append (fun i => (α i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) fun _ =>
          (a : ℂ ⧸ _)) fun _ => (a : ℂ ⧸ _) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
        simp only [Fin.append_left, Fin.append_right]
    · simp only [Fin.append_right]
  have h3 : p x' y = c • p x y := by
    have hx' : StateSpace.degreeMap (S.sum (sphere r (-m)))
        (Fin.append (fun i => (α i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) fun _ => (a : ℂ ⧸ _)) x =
          x' := congrArg (fun ψ => StateSpace.degreeMap (S.sum (sphere r (-m))) ψ x) e1
    have hy' : StateSpace.degreeMap (T.sum (sphere r (-n)))
        (Fin.append (fun _ => (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) fun _ => (a : ℂ ⧸ _)) y =
          y := (congrArg (fun ψ => StateSpace.degreeMap (T.sum (sphere r (-n))) ψ y) e2).trans
            (LinearMap.congr_fun (StateSpace.degreeMap_const (T.sum (sphere r (-n))) _) y)
    refine (congrArg₂ (fun u v => p u v) hx' hy').symm.trans (h2.symm.trans ?_)
    refine (congrArg (fun ψ => StateSpace.degreeMap ((S.sum T).sum (sphere r (-j))) ψ (p x y))
      e3).symm.trans (h1.trans ?_)
    have hc : ∑ i : Fin (S.numComponentsB + T.numComponentsB), ((Fin.append k l i : ℤ) : ℂ) *
        (Fin.append (Fin.append α fun _ : Fin T.numComponentsB => a) fun _ : Fin 1 => a)
          (Fin.castAdd 1 i) - j * a =
        ∑ i : Fin (S.numComponentsB + 1), sphereMultidegree k (∑ i, k i) i * φ i := by
      have hj' : (j : ℂ) = ((∑ i, k i : ℤ) : ℂ) + ((∑ i, l i : ℤ) : ℂ) := by
        rw [← hkl, ← Int.cast_add]
        congr 1
        exact (Fin.sum_univ_add _).trans (by simp)
      rw [Fin.sum_univ_add, Fin.sum_univ_add, hj']
      simp only [Fin.append_left, Fin.append_right, sphereMultidegree, sphereIndex,
        Fin.sum_univ_one, ← Finset.sum_mul, α, a]
      push_cast
      ring
    refine congrArg (fun t => qPow r (-(2 * (if Even r then r / 2 else r : ℕ) : ℂ) * t) • p x y)
      (Eq.trans ?_ hc)
    exact congrArg (fun t : ℂ => _ - (j : ℂ) * t) (Fin.append_right _ _ 0)
  have h4 : x' - c • x = 0 := by
    refine eq_zero_of_ιTensorObj_tmul (X := GradedStateSpace S) (Y := GradedStateSpace T) hj hy ?_
    refine (h.2.2.1 S T j).1 ?_
    rw [map_zero]
    refine (hp' (x' - c • x) y).trans ?_
    rw [map_sub, LinearMap.sub_apply, h3, map_smul, LinearMap.smul_apply, sub_self]
    rfl
  exact sub_eq_zero.1 h4

/-- The multigrading on real vectors: at the odd levels `r ≥ 2`, for `m` and `n` which are not zero,
let `S` and `T` be the spheres with three marked points of the colours `σ^m` and `σ^n` read upwards.
In a monoidal theory some vectors of `𝕍^m(S)` and `𝕍^n(T)` have a product which is not zero and
lies in no part `𝕍_{(k,l)}(S ⊔ T)` but that of `(k, l) = (m, n)`. -/
theorem IsMonoidalThroughPants.exists_apply_ne_zero (hr : Odd r) (hr2 : 2 ≤ r)
    {map : ∀ {S T : DecoratedSurface r}, DecoratedCobordism S T →
      (GradedStateSpace S ⟶ GradedStateSpace T)}
    {P : ∀ S T : DecoratedSurface r,
      GradedStateSpace S ⊗ GradedStateSpace T ⟶ GradedStateSpace (S.sum T)}
    (h : CGP.IsMonoidalThroughPants map P) {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) :
    ∃ (x : StateSpace r ((Keychain.mirrorSphere hr (-m)).sum (sphere r (-m))))
      (y : StateSpace r ((Keychain.mirrorSphere hr (-n)).sum (sphere r (-n)))),
      (GradedObject.Monoidal.ιTensorObj (GradedStateSpace (Keychain.mirrorSphere hr (-m)))
        (GradedStateSpace (Keychain.mirrorSphere hr (-n))) m n (m + n) rfl ≫ P _ _ (m + n)).hom
          (x ⊗ₜ[ULift.{1} ℂ] y) ≠ 0 ∧
      ∀ (k l : Fin 1 → ℤ) (hkl : ∑ i, Fin.append k l i = m + n),
        (GradedObject.Monoidal.ιTensorObj (GradedStateSpace (Keychain.mirrorSphere hr (-m)))
          (GradedStateSpace (Keychain.mirrorSphere hr (-n))) m n (m + n) rfl ≫ P _ _ (m + n)).hom
            (x ⊗ₜ[ULift.{1} ℂ] y) ∈ gradedMultidegreePart ((Keychain.mirrorSphere hr (-m)).sum
              (Keychain.mirrorSphere hr (-n))) (Fin.append k l) (m + n) hkl →
        k = (fun _ => m) ∧ l = fun _ => n := by
  obtain ⟨x, hx, hx'⟩ := exists_ne_zero_forall_eq_sphereMultidegree hr hr2 hm
  obtain ⟨y, hy, -⟩ := exists_ne_zero_forall_eq_sphereMultidegree hr hr2 hn
  refine ⟨x, y, fun h0 => hx ?_, fun k l hkl hz => ?_⟩
  · refine eq_zero_of_ιTensorObj_tmul (X := GradedStateSpace (Keychain.mirrorSphere hr (-m)))
      (Y := GradedStateSpace (Keychain.mirrorSphere hr (-n))) rfl hy ?_
    exact (h.2.2.1 _ _ (m + n)).1 (h0.trans (map_zero _).symm)
  · have hk := congrFun (hx' _ (IsMonoidalThroughPants.mem_multidegreePart_left h
      (S := Keychain.mirrorSphere hr (-m)) (T := Keychain.mirrorSphere hr (-n)) rfl hy k l hkl hz))
      (Fin.castAdd 1 0)
    have hk0 : k 0 = m := ((sphereMultidegree_apply k _).1 0).symm.trans
      (hk.trans ((sphereMultidegree_apply (fun _ : Fin 1 => m) m).1 0))
    have hl0 : l 0 = n := by
      have := (Fin.sum_univ_add (Fin.append k l)).symm.trans hkl
      simp only [Fin.append_left, Fin.append_right, Fin.sum_univ_one] at this
      omega
    exact ⟨funext fun i => by rw [Subsingleton.elim i 0, hk0],
      funext fun i => by rw [Subsingleton.elim i 0, hl0]⟩

/-- The maps `𝕍(M)` and the products `P^⊔` exist for all decorated surfaces and cobordisms, and no
others have the property; they have it exactly when the products are bijective. -/
theorem exists_forall_isMonoidalThroughPants_iff :
    ∃ (map₀ : ∀ {S T : DecoratedSurface r}, DecoratedCobordism S T →
        (GradedStateSpace S ⟶ GradedStateSpace T))
      (P₀ : ∀ S T : DecoratedSurface r,
        GradedStateSpace S ⊗ GradedStateSpace T ⟶ GradedStateSpace (S.sum T)),
      ∀ (map : ∀ {S T : DecoratedSurface r}, DecoratedCobordism S T →
          (GradedStateSpace S ⟶ GradedStateSpace T))
        (P : ∀ S T : DecoratedSurface r,
          GradedStateSpace S ⊗ GradedStateSpace T ⟶ GradedStateSpace (S.sum T)),
        CGP.IsMonoidalThroughPants map P ↔
          (∀ (S T : DecoratedSurface r) (M : DecoratedCobordism S T), map M = map₀ M) ∧ P = P₀ ∧
            ∀ (S T : DecoratedSurface r) (j : ℤ), Function.Bijective ((P₀ S T) j).hom := by
  choose map₀ hmap₀ hu using fun (S T : DecoratedSurface r) (M : DecoratedCobordism S T) =>
    existsUnique_isGradedStateMap M
  choose P₀ hP₀ hP using fun S T : DecoratedSurface r => existsUnique_isTensorMap S T
  refine ⟨fun {S T} M => map₀ S T M, P₀, fun map P => ⟨fun h => ?_, ?_⟩⟩
  · have e : P = P₀ := funext₂ fun S T => hP S T _ (h.2.1 S T)
    exact ⟨fun S T M => hu S T M _ (h.1 M), e, fun S T j => e ▸ h.2.2.1 S T j⟩
  · rintro ⟨hm, rfl, hb⟩
    exact (isMonoidalThroughPants_iff_bijective (fun M => (hm _ _ M).symm ▸ hmap₀ _ _ M) hP₀).2 hb

/-- Something that fails: at the odd levels `r ≥ 2` the products `2 • P^⊔` are natural, as the
products `P^⊔` are, but do not have the property, with whatever maps. -/
theorem not_isMonoidalThroughPants_two_smul (hr : Odd r) (hr2 : 2 ≤ r)
    (map : ∀ {S T : DecoratedSurface r}, DecoratedCobordism S T →
      (GradedStateSpace S ⟶ GradedStateSpace T))
    {P : ∀ S T : DecoratedSurface r,
      GradedStateSpace S ⊗ GradedStateSpace T ⟶ GradedStateSpace (S.sum T)}
    (hP : ∀ S T : DecoratedSurface r, IsTensorMap S T (P S T)) :
    ¬ CGP.IsMonoidalThroughPants map (fun S T j => (2 : ULift.{1} ℂ) • P S T j) := by
  intro h
  obtain ⟨e, he⟩ := exists_isUnitMap (r := r)
  have h2 := (h.2.1 (DecoratedSurface.empty r) (DecoratedSurface.empty r)).unique (hP _ _)
  have h0 : P (DecoratedSurface.empty r) (DecoratedSurface.empty r) 0 = 0 := by
    have := congrFun h2 0
    dsimp only at this
    rwa [two_smul, add_eq_left] at this
  refine (hP _ _).apply_unit_ne_zero hr hr2 he ?_
  rw [h0, Limits.comp_zero]
  rfl

/-- Something that fails: the zero products, as soon as one of the spaces `𝕍^j(S ⊔ T)` is not
zero. -/
theorem not_isMonoidalThroughPants_zero
    {map : ∀ {S T : DecoratedSurface r}, DecoratedCobordism S T →
      (GradedStateSpace S ⟶ GradedStateSpace T)}
    {S T : DecoratedSurface r} {j : ℤ}
    (hj : Nontrivial (StateSpace r ((S.sum T).sum (sphere r (-j))))) :
    ¬ CGP.IsMonoidalThroughPants map (fun _ _ _ => 0) := fun h => by
  obtain ⟨v, hv⟩ := exists_ne (0 : StateSpace r ((S.sum T).sum (sphere r (-j))))
  obtain ⟨z, hz⟩ := (h.2.2.1 S T j).2 v
  exact hv hz.symm

/-- Something that fails, with nothing assumed: at the odd levels `r ≥ 2` the zero products do
not make any maps monoidal, as they miss the nonzero vector of `𝕍^0(∅ ⊔ ∅)`. -/
theorem not_isMonoidalThroughPants_zero_of_odd (hr : Odd r) (hr2 : 2 ≤ r)
    (map : ∀ {S T : DecoratedSurface r}, DecoratedCobordism S T →
      (GradedStateSpace S ⟶ GradedStateSpace T)) :
    ¬ CGP.IsMonoidalThroughPants map (fun _ _ _ => 0) :=
  not_isMonoidalThroughPants_zero (nontrivial_gradedStateSpace_empty_sum hr hr2)

/-- Outside the source's range every product is surjective, the spaces being zero. -/
theorem surjective_of_outside (h : r < 2 ∨ 4 ∣ r) (S T : DecoratedSurface r)
    (P : GradedStateSpace S ⊗ GradedStateSpace T ⟶ GradedStateSpace (S.sum T)) (j : ℤ) :
    Function.Surjective (P j).hom := fun x => by
  have := subsingleton_gradedStateSpace h (S.sum T) j
  exact ⟨0, Subsingleton.elim _ _⟩

end GradedMonoidalitySanity
end CGP

end
