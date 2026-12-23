/-
Representations of a comodule algebra as a module category over the representations of a bialgebra.
-/
import Canon.PrTensor.DeligneKelly
import Canon.RepresentationTheory.QuantumGroup.LusztigForm.FrobeniusBialgebra
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.RingTheory.Bialgebra.Convolution
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Convolution with representations of a bialgebra

A bialgebra `A` over a field `k` with a coaction on an algebra `R` is a monoid scheme acting on the
affine scheme of `R` when `A` and `R` are commutative. Then quasi-coherent sheaves are
representations, and the representations of `A`, with convolution as tensor product, act on those
of `R`. The action is cocontinuous and linear in each variable, and the skyscraper at a point of the
monoid acts by translation.

## Main results

* `IsCoaction`: an algebra map `R → A ⊗ R` that is coassociative and counital.
* `leftAction`: the resulting action on the category of representations of `R`.
* `isCocontinuousBilinear_leftAction`: it is cocontinuous and linear in each variable.
* `character`, `characterTensorIso`: skyscrapers at points convolve like the points.
* `isCoaction_comul`, `isCoaction_includeRight`, `isCoaction_grading`: the regular coaction, the
  trivial one and that of a grading.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Limits
open scoped TensorProduct

namespace ComplementaryLemmas.ConvolutionModule

open BialgebraRep
open Module (endTensorEndAlgHom)

variable {k : Type u} [Field k] {A : Type u} [Ring A] [Bialgebra k A] {R : Type u} [Ring R]
  [Algebra k R]

/-- A coaction of the bialgebra `A` on the algebra `R`: an algebra map `d : R → A ⊗ R` that is
coassociative and counital. -/
structure IsCoaction (d : R →ₐ[k] A ⊗[k] R) : Prop where
  /-- `d` is coassociative. -/
  coassoc : (Algebra.TensorProduct.assoc k k k A A R).toAlgHom.comp
    ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom k A) (AlgHom.id k R)).comp d) =
      (Algebra.TensorProduct.map (AlgHom.id k A) d).comp d
  /-- `d` is counital. -/
  counit : (Algebra.TensorProduct.lid k R).toAlgHom.comp
    ((Algebra.TensorProduct.map (Bialgebra.counitAlgHom k A) (AlgHom.id k R)).comp d) =
      AlgHom.id k R

variable (d : R →ₐ[k] A ⊗[k] R)

/-- The representation `M ⊗ N` of `R`, for representations `M` of `A` and `N` of `R`: an element `r`
acts through `d r`. -/
def act (M : BialgebraRep k A) (N : BialgebraRep k R) : BialgebraRep k R where
  carrier := M ⊗[k] N
  ρ := (endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
    ((Algebra.TensorProduct.map M.ρ N.ρ).comp d)

/-- The tensor product of two morphisms of representations commutes with the actions. -/
theorem map_comp_act_ρ {M M' : BialgebraRep k A} {N N' : BialgebraRep k R} (f : M ⟶ M')
    (g : N ⟶ N') (r : R) : TensorProduct.map f.toLinearMap g.toLinearMap ∘ₗ (act d M N).ρ r =
      (act d M' N').ρ r ∘ₗ TensorProduct.map f.toLinearMap g.toLinearMap := by
  have key (t : A ⊗[k] R) : TensorProduct.map f.toLinearMap g.toLinearMap ∘ₗ
      endTensorEndAlgHom (S := k) (Algebra.TensorProduct.map M.ρ N.ρ t) =
      endTensorEndAlgHom (S := k) (Algebra.TensorProduct.map M'.ρ N'.ρ t) ∘ₗ
        TensorProduct.map f.toLinearMap g.toLinearMap := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
    | tmul b c =>
      refine TensorProduct.ext' fun x y => ?_
      have hf := LinearMap.congr_fun (f.comm b) x
      have hg := LinearMap.congr_fun (g.comm c) y
      exact congrArg₂ (· ⊗ₜ[k] ·) hf hg
    | add s t hs ht => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hs, ht]
  exact key _

/-- The tensor product of morphisms of representations. -/
def actHom {M M' : BialgebraRep k A} {N N' : BialgebraRep k R} (f : M ⟶ M') (g : N ⟶ N') :
    act d M N ⟶ act d M' N' :=
  Hom.mk (TensorProduct.map f.toLinearMap g.toLinearMap) (map_comp_act_ρ d f g)

/-- The endomorphism `r ↦ (g ⊗ 1) (d r)` of `R` by which a point `g` of `A` translates. -/
def translate (g : A →ₐ[k] k) : R →ₐ[k] R :=
  (Algebra.TensorProduct.lid k R).toAlgHom.comp
    ((Algebra.TensorProduct.map g (AlgHom.id k R)).comp d)

/-- The one-dimensional representation of an algebra given by a character: the skyscraper at a
point. -/
def character (g : R →ₐ[k] k) : BialgebraRep k R where
  carrier := k
  ρ := (Algebra.ofId k (Module.End k k)).comp g

/-- The skyscraper at the unit is the unit object. -/
theorem character_counit : character (Bialgebra.counitAlgHom k A) = 𝟙_ (BialgebraRep k A) := rfl

/-- The left unitor of vector spaces carries the action on the convolution with the skyscraper at
`g` to the action translated by `g`. -/
theorem lid_comp_act_character_ρ (g : A →ₐ[k] k) (N : BialgebraRep k R) (r : R) :
    (TensorProduct.lid k N).toLinearMap ∘ₗ (act d (character g) N).ρ r =
      N.ρ (translate d g r) ∘ₗ (TensorProduct.lid k N).toLinearMap := by
  have key (t : A ⊗[k] R) : (TensorProduct.lid k N).toLinearMap ∘ₗ endTensorEndAlgHom (S := k)
      (Algebra.TensorProduct.map ((Algebra.ofId k (Module.End k k)).comp g) N.ρ t) =
      N.ρ (Algebra.TensorProduct.lid k R (Algebra.TensorProduct.map g (AlgHom.id k R) t)) ∘ₗ
        (TensorProduct.lid k N).toLinearMap := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
    | add s t hs ht => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hs, ht]
    | tmul b c =>
      refine TensorProduct.ext' fun c' x => ?_
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_comp, Function.comp_apply,
        Algebra.ofId_apply, Module.endTensorEndAlgHom_apply,
        LinearMap.coe_comp, LinearEquiv.coe_coe, TensorProduct.AlgebraTensorModule.map_tmul,
        Module.algebraMap_end_apply, smul_eq_mul, TensorProduct.lid_tmul, AlgHom.coe_id, id_eq,
        Algebra.TensorProduct.lid_tmul, map_smul, LinearMap.coe_smul, Pi.smul_apply, smul_smul]
  exact key (d r)

/-- Convolution with the skyscraper at `g` is translation by `g`. -/
def actCharacterIso (g : A →ₐ[k] k) (N : BialgebraRep k R) :
    act d (character g) N ≅ ⟨N, N.ρ.comp (translate d g)⟩ :=
  isoMk (X := act d (character g) N) (Y := ⟨N, N.ρ.comp (translate d g)⟩) (TensorProduct.lid k N)
    (lid_comp_act_character_ρ d g N)

open WithConv in
/-- A character translated by a point is the convolution product of the two. -/
theorem comp_translate_comul (g h : A →ₐ[k] k) :
    h.comp (translate (Bialgebra.comulAlgHom k A) g) = (toConv g * toConv h).ofConv := by
  have key : h.comp ((Algebra.TensorProduct.lid k A).toAlgHom.comp
      (Algebra.TensorProduct.map g (AlgHom.id k A))) =
      (Algebra.TensorProduct.lmul' k).comp (Algebra.TensorProduct.map g h) :=
    Algebra.TensorProduct.ext' fun a b => by simp
  exact congrArg (fun f => AlgHom.comp f (Bialgebra.comulAlgHom k A)) key

open WithConv in
/-- The convolution of the skyscrapers at two points is the skyscraper at their product. -/
def characterTensorIso (g h : A →ₐ[k] k) :
    character g ⊗ character h ≅ character (toConv g * toConv h).ofConv :=
  actCharacterIso (Bialgebra.comulAlgHom k A) g (character h) ≪≫
    eqToIso (by rw [← comp_translate_comul]; rfl)

variable {d}

/-- The associator of vector spaces commutes with the actions, because `d` is coassociative. -/
theorem assoc_comp_act_ρ (hd : IsCoaction d) (M M' : BialgebraRep k A) (N : BialgebraRep k R)
    (r : R) : (TensorProduct.assoc k M M' N).toLinearMap ∘ₗ (act d (M ⊗ M') N).ρ r =
      (act d M (act d M' N)).ρ r ∘ₗ (TensorProduct.assoc k M M' N).toLinearMap := by
  let e := (TensorProduct.assoc k M M' N).toLinearMap
  let B := (endTensorEndAlgHom (S := k)).comp (Algebra.TensorProduct.map M.ρ M'.ρ)
  let C := (endTensorEndAlgHom (S := k)).comp (Algebra.TensorProduct.map M'.ρ N.ρ)
  let Φ := (endTensorEndAlgHom (S := k)).comp (Algebra.TensorProduct.map M.ρ C)
  have key (s : A ⊗[k] A) (c : R) : e ∘ₗ endTensorEndAlgHom (S := k) (B s ⊗ₜ N.ρ c) =
      Φ (TensorProduct.assoc k A A R (s ⊗ₜ c)) ∘ₗ e := by
    induction s using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.zero_tmul, LinearMap.comp_zero,
        LinearMap.zero_comp]
    | add s t hs ht => simp only [map_add, TensorProduct.add_tmul, LinearMap.comp_add,
        LinearMap.add_comp, hs, ht]
    | tmul b b' => exact TensorProduct.ext_threefold fun x y z => rfl
  have hL (t : A ⊗[k] R) : e ∘ₗ endTensorEndAlgHom (S := k) (Algebra.TensorProduct.map
      (B.comp (Bialgebra.comulAlgHom k A)) N.ρ t) = Φ (Algebra.TensorProduct.assoc k k k A A R
        (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k A) (AlgHom.id k R) t)) ∘ₗ e := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
    | add s t hs ht => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hs, ht]
    | tmul b c => exact key (Coalgebra.comul b) c
  have hR (t : A ⊗[k] R) : endTensorEndAlgHom (S := k) (Algebra.TensorProduct.map M.ρ
      (C.comp d) t) = Φ (Algebra.TensorProduct.map (AlgHom.id k A) d t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul b c => rfl
  have h := hL (d r)
  rw [show Algebra.TensorProduct.assoc k k k A A R (Algebra.TensorProduct.map
    (Bialgebra.comulAlgHom k A) (AlgHom.id k R) (d r)) = _ from AlgHom.congr_fun hd.coassoc r] at h
  exact h.trans (congrArg (· ∘ₗ e) (hR (d r)).symm)

/-- The left unitor of vector spaces commutes with the actions, because `d` is counital. -/
theorem lid_comp_act_ρ (hd : IsCoaction d) (N : BialgebraRep k R) (r : R) :
    (TensorProduct.lid k N).toLinearMap ∘ₗ (act d (𝟙_ (BialgebraRep k A)) N).ρ r =
      N.ρ r ∘ₗ (TensorProduct.lid k N).toLinearMap := by
  have h := lid_comp_act_character_ρ d (Bialgebra.counitAlgHom k A) N r
  rwa [translate, hd.counit] at h

variable (d) in
/-- The representations of `R` as a module category over the monoidal category of representations
of the bialgebra `A`, for a coaction `d` of `A` on `R`. -/
@[reducible] def leftAction (hd : IsCoaction d) :
    MonoidalLeftAction (BialgebraRep k A) (BialgebraRep k R) where
  actionObj := act d
  actionHomLeft f N := actHom d f (𝟙 N)
  actionHomRight M _ _ g := actHom d (𝟙 M) g
  actionHom f g := actHom d f g
  actionAssocIso M M' N := isoMk (X := act d (M ⊗ M') N) (Y := act d M (act d M' N))
    (TensorProduct.assoc k M M' N) (assoc_comp_act_ρ hd M M' N)
  actionUnitIso N := isoMk (X := act d (𝟙_ (BialgebraRep k A)) N) (Y := N)
    (TensorProduct.lid k N) (lid_comp_act_ρ hd N)
  actionHom_def _ _ := Hom.ext (TensorProduct.ext' fun _ _ => rfl)
  actionHomRight_id _ _ := Hom.ext (TensorProduct.ext' fun _ _ => rfl)
  id_actionHomLeft _ _ := Hom.ext (TensorProduct.ext' fun _ _ => rfl)
  actionHom_comp _ _ _ _ := Hom.ext (TensorProduct.ext' fun _ _ => rfl)
  actionAssocIso_hom_naturality _ _ _ := Hom.ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
  actionUnitIso_hom_naturality f := Hom.ext (TensorProduct.ext' fun (c : k) x =>
    map_smul f.toLinearMap c x)
  whiskerLeft_actionHomLeft _ _ _ _ _ := Hom.ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
  whiskerRight_actionHomLeft _ _ _ := Hom.ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
  associator_actionHom _ _ _ _ := Hom.ext (TensorProduct.ext_fourfold fun _ _ _ _ => rfl)
  leftUnitor_actionHom _ _ := Hom.ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
  rightUnitor_actionHom _ _ := Hom.ext (TensorProduct.ext_threefold fun x (c : k) y =>
    TensorProduct.smul_tmul c x y)

section Cocontinuous

/-- The forgetful functor to vector spaces reflects colimits. -/
theorem forget_reflectsColimits (k R : Type u) [Field k] [Ring R] [Algebra k R] :
    ReflectsColimitsOfSize.{u, u} (BialgebraRep.forget k R) := by
  obtain ⟨κ, _, h⟩ := (isLocallyPresentable R k).exists_cardinal
  have := forget_preservesColimits R k
  exact reflectsColimits_of_reflectsIsomorphisms

/-- A functor to representations is cocontinuous and linear if the functor of the underlying vector
spaces is. -/
theorem isCocontinuousLinear_of_comp_forget {C : Type (u + 1)} [Category.{u} C] [Preadditive C]
    [Linear k C] (F : C ⥤ BialgebraRep k R)
    (hF : PrTensor.IsCocontinuousLinear k (F ⋙ BialgebraRep.forget k R)) :
    PrTensor.IsCocontinuousLinear k F := by
  obtain ⟨h₁, h₂, h₃⟩ := hF
  have := forget_reflectsColimits k R
  exact ⟨⟨(BialgebraRep.forget k R).map_injective h₁.map_add⟩,
    ⟨fun f c => (BialgebraRep.forget k R).map_injective (h₂.map_smul f c)⟩,
    preservesColimits_of_reflects_of_preserves F (BialgebraRep.forget k R)⟩

variable (d) in
/-- The action of the representations of `A` on those of `R` is cocontinuous and linear in each
variable. -/
theorem isCocontinuousBilinear_leftAction (hd : IsCoaction d) :
    letI := leftAction d hd
    PrTensor.IsCocontinuousBilinear k
      (MonoidalLeftAction.curriedAction (BialgebraRep k A) (BialgebraRep k R)) := by
  let _ := leftAction d hd
  have hR := forget_preservesColimits R k
  have hA := forget_preservesColimits A k
  refine ⟨fun M => isCocontinuousLinear_of_comp_forget _ ?_,
    fun N => isCocontinuousLinear_of_comp_forget _ ?_⟩
  · let V := (BialgebraRep.forget k A).obj M
    have : PreservesColimitsOfSize.{u, u} (tensorLeft V) := inferInstance
    have h : PrTensor.IsCocontinuousLinear k (BialgebraRep.forget k R ⋙ tensorLeft V) :=
      ⟨inferInstance, inferInstance, inferInstance⟩
    exact h
  · let V := (BialgebraRep.forget k R).obj N
    have : PreservesColimitsOfSize.{u, u} (tensorRight V) :=
      preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight V)
    have h : PrTensor.IsCocontinuousLinear k (BialgebraRep.forget k A ⋙ tensorRight V) :=
      ⟨inferInstance, inferInstance, inferInstance⟩
    exact h

end Cocontinuous

section Examples

/-- The regular coaction of a bialgebra on itself. -/
theorem isCoaction_comul : IsCoaction (Bialgebra.comulAlgHom k A) where
  coassoc := AlgHom.ext (Coalgebra.coassoc_apply (R := k))
  counit := AlgHom.ext fun a => (congrArg (TensorProduct.lid k A)
    (Coalgebra.rTensor_counit_comul (R := k) a)).trans (one_smul k a)

/-- The trivial coaction on any algebra. -/
theorem isCoaction_includeRight :
    IsCoaction (Algebra.TensorProduct.includeRight : R →ₐ[k] A ⊗[k] R) where
  coassoc := AlgHom.ext fun r => by simp [Algebra.TensorProduct.one_def]
  counit := AlgHom.ext fun r => by simp

variable {ι : Type} [AddMonoid ι] [DecidableEq ι] (𝒜 : ι → Submodule k R) [GradedAlgebra 𝒜]

/-- An element `r` of degree `i` goes to `i ⊗ r`. -/
def gradingAt (i : ι) : 𝒜 i →ₗ[k] AddMonoidAlgebra k ι ⊗[k] R :=
  (TensorProduct.mk k _ R (AddMonoidAlgebra.single i 1)).comp (𝒜 i).subtype

/-- The unit goes to the unit. -/
theorem gradingAt_one : gradingAt 𝒜 0 (GradedMonoid.GOne.one (A := fun i => 𝒜 i)) = 1 := rfl

/-- The product of two homogeneous elements goes to the product. -/
theorem gradingAt_mul {i j : ι} (a : 𝒜 i) (b : 𝒜 j) :
    gradingAt 𝒜 (i + j) (GradedMonoid.GMul.mul (A := fun i => 𝒜 i) a b) =
      gradingAt 𝒜 i a * gradingAt 𝒜 j b := by
  simp [gradingAt, AddMonoidAlgebra.single_mul_single]

/-- The coaction of the monoid algebra of the degrees on a graded algebra: an element `r` of degree
`i` goes to `i ⊗ r`. -/
def grading : R →ₐ[k] AddMonoidAlgebra k ι ⊗[k] R :=
  (DirectSum.toAlgebra k (fun i => 𝒜 i) (gradingAt 𝒜) (gradingAt_one 𝒜)
    (gradingAt_mul 𝒜)).comp (DirectSum.decomposeAlgEquiv 𝒜).toAlgHom

/-- The coaction of a grading on a homogeneous element. -/
theorem grading_of_mem {i : ι} {r : R} (hr : r ∈ 𝒜 i) :
    grading 𝒜 r = AddMonoidAlgebra.single i 1 ⊗ₜ r := by
  rw [grading, AlgHom.comp_apply]
  exact (congrArg _ (DirectSum.decompose_of_mem 𝒜 hr)).trans
    (DirectSum.toSemiring_of (fun i => (gradingAt 𝒜 i).toAddMonoidHom) (gradingAt_one 𝒜)
      (gradingAt_mul 𝒜) i ⟨r, hr⟩)

/-- Two algebra maps from a graded algebra are equal if they agree on homogeneous elements. -/
theorem algHom_ext_of_grading {B : Type u} [Ring B] [Algebra k B] {f g : R →ₐ[k] B}
    (h : ∀ i, ∀ r ∈ 𝒜 i, f r = g r) : f = g :=
  AlgHom.ext fun r => by
    induction r using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => rw [map_zero, map_zero]
    | homogeneous x => exact h _ _ x.2
    | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The coaction of a grading is a coaction. -/
theorem isCoaction_grading : IsCoaction (grading 𝒜) where
  coassoc := algHom_ext_of_grading 𝒜 fun i r hr => by
    simp [grading_of_mem 𝒜 hr]
  counit := algHom_ext_of_grading 𝒜 fun i r hr => by
    simp [grading_of_mem 𝒜 hr]

end Examples

end ComplementaryLemmas.ConvolutionModule
