import Canon.Bridge.Proofs.InfinityCat.IndCompletion.IndTransport
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.RightAdjoint
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.RightExactExtension
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.RightExactInclusion
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.Restriction
import Canon.InfinityCat.IndSymmetricMonoidal
import Canon.InfinityCat.PresentablyStableMonoidal
import Canon.Lemmas.InfinityCat.Operators.DualisableCompact
import Canon.Lemmas.InfinityCat.Operators.TensorFunctorial
import Canon.Lemmas.InfinityCat.Proofs.IndBicocontinuous
import Canon.Lemmas.InfinityCat.Stable.RightExactPrecomposition
import Canon.Lemmas.InfinityCat.Stable.StablePushouts

/-!
# Ind-completions of small stable symmetric monoidal categories

Let `A` be the Ind-completion, with its extended tensor product, of a small stable symmetric
monoidal infinity-category whose tensor product is exact in each variable.  Then `A` is presentably
stable symmetric monoidal and compactly generated.

The tensor product with a value of the inclusion is right exact on the small category, the
inclusion being symmetric monoidal and right exact.  The objects with which tensoring is right
exact are closed under filtered colimits, so these are all objects, and a functor out of the
Ind-completion preserving filtered colimits that is right exact on the small category preserves
all small colimits.

See more: Lurie, *Higher algebra*, Corollary 4.8.1.14; Gaitsgory–Rozenblyum, *A study in derived
algebraic geometry*, Chapter 1, 7.2 and 9.1.

## Main results

* `InfinityCat.IsIndCompletion.isRightExact_slice`: right exactness in one variable extends from
  the small category.
* `InfinityCat.isPresentablyStableSymmetricMonoidal_and_isCompactlyGenerated_of_isIndExtension`:
  the statement.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Cardinal

namespace InfinityCat

open MonoidalClosed (curry uncurry)

section

variable {C U E : SSet.{u}} [Quasicategory E]

/-- If a map of two variables is right exact in the first at the values of an Ind-completion and
preserves filtered colimits in the second, it is right exact in the first at every object. -/
theorem IsIndCompletion.isRightExact_slice {C₀ : SSet.{u}} {j : C₀ ⟶ U}
    (hj : IsIndCompletion.{w} j) [Quasicategory C] (hco : SSet.IsCocomplete.{w} E)
    {B : C ⊗ U ⟶ E} (h₁ : ∀ c : C₀ _⦋0⦌,
      SSet.IsRightExact (lift (𝟙 C) (SSet.const (j.app _ c)) ≫ B))
    (h₂ : ∀ c : C _⦋0⦌, PreservesFilteredColimits.{w} (lift (SSet.const c) (𝟙 U) ≫ B))
    (a : U _⦋0⦌) : SSet.IsRightExact (lift (𝟙 C) (SSet.const a) ≫ B) := by
  obtain ⟨_, _, -, -, -, hgen⟩ := hj
  let g : U ⟶ (ihom C).obj E := curry B
  have hv : ∀ b : U _⦋0⦌, homOfVertex (g.app _ b) = lift (𝟙 C) (SSet.const b) ≫ B := fun b => by
    rw [homOfVertex_app_eq, MonoidalClosed.uncurry_curry]
  refine hgen (fun b => SSet.IsRightExact (lift (𝟙 C) (SSet.const b) ≫ B)) h₁
    (fun K hK p d hfil hd hk => ?_) a
  have hd' : IsColimitCocone (coconeCylinder d) (coconeApex d) :=
    isColimitCocone_of_sset (X := U) hd
  have hg : IsColimitCocone (coconeCylinder d ≫ g) (g.app _ (coconeApex d)) := by
    refine isColimitCocone_of_evalAt ?_ fun c => ?_
    · rw [← Category.assoc, hd'.1, SSet.const_comp]
    · have e : g ≫ SSet.evalAt E c = lift (SSet.const c) (𝟙 U) ≫ B := by
        rw [comp_evalAt, MonoidalClosed.uncurry_curry]
      rw [Category.assoc, ← NatTrans.comp_app_apply, e]
      exact (h₂ c).isColimitCocone_comp hK hfil hd'
  rw [← hv]
  refine isRightExact_of_isColimitCocone_pointwise (hasFiniteColimits_of_isCocomplete hco)
    (hasColimitsOfShape_of_isCocomplete hco hK) hg fun l => ?_
  rw [← Category.assoc, ι₀_coconeCylinder, NatTrans.comp_app_apply, hv]
  exact hk l

end

open SymmetricMonoidalInfinityCategory

/-- **The Ind-completion of a small stable symmetric monoidal category with exact tensor product
is presentably stable symmetric monoidal, and compactly generated.** -/
theorem isPresentablyStableSymmetricMonoidal_and_isCompactlyGenerated_of_isIndExtension
    (C₀ A : SymmetricMonoidalInfinityCategory.{max u (w + 1)}) (j : C₀.total ⟶ A.total)
    (hC : ∀ n, Small.{w} (C₀.total.obj n))
    (hst : SSet.IsStableCategory (underlying C₀.proj : SSet.{max u (w + 1)}))
    (hex : C₀.HasExactTensorProduct) (hj : C₀.IsIndExtension.{w} A j) :
    A.IsPresentablyStableSymmetricMonoidal.{w} ∧
      IsCompactlyGenerated.{w} (underlying A.proj : SSet.{max u (w + 1)}) := by
  obtain ⟨h, hind, hfil⟩ := hj
  have := hC
  have : ∀ n, Small.{w} ((underlying C₀.proj : SSet.{max u (w + 1)}).obj n) := fun n =>
    small_of_injective (f := Subtype.val) Subtype.val_injective
  have := hst.quasicategory
  have hCf := hasFiniteColimits_of_stable hst
  obtain ⟨_, hP⟩ := hind.isPresentable hCf
  have hUf := hasFiniteColimits_of_isCocomplete hP.1
  have hU := hasSmallFillers_of_locallySmall hP.2.1
  have hjr := hind.isRightExact fun N _ => hasColimitsOfShape_of_hasFiniteColimits hUf N
  refine ⟨⟨⟨⟨inferInstance, hP⟩, fun T hT => ?_⟩, hind.isStableCategory hst⟩,
    hind.isCompactlyGenerated hCf⟩
  obtain ⟨S, hS⟩ := Operators.exists_tensorProduct C₀
  let f : (underlying C₀.proj : SSet.{max u (w + 1)}) ⟶ underlying A.proj :=
    (underlyingFunctor (f := j) h).hom
  have hcomm := Operators.areNaturallyEquivalent_lift_comp_tensor (f := j)
    (K := (underlying C₀.proj : SSet.{max u (w + 1)})) h hS hT
  constructor
  · intro y
    refine hind.preservesSmallColimits_of_isRightExact hCf hjr hU hU (hfil T hT y).1 ?_
    have key := hind.isRightExact_slice (B := (f ▷ _) ≫ T) hP.1 (fun c => ?_) (fun c => ?_) y
    · exact (congrArg SSet.IsRightExact (by
        rw [lift_whiskerRight_assoc, Category.id_comp, comp_lift_assoc, Category.comp_id,
          comp_const]
        rfl)).mp key
    · have e := (hcomm (𝟙 _) (SSet.const c)).symm
      rw [Category.id_comp, const_comp] at e
      refine cast (congrArg SSet.IsRightExact ?_) (isRightExact_of_areNaturallyEquivalent hUf
        (isRightExact_comp (hex S hS c).1 hjr) e)
      rw [lift_whiskerRight_assoc, Category.id_comp]
      rfl
    · rw [lift_whiskerRight_assoc, const_comp]
      exact (hfil T hT _).2
  · intro y
    refine hind.preservesSmallColimits_of_isRightExact hCf hjr hU hU (hfil T hT y).2 ?_
    have key := hind.isRightExact_slice (B := lift (snd _ _) (fst _ _ ≫ f) ≫ T) hP.1
      (fun c => ?_) (fun c => ?_) y
    · exact (congrArg SSet.IsRightExact (by
        rw [comp_lift_assoc, lift_snd, lift_fst_assoc, Category.id_comp, comp_lift_assoc,
          Category.comp_id, comp_const]
        rfl)).mp key
    · have e := (hcomm (SSet.const c) (𝟙 _)).symm
      rw [Category.id_comp, const_comp] at e
      refine cast (congrArg SSet.IsRightExact ?_) (isRightExact_of_areNaturallyEquivalent hUf
        (isRightExact_comp (hex S hS c).2 hjr) e)
      rw [comp_lift_assoc, lift_snd, lift_fst_assoc, Category.id_comp]
      rfl
    · rw [comp_lift_assoc, lift_snd, lift_fst_assoc, const_comp]
      exact (hfil T hT _).1

end InfinityCat
