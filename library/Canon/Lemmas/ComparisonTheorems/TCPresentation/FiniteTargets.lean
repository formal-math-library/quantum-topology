/-
Deligne tensor products of finite categories are universal for all essentially small targets with
finite colimits.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.AbelianEnvelope
import Canon.Lemmas.TensorCat.Dual.Generation
import Canon.Lemmas.TensorCat.Dual.RelativeComparison
import Canon.Lemmas.TensorCat.Dual.RelativeGeneration

/-!
# Universal properties for targets with finite colimits

The Deligne tensor product of two linear categories is defined by a universal property for abelian
targets. For finite linear abelian categories it is universal for every essentially small linear
target `E` that has finite colimits: `E` embeds in an abelian category, and every object of the
product is the cokernel of a morphism between two objects that come from the two factors.

* `isEquivalence_postcompBilinear`: composition with a Deligne tensor product `T : M × N → P`
  is an equivalence from right exact linear functors `P ⥤ E` to functors `M × N → E` that are
  right exact and linear in each variable.
-/

namespace ComparisonTheorems.TCPresentation

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

section Deligne

variable {k : Type w} [Field k]
variable {M : Type (v + 1)} [Category.{v} M] [Preadditive M] [Linear k M]
variable {N : Type (v + 1)} [Category.{v} N] [Preadditive N] [Linear k N]
variable {P : Type (v + 1)} [Category.{v} P] [Preadditive P] [Linear k P]
variable {E : Type (v + 1)} [Category.{v} E] [Preadditive E] [Linear k E]
variable {L : Type (v + 1)} [Category.{v} L] [Abelian L] [Linear k L]

/-- Two transformations between right exact linear functors out of a Deligne tensor product
`T : M × N → P` of finite linear abelian categories that agree on the objects `T (m, n)` are
equal. -/
theorem faithful_postcompBilinear [IsFiniteAbelian k M] [IsFiniteAbelian k N] {T : M ⥤ N ⥤ P}
    (hT : IsDeligneTensorProduct k T) :
    (postcompBilinear k E T hT.isRightExactBilinear).Faithful := by
  refine ⟨fun {G G'} θ θ' h => ?_⟩
  refine ObjectProperty.hom_ext _ ?_
  ext p
  obtain ⟨m, n, π, hπ⟩ := hT.exists_epi p
  have hG := G.property.2.2
  have h₁ : θ.hom.app ((T.obj m).obj n) = θ'.hom.app ((T.obj m).obj n) :=
    congrArg (fun φ => (φ.hom.app m).app n) h
  rw [← cancel_epi (G.obj.map π), θ.hom.naturality, θ'.hom.naturality, h₁]

/-- Let `T : M × N → P` be a Deligne tensor product. Then a transformation between the
composites of `T` with two right exact linear functors `P ⥤ E` comes from a transformation of
these functors, if `E` embeds in an abelian category. -/
theorem full_postcompBilinear {T : M ⥤ N ⥤ P} (hT : IsDeligneTensorProduct k T)
    (Y : E ⥤ L) [Y.Full] [Y.Faithful] (hY : IsRightExactLinear k Y) :
    (postcompBilinear k E T hT.isRightExactBilinear).Full := by
  refine ⟨fun {G G'} φ => ?_⟩
  have := hT.isEquivalence L
  let Φ := postcompBilinear k L T hT.isRightExactBilinear
  let H : (rightExactLinear k P L).FullSubcategory := ⟨G.obj ⋙ Y, G.property.comp hY⟩
  let H' : (rightExactLinear k P L).FullSubcategory := ⟨G'.obj ⋙ Y, G'.property.comp hY⟩
  let ψ : Φ.obj H ⟶ Φ.obj H' :=
    ObjectProperty.homMk (Functor.whiskerRight φ.hom ((Functor.whiskeringRight N E L).obj Y))
  obtain ⟨χ, hχ⟩ := Φ.map_surjective ψ
  refine ⟨ObjectProperty.homMk
    { app := fun p => Y.preimage (χ.hom.app p)
      naturality := fun p q f => Y.map_injective ?_ }, ?_⟩
  · rw [Y.map_comp, Y.map_comp, Y.map_preimage, Y.map_preimage]
    exact χ.hom.naturality f
  · refine ObjectProperty.hom_ext _ ?_
    ext m n
    apply Y.map_injective
    have h₁ : χ.hom.app ((T.obj m).obj n) = Y.map ((φ.hom.app m).app n) :=
      congrArg (fun φ => (φ.hom.app m).app n) hχ
    rw [← h₁]
    exact Y.map_preimage _

/-- The universal property of a Deligne tensor product `T : M × N → P` of finite linear
abelian categories, for a target `E` with finite colimits that embeds in an abelian category:
composition with `T` is an equivalence from right exact linear functors `P ⥤ E` to functors
`M × N → E` that are right exact and linear in each variable. -/
theorem isEquivalence_postcompBilinear_of_embedding [IsFiniteAbelian k M] [IsFiniteAbelian k N]
    [HasFiniteColimits E] {T : M ⥤ N ⥤ P} (hT : IsDeligneTensorProduct k T)
    (Y : E ⥤ L) [Y.Full] [Y.Faithful] (hY : IsRightExactLinear k Y) :
    (postcompBilinear k E T hT.isRightExactBilinear).IsEquivalence := by
  have hfaith := faithful_postcompBilinear (E := E) hT
  have hfull := full_postcompBilinear hT Y hY
  refine { essSurj := ⟨fun F => ?_⟩ }
  have := hT.isEquivalence L
  let Φ := postcompBilinear k L T hT.isRightExactBilinear
  let F' : (rightExactBilinear k M N L).FullSubcategory :=
    ⟨F.obj ⋙ (Functor.whiskeringRight N E L).obj Y, F.property.postcomp hY⟩
  let H := Φ.objPreimage F'
  let e : Φ.obj H ≅ F' := Φ.objObjPreimageIso _
  let e' : ∀ m n, H.obj.obj ((T.obj m).obj n) ≅ Y.obj ((F.obj.obj m).obj n) := fun m n =>
    ((((rightExactBilinear k M N L).ι.mapIso e).app m).app n)
  have himg : ∀ p, Y.essImage (H.obj.obj p) := fun p => by
    obtain ⟨m₁, n₁, m₀, n₀, f, π, w, ⟨hc⟩⟩ := hT.exists_cokernel p
    exact essImage_of_cokernel hY H.property hc ⟨_, ⟨(e' m₁ n₁).symm⟩⟩ ⟨_, ⟨(e' m₀ n₀).symm⟩⟩
  let G : P ⥤ E := Functor.essImage.liftFunctor H.obj Y himg
  let i : G ⋙ Y ≅ H.obj := Functor.essImage.liftFunctorCompIso H.obj Y himg
  have hG : IsRightExactLinear k G := isRightExactLinear_of_comp hY (H.property.of_iso i.symm)
  let j : ∀ m n, G.obj ((T.obj m).obj n) ≅ (F.obj.obj m).obj n := fun m n =>
    Y.preimageIso (i.app _ ≪≫ e' m n)
  have hj : ∀ m n, Y.map (j m n).hom = i.hom.app _ ≫ (e.hom.hom.app m).app n :=
    fun m n => Y.map_preimage _
  refine ⟨⟨G, hG⟩, ⟨(rightExactBilinear k M N E).isoMk
    (NatIso.ofComponents (fun m => NatIso.ofComponents (fun n => j m n) ?_) ?_)⟩⟩
  · intro n n' f
    apply Y.map_injective
    have h₁ := i.hom.naturality ((T.obj m).map f)
    have h₂ := (e.hom.hom.app m).naturality f
    change Y.map (G.map ((T.obj m).map f) ≫ (j m n').hom) =
      Y.map ((j m n).hom ≫ (F.obj.obj m).map f)
    rw [Y.map_comp, Y.map_comp, hj, hj]
    exact ((reassoc_of% h₁) _).trans ((congrArg (i.hom.app _ ≫ ·) h₂).trans
      (Category.assoc _ _ _).symm)
  · intro m m' f
    ext n
    apply Y.map_injective
    have h₁ := i.hom.naturality ((T.map f).app n)
    have h₂ := congrArg (fun α => α.app n) (e.hom.hom.naturality f)
    change Y.map (G.map ((T.map f).app n) ≫ (j m' n).hom) =
      Y.map ((j m n).hom ≫ (F.obj.map f).app n)
    rw [Y.map_comp, Y.map_comp, hj, hj]
    exact ((reassoc_of% h₁) _).trans ((congrArg (i.hom.app _ ≫ ·) h₂).trans
      (Category.assoc _ _ _).symm)

end Deligne

section Finite

variable {k : Type w} [Field k]
variable {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M] [IsFiniteAbelian k M]
variable {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N] [IsFiniteAbelian k N]
variable {P : Type (w + 1)} [Category.{w} P] [Preadditive P] [Linear k P]

/-- The Deligne tensor product `T : M × N → P` of two finite linear abelian categories is
universal for every essentially small linear category `E` with finite colimits: composition
with `T` is an equivalence from right exact linear functors `P ⥤ E` to functors `M × N → E`
that are right exact and linear in each variable. -/
theorem isEquivalence_postcompBilinear {T : M ⥤ N ⥤ P} (hT : IsDeligneTensorProduct k T)
    (E : Type (w + 1)) [Category.{w} E] [EssentiallySmall.{w} E] [Preadditive E] [Linear k E]
    [HasFiniteColimits E] : (postcompBilinear k E T hT.isRightExactBilinear).IsEquivalence :=
  letI := opLinear k (SmallModel.{w} E ⥤ ModuleCat.{w} k)
  isEquivalence_postcompBilinear_of_embedding hT (toCopresheafOp k E)
    (isRightExactLinear_toCopresheafOp k E)

end Finite

end ComparisonTheorems.TCPresentation
