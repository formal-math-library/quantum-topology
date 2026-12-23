import Canon.Lemmas.ComplementaryLemmas.KernelConvolution.LeftAction
import Canon.Lemmas.ComplementaryLemmas.KernelConvolution.PullPush
import Canon.Lemmas.ComplementaryLemmas.KernelConvolution.Squares

/-!
# Convolution of sheaves

Let `f : X ⟶ S` be a morphism for which base change holds, such as a flat morphism of schemes.  The
sheaves on `X ×_S X` form a monoidal category under convolution, with unit the direct image of the
structure sheaf along the diagonal, and this monoidal category acts on the sheaves on `X`.
-/

universe v u v₁ u₁

open CategoryTheory MonoidalCategory AlgebraicGeometry Limits

noncomputable section

namespace ComplementaryLemmas.KernelConvolution

variable {C : Type u} [Category.{v} C] [HasPullbacks C] {X S : C} {f : X ⟶ S}
  {F : SheafFormalism.{v, u, v₁, u₁} C}

/-- The points `(x, y)`, `(y, z)` and `(x, z)`. -/
lemma isComposite_pr₁₃ : IsComposite f (pullback.fst f f) (pullback.snd f f)
    (pullback.fst (pullback.snd f f) (pullback.fst f f)) (pullback.snd _ _)
    (SheafFormalism.pr₁₃ f) :=
  ⟨(pullback.lift_fst _ _ _).symm, pullback.condition, (pullback.lift_snd _ _ _).symm⟩

/-- The triple `(x, y, z)` is given by `(x, z)` and `y`. -/
lemma isPullback_pr₁₃ : IsPullback (SheafFormalism.pr₁₃ f)
    (pullback.fst (pullback.snd f f) (pullback.fst f f) ≫ pullback.snd f f) (pullback.fst f f ≫ f)
    f :=
  isPullback_triple (.of_hasPullback f f) (.of_hasPullback _ _) (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _)

variable {P : MorphismProperty C} [P.IsStableUnderBaseChange] (hF : HasBaseChange F P) (hf : P f)

/-- The convolution of sheaves on `X ×_S X`. -/
def convolution : Action f (pullback.fst f f) (pullback.snd f f) F :=
  Action.ofKernel (Iso.refl _) (IsPullback.of_hasPullback f f) isComposite_pr₁₃ isPullback_pr₁₃ hF
    (P.of_isPullback isPullback_pr₁₃.flip hf)

/-- The action of the sheaves on `X ×_S X` on the sheaves on `X`. -/
def convolutionAction : Action f (𝟙 X) f F :=
  Action.ofKernel (k := 𝟭 _) (F.pullId _).symm (g := 𝟙 S) (IsPullback.of_id_fst)
    (p := 𝟙 _) (q := pullback.snd f f) (m := pullback.fst f f)
    ⟨by simp, by simp, pullback.condition.symm⟩ (by simpa using IsPullback.of_hasPullback f f) hF
      (P.pullback_fst _ _ hf)

include hf in
/-- The unit acts trivially on the left. -/
lemma isIso_leftUnitorHom_convolution (K : F.D (pullback f f)) :
    IsIso ((convolution hF hf).leftUnitorHom (unitKernel hF) K) :=
  (convolution hF hf).isIso_leftUnitorHom _ (IsPullback.of_hasPullback f f)
    (fun h sq => P.of_isPullback (h.isPullback_left (.of_hasPullback f f) sq).flip hf) K

include hf in
/-- The unit acts trivially on the right. -/
lemma isIso_rightUnitorHom_convolution (K : F.D (pullback f f)) :
    IsIso ((convolution hF hf).rightUnitorHom (unitKernel hF) K) :=
  Action.isIso_rightUnitorHom (unitKernel hF) (convolution hF hf)
    (fun h sq => P.of_isPullback (h.isPullback_right sq).flip (P.pullback_snd _ _ hf)) K

/-- The monoidal structure on the sheaves on `X ×_S X` that is given by convolution. -/
@[implicit_reducible]
def convolutionMonoidal : MonoidalCategory (Kernel f F) :=
  monoidalCategory (convolution hF hf) (unitKernel hF) (isIso_leftUnitorHom_convolution hF hf)
    (isIso_rightUnitorHom_convolution hF hf)

/-- The tensor product is the convolution. -/
theorem curriedTensor_convolutionMonoidal :
    letI := convolutionMonoidal hF hf
    curriedTensor (Kernel f F) = F.convolution f :=
  rfl

/-- The unit is the direct image of the structure sheaf along the diagonal. -/
theorem tensorUnit_convolutionMonoidal :
    letI := convolutionMonoidal hF hf
    𝟙_ (Kernel f F) = (F.push (pullback.diagonal f)).obj (𝟙_ (F.D X)) :=
  rfl

/-- The sheaves on `X ×_S X` act on the sheaves on `X`. -/
@[implicit_reducible]
def convolutionLeftAction [P.ContainsIdentities] :
    letI := convolutionMonoidal hF hf
    MonoidalLeftAction (Kernel f F) (F.D X) :=
  monoidalLeftAction (convolution hF hf) (convolutionAction hF hf) (g := 𝟙 S) .of_id_fst
    (unitKernel hF) (isIso_leftUnitorHom_convolution hF hf)
      (isIso_rightUnitorHom_convolution hF hf) fun G =>
        (convolutionAction hF hf).isIso_leftUnitorHom _ (g := 𝟙 S) .of_id_fst
          (fun h sq => P.of_isPullback (h.isPullback_left .of_id_fst sq).flip (P.id_mem S)) G

/-- The action is given by `(K, G) ↦ pr₁_* (K ⊗ pr₂^* G)`. -/
theorem curriedAction_convolutionLeftAction [P.ContainsIdentities] :
    letI := convolutionMonoidal hF hf
    letI := convolutionLeftAction hF hf
    MonoidalLeftAction.curriedAction (Kernel f F) (F.D X) = F.convolutionAction f :=
  rfl

end ComplementaryLemmas.KernelConvolution
