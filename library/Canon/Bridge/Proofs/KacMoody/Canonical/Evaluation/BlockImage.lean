/-
Graded modules of a weight as modules over one content, and their maps.
-/
import Canon.Bridge.Proofs.KacMoody.Canonical.Evaluation.Projective
import Canon.Bridge.Proofs.KacMoody.Canonical.Evaluation.WeightLift
import Canon.Bridge.Proofs.Stendhal.GeneralModules

/-!
# Modules of a weight over the content of the weight

When the roots are independent a weight has at most one content. The graded modules of the weight
are then graded modules over the algebra of that content, or zero if there is none, and the maps
between them are the same. The images of a projective of a weight under words are finitely
generated and projective.

* `Canon.Stendhal.Components.contentOf`: the content of a weight.
* `Canon.Stendhal.Components.blockModule`, `Canon.Stendhal.Components.blockHom`: the modules and
  their maps.
* `Canon.Stendhal.Components.wordImage`: the image of a graded module under a 1-morphism.
* `Canon.Stendhal.Components.finite_and_projective_blockModule`: finiteness and projectivity.
-/

noncomputable section

open CategoryTheory PresentedBicategory
open scoped ModuleCat.Algebra

namespace Canon.Stendhal.Components

open TensorProductAlgebra (degreePiece)
open KacMoody (act Letter)
open KacMoody.ActionBridge (model Kills IsProjectiveOfWeight weightLift weightObj)

universe u v w

open scoped Classical

variable {I : Type u} {C : QuantumGroup.CartanDatum I} {k : Type v} [Field k] {ℓ : ℕ}
  {P : KLRParameters C.toOther k} {lam : Fin ℓ → I → ℕ} {X : Type w} [AddCommGroup X]
  {α : I → X} {h : I → X →+ ℤ} {Λ : X} {hw : IsHighestWeight C lam α h Λ} {a b : X}

variable (α Λ) in
/-- The content of a weight, or zero if there is none. -/
def contentOf (x : X) : I →₀ ℕ :=
  if hx : ∃ ν, generalWeight α Λ (contentBlock ν) = x then hx.choose else 0

/-- With independent roots every content of a weight is the chosen one. -/
theorem eq_contentOf (hroot : LinearIndependent ℤ α) {ν : I →₀ ℕ} {x : X}
    (hx : generalWeight α Λ (contentBlock ν) = x) : ν = contentOf α Λ x := by
  have he : ∃ μ, generalWeight α Λ (contentBlock μ) = x := ⟨ν, hx⟩
  rw [contentOf, dif_pos he]
  exact contentBlock_injective
    (generalWeight_injective (Λ := Λ) hroot (hx.trans he.choose_spec.symm))

/-- Only the component of the content of the weight acts. -/
theorem single_contentOf_smul (hroot : LinearIndependent ℤ α)
    {N : ModuleCat.{max u v} (Components P lam)} {x : X} (hN : InWeight P lam α Λ N x)
    (r : Components P lam) (n : N) :
    (Pi.single (contentOf α Λ x) (r (contentOf α Λ x)) : Components P lam) • n = r • n := by
  rcases hN with h | ⟨y, hy, hm⟩
  · exact Subsingleton.elim _ _
  by_cases hy' : ∃ ν, contentBlock ν = y
  · obtain ⟨ν, rfl⟩ := hy'
    rw [← eq_contentOf hroot hy, ← blockIdem_contentBlock, mul_smul, hm]
  · have h0 : n = 0 := by
      rw [← hm n, blockIdem_eq_zero (fun ν e => hy' ⟨ν, e⟩), zero_smul]
    rw [h0, smul_zero, smul_zero]

/-- The action of the component at the content of the weight. -/
@[implicit_reducible] def blockAction (hroot : LinearIndependent ℤ α)
    (N : (gradedLift (P := P) hw).Modules b) :
    Module (TensorProductAlgebra P lam (contentOf α Λ b)) N.module where
  smul r n := (Pi.single (contentOf α Λ b) r : Components P lam) • n
  one_smul n := (single_contentOf_smul hroot
    ((gradedLift_isGraded_iff hw _ _ _).1 N.isGraded).inWeight 1 n).trans (one_smul _ n)
  mul_smul r r' n := by
    show (Pi.single _ (r * r') : Components P lam) • n =
      (Pi.single _ r : Components P lam) • (Pi.single _ r' : Components P lam) • n
    rw [Pi.single_mul, mul_smul]
  smul_zero r := smul_zero (Pi.single _ r : Components P lam)
  smul_add r n n' := smul_add (Pi.single _ r : Components P lam) n n'
  add_smul r r' n := by
    show (Pi.single _ (r + r') : Components P lam) • n = _
    rw [Pi.single_add, add_smul]
    rfl
  zero_smul n := by
    show (Pi.single _ (0 : TensorProductAlgebra P lam (contentOf α Λ b)) :
      Components P lam) • n = 0
    rw [Pi.single_zero, zero_smul]

/-- A graded module of a weight as a graded module over the content of the weight. -/
def blockModule (hroot : LinearIndependent ℤ α) (N : (gradedLift (P := P) hw).Modules b) :
    GradedLeftModule.{max u v} (degreePiece P lam (contentOf α Λ b)) where
  carrier := N.module
  algebraModule := blockAction hroot N
  isScalarTower := letI := blockAction hroot N
    ⟨fun r r' n => show (Pi.single _ (r • r') : Components P lam) • n =
      r • (Pi.single _ r' : Components P lam) • n by rw [Pi.single_smul, smul_assoc]⟩
  piece := N.grade
  isInternal := by
    convert DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      ((gradedLift_isGraded_iff hw _ _ _).1 N.isGraded).indep
      ((gradedLift_isGraded_iff hw _ _ _).1 N.isGraded).iSup_eq_top
  smul_mem ha hn :=
    ((gradedLift_isGraded_iff hw _ _ _).1 N.isGraded).smul_mem (single_mem_degree ha) hn

instance (hroot : LinearIndependent ℤ α) (N : (gradedLift (P := P) hw).Modules b) :
    SMulCommClass (TensorProductAlgebra P lam (contentOf α Λ b)) k
      (blockModule hroot N).carrier :=
  SMulCommClass.symm _ _ _

variable (hroot : LinearIndependent ℤ α) {N N' : (gradedLift (P := P) hw).Modules b}

/-- A map of modules of a weight, linear over the content. -/
def blockHom : (N.module ⟶ N'.module) →ₗ[k]
    (blockModule hroot N).carrier
      →ₗ[TensorProductAlgebra P lam (contentOf α Λ b)] (blockModule hroot N').carrier where
  toFun φ :=
    { toFun := fun n => φ.hom n
      map_add' := map_add φ.hom
      map_smul' := fun r n =>
        map_smul φ.hom (Pi.single _ r : Components P lam) (show N.module from n) }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- No map is lost. -/
theorem blockHom_injective : Function.Injective (blockHom hroot (N := N) (N' := N')) :=
  fun _ _ h => ModuleCat.hom_ext (LinearMap.ext fun n => LinearMap.congr_fun h n)

/-- Every map linear over the content is a map of modules of the weight. -/
theorem exists_blockHom_eq
    (ψ : (blockModule hroot N).carrier
      →ₗ[TensorProductAlgebra P lam (contentOf α Λ b)] (blockModule hroot N').carrier) :
    ∃ φ : N.module ⟶ N'.module, blockHom hroot φ = ψ :=
  ⟨ModuleCat.ofHom (X := N.module) (Y := N'.module)
    { toFun := fun n => ψ n
      map_add' := map_add ψ
      map_smul' := fun r n => by
        refine Eq.trans ?_ (single_contentOf_smul hroot
          ((gradedLift_isGraded_iff hw _ _ _).1 N'.isGraded).inWeight r _)
        refine Eq.trans ?_ (map_smul ψ (r (contentOf α Λ b))
          (show (blockModule hroot N).carrier from n))
        exact congrArg ψ (single_contentOf_smul hroot
          ((gradedLift_isGraded_iff hw _ _ _).1 N.isGraded).inWeight r n).symm },
    rfl⟩

variable (M : (gradedLift (P := P) hw).Modules a)

/-- The image of a graded module under a word that leads to a weight. -/
abbrev wordImage (u : List (Letter I)) (hu : wordAct (act α) u a = b) :
    (gradedLift (P := P) hw).Modules b :=
  ⟨_, (gradedLift hw).pieces u a M.grade, hu ▸ (gradedLift hw).isGraded_pieces M.isGraded u⟩

include hroot in
/-- The image of a projective of a weight under a word is finitely generated and projective over
the content of the weight that it reaches. -/
theorem finite_and_projective_blockModule {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
    (hQ : P.Q = Q)
    (hkill' : Kills (weightLift (D := C)
      (isRepresentationOn_action (P := P) (lam := lam) hw).isWeighted) Q c)
    (hM : IsProjectiveOfWeight (InWeight P lam α Λ) M.module a) (u : List (Letter I))
    (hu : wordAct (act α) u a = b) :
    Module.Finite (TensorProductAlgebra P lam (contentOf α Λ b))
        (blockModule hroot (wordImage M u hu)).carrier ∧
      Module.Projective (TensorProductAlgebra P lam (contentOf α Λ b))
        (blockModule hroot (wordImage M u hu)).carrier := by
  subst hu hQ
  have hW := ((gradedLift_isGraded_iff hw _ _ _).1 (wordImage M u rfl).isGraded)
  have : Module.Finite k (wordObj (model (action P lam) h).map u M.module :
    ModuleCat.{max u v} (Components P lam)) := hW.finite
  by_cases hx : ∃ ν, generalWeight α Λ (contentBlock ν) = wordAct (act α) u a
  · obtain ⟨ν, hν⟩ := hx
    obtain rfl := eq_contentOf hroot hν
    let := blockAction hroot (wordImage M u rfl)
    exact finite_and_projective_of_isProjectiveOfWeight
      (M := (wordObj (model (action P lam) h).map u M.module :
        ModuleCat.{max u v} (Components P lam)))
      hroot hν (fun _ _ => rfl)
      (KacMoody.ActionBridge.IsRepresentation.projective_wordObj (isRepresentationOn_action hw)
        (fun hM _ _ _ hσ => hkill' (weightObj _ _ hM) hσ) hM u)
  · have hs : Subsingleton (blockModule hroot (wordImage M u rfl)).carrier := by
      rcases hW.inWeight with h0 | ⟨y, hy, hm⟩
      · exact h0
      · refine subsingleton_of_forall_eq 0 fun n => (hm n).symm.trans ?_
        rw [blockIdem_eq_zero (fun ν e => hx ⟨ν, e ▸ hy⟩)]
        exact zero_smul (Components P lam) (show (wordImage M u rfl).module from n)
    exact ⟨inferInstance, inferInstance⟩

end Canon.Stendhal.Components

end
