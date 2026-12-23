import Canon.AlgebraicGeometry.Modules.TensorTwist
import Canon.ClassicalLanglands.Picard.LineBundle.Sanity
import Canon.Lemmas.ClassicalLanglands.CurveBridge.LocalFrame
import Canon.Lemmas.ClassicalLanglands.FrameRank
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

namespace AlgebraicGeometry.Scheme.Modules

open CategoryTheory
open MonoidalCategory Limits

universe u

variable {Z : Scheme.{u}}

/-- Sheafification from presheaves of `𝒪_Z`-modules to sheaves of `𝒪_Z`-modules, taken along the
identity map of `𝒪_Z`. This is the very functor that `Modules.tensorRight` is built from. -/
noncomputable abbrev sheafificationId (Z : Scheme.{u}) : _root_.PresheafOfModules.{u}
    (Z.presheaf ⋙ forget₂ CommRingCat RingCat) ⥤ Z.Modules :=
  @_root_.PresheafOfModules.sheafification.{u} _ _ _ _ _
    (𝟙 Z.ringCatSheaf.obj)
    (Presheaf.isLocallyInjective_of_injective _ _
      fun _ ↦ Function.injective_id)
    (Presheaf.isLocallySurjective_of_surjective _ _
      fun _ ↦ Function.surjective_id)
    _ _

/-- Unfolding the twist: to form `E ⊗ L`, forget to presheaves of modules, tensor there, and
sheafify the result. -/
theorem tensorRight_eq (L : Z.Modules) : tensorRight L =
    SheafOfModules.forget.{u} Z.ringCatSheaf ⋙
      MonoidalCategory.tensorRight (C := _root_.PresheafOfModules.{u}
          (Z.presheaf ⋙ forget₂ CommRingCat RingCat))
        ((SheafOfModules.forget.{u} Z.ringCatSheaf).obj L) ⋙
      sheafificationId Z :=
  rfl

/-- Forgetting that `𝒪_Z` is a sheaf yields the monoidal unit among presheaves of modules. -/
theorem forget_obj_unit : (SheafOfModules.forget.{u} Z.ringCatSheaf).obj
      (SheafOfModules.unit Z.ringCatSheaf) =
    𝟙_ (_root_.PresheafOfModules.{u}
      (Z.presheaf ⋙ forget₂ CommRingCat RingCat)) :=
  rfl

/-- A sheaf of modules is recovered, naturally, by sheafifying its underlying presheaf. The
isomorphism is the counit of the adjunction between sheafification along `𝟙 𝒪_Z` and the
forgetful functor. -/
noncomputable def sheafificationIdForgetIso : SheafOfModules.forget.{u} Z.ringCatSheaf ⋙
    sheafificationId Z ≅ 𝟭 Z.Modules :=
  (asIso
    (@_root_.PresheafOfModules.sheafificationAdjunction.{u} _ _ _ _ _
      (𝟙 Z.ringCatSheaf.obj)
      (Presheaf.isLocallyInjective_of_injective _ _
        fun _ ↦ Function.injective_id)
      (Presheaf.isLocallySurjective_of_surjective _ _
        fun _ ↦ Function.surjective_id)
      _ _).counit :)

/-- An isomorphism `L ≅ L'` induces an isomorphism between the twist by `L` and the twist
by `L'`. -/
noncomputable def tensorRightMapIso {L L' : Z.Modules}
    (i : L ≅ L') : tensorRight L ≅ tensorRight L' :=
  Functor.isoWhiskerLeft
    (SheafOfModules.forget.{u} Z.ringCatSheaf)
    (Functor.isoWhiskerRight
      ((MonoidalCategory.tensoringRight (_root_.PresheafOfModules.{u}
        (Z.presheaf ⋙ forget₂ CommRingCat RingCat))).mapIso
        ((SheafOfModules.forget.{u} Z.ringCatSheaf).mapIso i))
      (sheafificationId Z))

/-- Twisting by the structure sheaf does nothing: `E ⊗ 𝒪_Z ≅ E`, naturally in `E`. -/
noncomputable def tensorRightUnitIso : tensorRight
    (SheafOfModules.unit Z.ringCatSheaf) ≅ 𝟭 Z.Modules :=
  Functor.isoWhiskerLeft
    (SheafOfModules.forget.{u} Z.ringCatSheaf)
    (Functor.isoWhiskerRight
      (MonoidalCategory.rightUnitorNatIso (_root_.PresheafOfModules.{u}
        (Z.presheaf ⋙ forget₂ CommRingCat RingCat)))
      (sheafificationId Z) ≪≫
        Functor.leftUnitor _) ≪≫
    sheafificationIdForgetIso

/-- Twisting the structure sheaf by `L` returns `L`, that is, `𝒪_Z ⊗ L ≅ L`. -/
noncomputable def tensorRightObjUnitIso (L : Z.Modules) : (tensorRight L).obj
    (SheafOfModules.unit Z.ringCatSheaf) ≅ L :=
  (sheafificationId Z).mapIso
    (MonoidalCategory.leftUnitor (C := _root_.PresheafOfModules.{u}
        (Z.presheaf ⋙ forget₂ CommRingCat RingCat))
      ((SheafOfModules.forget.{u} Z.ringCatSheaf).obj L)) ≪≫ sheafificationIdForgetIso.app L

/-- `𝒪_Z` is the free module on a single generator. -/
noncomputable def freeOneIso : (SheafOfModules.free (ULift.{u} (Fin 1)) : Z.Modules) ≅
    SheafOfModules.unit Z.ringCatSheaf :=
  haveI : Unique (ULift.{u} (Fin 1)) :=
    Equiv.ulift.unique
  Limits.coproductUniqueIso _

/-- Twisting by the free module on a single generator is naturally isomorphic to the identity
functor. -/
noncomputable def tensorRightFreeOneIso {X : Scheme.{u}} : tensorRight
    (SheafOfModules.free (ULift.{u} (Fin 1)) : X.Modules) ≅ 𝟭 X.Modules :=
  tensorRightMapIso freeOneIso ≪≫
    tensorRightUnitIso

/-- Additivity of the twist by the free module on a single generator, carried over from the
identity functor. -/
instance additive_tensorRight_freeOne : Functor.Additive
    (tensorRight (SheafOfModules.free (ULift.{u} (Fin 1)) : Z.Modules)) :=
  Functor.additive_of_iso
    (Iso.symm (tensorRightFreeOneIso (X := Z)))

/-- If `G` is isomorphic to the identity functor, then applying `G` to an object `k` times gives
an object isomorphic to the original one. -/
noncomputable def iterateIso {G : Z.Modules ⥤ Z.Modules}
    (i : G ≅ 𝟭 Z.Modules) : ∀ (k : ℕ) (P : Z.Modules),
      G.obj^[k] P ≅ P
  | 0, _ => Iso.refl _
  | m + 1, Q => iterateIso i m (G.obj Q) ≪≫ i.app Q

/-- A module isomorphic to a finitely presented one is itself finitely presented. -/
theorem isFinitePresentation_of_iso {P Q : Z.Modules} (i : P ≅ Q)
    (hP : SheafOfModules.IsFinitePresentation
      (R := Z.ringCatSheaf) P) :
    SheafOfModules.IsFinitePresentation
      (R := Z.ringCatSheaf) Q :=
  ObjectProperty.prop_of_iso
    (SheafOfModules.isFinitePresentation Z.ringCatSheaf) i hP

/-- Free on `r` generators implies locally free of rank `r`. -/
theorem isLocallyFreeOfRank_free (r : ℕ) : IsLocallyFreeOfRank r
    (SheafOfModules.free (ULift.{u} (Fin r)) : Z.Modules) := by
  refine ⟨(SheafOfModules.free.generatingSections
    (ULift.{u} (Fin r))).localGeneratorsData, inferInstance, ?_⟩
  intro _
  exact ⟨Equiv.ulift⟩

/-- Forgetting the rank: locally free of rank `r` implies locally free. -/
theorem IsLocallyFreeOfRank.isLocallyFree {r : ℕ} {P : Z.Modules}
    (hP : IsLocallyFreeOfRank r P) :
    SheafOfModules.IsLocallyFree (R := Z.ringCatSheaf) P := by
  obtain ⟨D, hD, -⟩ := hP
  have := hD
  exact D.isLocallyFree

/-- Let `P` be locally free of rank `r`. Every point has an open neighbourhood carrying `r`
sections of `P` whose restrictions to any smaller open form a basis of the sections there. -/
theorem IsLocallyFreeOfRank.exists_basis_near {r : ℕ} {P : Z.Modules}
    (hP : IsLocallyFreeOfRank r P) (z : Z) :
    ∃ (V : Z.Opens) (_ : z ∈ V) (s : Fin r → Γ(P, V)),
      ∀ (V' : Z.Opens) (hV' : V' ≤ V), Function.Bijective
        fun f : Fin r → Γ(Z, V') ↦
          ∑ j, f j • P.presheaf.map (homOfLE hV').op (s j) := by
  obtain ⟨D, hD, card⟩ := hP
  -- some member of the trivialising cover contains `z`
  obtain ⟨k, hk⟩ : ∃ k, z ∈ D.X k := by
    obtain ⟨T, g, ⟨k, ⟨t⟩⟩, hT⟩ := D.coversTop (⊤ : Z.Opens) z trivial
    exact ⟨k, t.le hT⟩
  -- number its generators by `Fin r`
  obtain ⟨τ⟩ := card k
  let := Fintype.ofEquiv _ τ.symm
  open ClassicalLanglands.CurveBridge in obtain ⟨s, hs⟩ := exists_frame_of_isLocallyFreeData D hD k
  refine ⟨D.X k, hk, s ∘ τ.symm, fun V' hV' ↦ ?_⟩
  convert! (hs V' hV').comp (Equiv.arrowCongr τ.symm (Equiv.refl Γ(Z, V'))).bijective using 1
  funext f
  refine Fintype.sum_equiv τ.symm _ _ ?_
  intro j
  simp [Equiv.arrowCongr_apply]

/-- A module on a non-empty scheme is locally free of at most one rank. -/
theorem IsLocallyFreeOfRank.eq [Nonempty Z] {p q : ℕ} {P : Z.Modules}
    (hp : IsLocallyFreeOfRank p P)
    (hq : IsLocallyFreeOfRank q P) : p = q := by
  obtain ⟨z⟩ := ‹Nonempty Z›
  obtain ⟨A, hzA, s, hs⟩ := hp.exists_basis_near z
  obtain ⟨B, hzB, t, ht⟩ := hq.exists_basis_near z
  have : Nonempty ↥(A ⊓ B) := ⟨⟨z, hzA, hzB⟩⟩
  -- a basis of `k` sections over `A ⊓ B` identifies the sections with a free module of rank `k`
  have coords {k : ℕ} (v : Fin k → Γ(P, A ⊓ B))
      (hv : Function.Bijective fun f : Fin k → Γ(Z, A ⊓ B) => ∑ j, f j • v j) :
      Nonempty ((Fin k → Γ(Z, A ⊓ B)) ≃ₗ[Γ(Z, A ⊓ B)] Γ(P, A ⊓ B)) :=
    ⟨LinearEquiv.ofBijective (Fintype.linearCombination _ v) hv⟩
  obtain ⟨εp⟩ := coords _ (hs (A ⊓ B) inf_le_left)
  obtain ⟨εq⟩ := coords _ (ht (A ⊓ B) inf_le_right)
  exact eq_of_fin_equiv Γ(Z, A ⊓ B) (εp.trans εq.symm)

/-- Over the non-empty scheme `Spec ℤ`, the zero sheaf fails to be locally free of rank one. -/
theorem not_isLocallyFreeOfRank_one_free_zero : ¬ IsLocallyFreeOfRank 1
    (SheafOfModules.free (ULift.{0} (Fin 0)) :
      (Spec (CommRingCat.of ℤ)).Modules) := by
  intro hfree
  have hcard : (1 : ℕ) = 0 := hfree.eq (isLocallyFreeOfRank_free 0)
  exact absurd hcard Nat.one_ne_zero

/-- On `Spec ℤ`, the quotient of the structure sheaf by multiplication by `2` is generated by one
global section, yet it is not locally free of rank one. -/
theorem not_isLocallyFreeOfRank_one_cokernel_two : ¬ IsLocallyFreeOfRank 1
    (cokernel ((2 : ℕ) • 𝟙
      (SheafOfModules.unit (Spec (CommRingCat.of ℤ)).ringCatSheaf : (Spec
        (CommRingCat.of ℤ)).Modules))) := by
  intro hfree
  let B := Spec (CommRingCat.of ℤ)
  let dbl := (2 : ℕ) •
    𝟙 (SheafOfModules.unit B.ringCatSheaf : B.Modules)
  -- multiplication by `2` is zero on the cokernel
  have hdbl : (2 : ℕ) • 𝟙 (cokernel dbl) = 0 := by
    have hπ := cokernel.condition dbl
    rw [Preadditive.nsmul_comp, Category.id_comp] at hπ
    refine (cancel_epi (cokernel.π dbl)).1 ?_
    rw [Preadditive.comp_nsmul, Category.comp_id, comp_zero]
    exact hπ
  obtain ⟨z⟩ := (inferInstance : Nonempty B)
  obtain ⟨V, hzV, s, hs⟩ := hfree.exists_basis_near z
  have : Nonempty V := ⟨⟨z, hzV⟩⟩
  -- hence `2` kills every section over `V`
  have hann : ∀ t : Γ(cokernel dbl, V), (2 : Γ(B, V)) • t = 0 := by
    intro t
    let evalAt : (cokernel dbl ⟶ cokernel dbl) →+
        Γ(cokernel dbl, V) :=
      AddMonoidHom.mk'
        (fun g ↦ Scheme.Modules.Hom.app g V t)
        (fun _ _ ↦ rfl)
    rw [two_smul, ← two_nsmul]
    exact ((map_nsmul evalAt 2 (𝟙 _)).symm.trans (congrArg evalAt hdbl)).trans (map_zero evalAt)
  -- so the basis property forces `2 = 0` in the functions on `V`
  have hvanish := congrFun ((hs V le_rfl).1 (a₁ := fun _ => (2 : Γ(B, V))) (a₂ := 0) (by
    simp [hann])) 0
  -- but the integers embed in those functions
  have hembed : Function.Injective
      ((ΓSpecIso (CommRingCat.of ℤ)).inv ≫ B.presheaf.map
        (homOfLE (le_top : V ≤ ⊤)).op).hom := by
    have : Nonempty (⊤ : B.Opens) :=
      ⟨⟨z, trivial⟩⟩
    have hres := map_injective_of_isIntegral B (homOfLE (le_top : V ≤ ⊤))
    have hglob := ConcreteCategory.bijective_of_isIso (ΓSpecIso (CommRingCat.of ℤ)).inv
    exact hres.comp hglob.1
  exact two_ne_zero (hembed (a₁ := (2 : ℤ)) (a₂ := 0) (by simpa using hvanish))

/-- Invertible modules are locally free of rank one. -/
theorem isLocallyFreeOfRank_one_of_isInvertible {P : Z.Modules}
    (hP : P.IsInvertible) : IsLocallyFreeOfRank 1 P := by
  refine isLocallyFreeOfRank_of_frames fun z ↦ ?_
  obtain ⟨V, hzV, t, ht⟩ := IsInvertible.exists_isGenerator hP z
  refine ⟨V, fun _ ↦ t, hzV, fun V' hV' ↦ ?_⟩
  convert! (ht V' hV').comp (Equiv.funUnique (Fin 1) Γ(Z, V')).bijective using 1
  funext f
  exact Fin.sum_univ_one _

/-- Locally free of rank one does not imply free: the non-principal ideal `(2, 1 + √-5)` of
`ℤ[√-5]` provides a module with the first property and not the second. -/
theorem exists_isLocallyFreeOfRank_one_not_free : ∃ (Y : Scheme.{0}) (L : Y.Modules),
    IsLocallyFreeOfRank 1 L ∧
      IsEmpty (L ≅
        SheafOfModules.free (ULift.{0} (Fin 1))) := by
  obtain ⟨Y, L, hinv, hnontriv⟩ := LineBundleSanity.exists_isInvertible_isEmpty_iso
  refine ⟨Y, L, isLocallyFreeOfRank_one_of_isInvertible hinv, ⟨fun i ↦ ?_⟩⟩
  exact hnontriv.false (i ≪≫ freeOneIso)

end AlgebraicGeometry.Scheme.Modules

