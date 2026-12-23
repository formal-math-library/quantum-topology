import Canon.CategoryTheory.Monoidal.Module.Finite
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.CategoryTheory.Preadditive.SingleObj
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace CategoryTheory.FiniteModuleWideningNonAbelian

open Limits MonoidalCategory MonoidalLeftAction MonoidalRightAction

variable (k : Type) [Field k]

/-- The source's standing assumption fails at `SingleObj k`: the one-object category whose
endomorphisms are the scalars `k` carries no abelian structure, since an abelian category has a
zero object, whose one endomorphism would make `0 = 1` in `k`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.2.2, unnumbered (prose
preceding Definition 2.2.7).
Catalogue: qt-def-finite-module-category. -/
theorem not_nonempty_abelian_singleObj : ¬ Nonempty (Abelian (SingleObj k)) := by
  rintro ⟨h⟩
  obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := SingleObj k)
  exact zero_ne_one (α := k) (hZ.eq_of_src (show Z ⟶ Z from (0 : k)) (show Z ⟶ Z from (1 : k)))

/-- The declarations hold at a `k`-linear monoidal category that is not abelian: the one-object
category `SingleObj k` (endomorphisms the scalars, `k`-linear, monoidal with `⋆ ⊗ ⋆ = ⋆`,
`a ⊗ b = a b` and identity constraints) acts on `Vect_k^{fd}` by scalars on the left,
`⋆ ⊙ V = V`, `a ⊙ V = a • 𝟙_V`, and on the right, `V ⊙ ⋆ = V`, `V ⊙ a = a • 𝟙_V`; this is a
finite left and a finite right module category: `Vect_k^{fd}` is finite, the actions are
bilinear, acting by `⋆` is the identity, and `a ↦ a • 𝟙_V` preserves the finite colimits that
exist in `SingleObj k`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.2.2, unnumbered (prose
preceding Definition 2.2.7).
Catalogue: qt-def-finite-module-category. -/
theorem exists_isFiniteModuleCategory_singleObj :
    ∃ (_ : Linear k (SingleObj k)) (_ : MonoidalCategory (SingleObj k))
      (_ : MonoidalPreadditive (SingleObj k)) (_ : MonoidalLinear k (SingleObj k))
      (_ : MonoidalLeftAction (SingleObj k) (FGModuleCat.{0} k))
      (_ : MonoidalRightAction (SingleObj k) (FGModuleCat.{0} k)),
      (∀ V : FGModuleCat.{0} k, SingleObj.star k ⊙ₗ V = V) ∧
      (∀ V : FGModuleCat.{0} k, V ⊙ᵣ SingleObj.star k = V) ∧
      IsFiniteLeftModuleCategory k (SingleObj k) (FGModuleCat.{0} k) ∧
      IsFiniteRightModuleCategory k (SingleObj k) (FGModuleCat.{0} k) := by
  let L : Linear k (SingleObj k) :=
    { homModule := fun _ _ => inferInstanceAs (Module k k)
      smul_comp := fun _ _ _ r f g => by
        change g * (r * f) = r * (g * f)
        ring
      comp_smul := fun _ _ _ f r g => by
        change (r * g) * f = r * (g * f)
        ring }
  let Mo : MonoidalCategory (SingleObj k) :=
    { tensorObj := fun _ _ => SingleObj.star k
      whiskerLeft := fun _ {_ _} f => f
      whiskerRight := fun {_ _} f _ => f
      tensorUnit := SingleObj.star k
      associator := fun _ _ _ => Iso.refl _
      leftUnitor := fun _ => Iso.refl _
      rightUnitor := fun _ => Iso.refl _
      id_tensorHom_id := fun _ _ => by
        change (1 : k) * 1 = 1
        ring
      tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => by
        change ((g₂ : k) * g₁) * ((f₂ : k) * f₁) = ((g₂ : k) * f₂) * ((g₁ : k) * f₁)
        ring
      whiskerLeft_id := fun _ _ => rfl
      id_whiskerRight := fun _ _ => rfl
      associator_naturality := fun f₁ f₂ f₃ => by
        change (1 : k) * ((f₃ : k) * ((f₂ : k) * f₁)) = (((f₃ : k) * f₂) * f₁) * 1
        ring
      leftUnitor_naturality := fun f => by
        change (1 : k) * f = (f : k) * 1
        ring
      rightUnitor_naturality := fun f => by
        change (1 : k) * f = (f : k) * 1
        ring
      pentagon := fun _ _ _ _ => by
        change ((1 : k) * 1) * 1 = 1 * 1
        ring
      triangle := fun _ _ => by
        change (1 : k) * 1 = 1
        ring }
  let MP : MonoidalPreadditive (SingleObj k) :=
    { whiskerLeft_zero := fun {_ _ _} => rfl
      zero_whiskerRight := fun {_ _ _} => rfl
      whiskerLeft_add := fun {_ _ _} _ _ => rfl
      add_whiskerRight := fun {_ _} _ _ _ => rfl }
  let ML : MonoidalLinear k (SingleObj k) :=
    { whiskerLeft_smul := fun _ {_ _} _ _ => rfl
      smul_whiskerRight := fun _ {_ _} _ _ => rfl }
  let A : MonoidalLeftAction (SingleObj k) (FGModuleCat.{0} k) :=
    { actionObj := fun _ V => V
      actionHomLeft := fun {_ _} a V => (a : k) • 𝟙 V
      actionHomRight := fun _ {_ _} g => g
      actionAssocIso := fun _ _ V => Iso.refl V
      actionUnitIso := fun V => Iso.refl V
      actionHom_def := fun _ _ => rfl
      actionHomRight_id := fun _ _ => rfl
      id_actionHomLeft := fun _ V => by
        change (1 : k) • 𝟙 V = 𝟙 V
        rw [one_smul]
      actionHom_comp := fun {_ _ _ V V' V''} f₁ f₂ g₁ g₂ => by
        change (((f₂ : k) * f₁) • 𝟙 V) ≫ (g₁ ≫ g₂) =
          (((f₁ : k) • 𝟙 V) ≫ g₁) ≫ (((f₂ : k) • 𝟙 V') ≫ g₂)
        simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
      actionAssocIso_hom_naturality := fun {_ _ _ _ V V'} f g h => by
        change ((((g : k) * f) • 𝟙 V) ≫ h) ≫ 𝟙 V' =
          𝟙 V ≫ (((f : k) • 𝟙 V) ≫ (((g : k) • 𝟙 V) ≫ h))
        simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id,
          smul_smul]
      actionUnitIso_hom_naturality := fun f => by
        change 𝟙 _ ≫ f = f ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id]
      whiskerLeft_actionHomLeft := fun _ {_ _} f V => by
        change (f : k) • 𝟙 V = 𝟙 V ≫ ((f : k) • 𝟙 V) ≫ 𝟙 V
        rw [Category.id_comp, Category.comp_id]
      whiskerRight_actionHomLeft := fun {_ _} _ f V => by
        change (f : k) • 𝟙 V = 𝟙 V ≫ ((f : k) • 𝟙 V) ≫ 𝟙 V
        rw [Category.id_comp, Category.comp_id]
      associator_actionHom := fun _ _ _ V => by
        change (1 : k) • 𝟙 V ≫ 𝟙 V ≫ 𝟙 V = 𝟙 V ≫ 𝟙 V
        rw [one_smul, Category.id_comp, Category.id_comp]
      leftUnitor_actionHom := fun _ V => by
        change (1 : k) • 𝟙 V = 𝟙 V ≫ 𝟙 V
        rw [one_smul, Category.id_comp]
      rightUnitor_actionHom := fun _ V => by
        change (1 : k) • 𝟙 V = 𝟙 V ≫ 𝟙 V
        rw [one_smul, Category.id_comp] }
  let B : MonoidalRightAction (SingleObj k) (FGModuleCat.{0} k) :=
    { actionObj := fun V _ => V
      actionHomLeft := fun f _ => f
      actionHomRight := fun V {_ _} a => (a : k) • 𝟙 V
      actionAssocIso := fun V _ _ => Iso.refl V
      actionUnitIso := fun V => Iso.refl V
      actionHom_def := fun _ _ => rfl
      actionHomRight_id := fun _ V => by
        change (1 : k) • 𝟙 V = 𝟙 V
        rw [one_smul]
      id_actionHomLeft := fun _ _ => rfl
      actionHom_comp := fun {_ _ _ V V' V''} f₁ f₂ g₁ g₂ => by
        change (f₁ ≫ f₂) ≫ (((g₂ : k) * g₁) • 𝟙 V'') =
          (f₁ ≫ ((g₁ : k) • 𝟙 V')) ≫ (f₂ ≫ ((g₂ : k) • 𝟙 V''))
        simp only [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul]
      actionAssocIso_hom_naturality := fun {V V'} {_ _ _ _} f g h => by
        change (f ≫ (((h : k) * g) • 𝟙 V')) ≫ 𝟙 V' =
          𝟙 V ≫ ((f ≫ ((g : k) • 𝟙 V')) ≫ ((h : k) • 𝟙 V'))
        simp only [Linear.comp_smul, Category.comp_id, Category.id_comp, smul_smul]
      actionUnitIso_hom_naturality := fun f => by
        change 𝟙 _ ≫ f = f ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id]
      actionHomRight_whiskerRight := fun {_ _} f _ V => by
        change (f : k) • 𝟙 V = 𝟙 V ≫ ((f : k) • 𝟙 V) ≫ 𝟙 V
        rw [Category.id_comp, Category.comp_id]
      whiskerRight_actionHomLeft := fun _ {_ _} f V => by
        change (f : k) • 𝟙 V = 𝟙 V ≫ ((f : k) • 𝟙 V) ≫ 𝟙 V
        rw [Category.id_comp, Category.comp_id]
      actionHom_associator := fun _ _ _ V => by
        change ((1 : k) • 𝟙 V) ≫ 𝟙 V ≫ 𝟙 V = 𝟙 V ≫ 𝟙 V
        rw [one_smul, Category.id_comp, Category.id_comp]
      actionHom_leftUnitor := fun _ V => by
        change (1 : k) • 𝟙 V = 𝟙 V ≫ 𝟙 V
        rw [one_smul, Category.id_comp]
      actionHom_rightUnitor := fun _ V => by
        change (1 : k) • 𝟙 V = 𝟙 V ≫ 𝟙 V
        rw [one_smul, Category.id_comp] }
  have hfin : IsFiniteAbelian k (FGModuleCat.{0} k) := by
    have inj : ∀ {X Y : FGModuleCat.{0} k} (f : X ⟶ Y) [Mono f],
        Function.Injective f.hom.hom := by
      intro X Y f _
      have : Mono ((forget₂ (FGModuleCat.{0} k) (ModuleCat k)).map f) := inferInstance
      exact (ModuleCat.mono_iff_injective _).1 this
    have surj : ∀ {X Y : FGModuleCat.{0} k} (f : X ⟶ Y) [Epi f],
        Function.Surjective f.hom.hom := by
      intro X Y f _
      have : Epi ((forget₂ (FGModuleCat.{0} k) (ModuleCat k)).map f) := inferInstance
      exact (ModuleCat.epi_iff_surjective _).1 this
    have bij : ∀ {X Y : FGModuleCat.{0} k} (f : X ⟶ Y),
        Function.Bijective f.hom.hom → IsIso f := by
      intro X Y f hf
      have : IsIso ((forget₂ (FGModuleCat.{0} k) (ModuleCat k)).map f) :=
        (ConcreteCategory.isIso_iff_bijective _).2 hf
      exact isIso_of_reflects_iso f (forget₂ (FGModuleCat.{0} k) (ModuleCat k))
    have finLen : ∀ X : FGModuleCat.{0} k, IsFiniteLengthObject X := by
      intro X
      have : Module.Finite k X.obj := X.property
      have hmono : StrictMono fun S : Subobject X =>
          Module.finrank k (S : FGModuleCat.{0} k).obj := by
        intro S T hST
        have : Module.Finite k (T : FGModuleCat.{0} k).obj := (T : FGModuleCat.{0} k).property
        have : Module.Finite k (S : FGModuleCat.{0} k).obj := (S : FGModuleCat.{0} k).property
        let g := Subobject.ofLE S T hST.le
        have hinj : Function.Injective g.hom.hom := inj g
        refine lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_injective hinj)
          fun heq => hST.ne ?_
        have : IsIso g := bij g
          ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).1 hinj⟩
        exact Subobject.eq_of_comm (asIso g) (Subobject.ofLE_arrow hST.le)
      let d : Subobject X → Fin (Module.finrank k X.obj + 1) := fun S =>
        ⟨Module.finrank k (S : FGModuleCat.{0} k).obj, by
          have : Module.Finite k (S : FGModuleCat.{0} k).obj := (S : FGModuleCat.{0} k).property
          exact Nat.lt_succ_of_le
            (LinearMap.finrank_le_finrank_of_injective (inj S.arrow))⟩
      have hd : StrictMono d := fun S T h => by
        change Module.finrank k _ < Module.finrank k _
        exact hmono h
      exact ⟨(isArtinianObject_iff_not_strictAnti X).2 fun f hf =>
          not_strictAnti_of_wellFoundedLT (d ∘ f) (hd.comp_strictAnti hf),
        (isNoetherianObject_iff_not_strictMono X).2 fun f hf =>
          not_strictMono_of_wellFoundedGT (d ∘ f) (hd.comp hf)⟩
    have proj : ∀ P : FGModuleCat.{0} k, Projective P := by
      intro P
      exact ⟨fun {E X} f e _ => by
        obtain ⟨g, hg⟩ := Module.projective_lifting_property e.hom.hom f.hom.hom (surj e)
        exact ⟨⟨ModuleCat.ofHom g⟩, by ext x; exact LinearMap.congr_fun hg x⟩⟩
    have line : ∀ (X : FGModuleCat.{0} k) [Simple X], Nonempty (X ≅ FGModuleCat.of k k) := by
      intro X _
      obtain ⟨x, hx⟩ : ∃ x : X.obj, x ≠ 0 := by
        by_contra hcon
        push Not at hcon
        apply id_nonzero X
        ext x
        exact (hcon _).trans (hcon _).symm
      let h : FGModuleCat.of k k ⟶ X := ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton k X.obj x)⟩
      have hh : h ≠ 0 := fun h0 => hx (by
        have := congrArg (fun φ : FGModuleCat.of k k ⟶ X => φ.hom.hom (1 : k)) h0
        simpa [h] using this)
      have : Mono h := by
        refine (forget₂ (FGModuleCat.{0} k) (ModuleCat k)).mono_of_mono_map ?_
        refine (ModuleCat.mono_iff_injective _).2 fun (a b : k) hab => ?_
        have hab' : a • x = b • x := hab
        have : (a - b) • x = 0 := by
          rw [sub_smul]; exact sub_eq_zero.2 hab'
        exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right hx)
      have : IsIso h := isIso_of_mono_of_nonzero hh
      exact ⟨(asIso h).symm⟩
    exact
      { finiteDimensional_hom := fun _ _ => inferInstance
        isFiniteLengthObject := finLen
        enoughProjectives := ⟨fun X => ⟨{ p := X, projective := proj X, f := 𝟙 X }⟩⟩
        exists_finset_simple := by
          classical
          exact ⟨{FGModuleCat.of k k}, fun X _ =>
            ⟨_, Finset.mem_singleton_self _, line X⟩⟩ }
  refine ⟨L, Mo, MP, ML, A, B, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  exact
    { toIsFiniteAbelian := hfin
      add_actionHomLeft := fun f g V => by
        change ((f : k) + g) • 𝟙 V = (f : k) • 𝟙 V + (g : k) • 𝟙 V
        rw [add_smul]
      smul_actionHomLeft := fun r {_ _} f V => by
        change (r * (f : k)) • 𝟙 V = r • ((f : k) • 𝟙 V)
        rw [smul_smul]
      actionHomRight_add := fun _ _ _ _ _ => rfl
      actionHomRight_smul := fun _ _ _ _ _ => rfl
      preservesFiniteColimits_actionLeft := fun _ =>
        inferInstanceAs (PreservesFiniteColimits (𝟭 (FGModuleCat.{0} k)))
      preservesFiniteColimits_actionRight := fun V => by
        constructor
        intro J _ _
        constructor
        intro K
        constructor
        intro c hc
        obtain ⟨j₀, hj₀⟩ : ∃ j, (c.ι.app j : k) ≠ 0 := by
          by_contra hz
          push Not at hz
          have h01 : (0 : c.pt ⟶ c.pt) = 𝟙 c.pt := hc.hom_ext fun j => by
            simp [hz j]
          exact zero_ne_one (α := k) h01
        refine ⟨IsColimit.ofExistsUnique fun s => ?_⟩
        let x : ∀ j, V ⟶ s.pt := fun j => s.ι.app j
        have hx : ∀ {j j' : J} (f : j ⟶ j'), (K.map f : k) • x j' = x j := by
          intro j j' f
          have hw := s.w f
          change ((K.map f : k) • 𝟙 V) ≫ x j' = x j at hw
          rwa [Linear.smul_comp, Category.id_comp] at hw
        have hprop : ∀ j, (c.ι.app j₀ : k) • x j = (c.ι.app j : k) • x j₀ := by
          intro j
          rw [← sub_eq_zero]
          refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun φ => ?_
          let t : Cocone K :=
            { pt := SingleObj.star k
              ι :=
                { app := fun j => (φ (x j) : k)
                  naturality := fun j j' f => by
                    change (φ (x j') : k) * (K.map f : k) = 1 * φ (x j)
                    rw [← hx f, map_smul, smul_eq_mul, one_mul, mul_comm] } }
          have hu : ∀ j, (hc.desc t : k) * (c.ι.app j : k) = φ (x j) := fun j => hc.fac t j
          rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hu j, ← hu j₀]
          ring
        change ∃! d : V ⟶ s.pt, ∀ j, ((c.ι.app j : k) • 𝟙 V) ≫ d = x j
        refine ⟨(c.ι.app j₀ : k)⁻¹ • x j₀, fun j => ?_, fun d hd => ?_⟩
        · rw [Linear.smul_comp, Category.id_comp, smul_smul, mul_comm, ← smul_smul,
            ← hprop j, smul_smul, inv_mul_cancel₀ hj₀, one_smul]
        · have h0 := hd j₀
          rw [Linear.smul_comp, Category.id_comp] at h0
          rw [← h0, smul_smul, inv_mul_cancel₀ hj₀, one_smul] }
  exact
    { toIsFiniteAbelian := hfin
      add_actionHomLeft := fun _ _ _ => rfl
      smul_actionHomLeft := fun _ {_ _} _ _ => rfl
      actionHomRight_add := fun V {_ _} f g => by
        change ((f : k) + g) • 𝟙 V = (f : k) • 𝟙 V + (g : k) • 𝟙 V
        rw [add_smul]
      actionHomRight_smul := fun r V {_ _} f => by
        change (r * (f : k)) • 𝟙 V = r • ((f : k) • 𝟙 V)
        rw [smul_smul]
      preservesFiniteColimits_actionRight := fun _ =>
        inferInstanceAs (PreservesFiniteColimits (𝟭 (FGModuleCat.{0} k)))
      preservesFiniteColimits_actionLeft := fun V => by
        constructor
        intro J _ _
        constructor
        intro K
        constructor
        intro c hc
        obtain ⟨j₀, hj₀⟩ : ∃ j, (c.ι.app j : k) ≠ 0 := by
          by_contra hz
          push Not at hz
          have h01 : (0 : c.pt ⟶ c.pt) = 𝟙 c.pt := hc.hom_ext fun j => by
            simp [hz j]
          exact zero_ne_one (α := k) h01
        refine ⟨IsColimit.ofExistsUnique fun s => ?_⟩
        let x : ∀ j, V ⟶ s.pt := fun j => s.ι.app j
        have hx : ∀ {j j' : J} (f : j ⟶ j'), (K.map f : k) • x j' = x j := by
          intro j j' f
          have hw := s.w f
          change ((K.map f : k) • 𝟙 V) ≫ x j' = x j at hw
          rwa [Linear.smul_comp, Category.id_comp] at hw
        have hprop : ∀ j, (c.ι.app j₀ : k) • x j = (c.ι.app j : k) • x j₀ := by
          intro j
          rw [← sub_eq_zero]
          refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun φ => ?_
          let t : Cocone K :=
            { pt := SingleObj.star k
              ι :=
                { app := fun j => (φ (x j) : k)
                  naturality := fun j j' f => by
                    change (φ (x j') : k) * (K.map f : k) = 1 * φ (x j)
                    rw [← hx f, map_smul, smul_eq_mul, one_mul, mul_comm] } }
          have hu : ∀ j, (hc.desc t : k) * (c.ι.app j : k) = φ (x j) := fun j => hc.fac t j
          rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hu j, ← hu j₀]
          ring
        change ∃! d : V ⟶ s.pt, ∀ j, ((c.ι.app j : k) • 𝟙 V) ≫ d = x j
        refine ⟨(c.ι.app j₀ : k)⁻¹ • x j₀, fun j => ?_, fun d hd => ?_⟩
        · rw [Linear.smul_comp, Category.id_comp, smul_smul, mul_comm, ← smul_smul,
            ← hprop j, smul_smul, inv_mul_cancel₀ hj₀, one_smul]
        · have h0 := hd j₀
          rw [Linear.smul_comp, Category.id_comp] at h0
          rw [← h0, smul_smul, inv_mul_cancel₀ hj₀, one_smul] }

end CategoryTheory.FiniteModuleWideningNonAbelian
