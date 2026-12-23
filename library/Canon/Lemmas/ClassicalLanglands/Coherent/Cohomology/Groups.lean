import Canon.Lemmas.ClassicalLanglands.Coherent.Cohomology.Basic
import Canon.Lemmas.ClassicalLanglands.FlasqueModules
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.Injective.Ext

/-!
# Cohomology of sheaves of modules over open sets

The cohomology of an `O_X`-module `M` over an open `U` is `Ext (freeOpen U) M`. This file gives
the restriction maps, the Mayer–Vietoris exact sequence, the vanishing for flasque modules and
the fact that classes of positive degree vanish locally.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The cohomology of `M` over `U` in degree `n`. -/
abbrev openCohomology (U : X.Opens) (M : X.Modules) (n : ℕ) : Type u :=
  Abelian.Ext.{u} (freeOpen U) M n

/-- The restriction map in cohomology. -/
abbrev openCohomologyRes {U V : X.Opens} (h : V ≤ U) {M : X.Modules} {n : ℕ}
    (α : openCohomology U M n) : openCohomology V M n :=
  (Abelian.Ext.mk₀ (freeOpenMap h)).comp α (zero_add n)

lemma freeOpen_hom_ext {U : X.Opens} {M : X.Modules} {φ ψ : freeOpen U ⟶ M}
    (h : freeOpenEquiv U M φ = freeOpenEquiv U M ψ) : φ = ψ :=
  (freeOpenEquiv U M).injective h

lemma freeOpenMap_comp {U V W : X.Opens} (h : W ≤ V) (h' : V ≤ U) :
    freeOpenMap h ≫ freeOpenMap h' = freeOpenMap (h.trans h') :=
  freeOpen_hom_ext (by
    rw [freeOpenEquiv_map_comp, ← Category.comp_id (freeOpenMap h'), freeOpenEquiv_map_comp,
      res_res, ← Category.comp_id (freeOpenMap (h.trans h')), freeOpenEquiv_map_comp])

lemma openCohomologyRes_res {U V W : X.Opens} (h : W ≤ V) (h' : V ≤ U) {M : X.Modules} {n : ℕ}
    (α : openCohomology U M n) :
    openCohomologyRes h (openCohomologyRes h' α) = openCohomologyRes (h.trans h') α := by
  simp only [openCohomologyRes, Abelian.Ext.mk₀_comp_mk₀_assoc, freeOpenMap_comp]

lemma openCohomologyRes_comp {U V : X.Opens} (h : V ≤ U) {M N : X.Modules} {a b c : ℕ}
    (α : openCohomology U M a) (β : Abelian.Ext.{u} M N b) (hc : a + b = c) :
    openCohomologyRes h (α.comp β hc) = (openCohomologyRes h α).comp β hc :=
  (Abelian.Ext.comp_assoc _ _ _ (zero_add a) hc (by omega)).symm

/-- A section as a cohomology class of degree zero. -/
abbrev openCohomologyMk₀ {U : X.Opens} {M : X.Modules} (s : Γ(M, U)) : openCohomology U M 0 :=
  Abelian.Ext.mk₀ ((freeOpenEquiv U M).symm s)

lemma openCohomologyMk₀_comp {U : X.Opens} {M N : X.Modules} (s : Γ(M, U)) (g : M ⟶ N) :
    (openCohomologyMk₀ s).comp (Abelian.Ext.mk₀ g) (zero_add 0) =
      openCohomologyMk₀ (g.app U s) := by
  rw [Abelian.Ext.mk₀_comp_mk₀]
  congr 1
  exact freeOpen_hom_ext (by simp [freeOpenEquiv_comp])

lemma openCohomologyRes_mk₀ {U V : X.Opens} (h : V ≤ U) {M : X.Modules} (s : Γ(M, U)) :
    openCohomologyRes h (openCohomologyMk₀ s) = openCohomologyMk₀ (M.res h s) := by
  rw [openCohomologyRes, Abelian.Ext.mk₀_comp_mk₀]
  congr 1
  exact freeOpen_hom_ext (by simp [freeOpenEquiv_map_comp])

lemma exists_openCohomologyMk₀ {U : X.Opens} {M : X.Modules} (α : openCohomology U M 0) :
    ∃ s : Γ(M, U), openCohomologyMk₀ s = α := by
  obtain ⟨φ, rfl⟩ := Abelian.Ext.mk₀_bijective (freeOpen U) M |>.2 α
  exact ⟨freeOpenEquiv U M φ,
    congrArg Abelian.Ext.mk₀ ((freeOpenEquiv U M).symm_apply_apply φ)⟩

/-- The free module on the empty open is zero. -/
lemma isZero_freeOpen_bot : IsZero (freeOpen (⊥ : X.Opens)) := by
  rw [IsZero.iff_id_eq_zero]
  refine freeOpen_hom_ext ?_
  let F : TopCat.Sheaf Ab X := ⟨_, (freeOpen (⊥ : X.Opens)).isSheaf⟩
  exact F.eq_of_locally_eq'
    (fun i : Empty ↦ i.elim) _ (fun i ↦ i.elim) bot_le _ _ (fun i ↦ i.elim)

lemma openCohomology_bot_eq_zero {M : X.Modules} {n : ℕ}
    (α : openCohomology (⊥ : X.Opens) M n) : α = 0 := by
  rw [← Abelian.Ext.mk₀_id_comp α, isZero_freeOpen_bot.eq_of_src (𝟙 _) 0, Abelian.Ext.mk₀_zero,
    Abelian.Ext.zero_comp]

section MayerVietoris

variable (V W : X.Opens)

/-- The Mayer–Vietoris sequence of free modules on two opens. -/
def mayerVietorisComplex : ShortComplex X.Modules :=
  ShortComplex.mk
    (biprod.lift (freeOpenMap (inf_le_left : V ⊓ W ≤ V))
      (-freeOpenMap (inf_le_right : V ⊓ W ≤ W)))
    (biprod.desc (freeOpenMap (le_sup_left : V ≤ V ⊔ W)) (freeOpenMap (le_sup_right : W ≤ V ⊔ W)))
    (by rw [biprod.lift_desc, Preadditive.neg_comp, freeOpenMap_comp, freeOpenMap_comp,
      add_neg_cancel])

lemma exists_app_eq_glue {M : X.Modules} (a : Γ(M, V)) (b : Γ(M, W))
    (h : M.res inf_le_left a = M.res (inf_le_right : V ⊓ W ≤ W) b) :
    ∃! s : Γ(M, V ⊔ W), M.res le_sup_left s = a ∧ M.res le_sup_right s = b := by
  let F : TopCat.Sheaf Ab X := ⟨_, M.isSheaf⟩
  let U : Bool → X.Opens := fun i ↦ match i with | true => V | false => W
  let sf : ∀ i, Γ(M, U i) := fun i ↦ match i with | true => a | false => b
  have hle (i : Bool) : U i ≤ V ⊔ W := match i with | true => le_sup_left | false => le_sup_right
  have hcov : V ⊔ W ≤ iSup U := sup_le (le_iSup U true) (le_iSup U false)
  obtain ⟨s, hs, huniq⟩ := F.existsUnique_gluing' U (V ⊔ W) (fun i ↦ homOfLE (hle i)) hcov sf (by
    rintro (_ | _) (_ | _)
    · rfl
    · have h' := congr(M.res (inf_comm W V).le $h)
      rw [res_res, res_res] at h'
      exact h'.symm
    · exact h
    · rfl)
  refine ⟨s, ⟨hs true, hs false⟩, fun t ht ↦ huniq t ?_⟩
  rintro (_ | _)
  exacts [ht.2, ht.1]

lemma mayerVietoris_shortExact : (mayerVietorisComplex V W).ShortExact := by
  have hdata : ∀ {M : X.Modules} (φ : freeOpen V ⊞ freeOpen W ⟶ M),
      (mayerVietorisComplex V W).f ≫ φ = 0 →
        ∃! ψ : freeOpen (V ⊔ W) ⟶ M, (mayerVietorisComplex V W).g ≫ ψ = φ := by
    intro M φ hφ
    let a := freeOpenEquiv V M (biprod.inl ≫ φ)
    let b := freeOpenEquiv W M (biprod.inr ≫ φ)
    have hab : M.res inf_le_left a = M.res (inf_le_right : V ⊓ W ≤ W) b := by
      have h := congr(freeOpenEquiv (V ⊓ W) M $hφ)
      have hdec : (mayerVietorisComplex V W).f ≫ φ =
          freeOpenMap (inf_le_left : V ⊓ W ≤ V) ≫ biprod.inl ≫ φ -
            freeOpenMap (inf_le_right : V ⊓ W ≤ W) ≫ biprod.inr ≫ φ := by
        dsimp only [mayerVietorisComplex]
        rw [biprod.lift_eq, Preadditive.add_comp, sub_eq_add_neg]
        simp
      rw [hdec, map_sub, freeOpenEquiv_map_comp, freeOpenEquiv_map_comp] at h
      exact sub_eq_zero.mp (h.trans (map_zero (freeOpenEquiv (V ⊓ W) M)))
    obtain ⟨s, ⟨hs₁, hs₂⟩, huniq⟩ := exists_app_eq_glue V W a b hab
    refine ⟨(freeOpenEquiv _ M).symm s, ?_, fun ψ hψ ↦ freeOpen_hom_ext ?_⟩
    · apply biprod.hom_ext'
      · refine freeOpen_hom_ext ?_
        simp [mayerVietorisComplex, freeOpenEquiv_map_comp, hs₁, a]
      · refine freeOpen_hom_ext ?_
        simp [mayerVietorisComplex, freeOpenEquiv_map_comp, hs₂, b]
    · rw [AddEquiv.apply_symm_apply]
      apply huniq
      subst hψ
      constructor
      · simp [mayerVietorisComplex, freeOpenEquiv_map_comp, a]
      · simp [mayerVietorisComplex, freeOpenEquiv_map_comp, b]
  have hepi : Epi (mayerVietorisComplex V W).g := by
    refine Preadditive.epi_of_cancel_zero _ fun {M} ψ hψ ↦ ?_
    obtain ⟨_, _, huniq⟩ := hdata (0 : _ ⟶ M) comp_zero
    exact (huniq ψ hψ).trans (huniq 0 comp_zero).symm
  refine { exact := ?_, mono_f := ?_, epi_g := hepi }
  · exact ShortComplex.exact_of_g_is_cokernel _ (CokernelCofork.IsColimit.ofπ _ _
      (fun φ hφ ↦ (hdata φ hφ).choose) (fun φ hφ ↦ (hdata φ hφ).choose_spec.1)
      (fun φ hφ ψ hψ ↦ (hdata φ hφ).choose_spec.2 ψ hψ))
  · have : Mono ((mayerVietorisComplex V W).f ≫ biprod.fst) := by
      dsimp only [mayerVietorisComplex]
      rw [biprod.lift_fst]
      infer_instance
    exact mono_of_mono _ biprod.fst

variable {V W}

/-- A class that vanishes on two opens comes from the connecting map. -/
lemma exists_mayerVietoris_δ {M : X.Modules} {n : ℕ} (α : openCohomology (V ⊔ W) M (n + 1))
    (hV : openCohomologyRes le_sup_left α = 0) (hW : openCohomologyRes le_sup_right α = 0) :
    ∃ β : openCohomology (V ⊓ W) M n,
      (mayerVietoris_shortExact V W).extClass.comp β (add_comm 1 n) = α := by
  refine Abelian.Ext.contravariant_sequence_exact₃ (mayerVietoris_shortExact V W) M α ?_
    (add_comm 1 n)
  apply Abelian.Ext.biprod_ext
  · simp only [mayerVietorisComplex, Abelian.Ext.mk₀_comp_mk₀_assoc, biprod.inl_desc]
    exact hV.trans (Abelian.Ext.comp_zero _ _ _ _ _).symm
  · simp only [mayerVietorisComplex, Abelian.Ext.mk₀_comp_mk₀_assoc, biprod.inr_desc]
    exact hW.trans (Abelian.Ext.comp_zero _ _ _ _ _).symm

lemma mayerVietoris_δ_comp_res_sub {M : X.Modules} {n : ℕ} (a : openCohomology V M n)
    (b : openCohomology W M n) :
    (mayerVietoris_shortExact V W).extClass.comp
      (openCohomologyRes inf_le_left a - openCohomologyRes inf_le_right b :
        openCohomology (V ⊓ W) M n) (add_comm 1 n) = 0 := by
  have h : (openCohomologyRes inf_le_left a - openCohomologyRes inf_le_right b :
      openCohomology (V ⊓ W) M n) = (Abelian.Ext.mk₀ (mayerVietorisComplex V W).f).comp
        ((Abelian.Ext.mk₀ (biprod.fst : freeOpen V ⊞ freeOpen W ⟶ _)).comp a (zero_add n) +
          (Abelian.Ext.mk₀ (biprod.snd : freeOpen V ⊞ freeOpen W ⟶ _)).comp b (zero_add n))
        (zero_add n) := by
    simp [mayerVietorisComplex, openCohomologyRes, sub_eq_add_neg, Abelian.Ext.mk₀_neg]
  rw [h]
  exact (mayerVietoris_shortExact V W).extClass_comp_assoc _

/-- A class on `V ⊔ W` that vanishes on `V` and `W` vanishes if the cohomology one degree lower
on `V ⊓ W` consists of differences of classes on `V` and `W`. -/
theorem eq_zero_of_res_eq_zero {M : X.Modules} {n : ℕ} (α : openCohomology (V ⊔ W) M (n + 1))
    (hV : openCohomologyRes le_sup_left α = 0) (hW : openCohomologyRes le_sup_right α = 0)
    (h : ∀ β : openCohomology (V ⊓ W) M n, ∃ a b,
      openCohomologyRes inf_le_left a - openCohomologyRes inf_le_right b = β) : α = 0 := by
  obtain ⟨β, rfl⟩ := exists_mayerVietoris_δ α hV hW
  obtain ⟨a, b, rfl⟩ := h β
  exact mayerVietoris_δ_comp_res_sub a b

end MayerVietoris

/-- A module is acyclic on `U` if its cohomology over `U` vanishes in positive degrees. -/
def IsAcyclicOn (M : X.Modules) (U : X.Opens) : Prop :=
  ∀ (n : ℕ) (α : openCohomology U M (n + 1)), α = 0

lemma isAcyclicOn_of_injective (M : X.Modules) [Injective M] (U : X.Opens) : M.IsAcyclicOn U :=
  fun _ α ↦ α.eq_zero_of_injective

section ShortExact

variable {S : ShortComplex X.Modules} (hS : S.ShortExact) {U : X.Opens}
include hS

/-- If `H¹(U, -)` of the first term vanishes, then sections of the last term over `U` lift. -/
lemma app_surjective_of_openCohomology_eq_zero
    (h : ∀ α : openCohomology U S.X₁ 1, α = 0) : Function.Surjective (S.g.app U) := by
  intro s
  obtain ⟨x, hx⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS (openCohomologyMk₀ s)
    (zero_add 1) (h _)
  obtain ⟨t, rfl⟩ := exists_openCohomologyMk₀ x
  rw [openCohomologyMk₀_comp] at hx
  exact ⟨t, (freeOpenEquiv U S.X₃).symm.injective ((Abelian.Ext.mk₀_bijective _ _).1 hx)⟩

/-- A class of degree one of the first term vanishes on an open if it maps to zero and the
sections of the last term lift. -/
lemma eq_zero_of_app_surjective (hsurj : Function.Surjective (S.g.app U))
    (α : openCohomology U S.X₁ 1) (hα : α.comp (Abelian.Ext.mk₀ S.f) (add_zero 1) = 0) :
    α = 0 := by
  obtain ⟨β, rfl⟩ := Abelian.Ext.covariant_sequence_exact₁ _ hS α hα (zero_add 1)
  obtain ⟨s, rfl⟩ := exists_openCohomologyMk₀ β
  obtain ⟨t, rfl⟩ := hsurj s
  rw [← openCohomologyMk₀_comp, Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (by omega),
    hS.comp_extClass, Abelian.Ext.comp_zero]

lemma isAcyclicOn_of_shortExact (h₁ : S.X₁.IsAcyclicOn U) (h₂ : S.X₂.IsAcyclicOn U) :
    S.X₃.IsAcyclicOn U := by
  intro n α
  obtain ⟨β, rfl⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS α rfl (h₁ (n + 1) _)
  rw [h₂ n β, Abelian.Ext.zero_comp]

/-- Acyclicity of the first term from that of the middle term and the last term. -/
lemma isAcyclicOn_left (h₂ : S.X₂.IsAcyclicOn U) (h₃ : S.X₃.IsAcyclicOn U)
    (hsurj : Function.Surjective (S.g.app U)) : S.X₁.IsAcyclicOn U := by
  rintro (_ | n) α
  · exact eq_zero_of_app_surjective hS hsurj α (h₂ 0 _)
  · obtain ⟨β, rfl⟩ := Abelian.Ext.covariant_sequence_exact₁ _ hS α (h₂ (n + 1) _) rfl
    rw [h₃ n β, Abelian.Ext.zero_comp]

end ShortExact

/-- The short exact sequence of an embedding into an injective module. -/
abbrev injectiveEmbedding (M : X.Modules) : ShortComplex X.Modules :=
  ShortComplex.mk _ _ (cokernel.condition (Injective.ι M))

lemma injectiveEmbedding_shortExact (M : X.Modules) : (injectiveEmbedding M).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
  mono_f := inferInstanceAs (Mono (Injective.ι M))
  epi_g := inferInstanceAs (Epi (cokernel.π _))

/-- Flasque modules are acyclic on every open. -/
theorem IsFlasque.isAcyclicOn {M : X.Modules} (hM : M.IsFlasque) (U : X.Opens) :
    M.IsAcyclicOn U := by
  intro n
  induction n generalizing M with
  | zero =>
    intro α
    have hS := shortExact_map_toAbSheaf (injectiveEmbedding_shortExact M)
    have : TopCat.Sheaf.IsFlasque ((injectiveEmbedding M).map toAbSheaf).X₁ :=
      hM.isFlasque_toAbSheaf
    exact eq_zero_of_app_surjective (injectiveEmbedding_shortExact M)
      ((AddCommGrpCat.epi_iff_surjective _).1
        (TopCat.Sheaf.IsFlasque.epi_of_shortExact hS (U := U)))
      α (isAcyclicOn_of_injective _ U 0 _)
  | succ n ih =>
    intro α
    have hS := shortExact_map_toAbSheaf (injectiveEmbedding_shortExact M)
    have : TopCat.Sheaf.IsFlasque ((injectiveEmbedding M).map toAbSheaf).X₁ :=
      hM.isFlasque_toAbSheaf
    have : TopCat.Sheaf.IsFlasque ((injectiveEmbedding M).map toAbSheaf).X₂ :=
      (isFlasque_of_injective (Injective.under M)).isFlasque_toAbSheaf
    have hQ : (injectiveEmbedding M).X₃.IsFlasque :=
      .of_toAbSheaf (TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂ hS)
    obtain ⟨β, rfl⟩ := Abelian.Ext.covariant_sequence_exact₁ _
      (injectiveEmbedding_shortExact M) α (isAcyclicOn_of_injective _ U (n + 1) _) rfl
    rw [ih hQ β, Abelian.Ext.zero_comp]

/-- A cohomology class of positive degree vanishes near every point. -/
theorem exists_openCohomologyRes_eq_zero {U : X.Opens} {M : X.Modules} {n : ℕ}
    (α : openCohomology U M (n + 1)) (x : X) (hx : x ∈ U) :
    ∃ (V : X.Opens) (hV : V ≤ U), x ∈ V ∧ openCohomologyRes hV α = 0 := by
  induction n generalizing M with
  | zero =>
    have hS := injectiveEmbedding_shortExact M
    obtain ⟨β, rfl⟩ := Abelian.Ext.covariant_sequence_exact₁ _ hS α
      (isAcyclicOn_of_injective _ U 0 _) (zero_add 1)
    obtain ⟨s, rfl⟩ := exists_openCohomologyMk₀ β
    have := hS.epi_g
    obtain ⟨V, hV, hxV, t, ht⟩ := exists_app_eq_res_of_epi (injectiveEmbedding M).g s x hx
    refine ⟨V, hV, hxV, ?_⟩
    rw [openCohomologyRes_comp, openCohomologyRes_mk₀, ← ht, ← openCohomologyMk₀_comp,
      Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (by omega), hS.comp_extClass,
      Abelian.Ext.comp_zero]
  | succ n ih =>
    have hS := injectiveEmbedding_shortExact M
    obtain ⟨β, rfl⟩ := Abelian.Ext.covariant_sequence_exact₁ _ hS α
      (isAcyclicOn_of_injective _ U (n + 1) _) rfl
    obtain ⟨V, hV, hxV, hβ⟩ := ih β
    refine ⟨V, hV, hxV, ?_⟩
    rw [openCohomologyRes_comp, hβ, Abelian.Ext.zero_comp]

end AlgebraicGeometry.Scheme.Modules
