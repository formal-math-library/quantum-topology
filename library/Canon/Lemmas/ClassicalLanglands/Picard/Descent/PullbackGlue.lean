import Canon.Lemmas.ClassicalLanglands.Picard.Descent.ZariskiDescent
import Canon.Lemmas.ClassicalLanglands.SquareRoot.PullbackComparisons

/-!
# Gluing along inverse images

Morphisms and sheaves of modules glue along a covering family of open immersions, in terms of
inverse images and of pulled back sections.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_hom_of_forall_pullback`: morphisms glue.
* `AlgebraicGeometry.Scheme.Modules.exists_glued_pullback`: invertible modules glue.
-/

universe w u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} {M N : X.Modules}

section Immersion

variable {f : Y ⟶ X} [IsOpenImmersion f]

/-- Over an open inside the range of an open immersion the sections are those of the inverse
image. -/
theorem bijective_pullbackSectionHom {W : X.Opens} {V : Y.Opens} (hW : W ≤ f.opensRange)
    (h : V ≤ f ⁻¹ᵁ W) (h' : f ⁻¹ᵁ W ≤ V) : Function.Bijective (pullbackSectionHom f M h) := by
  obtain rfl := le_antisymm h h'
  exact bijective_pullbackSection_of_isOpenImmersion f M h (image_preimage_eq_of_le hW)

/-- Pulled back sections in terms of the restriction. -/
theorem pullbackSectionHom_eq_restrict (W : X.Opens) (x : Γ(M, W)) :
    pullbackSectionHom f M (le_refl (f ⁻¹ᵁ W)) x =
      ((restrictFunctorIsoPullback f).hom.app M).app (f ⁻¹ᵁ W)
        (M.res (f.image_preimage_le W) x) := by
  rw [← unit_app_eq_pullbackSection, ← Adjunction.unit_leftAdjointUniq_hom_app
    (restrictAdjunction f) (pullbackPushforwardAdjunction f) M]
  rfl

/-- A morphism between restrictions and the one between inverse images, on sections. -/
theorem app_pullbackSectionHom (φ : M.restrict f ⟶ N.restrict f)
    (ψ : (pullback f).obj M ⟶ (pullback f).obj N)
    (h : φ ≫ (restrictFunctorIsoPullback f).hom.app N =
      (restrictFunctorIsoPullback f).hom.app M ≫ ψ) {W : X.Opens} (hW : W ≤ f.opensRange)
    (x : Γ(M, W)) :
    ψ.app (f ⁻¹ᵁ W) (pullbackSectionHom f M le_rfl x) =
      pullbackSectionHom f N le_rfl (appOn φ W hW x) := by
  rw [pullbackSectionHom_eq_restrict, pullbackSectionHom_eq_restrict, appOn_apply, res_res,
    res_self]
  exact (ConcreteCategory.congr_hom (congrArg (fun χ ↦ Hom.app χ (f ⁻¹ᵁ W)) h) _).symm

end Immersion

section Hom

variable {ι : Type w} {Z : ι → Scheme.{u}} (f : ∀ i, Z i ⟶ X) [∀ i, IsOpenImmersion (f i)]

/-- Morphisms with equal inverse images on the members of a cover are equal. -/
theorem hom_ext_of_forall_pullback (hcov : ⨆ i, (f i).opensRange = ⊤) {φ ψ : M ⟶ N}
    (h : ∀ i, (pullback (f i)).map φ = (pullback (f i)).map ψ) : φ = ψ := by
  refine hom_ext_of_forall_restrict f hcov fun i ↦ ?_
  have n := fun {M N : X.Modules} (φ : M ⟶ N) ↦
    (restrictFunctorIsoPullback (f i)).hom.naturality φ
  exact (cancel_mono ((restrictFunctorIsoPullback (f i)).hom.app _)).1
    ((n φ).trans ((congrArg (_ ≫ ·) (h i)).trans (n ψ).symm))

/-- **Morphisms glue**: morphisms between the inverse images on the members of a cover with equal
values on the sections over the overlaps come from one morphism. -/
theorem exists_hom_of_forall_pullback (hcov : ⨆ i, (f i).opensRange = ⊤)
    (φ : ∀ i, (pullback (f i)).obj M ⟶ (pullback (f i)).obj N)
    (hφ : ∀ i j (W : X.Opens), W ≤ (f i).opensRange → W ≤ (f j).opensRange →
      ∀ (x : Γ(M, W)) (y z : Γ(N, W)),
        (φ i).app (f i ⁻¹ᵁ W) (pullbackSectionHom (f i) M le_rfl x) =
          pullbackSectionHom (f i) N le_rfl y →
        (φ j).app (f j ⁻¹ᵁ W) (pullbackSectionHom (f j) M le_rfl x) =
          pullbackSectionHom (f j) N le_rfl z → y = z) :
    ∃ ψ : M ⟶ N, ∀ i, (pullback (f i)).map ψ = φ i := by
  let φ' : ∀ i, M.restrict (f i) ⟶ N.restrict (f i) := fun i ↦
    (restrictFunctorIsoPullback (f i)).hom.app M ≫ φ i ≫
      (restrictFunctorIsoPullback (f i)).inv.app N
  have h' : ∀ i, φ' i ≫ (restrictFunctorIsoPullback (f i)).hom.app N =
      (restrictFunctorIsoPullback (f i)).hom.app M ≫ φ i := fun i ↦ by
    simp only [φ', Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  obtain ⟨ψ, hψ, -⟩ := existsUnique_hom_of_forall_restrict f hcov φ' fun i j W hi hj x ↦
    hφ i j W hi hj x _ _ (app_pullbackSectionHom _ _ (h' i) hi x)
      (app_pullbackSectionHom _ _ (h' j) hj x)
  refine ⟨ψ, fun i ↦ (cancel_epi ((restrictFunctorIsoPullback (f i)).hom.app M)).1 ?_⟩
  exact ((restrictFunctorIsoPullback (f i)).hom.naturality ψ).symm.trans
    ((congrArg (· ≫ _) (hψ i)).trans (h' i))

/-- A morphism whose inverse images on the members of a cover are isomorphisms is one. -/
theorem isIso_of_forall_pullback (hcov : ⨆ i, (f i).opensRange = ⊤) (φ : M ⟶ N)
    (h : ∀ i, IsIso ((pullback (f i)).map φ)) : IsIso φ :=
  isIso_of_forall_restrict f hcov φ fun i ↦
    (NatIso.isIso_map_iff (restrictFunctorIsoPullback (f i)) φ).2 (h i)

end Hom

section Object

variable {ι : Type u} {Z : ι → Scheme.{u}} {f : ∀ i, Z i ⟶ X} [∀ i, IsOpenImmersion (f i)]
  {L : ∀ i, (Z i).Modules}

/-- **Invertible modules glue** along transition maps between their sections. -/
theorem exists_glued_pullback (hcov : ⨆ i, (f i).opensRange = ⊤) (hL : ∀ i, IsInvertible (L i))
    (t : ∀ (i j : ι) (W : X.Opens), W ≤ (f i).opensRange → W ≤ (f j).opensRange →
      (Γ((pushforward (f i)).obj (L i), W) →ₗ[Γ(X, W)] Γ((pushforward (f j)).obj (L j), W)))
    (ht : ∀ {i j : ι} {W W' : X.Opens} (hi : W ≤ (f i).opensRange) (hj : W ≤ (f j).opensRange)
      (h : W' ≤ W) x, ((pushforward (f j)).obj (L j)).res h (t i j W hi hj x) =
        t i j W' (h.trans hi) (h.trans hj) (((pushforward (f i)).obj (L i)).res h x))
    (ht₁ : ∀ {i : ι} {W : X.Opens} (hi : W ≤ (f i).opensRange) x, t i i W hi hi x = x)
    (ht₂ : ∀ {i j l : ι} {W : X.Opens} (hi : W ≤ (f i).opensRange) (hj : W ≤ (f j).opensRange)
      (hl : W ≤ (f l).opensRange) x, t j l W hj hl (t i j W hi hj x) = t i l W hi hl x) :
    ∃ (G : X.Modules) (_ : IsInvertible G) (e : ∀ i, (pullback (f i)).obj G ≅ L i),
      ∀ (i j : ι) (W : X.Opens) (hi : W ≤ (f i).opensRange) (hj : W ≤ (f j).opensRange)
        (s : Γ(G, W)), t i j W hi hj ((e i).hom.app (f i ⁻¹ᵁ W)
          (pullbackSectionHom (f i) G le_rfl s)) =
            (e j).hom.app (f j ⁻¹ᵁ W) (pullbackSectionHom (f j) G le_rfl s) := by
  let D : GlueData f :=
    { obj := fun i ↦ (pushforward (f i)).obj (L i)
      map := t
      map_res := ht
      map_self := ht₁
      map_map := ht₂ }
  let e : ∀ i, (pullback (f i)).obj D.glued ≅ L i := fun i ↦
    ((restrictFunctorIsoPullback (f i)).app D.glued).symm ≪≫ D.gluedIso i ≪≫
      (restrictFunctorAdjCounitIso (f i)).app (L i)
  have he : ∀ i (W : X.Opens) (hW : W ≤ (f i).opensRange) (s : Γ(D.glued, W)),
      (e i).hom.app (f i ⁻¹ᵁ W) (pullbackSectionHom (f i) D.glued le_rfl s) =
        D.proj i W hW s := fun i W hW s ↦ by
    have h := homEquiv_pullback_app (f i)
      ((D.gluedIso i).hom ≫ ((restrictFunctorAdjCounitIso (f i)).app (L i)).hom) W s
    rw [Adjunction.homEquiv_unit] at h
    refine (congrArg ((e i).hom.app (f i ⁻¹ᵁ W)) (unit_app_eq_pullbackSection _ _ _ s).symm).trans
      (h.trans ?_)
    rw [← GlueData.appOn_gluedIso_hom]
    rfl
  refine ⟨D.glued, D.isInvertible_glued hcov fun i ↦ (hL i).of_iso
    ((restrictFunctorAdjCounitIso (f i)).app (L i)).symm, e, fun i j W hi hj s ↦ ?_⟩
  rw [he i W hi, he j W hj]
  exact D.map_proj hi hj s

end Object

end AlgebraicGeometry.Scheme.Modules
