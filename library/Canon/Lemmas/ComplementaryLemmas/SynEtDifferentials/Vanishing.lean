import Canon.Lemmas.ComplementaryLemmas.SynEtDifferentials.Presheaf
import Canon.Lemmas.ComplementaryLemmas.Syntomic.AdjoinRoot
import Canon.Lemmas.ComplementaryLemmas.Syntomic.Coverings
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified

/-!
# Differentials in characteristic `p`

If `p = 0` on `X`, then each relative differential on a syntomic-étale `X`-scheme vanishes on a
covering: a function becomes a `p`-th power there.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry

set_option backward.isDefEq.respectTransparency.types false

namespace ComplementaryLemmas.SynEtDifferentials

/-- Differentials do not change if the base is replaced by a formally unramified algebra over it. -/
theorem kaehlerMap_injective {A A' B : CommRingCat.{u}} {f : A ⟶ B} {g : A ⟶ A'} {f' : A' ⟶ B}
    {g' : B ⟶ B} (fac : g ≫ f' = f ≫ g') (hg' : g' = 𝟙 B) (hg : g.hom.FormallyUnramified) :
    Function.Injective (kaehlerMap fac) := by
  subst hg'
  have : Subsingleton (CommRingCat.KaehlerDifferential g) := by
    algebraize [g.hom]
    exact Algebra.FormallyUnramified.subsingleton_kaehlerDifferential
  let D : (CommRingCat.KaehlerDifferential f).Derivation f' :=
    .mk (fun b ↦ CommRingCat.KaehlerDifferential.d b) (by simp) (by simp) fun a ↦ by
      have h := kaehlerMap_d (f₁ := g) (f₂ := f) (g := 𝟙 A) (g' := f')
        (by rw [fac, Category.id_comp, Category.comp_id]) a
      rw [← h, Subsingleton.elim (CommRingCat.KaehlerDifferential.d a) 0, map_zero]
  have : RingHomCompTriple (𝟙 B : B ⟶ B).hom (RingHom.id B) (RingHom.id B) := ⟨rfl⟩
  refine Function.LeftInverse.injective (g := D.desc) (DFunLike.congr_fun
    (f := D.desc.hom.comp (kaehlerMap fac)) (g := LinearMap.id) (semilinearMap_ext fun b ↦ ?_))
  exact (congrArg D.desc (kaehlerMap_d fac b)).trans (D.desc_d b)

/-- In characteristic `p`, the differential of a `p`-th power is zero. -/
theorem d_pow_eq_zero {A B : CommRingCat.{u}} (f : A ⟶ B) {p : ℕ} (hp : (p : B) = 0) (t : B) :
    (CommRingCat.KaehlerDifferential.d (t ^ p) : CommRingCat.KaehlerDifferential f) = 0 := by
  let := f.hom.toAlgebra
  refine ((KaehlerDifferential.D A B).leibniz_pow t p).trans ?_
  rw [← Nat.cast_smul_eq_nsmul B, hp, zero_smul]
  rfl

/-- In characteristic `p`, a differential vanishes when finitely many functions become `p`-th
powers. -/
theorem exists_finset {A B : CommRingCat.{u}} {f : A ⟶ B} (x : CommRingCat.KaehlerDifferential f)
    (p : ℕ) : ∃ T : Finset B, ∀ {A' B' : CommRingCat.{u}} {f' : A' ⟶ B'} {g : A ⟶ A'} {g' : B ⟶ B'}
      (fac : g ≫ f' = f ≫ g'), (p : B') = 0 → (∀ b ∈ T, ∃ t, g' b = t ^ p) →
        kaehlerMap fac x = 0 := by
  classical
  have hx : x ∈ Submodule.span B (Set.range fun b : B ↦
    (CommRingCat.KaehlerDifferential.d b : CommRingCat.KaehlerDifferential f)) :=
    span_range_d f ▸ trivial
  induction hx using Submodule.span_induction with
  | zero => exact ⟨∅, fun fac _ _ ↦ map_zero (kaehlerMap fac)⟩
  | mem _ h =>
    obtain ⟨b, rfl⟩ := h
    refine ⟨{b}, fun {_ _ f' _ _} fac hp h ↦ ?_⟩
    obtain ⟨t, ht⟩ := h b (Finset.mem_singleton_self b)
    exact (kaehlerMap_d fac b).trans (ht ▸ d_pow_eq_zero f' hp t)
  | add x y _ _ hx hy =>
    obtain ⟨T₁, h₁⟩ := hx
    obtain ⟨T₂, h₂⟩ := hy
    refine ⟨T₁ ∪ T₂, fun fac hp h ↦ ?_⟩
    rw [map_add, h₁ fac hp fun b hb ↦ h b (Finset.mem_union_left _ hb),
      h₂ fac hp fun b hb ↦ h b (Finset.mem_union_right _ hb), add_zero]
  | smul b x _ hx =>
    obtain ⟨T, h⟩ := hx
    exact ⟨T, fun fac hp h' ↦ by rw [map_smulₛₗ, h fac hp h', smul_zero]⟩

section

variable {U X : Scheme.{u}} {f : U ⟶ X}

/-- Differentials on a chart do not change if the affine open below is made smaller. -/
theorem kaehlerRestrict_injective (c : f.KaehlerChart) (W : X.affineOpens) (hW : W.1 ≤ c.1.2.1)
    (h : c.1.1.1 ≤ f ⁻¹ᵁ W.1) :
    Function.Injective (f.kaehlerRestrict c ⟨(c.1.1, W), h⟩ le_rfl hW) := by
  refine kaehlerMap_injective _ (U.presheaf.map_id _) ?_
  have e : (𝟙 X : X ⟶ X).appLE c.1.2.1 W.1 hW = X.presheaf.map (homOfLE hW).op := by
    rw [Scheme.Hom.appLE, Scheme.Hom.id_app]
    exact Category.id_comp _
  rw [← e]
  exact (𝟙 X : X ⟶ X).formallyUnramified_appLE c.1.2.2 W.2 hW

/-- A family of differentials vanishes if it vanishes on charts that cover `U`. -/
theorem eq_zero_of_forall_exists (ω : f.relativeDifferentials)
    (h : ∀ u : U, ∃ c : f.KaehlerChart, u ∈ c.1.1.1 ∧ ω.1 c = 0) : ω = 0 := by
  refine Subtype.ext (funext fun c ↦ eq_of_locally c _ _ fun u hu ↦ ?_)
  obtain ⟨c₀, hu₀, h₀⟩ := h u
  obtain ⟨W, hW, huW, hle⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1 X.isBasis_affineOpens
    (show f u ∈ c.1.2.1 ⊓ c₀.1.2.1 from ⟨c.2 hu, c₀.2 hu₀⟩)
  obtain ⟨V, hV, huV, hle'⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1 U.isBasis_affineOpens
    (show u ∈ (c.1.1.1 ⊓ c₀.1.1.1) ⊓ f ⁻¹ᵁ W from ⟨⟨hu, hu₀⟩, huW⟩)
  have h₁ : V ≤ c.1.1.1 := hle'.trans (inf_le_left.trans inf_le_left)
  have h₂ : V ≤ c₀.1.1.1 := hle'.trans (inf_le_left.trans inf_le_right)
  let c' : f.KaehlerChart := ⟨(⟨V, hV⟩, ⟨W, hW⟩), hle'.trans inf_le_right⟩
  refine ⟨⟨V, hV⟩, h₁, huV, kaehlerRestrict_injective (shrink c ⟨V, hV⟩ h₁) ⟨W, hW⟩
    (hle.trans inf_le_left) c'.2 ?_⟩
  refine (restrict_restrict _ _ _ _ _ _ _ _).trans (Eq.trans ?_
    (restrict_restrict _ _ _ _ _ _ _ _).symm)
  refine ((ω.2 c c' h₁ (hle.trans inf_le_left)).symm.trans
    (ω.2 c₀ c' h₂ (hle.trans inf_le_right))).trans ?_
  exact (congrArg (f.kaehlerRestrict c₀ c' h₂ (hle.trans inf_le_right)) h₀).trans
    ((map_zero _).trans (map_zero _).symm)

/-- The functions on an affine open `V`, pulled back to the spectrum of an algebra over them. -/
theorem appLE_SpecMap_fromSpec {V : U.Opens} (hV : IsAffineOpen V) {C : CommRingCat.{u}}
    (φ : Γ(U, V) ⟶ C) (h) :
    (Spec.map φ ≫ hV.fromSpec).appLE V ⊤ h = φ ≫ (Scheme.ΓSpecIso C).inv := by
  rw [Scheme.Hom.comp_appLE, hV.fromSpec_app_self, Scheme.ΓSpecIso_inv_naturality, Category.assoc,
    Scheme.Hom.map_appLE]
  simp [Scheme.Hom.appLE]

/-- **In characteristic `p`, relative differentials vanish on a syntomic-étale covering.** -/
theorem exists_pullback_eq_zero {p : ℕ} (hp : p ≠ 0) (h0 : (p : Γ(U, ⊤)) = 0)
    (ω : f.relativeDifferentials) (u : U) : ∃ (V : Scheme.{u}) (g : V ⟶ U),
      SyntomicEtale p g ∧ u ∈ Set.range g ∧ pullback g rfl ω = 0 := by
  obtain ⟨W, hW, huW, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1 X.isBasis_affineOpens
    (show f u ∈ ⊤ from trivial)
  obtain ⟨V, hV, huV, hle⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1 U.isBasis_affineOpens
    (show u ∈ f ⁻¹ᵁ W from huW)
  let c : f.KaehlerChart := ⟨(⟨V, hV⟩, ⟨W, hW⟩), hle⟩
  obtain ⟨T, hT⟩ := exists_finset (f := f.appLE W V hle) (ω.1 c) p
  obtain ⟨C, _, _, hC, hsurj, hpow⟩ := Syntomic.exists_isSyntomic_forall_eq_pow hp T
  let φ : Γ(U, V) ⟶ CommRingCat.of C := CommRingCat.ofHom (algebraMap _ C)
  let g : Spec (.of C) ⟶ U := Spec.map φ ≫ hV.fromSpec
  have : Syntomic (Spec.map φ) :=
    (HasRingHomProperty.Spec_iff (P := @Syntomic)).2 (Syntomic.syntomicHom_algebraMap.2 hC)
  have : Syntomic hV.fromSpec := (Syntomic.syntomicEtale_of_isOpenImmersion _ p).toSyntomic
  have : Syntomic g := MorphismProperty.comp_mem @Syntomic _ _ ‹_› ‹_›
  have hgV (x) : g x ∈ V := hV.range_fromSpec.le ⟨Spec.map φ x, rfl⟩
  let c' : (g ≫ f).KaehlerChart := ⟨(⟨⊤, isAffineOpen_top _⟩, ⟨W, hW⟩), fun x _ ↦ hle (hgV x)⟩
  refine ⟨_, g, Syntomic.syntomicEtale_of_natCast_eq_zero g h0, ?_,
    eq_zero_of_forall_exists _ fun x ↦ ⟨c', trivial, ?_⟩⟩
  · obtain ⟨x, hx⟩ : u ∈ Set.range hV.fromSpec := hV.range_fromSpec ▸ huV
    obtain ⟨y, hy⟩ := hsurj x
    exact ⟨y, hx ▸ congrArg hV.fromSpec hy⟩
  · refine (pullback_apply g rfl ω c c' (fun x _ ↦ hgV x) le_rfl).trans ?_
    refine hT (by rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_comp_appLE]) ?_ fun b hb ↦ ?_
    · rw [← map_natCast g.appTop.hom, h0, map_zero]
    · obtain ⟨t, ht⟩ := hpow b hb
      refine ⟨(Scheme.ΓSpecIso (.of C)).inv t, ?_⟩
      rw [appLE_SpecMap_fromSpec, ← map_pow, ← ht]
      rfl

end

/-- **The presheaf of differentials is locally zero in characteristic `p`.** -/
theorem exists_mem_synEtTopology_pullback_eq_zero {X : Scheme.{u}} {p : ℕ} (hp : p ≠ 0)
    (h0 : (p : Γ(X, ⊤)) = 0) (U : X.SynEt p) (ω : U.hom.relativeDifferentials) :
    ∃ S ∈ X.synEtTopology p U, ∀ (V : X.SynEt p) (g : V ⟶ U), S g →
      pullback g.left (MorphismProperty.Over.w g) ω = 0 := by
  let S : Sieve U :=
    { arrows := fun V g ↦ pullback g.left (MorphismProperty.Over.w g) ω = 0
      downward_closed := fun {V W g} hg h ↦ by
        have := pullback_pullback g.left (MorphismProperty.Over.w g) h.left
          (MorphismProperty.Over.w h) ω
        rw [hg, map_zero] at this
        exact this.symm }
  refine ⟨S, Syntomic.mem_synEtTopology_iff.2 fun u ↦ ?_, fun V g hg ↦ hg⟩
  obtain ⟨V, g, hg, hu, h⟩ := exists_pullback_eq_zero hp
    ((map_natCast U.hom.appTop.hom p).symm.trans (h0 ▸ map_zero _)) ω u
  have : SyntomicEtale p U.hom := U.prop
  exact ⟨MorphismProperty.Over.mk ⊤ (g ≫ U.hom) (Syntomic.syntomicEtale_comp _ _ p),
    MorphismProperty.Over.homMk g rfl trivial, h, hg, hu⟩

/-- **The sheaf of relative differentials is zero in characteristic `p`**: so is each sheaf whose
sections are, locally, images of relative differentials. -/
theorem eq_zero_of_isSheaf {X : Scheme.{u}} {p : ℕ} (hp : p ≠ 0) (h0 : (p : Γ(X, ⊤)) = 0)
    {M : PresheafOfModules.{u} (X.synEtStructurePresheaf p ⋙ forget₂ CommRingCat RingCat)}
    (hM : Presheaf.IsSheaf (X.synEtTopology p) M.presheaf)
    (φ : ∀ U : X.SynEt p, U.hom.relativeDifferentials →ₗ[Γ(U.left, ⊤)] M.obj (op U))
    (hφ : ∀ (U V : X.SynEt p) (g : V ⟶ U) (ω : U.hom.relativeDifferentials),
      φ V (pullback g.left (MorphismProperty.Over.w g) ω) = (M.map g.op).hom (φ U ω))
    (hsurj : ∀ (U : X.SynEt p) (m : M.obj (op U)), ∃ S ∈ X.synEtTopology p U,
      ∀ (V : X.SynEt p) (g : V ⟶ U), S g → ∃ ω, φ V ω = (M.map g.op).hom m)
    (U : X.SynEt p) (m : M.obj (op U)) : m = 0 := by
  obtain ⟨S, hS, h⟩ := hsurj U m
  refine hM.isSeparated _ S hS m 0 fun V g hg ↦ ?_
  obtain ⟨ω, hω⟩ := h V g hg
  obtain ⟨T, hT, h'⟩ := exists_mem_synEtTopology_pullback_eq_zero hp h0 V ω
  refine Eq.trans ?_ (map_zero (M.map g.op).hom).symm
  refine hM.isSeparated _ T hT _ 0 fun W k hk ↦ ?_
  have := hφ V W k ω
  rw [h' W k hk, map_zero, hω] at this
  exact this.symm.trans (map_zero (M.map k.op).hom).symm

end ComplementaryLemmas.SynEtDifferentials
