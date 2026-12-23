import Canon.Lemmas.ComplementaryLemmas.SynEtDifferentials.Charts

/-!
# Pullback of relative differentials

Relative differentials on `U` over `X` can be pulled back along each morphism `U' ⟶ U`.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry

set_option backward.isDefEq.respectTransparency.types false

namespace ComplementaryLemmas.SynEtDifferentials

variable {U U' U'' X : Scheme.{u}} {f : U ⟶ X} {f' : U' ⟶ X} {f'' : U'' ⟶ X}

/-- The pullback of differentials between charts, as a semilinear map. -/
abbrev chartMap (g : U' ⟶ U) (hg : g ≫ f = f') (c : f.KaehlerChart) (c' : f'.KaehlerChart)
    (hV : c'.1.1.1 ≤ g ⁻¹ᵁ c.1.1.1) (hW : c'.1.2.1 ≤ c.1.2.1) :
    f.kaehlerAt c →ₛₗ[(g.appLE _ _ hV).hom] f'.kaehlerAt c' :=
  kaehlerMap (g := X.presheaf.map (homOfLE hW).op) (g' := g.appLE _ _ hV)
    (by subst hg; rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_comp_appLE])

/-- Pullback between charts, followed by restriction. -/
theorem kaehlerRestrict_chartMap (g : U' ⟶ U) (hg : g ≫ f = f') (c : f.KaehlerChart)
    (c₁ c₂ : f'.KaehlerChart) (hV : c₁.1.1.1 ≤ g ⁻¹ᵁ c.1.1.1) (hW : c₁.1.2.1 ≤ c.1.2.1)
    (hV' : c₂.1.1.1 ≤ c₁.1.1.1) (hW' : c₂.1.2.1 ≤ c₁.1.2.1) (x : f.kaehlerAt c) :
    f'.kaehlerRestrict c₁ c₂ hV' hW' (chartMap g hg c c₁ hV hW x) =
      chartMap g hg c c₂ (hV'.trans hV) (hW'.trans hW) x :=
  kaehlerMap_kaehlerMap _ _ _ (Scheme.Hom.appLE_map _ _ _) x

/-- Restriction, followed by pullback between charts. -/
theorem chartMap_kaehlerRestrict (g : U' ⟶ U) (hg : g ≫ f = f') (c₁ c₂ : f.KaehlerChart)
    (c : f'.KaehlerChart) (hV' : c₂.1.1.1 ≤ c₁.1.1.1) (hW' : c₂.1.2.1 ≤ c₁.1.2.1)
    (hV : c.1.1.1 ≤ g ⁻¹ᵁ c₂.1.1.1) (hW : c.1.2.1 ≤ c₂.1.2.1) (x : f.kaehlerAt c₁) :
    chartMap g hg c₂ c hV hW (f.kaehlerRestrict c₁ c₂ hV' hW' x) =
      chartMap g hg c₁ c (hV.trans (g.preimage_mono hV')) (hW.trans hW') x :=
  kaehlerMap_kaehlerMap _ _ _ (Scheme.Hom.map_appLE _ _ _) x

/-- Pullbacks between charts compose. -/
theorem chartMap_chartMap (g : U' ⟶ U) (hg : g ≫ f = f') (h : U'' ⟶ U') (hh : h ≫ f' = f'')
    (c : f.KaehlerChart) (c' : f'.KaehlerChart) (c'' : f''.KaehlerChart)
    (hV : c'.1.1.1 ≤ g ⁻¹ᵁ c.1.1.1) (hW : c'.1.2.1 ≤ c.1.2.1)
    (hV' : c''.1.1.1 ≤ h ⁻¹ᵁ c'.1.1.1) (hW' : c''.1.2.1 ≤ c'.1.2.1) (x : f.kaehlerAt c) :
    chartMap h hh c' c'' hV' hW' (chartMap g hg c c' hV hW x) =
      chartMap (h ≫ g) (by rw [Category.assoc, hg, hh]) c c'' (hV'.trans (h.preimage_mono hV))
        (hW'.trans hW) x :=
  kaehlerMap_kaehlerMap _ _ _ (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _) x

/-- Near each point there are small charts of `f'` and of `f`, over the same affine open. -/
theorem exists_chart (g : U' ⟶ U) (hg : g ≫ f = f') (c : f'.KaehlerChart) (W : U.Opens) (u : U')
    (hu : u ∈ c.1.1.1) (huW : g u ∈ W) : ∃ (V : U'.affineOpens) (V' : U.affineOpens),
      V'.1 ≤ f ⁻¹ᵁ c.1.2.1 ∧ u ∈ V.1 ∧ V.1 ≤ c.1.1.1 ∧ V.1 ≤ g ⁻¹ᵁ V'.1 ∧ V'.1 ≤ W := by
  have hu' : g u ∈ f ⁻¹ᵁ c.1.2.1 := by
    subst hg
    exact c.2 hu
  obtain ⟨V', hV', huV', hle⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1 U.isBasis_affineOpens
    (show g u ∈ W ⊓ f ⁻¹ᵁ c.1.2.1 from ⟨huW, hu'⟩)
  obtain ⟨V, hV, huV, hle'⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1 U'.isBasis_affineOpens
    (show u ∈ c.1.1.1 ⊓ g ⁻¹ᵁ V' from ⟨hu, huV'⟩)
  exact ⟨⟨V, hV⟩, ⟨V', hV'⟩, hle.trans inf_le_right, huV, hle'.trans inf_le_left,
    hle'.trans inf_le_right, hle.trans inf_le_left⟩

/-- The pullback of a compatible family of differentials to a chart does not depend on the chart
from which one pulls back. -/
theorem chartMap_eq_chartMap {ω : ∀ c : f.KaehlerChart, f.kaehlerAtTop c}
    (hω : ω ∈ f.relativeDifferentials) (g : U' ⟶ U) (hg : g ≫ f = f') (c₁ c₂ : f.KaehlerChart)
    (c : f'.KaehlerChart) (hV₁ : c.1.1.1 ≤ g ⁻¹ᵁ c₁.1.1.1) (hW₁ : c.1.2.1 ≤ c₁.1.2.1)
    (hV₂ : c.1.1.1 ≤ g ⁻¹ᵁ c₂.1.1.1) (hW₂ : c.1.2.1 ≤ c₂.1.2.1) :
    chartMap g hg c₁ c hV₁ hW₁ (ω c₁) = chartMap g hg c₂ c hV₂ hW₂ (ω c₂) := by
  refine eq_of_locally c _ _ fun u hu ↦ ?_
  obtain ⟨V, V', hV', huV, h₁, h₂, h₃⟩ :=
    exists_chart g hg c (c₁.1.1.1 ⊓ c₂.1.1.1) u hu ⟨hV₁ hu, hV₂ hu⟩
  let c₃ : f.KaehlerChart := ⟨(V', c.1.2), hV'⟩
  refine ⟨V, h₁, huV, ?_⟩
  have key (c₀ : f.KaehlerChart) (hV : c.1.1.1 ≤ g ⁻¹ᵁ c₀.1.1.1) (hW : c.1.2.1 ≤ c₀.1.2.1)
      (h : V'.1 ≤ c₀.1.1.1) : res c V h₁ (chartMap g hg c₀ c hV hW (ω c₀)) =
        chartMap g hg c₃ (shrink c V h₁) h₂ le_rfl (ω c₃) := by
    rw [kaehlerRestrict_chartMap,
      ← chartMap_kaehlerRestrict g hg c₀ c₃ (shrink c V h₁) h hW h₂ le_rfl]
    exact congrArg _ (hω c₀ c₃ h hW).symm
  rw [key c₁ hV₁ hW₁ (h₃.trans inf_le_left), key c₂ hV₂ hW₂ (h₃.trans inf_le_right)]

/-- **Pullback of differentials to a chart**: there is exactly one differential on a chart of `f'`
that is, on small charts, the pullback of a given compatible family for `f`. -/
theorem existsUnique_pullback {ω : ∀ c : f.KaehlerChart, f.kaehlerAtTop c}
    (hω : ω ∈ f.relativeDifferentials) (g : U' ⟶ U) (hg : g ≫ f = f') (c₁ : f'.KaehlerChart) :
    ∃! y : f'.kaehlerAt c₁, ∀ (c₂ : f'.KaehlerChart) (hV : c₂.1.1.1 ≤ c₁.1.1.1)
      (hW : c₂.1.2.1 ≤ c₁.1.2.1) (c : f.KaehlerChart) (hV' : c₂.1.1.1 ≤ g ⁻¹ᵁ c.1.1.1)
      (hW' : c₂.1.2.1 ≤ c.1.2.1),
        f'.kaehlerRestrict c₁ c₂ hV hW y = chartMap g hg c c₂ hV' hW' (ω c) := by
  choose V V' hV' hu hV hVV' _ using fun u : c₁.1.1.1 ↦ exists_chart g hg c₁ ⊤ u u.2 trivial
  let c (u : c₁.1.1.1) : f.KaehlerChart := ⟨(V' u, c₁.1.2), hV' u⟩
  refine existsUnique_of_exists_of_unique ?_ fun y₁ y₂ h₁ h₂ ↦ eq_of_locally c₁ _ _ fun u hu' ↦
    ⟨V ⟨u, hu'⟩, hV _, hu _, ?_⟩
  swap
  · rw [h₁ (shrink c₁ (V ⟨u, hu'⟩) (hV _)) _ _ (c ⟨u, hu'⟩) (hVV' _) le_rfl,
      h₂ (shrink c₁ (V ⟨u, hu'⟩) (hV _)) _ _ (c ⟨u, hu'⟩) (hVV' _) le_rfl]
  choose b hb hub using fun u ↦ c₁.1.1.2.exists_basicOpen_le (V := (V u).1) ⟨u, hu u⟩ u.2
  have hspan : Ideal.span (Set.range b) = ⊤ := by
    rw [← c₁.1.1.2.self_le_iSup_basicOpen_iff]
    exact fun u hu ↦ TopologicalSpace.Opens.mem_iSup.2 ⟨⟨b ⟨u, hu⟩, ⟨u, hu⟩, rfl⟩, hub ⟨u, hu⟩⟩
  obtain ⟨t, ht, htop⟩ := (Ideal.span_eq_top_iff_finite _).1 hspan
  choose v hv using fun i : t ↦ ht i.2
  have htop' : Ideal.span (Set.range fun i : t ↦ b (v i)) = ⊤ := by
    rw [← htop]
    congr 1
    ext a
    simp [hv]
  obtain ⟨x, hx⟩ := exists_glue_res c₁ (fun i ↦ b (v i)) htop' (fun i ↦ chartMap g hg (c (v i))
    (shrink c₁ (basic c₁ (b (v i))) (U'.basicOpen_le _)) ((hb (v i)).trans (hVV' (v i))) le_rfl
      (ω (c (v i)))) fun i j ↦ by
        rw [kaehlerRestrict_chartMap, kaehlerRestrict_chartMap]
        exact chartMap_eq_chartMap hω g hg _ _ _ _ _ _ _
  refine ⟨x, fun c₂ hV₂ hW₂ c₃ h₁ h₂ ↦ eq_of_locally _ _ _ fun u hu ↦ ?_⟩
  obtain ⟨⟨_, i, rfl⟩, hui⟩ := TopologicalSpace.Opens.mem_iSup.1
    (c₁.1.1.2.self_le_iSup_basicOpen_iff.2 htop' (hV₂ hu))
  obtain ⟨V₃, hV₃, hu₃, hle⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1 U'.isBasis_affineOpens
    (show u ∈ c₂.1.1.1 ⊓ U'.basicOpen (b (v i)) from ⟨hu, hui⟩)
  refine ⟨⟨V₃, hV₃⟩, hle.trans inf_le_left, hu₃, ?_⟩
  rw [restrict_restrict, ← restrict_restrict c₁ (shrink c₁ (basic c₁ (b (v i))) (U'.basicOpen_le _))
    (shrink c₂ ⟨V₃, hV₃⟩ (hle.trans inf_le_left)) (U'.basicOpen_le _) le_rfl
    (hle.trans inf_le_right)
    hW₂ x, hx, kaehlerRestrict_chartMap, kaehlerRestrict_chartMap]
  exact chartMap_eq_chartMap hω g hg _ _ _ _ _ _ _

/-- Restriction to the same chart is the identity. -/
theorem kaehlerRestrict_self (c : f.KaehlerChart) (x : f.kaehlerAt c) :
    f.kaehlerRestrict c c le_rfl le_rfl x = x :=
  eq_of_locally c _ _ fun _ hu ↦ ⟨c.1.1, le_rfl, hu, restrict_restrict _ _ _ _ _ _ _ x⟩

/-- Two compatible families of differentials are equal if both are, on small charts, the pullback of
the same family. -/
theorem relativeDifferentials_ext (g : U' ⟶ U) (hg : g ≫ f = f')
    {ω : ∀ c : f.KaehlerChart, f.kaehlerAtTop c}
    (hω : ω ∈ f.relativeDifferentials) {ω₁ ω₂ : f'.relativeDifferentials}
    (h₁ : ∀ c c' hV hW, ω₁.1 c' = chartMap g hg c c' hV hW (ω c))
    (h₂ : ∀ c c' hV hW, ω₂.1 c' = chartMap g hg c c' hV hW (ω c)) : ω₁ = ω₂ := by
  refine Subtype.ext (funext fun c' ↦ (existsUnique_pullback hω g hg c').unique ?_ ?_)
  · exact fun c₂ hV hW c hV' hW' ↦ (ω₁.2 c' c₂ hV hW).symm.trans (h₁ c c₂ hV' hW')
  · exact fun c₂ hV hW c hV' hW' ↦ (ω₂.2 c' c₂ hV hW).symm.trans (h₂ c c₂ hV' hW')

/-- **Relative differentials can be pulled back.** -/
theorem exists_pullback (g : U' ⟶ U) (hg : g ≫ f = f') (ω : f.relativeDifferentials) :
    ∃ ω' : f'.relativeDifferentials, ∀ c c' hV hW,
      ω'.1 c' = f.kaehlerChartMap g f' hg c c' hV hW (ω.1 c) := by
  choose y hy using fun c' ↦ (existsUnique_pullback ω.2 g hg c').exists
  refine ⟨⟨y, fun c₁ c₂ hV hW ↦ (existsUnique_pullback ω.2 g hg c₂).unique (hy c₂)
    fun c₃ hV' hW' c h₁ h₂ ↦ ?_⟩, fun c c' hV hW ↦ ?_⟩
  · exact (restrict_restrict _ _ _ _ _ _ _ _).trans (hy c₁ c₃ _ _ c h₁ h₂)
  · exact (kaehlerRestrict_self c' (y c')).symm.trans (hy c' c' le_rfl le_rfl c hV hW)

end ComplementaryLemmas.SynEtDifferentials
