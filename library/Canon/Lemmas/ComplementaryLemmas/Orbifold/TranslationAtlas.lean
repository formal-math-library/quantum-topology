import Canon.Geometry.Orbifold.Basic
import Mathlib.Topology.Covering.AddCircle

/-!
# The translation structure on a quotient of the line

Let `q : ℝ → X` be a local homeomorphism onto a Hausdorff space whose fibres are carried to fibres
by every translation, such as the identity of `ℝ` or the projection of `ℝ` onto a circle.  The
charts of `X` that are `q` followed by a translation near every point form an atlas of the orbifold
`X`, its full translation structure.  The open set of a chart need not be connected, and on its
pieces the translations may differ.
-/

open Set Topology TopologicalSpace Filter

universe u

namespace ComplementaryLemmas.TranslationAtlas

variable {X : Type u} [TopologicalSpace X] {q : ℝ → X}

/-- Every homeomorphism between open sets of the line is in the groupoid of the charts. -/
theorem mem_continuousGroupoid (e : OpenPartialHomeomorph ℝ ℝ) : e ∈ continuousGroupoid ℝ :=
  mem_groupoid_of_pregroupoid.2 ⟨trivial, trivial⟩

/-- The chart of `X` on an open set `V` of the line on which `y ↦ q (t + y)` is one-to-one, with
trivial local group. -/
def pieceChart (hq : IsLocalHomeomorph q) (t : ℝ) (V : Opens ℝ)
    (hV : ∀ y ∈ V, ∀ z ∈ V, q (t + y) = q (t + z) → y = z) :
    OrbifoldChart (continuousGroupoid ℝ) X where
  source := V
  group := ⊥
  finite_group := inferInstance
  group_mem g hg := ⟨OpenPartialHomeomorph.ofSet V V.isOpen, mem_continuousGroupoid _, rfl,
    fun x => by rw [Subgroup.mem_bot.1 hg]; rfl⟩
  interior_fixedPoints g hg hne := absurd (Subgroup.mem_bot.1 hg) hne
  proj y := q (t + y)
  continuous_proj := hq.continuous.comp (continuous_const.add continuous_subtype_val)
  isOpenMap_proj := hq.isOpenMap.comp
    ((Homeomorph.addLeft t).isOpenMap.comp V.isOpen.isOpenMap_subtype_val)
  proj_eq_proj_iff x y := ⟨fun h => ⟨1, Subgroup.one_mem _, Subtype.ext (hV x x.2 y y.2 h)⟩,
    fun ⟨g, hg, h⟩ => by rw [← h, Subgroup.mem_bot.1 hg]; rfl⟩

/-- The translation by `r` as an embedding of a chart with trivial local group. -/
def pieceHom (hq : IsLocalHomeomorph q) {t : ℝ} {V : Opens ℝ}
    (hV : ∀ y ∈ V, ∀ z ∈ V, q (t + y) = q (t + z) → y = z)
    {d : OrbifoldChart (continuousGroupoid ℝ) X} (r : ℝ)
    (h : ∀ y ∈ V, ∃ hy : r + y ∈ d.source, d.proj ⟨r + y, hy⟩ = q (t + y)) :
    (pieceChart hq t V hV).Hom id d where
  toFun y := ⟨r + y, (h y y.2).1⟩
  mem := ⟨(OpenPartialHomeomorph.ofSet V V.isOpen).trans
      (Homeomorph.addLeft r).toOpenPartialHomeomorph, mem_continuousGroupoid _, by
      simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
        preimage_univ, inter_univ]
      rfl, fun _ => rfl⟩
  hom := 1
  map_apply g y := by rw [Subgroup.mem_bot.1 g.2]; rfl
  proj_apply y := (h y y.2).2

/-- Near every point `a` there is an open set on which `q` is one-to-one. -/
theorem exists_injOn (hq : IsLocalHomeomorph q) (a : ℝ) : ∃ U ∈ 𝓝 a, InjOn q U := by
  obtain ⟨e, ha, rfl⟩ := hq a
  exact ⟨e.source, e.open_source.mem_nhds ha, e.injOn⟩

variable (q) in
/-- The chart is `q` followed by a translation near every point. -/
def IsTranslationChart (c : OrbifoldChart (continuousGroupoid ℝ) X) : Prop :=
  ∀ x : c.source, ∃ t : ℝ, ∀ᶠ y : c.source in 𝓝 x, c.proj y = q (t + y)

/-- The full translation structure on the quotient `q : ℝ → X` of the line: all charts of `X` that
are `q` followed by a translation near every point. -/
def translationAtlas [T2Space X] (hq : IsLocalHomeomorph q) (hsurj : Function.Surjective q)
    (hper : ∀ a b t, q a = q b → q (t + a) = q (t + b)) :
    OrbifoldAtlas (continuousGroupoid ℝ) X where
  atlas := {c | IsTranslationChart q c}
  t2Space := inferInstance
  covers x := by
    obtain ⟨a, rfl⟩ := hsurj x
    obtain ⟨U, hU, hinj⟩ := exists_injOn hq a
    obtain ⟨V, hVU, hVo, ha⟩ := mem_nhds_iff.1 hU
    refine ⟨pieceChart hq 0 ⟨V, hVo⟩ fun y hy z hz h => ?_,
      fun x => ⟨0, Eventually.of_forall fun _ => rfl⟩, ⟨a, ha⟩, congrArg q (zero_add a)⟩
    rw [zero_add, zero_add] at h
    exact hinj (hVU hy) (hVU hz) h
  compatible := by
    rintro c hc d hd _ ⟨⟨x, rfl⟩, y, hy⟩
    obtain ⟨t, ht⟩ := hc x
    obtain ⟨s, hs⟩ := hd y
    obtain ⟨U, hU, hinj⟩ := exists_injOn hq (t + x)
    have h0 : q (t + x) = q (s + y) := ht.self_of_nhds.symm.trans (hy.symm.trans hs.self_of_nhds)
    have h1 : ∀ᶠ z : ℝ in 𝓝 (x : ℝ), ∃ hz : 0 + z ∈ c.source, c.proj ⟨0 + z, hz⟩ = q (t + z) := by
      rw [nhds_subtype_eq_comap, eventually_comap] at ht
      filter_upwards [ht, c.source.2.mem_nhds x.2] with z hz hz'
      have h2 : (0 : ℝ) + z = z := zero_add z
      refine ⟨h2.symm ▸ hz', ?_⟩
      rw [← hz ⟨z, hz'⟩ rfl]
      congr 1
      exact Subtype.ext h2
    have h2 : ∀ᶠ z : ℝ in 𝓝 (x : ℝ), ∃ hz : (y - x : ℝ) + z ∈ d.source,
        d.proj ⟨(y - x : ℝ) + z, hz⟩ = q (t + z) := by
      have hcont : Tendsto (fun z : ℝ => (y - x : ℝ) + z) (𝓝 (x : ℝ)) (𝓝 (y : ℝ)) := by
        have h := (continuous_const_add (y - x : ℝ)).tendsto (x : ℝ)
        rwa [sub_add_cancel] at h
      rw [nhds_subtype_eq_comap, eventually_comap] at hs
      filter_upwards [hcont.eventually hs, hcont.eventually (d.source.2.mem_nhds y.2)] with z hz hz'
      refine ⟨hz', (hz ⟨_, hz'⟩ rfl).trans ?_⟩
      have h3 := hper _ _ (z - x) h0
      rw [show z - x + (t + x) = t + z by ring,
        show z - x + (s + y) = s + (y - x + z) by ring] at h3
      exact h3.symm
    have h3 : ∀ᶠ z : ℝ in 𝓝 (x : ℝ), t + z ∈ U :=
      (continuous_const_add t).continuousAt.eventually hU
    obtain ⟨V, hV, hVo, hx⟩ := eventually_nhds_iff.1 (h1.and (h2.and h3))
    have hinjV : ∀ y ∈ V, ∀ z ∈ V, q (t + y) = q (t + z) → y = z := fun y hy z hz h =>
      add_left_cancel (hinj (hV y hy).2.2 (hV z hz).2.2 h)
    exact ⟨pieceChart hq t ⟨V, hVo⟩ hinjV, fun x => ⟨t, Eventually.of_forall fun _ => rfl⟩,
      ⟨⟨x, hx⟩, ht.self_of_nhds.symm⟩, ⟨pieceHom hq hinjV 0 fun z hz => (hV z hz).1⟩,
      ⟨pieceHom hq hinjV (y - x) fun z hz => (hV z hz).2.1⟩⟩

/-- The full translation structure of the line. -/
noncomputable abbrev lineAtlas : OrbifoldAtlas (continuousGroupoid ℝ) ℝ :=
  translationAtlas (Homeomorph.refl ℝ).isLocalHomeomorph Function.surjective_id
    fun _ _ t h => congrArg (t + ·) h

/-- The full translation structure of the circle `ℝ/ℤ`. -/
noncomputable abbrev circleAtlas : OrbifoldAtlas (continuousGroupoid ℝ) (AddCircle (1 : ℝ)) :=
  translationAtlas (AddCircle.isLocalHomeomorph_coe 1) QuotientAddGroup.mk_surjective
    fun a b t h => by rw [AddCircle.coe_add, AddCircle.coe_add, h]

end ComplementaryLemmas.TranslationAtlas
