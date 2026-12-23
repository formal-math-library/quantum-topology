/-
Preserving orientation at a point is having the local degree one there: the proof.
-/
import Canon.Lemmas.LocalDegree.HomotopyToDegree
import Canon.Lemmas.LocalDegree.PuncturedHomotopy
import Canon.Lemmas.LocalDegree.UniqueDegree
import Canon.FurtherNotions.LocalDegree.Statements

/-!
# Orientation-preserving maps have local degree one: the proof

The composite of the inclusion of `W` with the translation `t` is the restriction `s` of `t` to `W`,
so the local degree in `W` is the integer `d` with `g_* = d · s_*`.  The groups are infinite cyclic
and `s_*` is an isomorphism, so there is exactly one such integer, and it is the same for a smaller
neighbourhood.  It is one exactly when `g` can be deformed into the translation near the point: one
direction is homotopy invariance, the other the Hopf degree theorem.
-/

open AlgebraicTopology CategoryTheory Module Set

universe u

namespace ComparisonTheorems.LocalDegree

/-- An open embedding induces an isomorphism of local homology. -/
theorem isIso_localHomologyMap {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y]
    {f : C(X, Y)} (hf : Topology.IsOpenEmbedding f) {p : X} {q : Y} (hp : f p = q)
    (hfp : ∀ y, f y = q → y = p) (n : ℕ) : IsIso (localHomologyMap f p q hfp n) := by
  subst hp
  exact (ConcreteCategory.isIso_iff_bijective _).2
    (homologyAlong.bijective_map_singleton_of_isOpenEmbedding ℤ f hf p isClosed_singleton _ n)

variable {E : Type u} [NormedAddCommGroup E] {g : E → E} {V W : Set E} {x : E} {d e : ℤ}

/-- The restrictions to `W` of `g` and of the translation that carries `x` to `g x`. -/
theorem exists_restrict (hx : x ∈ W) (hg : ContinuousOn g W) (hgx : ∀ y ∈ W, g y = g x → y = x) :
    ∃ f t : C(W, E), (∀ y, f y = g y) ∧ (∀ y : W, t y = y + (g x - x)) ∧
      MapsTo f {⟨x, hx⟩}ᶜ {g x}ᶜ ∧ MapsTo t {⟨x, hx⟩}ᶜ {g x}ᶜ :=
  ⟨⟨W.domRestrict g, hg.domRestrict⟩,
    ⟨fun y => y + (g x - x), continuous_subtype_val.add continuous_const⟩, fun _ => rfl,
    fun _ => rfl, fun y hy h => hy (Subtype.ext (hgx y y.2 h)),
    fun _ hy h => hy (Subtype.ext ((eq_sub_of_add_eq h).trans (sub_sub_cancel _ _)))⟩

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The local degree of `g` at `x` in `W` is the integer `d` for which the restriction of `g` to `W`
acts on the local homology as `d` times the restriction of the translation. -/
theorem hasLocalDegreeOn_iff (hW : IsOpen W) (hx : x ∈ W) (hg : ContinuousOn g W)
    (hgx : ∀ y ∈ W, g y = g x → y = x) {f t : C(W, E)} (hfg : ∀ y, f y = g y)
    (ht : ∀ y : W, t y = y + (g x - x)) (hf : MapsTo f {⟨x, hx⟩}ᶜ {g x}ᶜ)
    (htx : MapsTo t {⟨x, hx⟩}ᶜ {g x}ᶜ) :
    HasLocalDegreeOn g W x d ↔
      relativeHomology.map ℤ f (subset_univ {⟨x, hx⟩}ᶜ) (subset_univ {g x}ᶜ) (mapsTo_univ _ _) hf
          (finrank ℝ E) =
        d • relativeHomology.map ℤ t (subset_univ {⟨x, hx⟩}ᶜ) (subset_univ {g x}ᶜ)
          (mapsTo_univ _ _) htx (finrank ℝ E) := by
  obtain rfl : f = ⟨W.domRestrict g, hg.domRestrict⟩ := ContinuousMap.ext hfg
  obtain rfl : t = (⟨fun y => y + (g x - x), continuous_id.add continuous_const⟩ : C(E, E)).comp
    ⟨Subtype.val, continuous_subtype_val⟩ := ContinuousMap.ext ht
  have key := relativeHomology.map_comp ℤ (⟨Subtype.val, continuous_subtype_val⟩ : C(W, E))
    (⟨fun y => y + (g x - x), continuous_id.add continuous_const⟩ : C(E, E))
    (subset_univ {⟨x, hx⟩}ᶜ) (subset_univ {x}ᶜ) (subset_univ {g x}ᶜ) (mapsTo_univ _ _)
    (fun y hy h => hy (Subtype.ext h : y = ⟨x, hx⟩)) (mapsTo_univ _ _)
    (fun y hy h => hy ((eq_sub_of_add_eq h).trans (sub_sub_cancel _ _))) (finrank ℝ E)
  exact ⟨fun h => h.map_eq.trans (congrArg (d • ·) key.symm), fun h =>
    ⟨hW, hx, hg, hgx, h.trans (congrArg (d • ·) key)⟩⟩

/-- In each neighbourhood there is exactly one local degree. -/
theorem existsUnique_hasLocalDegreeOn (hW : IsOpen W) (hx : x ∈ W) (hg : ContinuousOn g W)
    (hgx : ∀ y ∈ W, g y = g x → y = x) : ∃! d : ℤ, HasLocalDegreeOn g W x d := by
  obtain ⟨f, t, hfg, ht, hf, htx⟩ := exists_restrict hx hg hgx
  simpa only [hasLocalDegreeOn_iff hW hx hg hgx hfg ht hf htx] using
    existsUnique_map_eq_zsmul_map hW ht hf htx

/-- The local degree in a neighbourhood is also the local degree in each smaller one. -/
theorem HasLocalDegreeOn.mono (h : HasLocalDegreeOn g W x d) (hV : IsOpen V) (hx : x ∈ V)
    (hVW : V ⊆ W) : HasLocalDegreeOn g V x d := by
  obtain ⟨f, t, hfg, ht, hf, htx⟩ := exists_restrict h.mem h.continuousOn h.eq_of_apply_eq
  let i : C(V, W) := ⟨inclusion hVW, continuous_inclusion hVW⟩
  have hi : MapsTo i {⟨x, hx⟩}ᶜ {⟨x, h.mem⟩}ᶜ := fun y hy e => hy <| by
    have : (i y : E) = x := congrArg (fun z : W => (z : E)) (mem_singleton_iff.1 e)
    exact Subtype.ext this
  refine (hasLocalDegreeOn_iff hV hx (h.continuousOn.mono hVW)
    (fun y hy => h.eq_of_apply_eq y (hVW hy)) (f := f.comp i) (t := t.comp i) (fun y => hfg (i y))
    (fun y => ht (i y)) (hf.comp hi) (htx.comp hi)).2 ?_
  rw [relativeHomology.map_comp ℤ i f (subset_univ _) (subset_univ _) (subset_univ _)
      (mapsTo_univ _ _) hi (mapsTo_univ _ _) hf,
    relativeHomology.map_comp ℤ i t (subset_univ _) (subset_univ _) (subset_univ _)
      (mapsTo_univ _ _) hi (mapsTo_univ _ _) htx,
    (hasLocalDegreeOn_iff h.isOpen h.mem h.continuousOn h.eq_of_apply_eq hfg ht hf htx).1 h,
    Preadditive.comp_zsmul]

/-- The local degree does not depend on the neighbourhood. -/
theorem HasLocalDegreeOn.eq (h : HasLocalDegreeOn g W x d) (h' : HasLocalDegreeOn g V x e) :
    d = e := by
  have hx : x ∈ W ∩ V := ⟨h.mem, h'.mem⟩
  have hV : IsOpen (W ∩ V) := h.isOpen.inter h'.isOpen
  have h1 := h.mono hV hx inter_subset_left
  exact (existsUnique_hasLocalDegreeOn hV hx h1.continuousOn h1.eq_of_apply_eq).unique h1
    (h'.mono hV hx inter_subset_right)

/-- **Preserving orientation is having the local degree one.**

Route: Homotopy invariance and excision turn a deformation of `g` into the translation into the
equality of their actions on local homology (`map_eq_of_isOrientationPreservingAt`).  Conversely the
boundary map of a ball modulo its centre carries this equality to the homology of the punctured ball
(`homologyMap_sub_eq_of_map_eq`), and the Hopf degree theorem (`homotopic_of_homology_map_eq`) gives
the deformation; in dimension one the components of the punctured line are compared instead. -/
theorem isOrientationPreservingAt_iff_hasLocalDegreeOn_one_proved {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (g : E → E) (x : E) :
    (∀ (W : Set E) (hx : x ∈ W), IsOpen W →
        IsIso (localHomologyMap ⟨Subtype.val, continuous_subtype_val⟩ (⟨x, hx⟩ : W) x
          (fun _ h => Subtype.ext h) (Module.finrank ℝ E))) ∧
      IsIso (localHomologyMap ⟨fun y => y + (g x - x), continuous_id.add continuous_const⟩ x (g x)
        (fun _ h => (eq_sub_of_add_eq h).trans (sub_sub_cancel _ _)) (Module.finrank ℝ E)) ∧
      Nonempty (relativeHomology ℤ (univ : Set E) {g x}ᶜ (subset_univ _) (Module.finrank ℝ E) ≃ₗ[ℤ]
        ℤ) ∧
      (∃ d : ℤ, ∀ W : Set E, IsOpen W → x ∈ W → ContinuousOn g W →
        (∀ y ∈ W, g y = g x → y = x) → ∀ e : ℤ, HasLocalDegreeOn g W x e ↔ e = d) ∧
      (IsOrientationPreservingAt g x ↔ ∃ W : Set E, HasLocalDegreeOn g W x 1) ∧
      (Module.finrank ℝ E = 0 →
        IsOrientationPreservingAt g x ∧ ∃ W : Set E, HasLocalDegreeOn g W x 1) := by
  have h2 : IsOrientationPreservingAt g x ↔ ∃ W : Set E, HasLocalDegreeOn g W x 1 := by
    constructor
    · intro h
      obtain ⟨W, hW, hx, hg, hgx⟩ := exists_isOpen_of_isOrientationPreservingAt h
      obtain ⟨f, t, hfg, ht, hf, htx⟩ := exists_restrict hx hg hgx
      refine ⟨W, (hasLocalDegreeOn_iff hW hx hg hgx hfg ht hf htx).2 ?_⟩
      rw [one_smul]
      exact map_eq_of_isOrientationPreservingAt ℤ hW h hfg ht hf htx _
    · rintro ⟨W, h⟩
      obtain ⟨f, t, hfg, ht, hf, htx⟩ := exists_restrict h.mem h.continuousOn h.eq_of_apply_eq
      have h1 :=
        (hasLocalDegreeOn_iff h.isOpen h.mem h.continuousOn h.eq_of_apply_eq hfg ht hf htx).1 h
      rw [one_smul] at h1
      exact isOrientationPreservingAt_of_map_eq h.isOpen hfg ht hf htx h1
  obtain ⟨μ, hμ⟩ := homologyAlong.exists_bijective_smul_singleton ℤ (g x)
  refine ⟨fun W hx hW => isIso_localHomologyMap hW.isOpenEmbedding_subtypeVal rfl _ _,
    isIso_localHomologyMap (Homeomorph.addRight (g x - x)).isOpenEmbedding (add_sub_cancel _ _) _ _,
    ⟨(LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℤ _ μ) hμ).symm⟩, ?_, h2, fun h0 => ?_⟩
  · by_cases h : ∃ (W : Set E) (d : ℤ), HasLocalDegreeOn g W x d
    · obtain ⟨V, d, hd⟩ := h
      refine ⟨d, fun W hW hx hg hgx e => ⟨fun he => he.eq hd, fun he => ?_⟩⟩
      obtain ⟨e', he', -⟩ := existsUnique_hasLocalDegreeOn hW hx hg hgx
      exact he ▸ he'.eq hd ▸ he'
    · refine ⟨0, fun W hW hx hg hgx e => (h ?_).elim⟩
      exact ⟨W, (existsUnique_hasLocalDegreeOn hW hx hg hgx).exists⟩
  · have := finrank_zero_iff.1 h0
    have h1 := isOrientationPreservingAt_of_subsingleton g x
    exact ⟨h1, h2.1 h1⟩

end ComparisonTheorems.LocalDegree
