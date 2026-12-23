import Canon.Lemmas.Braid.ConfLoop.CarrierHolonomy
import Canon.Lemmas.Braid.ConfLoop.HolonomyClose
import Canon.Lemmas.Braid.ConfLoop.Visible
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Families of finite point sets of the plane and their braids along paths

Over a set `U` of parameters let every `w` carry a set `E w` of `m + 1` points of the plane that
is locally the range of continuous sections with distinct values.  Over a path in `U` the points
move as strands; reading the imaginary part as the radius and the real part as the height, the
strands have a holonomy, the braid of the family along the path.

## Main definitions

* `Braid.IsPointFamily m E U`: a family of `m + 1`-point sets over `U`.
* `Braid.IsLiftOn E γ s e`: the strands `e` follow the family along `γ` over `s`.
* `Braid.PathBraid E γ α β g`: the braid `g` is that of the family along `γ` from `α` to `β`.

## Main results

* `Braid.IsPointFamily.exists_lift`: strands exist over simply connected spaces of parameters.
* `Braid.IsPointFamily.exists_pathBraid`, `Braid.PathBraid.unique`: the braid along a path
  exists and does not depend on the numbering of the strands.
* `Braid.PathBraid.isConj_of_family`: the braids along the loops of a homotopy are conjugate.
-/

open Set Filter Topology Function

namespace Braid

variable {m : ℕ} {E : ℂ → Set ℂ} {U : Set ℂ}

/-- Over every point of `U` the set `E w` consists of `m + 1` points, which depend continuously
on `w`: near every point it is the range of continuous sections with distinct values. -/
def IsPointFamily (m : ℕ) (E : ℂ → Set ℂ) (U : Set ℂ) : Prop :=
  ∀ w ∈ U, ∃ N ∈ 𝓝 w, ∃ e : Fin (m + 1) → ℂ → ℂ, (∀ a, ContinuousOn (e a) (N ∩ U)) ∧
    ∀ x ∈ N ∩ U, Injective (e · x) ∧ range (e · x) = E x

/-- The strands `e` follow the family `E` along `γ` over the parameters `s`: they are continuous,
stay apart, and their values at `t` make up `E (γ t)`. -/
structure IsLiftOn {X : Type*} [TopologicalSpace X] (E : ℂ → Set ℂ) (γ : X → ℂ) (s : Set X)
    (e : Fin (m + 1) → X → ℂ) : Prop where
  /-- The strands are continuous. -/
  continuousOn : ∀ a, ContinuousOn (e a) s
  /-- The strands stay apart. -/
  injective : ∀ t ∈ s, Injective (e · t)
  /-- The strands make up the point sets. -/
  range_eq : ∀ t ∈ s, range (e · t) = E (γ t)

/-- Two systems of continuous strands with distinct values that make up the same sets over a
preconnected space differ by one renumbering. -/
theorem exists_perm_of_range_eq {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) {n : ℕ} {e e' : Fin n → X → ℂ} (he : ∀ a, ContinuousOn (e a) s)
    (he' : ∀ a, ContinuousOn (e' a) s) (hi : ∀ t ∈ s, Injective (e · t))
    (hi' : ∀ t ∈ s, Injective (e' · t)) (hr : ∀ t ∈ s, range (e' · t) = range (e · t)) :
    ∃ τ : Equiv.Perm (Fin n), ∀ t ∈ s, ∀ a, e' a t = e (τ a) t := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · exact ⟨1, fun t ht => ht.elim⟩
  have hex : ∀ a t, ∃ b, t ∈ s → e' a t = e b t := fun a t => by
    by_cases ht : t ∈ s
    · obtain ⟨b, hb⟩ := (hr t ht ▸ mem_range_self a : e' a t ∈ range (e · t))
      exact ⟨b, fun _ => hb.symm⟩
    · exact ⟨a, fun h => absurd h ht⟩
  choose g hg using hex
  have hconst : ∀ a, ∀ t ∈ s, g a t = g a t₀ := fun a t ht => by
    refine hs.constant (f := g a) (fun t₁ ht₁ => ?_) ht ht₀
    refine (continuousWithinAt_const (b := g a t₁)).congr_of_eventuallyEq ?_ rfl
    have hne : ∀ b, b ≠ g a t₁ → ∀ᶠ t in 𝓝[s] t₁, e' a t ≠ e b t := fun b hb => by
      have h0 : e' a t₁ - e b t₁ ≠ 0 := sub_ne_zero.2 fun h =>
        hb (hi t₁ ht₁ (h.symm.trans (hg a t₁ ht₁)))
      filter_upwards [((he' a t₁ ht₁).sub (he b t₁ ht₁)).eventually (isOpen_ne.mem_nhds h0)]
        with t ht
      exact sub_ne_zero.1 ht
    filter_upwards [eventually_all.2 fun b => eventually_all.2 (hne b), self_mem_nhdsWithin]
      with t ht hts
    by_contra h
    exact ht _ h (hg a t hts)
  have hinj : Injective fun a => g a t₀ := fun a b hab => by
    refine hi' t₀ ht₀ ?_
    show e' a t₀ = e' b t₀
    rw [hg a t₀ ht₀, hg b t₀ ht₀]
    exact congrArg (fun c => e c t₀) hab
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj), fun t ht a => ?_⟩
  rw [hg a t ht, hconst a t ht]
  rfl

/-! ### Strands over simply connected spaces -/

/-- The space of the points of a family lies over the parameters as a covering. -/
theorem IsPointFamily.isCoveringMap (hE : IsPointFamily m E U) :
    IsCoveringMap fun p : {p : ℂ × ℂ // p.1 ∈ U ∧ p.2 ∈ E p.1} => (⟨p.1.1, p.2.1⟩ : U) := by
  intro x
  obtain ⟨N, hN, e, he, hee⟩ := hE x.1 x.2
  obtain ⟨N', hN'N, hN'o, hxN'⟩ := mem_nhds_iff.1 hN
  set q := fun p : {p : ℂ × ℂ // p.1 ∈ U ∧ p.2 ∈ E p.1} => (⟨p.1.1, p.2.1⟩ : U) with hq
  have hqc : Continuous q :=
    (continuous_fst.comp continuous_subtype_val).subtype_mk _
  set O : Set U := Subtype.val ⁻¹' N' with hO
  have hOo : IsOpen O := hN'o.preimage continuous_subtype_val
  have hmem : ∀ p : q ⁻¹' O, p.1.1.1 ∈ N ∩ U := fun p => ⟨hN'N p.2, p.1.2.1⟩
  have hsec : ∀ p : q ⁻¹' O, ∃ a, e a p.1.1.1 = p.1.1.2 := fun p => by
    have h := p.1.2.2
    rw [← (hee _ (hmem p)).2] at h
    exact h
  choose a ha using hsec
  have hec : ∀ b, Continuous fun p : q ⁻¹' O => e b p.1.1.1 := fun b =>
    (he b).comp_continuous (continuous_fst.comp (continuous_subtype_val.comp
      continuous_subtype_val)) hmem
  have hac : Continuous a := continuous_discrete_rng.2 fun b => by
    have h : a ⁻¹' {b} = ⋂ c ∈ {c | c ≠ b}, {p : q ⁻¹' O | e c p.1.1.1 ≠ p.1.1.2} := by
      ext p
      simp only [mem_preimage, mem_singleton_iff, mem_iInter, mem_ofPred_eq]
      refine ⟨fun h c hc hcp => hc ?_, fun h => ?_⟩
      · rw [← h]
        exact (hee _ (hmem p)).1 (hcp.trans (ha p).symm)
      · by_contra hne
        exact h _ hne (ha p)
    rw [h]
    exact (toFinite _).isOpen_biInter fun c _ =>
      isOpen_ne_fun (hec c) (continuous_snd.comp (continuous_subtype_val.comp
        continuous_subtype_val))
  have hinv : ∀ y : O × Fin (m + 1), e y.2 y.1.1.1 ∈ E y.1.1.1 := fun y => by
    rw [← (hee _ ⟨hN'N y.1.2, y.1.1.2⟩).2]
    exact mem_range_self _
  have hH : IsEvenlyCovered q x (Fin (m + 1)) := by
    refine ⟨inferInstance, O, hxN', hOo, hOo.preimage hqc,
      { toFun := fun p => (⟨q p.1, p.2⟩, a p)
        invFun := fun y => ⟨⟨(y.1.1.1, e y.2 y.1.1.1), y.1.1.2, hinv y⟩, y.1.2⟩
        left_inv := fun p => Subtype.ext (Subtype.ext (Prod.ext rfl (ha p)))
        right_inv := fun y => Prod.ext rfl ?_
        continuous_toFun := ((hqc.comp continuous_subtype_val).subtype_mk _).prodMk hac
        continuous_invFun := ?_ }, fun p => rfl⟩
    · exact (hee _ ⟨hN'N y.1.2, y.1.1.2⟩).1 (ha _)
    · refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _) _
      · exact continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)
      · refine continuous_prod_of_discrete_right.2 fun b => ?_
        exact (he b).comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
          fun y => ⟨hN'N y.2, y.1.2⟩
  exact hH.to_isEvenlyCovered_preimage

/-- Over a simply connected space of parameters a family of point sets consists of strands. -/
theorem IsPointFamily.exists_lift {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (hE : IsPointFamily m E U) {γ : X → ℂ} (hγ : Continuous γ)
    (hU : ∀ t, γ t ∈ U) : ∃ e : Fin (m + 1) → X → ℂ, IsLiftOn E γ univ e := by
  obtain ⟨t₀⟩ : Nonempty X := inferInstance
  obtain ⟨N, hN, e₀, -, he₀⟩ := hE (γ t₀) (hU t₀)
  have h₀ : γ t₀ ∈ N ∩ U := ⟨mem_of_mem_nhds hN, hU t₀⟩
  have hmem : ∀ a, e₀ a (γ t₀) ∈ E (γ t₀) := fun a => by
    rw [← (he₀ _ h₀).2]
    exact mem_range_self a
  have hlift := fun a => (hE.isCoveringMap.existsUnique_continuousMap_lifts
    ⟨fun t => (⟨γ t, hU t⟩ : U), hγ.subtype_mk _⟩ t₀
    (e₀ := ⟨(γ t₀, e₀ a (γ t₀)), hU t₀, hmem a⟩) rfl).exists
  choose F hF₀ hF using hlift
  have hfst : ∀ a t, (F a t).1.1 = γ t := fun a t => congrArg Subtype.val (congrFun (hF a) t)
  have hinj : ∀ t, Injective fun a => (F a t).1.2 := fun t a b hab => by
    have h1 : F a t = F b t := Subtype.ext (Prod.ext ((hfst a t).trans (hfst b t).symm) hab)
    have h2 := hE.isCoveringMap.eq_of_comp_eq (F a).continuous (F b).continuous
      ((hF a).trans (hF b).symm) t h1
    have h3 := congrArg (fun p => p.1.2) (congrFun h2 t₀)
    simp only [hF₀] at h3
    exact (he₀ _ h₀).1 h3
  refine ⟨fun a t => (F a t).1.2, fun a => ((continuous_snd.comp continuous_subtype_val).comp
    (F a).continuous).continuousOn, fun t _ => hinj t, fun t _ => ?_⟩
  obtain ⟨N', hN', e', -, he'⟩ := hE (γ t) (hU t)
  have hE' := (he' _ ⟨mem_of_mem_nhds hN', hU t⟩).2
  refine eq_of_subset_of_ncard_le ?_ ?_ (hE' ▸ finite_range _)
  · rintro _ ⟨a, rfl⟩
    have h := (F a t).2.2
    rwa [hfst] at h
  · rw [← hE', ncard_range_of_injective (hinj t),
      ncard_range_of_injective (he' _ ⟨mem_of_mem_nhds hN', hU t⟩).1]

/-! ### The braid along a path -/

/-- The braid `g` is that of the family `E` along the path `γ` from `α` to `β`: some strands
follow the family along the path, and `g` is their holonomy, the imaginary part being the radius
and the real part the height. -/
def PathBraid (E : ℂ → Set ℂ) (γ : ℝ → ℂ) (α β : ℝ) (g : BraidGroup (m + 1)) : Prop :=
  ∃ e : Fin (m + 1) → ℝ → ℂ, IsLiftOn E γ (Icc α β) e ∧
    Holonomy (fun a t => (e a t).im) (fun a t => (e a t).re) α β g

/-- Strands with distinct values differ in a coordinate. -/
theorem IsLiftOn.ne_or_ne {X : Type*} [TopologicalSpace X] {γ : X → ℂ} {s : Set X}
    {e : Fin (m + 1) → X → ℂ} (h : IsLiftOn E γ s e) {t : X} (ht : t ∈ s) {a b : Fin (m + 1)}
    (hab : a ≠ b) : (e a t).im ≠ (e b t).im ∨ (e a t).re ≠ (e b t).re := by
  by_contra hc
  push Not at hc
  exact hab (h.injective t ht (Complex.ext hc.2 hc.1))

/-- Strands over an interval have a holonomy. -/
theorem IsLiftOn.exists_holonomy {γ : ℝ → ℂ} {α β : ℝ} (hαβ : α ≤ β)
    {e : Fin (m + 1) → ℝ → ℂ} (h : IsLiftOn E γ (Icc α β) e) :
    ∃ g, Holonomy (fun a t => (e a t).im) (fun a t => (e a t).re) α β g := by
  rcases hαβ.eq_or_lt with rfl | hlt
  · refine ⟨_, Holonomy.piece le_rfl fun t ht t' ht' a b hab => ?_⟩
    obtain rfl : t = α := le_antisymm ht.2 ht.1
    obtain rfl : t' = t := le_antisymm ht'.2 ht'.1
    rcases h.ne_or_ne ht hab with h1 | h1
    · exact Or.inl (mul_self_pos.2 (sub_ne_zero.2 h1))
    · exact Or.inr (mul_self_pos.2 (sub_ne_zero.2 h1))
  · have hπ := Real.pi_pos
    set φ : ℝ → ℝ := fun θ => α + (β - α) / (2 * Real.pi) * θ with hφ
    have hc : 0 < (β - α) / (2 * Real.pi) := div_pos (sub_pos.2 hlt) (by positivity)
    have hφc : Continuous φ := by fun_prop
    have hφ2 : φ (2 * Real.pi) = β := by
      simp only [hφ]
      field_simp
      ring
    have hmaps : MapsTo φ (Icc 0 (2 * Real.pi)) (Icc α β) := fun θ hθ =>
      ⟨le_add_of_nonneg_right (mul_nonneg hc.le hθ.1), hφ2 ▸ by
        simp only [hφ]
        linarith [mul_le_mul_of_nonneg_left hθ.2 hc.le]⟩
    obtain ⟨g, hg⟩ := exists_holonomy_of_continuousOn (r := fun a θ => (e a (φ θ)).im)
      (z := fun a θ => (e a (φ θ)).re)
      (fun a => Complex.continuous_im.comp_continuousOn
        ((h.continuousOn a).comp hφc.continuousOn hmaps))
      (fun a => Complex.continuous_re.comp_continuousOn
        ((h.continuousOn a).comp hφc.continuousOn hmaps))
      fun θ hθ a b hab => h.ne_or_ne (hmaps hθ) hab
    set ψ : ℝ → ℝ := fun t => (t - α) / ((β - α) / (2 * Real.pi)) with hψ
    have hψm : Monotone ψ := fun x y hxy =>
      (div_le_div_iff_of_pos_right hc).2 (by linarith)
    have hψ1 : ψ β = 2 * Real.pi := by
      have hne : β - α ≠ 0 := (sub_pos.2 hlt).ne'
      simp only [hψ]
      field_simp
    have hφψ : ∀ t, φ (ψ t) = t := fun t => by
      simp only [hφ, hψ]
      rw [mul_div_cancel₀ _ hc.ne']
      ring
    refine ⟨g, (hg.comp_monotone (φ := ψ) (by fun_prop) hψm hαβ (by simp [hψ]) hψ1).congr
      (fun a t _ => by rw [hφψ]) (fun a t _ => by rw [hφψ])⟩

/-- The braid along a path in the family exists. -/
theorem IsPointFamily.exists_pathBraid (hE : IsPointFamily m E U) {γ : ℝ → ℂ} {α β : ℝ}
    (hαβ : α ≤ β) (hγ : ContinuousOn γ (Icc α β)) (hU : MapsTo γ (Icc α β) U) :
    ∃ g : BraidGroup (m + 1), PathBraid E γ α β g := by
  obtain ⟨e, he⟩ := hE.exists_lift (γ := fun t => γ (projIcc α β hαβ t))
    (hγ.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun t =>
      Subtype.coe_prop _)
    fun t => hU (projIcc α β hαβ t).2
  have he' : IsLiftOn E γ (Icc α β) e :=
    ⟨fun a => (he.continuousOn a).mono (subset_univ _), fun t _ => he.injective t trivial,
      fun t ht => by simpa [projIcc_of_mem hαβ ht] using he.range_eq t trivial⟩
  obtain ⟨g, hg⟩ := he'.exists_holonomy hαβ
  exact ⟨g, e, he', hg⟩

namespace PathBraid

variable {γ γ' : ℝ → ℂ} {α β : ℝ} {g g' : BraidGroup (m + 1)}

/-- The braid along a path is determined by the family and the path. -/
theorem unique (h : PathBraid E γ α β g) (h' : PathBraid E γ α β g') : g = g' := by
  obtain ⟨e, he, hg⟩ := h
  obtain ⟨e', he', hg'⟩ := h'
  obtain ⟨τ, hτ⟩ := exists_perm_of_range_eq isPreconnected_Icc he.continuousOn he'.continuousOn
    he.injective he'.injective fun t ht => (he'.range_eq t ht).trans (he.range_eq t ht).symm
  exact ((hg.relabel τ).congr (fun a t ht => by rw [hτ t ht a])
    (fun a t ht => by rw [hτ t ht a])).unique hg'

/-- The braid along a path only depends on the path between its ends. -/
theorem congr (h : PathBraid E γ α β g) (heq : EqOn γ' γ (Icc α β)) :
    PathBraid E γ' α β g := by
  obtain ⟨e, he, hg⟩ := h
  exact ⟨e, ⟨he.continuousOn, he.injective, fun t ht => by rw [heq ht]; exact he.range_eq t ht⟩,
    hg⟩

/-- A monotone change of the parameter keeps the braid. -/
theorem comp_monotone (h : PathBraid E γ α β g) {φ : ℝ → ℝ} (hc : Continuous φ)
    (hm : Monotone φ) {α' β' : ℝ} (hle : α' ≤ β') (h0 : φ α' = α) (h1 : φ β' = β) :
    PathBraid E (γ ∘ φ) α' β' g := by
  obtain ⟨e, he, hg⟩ := h
  have hmaps : MapsTo φ (Icc α' β') (Icc α β) := fun t ht => ⟨h0 ▸ hm ht.1, h1 ▸ hm ht.2⟩
  exact ⟨fun a t => e a (φ t), ⟨fun a => (he.continuousOn a).comp hc.continuousOn hmaps,
    fun t ht => he.injective _ (hmaps ht), fun t ht => he.range_eq _ (hmaps ht)⟩,
    hg.comp_monotone hc hm hle h0 h1⟩

/-- Running through a path backwards inverts the braid. -/
theorem comp_antitone (h : PathBraid E γ α β g) {φ : ℝ → ℝ} (hc : Continuous φ)
    (hm : Antitone φ) {α' β' : ℝ} (hle : α' ≤ β') (h0 : φ α' = β) (h1 : φ β' = α) :
    PathBraid E (γ ∘ φ) α' β' g⁻¹ := by
  obtain ⟨e, he, hg⟩ := h
  have hmaps : MapsTo φ (Icc α' β') (Icc α β) := fun t ht => ⟨h1 ▸ hm ht.2, h0 ▸ hm ht.1⟩
  exact ⟨fun a t => e a (φ t), ⟨fun a => (he.continuousOn a).comp hc.continuousOn hmaps,
    fun t ht => he.injective _ (hmaps ht), fun t ht => he.range_eq _ (hmaps ht)⟩,
    hg.comp_antitone hc.continuousOn (hm.antitoneOn _) hle h0 h1⟩

/-- The braid along a constant path is trivial. -/
theorem eq_one_of_const {c : ℂ} (h : PathBraid E (fun _ => c) α β g) : g = 1 := by
  obtain ⟨e, he, hg⟩ := h
  have hle := hg.le
  have hα : α ∈ Icc α β := ⟨le_rfl, hle⟩
  obtain ⟨τ, hτ⟩ := exists_perm_of_range_eq isPreconnected_Icc
    (fun a => (continuousOn_const (c := e a α))) he.continuousOn (fun _ _ => he.injective α hα)
    he.injective fun t ht => (he.range_eq t ht).trans (he.range_eq α hα).symm
  have hc : ∀ a, ∀ t ∈ Icc α β, e a t = e a α := fun a t ht =>
    (hτ t ht a).trans (hτ α hα a).symm
  have hp : PatternOn (fun a t => (e a t).im) (fun a t => (e a t).re) α β :=
    fun t ht t' ht' a b hab => by
      simp only [hc a t ht, hc b t ht, hc a t' ht', hc b t' ht']
      rcases he.ne_or_ne hα hab with h1 | h1
      · exact Or.inl (mul_self_pos.2 (sub_ne_zero.2 h1))
      · exact Or.inr (mul_self_pos.2 (sub_ne_zero.2 h1))
  rw [hg.eq_transportAt hp]
  simp only [transportAt, hc _ β ⟨hle, le_rfl⟩, transport_self]

/-- **The braids along the loops of a homotopy are conjugate.** -/
theorem isConj_of_family (hE : IsPointFamily m E U) {H : ℝ → ℝ → ℂ}
    (hH : Continuous fun p : ℝ × ℝ => H p.1 p.2)
    (hU : ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc 0 (2 * Real.pi), H u θ ∈ U)
    (hper : ∀ u ∈ Icc (0 : ℝ) 1, H u (2 * Real.pi) = H u 0)
    (h : PathBraid E (H 0) 0 (2 * Real.pi) g) (h' : PathBraid E (H 1) 0 (2 * Real.pi) g') :
    IsConj g g' := by
  have h2π : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  set k : ℝ → ℝ := fun u => projIcc (0 : ℝ) 1 zero_le_one u with hk
  set l : ℝ → ℝ := fun θ => projIcc 0 (2 * Real.pi) h2π θ with hl
  have hkc : Continuous k := continuous_subtype_val.comp continuous_projIcc
  have hlc : Continuous l := continuous_subtype_val.comp continuous_projIcc
  have hkm : ∀ u, k u ∈ Icc (0 : ℝ) 1 := fun u => Subtype.coe_prop _
  have hlm : ∀ θ, l θ ∈ Icc 0 (2 * Real.pi) := fun θ => Subtype.coe_prop _
  have hlid : ∀ θ ∈ Icc 0 (2 * Real.pi), l θ = θ := fun θ hθ => by simp [hl, projIcc_of_mem, hθ]
  obtain ⟨e, he⟩ := hE.exists_lift (γ := fun p : ℝ × ℝ => H (k p.1) (l p.2))
    (hH.comp ((hkc.comp continuous_fst).prodMk (hlc.comp continuous_snd)))
    fun p => hU _ (hkm _) _ (hlm _)
  have hec : ∀ a, Continuous (e a) := fun a => continuousOn_univ.1 (he.continuousOn a)
  have h0 : (0 : ℝ) ∈ Icc 0 (2 * Real.pi) := ⟨le_rfl, h2π⟩
  have h2 : 2 * Real.pi ∈ Icc 0 (2 * Real.pi) := ⟨h2π, le_rfl⟩
  obtain ⟨τ, hτ⟩ := exists_perm_of_range_eq (isPreconnected_univ (α := ℝ))
    (fun a => ((hec a).comp (Continuous.prodMk_left 0)).continuousOn)
    (fun a => ((hec a).comp (Continuous.prodMk_left (2 * Real.pi))).continuousOn)
    (fun u _ => he.injective (u, 0) trivial) (fun u _ => he.injective (u, 2 * Real.pi) trivial)
    fun u _ => by
      have e2 := he.range_eq (u, 2 * Real.pi) trivial
      have e0 := he.range_eq (u, 0) trivial
      simp only [hlid _ h2, hper _ (hkm u)] at e2
      simp only [hlid _ h0] at e0
      exact e2.trans e0.symm
  have hrow : ∀ u ∈ Icc (0 : ℝ) 1,
      IsLiftOn E (H u) (Icc 0 (2 * Real.pi)) fun a θ => e a (u, θ) := fun u hu =>
    ⟨fun a => ((hec a).comp (Continuous.prodMk_right u)).continuousOn,
      fun θ _ => he.injective (u, θ) trivial, fun θ hθ => by
        simpa [hlid θ hθ, hk, projIcc_of_mem, hu] using he.range_eq (u, θ) trivial⟩
  have hu0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hu1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨c, hc⟩ := (hrow 0 hu0).exists_holonomy h2π
  obtain ⟨c', hc'⟩ := (hrow 1 hu1).exists_holonomy h2π
  rw [h.unique ⟨_, hrow 0 hu0, hc⟩, h'.unique ⟨_, hrow 1 hu1, hc'⟩]
  exact Holonomy.isConj_of_family (R := fun u a θ => (e a (u, θ)).im)
    (Z := fun u a θ => (e a (u, θ)).re) (π := τ)
    (fun a => Complex.continuous_im.comp (hec a)) (fun a => Complex.continuous_re.comp (hec a))
    (fun u _ θ _ a b hab => he.ne_or_ne (trivial : (u, θ) ∈ univ) hab)
    (fun u _ a => congrArg Complex.im (hτ u trivial a))
    (fun u _ a => congrArg Complex.re (hτ u trivial a)) hc hc'

end PathBraid

/-- The braid along a path is the product of the braids along its two parts. -/
theorem IsPointFamily.pathBraid_trans (hE : IsPointFamily m E U) {γ : ℝ → ℂ} {α β δ : ℝ}
    (hαβ : α ≤ β) (hβδ : β ≤ δ) (hγ : ContinuousOn γ (Icc α δ)) (hU : MapsTo γ (Icc α δ) U)
    {g g' : BraidGroup (m + 1)} (h : PathBraid E γ α β g) (h' : PathBraid E γ β δ g') :
    PathBraid E γ α δ (g * g') := by
  obtain ⟨G, e, he, hG⟩ := hE.exists_pathBraid (hαβ.trans hβδ) hγ hU
  obtain ⟨g₁, g₂, h₁, h₂, rfl⟩ := hG.split ⟨hαβ, hβδ⟩
  have hres : ∀ {a b : ℝ}, α ≤ a → b ≤ δ → IsLiftOn E γ (Icc a b) e := fun ha hb =>
    ⟨fun c => (he.continuousOn c).mono (Icc_subset_Icc ha hb),
      fun t ht => he.injective t (Icc_subset_Icc ha hb ht),
      fun t ht => he.range_eq t (Icc_subset_Icc ha hb ht)⟩
  rw [h.unique ⟨e, hres le_rfl hβδ, h₁⟩, h'.unique ⟨e, hres hαβ le_rfl, h₂⟩]
  exact ⟨e, he, h₁.trans h₂⟩

end Braid
