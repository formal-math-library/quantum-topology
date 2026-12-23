/-
Families of disjoint spheres with many non-planar parts, and connected sums.
-/
import Canon.Bridge.Proofs.KneserMilnor.Balls
import Canon.Lemmas.Topology.HomeomorphExtend
import Canon.Lemmas.Topology.PushOut
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Sphere families with many parts

A family of spheres has `n` parts when `n` different components of the complement of its open
shells are not planar.  Such parts accumulate under connected sums with manifolds other than the
sphere, which is how sums are bounded by Kneser's finiteness theorem.

* `KneserMilnor.SphereFamily`, `KneserMilnor.HasNonplanarParts X n`.
* `KneserMilnor.hasNonplanarParts_one`: a space other than the sphere has one part.
* `KneserMilnor.HasNonplanarParts.sum`: gluing such a space adds a part.
-/

open Set Metric Topology Function

noncomputable section

namespace KneserMilnor

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- `m` collared spheres whose closed shells `|t| ≤ 1` are pairwise disjoint. -/
structure SphereFamily (X : Type*) [TopologicalSpace X] (m : ℕ) where
  /-- The collars. -/
  chart : Fin m → S2 × ℝ → X
  isOpenEmbedding : ∀ i, IsOpenEmbedding (chart i)
  disjoint : Pairwise fun i j ↦
    Disjoint (chart i '' {p | |p.2| ≤ 1}) (chart j '' {p | |p.2| ≤ 1})

namespace SphereFamily

variable {m : ℕ} (F : SphereFamily X m)

/-- What is left after removing the open shells. -/
def body : Set X :=
  (⋃ i, F.chart i '' {p | |p.2| < 1})ᶜ

/-- The family carried by a homeomorphism. -/
def map (Φ : X ≃ₜ Y) : SphereFamily Y m where
  chart i := Φ ∘ F.chart i
  isOpenEmbedding i := Φ.isOpenEmbedding.comp (F.isOpenEmbedding i)
  disjoint i j hij := by
    simp only [image_comp]
    exact disjoint_image_of_injective Φ.injective (F.disjoint hij)

theorem body_map (Φ : X ≃ₜ Y) : (F.map Φ).body = Φ '' F.body := by
  simp only [body, map, image_comp, ← image_iUnion, image_compl_eq Φ.bijective]

theorem isClosed_body : IsClosed F.body :=
  (isOpen_iUnion fun i ↦ (F.isOpenEmbedding i).isOpenMap _
    (isOpen_lt continuous_snd.abs continuous_const)).isClosed_compl

theorem isCompact_shell (i : Fin m) : IsCompact (F.chart i '' {p | |p.2| ≤ 1}) := by
  have : {p : S2 × ℝ | |p.2| ≤ 1} = univ ×ˢ Icc (-1) 1 := by
    ext p
    simp [abs_le]
  rw [this]
  exact (isCompact_univ.prod isCompact_Icc).image (F.isOpenEmbedding i).continuous

theorem image_open_subset_shell (i : Fin m) :
    F.chart i '' {p | |p.2| < 1} ⊆ F.chart i '' {p | |p.2| ≤ 1} :=
  image_mono fun p (hp : |p.2| < 1) ↦ hp.le

/-- The family has `n` parts: `n` different non-planar components of its body. -/
def HasParts (n : ℕ) : Prop :=
  ∃ C : Fin n → Set X, Injective C ∧
    ∀ k, ¬IsPlanar (C k) ∧ ∃ x ∈ F.body, C k = connectedComponentIn F.body x

theorem HasParts.map {n : ℕ} (h : F.HasParts n) (Φ : X ≃ₜ Y) : (F.map Φ).HasParts n := by
  obtain ⟨C, hC, hCk⟩ := h
  refine ⟨fun k ↦ Φ '' C k, fun a b e ↦ hC (image_injective.2 Φ.injective e),
    fun k ↦ ⟨fun hp ↦ (hCk k).1 ?_, ?_⟩⟩
  · simpa [Φ.preimage_image] using IsPlanar.preimage Φ hp
  · obtain ⟨x, hx, e⟩ := (hCk k).2
    refine ⟨Φ x, F.body_map Φ ▸ mem_image_of_mem _ hx, ?_⟩
    simp only [body_map, e, Φ.image_connectedComponentIn hx]

end SphereFamily

/-- Some nonempty family of spheres has `n` different non-planar parts. -/
def HasNonplanarParts (X : Type*) [TopologicalSpace X] (n : ℕ) : Prop :=
  ∃ (m : ℕ) (F : SphereFamily X (m + 1)), F.HasParts n

/-- A closed preconnected part of the body whose rest is closed is a component. -/
theorem connectedComponentIn_eq_of_closed {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hd : Disjoint A B) (hAc : IsPreconnected A) {x : X} (hx : x ∈ A) :
    connectedComponentIn (A ∪ B) x = A := by
  refine subset_antisymm (fun y hy ↦ ?_)
    (hAc.subset_connectedComponentIn hx subset_union_left)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_connectedComponentIn
      (x := x) (F := A ∪ B)) A B hA hB (connectedComponentIn_subset _ _)
      (by rw [hd.inter_eq, inter_empty]) with h | h
  · exact h hy
  · exact absurd (h (mem_connectedComponentIn (Or.inl hx))) (disjoint_left.1 hd hx)

/-- A compact connected space other than the sphere with a coordinate ball has one part. -/
theorem hasNonplanarParts_one [T2Space X] [CompactSpace X] [PreconnectedSpace X]
    (hX : ¬Nonempty (X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) {i : E3 → X}
    (hi : IsOpenEmbedding i) : HasNonplanarParts X 1 := by
  obtain ⟨c, hc, -, -, hco⟩ := exists_shellChart hi
  let F : SphereFamily X 1 := ⟨fun _ ↦ c, fun _ ↦ hc, fun a b h ↦ absurd (Subsingleton.elim a b) h⟩
  have hbody : F.body = (i '' ball 0 2)ᶜ ∪ i '' closedBall 0 (1 / 2) := by
    simp only [SphereFamily.body, iUnion_const, F, hco]
    ext x
    simp only [mem_compl_iff, mem_union, mem_image, mem_ball_zero_iff, mem_closedBall_zero_iff,
      mem_ofPred_eq]
    constructor
    · intro h
      by_contra! hn
      obtain ⟨⟨y, hy, rfl⟩, hn⟩ := hn
      exact h ⟨y, ⟨not_le.1 fun h' ↦ hn y h' rfl, hy⟩, rfl⟩
    · rintro h ⟨y, hy, rfl⟩
      rcases h with h | ⟨z, hz, e⟩
      · exact h ⟨y, hy.2, rfl⟩
      · rw [hi.injective e] at hz
        exact hy.1.not_ge hz
  obtain ⟨p, hp⟩ := NormedSpace.sphere_nonempty (E := E3) (x := 0) |>.2 (zero_le_two (α := ℝ))
  have hpA : i p ∈ (i '' ball 0 2)ᶜ := fun ⟨y, hy, e⟩ ↦ by
    rw [hi.injective e, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hp] at hy
    exact lt_irrefl _ hy
  refine ⟨0, F, fun _ ↦ (i '' ball 0 2)ᶜ, fun a b _ ↦ Subsingleton.elim a b, fun _ ↦
    ⟨fun h ↦ hX (nonempty_homeomorph_sphere_of_isPlanar hi h), i p, hbody ▸ Or.inl hpA, ?_⟩⟩
  rw [hbody, connectedComponentIn_eq_of_closed (hi.isOpenMap _ isOpen_ball).isClosed_compl
    ((isCompact_closedBall 0 (1 / 2)).image hi.continuous).isClosed ?_ ?_ hpA]
  · exact disjoint_compl_left.mono_right (image_mono (closedBall_subset_ball (by norm_num)))
  · rw [compl_eq_univ_sdiff]
    exact isPreconnected_diff_image_ball hi isPreconnected_univ (subset_univ _)

/-- A closed shell has a thicker shell missing a given closed set that it misses. -/
theorem exists_thicker {c : S2 × ℝ → X} (hc : Continuous c) {C : Set X} (hC : IsClosed C)
    (hd : Disjoint (c '' {p | |p.2| ≤ 1}) C) :
    ∃ ε > 0, ∀ v, ∀ t : ℝ, |t| ≤ 1 + ε → c (v, t) ∉ C := by
  obtain ⟨u, w, -, hw, hu, hIw, huw⟩ := generalized_tube_lemma (s := univ (α := S2))
    isCompact_univ (t := Icc (-1 : ℝ) 1) isCompact_Icc (hC.isOpen_compl.preimage hc)
    fun p hp ↦ disjoint_left.1 hd ⟨p, abs_le.2 hp.2, rfl⟩
  obtain ⟨δ, hδ, hδw⟩ := isCompact_Icc.exists_cthickening_subset_open hw hIw
  refine ⟨δ, hδ, fun v t ht ↦ huw ⟨hu (mem_univ v), hδw ?_⟩⟩
  refine mem_cthickening_of_dist_le t (max (-1) (min 1 t)) δ _
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩ ?_
  rw [Real.dist_eq, abs_le]
  rw [abs_le] at ht
  constructor <;> rcases max_cases (-1 : ℝ) (min 1 t) with h | h <;>
    rcases min_cases (1 : ℝ) t with h' | h' <;> linarith [h.1, h.2, h'.1, h'.2]

/-- An open embedding of the line in an interval which fixes `[-1, 1]`. -/
theorem exists_squeeze {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : ℝ → ℝ, IsOpenEmbedding γ ∧ (∀ t, |t| ≤ 1 → γ t = t) ∧ ∀ t, |γ t| ≤ 1 + ε := by
  let c : ℝ → ℝ := fun t ↦ max (-1) (min 1 t)
  let γ : ℝ → ℝ := fun t ↦ c t + ε / 2 * Real.arctan (t - c t)
  have hmono : StrictMono γ := by
    intro s t hst
    have h1 : c s ≤ c t := max_le_max le_rfl (min_le_min le_rfl hst.le)
    have h2 : s - c s ≤ t - c t := by
      simp only [c]
      rcases max_cases (-1 : ℝ) (min 1 s) with h | h <;>
        rcases min_cases (1 : ℝ) s with h' | h' <;>
        rcases max_cases (-1 : ℝ) (min 1 t) with k | k <;>
        rcases min_cases (1 : ℝ) t with k' | k' <;> linarith [h.1, h.2, h'.1, h'.2, k.1, k.2]
    show c s + _ < c t + _
    rcases h2.lt_or_eq with h | h
    · have := mul_lt_mul_of_pos_left (Real.arctan_strictMono h) (half_pos hε)
      linarith
    · rw [h]
      linarith
  have hcont : Continuous γ := by
    have := Real.continuous_arctan
    fun_prop
  refine ⟨γ, .of_continuous_injective_isOpenMap hcont hmono.injective fun V hV ↦ ?_,
    fun t ht ↦ ?_, fun t ↦ ?_⟩
  · rw [isOpen_iff_mem_nhds]
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.1 hV t ht
    refine Filter.mem_of_superset (Ioo_mem_nhds (hmono (show t - δ / 2 < t by linarith))
      (hmono (show t < t + δ / 2 by linarith))) fun y hy ↦ ?_
    obtain ⟨z, hz, rfl⟩ := intermediate_value_Ioo (by linarith) hcont.continuousOn hy
    refine ⟨z, hδV ?_, rfl⟩
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hz.1, hz.2]
  · rw [abs_le] at ht
    simp [γ, c, min_eq_right ht.2, max_eq_right ht.1]
  · have h1 : |c t| ≤ 1 := abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have h2 : |Real.arctan (t - c t)| ≤ 2 := abs_le.2 ⟨by
      linarith [Real.neg_pi_div_two_lt_arctan (t - c t), Real.pi_le_four], by
      linarith [Real.arctan_lt_pi_div_two (t - c t), Real.pi_le_four]⟩
    calc |γ t| ≤ |c t| + |ε / 2 * Real.arctan (t - c t)| := abs_add_le _ _
      _ ≤ 1 + ε := by
        rw [abs_mul, abs_of_pos (half_pos hε)]
        nlinarith

/-- A homeomorphism of the line, fixed outside an interval, taking one point to another. -/
theorem exists_shift {b t u : ℝ} (ht : -b < t) (htu : t < u) (hu : u < b) :
    ∃ g : ℝ ≃ₜ ℝ, g t = u ∧ ∀ s, s ∉ Icc (-b) b → g s = s := by
  have h1 : 0 < t + b := by linarith
  have h2 : 0 < b - t := by linarith
  let L₁ : ℝ → ℝ := fun s ↦ -b + (u + b) / (t + b) * (s + b)
  let L₂ : ℝ → ℝ := fun s ↦ b + (b - u) / (b - t) * (s - b)
  let g : ℝ → ℝ := fun s ↦ max s (min (L₁ s) (L₂ s))
  have hid : ∀ s, s ∉ Icc (-b) b → g s = s := by
    intro s hs
    refine max_eq_left ?_
    by_cases h : s < -b
    · refine (min_le_left _ _).trans ?_
      have : 1 ≤ (u + b) / (t + b) := (one_le_div h1).2 (by linarith)
      simp only [L₁]
      nlinarith
    · refine (min_le_right _ _).trans ?_
      have hb : b < s := not_le.1 fun h' ↦ hs ⟨not_lt.1 h, h'⟩
      have : (b - u) / (b - t) ≤ 1 := (div_le_one h2).2 (by linarith)
      simp only [L₂]
      nlinarith
  have hmono : StrictMono g := by
    have c₁ : 0 < (u + b) / (t + b) := div_pos (by linarith) h1
    have c₂ : 0 < (b - u) / (b - t) := div_pos (by linarith) h2
    intro x y hxy
    refine max_lt_max hxy (min_lt_min ?_ ?_) <;> simp only [L₁, L₂] <;> nlinarith
  have hsurj : Surjective g := Continuous.surjective (by fun_prop)
    (Filter.tendsto_atTop_mono (fun s ↦ le_max_left _ _) Filter.tendsto_id)
    (Filter.tendsto_id.congr' (Filter.eventually_atBot.2
      ⟨-b - 1, fun s hs ↦ (hid s fun h ↦ by linarith [h.1]).symm⟩))
  refine ⟨(hmono.orderIsoOfSurjective g hsurj).toHomeomorph, ?_, hid⟩
  show g t = u
  have e₁ : L₁ t = u := by simp only [L₁]; field_simp; ring
  have e₂ : L₂ t = u := by simp only [L₂]; field_simp; ring
  simp only [g, e₁, e₂, min_self, max_eq_right htu.le]

/-- The family may be moved off a given coordinate ball. -/
theorem exists_parts_avoiding [T2Space X] [CompactSpace X] {n : ℕ}
    (h : HasNonplanarParts X n) {i : E3 → X} (hi : IsOpenEmbedding i) :
    ∃ (m : ℕ) (F : SphereFamily X (m + 1)), F.HasParts n ∧
      ∀ k, Disjoint (i '' closedBall 0 4) (F.chart k '' {p | |p.2| ≤ 1}) := by
  obtain ⟨m, F, hF⟩ := h
  -- first the centre
  obtain ⟨G, hG, hG0⟩ : ∃ G : SphereFamily X (m + 1), G.HasParts n ∧
      ∀ k, i 0 ∉ G.chart k '' {p | |p.2| ≤ 1} := by
    by_cases h0 : ∃ k, i 0 ∈ F.chart k '' {p | |p.2| ≤ 1}
    swap
    · exact ⟨F, hF, not_exists.1 h0⟩
    obtain ⟨k, ⟨v, t⟩, ht, he⟩ := h0
    obtain ⟨ε, hε, hεC⟩ := exists_thicker (F.isOpenEmbedding k).continuous
      (C := ⋃ l : {l // l ≠ k}, F.chart l.1 '' {p | |p.2| ≤ 1})
      (isClosed_iUnion_of_finite fun l ↦ (F.isCompact_shell l.1).isClosed)
      (disjoint_iUnion_right.2 fun l ↦ F.disjoint l.2.symm)
    have ht' : |t| ≤ 1 := ht
    obtain ⟨g, hgt, hgid⟩ := exists_shift (b := 1 + ε) (t := t) (u := 1 + ε / 2)
      (by linarith [(abs_le.1 ht').1]) (by linarith [(abs_le.1 ht').2]) (by linarith)
    obtain ⟨Φ, hΦ⟩ := Manifold3.exists_homeomorph_extend (F.isOpenEmbedding k)
      (g := fun p ↦ (p.1, g p.2)) (continuous_fst.prodMk (g.continuous.comp continuous_snd))
      ((Homeomorph.refl S2).prodCongr g).bijective
      ((isCompact_univ (X := S2)).prod (isCompact_Icc (a := -(1 + ε)) (b := 1 + ε)))
      fun p hp ↦ Prod.ext rfl (hgid _ fun h ↦ hp ⟨mem_univ _, h⟩)
    refine ⟨F.map Φ.symm, hF.map F Φ.symm, fun l hl ↦ ?_⟩
    obtain ⟨p, hp, hpe⟩ := hl
    have hmem : F.chart k (v, 1 + ε / 2) ∈ F.chart l '' {p | |p.2| ≤ 1} := by
      refine ⟨p, hp, ?_⟩
      rw [← hgt, ← hΦ (v, t), he]
      exact (Φ.symm_apply_eq).1 hpe
    by_cases hlk : l = k
    · subst hlk
      obtain ⟨q, hq, hqe⟩ := hmem
      have := (F.isOpenEmbedding l).injective hqe
      subst this
      exact (show ¬|1 + ε / 2| ≤ 1 by rw [abs_of_pos (by linarith)]; linarith) hq
    · exact hεC v (1 + ε / 2) (by rw [abs_of_pos (by linarith)]; linarith)
        (mem_iUnion.2 ⟨⟨l, hlk⟩, hmem⟩)
  -- then the ball
  have hU : IsOpen (i ⁻¹' (⋃ k, G.chart k '' {p | |p.2| ≤ 1})ᶜ) :=
    (isClosed_iUnion_of_finite fun k ↦ (G.isCompact_shell k).isClosed).isOpen_compl.preimage
      hi.continuous
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU 0 fun h ↦ by
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exact hG0 k hk
  obtain ⟨Ψ, hΨid, hΨ⟩ := PushOut.exists_homeomorph_shrink (0 : E3) (zero_le_four (α := ℝ))
    (show (4 : ℝ) < 5 by norm_num) hδ
  obtain ⟨Φ, hΦ⟩ := Manifold3.exists_homeomorph_extend hi Ψ.continuous Ψ.bijective
    (isCompact_closedBall 0 5) fun x hx ↦ hΨid x (by
      rw [mem_closedBall_zero_iff, not_le] at hx
      simpa using hx.le)
  refine ⟨m, G.map Φ.symm, hG.map G Φ.symm, fun k ↦ disjoint_left.2 ?_⟩
  rintro _ ⟨x, hx, rfl⟩ ⟨p, hp, e⟩
  refine hδU (mem_ball_zero_iff.2 (by simpa using hΨ x (by simpa using hx))) ?_
  refine mem_iUnion.2 ⟨k, p, hp, ?_⟩
  rw [← hΦ]
  exact (Φ.symm_apply_eq).1 e

/-- Gluing a compact connected space other than the sphere adds a part. -/
theorem HasNonplanarParts.sum {N K M : Type*} [TopologicalSpace N] [TopologicalSpace K]
    [TopologicalSpace M] [T2Space N] [CompactSpace N] [PreconnectedSpace N] [T2Space K]
    [CompactSpace K] [PreconnectedSpace K] [SecondCountableTopology K] [T2Space M]
    (hN : ¬Nonempty (N ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) {n : ℕ}
    (hK : HasNonplanarParts K n) {i₁ : E3 → N} {i₂ : E3 → K} {j₁ : N → M} {j₂ : K → M}
    (hi₁ : IsOpenEmbedding i₁) (hi₂ : IsOpenEmbedding i₂)
    (hj₁ : IsOpenEmbedding (({i₁ 0}ᶜ : Set N).domRestrict j₁))
    (hj₂ : IsOpenEmbedding (({i₂ 0}ᶜ : Set K).domRestrict j₂))
    (hcover : j₁ '' {i₁ 0}ᶜ ∪ j₂ '' {i₂ 0}ᶜ = univ)
    (hinter : j₁ '' {i₁ 0}ᶜ ∩ j₂ '' {i₂ 0}ᶜ = j₁ '' (i₁ '' {0}ᶜ))
    (hglue : ∀ x : E3, x ≠ 0 → j₁ (i₁ x) = j₂ (i₂ (EuclideanGeometry.inversion 0 1 x))) :
    HasNonplanarParts M (n + 1) := by
  obtain ⟨m, G, ⟨C, hCinj, hC⟩, havoid⟩ := exists_parts_avoiding hK hi₂
  have hne₁ : ∀ {x : E3}, x ≠ 0 → i₁ x ∈ ({i₁ 0}ᶜ : Set N) := fun hx h ↦ hx (hi₁.injective h)
  have hne₂ : ∀ {x : E3}, x ≠ 0 → i₂ x ∈ ({i₂ 0}ᶜ : Set K) := fun hx h ↦ hx (hi₂.injective h)
  have hj₁i : InjOn j₁ {i₁ 0}ᶜ := injOn_iff_injective.2 hj₁.injective
  have hj₂i : InjOn j₂ {i₂ 0}ᶜ := injOn_iff_injective.2 hj₂.injective
  have hj₁c : ContinuousOn j₁ {i₁ 0}ᶜ := continuousOn_iff_continuous_domRestrict.2 hj₁.continuous
  have hj₂c : ContinuousOn j₂ {i₂ 0}ᶜ := continuousOn_iff_continuous_domRestrict.2 hj₂.continuous
  have hb₁ : (i₁ '' ball 0 2)ᶜ ⊆ ({i₁ 0}ᶜ : Set N) := fun x hx h ↦
    hx ⟨0, mem_ball_self two_pos, h.symm⟩
  have hb₂ : (i₂ '' ball 0 2)ᶜ ⊆ ({i₂ 0}ᶜ : Set K) := fun x hx h ↦
    hx ⟨0, mem_ball_self two_pos, h.symm⟩
  have hinv : ∀ x : E3, ‖EuclideanGeometry.inversion (0 : E3) 1 x‖ = 1 / ‖x‖ :=
    Manifold3.norm_inversion_zero_one
  -- a point in both images
  have hboth : ∀ a ∈ ({i₁ 0}ᶜ : Set N), ∀ b ∈ ({i₂ 0}ᶜ : Set K), j₁ a = j₂ b →
      ∃ x ≠ 0, i₁ x = a ∧ i₂ (EuclideanGeometry.inversion 0 1 x) = b := by
    intro a ha b hb e
    obtain ⟨_, ⟨x, hx, rfl⟩, hxe⟩ := hinter.subset ⟨⟨a, ha, rfl⟩, b, hb, e.symm⟩
    refine ⟨x, hx, hj₁i (hne₁ hx) ha hxe, hj₂i (hne₂ ?_) hb ?_⟩
    · exact Manifold3.inversion_zero_one_ne_zero hx
    · rw [← hglue x hx, hxe, e]
  -- the new sphere
  obtain ⟨c, hc, hcr, hcc, hco⟩ := exists_shellChart hi₁
  have hcr' : range c ⊆ {i₁ 0}ᶜ := fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := hcr hy
    exact hne₁ hx
  have hc₀ : IsOpenEmbedding (j₁ ∘ c) := by
    rw [show j₁ ∘ c = ({i₁ 0}ᶜ : Set N).domRestrict j₁ ∘ codRestrict c _
      (fun p ↦ hcr' (mem_range_self p)) from rfl]
    exact hj₁.comp (IsOpenEmbedding.of_comp _ isOpen_compl_singleton.isOpenEmbedding_subtypeVal hc)
  -- the old ones, squeezed off the centre
  have hsq : ∀ k, ∃ γ : ℝ → ℝ, IsOpenEmbedding γ ∧ (∀ t, |t| ≤ 1 → γ t = t) ∧
      ∀ v t, G.chart k (v, γ t) ∈ ({i₂ 0}ᶜ : Set K) := by
    intro k
    obtain ⟨ε, hε, hεC⟩ := exists_thicker (G.isOpenEmbedding k).continuous
      (isClosed_singleton (x := i₂ 0)) (disjoint_singleton_right.2
        (disjoint_left.1 (havoid k) ⟨0, mem_closedBall_self zero_le_four, rfl⟩))
    obtain ⟨γ, h1, h2, h3⟩ := exists_squeeze hε
    exact ⟨γ, h1, h2, fun v t ↦ hεC v _ (h3 t)⟩
  choose γ hγ hγid hγmem using hsq
  let d : Fin (m + 1) → S2 × ℝ → K := fun k p ↦ G.chart k (p.1, γ k p.2)
  have hdim : ∀ k, d k '' {p | |p.2| ≤ 1} = G.chart k '' {p | |p.2| ≤ 1} ∧
      d k '' {p | |p.2| < 1} = G.chart k '' {p | |p.2| < 1} := fun k ↦
    ⟨image_congr fun p hp ↦ by simp [d, hγid k p.2 hp],
      image_congr fun p (hp : |p.2| < 1) ↦ by simp [d, hγid k p.2 hp.le]⟩
  have hd : ∀ k, IsOpenEmbedding (j₂ ∘ d k) := fun k ↦ by
    rw [show j₂ ∘ d k = ({i₂ 0}ᶜ : Set K).domRestrict j₂ ∘ codRestrict (d k) _
      (fun p ↦ hγmem k p.1 p.2) from rfl]
    exact hj₂.comp (IsOpenEmbedding.of_comp _ isOpen_compl_singleton.isOpenEmbedding_subtypeVal
      ((G.isOpenEmbedding k).comp (IsOpenEmbedding.id.prodMap (hγ k))))
  have hsh : ∀ k, G.chart k '' {p | |p.2| ≤ 1} ⊆ (i₂ '' ball 0 2)ᶜ := fun k x hx h ↦
    disjoint_left.1 (havoid k) (image_mono
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))) h) hx
  have hnew : ∀ k, Disjoint (j₁ '' (c '' {p | |p.2| ≤ 1}))
      (j₂ '' (G.chart k '' {p | |p.2| ≤ 1})) := by
    intro k
    rw [hcc, disjoint_left]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ ⟨b, hb, e⟩
    have hx0 : x ≠ 0 := fun h ↦ by norm_num [h] at hx
    obtain ⟨y, hy, hy1, hy2⟩ := hboth _ (hne₁ hx0) b (hb₂ (hsh k hb)) e.symm
    obtain rfl := hi₁.injective hy1
    refine disjoint_left.1 (havoid k) ⟨_, mem_closedBall_zero_iff.2 ?_, hy2⟩ hb
    rw [hinv, div_le_iff₀ (norm_pos_iff.2 hy)]
    linarith [hx.1]
  let F : SphereFamily M (m + 1 + 1) :=
    { chart := Fin.cons (j₁ ∘ c) fun k ↦ j₂ ∘ d k
      isOpenEmbedding := Fin.cases hc₀ hd
      disjoint := by
        intro a b hab
        induction a using Fin.cases with
        | zero =>
          induction b using Fin.cases with
          | zero => exact absurd rfl hab
          | succ b =>
            simp only [Fin.cons_zero, Fin.cons_succ, image_comp, (hdim b).1]
            exact hnew b
        | succ a =>
          induction b using Fin.cases with
          | zero =>
            simp only [Fin.cons_zero, Fin.cons_succ, image_comp, (hdim a).1]
            exact (hnew a).symm
          | succ b =>
            simp only [Fin.cons_succ, image_comp, (hdim a).1, (hdim b).1]
            rw [disjoint_left]
            rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
            exact disjoint_left.1 (G.disjoint fun h ↦ hab (congrArg Fin.succ h)) hp
              (hj₂i (hb₂ (hsh b hq)) (hb₂ (hsh a hp)) e ▸ hq) }
  -- the body of the new family
  set A := j₁ '' (i₁ '' ball 0 2)ᶜ with hA
  set B := j₂ '' (G.body ∩ (i₂ '' ball 0 2)ᶜ) with hB
  have hAc : IsClosed A :=
    ((hi₁.isOpenMap _ isOpen_ball).isClosed_compl.isCompact.image_of_continuousOn
      (hj₁c.mono hb₁)).isClosed
  have hBc : IsClosed B := ((G.isClosed_body.inter
    (hi₂.isOpenMap _ isOpen_ball).isClosed_compl).isCompact.image_of_continuousOn
      (hj₂c.mono (inter_subset_right.trans hb₂))).isClosed
  have hAB : Disjoint A B := by
    rw [disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, ⟨-, hb⟩, e⟩
    obtain ⟨x, hx, rfl, rfl⟩ := hboth a (hb₁ ha) b (hb₂ hb) e.symm
    have h1 : 2 ≤ ‖x‖ := not_lt.1 fun h ↦ ha ⟨x, mem_ball_zero_iff.2 h, rfl⟩
    refine hb ⟨_, mem_ball_zero_iff.2 ?_, rfl⟩
    rw [hinv, div_lt_iff₀ (norm_pos_iff.2 hx)]
    linarith
  have hbody : F.body = A ∪ B := by
    have hF0 : F.chart 0 '' {p | |p.2| < 1} = j₁ '' (i₁ '' {x | 1 / 2 < ‖x‖ ∧ ‖x‖ < 2}) := by
      rw [← hco, ← image_comp]; rfl
    have hFs : ∀ k : Fin (m + 1),
        F.chart k.succ '' {p | |p.2| < 1} = j₂ '' (G.chart k '' {p | |p.2| < 1}) := fun k ↦ by
      rw [← (hdim k).2, ← image_comp]; simp [F]
    ext y
    simp only [SphereFamily.body, mem_compl_iff, mem_iUnion]
    rw [Fin.exists_fin_succ]
    simp only [hF0, hFs, not_or, not_exists]
    constructor
    · rintro ⟨h0, hs⟩
      have hout : ∀ b, b ∈ (i₂ '' ball 0 2)ᶜ → j₂ b = y → y ∈ B := fun b hb e ↦ by
        refine ⟨b, ⟨fun h ↦ ?_, hb⟩, e⟩
        obtain ⟨k, hk⟩ := mem_iUnion.1 h
        exact hs k ⟨b, hk, e⟩
      rcases hcover.superset (mem_univ y) with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
      · by_cases haB : a ∈ i₁ '' ball 0 2
        · obtain ⟨x, hx, rfl⟩ := haB
          have hx0 : x ≠ 0 := fun h ↦ ha (by rw [h]; rfl)
          refine Or.inr (hout _ ?_ (hglue x hx0).symm)
          rintro ⟨z, hz, e⟩
          rw [hi₂.injective e, mem_ball_zero_iff, hinv, div_lt_iff₀ (norm_pos_iff.2 hx0)] at hz
          exact h0 ⟨i₁ x, ⟨x, ⟨by linarith, mem_ball_zero_iff.1 hx⟩, rfl⟩, rfl⟩
        · exact Or.inl ⟨a, haB, rfl⟩
      · by_cases hbB : b ∈ i₂ '' ball 0 2
        · obtain ⟨x, hx, rfl⟩ := hbB
          have hx0 : x ≠ 0 := fun h ↦ hb (by rw [h]; rfl)
          have hgl : j₁ (i₁ (EuclideanGeometry.inversion 0 1 x)) = j₂ (i₂ x) := by
            rw [hglue _ (Manifold3.inversion_zero_one_ne_zero hx0),
              EuclideanGeometry.inversion_inversion _ one_ne_zero]
          refine Or.inl ⟨_, ?_, hgl⟩
          rintro ⟨z, hz, e⟩
          rw [hi₁.injective e, mem_ball_zero_iff, hinv, div_lt_iff₀ (norm_pos_iff.2 hx0)] at hz
          refine h0 ⟨_, ⟨_, ⟨?_, ?_⟩, rfl⟩, hgl⟩
          · rw [hinv, lt_div_iff₀ (norm_pos_iff.2 hx0)]
            linarith [mem_ball_zero_iff.1 hx]
          · rw [hinv, div_lt_iff₀ (norm_pos_iff.2 hx0)]
            linarith
        · exact Or.inr (hout b hbB rfl)
    · rintro (⟨a, ha, rfl⟩ | ⟨b, ⟨hbG, hb⟩, rfl⟩)
      · refine ⟨fun ⟨_, ⟨x, hx, rfl⟩, e⟩ ↦ ha ⟨x, mem_ball_zero_iff.2 hx.2, ?_⟩,
          fun k ⟨b, hb, e⟩ ↦ ?_⟩
        · exact hj₁i (hne₁ fun h ↦ by norm_num [h] at hx) (hb₁ ha) e
        · have hb' := hsh k (G.image_open_subset_shell k hb)
          obtain ⟨x, hx, rfl, rfl⟩ := hboth a (hb₁ ha) b (hb₂ hb') e.symm
          refine hb' ⟨_, mem_ball_zero_iff.2 ?_, rfl⟩
          rw [hinv, div_lt_iff₀ (norm_pos_iff.2 hx)]
          linarith [not_lt.1 fun h ↦ ha ⟨x, mem_ball_zero_iff.2 h, rfl⟩]
      · refine ⟨fun ⟨_, ⟨x, hx, rfl⟩, e⟩ ↦ ?_, fun k ⟨b', hb', e⟩ ↦ ?_⟩
        · have hx0 : x ≠ 0 := fun h ↦ by norm_num [h] at hx
          obtain ⟨z, hz, hz1, hz2⟩ := hboth _ (hne₁ hx0) b (hb₂ hb) e
          obtain rfl := hi₁.injective hz1
          refine hb ⟨_, mem_ball_zero_iff.2 ?_, hz2⟩
          rw [hinv, div_lt_iff₀ (norm_pos_iff.2 hz)]
          linarith [hx.1]
        · exact hbG (mem_iUnion.2 ⟨k, hj₂i (hb₂ (hsh k (G.image_open_subset_shell k hb')))
            (hb₂ hb) e ▸ hb'⟩)
  -- the parts
  have hAp : IsPreconnected A := by
    rw [hA, compl_eq_univ_sdiff]
    exact (isPreconnected_diff_image_ball hi₁ isPreconnected_univ (subset_univ _)).image _
      (hj₁c.mono (compl_eq_univ_sdiff (i₁ '' ball 0 2) ▸ hb₁))
  have hsub4 : i₂ '' closedBall 0 4 ⊆ G.body := fun x hx h ↦ by
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (havoid k) hx (G.image_open_subset_shell k hk)
  have hball4 : IsPreconnected (i₂ '' closedBall 0 4) :=
    (convex_closedBall _ _).isPreconnected.image _ hi₂.continuous.continuousOn
  have hpart : ∀ k, (i₂ '' closedBall 0 4 ⊆ C k ∨ Disjoint (C k) (i₂ '' closedBall 0 4)) ∧
      IsClosed (C k) ∧ IsPreconnected (C k) ∧ C k ⊆ G.body := by
    intro k
    obtain ⟨-, x, hx, e⟩ := hC k
    rw [e]
    refine ⟨?_, isClosed_of_closure_subset
      (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hx))
        (closure_minimal (connectedComponentIn_subset _ _) G.isClosed_body)),
      isPreconnected_connectedComponentIn,
      connectedComponentIn_subset _ _⟩
    rw [disjoint_left]
    by_contra! hn
    obtain ⟨h1, y, hy, hy'⟩ := hn
    exact h1 (connectedComponentIn_eq hy ▸ hball4.subset_connectedComponentIn hy' hsub4)
  have hsubB : i₂ '' closedBall 0 2 ⊆ i₂ '' closedBall 0 4 :=
    image_mono (closedBall_subset_closedBall (by norm_num))
  have hCb : ∀ k, IsPreconnected (C k \ i₂ '' ball 0 2) ∧ ¬IsPlanar (C k \ i₂ '' ball 0 2) := by
    intro k
    rcases (hpart k).1 with h | h
    · refine ⟨isPreconnected_diff_image_ball hi₂ (hpart k).2.2.1 (hsubB.trans h), fun hp ↦
        (hC k).1 (isPlanar_of_isPlanar_diff_ball hi₂ (hpart k).2.1 (hpart k).2.2.1 ?_ h hp)⟩
      intro ho
      obtain ⟨x, -, -⟩ := (hC k).2
      have hu : C k = univ := IsClopen.eq_univ ⟨(hpart k).2.1, ho⟩
        ⟨i₂ 0, h ⟨0, mem_closedBall_self zero_le_four, rfl⟩⟩
      obtain ⟨v⟩ := ((NormedSpace.sphere_nonempty (E := E3) (x := 0)).2 zero_le_one).to_subtype
      exact (hpart k).2.2.2 (hu ▸ mem_univ (G.chart 0 (v, 0)))
        (mem_iUnion.2 ⟨0, (v, 0), by simp, rfl⟩)
    · rw [sdiff_eq_left.2 (h.mono_right (image_mono
        (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))))]
      exact ⟨(hpart k).2.2.1, (hC k).1⟩
  have hcomp : ∀ k, ∀ y ∈ C k \ i₂ '' ball 0 2,
      connectedComponentIn F.body (j₂ y) = j₂ '' (C k \ i₂ '' ball 0 2) := by
    intro k y hy
    rw [hbody]
    have hsB : j₂ '' (C k \ i₂ '' ball 0 2) ⊆ B :=
      image_mono fun z hz ↦ ⟨(hpart k).2.2.2 hz.1, hz.2⟩
    refine subset_antisymm ?_ (IsPreconnected.subset_connectedComponentIn
      ((hCb k).1.image _ (hj₂c.mono fun z hz ↦ hb₂ hz.2)) ⟨y, hy, rfl⟩
      (hsB.trans subset_union_right))
    set D := connectedComponentIn (A ∪ B) (j₂ y)
    have hyB : j₂ y ∈ B := hsB ⟨y, hy, rfl⟩
    have hDB : D ⊆ B := by
      rcases isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_connectedComponentIn
        (x := j₂ y) (F := A ∪ B)) A B hAc hBc (connectedComponentIn_subset _ _)
        (by rw [hAB.inter_eq, inter_empty]) with h | h
      · exact absurd hyB (disjoint_left.1 hAB (h (mem_connectedComponentIn (Or.inr hyB))))
      · exact h
    let D' := {z | z ∈ G.body ∩ (i₂ '' ball 0 2)ᶜ ∧ j₂ z ∈ D}
    have hD' : IsPreconnected D' := by
      have hval : IsPreconnected (({i₂ 0}ᶜ : Set K).domRestrict j₂ '' (Subtype.val ⁻¹' D')) := by
        convert (isPreconnected_connectedComponentIn : IsPreconnected D)
        ext w
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact hz.2
        · intro hw
          obtain ⟨z, hz, rfl⟩ := hDB hw
          exact ⟨⟨z, hb₂ hz.2⟩, ⟨hz, hw⟩, rfl⟩
      have := (hj₂.isEmbedding.isInducing.isPreconnected_image.1 hval).image _
        continuous_subtype_val.continuousOn
      rwa [image_preimage_eq_inter_range, Subtype.range_coe,
        inter_eq_left.2 fun z hz ↦ hb₂ hz.1.2] at this
    intro w hw
    obtain ⟨z, hz, rfl⟩ := hDB hw
    obtain ⟨-, x, hx, e⟩ := hC k
    refine ⟨z, ⟨?_, hz.2⟩, rfl⟩
    rw [e, connectedComponentIn_eq (e.subset hy.1)]
    refine hD'.subset_connectedComponentIn (x := y) ⟨⟨(hpart k).2.2.2 hy.1, hy.2⟩,
      mem_connectedComponentIn (Or.inr hyB)⟩ (fun z hz ↦ hz.1.1) ⟨hz, hw⟩
  have hCne : ∀ k, (C k \ i₂ '' ball 0 2).Nonempty := fun k ↦
    nonempty_iff_ne_empty.2 fun h ↦ (hCb k).2 (h ▸ isPlanar_of_subset_range hi₂ (empty_subset _))
  refine ⟨m + 1, F, Fin.cons A fun k ↦ j₂ '' (C k \ i₂ '' ball 0 2), ?_, ?_⟩
  · refine Fin.cons_injective_iff.2 ⟨?_, fun a b e ↦ hCinj ?_⟩
    · rintro ⟨k, hk⟩
      obtain ⟨y, hy⟩ := hCne k
      exact disjoint_left.1 hAB (hk.subset ⟨y, hy, rfl⟩)
        ⟨y, ⟨(hpart k).2.2.2 hy.1, hy.2⟩, rfl⟩
    · obtain ⟨y, hy⟩ := hCne a
      obtain ⟨z, hz, hzy⟩ := e.subset ⟨y, hy, rfl⟩
      obtain rfl := hj₂i (hb₂ hz.2) (hb₂ hy.2) hzy
      obtain ⟨-, xa, -, ea⟩ := hC a
      obtain ⟨-, xb, -, eb⟩ := hC b
      rw [ea, eb, connectedComponentIn_eq (ea.subset hy.1),
        connectedComponentIn_eq (eb.subset hz.1)]
  · refine Fin.cases ⟨fun hp ↦ hN (nonempty_homeomorph_sphere_of_isPlanar hi₁
      (hp.of_image isOpen_compl_singleton hj₁ hb₁)), ?_⟩ fun k ↦ ⟨fun hp ↦ (hCb k).2
      (hp.of_image isOpen_compl_singleton hj₂ fun z hz ↦ hb₂ hz.2), ?_⟩
    · obtain ⟨p, hp⟩ := NormedSpace.sphere_nonempty (E := E3) (x := 0) |>.2 (zero_le_two (α := ℝ))
      have hpA : j₁ (i₁ p) ∈ A := ⟨_, fun ⟨y, hy, e⟩ ↦ by
        rw [hi₁.injective e, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hp] at hy
        exact lt_irrefl _ hy, rfl⟩
      refine ⟨j₁ (i₁ p), hbody.superset (Or.inl hpA), ?_⟩
      rw [hbody, connectedComponentIn_eq_of_closed hAc hBc hAB hAp hpA]
      rfl
    · obtain ⟨y, hy⟩ := hCne k
      exact ⟨j₂ y, hbody.superset (Or.inr ⟨y, ⟨(hpart k).2.2.2 hy.1, hy.2⟩, rfl⟩),
        (hcomp k y hy).symm⟩

end KneserMilnor
