/-
Lemmas only: the hits of a surface with a moving four-chain near the boundary.
-/
import Canon.Lemmas.BareCurves.HitCount

/-!
# Hits near both edges

## Main results

* `BareCurves.hasZeroNumber_chosen`: at other points of the surface other members of the family of
  chains may be taken.
* `BareCurves.eq_sub_of_isBlock`: near the threefold this changes the number of hits by the number
  of points at which the surface has the direction of the chain.
-/

open Filter Function Manifold Set SignedZeros SkeinCount Topology TopologicalSpace Knot
open scoped ContDiff InnerProductSpace

noncomputable section

namespace BareCurves

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {W : Type} [TopologicalSpace W] [T2Space W]
  [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {o : Manifold.Orientation (𝓡∂ 4) W} {U : Opens R3} {j : U → Room} {K : Set S} {f : S → Room}
  {g : ℝ → W → Room}

/-- **Choosing members of the family.** The number of hits with the last member does not change when
at other points of the surface other members are taken, but not where the surface touches the
threefold. -/
theorem hasZeroNumber_chosen (hK : IsOpen K) (hKc : IsCompact K) (hf : Continuous f)
    (hg : Continuous fun q : ℝ × W => g q.1 q.2)
    (hint : ∀ p ∈ K ∩ (𝓡∂ 2).interior S, f p ∉ range j)
    (hedge : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w ∈ (𝓡∂ 4).boundary W, g s w ∈ range j) {β : S → ℝ}
    (hβ : Continuous β) (hβ01 : ∀ p, β p ∈ Icc (0 : ℝ) 1)
    (hβ1 : ∀ p ∈ K ∩ (𝓡∂ 2).boundary S, (∀ᶠ q in 𝓝 p, β q = 1) ∨
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ w, f p ≠ g s w) {Y : Set W} (hY : IsCompact Y)
    (hgY : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, ∀ w, f p = g s w → w ∈ Y) {κ κ'}
    (hκ : IsInsideAtlas (BorderedRiemannSurface.orientation S) κ) (hκ' : IsInsideAtlas o κ') {n : ℤ}
    (h : HasZeroNumber (fun r => (κ r.1).prod (κ' r.2)) {r | (r.1 : S) ∈ K}
      (fun r => f r.1 - g 1 r.2) n) :
    HasZeroNumber (fun r => (κ r.1).prod (κ' r.2)) {r | (r.1 : S) ∈ K}
      (fun r => f r.1 - g (β r.1) r.2) n := by
  have hκκ' := hκ.isOrientedAtlas.prod hκ'.isOrientedAtlas
  let V : Set ((𝓡∂ 2).interior S × (𝓡∂ 4).interior W) := {r | (r.1 : S) ∈ K}
  have hV : IsOpen V := hK.preimage (continuous_subtype_val.comp continuous_fst)
  let σ : ℝ → S → ℝ := fun t p => (1 - t) + t * β p
  have hσ01 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, σ t p ∈ Icc (0 : ℝ) 1 := fun t ht p =>
    ⟨by nlinarith [ht.1, ht.2, (hβ01 p).1], by nlinarith [ht.1, ht.2, (hβ01 p).2]⟩
  have hσ1 : ∀ t p, β p = 1 → σ t p = 1 := fun t p h => by simp [σ, h]
  let F : ℝ → (𝓡∂ 2).interior S × (𝓡∂ 4).interior W → Room := fun t r => f r.1 - g (σ t r.1) r.2
  have hσ : Continuous fun x : ℝ × S × W => σ x.1 x.2.1 := by fun_prop
  have hD : Continuous fun x : ℝ × S × W => f x.2.1 - g (σ x.1 x.2.1) x.2.2 :=
    (hf.comp (continuous_fst.comp continuous_snd)).sub
      (hg.comp (hσ.prodMk (continuous_snd.comp continuous_snd)))
  have hι : IsEmbedding fun q : ℝ × (𝓡∂ 2).interior S × (𝓡∂ 4).interior W =>
      (q.1, (q.2.1 : S), (q.2.2 : W)) :=
    IsEmbedding.id.prodMap (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal)
  have hF : Continuous fun q : ℝ × (𝓡∂ 2).interior S × (𝓡∂ 4).interior W => F q.1 q.2 :=
    hD.comp hι.continuous
  have h1 := hκκ'.hasZeroNumber_of_homotopy (Ω := univ ×ˢ V) (F := F) (isOpen_univ.prod hV)
    hF.continuousOn ?_ (n := n) (by simpa [F, σ] using h)
  · simpa [F, σ] using h1
  -- near the threefold only the last member counts
  have hz : IsCompact (V ∩ (fun r => f r.1 - g 1 r.2) ⁻¹' {0}) :=
    h.isCompact (((hf.comp (continuous_subtype_val.comp continuous_fst)).sub (hg.comp
      (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd)))).continuousOn)
  have h2 : IsCompact ((Icc (0 : ℝ) 1 ×ˢ (V ∩ (fun r => f r.1 - g 1 r.2) ⁻¹' {0})) ∩
      {q | β q.2.1 = 1}) :=
    (isCompact_Icc.prod hz).inter_right (isClosed_eq (hβ.comp (continuous_subtype_val.comp
      (continuous_fst.comp continuous_snd))) continuous_const)
  have h3 : IsCompact {q ∈ univ ×ˢ V | (q.1 ∈ Icc (0 : ℝ) 1 ∧ F q.1 q.2 = 0) ∧
      ¬∀ᶠ p in 𝓝 (q.2.1 : S), β p = 1} := by
    rw [hι.isInducing.isCompact_iff]
    have h4 : IsClosed {x : ℝ × S × W | f x.2.1 - g (σ x.1 x.2.1) x.2.2 = 0 ∧
        ¬∀ᶠ p in 𝓝 x.2.1, β p = 1} :=
      (isClosed_eq hD continuous_const).inter (isOpen_setOfPred_eventually_nhds.preimage
        (continuous_fst.comp continuous_snd)).isClosed_compl
    convert ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (hKc.prod hY)).inter_right h4 using 1
    ext x
    constructor
    · rintro ⟨q, ⟨⟨-, hq⟩, ⟨hq1, hq0⟩, hqβ⟩, rfl⟩
      exact ⟨⟨hq1, hq, hgY _ (hσ01 _ hq1 _) _ hq _ (sub_eq_zero.1 hq0)⟩, hq0, hqβ⟩
    · rintro ⟨⟨hx1, hx2, hx3⟩, hx0, hxβ⟩
      have h5 : x.2.1 ∈ (𝓡∂ 2).interior S := by
        by_contra h5
        exact (hβ1 _ ⟨hx2, ((𝓡∂ 2).compl_interior (M := S)).subset h5⟩).elim hxβ fun h =>
          h _ (hσ01 _ hx1 _) _ (sub_eq_zero.1 hx0)
      have h6 : x.2.2 ∈ (𝓡∂ 4).interior W := by
        by_contra h6
        refine hint _ ⟨hx2, h5⟩ ?_
        rw [sub_eq_zero.1 hx0]
        exact hedge _ (hσ01 _ hx1 _) _ (((𝓡∂ 4).compl_interior (M := W)).subset h6)
      exact ⟨(x.1, ⟨x.2.1, h5⟩, ⟨x.2.2, h6⟩), ⟨⟨trivial, hx2⟩, ⟨hx1, hx0⟩, hxβ⟩, rfl⟩
  convert h2.union h3 using 1
  ext q
  constructor
  · rintro ⟨⟨-, hq⟩, hq1, hq0⟩
    by_cases hqβ : ∀ᶠ p in 𝓝 (q.2.1 : S), β p = 1
    · have h4 := hqβ.self_of_nhds
      have h5 : f q.2.1 - g (σ q.1 q.2.1) q.2.2 = 0 := hq0
      rw [hσ1 _ _ h4] at h5
      exact .inl ⟨⟨hq1, hq, h5⟩, h4⟩
    · exact .inr ⟨⟨trivial, hq⟩, ⟨hq1, hq0⟩, hqβ⟩
  · rintro (⟨⟨hq1, hq, hq0⟩, hqβ⟩ | ⟨hq, hq1, -⟩)
    · refine ⟨⟨trivial, hq⟩, hq1, ?_⟩
      show f q.2.1 - g (σ q.1 q.2.1) q.2.2 = 0
      rw [hσ1 _ _ hqβ]
      exact hq0
    · exact ⟨hq, hq1⟩

section Balance

variable {N : U → R3 →L[ℝ] Room} {P : Set U} {D : ℝ → R3 → R3} {e : U → W} {Θ : Room → R3 × R3}
  {O : Set Room} {C : Set U} {B : Set W}

/-- Where the surface has the direction of the chain, it has it up to a factor. -/
theorem inner_ne_zero_of_eq_zero {a v d : R3} (h : cross a v ≠ 0) (hd : d ≠ 0) {y : R2}
    (hy : ∃ c₁ > 0, ∃ c₂ > 0, y = !₂[c₁ * ⟪d, cross (cross a v) a⟫_ℝ, c₂ * ⟪d, cross a v⟫_ℝ])
    (h0 : y = 0) : ⟪d, a⟫_ℝ ≠ 0 := by
  obtain ⟨c₁, hc₁, c₂, hc₂, h1⟩ := hy
  have h2 := congrArg (fun x : R2 => x 0) (h0.symm.trans h1)
  have h3 := congrArg (fun x : R2 => x 1) (h0.symm.trans h1)
  have h4 := eq_smul_of_inner h ((mul_eq_zero.1 h2.symm).resolve_left hc₁.ne')
    ((mul_eq_zero.1 h3.symm).resolve_left hc₂.ne')
  intro h5
  rw [h5, zero_div, zero_smul] at h4
  exact hd h4

/-- **One edge**: the number of hits near it is the number of points at which the surface has the
direction of the chain, up to the sign. -/
theorem IsBlock.exists_hasZeroNumber [Nonempty ((𝓡∂ 4).interior W)] (hB : IsBlock o D e g Θ O C B)
    (h : IsFan j N P Θ O D o e g) (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Room) ∞ f) {β : S → ℝ}
    (hβ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ β) (hβ01 : ∀ p, β p ∈ Icc (0 : ℝ) 1) {A : Set S}
    (hA : IsOpen A) (hAO : MapsTo f A O)
    (hin : ∀ p ∈ A, p ∈ (𝓡∂ 2).interior S → ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ B,
      Θ (f p) = blend Θ D g x.1.1 x.1.2 x.2 →
        x.2 ∈ interior B ∩ (𝓡∂ 4).interior W ∧ x.1.1 ≠ 0 ∧ x.1.1 ≠ 1)
    {C' : Set S} (hC' : IsCompact C') (hC'A : C' ⊆ A ∩ (𝓡∂ 2).interior S)
    (hβC : ∀ p ∈ A, p ∈ (𝓡∂ 2).interior S → β p ≠ 0 → β p ≠ 1 → p ∈ C')
    (hne : ∀ p ∈ A, p ∈ (𝓡∂ 2).interior S → cross (Θ (f p)).2 (D 0 (Θ (f p)).1) ≠ 0)
    (hon : ∀ p ∈ A, ∀ s ∈ Icc (0 : ℝ) 1, D s (Θ (f p)).1 ≠ 0 ∧
      ∀ l > 0, D s (Θ (f p)).1 = l • (Θ (f p)).2 → ∃ w ∈ interior B ∩ (𝓡∂ 4).interior W,
        sheetCoord Θ (D 0) (g 0 w) = stacked (l⁻¹, (Θ (f p)).1))
    {z : S → R2} (hz : ∀ p ∈ A, p ∈ (𝓡∂ 2).interior S → ∃ c₁ > 0, ∃ c₂ > 0,
      z p = !₂[c₁ * ⟪D (β p) (Θ (f p)).1,
          cross (cross (Θ (f p)).2 (D 0 (Θ (f p)).1)) (Θ (f p)).2⟫_ℝ,
        c₂ * ⟪D (β p) (Θ (f p)).1, cross (Θ (f p)).2 (D 0 (Θ (f p)).1)⟫_ℝ])
    (hzc : ContinuousOn z A) {κ κ'} (hκ : IsInsideAtlas (BorderedRiemannSurface.orientation S) κ)
    (hκ' : IsInsideAtlas o κ')
    (hzz : IsCompact {p : (𝓡∂ 2).interior S | (p : S) ∈ A ∧ z p = 0}) :
    ∃ n, HasZeroNumber κ {p | (p : S) ∈ A ∧ 0 < ⟪D (β p) (Θ (f p)).1, (Θ (f p)).2⟫_ℝ}
        (fun p => z p) n ∧
      HasZeroNumber (fun r => (κ r.1).prod (κ' r.2)) {r | (r.1 : S) ∈ A ∧ (r.2 : W) ∈ interior B}
        (fun r => f r.1 - g (β r.1) r.2) (-n) := by
  have hκκ' := hκ.isOrientedAtlas.prod hκ'.isOrientedAtlas
  -- the hits form a compact set
  let V : Set ((𝓡∂ 2).interior S × (𝓡∂ 4).interior W) :=
    {r | (r.1 : S) ∈ A ∧ (r.2 : W) ∈ interior B}
  have hV : IsOpen V := (hA.preimage (continuous_subtype_val.comp continuous_fst)).inter
    (isOpen_interior.preimage (continuous_subtype_val.comp continuous_snd))
  have hG : Continuous fun x : S × W => f x.1 - g (β x.1) x.2 :=
    (hf.continuous.comp continuous_fst).sub (h.contMDiff.continuous.comp
      ((hβ.continuous.comp continuous_fst).prodMk continuous_snd))
  have hι : IsEmbedding fun r : (𝓡∂ 2).interior S × (𝓡∂ 4).interior W => ((r.1 : S), (r.2 : W)) :=
    IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
  have hb : ∀ p ∈ A, p ∈ (𝓡∂ 2).interior S → ∀ w ∈ B, f p - g (β p) w = 0 →
      w ∈ interior B ∩ (𝓡∂ 4).interior W ∧ β p ≠ 0 ∧ β p ≠ 1 := fun p hp hpi w hw h0 =>
    hin p hp hpi ((β p, 0), w) ⟨⟨hβ01 p, left_mem_Icc.2 zero_le_one⟩, hw⟩
      (by rw [blend_zero, sub_eq_zero.1 h0])
  have hc : IsCompact (V ∩ (fun r => f r.1 - g (β r.1) r.2) ⁻¹' {0}) := by
    rw [hι.isInducing.isCompact_iff]
    convert (hC'.prod hB.isCompact).inter_right (isClosed_eq hG continuous_const) using 1
    ext x
    constructor
    · rintro ⟨r, ⟨hr, hr0⟩, rfl⟩
      obtain ⟨-, h1, h2⟩ := hb r.1 hr.1 r.1.2 r.2 (interior_subset hr.2) hr0
      exact ⟨⟨hβC _ hr.1 r.1.2 h1 h2, interior_subset hr.2⟩, hr0⟩
    · rintro ⟨⟨hx1, hx2⟩, hx0⟩
      obtain ⟨hxA, hxi⟩ := hC'A hx1
      obtain ⟨⟨h1, h2⟩, -⟩ := hb x.1 hxA hxi x.2 hx2 hx0
      exact ⟨(⟨x.1, hxi⟩, ⟨x.2, h2⟩), ⟨⟨hxA, h1⟩, hx0⟩, rfl⟩
  obtain ⟨n, hn⟩ := hκκ'.exists_hasZeroNumber hV (hG.comp hι.continuous).continuousOn hc
  -- the points with the direction of the chain form a compact set
  have hF : Continuous fun p => Θ (f p) := h.isTube.contDiff.continuous.comp hf.continuous
  have hda : Continuous fun p => ⟪D (β p) (Θ (f p)).1, (Θ (f p)).2⟫_ℝ :=
    (h.contDiff.continuous.comp (hβ.continuous.prodMk hF.fst)).inner hF.snd
  obtain ⟨n', hn'⟩ := hκ.isOrientedAtlas.exists_hasZeroNumber
    (z := fun p : (𝓡∂ 2).interior S => z p) (V := {p : (𝓡∂ 2).interior S | (p : S) ∈ A ∧
      0 < ⟪D (β p) (Θ (f p)).1, (Θ (f p)).2⟫_ℝ})
    ((hA.inter (isOpen_lt continuous_const hda)).preimage continuous_subtype_val)
    (hzc.comp continuous_subtype_val.continuousOn fun p hp => hp.1) (by
      convert hzz.inter_right ((isClosed_le continuous_const hda).preimage continuous_subtype_val)
        using 1
      ext p
      refine ⟨fun hp => ⟨⟨hp.1.1, hp.2⟩, hp.1.2.le⟩, fun hp => ⟨⟨hp.1.1, ?_⟩, hp.1.2⟩⟩
      exact hp.2.lt_of_ne (inner_ne_zero_of_eq_zero (hne p hp.1.1 p.2)
        (hon p hp.1.1 _ (hβ01 p)).1 (hz p hp.1.1 p.2) hp.1.2).symm)
  refine ⟨n', hn', ?_⟩
  rw [← hB.eq_neg_of_model h hf hβ hA hne hκ hκ' (fun p hp _ => (hon p hp _ (hβ01 p)).2) hz hzc
    (hB.hasZeroNumber_model h hf hβ hA hne hκ hκ' hβ01 hAO hin hC' hC'A hβC hn) hn']
  exact hn

end Balance

section Both

variable {N : U → R3 →L[ℝ] Room} {P : Set U} {D : Bool → ℝ → R3 → R3} {e : Bool → U → W}
  {Θ : Room → R3 × R3} {O : Set Room} {C : Set U} {B : Bool → Set W}

/-- **Both edges**: where other members of the family are chosen than the first, the number of hits
is the number of points at which the surface has the direction of the chosen chain, up to the
sign. -/
theorem eq_sub_of_isBlock [Nonempty ((𝓡∂ 4).interior W)] (hK : IsOpen K)
    (hB : ∀ b, IsBlock o (D b) (e b) g Θ O C (B b)) (h : ∀ b, IsFan j N P Θ O (D b) o (e b) g)
    (hBd : Disjoint (B false) (B true)) (hD : ∀ s m, D false s m = -D true s m)
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Room) ∞ f) {β : S → ℝ} (hβ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ β)
    (hβ01 : ∀ p, β p ∈ Icc (0 : ℝ) 1) {A : Set S} (hA : IsOpen A) (hAK : A ⊆ K) (hAO : MapsTo f A O)
    (hin : ∀ b, ∀ p ∈ A, p ∈ (𝓡∂ 2).interior S → ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ B b,
      Θ (f p) = blend Θ (D b) g x.1.1 x.1.2 x.2 →
        x.2 ∈ interior (B b) ∩ (𝓡∂ 4).interior W ∧ x.1.1 ≠ 0 ∧ x.1.1 ≠ 1)
    (hhit : ∀ p ∈ A, p ∈ (𝓡∂ 2).interior S → ∀ s ∈ Icc (0 : ℝ) 1, ∀ w, f p = g s w →
      ∃ b, w ∈ interior (B b))
    {C₁ : Set S} (hC₁ : IsCompact C₁) (hC₁A : C₁ ⊆ A) (hβ0 : ∀ p ∉ C₁, β p = 0)
    (hβ1 : ∀ p ∈ A ∩ (𝓡∂ 2).boundary S, ∀ᶠ q in 𝓝 p, β q = 1)
    (hne : ∀ p ∈ A, p ∈ (𝓡∂ 2).interior S → cross (Θ (f p)).2 (D true 0 (Θ (f p)).1) ≠ 0)
    (hon : ∀ b, ∀ p ∈ A, ∀ s ∈ Icc (0 : ℝ) 1, D b s (Θ (f p)).1 ≠ 0 ∧
      ∀ l > 0, D b s (Θ (f p)).1 = l • (Θ (f p)).2 → ∃ w ∈ interior (B b) ∩ (𝓡∂ 4).interior W,
        sheetCoord Θ (D b 0) (g 0 w) = stacked (l⁻¹, (Θ (f p)).1))
    {z : S → R2} (hz : ∀ p ∈ A, p ∈ (𝓡∂ 2).interior S → ∃ c₁ > 0, ∃ c₂ > 0,
      z p = !₂[c₁ * ⟪D true (β p) (Θ (f p)).1,
          cross (cross (Θ (f p)).2 (D true 0 (Θ (f p)).1)) (Θ (f p)).2⟫_ℝ,
        c₂ * ⟪D true (β p) (Θ (f p)).1, cross (Θ (f p)).2 (D true 0 (Θ (f p)).1)⟫_ℝ])
    (hzc : ContinuousOn z A) {κ κ'} (hκ : IsInsideAtlas (BorderedRiemannSurface.orientation S) κ)
    (hκ' : IsInsideAtlas o κ') {n₀ n₁ k : ℤ}
    (hk : HasZeroNumber κ {p | (p : S) ∈ A} (fun p => z p) k)
    (h₀ : HasZeroNumber (fun r => (κ r.1).prod (κ' r.2)) {r | (r.1 : S) ∈ K}
      (fun r => f r.1 - g 0 r.2) n₀)
    (h₁ : HasZeroNumber (fun r => (κ r.1).prod (κ' r.2)) {r | (r.1 : S) ∈ K}
      (fun r => f r.1 - g (β r.1) r.2) n₁) :
    n₁ = n₀ - k := by
  have hκκ' := hκ.isOrientedAtlas.prod hκ'.isOrientedAtlas
  have hAi : IsOpen {p : (𝓡∂ 2).interior S | (p : S) ∈ A} := hA.preimage continuous_subtype_val
  have hzi : ContinuousOn (fun p : (𝓡∂ 2).interior S => z p) {p | (p : S) ∈ A} :=
    hzc.comp continuous_subtype_val.continuousOn fun p hp => hp
  have hzz := hk.isCompact hzi
  have hcr : ∀ a v : R3, cross a (-v) = -cross a v := fun a v => by
    ext i
    fin_cases i <;> simp [cross] <;> ring
  have hcl : ∀ a v : R3, cross (-a) v = -cross a v := fun a v => by
    ext i
    fin_cases i <;> simp [cross] <;> ring
  -- one edge
  have h2 : ∀ b, ∃ n, HasZeroNumber κ
      {p | (p : S) ∈ A ∧ 0 < ⟪D b (β p) (Θ (f p)).1, (Θ (f p)).2⟫_ℝ} (fun p => z p) n ∧
      HasZeroNumber (fun r => (κ r.1).prod (κ' r.2))
        {r | (r.1 : S) ∈ A ∧ (r.2 : W) ∈ interior (B b)} (fun r => f r.1 - g (β r.1) r.2) (-n) := by
    intro b
    refine (hB b).exists_hasZeroNumber (h b) hf hβ hβ01 hA hAO (hin b)
      (C' := C₁ ∩ {p | ¬∀ᶠ q in 𝓝 p, β q = 1}) ?_ ?_ ?_ ?_ (hon b) ?_ hzc hκ hκ' hzz
    · exact hC₁.inter_right isOpen_setOfPred_eventually_nhds.isClosed_compl
    · refine fun p hp => ⟨hC₁A hp.1, ?_⟩
      by_contra h3
      exact hp.2 (hβ1 p ⟨hC₁A hp.1, ((𝓡∂ 2).compl_interior (M := S)).subset h3⟩)
    · refine fun p _ _ h0 h1 => ⟨?_, fun h3 => h1 h3.self_of_nhds⟩
      by_contra h3
      exact h0 (hβ0 p h3)
    · rcases b with _ | _
      · intro p hp hpi
        rw [hD, hcr]
        exact neg_ne_zero.2 (hne p hp hpi)
      · exact hne
    · rcases b with _ | _
      · intro p hp hpi
        simp only [hD, hcr, hcl, inner_neg_neg]
        exact hz p hp hpi
      · exact hz
  choose n hn hn' using h2
  have hF : Continuous fun p => Θ (f p) := (h true).isTube.contDiff.continuous.comp hf.continuous
  have hG : Continuous fun r : (𝓡∂ 2).interior S × (𝓡∂ 4).interior W => f r.1 - g (β r.1) r.2 :=
    (hf.continuous.comp (continuous_subtype_val.comp continuous_fst)).sub
      ((h true).contMDiff.continuous.comp ((hβ.continuous.comp (continuous_subtype_val.comp
        continuous_fst)).prodMk (continuous_subtype_val.comp continuous_snd)))
  -- the two edges belong to the two directions
  have h3 : k = ∑ b, n b := by
    refine hκ.isOrientedAtlas.hasZeroNumber_unique hAi hzi hk
      ((hκ.isOrientedAtlas.hasZeroNumber_iUnion ?_ hn).mono ?_ ?_)
    · have h4 : ∀ p : S, 0 < ⟪D false (β p) (Θ (f p)).1, (Θ (f p)).2⟫_ℝ →
          ¬0 < ⟪D true (β p) (Θ (f p)).1, (Θ (f p)).2⟫_ℝ := fun p hp => by
        rw [hD, inner_neg_left, neg_pos] at hp
        exact hp.not_gt
      rintro (_ | _) (_ | _) hbc
      · exact absurd rfl hbc
      · exact disjoint_left.2 fun p hp hp' => h4 p hp.2 hp'.2
      · exact disjoint_left.2 fun p hp hp' => h4 p hp'.2 hp.2
      · exact absurd rfl hbc
    · exact iUnion_subset fun b p hp => hp.1
    · intro p hp h0
      rw [mem_iUnion]
      rcases (inner_ne_zero_of_eq_zero (hne p hp p.2) (hon true p hp _ (hβ01 p)).1 (hz p hp p.2)
        h0).lt_or_gt with h4 | h4
      · refine ⟨false, hp, ?_⟩
        rwa [hD, inner_neg_left, neg_pos]
      · exact ⟨true, hp, h4⟩
  -- the hits far from the edges
  have hKi : IsOpen {r : (𝓡∂ 2).interior S × (𝓡∂ 4).interior W | (r.1 : S) ∈ K} :=
    hK.preimage (continuous_subtype_val.comp continuous_fst)
  have hg0 : Continuous fun r : (𝓡∂ 2).interior S × (𝓡∂ 4).interior W => f r.1 - g 0 r.2 :=
    (hf.continuous.comp (continuous_subtype_val.comp continuous_fst)).sub
      ((h true).contMDiff.continuous.comp (continuous_const.prodMk
        (continuous_subtype_val.comp continuous_snd)))
  have hb : ∀ p ∈ A, p ∈ (𝓡∂ 2).interior S → ∀ s ∈ Icc (0 : ℝ) 1, ∀ w, f p - g s w = 0 →
      s ≠ 0 ∧ ∃ b, w ∈ interior (B b) := fun p hp hpi s hs w h0 => by
    obtain ⟨b, hb⟩ := hhit p hp hpi s hs w (sub_eq_zero.1 h0)
    exact ⟨(hin b p hp hpi ((s, 0), w) ⟨⟨hs, left_mem_Icc.2 zero_le_one⟩, interior_subset hb⟩
      (by rw [blend_zero, sub_eq_zero.1 h0])).2.1, b, hb⟩
  have h4 : HasZeroNumber (fun r => (κ r.1).prod (κ' r.2)) {r | (r.1 : S) ∈ K ∧ (r.1 : S) ∉ C₁}
      (fun r => f r.1 - g (β r.1) r.2) n₀ := by
    refine hκκ'.hasZeroNumber_of_subset hKi (hKi.inter (hC₁.isClosed.isOpen_compl.preimage
      (continuous_subtype_val.comp continuous_fst))) hg0.continuousOn hG.continuousOn h₀
      (fun r hr h0 => ⟨hr, fun h5 => ?_⟩) (fun r hr _ => hr.1) fun r hr => ?_
    · exact (hb r.1 (hC₁A h5) r.1.2 0 (left_mem_Icc.2 zero_le_one) r.2 h0).1 rfl
    · simp only [hβ0 r.1 hr.2.2]
  -- the hits near the edges
  have h5 : ∀ b, HasZeroNumber (fun r => (κ r.1).prod (κ' r.2))
      {r | ((r.1 : S) ∈ A ∧ (r.2 : W) ∈ interior (B b)) ∧ β r.1 ≠ 0}
      (fun r => f r.1 - g (β r.1) r.2) (-n b) := fun b => by
    have h6 : IsOpen {r : (𝓡∂ 2).interior S × (𝓡∂ 4).interior W |
        (r.1 : S) ∈ A ∧ (r.2 : W) ∈ interior (B b)} :=
      (hA.preimage (continuous_subtype_val.comp continuous_fst)).inter
        (isOpen_interior.preimage (continuous_subtype_val.comp continuous_snd))
    exact hκκ'.hasZeroNumber_of_subset h6 (h6.inter (isOpen_ne.preimage (hβ.continuous.comp
      (continuous_subtype_val.comp continuous_fst)))) hG.continuousOn hG.continuousOn (hn' b)
      (fun r hr h0 => ⟨hr, (hb r.1 hr.1 r.1.2 _ (hβ01 _) r.2 h0).1⟩) (fun r hr _ => hr.1)
        fun _ _ => rfl
  have h6 := hκκ'.hasZeroNumber_iUnion (f := fun r => f r.1 - g (β r.1) r.2)
    (V := fun b : Option Bool => b.elim {r | (r.1 : S) ∈ K ∧ (r.1 : S) ∉ C₁}
      fun b => {r | ((r.1 : S) ∈ A ∧ (r.2 : W) ∈ interior (B b)) ∧ β r.1 ≠ 0})
    (n := fun b => b.elim n₀ fun b => -n b) ?_ (by rintro (_ | b); exacts [h4, h5 b])
  · have h7 := hκκ'.hasZeroNumber_unique hKi hG.continuousOn h₁ (h6.mono ?_ ?_)
    · rw [h7, h3, Fintype.sum_option, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      rfl
    · refine iUnion_subset ?_
      rintro (_ | b) r hr
      exacts [hr.1, hAK hr.1.1]
    · intro r hr h0
      rw [mem_iUnion]
      by_cases h8 : (r.1 : S) ∈ C₁
      · obtain ⟨h9, b, h10⟩ := hb r.1 (hC₁A h8) r.1.2 _ (hβ01 _) r.2 h0
        exact ⟨some b, ⟨hC₁A h8, h10⟩, h9⟩
      · exact ⟨none, hr, h8⟩
  · have h7 : ∀ r : (𝓡∂ 2).interior S × (𝓡∂ 4).interior W, β r.1 ≠ 0 → (r.1 : S) ∈ C₁ :=
      fun r hr => by_contra fun h => hr (hβ0 _ h)
    rintro (_ | b) (_ | c) hbc
    · exact absurd rfl hbc
    · exact disjoint_left.2 fun r hr hr' => hr.2 (h7 r hr'.2)
    · exact disjoint_left.2 fun r hr hr' => hr'.2 (h7 r hr.2)
    · refine disjoint_left.2 fun r hr hr' => ?_
      have h8 := interior_subset hr.1.2
      have h9 := interior_subset hr'.1.2
      rcases b with _ | _ <;> rcases c with _ | _
      · exact hbc rfl
      · exact disjoint_left.1 hBd h8 h9
      · exact disjoint_left.1 hBd h9 h8
      · exact hbc rfl

end Both

end BareCurves
