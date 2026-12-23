/-
The hits of a surface and a family of four-manifolds near a common edge on a threefold.
-/
import Canon.Lemmas.BareCurves.HitFan
import Canon.Lemmas.BareCurves.HitFrame
import Canon.Lemmas.BareCurves.InsideCharts
import Canon.Lemmas.Manifold.SignedZeros.Difference

/-!
# Hits near the edge

A function `β` on the surface chooses the member of the family that a point of the surface may hit.
The number of these hits near the edge is found by moving the family into half-lines; then it is the
number of points at which the surface has the direction of the half-line.

## Main results

* `BareCurves.IsBlock.hasZeroNumber_model`: the hits and the hits with half-lines.
* `BareCurves.IsBlock.eq_neg_of_model`: the hits with half-lines and the points at which the surface
  has their direction.
-/

open Filter Function Manifold Set SignedZeros SkeinCount Topology TopologicalSpace Knot
open scoped ContDiff InnerProductSpace

noncomputable section

namespace BareCurves

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Four-space. -/
private abbrev R4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The moving chain at the beginning. -/
theorem blend_zero {W : Type} (Θ : Room → R3 × R3) (D : ℝ → R3 → R3) (g : ℝ → W → Room) (s : ℝ)
    (w : W) : blend Θ D g s 0 w = Θ (g s w) := by
  simp [blend]

/-- The moving chain at the end. -/
theorem blend_one {W : Type} (Θ : Room → R3 × R3) (D : ℝ → R3 → R3) (g : ℝ → W → Room) (s : ℝ)
    (w : W) : blend Θ D g s 1 w =
      ((Θ (g 0 w)).1, sheetCoord Θ (D 0) (g 0 w) 0 • D s (Θ (g 0 w)).1) := by
  have h1 : sheetCoord Θ (D 0) (g 0 w) 0 = ⟪(Θ (g 0 w)).2, D 0 (Θ (g 0 w)).1⟫_ℝ := rfl
  simp [blend, h1]

/-- A vector without coordinates across `a` is a multiple of it. -/
theorem eq_smul_of_inner {a v d : R3} (h : cross a v ≠ 0)
    (h1 : ⟪d, cross (cross a v) a⟫_ℝ = 0) (h2 : ⟪d, cross a v⟫_ℝ = 0) :
    d = (⟪d, a⟫_ℝ / ⟪a, a⟫_ℝ) • a := by
  have ha : ⟪a, a⟫_ℝ ≠ 0 := inner_self_ne_zero.2 fun ha => h (by
    rw [ha]
    ext i
    fin_cases i <;> simp [cross])
  refine congrArg Prod.snd (acrossL_injective h (a₁ := ((0 : R3), d)) (a₂ := (0, _)) ?_)
  have h3 : ⟪a, cross (cross a v) a⟫_ℝ = 0 := by rw [real_inner_comm, inner_cross_right]
  have h4 : ⟪a, cross a v⟫_ℝ = 0 := by rw [real_inner_comm, inner_cross_left]
  simp only [acrossL_apply, inner_smul_left, h1, h2, h3, h4, RCLike.conj_to_real, mul_zero,
    div_mul_cancel₀ _ ha]

/-- The equations of the model. -/
private theorem segment_eq_zero_iff {a v d d' m m' : R3} (hd : m' = m → d' = d) {q c₁ c₂ t : ℝ}
    (hq : 0 < q) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (ht : t ∈ Icc (0 : ℝ) 1) (hda : 0 < ⟪d, a⟫_ℝ) :
    (1 - t) • acrossL a v ((m, a) - (m', q • d')) +
        t • ((!₂[c₁ * ⟪d, cross (cross a v) a⟫_ℝ, c₂ * ⟪d, cross a v⟫_ℝ],
          stacked (q, m') - stacked (⟪a, a⟫_ℝ / ⟪d, a⟫_ℝ, m)) : Room) = 0 ↔
      m' = m ∧ ⟪d, cross (cross a v) a⟫_ℝ = 0 ∧ ⟪d, cross a v⟫_ℝ = 0 ∧
        q * ⟪d, a⟫_ℝ = ⟪a, a⟫_ℝ := by
  have h1 : ⟪a, cross (cross a v) a⟫_ℝ = 0 := by rw [real_inner_comm, inner_cross_right]
  have h2 : ⟪a, cross a v⟫_ℝ = 0 := by rw [real_inner_comm, inner_cross_left]
  have h3 : (1 - t) • acrossL a v ((m, a) - (m', q • d')) +
      t • ((!₂[c₁ * ⟪d, cross (cross a v) a⟫_ℝ, c₂ * ⟪d, cross a v⟫_ℝ],
        stacked (q, m') - stacked (⟪a, a⟫_ℝ / ⟪d, a⟫_ℝ, m)) : Room) =
      (!₂[(1 - t) * (q * ⟪d', cross (cross a v) a⟫_ℝ) + t * (c₁ * ⟪d, cross (cross a v) a⟫_ℝ),
        (1 - t) * (q * ⟪d', cross a v⟫_ℝ) + t * (c₂ * ⟪d, cross a v⟫_ℝ)],
        stacked ((1 - t) * (q * ⟪d', a⟫_ℝ - ⟪a, a⟫_ℝ) + t * (q - ⟪a, a⟫_ℝ / ⟪d, a⟫_ℝ),
          m' - m)) := by
    rw [acrossL_apply]
    refine Prod.ext ?_ ?_
    · ext i
      fin_cases i <;> simp [inner_sub_left, inner_smul_left, h1, h2]
    · show (1 - t) • (-stacked _) + t • (stacked _ - stacked _) = _
      rw [← map_neg, ← map_sub, ← map_smul, ← map_smul, ← map_add]
      refine congrArg stacked (Prod.ext ?_ ?_)
      · simp [inner_sub_left, inner_smul_left]
      · show (1 - t) • (-(m - m')) + t • (m' - m) = m' - m
        module
  have h4 : ∀ x : ℝ × R3, stacked x = 0 ↔ x.1 = 0 ∧ x.2 = 0 := fun x => by
    rw [← Prod.mk_eq_zero]
    exact stacked_injective.eq_iff' (map_zero stacked)
  have h5 (y : ℝ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
      (1 - t) * (b * y) + t * (c * y) = 0 ↔ y = 0 := by
    have h6 : (1 - t) * (b * y) + t * (c * y) = ((1 - t) * b + t * c) * y := by ring
    have h7 : 0 < (1 - t) * b + t * c := by
      rcases ht.1.eq_or_lt with h | h
      · simpa [← h] using hb
      · have := mul_nonneg (sub_nonneg.2 ht.2) hb.le
        have := mul_pos h hc
        linarith
    rw [h6, mul_eq_zero, or_iff_right h7.ne']
  have h6 : (1 - t) * (q * ⟪d, a⟫_ℝ - ⟪a, a⟫_ℝ) + t * (q - ⟪a, a⟫_ℝ / ⟪d, a⟫_ℝ) = 0 ↔
      q * ⟪d, a⟫_ℝ = ⟪a, a⟫_ℝ := by
    have h7 : q - ⟪a, a⟫_ℝ / ⟪d, a⟫_ℝ = (⟪d, a⟫_ℝ)⁻¹ * (q * ⟪d, a⟫_ℝ - ⟪a, a⟫_ℝ) := by
      field_simp
    rw [h7, ← sub_eq_zero (a := q * ⟪d, a⟫_ℝ),
      ← h5 (q * ⟪d, a⟫_ℝ - ⟪a, a⟫_ℝ) one_pos (inv_pos.2 hda), one_mul]
  rw [h3, Prod.mk_eq_zero, h4, sub_eq_zero]
  constructor
  · rintro ⟨h7, h8, h9⟩
    have h10 := congrArg (fun x : R2 => x 0) h7
    have h11 := congrArg (fun x : R2 => x 1) h7
    rw [hd h9] at h8 h10 h11
    exact ⟨h9, (h5 _ hq hc₁).1 h10, (h5 _ hq hc₂).1 h11, h6.1 h8⟩
  · rintro ⟨h7, h8, h9, h10⟩
    rw [hd h7]
    refine ⟨?_, h6.2 h10, h7⟩
    ext i
    fin_cases i
    · exact (h5 _ hq hc₁).2 h8
    · exact (h5 _ hq hc₂).2 h9

/-- The same for the moving chain at the end. -/
private theorem segment_blend_eq_zero_iff {W : Type} {Θ : Room → R3 × R3} {D : ℝ → R3 → R3}
    {g : ℝ → W → Room} {x : R3 × R3} {v : R3} {b : ℝ} {w : W} {y : R2} {t : ℝ}
    (hq : 0 < sheetCoord Θ (D 0) (g 0 w) 0) (hy : ∃ c₁ > 0, ∃ c₂ > 0,
      y = !₂[c₁ * ⟪D b x.1, cross (cross x.2 v) x.2⟫_ℝ, c₂ * ⟪D b x.1, cross x.2 v⟫_ℝ])
    (ht : t ∈ Icc (0 : ℝ) 1) (hda : 0 < ⟪D b x.1, x.2⟫_ℝ) :
    (1 - t) • acrossL x.2 v (x - blend Θ D g b 1 w) +
        t • ((y, sheetCoord Θ (D 0) (g 0 w) -
          stacked (⟪x.2, x.2⟫_ℝ / ⟪D b x.1, x.2⟫_ℝ, x.1)) : Room) = 0 ↔
      (Θ (g 0 w)).1 = x.1 ∧ ⟪D b x.1, cross (cross x.2 v) x.2⟫_ℝ = 0 ∧
        ⟪D b x.1, cross x.2 v⟫_ℝ = 0 ∧
          sheetCoord Θ (D 0) (g 0 w) 0 * ⟪D b x.1, x.2⟫_ℝ = ⟪x.2, x.2⟫_ℝ := by
  obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := hy
  rw [blend_one]
  exact segment_eq_zero_iff (fun h => congrArg (D b) h) hq hc₁ hc₂ ht hda

/-- The coordinates of the hit with a half-line. -/
private theorem contMDiffAt_hit {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] {a d m : S → R3} {p : S}
    (ha : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, R3) ∞ a p) (hd : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, R3) ∞ d p)
    (hm : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, R3) ∞ m p) (hp : 0 < ⟪d p, a p⟫_ℝ) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, R4) ∞ (fun p => stacked (⟪a p, a p⟫_ℝ / ⟪d p, a p⟫_ℝ, m p)) p := by
  have h4 : ContDiffAt ℝ ∞ (fun x : (R3 × R3) × R3 =>
      stacked (⟪x.1.1, x.1.1⟫_ℝ / ⟪x.1.2, x.1.1⟫_ℝ, x.2)) ((a p, d p), m p) :=
    stacked.contDiff.contDiffAt.comp _ (((contDiffAt_fst.fst.inner ℝ contDiffAt_fst.fst).div
      (contDiffAt_fst.snd.inner ℝ contDiffAt_fst.fst) hp.ne').prodMk contDiffAt_snd)
  exact (h4.comp_contMDiffAt (f := fun x => ((a x, d x), m x))
    ((ha.prodMk_space hd).prodMk_space hm) :)

section Count

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace 4) W]

/-- Smooth functions of the point of the surface. -/
private theorem smoothAt_fst {κ} (hκ : IsInsideAtlas (BorderedRiemannSurface.orientation S) κ)
    (κ' : (𝓡∂ 4).interior W → OpenPartialHomeomorph ((𝓡∂ 4).interior W) R4) {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : S → F}
    (hφ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, F) ∞ φ) (r : (𝓡∂ 2).interior S × (𝓡∂ 4).interior W) :
    SmoothAt (fun r : (𝓡∂ 2).interior S × (𝓡∂ 4).interior W => (κ r.1).prod (κ' r.2))
      (fun r => φ r.1) r :=
  ContDiffAt.comp (f := Prod.fst) (κ r.1 r.1, κ' r.2 r.2) (hκ.smoothAt (hφ r.1)) contDiffAt_fst

variable [T2Space W] [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W} {U : Opens R3}
  {j : U → Room} {N : U → R3 →L[ℝ] Room} {P : Set U} {D : ℝ → R3 → R3} {e : U → W}
  {g : ℝ → W → Room} {Θ : Room → R3 × R3} {O : Set Room} {C : Set U} {B : Set W} {f : S → Room}
  (hB : IsBlock o D e g Θ O C B) (h : IsFan j N P Θ O D o e g)
  (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Room) ∞ f) {β : S → ℝ} (hβ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ β)
  {A : Set S} (hA : IsOpen A)
  (hne : ∀ p ∈ A, p ∈ (𝓡∂ 2).interior S → cross (Θ (f p)).2 (D 0 (Θ (f p)).1) ≠ 0) {κ κ'}
  (hκ : IsInsideAtlas (BorderedRiemannSurface.orientation S) κ) (hκ' : IsInsideAtlas o κ')
  {n n' : ℤ}
include hB h hf hβ hA hne hκ hκ'

/-- **The hits near the edge**, moved into half-lines. -/
theorem IsBlock.hasZeroNumber_model (hβ01 : ∀ p, β p ∈ Icc (0 : ℝ) 1) (hAO : MapsTo f A O)
    (hin : ∀ p ∈ A, p ∈ (𝓡∂ 2).interior S → ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ B,
      Θ (f p) = blend Θ D g x.1.1 x.1.2 x.2 →
        x.2 ∈ interior B ∩ (𝓡∂ 4).interior W ∧ x.1.1 ≠ 0 ∧ x.1.1 ≠ 1)
    {C' : Set S} (hC' : IsCompact C') (hC'A : C' ⊆ A ∩ (𝓡∂ 2).interior S)
    (hβC : ∀ p ∈ A, p ∈ (𝓡∂ 2).interior S → β p ≠ 0 → β p ≠ 1 → p ∈ C')
    (hn : HasZeroNumber (fun r => (κ r.1).prod (κ' r.2))
      {r | (r.1 : S) ∈ A ∧ (r.2 : W) ∈ interior B}
      (fun r => f r.1 - g (β r.1) r.2) n) :
    HasZeroNumber (fun r => (κ r.1).prod (κ' r.2)) {r | (r.1 : S) ∈ A ∧ (r.2 : W) ∈ interior B}
      (fun r => acrossL (Θ (f r.1)).2 (D 0 (Θ (f r.1)).1)
        (Θ (f r.1) - blend Θ D g (β r.1) 1 r.2)) n := by
  have hint : IsOpen ((𝓡∂ 2).interior S) := (𝓡∂ 2).isOpen_interior (n := ∞) (by simp)
  have hint' : IsOpen ((𝓡∂ 4).interior W) := (𝓡∂ 4).isOpen_interior (n := ∞) (by simp)
  let a : S → R3 := fun p => (Θ (f p)).2
  let m : S → R3 := fun p => (Θ (f p)).1
  let v : S → R3 := fun p => D 0 (m p)
  let d : S → R3 := fun p => D (β p) (m p)
  have hΘf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, R3 × R3) ∞ (Θ ∘ f) := h.isTube.contDiff.contMDiff.comp hf
  have ha : ContMDiff (𝓡∂ 2) 𝓘(ℝ, R3) ∞ a := contDiff_snd.contMDiff.comp hΘf
  have hm : ContMDiff (𝓡∂ 2) 𝓘(ℝ, R3) ∞ m := contDiff_fst.contMDiff.comp hΘf
  have hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, R3) ∞ v :=
    (h.contDiff.comp (contDiff_const.prodMk contDiff_id)).contMDiff.comp hm
  have hd : ContMDiff (𝓡∂ 2) 𝓘(ℝ, R3) ∞ d := h.contDiff.contMDiff.comp (hβ.prodMk_space hm)
  have hκκ' := hκ.isOrientedAtlas.prod hκ'.isOrientedAtlas
  let V : Set ((𝓡∂ 2).interior S × (𝓡∂ 4).interior W) :=
    {r | (r.1 : S) ∈ A ∧ (r.2 : W) ∈ interior B}
  have hV : IsOpen V := (hA.preimage (continuous_subtype_val.comp continuous_fst)).inter
    (isOpen_interior.preimage (continuous_subtype_val.comp continuous_snd))
  have hAc : ContMDiff (𝓡∂ 2) 𝓘(ℝ, R3 × R3 →L[ℝ] Room) ∞ fun p => acrossL (a p) (v p) :=
    (contDiff_acrossL.contMDiff.comp (ha.prodMk_space hv) :)
  have hg0 : Continuous fun r : (𝓡∂ 2).interior S × (𝓡∂ 4).interior W => g (β r.1) r.2 :=
    h.contMDiff.continuous.comp ((hβ.continuous.comp (continuous_subtype_val.comp
      continuous_fst)).prodMk (continuous_subtype_val.comp continuous_snd))
  -- coordinates along the threefold
  have h1 := hκκ'.hasZeroNumber_sub hV (F₁ := fun r => f r.1) (F₂ := fun r => g (β r.1) r.2)
    (A := fun r => acrossL (a r.1) (v r.1)) (s := 1) h.isTube.isOpen h.isTube.contDiff.contDiffOn
    (fun r _ => smoothAt_fst hκ κ' hf r) hg0.continuousOn (fun r hr => hAO hr.1)
    (fun r hr => hB.mem_tube r.2 (interior_subset hr.2) _ (hβ01 r.1))
    (fun r _ => smoothAt_fst hκ κ' hAc r)
    (fun r hr => sign_pos (h.isTube.det_acrossL_pos (hAO hr.1) (hne r.1 hr.1 r.1.2))) one_ne_zero
    (fun r hr h0 => ?_) hn
  swap
  · exact h.isTube.injOn (hAO hr.1) (hB.mem_tube r.2 (interior_subset hr.2) _ (hβ01 r.1))
      (sub_eq_zero.1 (acrossL_injective (hne r.1 hr.1 r.1.2) (h0.trans (map_zero _).symm)))
  -- the motion into half-lines
  let H : ℝ → (𝓡∂ 2).interior S × (𝓡∂ 4).interior W → Room := fun u r =>
    acrossL (a r.1) (v r.1) (Θ (f r.1) - blend Θ D g (β r.1) u r.2)
  have hp : Continuous fun q : ℝ × (𝓡∂ 2).interior S × (𝓡∂ 4).interior W => (q.2.1 : S) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hw : Continuous fun q : ℝ × (𝓡∂ 2).interior S × (𝓡∂ 4).interior W => (q.2.2 : W) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have hH : Continuous fun q : ℝ × (𝓡∂ 2).interior S × (𝓡∂ 4).interior W => H q.1 q.2 :=
    ((hAc.continuous.comp hp).clm_apply ((hΘf.continuous.comp hp).sub
      (h.continuous_blend.comp (((hβ.continuous.comp hp).prodMk continuous_fst).prodMk hw))) :)
  have hH0 : ∀ r ∈ V, ∀ u, H u r = 0 → Θ (f r.1) = blend Θ D g (β r.1) u r.2 := fun r hr u h0 =>
    sub_eq_zero.1 (acrossL_injective (hne r.1 hr.1 r.1.2) (h0.trans (map_zero _).symm))
  have h2 := hκκ'.hasZeroNumber_of_homotopy (Ω := univ ×ˢ V) (F := H) (isOpen_univ.prod hV)
    hH.continuousOn ?_ (n := n) ?_
  rotate_left
  · have h3 : IsEmbedding fun q : ℝ × (𝓡∂ 2).interior S × (𝓡∂ 4).interior W =>
        (q.1, (q.2.1 : S), (q.2.2 : W)) :=
      IsEmbedding.id.prodMap (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal)
    rw [h3.isInducing.isCompact_iff]
    have h4 : IsClosed {x : ℝ × S × W | Θ (f x.2.1) = blend Θ D g (β x.2.1) x.1 x.2.2} :=
      isClosed_eq (hΘf.continuous.comp (continuous_fst.comp continuous_snd))
        (h.continuous_blend.comp (((hβ.continuous.comp (continuous_fst.comp continuous_snd)).prodMk
          continuous_fst).prodMk (continuous_snd.comp continuous_snd)))
    convert ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (hC'.prod hB.isCompact)).inter_right h4
      using 1
    ext x
    constructor
    · rintro ⟨q, ⟨⟨-, hq⟩, hq1, hq0⟩, rfl⟩
      have h5 := hH0 q.2 hq _ hq0
      obtain ⟨-, h6, h7⟩ := hin q.2.1 hq.1 q.2.1.2 ((β q.2.1, q.1), q.2.2)
        ⟨⟨hβ01 _, hq1⟩, interior_subset hq.2⟩ h5
      exact ⟨⟨hq1, hβC _ hq.1 q.2.1.2 h6 h7, interior_subset hq.2⟩, h5⟩
    · rintro ⟨⟨hx1, hx2, hx3⟩, hx⟩
      obtain ⟨hxA, hxi⟩ := hC'A hx2
      obtain ⟨⟨h5, h6⟩, -⟩ := hin _ hxA hxi ((β x.2.1, x.1), x.2.2) ⟨⟨hβ01 _, hx1⟩, hx3⟩ hx
      refine ⟨(x.1, ⟨x.2.1, hxi⟩, ⟨x.2.2, h6⟩), ⟨⟨trivial, hxA, h5⟩, hx1, ?_⟩, rfl⟩
      show acrossL _ _ (Θ (f x.2.1) - blend Θ D g (β x.2.1) x.1 x.2.2) = 0
      rw [show Θ (f x.2.1) = _ from hx, sub_self, map_zero]
  · rw [SignType.coe_one, one_mul] at h1
    simpa [H, blend_zero] using h1
  have h2 : HasZeroNumber (fun r : (𝓡∂ 2).interior S × (𝓡∂ 4).interior W =>
      (κ r.1).prod (κ' r.2)) V (H 1) n := by simpa using h2
  exact h2

/-- **The hits with half-lines** are the points where the surface has their direction. -/
theorem IsBlock.eq_neg_of_model [Nonempty ((𝓡∂ 4).interior W)]
    (hon : ∀ p ∈ A, p ∈ (𝓡∂ 2).interior S → ∀ l > 0,
      D (β p) (Θ (f p)).1 = l • (Θ (f p)).2 → ∃ w ∈ interior B ∩ (𝓡∂ 4).interior W,
        sheetCoord Θ (D 0) (g 0 w) = stacked (l⁻¹, (Θ (f p)).1))
    {z : S → R2} (hz : ∀ p ∈ A, p ∈ (𝓡∂ 2).interior S → ∃ c₁ > 0, ∃ c₂ > 0,
      z p = !₂[c₁ * ⟪D (β p) (Θ (f p)).1,
          cross (cross (Θ (f p)).2 (D 0 (Θ (f p)).1)) (Θ (f p)).2⟫_ℝ,
        c₂ * ⟪D (β p) (Θ (f p)).1, cross (Θ (f p)).2 (D 0 (Θ (f p)).1)⟫_ℝ])
    (hzc : ContinuousOn z A)
    (hn : HasZeroNumber (fun r => (κ r.1).prod (κ' r.2))
      {r | (r.1 : S) ∈ A ∧ (r.2 : W) ∈ interior B}
      (fun r => acrossL (Θ (f r.1)).2 (D 0 (Θ (f r.1)).1)
        (Θ (f r.1) - blend Θ D g (β r.1) 1 r.2)) n)
    (hn' : HasZeroNumber κ {p | (p : S) ∈ A ∧ 0 < ⟪D (β p) (Θ (f p)).1, (Θ (f p)).2⟫_ℝ}
      (fun p => z p) n') : n = -n' := by
  let a : S → R3 := fun p => (Θ (f p)).2
  let m : S → R3 := fun p => (Θ (f p)).1
  let v : S → R3 := fun p => D 0 (m p)
  let d : S → R3 := fun p => D (β p) (m p)
  have hΘf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, R3 × R3) ∞ (Θ ∘ f) := h.isTube.contDiff.contMDiff.comp hf
  have ha : ContMDiff (𝓡∂ 2) 𝓘(ℝ, R3) ∞ a := contDiff_snd.contMDiff.comp hΘf
  have hm : ContMDiff (𝓡∂ 2) 𝓘(ℝ, R3) ∞ m := contDiff_fst.contMDiff.comp hΘf
  have hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, R3) ∞ v :=
    (h.contDiff.comp (contDiff_const.prodMk contDiff_id)).contMDiff.comp hm
  have hd : ContMDiff (𝓡∂ 2) 𝓘(ℝ, R3) ∞ d := h.contDiff.contMDiff.comp (hβ.prodMk_space hm)
  have hκκ' := hκ.isOrientedAtlas.prod hκ'.isOrientedAtlas
  let V : Set ((𝓡∂ 2).interior S × (𝓡∂ 4).interior W) :=
    {r | (r.1 : S) ∈ A ∧ (r.2 : W) ∈ interior B}
  have hV : IsOpen V := (hA.preimage (continuous_subtype_val.comp continuous_fst)).inter
    (isOpen_interior.preimage (continuous_subtype_val.comp continuous_snd))
  let H : (𝓡∂ 2).interior S × (𝓡∂ 4).interior W → Room := fun r =>
    acrossL (a r.1) (v r.1) (Θ (f r.1) - blend Θ D g (β r.1) 1 r.2)
  have hAc : ContMDiff (𝓡∂ 2) 𝓘(ℝ, R3 × R3 →L[ℝ] Room) ∞ fun p => acrossL (a p) (v p) :=
    (contDiff_acrossL.contMDiff.comp (ha.prodMk_space hv) :)
  have hp : Continuous fun r : (𝓡∂ 2).interior S × (𝓡∂ 4).interior W => (r.1 : S) :=
    continuous_subtype_val.comp continuous_fst
  have hw : Continuous fun r : (𝓡∂ 2).interior S × (𝓡∂ 4).interior W => (r.2 : W) :=
    continuous_subtype_val.comp continuous_snd
  have hH : Continuous H := ((hAc.continuous.comp hp).clm_apply ((hΘf.continuous.comp hp).sub
    (h.continuous_blend.comp (((hβ.continuous.comp hp).prodMk continuous_const).prodMk hw))) :)
  -- only points with the direction of the chain matter
  let A' : Set ((𝓡∂ 2).interior S) := {p | (p : S) ∈ A ∧ 0 < ⟪d p, a p⟫_ℝ}
  let B' : Set ((𝓡∂ 4).interior W) := {w | (w : W) ∈ interior B}
  have hda : Continuous fun p => ⟪d p, a p⟫_ℝ := hd.continuous.inner ha.continuous
  have hA' : IsOpen A' :=
    (hA.inter (isOpen_lt continuous_const hda)).preimage continuous_subtype_val
  have hB' : IsOpen B' := isOpen_interior.preimage continuous_subtype_val
  have hq : ∀ w ∈ B', 0 < sheetCoord Θ (D 0) (g 0 w) 0 := fun w hw =>
    hB.pos w (interior_subset hw) w.2
  have h3 := hκκ'.hasZeroNumber_of_subset hV (hA'.prod hB') hH.continuousOn hH.continuousOn hn
    (fun r hr h0 => ⟨⟨hr.1, ?_⟩, hr.2⟩) (fun r hr _ => ⟨hr.1.1, hr.2⟩) fun _ _ => rfl
  swap
  · have h4 : Θ (f r.1) = blend Θ D g (β r.1) 1 r.2 :=
      sub_eq_zero.1 (acrossL_injective (hne r.1 hr.1 r.1.2) (h0.trans (map_zero _).symm))
    rw [blend_one] at h4
    have h5 : m r.1 = (Θ (g 0 r.2)).1 := (congrArg Prod.fst h4 :)
    have h6 : a r.1 = sheetCoord Θ (D 0) (g 0 r.2) 0 • d r.1 := by
      refine (congrArg Prod.snd h4).trans ?_
      rw [← h5]
    rw [h6, inner_smul_right]
    refine mul_pos (hq r.2 hr.2) (real_inner_self_pos.2 fun h7 => hne r.1 hr.1 r.1.2 ?_)
    show cross (a r.1) (v r.1) = 0
    rw [h6, h7, smul_zero]
    ext i
    fin_cases i <;> simp [cross]
  -- the model
  let ψ : S → R4 := fun p => stacked (⟪a p, a p⟫_ℝ / ⟪d p, a p⟫_ℝ, m p)
  let ψ₀ : W → R4 := fun w => sheetCoord Θ (D 0) (g 0 w)
  let R : (𝓡∂ 2).interior S × (𝓡∂ 4).interior W → Room := fun r => (z r.1, ψ₀ r.2 - ψ r.1)
  have hψ₀ : ContMDiff (𝓡∂ 4) 𝓘(ℝ, R4) ∞ ψ₀ := h.contMDiff_sheetCoord
  have hψ : ∀ p : S, 0 < ⟪d p, a p⟫_ℝ → ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, R4) ∞ ψ p := fun p hp =>
    contMDiffAt_hit (ha p) (hd p) (hm p) hp
  have hR : ContinuousOn R (A' ×ˢ B') := fun r hr => ContinuousAt.continuousWithinAt <|
    (ContinuousAt.comp (g := z) (f := fun r : (𝓡∂ 2).interior S × (𝓡∂ 4).interior W => (r.1 : S))
      (hzc.continuousAt (hA.mem_nhds hr.1.1)) hp.continuousAt).prodMk
      ((hψ₀.continuous.comp hw).continuousAt.sub (ContinuousAt.comp (g := ψ)
        (f := fun r : (𝓡∂ 2).interior S × (𝓡∂ 4).interior W => (r.1 : S))
          (hψ r.1 hr.1.2).continuousAt hp.continuousAt))
  have hRH : ∀ r ∈ A' ×ˢ B', ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • H r + t • R r = 0 ↔
      (Θ (g 0 r.2)).1 = m r.1 ∧ ⟪d r.1, cross (cross (a r.1) (v r.1)) (a r.1)⟫_ℝ = 0 ∧
        ⟪d r.1, cross (a r.1) (v r.1)⟫_ℝ = 0 ∧
          sheetCoord Θ (D 0) (g 0 r.2) 0 * ⟪d r.1, a r.1⟫_ℝ = ⟪a r.1, a r.1⟫_ℝ := by
    intro r hr t ht
    exact segment_blend_eq_zero_iff (hq r.2 hr.2) (hz r.1 hr.1.1 r.1.2) ht hr.1.2
  have h4 := hκκ'.hasZeroNumber_of_segment (g := R) (hA'.prod hB') hH.continuousOn hR h3
    fun r hr t ht => ?_
  swap
  · rw [hRH r hr t ht, ← hRH r hr 0 (left_mem_Icc.2 zero_le_one), sub_zero, one_smul, zero_smul,
      add_zero]
  have h5 := hκ.isOrientedAtlas.hasZeroNumber_graph (V := A') (V' := B') (ψ := fun p => ψ p)
    (ψ₀ := fun w => ψ₀ w) (s := -1) hκ'.isOrientedAtlas hA' hB'
    (fun p hp => ContinuousAt.continuousWithinAt (ContinuousAt.comp (g := z)
      (hzc.continuousAt (hA.mem_nhds hp.1)) continuous_subtype_val.continuousAt))
    (fun p hp => hκ.smoothAt (hψ p hp.2)) (fun w _ => hκ'.smoothAt (hψ₀ w))
    (fun w hw => ((hκ'.jacobianSign_eq (hψ₀ w)).2 (hB.preservesAt w (interior_subset hw))).trans
      SignType.coe_neg_one.symm)
    (by decide) (fun w hw w' hw' h => Subtype.ext (hB.injOn (interior_subset hw)
      (interior_subset hw') h)) (fun p hp h0 => ?_) hn'
  swap
  · obtain ⟨c₁, hc₁, c₂, hc₂, h6⟩ := hz p hp.1 p.2
    have h7 := congrArg (fun x : R2 => x 0) (h0.symm.trans h6)
    have h8 := congrArg (fun x : R2 => x 1) (h0.symm.trans h6)
    have h9 := eq_smul_of_inner (hne p hp.1 p.2) ((mul_eq_zero.1 h7.symm).resolve_left hc₁.ne')
      ((mul_eq_zero.1 h8.symm).resolve_left hc₂.ne')
    have h10 : a p ≠ 0 := fun h10 => (hp.2.trans_eq (by rw [h10, inner_zero_right])).false
    obtain ⟨w, hw, hw'⟩ := hon p hp.1 p.2 _ (div_pos hp.2 (real_inner_self_pos.2 h10)) h9
    rw [inv_div] at hw'
    exact ⟨⟨w, hw.2⟩, hw.1, hw'⟩
  have h6 := hκκ'.hasZeroNumber_unique (hA'.prod hB') hR h4 h5
  simpa using h6

end Count

end BareCurves
