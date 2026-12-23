/-
An atlas of star charts can be squeezed into every neighbourhood of the surface.
-/
import Canon.Lemmas.Clasper.AtlasSqueeze.Pieces
import Canon.Lemmas.Clasper.HeightSqueeze
import Canon.Lemmas.Clasper.IncidenceGraph

/-!
# Squeezing an atlas of star charts into a neighbourhood of the surface

Composing every star chart with the squeeze of its domain and with a contraction of the heights
gives an atlas of the same decomposed surface, with the same incidences and twists, whose charts
map their domains into a given open set that contains the surface.

## Main results

* `Clasper.isAtlas_comp_squeezeChart`: squeezed maps form an atlas if they satisfy its laws at
  squeezed points.
* `Clasper.IsAtlas.comp_squeezePlane`: the squeezed charts form an atlas.
* `Clasper.IsAtlas.exists_isAtlas_subset_eqOn`: an atlas inside every open set containing the
  surface, with the same star charts on the stars.
* `Clasper.IsAtlas.exists_isAtlas_subset`: an atlas inside every open set containing the surface.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

variable {nl nd nn ne : ℕ}

/-- The slots at which a constituent has a band: every slot of a node, slot `0` of a leaf and of
a disk-leaf. -/
def bandSlots : Fin nl ⊕ Fin nd ⊕ Fin nn → Fin 3 → Bool :=
  Sum.elim (fun _ k => decide (k = 0))
    (Sum.elim (fun _ k => decide (k = 0)) fun _ _ => true)

/-- Whether a constituent has a hole: it is a leaf. -/
def hasHole : Fin nl ⊕ Fin nd ⊕ Fin nn → Bool :=
  Sum.elim (fun _ => true) fun _ => false

/-- The squeeze of the chart domain of a constituent. -/
def squeezeChart (η : ℝ) (c : Fin nl ⊕ Fin nd ⊕ Fin nn) : ℝ × ℂ → ℝ × ℂ :=
  squeezePlane η (hasHole c) (bandSlots c)

/-- The slot of a place has a band. -/
theorem bandSlots_endSlot (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) :
    bandSlots (endConstituent x) (endSlot x) = true := by
  rcases x with l | d | ⟨v, k⟩ <;> rfl

/-- Every slot with a band is the slot of a place. -/
theorem exists_place_of_bandSlots {c : Fin nl ⊕ Fin nd ⊕ Fin nn} {k : Fin 3}
    (h : bandSlots c k = true) : ∃ x, endConstituent x = c ∧ endSlot x = k := by
  rcases c with l | d | v
  · obtain rfl : k = 0 := of_decide_eq_true h
    exact ⟨Sum.inl l, rfl, rfl⟩
  · obtain rfl : k = 0 := of_decide_eq_true h
    exact ⟨Sum.inr (Sum.inl d), rfl, rfl⟩
  · exact ⟨Sum.inr (Sum.inr (v, k)), rfl, rfl⟩

/-- What the squeeze uses about a point of a chart domain. -/
theorem chartDomain_cases {c : Fin nl ⊕ Fin nd ⊕ Fin nn} {p : ℝ × ℂ} (hp : p ∈ chartDomain c) :
    p ∈ nodeDomain ∧ (‖p.2‖ < 3 ∨ ∃ k, bandSlots c k = true ∧ slotRotInv k p ∈ stdStrip) ∧
      (hasHole c = true → p.2 ≠ 0) := by
  have h0 : slotRotInv 0 p = p := by simp [slotRotInv, slotDir_zero]
  have hsub : p ∈ diskLeafDomain → p ∈ nodeDomain ∧
      (‖p.2‖ < 3 ∨ slotRotInv 0 p ∈ stdStrip) := fun h => by
    rcases h with h | h
    · exact ⟨Or.inl h, Or.inl h.2⟩
    · exact ⟨Or.inr (mem_iUnion.2 ⟨0, (mem_slotRot_image 0).2 (by rwa [h0])⟩),
        Or.inr (by rwa [h0])⟩
  rcases c with l | d | v
  · obtain ⟨h1, h2⟩ := hp
    obtain ⟨a, b⟩ := hsub h1
    refine ⟨a, b.imp id fun h => ⟨0, rfl, h⟩, fun _ e => ?_⟩
    rw [e, norm_zero] at h2
    norm_num at h2
  · obtain ⟨a, b⟩ := hsub hp
    exact ⟨a, b.imp id fun h => ⟨0, rfl, h⟩, by simp [hasHole]⟩
  · refine ⟨hp, ?_, by simp [hasHole]⟩
    rcases hp with h | h
    · exact Or.inl h.2
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exact Or.inr ⟨k, rfl, (mem_slotRot_image k).1 hk⟩

variable {η : ℝ}

/-- The squeeze preserves every chart domain. -/
theorem squeezeChart_mem (hη : 0 < η) (hη' : η ≤ 1 / 200) {c : Fin nl ⊕ Fin nd ⊕ Fin nn}
    {p : ℝ × ℂ} (hp : p ∈ chartDomain c) : squeezeChart η c p ∈ chartDomain c := by
  have hn := (chartDomain_cases hp).1
  obtain ⟨h1, h2, h3⟩ :=
    squeezePlane_mem (inner := hasHole c) (band := bandSlots c) hη hη' hn
  rcases c with l | d | v
  · exact ⟨h2 hp.1, h3 rfl hp.2⟩
  · exact h2 hp
  · exact h1

/-- The squeeze fixes the standard star of a constituent. -/
theorem squeezeChart_of_mem_stdStar (hη : 0 < η) (hη' : η ≤ 1 / 200)
    {c : Fin nl ⊕ Fin nd ⊕ Fin nn} {p : ℝ × ℂ} (hp : p ∈ stdStar c) : squeezeChart η c p = p := by
  refine squeezePlane_of_mem_piece hη hη' ?_
  rcases hp with hp | hp
  · left
    rcases c with l | d | v
    · exact ⟨hp.1, fun _ => hp.2⟩
    · exact ⟨hp, by simp [hasHole]⟩
    · exact ⟨hp, by simp [hasHole]⟩
  · obtain ⟨⟨x, rfl⟩, hx⟩ := mem_iUnion.1 hp
    exact Or.inr ⟨endSlot x, bandSlots_endSlot x, (mem_slotRot_image _).1 hx⟩

/-- The move of the band commutes with the symmetries of the band where charts overlap. -/
theorem bandMove_stdFlip (b : Bool) {q : ℝ × ℂ} (h1 : 31 / 20 ≤ q.2.re)
    (h2 : q.2.re ≤ 26 / 5 - 31 / 20) :
    bandMove η (stdFlip b q) = stdFlip b (bandMove η q) := by
  have hre : (stdFlip b q).2.re = 26 / 5 - q.2.re := by
    cases b <;> simp [stdFlip]
  have him : (stdFlip b q).2.im = if b then q.2.im else -q.2.im := by
    cases b <;> simp [stdFlip]
  have e : ∀ y, sideMove η (26 / 5 - q.2.re) y = sideMove η q.2.re y := fun y => by
    rw [sideMove, sideMove, zoneWeight_of_ge h1, zoneWeight_of_ge (by linarith), sideBound_flip]
  have hodd : ∀ y, sideMove η q.2.re (-y) = -sideMove η q.2.re y := fun y => by
    rw [sideMove, sideMove, capBetween_neg]
    ring
  refine prod_complex_ext ?_ ?_ ?_
  · cases b <;> simp [stdFlip, bandMove]
  · cases b <;> simp [stdFlip, bandMove]
  · have e1 : (bandMove η (stdFlip b q)).2.im =
        sideMove η (stdFlip b q).2.re (stdFlip b q).2.im := updIm_snd_im _ _
    rw [e1, hre, him, e]
    cases b
    · simp [stdFlip, bandMove, hodd]
    · simp [stdFlip, bandMove]

/-- Over the box of a band the squeeze is the move of the band. -/
theorem squeezeChart_slotRot (hη : 0 < η) (hη' : η ≤ 1 / 200)
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) {q : ℝ × ℂ} (hq : q ∈ stdOverlap) :
    squeezeChart η (endConstituent x) (slotRot (endSlot x) q) =
      slotRot (endSlot x) (bandMove η q) := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  have hn : slotRot (endSlot x) q ∈ nodeDomain :=
    Or.inr (mem_iUnion.2 ⟨endSlot x, mem_image_of_mem _ ⟨h1, by linarith, h3, h4⟩⟩)
  rw [squeezeChart, squeezePlane_of_lt hη hη' hn (k := endSlot x)
    (by rw [slotRotInv_slotRot]; linarith), squeezeAt, slotRotInv_slotRot, bandSlots_endSlot,
    slotMove]
  simp

/-- The move of the band maps the box into itself. -/
theorem bandMove_mem_stdOverlap (hη : 0 < η) (hη' : η ≤ 1 / 200) {q : ℝ × ℂ}
    (hq : q ∈ stdOverlap) : bandMove η q ∈ stdOverlap := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [bandMove] using h1
  · simpa [bandMove] using h2
  · simpa [bandMove] using h3
  · have e : (bandMove η q).2.im = sideMove η q.2.re q.2.im := updIm_snd_im _ _
    rw [e]
    exact (abs_sideMove_le hη hη' _ _).trans_lt h4

/-- A point of a chart domain that the squeeze moves into the box of a band comes from the zone
of that band. -/
theorem exists_preimage_of_squeezeChart_eq (hη : 0 < η) (hη' : η ≤ 1 / 200)
    {c : Fin nl ⊕ Fin nd ⊕ Fin nn} {x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3}
    (hx : endConstituent x = c) {p q : ℝ × ℂ} (hp : p ∈ chartDomain c) (hq : q ∈ stdOverlap)
    (h : squeezeChart η c p = slotRot (endSlot x) q) :
    bandMove η (slotRotInv (endSlot x) p) = q ∧
      (13 / 5 ≤ q.2.re → |(slotRotInv (endSlot x) p).2.im| < 11 / 5) := by
  subst hx
  obtain ⟨hn, -, -⟩ := chartDomain_cases hp
  set k := endSlot x
  have hxq : 8 / 5 < q.2.re := lt_trans (by norm_num) hq.2.1
  have hk : 8 / 5 < (slotRotInv k p).2.re := by
    by_contra hlt
    by_cases hz : ∃ j, 8 / 5 < (slotRotInv j p).2.re
    · obtain ⟨j, hj⟩ := hz
      have hjk : j ≠ k := fun e => hlt (e ▸ hj)
      have h1 : squeezeAt η (bandSlots (endConstituent x)) j p = slotRot k q := by
        rw [← h, squeezeChart, squeezePlane_of_lt hη hη' hn hj]
      have h2 := re_slotRotInv_le_of_ne
        (squeezeAt_mem (band := bandSlots (endConstituent x)) (k := j) hη hη' hn).1 hjk.symm (by
          rw [slotRotInv_squeezeAt]
          exact (lt_re_slotMove_iff hη _ _ (by norm_num)).2 (by linarith))
      rw [h1, slotRotInv_slotRot] at h2
      linarith
    · simp only [not_exists, not_lt] at hz
      have h2 := re_squeezePlane_le (inner := hasHole (endConstituent x))
        (band := bandSlots (endConstituent x)) hη hη' hn hz k
      rw [show squeezePlane η (hasHole (endConstituent x)) (bandSlots (endConstituent x)) p =
        slotRot k q from h, slotRotInv_slotRot] at h2
      linarith
  have h1 : bandMove η (slotRotInv k p) = q := by
    rw [squeezeChart, squeezePlane_of_lt hη hη' hn hk, squeezeAt, bandSlots_endSlot] at h
    exact slotRot_injective k (by simpa [slotMove] using h)
  refine ⟨h1, fun hre => ?_⟩
  have hre' : (slotRotInv k p).2.re = q.2.re := by
    rw [← h1]
    exact (updIm_snd_re _ _).symm
  rcases mem_disc_or_strip_of_lt_re hn (show 3 / 2 < (slotRotInv k p).2.re by linarith) with h3 | h3
  · have h5 : Complex.normSq p.2 < 9 := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg p.2]
    rw [normSq_eq_slot k, hre'] at h5
    nlinarith [abs_nonneg (slotRotInv k p).2.im, sq_abs (slotRotInv k p).2.im]
  · exact h3.2.2.2

/-- The standard star lies in the plane of height zero. -/
theorem fst_eq_zero_of_mem_stdStar {c : Fin nl ⊕ Fin nd ⊕ Fin nn} {p : ℝ × ℂ}
    (hp : p ∈ stdStar c) : p.1 = 0 := by
  rcases hp with hp | hp
  · rcases c with l | d | v
    · exact hp.1.1
    · exact hp.1
    · exact hp.1
  · obtain ⟨x, q, hq, rfl⟩ := mem_iUnion.1 hp
    exact hq.1

section Atlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}
  {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- Two points of chart domains that an atlas with the incidences `ends` and the twists `twist` has
to identify: the same point of the same domain, or points in the boxes around one band. -/
def Matched (ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool) (twist : Fin ne → Bool)
    (c c' : Fin nl ⊕ Fin nd ⊕ Fin nn) (p p' : ℝ × ℂ) : Prop :=
  (c = c' ∧ p = p') ∨
    ∃ x y, x ≠ y ∧ (ends x).1 = (ends y).1 ∧ endConstituent x = c ∧ endConstituent y = c' ∧
      ∃ q ∈ stdOverlap, p = slotRot (endSlot x) q ∧
        p' = slotRot (endSlot y) (stdFlip (twist (ends x).1) q)

/-- **Squeezed maps as an atlas.**  For maps of the chart domains to form an atlas after the squeeze
of the domains, the laws of an atlas need only hold at squeezed points. -/
theorem isAtlas_comp_squeezeChart (hη : 0 < η) (hη' : η ≤ 1 / 200)
    (hsm : ∀ c, ∀ p ∈ chartDomain c,
      ContMDiffAt 𝓘(ℝ, ℝ × ℂ) I ∞ (χ c) (squeezeChart η c p))
    (hint : ∀ c, ∀ p ∈ chartDomain c, χ c (squeezeChart η c p) ∈ I.interior M ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).PreservesAt o (χ c) (squeezeChart η c p))
    (hleaf : ∀ l, leaf l = χ (Sum.inl l) '' stdAnnulus)
    (hdisk : ∀ d, diskLeaf d = χ (Sum.inr (Sum.inl d)) '' stdDisc)
    (hnode : ∀ v, node v = χ (Sum.inr (Sum.inr v)) '' stdDisc)
    (hedge : ∀ x, edge (ends x).1 = χ (endConstituent x) '' (slotRot (endSlot x) '' stdBand))
    (hinj : ∀ c c' p p', p ∈ chartDomain c → p' ∈ chartDomain c' →
      (χ c (squeezeChart η c p) = χ c' (squeezeChart η c' p') ↔
        Matched ends twist c c' (squeezeChart η c p) (squeezeChart η c' p')))
    (hγl : ∀ l, ∀ p ∈ leafDomain,
      χ (Sum.inl l) (squeezeChart (nd := nd) (nn := nn) η (Sum.inl l) p) ∉ γ)
    (hγn : ∀ v, ∀ p ∈ nodeDomain,
      χ (Sum.inr (Sum.inr v)) (squeezeChart (nl := nl) (nd := nd) η (Sum.inr (Sum.inr v)) p) ∉ γ)
    (hγd : ∀ d, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧ ∀ p ∈ diskLeafDomain,
      χ (Sum.inr (Sum.inl d)) (squeezeChart (nl := nl) (nn := nn) η (Sum.inr (Sum.inl d)) p) ∈ γ ↔
        (squeezeChart (nl := nl) (nn := nn) η (Sum.inr (Sum.inl d)) p).2 ∈ F) :
    IsAtlas o γ leaf diskLeaf node edge ends twist (fun c => χ c ∘ squeezeChart η c) := by
  have hmem : ∀ c : Fin nl ⊕ Fin nd ⊕ Fin nn, ∀ p ∈ chartDomain c,
      squeezeChart η c p ∈ chartDomain c := fun c p hp => squeezeChart_mem hη hη' hp
  have hsp : ∀ c : Fin nl ⊕ Fin nd ⊕ Fin nn, ∀ p ∈ chartDomain c,
      SmoothPosAt (squeezeChart η c) p := fun c p hp =>
    smoothPosAt_squeezePlane hη hη' (chartDomain_cases hp).1 (chartDomain_cases hp).2.2
  have hΦ : ∀ c : Fin nl ⊕ Fin nd ⊕ Fin nn, InjOn (squeezeChart η c) (chartDomain c) :=
    fun c p hp q hq e =>
      injOn_squeezePlane hη hη' (chartDomain_cases hp).1 (chartDomain_cases hq).1 e
  have hfix : ∀ c : Fin nl ⊕ Fin nd ⊕ Fin nn, ∀ p ∈ stdStar c, squeezeChart η c p = p :=
    fun c p hp => squeezeChart_of_mem_stdStar hη hη' hp
  refine ⟨fun c => ?_, fun c p hp => ⟨(hint c p hp).1, ?_⟩, fun l => ?_, fun d => ?_,
    fun v => ?_, fun x => ?_, fun c c' p p' hp hp' => ?_, fun l p hp => ?_, fun v p hp => ?_,
    fun d => ?_⟩
  · exact fun p hp => ((hsm c p hp).comp p (hsp c p hp).contMDiffAt).contMDiffWithinAt
  · exact Manifold.Orientation.PreservesAt.comp (hint c p hp).2 (hsp c p hp).preservesAt
      ((hsm c p hp).mdifferentiableAt (by simp))
      ((hsp c p hp).contMDiffAt.mdifferentiableAt (by simp))
  · rw [hleaf l]
    exact image_congr fun p hp => congrArg (χ (Sum.inl l)) (hfix (Sum.inl l) p (Or.inl hp)).symm
  · rw [hdisk d]
    exact image_congr fun p hp =>
      congrArg (χ (Sum.inr (Sum.inl d))) (hfix (Sum.inr (Sum.inl d)) p (Or.inl hp)).symm
  · rw [hnode v]
    exact image_congr fun p hp =>
      congrArg (χ (Sum.inr (Sum.inr v))) (hfix (Sum.inr (Sum.inr v)) p (Or.inl hp)).symm
  · rw [hedge x]
    exact image_congr fun p hp => congrArg (χ (endConstituent x))
      (hfix _ p (Or.inr (mem_iUnion.2 ⟨⟨x, rfl⟩, hp⟩))).symm
  · show χ c (squeezeChart η c p) = χ c' (squeezeChart η c' p') ↔ _
    rw [hinj c c' p p' hp hp', Matched]
    refine or_congr ⟨?_, ?_⟩ (exists_congr fun x => exists_congr fun y => and_congr_right
      fun _ => and_congr_right fun _ => and_congr_right fun hx => and_congr_right fun hy => ?_)
    · rintro ⟨rfl, e⟩
      exact ⟨rfl, hΦ c hp hp' e⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    constructor
    · rintro ⟨q, hq, e, e'⟩
      have hq' := stdOverlap_stdFlip_mem (twist (ends x).1) hq
      obtain ⟨a1, a2⟩ := exists_preimage_of_squeezeChart_eq hη hη' hx hp hq e
      obtain ⟨b1, b2⟩ := exists_preimage_of_squeezeChart_eq hη hη' hy hp' hq' e'
      set u := slotRotInv (endSlot x) p with hu
      have hre : u.2.re = q.2.re := by rw [← a1]; exact (updIm_snd_re _ _).symm
      have hfst : u.1 = q.1 := by rw [← a1]; rfl
      have hu' : slotRotInv (endSlot y) p' = stdFlip (twist (ends x).1) u := by
        refine slotMove_injective hη hη' true ?_
        show bandMove η _ = bandMove η _
        rw [b1, ← a1, bandMove_stdFlip _ (by linarith [hq.2.1]) (by linarith [hq.2.2.1])]
      have him : |u.2.im| < 11 / 5 := by
        rcases le_total (13 / 5) q.2.re with hc | hc
        · exact a2 hc
        · have h1 := b2 (by
            cases twist (ends x).1 <;> simp [stdFlip] <;> linarith)
          rw [hu'] at h1
          cases htw : twist (ends x).1 <;> simp [htw, stdFlip] at h1 <;> linarith
      refine ⟨u, ⟨by rw [hfst]; exact hq.1, by rw [hre]; exact hq.2.1,
        by rw [hre]; exact hq.2.2.1, him⟩, ?_, ?_⟩
      · rw [hu, slotRot_slotRotInv]
      · rw [← hu', slotRot_slotRotInv]
    · rintro ⟨q, hq, rfl, rfl⟩
      refine ⟨bandMove η q, bandMove_mem_stdOverlap hη hη' hq, ?_, ?_⟩
      · rw [← hx, squeezeChart_slotRot hη hη' x hq]
      · rw [← hy, squeezeChart_slotRot hη hη' y (stdOverlap_stdFlip_mem _ hq),
          bandMove_stdFlip _ (by linarith [hq.2.1]) (by linarith [hq.2.2.1])]
  · exact hγl l p hp
  · exact hγn v p hp
  · obtain ⟨F, hF, hFγ⟩ := hγd d
    refine ⟨F, hF, fun p hp => (hFγ p hp).trans ?_⟩
    set c : Fin nl ⊕ Fin nd ⊕ Fin nn := Sum.inr (Sum.inl d)
    have hfst : (squeezeChart η c p).1 = p.1 := squeezePlane_fst p
    constructor
    · intro hF'
      have hnorm := hF _ hF'
      have hh : |p.1| < 1 := abs_fst_lt_one_of_mem_chartDomain c hp
      let z : ℝ × ℂ := (p.1, (squeezeChart η c p).2)
      have hz : z ∈ chartDomain c := Or.inl ⟨hh, hnorm.trans (by norm_num)⟩
      have hzz : squeezeChart η c z = z := squeezePlane_of_norm_lt hη hη' rfl hnorm
      have hzp : z = p := hΦ c hz hp (hzz.trans (Prod.ext hfst.symm rfl))
      exact (congrArg Prod.snd hzp) ▸ hF'
    · intro hF'
      show (squeezePlane η (hasHole c) (bandSlots c) p).2 ∈ F
      rw [squeezePlane_of_norm_lt hη hη' (inner := hasHole c) rfl (hF _ hF')]
      exact hF'

/-- **Squeezing an atlas in the planes.**  The star charts of an atlas composed with the squeezes
of their domains form an atlas of the same decomposed surface. -/
theorem IsAtlas.comp_squeezePlane (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (hη : 0 < η) (hη' : η ≤ 1 / 200) :
    IsAtlas o γ leaf diskLeaf node edge ends twist (fun c => χ c ∘ squeezeChart η c) := by
  obtain ⟨hsm, hint, hleaf, hdisk, hnode, hedge, hinj, hγl, hγn, hγd⟩ := h
  have hmem : ∀ c : Fin nl ⊕ Fin nd ⊕ Fin nn, ∀ p ∈ chartDomain c,
      squeezeChart η c p ∈ chartDomain c := fun c p hp => squeezeChart_mem hη hη' hp
  exact isAtlas_comp_squeezeChart hη hη'
    (fun c p hp => (hsm c).contMDiffAt ((isOpen_chartDomain c).mem_nhds (hmem c p hp)))
    (fun c p hp => hint c _ (hmem c p hp)) hleaf hdisk hnode hedge
    (fun c c' p p' hp hp' => hinj c c' _ _ (hmem c p hp) (hmem c' p' hp'))
    (fun l p hp => hγl l _ (hmem (Sum.inl l) p hp))
    (fun v p hp => hγn v _ (hmem (Sum.inr (Sum.inr v)) p hp)) fun d => (hγd d).imp fun F hF =>
      ⟨hF.1, fun p hp => hF.2 _ (hmem (Sum.inr (Sum.inl d)) p hp)⟩

/-- **An atlas inside every neighbourhood of the surface.**  If an open set `U` contains the
leaves, the disk-leaves, the nodes and the edges of an atlas of star charts, then the surface has
an atlas with the same incidences and twists whose charts map their domains into `U` and into
the neighbourhood covered by the given atlas, and agree with the given charts on the stars. -/
theorem IsAtlas.exists_isAtlas_subset_eqOn (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    {U : Set M} (hU : IsOpen U)
    (hsub : (⋃ l, leaf l) ∪ (⋃ d, diskLeaf d) ∪ (⋃ v, node v) ∪ (⋃ e, edge e) ⊆ U) :
    ∃ χ' : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M,
      IsAtlas o γ leaf diskLeaf node edge ends twist χ' ∧
      (∀ c, χ' c '' chartDomain c ⊆ U ∩ χ c '' chartDomain c) ∧
      ∀ c, EqOn (χ' c) (χ c) (stdStar c) := by
  have hW : ∀ c, IsOpen (chartDomain c ∩ χ c ⁻¹' U) := fun c =>
    (h.1 c).continuousOn.isOpen_inter_preimage (isOpen_chartDomain c) hU
  have hK : ∀ c, stdStar c ⊆ chartDomain c ∩ χ c ⁻¹' U := fun c p hp => by
    refine ⟨stdStar_subset_chartDomain c hp, hsub ?_⟩
    rw [← h.iUnion_image_stdStar]
    exact mem_iUnion.2 ⟨c, mem_image_of_mem _ hp⟩
  -- a width within which every star stays in the preimage of `U`
  have hev : ∀ c : Fin nl ⊕ Fin nd ⊕ Fin nn, ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∀ z ∈ stdStar c, ∀ u, dist u z ≤ 4 * η → u ∈ chartDomain c ∩ χ c ⁻¹' U := fun c => by
    obtain ⟨δ, hδ, hδs⟩ := (isCompact_stdStar c).exists_thickening_subset_open (hW c) (hK c)
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < δ / 4 by linarith)] with η hη z hz u hu
    exact hδs (Metric.mem_thickening_iff.2 ⟨z, hz, by linarith [hη.2]⟩)
  obtain ⟨η, hηev, hη0, hη1⟩ :=
    ((eventually_all.2 hev).and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 200 by norm_num))).exists
  have hη' : η ≤ 1 / 200 := hη1.le
  have hlt : ∀ t : ℝ, |t| < 1 → |η * t| < η := fun t ht => by
    rw [abs_mul, abs_of_pos hη0]
    exact mul_lt_of_lt_one_right hη0 ht
  have hA := (h.comp_squeezePlane hη0 hη').comp_heightMap
    (s := fun t => η * t) (contDiff_const.mul contDiff_id) (fun t => by ring)
    (fun a b hab => mul_lt_mul_of_pos_left hab hη0)
    (fun t => ⟨η, hη0, by simpa using (hasDerivAt_id t).const_mul η⟩)
    (fun t ht => (hlt t ht).trans (by linarith))
  refine ⟨_, hA, fun c => ?_, fun c p hp => ?_⟩
  swap
  · show χ c (squeezeChart η c (heightMap (fun t => η * t) p)) = χ c p
    have e : heightMap (fun t => η * t) p = p :=
      Prod.ext (by simp [heightMap, fst_eq_zero_of_mem_stdStar hp]) rfl
    rw [e, squeezeChart_of_mem_stdStar hη0 hη' hp]
  rintro _ ⟨p₀, hp₀, rfl⟩
  have ht : |p₀.1| < 1 := abs_fst_lt_one_of_mem_chartDomain c hp₀
  set p := heightMap (fun t => η * t) p₀ with hpdef
  have hp : p ∈ chartDomain c := mk_mem_chartDomain c hp₀ ((hlt _ ht).trans (by linarith))
  show χ c (squeezeChart η c p) ∈ U ∩ χ c '' chartDomain c
  set v := squeezeChart η c p with hv
  have hvm : v ∈ chartDomain c := squeezeChart_mem hη0 hη' hp
  refine ⟨?_, mem_image_of_mem _ hvm⟩
  have hh : |v.1| ≤ η := by
    rw [hv, squeezeChart, squeezePlane_fst]
    exact (hlt _ ht).le
  obtain ⟨hn, hband, hne⟩ := chartDomain_cases hp
  have hnear := squeezePlane_near hη0 hη' hn hband hne
  rw [show squeezePlane η (hasHole c) (bandSlots c) p = v from hv.symm] at hnear
  rcases hnear with ⟨z, hz0, hzK, hzd⟩ | ⟨k, hb, hov, hre, him⟩
  · have hz : z ∈ stdStar c := by
      rcases hzK with ⟨hz1, hz2⟩ | ⟨k, hb, hz1⟩
      · refine Or.inl ?_
        rcases c with l | d | w
        · exact ⟨hz1, hz2 rfl⟩
        · exact hz1
        · exact hz1
      · obtain ⟨x, rfl, rfl⟩ := exists_place_of_bandSlots hb
        exact Or.inr (mem_iUnion.2 ⟨⟨x, rfl⟩, (mem_slotRot_image _).2 hz1⟩)
    refine (hηev c z hz v ?_).2
    rw [Prod.dist_eq]
    refine max_le ?_ ?_
    · rw [hz0, Real.dist_eq, sub_zero]
      linarith
    · rw [dist_eq_norm]
      exact hzd
  · obtain ⟨x, hxc, rfl⟩ := exists_place_of_bandSlots hb
    set q := slotRotInv (endSlot x) v with hq
    set y := ends.symm ((ends x).1, !(ends x).2) with hy
    have hey : ends y = ((ends x).1, !(ends x).2) := ends.apply_symm_apply _
    have hxy : x ≠ y := fun e => by
      have h2 := congrArg Prod.snd ((congrArg ends e).trans hey)
      simp at h2
    set b := twist (ends x).1 with hb'
    have hq' := stdOverlap_stdFlip_mem b hov
    have hqr : (stdFlip b q).2.re = 26 / 5 - q.2.re := by cases b <;> simp [stdFlip]
    have hqi : |(stdFlip b q).2.im| = |q.2.im| := by cases b <;> simp [stdFlip]
    have hqh : |(stdFlip b q).1| = |q.1| := by cases b <;> simp [stdFlip]
    obtain ⟨z, hz1, hz2, hz3⟩ := exists_mem_stdDisc_near hη0 (endSlot y)
      (u := (stdFlip b q).2) (by rw [hqr]; linarith [hov.2.2.1]) (by rw [hqr]; linarith)
      (by rw [hqr, hqi]; exact him)
    have hz : z ∈ stdStar (endConstituent y) := by
      refine Or.inl ?_
      rcases endConstituent y with l | d | w
      · exact ⟨hz1, hz2⟩
      · exact hz1
      · exact hz1
    have hw : slotRot (endSlot y) (stdFlip b q) ∈
        chartDomain (endConstituent y) ∩ χ (endConstituent y) ⁻¹' U := by
      refine hηev (endConstituent y) z hz _ ?_
      rw [Prod.dist_eq]
      refine max_le ?_ ?_
      · show dist (stdFlip b q).1 z.1 ≤ 4 * η
        rw [hz1.1, Real.dist_eq, sub_zero, hqh]
        show |v.1| ≤ 4 * η
        linarith
      · rw [dist_eq_norm]
        show ‖slotDir (endSlot y) * (stdFlip b q).2 - z.2‖ ≤ 4 * η
        linarith
    have e : χ c v = χ (endConstituent y) (slotRot (endSlot y) (stdFlip b q)) :=
      (h.2.2.2.2.2.2.1 _ _ _ _ hvm hw.1).2 (Or.inr ⟨x, y, hxy, by rw [hey], hxc, rfl, q, hov,
        by rw [hq, slotRot_slotRotInv], rfl⟩)
    rw [e]
    exact hw.2

/-- **An atlas inside every neighbourhood of the surface.**  The atlas of
`Clasper.IsAtlas.exists_isAtlas_subset_eqOn`, without the comparison on the stars. -/
theorem IsAtlas.exists_isAtlas_subset (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    {U : Set M} (hU : IsOpen U)
    (hsub : (⋃ l, leaf l) ∪ (⋃ d, diskLeaf d) ∪ (⋃ v, node v) ∪ (⋃ e, edge e) ⊆ U) :
    ∃ χ' : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M,
      IsAtlas o γ leaf diskLeaf node edge ends twist χ' ∧
      ∀ c, χ' c '' chartDomain c ⊆ U ∩ χ c '' chartDomain c :=
  let ⟨χ', h', hχ', _⟩ := h.exists_isAtlas_subset_eqOn hU hsub
  ⟨χ', h', hχ'⟩

end Atlas

end Clasper
