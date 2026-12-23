/-
Surfaces made of round pieces and bands.
-/
import Canon.Lemmas.Clasper.RoundPiece.Orientation

/-!
# Surfaces made of round pieces and bands

A compact surface is described as a union of closed discs and annuli, its constituents, and of
rectangles, its edges, each attached along its two short sides to the outer edges of constituents.
All lie in a surface `F` without boundary, and are given by maps of the plane to `F`.

## Main definitions and results

* `Clasper.IsRoundSurface`: these surfaces.
* `Clasper.IsRoundSurface.exists_pieceMaps`: the standard pieces in the constituents.
-/

open Set Function Filter Metric Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

variable {nl nd nn ne : ℕ} {F : Type*} [TopologicalSpace F] [ChartedSpace ℂ F]

/-- The rectangle `0 ≤ Re w ≤ 1`, `|Im w| ≤ 1`; its short sides lie on the lines `Re w = 0` and
`Re w = 1`. -/
def roundBand : Set ℂ := {w | 0 ≤ w.re ∧ w.re ≤ 1 ∧ |w.im| ≤ 1}

/-- The rectangle turned so that the end `b` lies on the line `Re w = 0`. -/
def flipRect (b : Bool) (w : ℂ) : ℂ := cond b (1 - w) w

/-- The maps `ψ c` and `β e` of the plane to the surface `F` embed the round pieces and the
rectangles, which make up a compact surface.

* The maps are local diffeomorphisms at the points of the pieces and of the rectangles; the pieces
  are disjoint, and so are the rectangles.
* A rectangle is attached along its two short sides to outer edges of pieces, those which `ends`
  assigns to it, and apart from this it does not meet the pieces. -/
structure IsRoundSurface (ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool)
    (ψ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℂ → F) (β : Fin ne → ℂ → F) : Prop where
  /-- The pieces are embedded smoothly. -/
  piece_diffeo : ∀ c, ∀ ζ ∈ roundPiece c, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (ψ c) ζ
  /-- The pieces are embedded, and disjoint. -/
  piece_inj : ∀ c c', ∀ ζ ∈ roundPiece c, ∀ ζ' ∈ roundPiece c', ψ c ζ = ψ c' ζ' → c = c' ∧ ζ = ζ'
  /-- The rectangles are embedded smoothly. -/
  band_diffeo : ∀ e, ∀ w ∈ roundBand, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (β e) w
  /-- The rectangles are embedded, and disjoint. -/
  band_inj : ∀ e e', ∀ w ∈ roundBand, ∀ w' ∈ roundBand, β e w = β e' w' → e = e' ∧ w = w'
  /-- The short sides lie in the pieces. -/
  attached : ∀ x, ∀ w ∈ roundBand, w.re = 0 → β (ends x).1 (flipRect (ends x).2 w) ∈
    ψ (endConstituent x) '' roundPiece (endConstituent x)
  /-- The rectangles meet the pieces in the short sides only, on the outer edges. -/
  meets : ∀ e c, ∀ w ∈ roundBand, ∀ ζ ∈ roundPiece c, β e w = ψ c ζ →
    ‖ζ‖ = 1 ∧ (w.re = 0 ∨ w.re = 1)

/-- The rectangle in the coordinates of the standard band, reflected for `s`. -/
def bandCoord (s : Bool) (z : ℂ) : ℂ := ⟨(z.re - 2) * (5 / 6), cond s (-1) 1 * (z.im * (10 / 21))⟩

/-- Different points have different coordinates. -/
theorem bandCoord_injective (s : Bool) : Injective (bandCoord s) := fun z z' h => by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  apply Complex.ext
  · simp only [bandCoord] at h1
    linarith
  · cases s <;> simp only [bandCoord, cond_true, cond_false] at h2 <;> linarith

/-- The turn by half a turn twice is the identity. -/
theorem flipRect_flipRect (b : Bool) (w : ℂ) : flipRect b (flipRect b w) = w := by
  cases b <;> simp [flipRect]

/-- The turn is injective. -/
theorem flipRect_injective (b : Bool) : Injective (flipRect b) :=
  LeftInverse.injective (flipRect_flipRect b)

/-- The change of coordinates is a diffeomorphism. -/
theorem isLocalDiffeomorph_bandCoord (s : Bool) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (bandCoord s) := by
  have hs : cond s (-1) 1 * cond s (-1) 1 = (1 : ℝ) := by cases s <;> norm_num
  have hc : ∀ f g : ℂ → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun z => (⟨f z, g z⟩ : ℂ) := fun f g hf hg =>
    (Complex.equivRealProdCLM.symm.contDiff.comp (hf.prodMk hg)).contMDiff
  have hre : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  exact Diffeomorph.isLocalDiffeomorph (M := ℂ) (N := ℂ) (I := 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, ℂ)) (n := ∞)
    { toFun := bandCoord s
      invFun := fun w => ⟨w.re * (6 / 5) + 2, cond s (-1) 1 * (w.im * (21 / 10))⟩
      left_inv := fun z => by
        apply Complex.ext
        · simp [bandCoord]
          ring
        · simp only [bandCoord]
          linear_combination z.im * hs
      right_inv := fun w => by
        apply Complex.ext
        · simp [bandCoord]
          ring
        · simp only [bandCoord]
          linear_combination w.im * hs
      contMDiff_toFun := hc _ _ ((hre.sub contDiff_const).mul contDiff_const)
        (contDiff_const.mul (him.mul contDiff_const))
      contMDiff_invFun := hc _ _ ((hre.mul contDiff_const).add contDiff_const)
        (contDiff_const.mul (him.mul contDiff_const)) }

/-- The turn of the rectangle is a diffeomorphism. -/
theorem isLocalDiffeomorph_flipRect (b : Bool) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (flipRect b) := by
  have hc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (flipRect b) := by
    cases b
    exacts [contMDiff_id, (contDiff_const.sub contDiff_id).contMDiff]
  exact Diffeomorph.isLocalDiffeomorph (M := ℂ) (N := ℂ) (I := 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, ℂ)) (n := ∞)
    ⟨⟨flipRect b, flipRect b, flipRect_flipRect b, flipRect_flipRect b⟩, hc, hc⟩

variable {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {ψ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℂ → F} {β : Fin ne → ℂ → F}

/-- The edge at a place, in the coordinates of the standard band at the place. -/
def endBand (ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool) (β : Fin ne → ℂ → F)
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (s : Bool) (z : ℂ) : F :=
  β (ends x).1 (flipRect (ends x).2 (bandCoord s z))

/-- The chord corresponds to the short side of the rectangle. -/
theorem bandCoord_mem {s : Bool} {z : ℂ} (h1 : 2 ≤ z.re) (h2 : z.re ≤ 16 / 5)
    (h3 : |z.im| ≤ 21 / 10) : bandCoord s z ∈ roundBand := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [bandCoord]
    linarith
  · simp only [bandCoord]
    linarith
  · have h : |cond s (-1) (1 : ℝ)| = 1 := by cases s <;> norm_num
    simp only [bandCoord, abs_mul, h, one_mul]
    rw [abs_of_pos (show (0 : ℝ) < 10 / 21 by norm_num)]
    linarith

/-- The turn keeps the rectangle. -/
theorem flipRect_mem {b : Bool} {w : ℂ} (hw : w ∈ roundBand) : flipRect b w ∈ roundBand := by
  cases b
  · exact hw
  · refine ⟨?_, ?_, ?_⟩ <;> simp [flipRect]
    exacts [hw.2.1, hw.1, hw.2.2]

/-- The edge at a place is a local diffeomorphism at the points of the band. -/
theorem IsRoundSurface.endBand_diffeo (h : IsRoundSurface ends ψ β)
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (s : Bool) {z : ℂ} (hz : bandCoord s z ∈ roundBand) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (endBand ends β x s) z :=
  IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_bandCoord s z)
    (isLocalDiffeomorph_flipRect (ends x).2 _)) (h.band_diffeo _ _ (flipRect_mem hz))

/-- A short side lies in one piece only. -/
theorem IsRoundSurface.exists_end (h : IsRoundSurface ends ψ β) {e : Fin ne}
    {c : Fin nl ⊕ Fin nd ⊕ Fin nn} {w ζ : ℂ} (hw : w ∈ roundBand) (hζ : ζ ∈ roundPiece c)
    (he : β e w = ψ c ζ) :
    ∃ b, endConstituent (ends.symm (e, b)) = c ∧ (flipRect b w).re = 0 := by
  obtain ⟨b, hb⟩ : ∃ b, (flipRect b w).re = 0 := by
    rcases (h.meets e c w hw ζ hζ he).2 with h1 | h1
    exacts [⟨false, h1⟩, ⟨true, by simp [flipRect, h1]⟩]
  obtain ⟨ζ', hζ', e'⟩ := h.attached (ends.symm (e, b)) _ (flipRect_mem hw) hb
  rw [Equiv.apply_symm_apply, flipRect_flipRect, he] at e'
  exact ⟨b, (h.piece_inj _ _ _ hζ' _ hζ e').1, hb⟩

/-- The edge at a place, as a germ in the plane of the constituent. -/
theorem IsRoundSurface.exists_edgeGerm (h : IsRoundSurface ends ψ β)
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) {N : Set ℂ} (hN : IsOpen N)
    (hRN : roundPiece (endConstituent x) ⊆ N) (hinj : InjOn (ψ (endConstituent x)) N)
    (hd : ∀ ζ ∈ N, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (ψ (endConstituent x)) ζ) :
    ∃ f : ℂ → ℂ, ∀ w ∈ roundBand, w.re = 0 → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f w ∧
      ‖f w‖ = 1 ∧ ∀ᶠ w' in 𝓝 w, ψ (endConstituent x) (f w') =
        β (ends x).1 (flipRect (ends x).2 w') ∧ f w' ∈ N ∧
        (β (ends x).1 (flipRect (ends x).2 w') ∈
          ψ (endConstituent x) '' roundPiece (endConstituent x) ↔ ‖f w'‖ ≤ 1) := by
  set c := endConstituent x with hc
  let B : ℂ → F := fun w => β (ends x).1 (flipRect (ends x).2 w)
  refine ⟨fun w => invFunOn (ψ c) N (B w), fun w hw hw0 => ?_⟩
  obtain ⟨ζ, hζ, e⟩ := h.attached x w hw hw0
  have hfw : invFunOn (ψ c) N (B w) = ζ := by
    simp only [B, ← e]
    exact hinj.leftInvOn_invFunOn (hRN hζ)
  have hζ1 : ‖ζ‖ = 1 := (h.meets _ c _ (flipRect_mem hw) ζ hζ e.symm).1
  have hB : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ B w :=
    IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_flipRect (ends x).2 w)
      (h.band_diffeo _ _ (flipRect_mem hw))
  have hf : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun w => invFunOn (ψ c) N (B w)) w := by
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (invFunOn (ψ c) N) (B w) := by
      simp only [B, ← e]
      exact isLocalDiffeomorphAt_invFunOn hN hinj (hRN hζ) (hd ζ (hRN hζ))
    exact IsLocalDiffeomorphAt.comp _ _ hB h1
  refine ⟨hf, (congrArg norm hfw).trans hζ1, ?_⟩
  have h1 : ∀ᶠ w' in 𝓝 w, 1 / 2 < ‖invFunOn (ψ c) N (B w')‖ := by
    refine hf.contMDiffAt.continuousAt.norm.eventually (lt_mem_nhds ?_)
    show 1 / 2 < ‖invFunOn (ψ c) N (B w)‖
    rw [hfw, hζ1]
    norm_num
  filter_upwards [h1, hB.contMDiffAt.continuousAt.preimage_mem_nhds
    ((isOpen_image_of_isLocalDiffeomorphAt hN hd).mem_nhds ⟨ζ, hRN hζ, e⟩)] with w' h2 h3
  have h4 : ψ c (invFunOn (ψ c) N (B w')) = B w' := invFunOn_eq h3
  refine ⟨h4, invFunOn_mem h3, ?_⟩
  show B w' ∈ ψ c '' roundPiece c ↔ _
  rw [← h4, hinj.mem_image_iff hRN (invFunOn_mem h3), h4]
  generalize invFunOn (ψ c) N (B w') = ξ at h2
  rcases c with l | c
  · exact ⟨fun h' => mem_closedBall_zero_iff.1 h'.1, fun h' => ⟨mem_closedBall_zero_iff.2 h',
      fun h'' => (mem_ball_zero_iff.1 h'').not_gt h2⟩⟩
  · exact mem_closedBall_zero_iff

/-- **The band at a place, as a germ in the plane of the constituent.**  The piece is assumed to be
the part of the surface on the other side of the lines through the short sides of the rectangles. -/
theorem IsRoundSurface.exists_germ (h : IsRoundSurface ends ψ β)
    (hside : ∀ x, ∀ w ∈ roundBand, w.re = 0 → ∀ᶠ w' in 𝓝 w,
      β (ends x).1 (flipRect (ends x).2 w') ∈
        ψ (endConstituent x) '' roundPiece (endConstituent x) ↔ w'.re ≤ 0)
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) {N : Set ℂ} (hN : IsOpen N)
    (hRN : roundPiece (endConstituent x) ⊆ N) (hinj : InjOn (ψ (endConstituent x)) N)
    (hd : ∀ ζ ∈ N, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (ψ (endConstituent x)) ζ) :
    ∃ (s : Bool) (g : ℂ → ℂ), IsBandGerm g ∧ ∀ z ∈ endChord, ∀ᶠ w in 𝓝 z, g w ∈ N ∧
      ψ (endConstituent x) (g w) = endBand ends β x s w := by
  obtain ⟨f, hf⟩ := h.exists_edgeGerm x hN hRN hinj hd
  have hz0 : ∀ z ∈ endChord, bandCoord false z ∈ roundBand ∧ (bandCoord false z).re = 0 :=
    fun z hz => ⟨bandCoord_mem hz.1.ge (by rw [hz.1]; norm_num) hz.2, by simp [bandCoord, hz.1]⟩
  have hfz := fun z hz => hf _ (hz0 z hz).1 (hz0 z hz).2
  have hc := fun z => (isLocalDiffeomorph_bandCoord false z).contMDiffAt.continuousAt
  obtain ⟨s, hs⟩ := exists_isBandGerm (f := fun z => f (bandCoord false z))
    (fun z hz => IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_bandCoord false z) (hfz z hz).1)
    fun z hz => by
      filter_upwards [(hc z).eventually (hfz z hz).2.2,
        (hc z).eventually (hside x _ (hz0 z hz).1 (hz0 z hz).2)] with w h1 h2
      rw [← h1.2.2, h2]
      simp only [bandCoord]
      constructor <;> intro h' <;> linarith
  refine ⟨s, _, hs, fun z hz => ?_⟩
  cases s
  · filter_upwards [(hc z).eventually (hfz z hz).2.2] with w hw using ⟨hw.2.1, hw.1⟩
  · have hconj : starRingEnd ℂ z ∈ endChord := ⟨hz.1, by simpa using hz.2⟩
    filter_upwards [Complex.conjCLE.continuous.continuousAt.eventually
      ((hc _).eventually (hfz _ hconj).2.2)] with w hw
    refine ⟨hw.2.1, hw.1.trans ?_⟩
    simp [endBand, bandCoord]

/-- The maps of the plane embed neighbourhoods of the pieces. -/
theorem IsRoundSurface.exists_nhd [T2Space F] (h : IsRoundSurface ends ψ β)
    (c : Fin nl ⊕ Fin nd ⊕ Fin nn) : ∃ N : Set ℂ, IsOpen N ∧ roundPiece c ⊆ N ∧
      InjOn (ψ c) N ∧ ∀ ζ ∈ N, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (ψ c) ζ := by
  have hR : IsCompact (roundPiece c) := by
    rcases c with l | c
    exacts [(isCompact_closedBall 0 1).diff isOpen_ball, isCompact_closedBall 0 1]
  have hloc : ∀ ζ ∈ roundPiece c, ∀ᶠ ζ' in 𝓝 ζ,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (ψ c) ζ' := fun ζ hζ => by
    obtain ⟨Φ, hΦ, he⟩ := h.piece_diffeo c ζ hζ
    filter_upwards [Φ.open_source.mem_nhds hΦ] with ζ' hζ' using ⟨Φ, hζ', he⟩
  obtain ⟨N, hN, hinj⟩ := InjOn.exists_mem_nhdsSet (f := ψ c) (s := roundPiece c)
    (fun ζ hζ ζ' hζ' e => (h.piece_inj c c ζ hζ ζ' hζ' e).2) hR
    (fun ζ hζ => (h.piece_diffeo c ζ hζ).contMDiffAt.continuousAt) fun ζ hζ => by
      obtain ⟨Φ, hΦ, he⟩ := h.piece_diffeo c ζ hζ
      exact ⟨Φ.source, Φ.open_source.mem_nhds hΦ, Φ.toOpenPartialHomeomorph.injOn.congr he.symm⟩
  obtain ⟨O, hO, hRO, hON⟩ := mem_nhdsSet_iff_exists.1
    (inter_mem hN (eventually_nhdsSet_iff_forall.2 hloc))
  exact ⟨O, hO, hRO, hinj.mono fun ζ hζ => (hON hζ).1, fun ζ hζ => (hON hζ).2⟩

/-- **The standard pieces in the constituents of a surface.** -/
theorem IsRoundSurface.exists_pieceMaps [T2Space F] (h : IsRoundSurface ends ψ β)
    (hside : ∀ x, ∀ w ∈ roundBand, w.re = 0 → ∀ᶠ w' in 𝓝 w,
      β (ends x).1 (flipRect (ends x).2 w') ∈
        ψ (endConstituent x) '' roundPiece (endConstituent x) ↔ w'.re ≤ 0)
    {U : Set F} (hU : IsOpen U)
    (hUβ : ∀ e, ∀ w ∈ roundBand, w.re = 0 ∨ w.re = 1 → |w.im| = 1 → β e w ∈ U) :
    ∃ (ρ : Equiv.Perm (Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3))
      (s : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 → Bool) (σ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℂ → ℂ),
      (∀ x, endConstituent (ρ x) = endConstituent x) ∧ (∀ c, IsPieceMap c (ψ c ⁻¹' U) (σ c)) ∧
      ∀ x, ∀ z ∈ endChord, ∀ᶠ w in 𝓝 z, ψ (endConstituent x) (σ (endConstituent x)
        (slotDir (endSlot x) * w)) = endBand ends β (ρ x) (s (ρ x)) w := by
  choose N hN hRN hinj hd using h.exists_nhd
  choose s g hg hgβ using fun x => h.exists_germ hside x (hN _) (hRN _) (hinj _) (hd _)
  have hV : ∀ c, IsOpen (N c ∩ ψ c ⁻¹' U) := fun c =>
    ContinuousOn.isOpen_inter_preimage (fun ζ hζ =>
      (hd c ζ hζ).contMDiffAt.continuousAt.continuousWithinAt) (hN c) hU
  have hmono : ∀ c σ, IsPieceMap c (N c ∩ ψ c ⁻¹' U) σ → IsPieceMap c (ψ c ⁻¹' U) σ :=
    fun c σ hσ => { hσ with exists_eq := fun ζ hζ hζU => hσ.exists_eq ζ hζ fun h' => hζU h'.2 }
  have hre : ∀ (t b : Bool), ∀ z ∈ endChord, (flipRect b (bandCoord t z)).re = cond b 1 0 :=
    fun t b z hz => by cases b <;> simp [flipRect, bandCoord, hz.1]
  have hband : ∀ (t : Bool), ∀ z ∈ endChord, bandCoord t z ∈ roundBand := fun t z hz =>
    bandCoord_mem hz.1.ge (by rw [hz.1]; norm_num) hz.2
  have hcorner : ∀ x, ∀ z ∈ endChord, |z.im| = 21 / 10 →
      g x z ∈ N (endConstituent x) ∩ ψ (endConstituent x) ⁻¹' U := fun x z hz hz' => by
    obtain ⟨h1, h2⟩ := (hgβ x z hz).self_of_nhds
    refine ⟨h1, ?_⟩
    rw [mem_preimage, h2]
    refine hUβ _ _ (flipRect_mem (hband _ z hz)) ?_ ?_
    · rw [hre _ _ z hz]
      cases (ends x).2 <;> simp
    · have h3 : |(bandCoord (s x) z).im| = 1 := by
        have h4 : |cond (s x) (-1) (1 : ℝ)| = 1 := by cases s x <;> norm_num
        simp only [bandCoord, abs_mul, h4, hz']
        norm_num
      cases (ends x).2 <;> simpa [flipRect] using h3
  have heq : ∀ x y, endConstituent x = endConstituent y → ∀ z ∈ endChord, ∀ z' ∈ endChord,
      g x z = g y z' → x = y ∧ z = z' := fun x y hxy z hz z' hz' e => by
    have h1 := (hgβ x z hz).self_of_nhds.2
    have h2 := (hgβ y z' hz').self_of_nhds.2
    rw [e, hxy, h2] at h1
    obtain ⟨h3, h4⟩ := h.band_inj _ _ _ (flipRect_mem (hband _ z' hz')) _
      (flipRect_mem (hband _ z hz)) h1
    have h5 := congrArg Complex.re h4
    rw [hre _ _ z hz, hre _ _ z' hz'] at h5
    have h6 : (ends y).2 = (ends x).2 := by
      revert h5
      cases (ends y).2 <;> cases (ends x).2 <;> simp
    obtain rfl : y = x := ends.injective (Prod.ext h3 h6)
    exact ⟨rfl, (bandCoord_injective _ (flipRect_injective _ h4)).symm⟩
  choose σ₁ h1 h1' using fun l => exists_isPieceMap_one (Sum.inl l) (hg (Sum.inl l))
    (fun z hz z' hz' e => (heq _ _ rfl z hz z' hz' e).2) (hV _) (hcorner _)
  choose σ₂ h2 h2' using fun d => exists_isPieceMap_one (Sum.inr (Sum.inl d))
    (hg (Sum.inr (Sum.inl d))) (fun z hz z' hz' e => (heq _ _ rfl z hz z' hz' e).2) (hV _)
    (hcorner _)
  choose π σ₃ h3 h3' using fun v => exists_isPieceMap_three (Sum.inr (Sum.inr v))
    (β := fun k => g (Sum.inr (Sum.inr (v, k)))) (fun k => hg _)
    (fun i j z hz z' hz' e => by
      obtain ⟨h1, h2⟩ := heq (Sum.inr (Sum.inr (v, i))) (Sum.inr (Sum.inr (v, j))) rfl z hz z' hz' e
      exact ⟨by simpa using h1, h2⟩) (hV (Sum.inr (Sum.inr v)))
    (fun k => hcorner (Sum.inr (Sum.inr (v, k))))
  refine ⟨Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _)
    (Equiv.prodShear (Equiv.refl _) π)), s, Sum.elim σ₁ (Sum.elim σ₂ σ₃), ?_, ?_, ?_⟩
  · rintro (l | d | ⟨v, k⟩) <;> rfl
  · rintro (l | d | v)
    exacts [hmono _ _ (h1 l), hmono _ _ (h2 d), hmono _ _ (h3 v)]
  · have h0 : slotDir 0 = 1 := by
      rw [slotDir_eq_cases]
      rfl
    rintro (l | d | ⟨v, k⟩) z hz
    · filter_upwards [h1' l z hz, hgβ (Sum.inl l) z hz] with w hw hw'
      show ψ (Sum.inl l) (σ₁ l (slotDir 0 * w)) = _
      rw [h0, one_mul, hw]
      exact hw'.2
    · filter_upwards [h2' d z hz, hgβ (Sum.inr (Sum.inl d)) z hz] with w hw hw'
      show ψ (Sum.inr (Sum.inl d)) (σ₂ d (slotDir 0 * w)) = _
      rw [h0, one_mul, hw]
      exact hw'.2
    · filter_upwards [h3' v k z hz, hgβ (Sum.inr (Sum.inr (v, π v k))) z hz] with w hw hw'
      show ψ (Sum.inr (Sum.inr v)) (σ₃ v (slotDir k * w)) = _
      rw [hw]
      exact hw'.2

end Clasper
