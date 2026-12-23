/-
A lift of the region that straddles the level of the strip potential.
-/
import Canon.Bridge.Proofs.AnnulusLemma.BandValue
import Canon.Bridge.Proofs.AnnulusLemma.SideLabel
import Canon.Lemmas.Manifold3.AnnulusLemma.Average

/-!
# The straddling lift of the region

The potential between two lines sums over the abelian subgroup to a strip potential. Its level
set has one side along every lift of the band but the strip and along every lift of the
neighbourhood of the region that is not moved along by the translation. If it had one side along
all lifts of the neighbourhood, then it would label the points off the line, and the boundary of
the labelled tetrahedra would bound a multiple of the line of the band.

## Main definitions

* `AnnulusLemma.IsLineSetting.leftPart`, `rightPart`: the parts at the two sides of the strip.

## Main results

* `AnnulusLemma.IsLineSetting.exists_strip`: the strip potential with a straddling lift.
-/

open Set Topology Geometry Filter
open Canon (manifoldBoundary Piece)
open scoped Manifold Classical Pointwise

noncomputable section

namespace AnnulusLemma

open TorusTheorem (IsLiftedPiece LiftedCell Incidence IsCut carrier cellCofaces cellFace
  deckLoopEquiv)

attribute [local instance] TorusTheorem.pointOrder

variable {M T E : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [TopologicalSpace T] [NormedAddCommGroup E] [NormedSpace ℝ E] [T2Space M]
  {p : T → M} {K : SimplicialComplex ℝ E} {ρ : E → M} {coord : M → E}
  {η : Circle × ℝ → M} {L : C(ℝ × ℝ, T)} {δ : Canon.deckTransformations p} {k : ℤ}
  {R Rp D : Set M} {y₀ : T} {γ : Path y₀ ((δ ^ k) • y₀)}
  (hS : IsLineSetting p K ρ coord η L δ k R Rp D γ)

namespace IsLineSetting

/-- The part at the left of the strip. -/
abbrev leftPart : Piece (p (L 0)) D :=
  hS.piece.universal.pieceAt (L 0) D (L (0, -1))
    (hS.bandLift_mem_part (c := (0, -1)) (by norm_num)).1

/-- The part at the right of the strip. -/
abbrev rightPart : Piece (p (L 0)) D :=
  hS.piece.universal.pieceAt (L 0) D (L (0, 1))
    (hS.bandLift_mem_part (c := (0, 1)) (by norm_num)).1

include hS

omit [T2Space M] in
/-- The parts along the strip are the two at its sides. -/
theorem pieceAt_eq_side (c : ℝ × ℝ) (h : p (L c) ∈ D) :
    hS.piece.universal.pieceAt (L 0) D (L c) h = hS.leftPart ∨
      hS.piece.universal.pieceAt (L 0) D (L c) h = hS.rightPart := by
  have hc : c.2 ≠ 0 := (hS.mem_region_iff _).1 (hS.lift c ▸ h)
  rcases lt_or_gt_of_ne hc with hc | hc
  · exact Or.inl (hS.pieceAt_bandLift (by simpa using hc) h _)
  · exact Or.inr (hS.pieceAt_bandLift (by simpa using hc) h _)

omit [T2Space M] in
/-- The class keeps the two sides. -/
theorem coreElement_smul :
    hS.coreElement • hS.leftPart = hS.leftPart ∧ hS.coreElement • hS.rightPart = hS.rightPart := by
  constructor <;>
  · rw [← TorusTheorem.pieceAt_smul hS.piece.universal (L 0) δ]
    simp only [hS.deck]
    exact hS.pieceAt_bandLift (by norm_num) _ _

omit [T2Space M] in
/-- A point over the band is on a translate of the strip. -/
theorem exists_band_rep {x : T} (hx : p x ∈ range η) :
    ∃ (ε : Canon.deckTransformations p) (c : ℝ × ℝ), ε • L c = x := by
  have := TorusTheorem.locallyPathConnectedSpace_cover hS.piece
  have := hS.piece.universal.simplyConnectedSpace
  obtain ⟨z, hz⟩ := hx
  obtain ⟨s, hs⟩ := Circle.exp_surjective z.1
  obtain ⟨ε, hε⟩ := Canon.exists_deckTransformation_apply_eq hS.piece.universal.isCoveringMap
    (show p x = p (L (s, z.2)) by rw [← hz, hS.lift]; exact congrArg η (Prod.ext hs.symm rfl))
  exact ⟨ε, _, hε⟩

omit [T2Space M] in
/-- Only the powers of the translation carry a point of the strip to the strip. -/
theorem exists_eq_zpow {ε : Canon.deckTransformations p} {c : ℝ × ℝ} (h : ε • L c ∈ range L) :
    ∃ m : ℤ, ε = δ ^ m := by
  obtain ⟨c', hc'⟩ := h
  have e : bandCover c' = bandCover c := hS.isEmbedding.injective (by
    rw [← hS.lift, ← hS.lift, hc', show p (ε • L c) = p (L c) from ε.2 _])
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst e)
  refine ⟨m, ?_⟩
  have hfix : ((δ ^ m)⁻¹ * ε) • L c = L c := by
    rw [mul_smul, inv_smul_eq_iff, hS.zpow_deck, ← hc']
    exact congrArg L (Prod.ext hm (congrArg Prod.snd e :))
  exact (inv_mul_eq_one.1 (TorusTheorem.eq_one_of_smul_eq hS.piece.universal hfix)).symm

omit [T2Space M] in
/-- A translation whose class is a power of the class is that power. -/
theorem eq_zpow_of_deckLoop {ε : Canon.deckTransformations p} {m : ℤ}
    (h : hS.piece.universal.deckLoop (L 0) ε = hS.coreElement ^ m) : ε = δ ^ m := by
  have := TorusTheorem.locallyPathConnectedSpace_cover hS.piece
  rw [← hS.deckLoop_zpow, ← TorusTheorem.deckLoopEquiv_apply,
    ← TorusTheorem.deckLoopEquiv_apply] at h
  exact (deckLoopEquiv hS.piece.universal (L 0)).injective h

/-- A path over the boundary from a point off the middle of the strip to the strip meets the
strip at a height from one half with the label of the start. -/
theorem exists_bandLift_label {lab : T → Prop}
    (hlab : ∀ x x', JoinedIn {w | p w ∈ manifoldBoundary 3 M ∧ ∀ s, L (s, 0) ≠ w} x x' →
      (lab x ↔ lab x'))
    {A : Set T} (hA : A ⊆ p ⁻¹' manifoldBoundary 3 M) {x y : T} (hj : JoinedIn A y x)
    (hy : y ∉ L '' {c | |c.2| < 1 / 2}) (hx : x ∈ range L) :
    ∃ c : ℝ × ℝ, 1 / 2 ≤ |c.2| ∧ L c ∈ A ∧ (lab (L c) ↔ lab y) := by
  by_cases hyL : y ∈ range L
  · obtain ⟨c, rfl⟩ := hyL
    exact ⟨c, not_lt.1 fun h => hy ⟨c, h, rfl⟩, hj.source_mem, Iff.rfl⟩
  obtain ⟨Γ, hΓ⟩ := hj
  by_contra hnone
  have hH : ∀ {u c}, L c = Γ u → 1 / 2 ≤ |c.2| → ¬ (lab (Γ u) ↔ lab y) := fun {u c} hc hh hl =>
    hnone ⟨c, hh, hc ▸ hΓ u, hc ▸ hl⟩
  have cov := hS.piece.universal.isCoveringMap
  have : LocallyPathConnectedSpace unitInterval :=
    Convex.locallyPathConnectedSpace ℝ (convex_Icc 0 1)
  have hnear : ∀ (U : Set M), IsOpen U → ∀ u, p (Γ u) ∈ U → ∀ᶠ u' in 𝓝 u,
      JoinedIn ((p ⁻¹' manifoldBoundary 3 M) ∩ p ⁻¹' U) (Γ u) (Γ u') := fun U hU u hu => by
    filter_upwards [((((hU.preimage cov.continuous).preimage Γ.continuous)).pathComponentIn
      u).mem_nhds (mem_pathComponentIn_self hu)] with u' hu'
    exact ⟨hu'.somePath.map Γ.continuous, fun w => ⟨hA (hΓ _), hu'.somePath_mem w⟩⟩
  obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.1 hS.isOpen_band
  have hUb : ∀ {w}, p w ∈ manifoldBoundary 3 M → (p w ∈ U ↔ p w ∈ range η) := fun {w} hw =>
    Set.ext_iff.1 hUeq ⟨p w, hw⟩
  let G : unitInterval → Prop := fun u => Γ u ∉ range L ∧ (lab (Γ u) ↔ lab y)
  have hG : IsLocallyConstant G := (IsLocallyConstant.iff_eventually_eq _).2 fun u => by
    by_cases hb : p (Γ u) ∈ range η
    · filter_upwards [hnear U hU u ((hUb (hA (hΓ u))).2 hb)] with u' hu'
      have hj : JoinedIn (p ⁻¹' range η) (Γ u) (Γ u') :=
        hu'.mono fun w hw => (hUb hw.1).1 hw.2
      refine propext ?_
      by_cases hL : Γ u ∈ range L
      · obtain ⟨c, hc⟩ := hL
        exact iff_of_false (fun h => h.1 (mem_range_bandLift hS.piece.universal hS.isEmbedding
          hS.lift (z := c) (hc.symm ▸ hj))) fun h => h.1 ⟨c, hc⟩
      · have hoff : ∀ {w}, JoinedIn (p ⁻¹' range η) (Γ u) w → w ∉ range L := fun hj' ⟨c, hc⟩ =>
          hL (mem_range_bandLift hS.piece.universal hS.isEmbedding hS.lift (z := c)
            (hc.symm ▸ hj'.symm))
        obtain ⟨Θ, hΘ⟩ := hj
        have hl := hlab (Γ u) (Γ u') ⟨Θ, fun w => ⟨hS.band_subset (hΘ w), fun s hs =>
          hoff ⟨(Θ.subpath 0 w).cast Θ.source.symm rfl, fun _ => hΘ _⟩ ⟨_, hs⟩⟩⟩
        exact and_congr (iff_of_true (hoff ⟨Θ, hΘ⟩) hL) (iff_congr hl.symm Iff.rfl)
    · have hcl : IsClosed (η '' {c | |c.2| ≤ 1 / 2}) := by
        have e : {c : Circle × ℝ | |c.2| ≤ 1 / 2} = univ ×ˢ Icc (-(1 / 2)) (1 / 2) := by
          ext c; simp [abs_le]
        rw [e]
        exact ((isCompact_univ.prod isCompact_Icc).image hS.isEmbedding.continuous).isClosed
      filter_upwards [hnear _ hcl.isOpen_compl u fun h => hb (image_subset_range _ _ h)]
        with u' hu'
      have hl := hlab (Γ u) (Γ u') (hu'.mono fun w hw => ⟨hw.1, fun s hs => hw.2
        ⟨bandCover (s, 0), by simp [bandCover], by rw [← hS.lift, hs]⟩⟩)
      have hu : Γ u ∉ range L := fun ⟨c, hc⟩ => hb (by rw [← hc, hS.lift]; exact mem_range_self _)
      refine propext ?_
      by_cases hL : Γ u' ∈ range L
      · obtain ⟨c, hc⟩ := hL
        refine iff_of_false (fun h => h.1 ⟨c, hc⟩) fun h => hH hc ?_ (hl.symm.trans h.2)
        refine le_of_not_ge fun hle => hu'.target_mem.2 ⟨bandCover c, hle, ?_⟩
        rw [← hS.lift, hc]
      · exact and_congr (iff_of_true hL hu) (iff_congr hl.symm Iff.rfl)
  have h01 := hG.apply_eq_of_preconnectedSpace 1 0
  have h0 : G 0 := ⟨by simpa using hyL, by simp⟩
  exact (h01 ▸ h0 : G 1).1 (by simpa using hx)

omit [T2Space M] in
/-- A translation whose class commutes with that of the translation moves a point joined to the
start of the path to one joined to its own translate. -/
theorem joinedIn_translate {x : T} {ε : Canon.deckTransformations p}
    (hε : hS.piece.universal.deckLoop (L 0) ε * hS.coreElement ^ k =
      hS.coreElement ^ k * hS.piece.universal.deckLoop (L 0) ε)
    (hj : JoinedIn (p ⁻¹' Rp) y₀ (ε • x)) : JoinedIn (p ⁻¹' Rp) x ((δ ^ k) • x) := by
  have := TorusTheorem.locallyPathConnectedSpace_cover hS.piece
  have hc : δ ^ k * ε = ε * δ ^ k := (deckLoopEquiv hS.piece.universal (L 0)).injective (by
    simp only [map_mul, TorusTheorem.deckLoopEquiv_apply, hS.deckLoop_zpow]
    exact hε.symm)
  have hy : JoinedIn (p ⁻¹' Rp) y₀ ((δ ^ k) • y₀) :=
    ⟨γ, fun u => hS.region_subset (hS.path_mem u)⟩
  have h1 := joinedIn_smul ε⁻¹ ((hj.symm.trans hy).trans (joinedIn_smul (δ ^ k) hj))
  rwa [← mul_smul (δ ^ k), hc, mul_smul, inv_smul_smul, inv_smul_smul] at h1

variable [FiniteDimensional ℝ E]

/-- **The strip potential and a lift of the region that straddles its level.** -/
theorem exists_strip {A : Subgroup (FundamentalGroup M (p (L 0)))}
    {b : FundamentalGroup M (p (L 0))} (haA : hS.coreElement ∈ A) (hbA : b ∈ A)
    (hcomm : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x)
    (hgen : ∀ g ∈ A, ∃ i j : ℤ, g = hS.coreElement ^ i * b ^ j)
    (hb : b • hS.leftPart = hS.rightPart ∨ b = 1)
    (hmal : ∀ (g : FundamentalGroup M (p (L 0))) (i j : ℤ), i ≠ 0 →
      g * hS.coreElement ^ i * g⁻¹ = hS.coreElement ^ j → g ∈ A)
    (hcut : ∀ S : Set (Piece (p (L 0)) D),
      IsCut (⊥ : Subgroup (FundamentalGroup M (p (L 0)))) S → S = ∅ ∨ S = univ)
    (hmeet : ∀ x, p x ∈ Rp → ∃ x', p x' ∈ D ∧ JoinedIn (p ⁻¹' Rp) x x') :
    ∃ φ χ, ∃ h : Manifold3.IsStripPotential (Piece (p (L 0)) D) A hS.coreElement φ χ
        hS.leftPart hS.rightPart,
      ∃ (x x' : T) (hx : p x ∈ D) (hx' : p x' ∈ D), JoinedIn (p ⁻¹' Rp) x x' ∧
        JoinedIn (p ⁻¹' Rp) x ((δ ^ k) • x) ∧
        (∃ ε : Canon.deckTransformations p, hS.piece.universal.deckLoop (L 0) ε ∈ A ∧
          JoinedIn (p ⁻¹' Rp) y₀ (ε • x)) ∧
        ¬ (hS.piece.universal.pieceAt (L 0) D x hx ∈ h.level ↔
          hS.piece.universal.pieceAt (L 0) D x' hx' ∈ h.level) := by
  have := TorusTheorem.locallyPathConnectedSpace_cover hS.piece
  have := hS.piece.universal.simplyConnectedSpace
  obtain ⟨n, z, cP, cR, hJ⟩ := hS.exists_isLineJump
  set a := hS.coreElement with ha
  set Φ := linePotential hS n z with hΦdef
  let C := hS.system
  have hpε : ∀ (ε : Canon.deckTransformations p) (y : T), p (ε • y) = p y := fun ε y => ε.2 y
  have htr : ∀ (ε : Canon.deckTransformations p) {y : T} (hy : p y ∈ D),
      hS.piece.universal.deckLoop (L 0) ε • hS.piece.universal.pieceAt (L 0) D y hy =
        hS.piece.universal.pieceAt (L 0) D (ε • y) ((hpε ε y).symm ▸ hy) :=
    fun ε y hy => (TorusTheorem.pieceAt_smul hS.piece.universal (L 0) ε hy).symm
  have hlr := hS.coreElement_smul
  -- off the powers of the class the potential has one side at the strip
  have honly : ∀ t ∈ A, t ∉ Subgroup.zpowers a →
      Φ (t • hS.leftPart) = Φ (t • hS.rightPart) := by
    intro t _ ht
    obtain ⟨ε, rfl⟩ := hS.piece.universal.deckLoop_surjective (L 0) t
    have hm : ∀ τ : ℝ, 1 / 2 ≤ |τ| → p (ε • L (0, τ)) ∈ D \ middle η := fun τ hτ => by
      rw [hpε]; exact hS.bandLift_mem_part hτ
    rw [htr, htr]
    refine hJ.linePotential_band (hm (-1) (by norm_num)) (hm 1 (by norm_num))
      (joinedIn_smul ε (hS.joinedIn_bandLift _ _)) fun h => ht ?_
    obtain ⟨m, rfl⟩ := hS.exists_eq_zpow h
    exact ⟨m, (hS.deckLoop_zpow m).symm⟩
  obtain ⟨φ, χ, hφ, hconst⟩ := Manifold3.exists_isStripPotential haA hbA hcomm hgen hb
    (fun m hm e => hm (hS.eq_zero_of_zpow_eq_one e)) hlr.1 hlr.2 hJ.linePotential_smul
    hJ.exists_finset_linePotential hJ.linePotential_ne honly hmal hcut
  refine ⟨φ, χ, hφ, ?_⟩
  by_contra hno
  set Z := hφ.level
  -- the other lifts of the band
  have hside : ∀ g : FundamentalGroup M (p (L 0)), g ∉ Subgroup.zpowers a →
      (g • hS.leftPart ∈ Z ↔ g • hS.rightPart ∈ Z) := fun g hg => by
    by_contra hne
    rcases hφ.eq_of_separates (E := g⁻¹ • Z) ⟨g⁻¹, .inl rfl⟩
      (by simpa [mem_smul_set_iff_inv_smul_mem] using hne) with e | e
    · exact hg (inv_mem_iff.1 (hφ.smul_level_eq_iff.1 e))
    · exact hφ.smul_level_ne_compl _ e
  have hband : ∀ (x x' : T) (hx : p x ∈ D) (hx' : p x' ∈ D), x ∉ range L →
      JoinedIn (p ⁻¹' range η) x x' →
        (hS.piece.universal.pieceAt (L 0) D x hx ∈ Z ↔
          hS.piece.universal.pieceAt (L 0) D x' hx' ∈ Z) := by
    intro x x' hx hx' hL hj
    obtain ⟨ε, c, rfl⟩ := hS.exists_band_rep hj.source_mem
    obtain ⟨c', hc'⟩ : ε⁻¹ • x' ∈ range L :=
      mem_range_bandLift hS.piece.universal hS.isEmbedding hS.lift (z := c)
        (by simpa using joinedIn_smul ε⁻¹ hj)
    obtain rfl : ε • L c' = x' := by rw [hc', smul_inv_smul]
    have hg : hS.piece.universal.deckLoop (L 0) ε ∉ Subgroup.zpowers a := by
      rintro ⟨m, hm⟩
      exact hL (by rw [hS.eq_zpow_of_deckLoop hm.symm, hS.zpow_deck]; exact mem_range_self _)
    have hcD : p (L c) ∈ D := hpε ε (L c) ▸ hx
    have hcD' : p (L c') ∈ D := hpε ε (L c') ▸ hx'
    rw [← htr ε hcD, ← htr ε hcD']
    rcases hS.pieceAt_eq_side c hcD with e | e <;>
      rcases hS.pieceAt_eq_side c' hcD' with e' | e' <;> rw [e, e'] <;>
      first | exact Iff.rfl | exact hside _ hg | exact (hside _ hg).symm
  -- all lifts of the neighbourhood of the region
  have hregion : ∀ (x x' : T) (hx : p x ∈ D) (hx' : p x' ∈ D), JoinedIn (p ⁻¹' Rp) x x' →
      (hS.piece.universal.pieceAt (L 0) D x hx ∈ Z ↔
        hS.piece.universal.pieceAt (L 0) D x' hx' ∈ Z) := by
    intro x x' hx hx' hj
    by_contra hne
    by_cases hex : ∃ ε : Canon.deckTransformations p, hS.piece.universal.deckLoop (L 0) ε ∈ A ∧
        JoinedIn (p ⁻¹' Rp) y₀ (ε • x)
    · obtain ⟨ε, hε, hεj⟩ := hex
      exact hno ⟨x, x', hx, hx', hj,
        hS.joinedIn_translate (hcomm _ hε _ (A.zpow_mem haA k)) hεj, ⟨ε, hε, hεj⟩, hne⟩
    refine hne ?_
    suffices e : φ (hS.piece.universal.pieceAt (L 0) D x hx) =
        φ (hS.piece.universal.pieceAt (L 0) D x' hx') by
      show φ hS.leftPart < φ _ ↔ φ hS.leftPart < φ _
      rw [e]
    refine hconst _ _ fun t ht => ?_
    obtain ⟨ε, rfl⟩ := hS.piece.universal.deckLoop_surjective (L 0) t
    have hR : ∀ {y}, p y ∈ D → p y ∈ Rp → p (ε • y) ∈ D \ middle η := fun {y} hy hyR => by
      rw [hpε]
      exact ⟨hy, fun hm => hS.disjoint.le_bot ⟨middle_subset_range η hm, hyR⟩⟩
    rw [htr ε hx, htr ε hx']
    exact hJ.linePotential_region (hR hx hj.source_mem) (hR hx' hj.target_mem)
      (joinedIn_smul ε hj) fun h => hex ⟨ε, ht, h⟩
  obtain ⟨lab, hlabD, hlab, hrep⟩ := hS.exists_label hband hregion hmeet
  -- the labelled cells
  let ind : Prop → ℚ := fun P => if P then 1 else 0
  have hind : ∀ {P Q : Prop}, (P ↔ Q) → ind P = ind Q := fun h => congrArg ind (propext h)
  set d := Φ hS.rightPart - Φ hS.leftPart with hd
  have hd0 : d ≠ 0 := sub_ne_zero.2 hJ.linePotential_ne.symm
  let θ : C.Cell 3 → Piece (p (L 0)) D := fun q => C.shift ⊤ q • hS.leftPart
  have hθ : ∀ (g : FundamentalGroup M (p (L 0))) (q : C.Cell 3), θ (g • q) = g • θ q := fun g q => by
    simp only [θ]
    rw [Incidence.shift_smul (H := ⊤) (Subgroup.mem_top g), mul_smul]
  let f : LiftedCell p K ρ 3 → ℚ := fun q => ind (θ q ∈ Z)
  let P : LiftedCell p K ρ 2 → ℚ := fun t =>
    if MeetsStrip p K ρ L t.1 then d⁻¹ * (triangleValue hS n z t - Φ hS.leftPart)
    else ind (∃ v ∈ t.1, lab v)
  have hbdy : ∀ {t : LiftedCell p K ρ 2}, C.rim t ≠ 0 → ∀ {w}, carrier p K ρ w ⊆ t.1 →
      p w ∈ manifoldBoundary 3 M := fun {t} ht {w} hw =>
    hS.piece.outside_eq ▸ TorusTheorem.mem_outside_of_carrier_subset hS.piece.covered
      hS.piece.image_space ((hS.piece.rim_ne_zero_iff (L 0) t).1 ht) hw
  have hvert : ∀ {j : ℕ} (s : LiftedCell p K ρ j) {v}, v ∈ s.1 → carrier p K ρ v ⊆ s.1 :=
    fun {_} s {v} hv => by
      rw [TorusTheorem.carrier_vertex hS.piece.covered s.2.1 hv]
      exact Finset.singleton_subset_iff.2 hv
  have hsimplex : ∀ {t : LiftedCell p K ρ 2}, C.rim t ≠ 0 → ¬ MeetsStrip p K ρ L t.1 →
      ∀ {w w'}, carrier p K ρ w ⊆ t.1 → carrier p K ρ w' ⊆ t.1 → (lab w ↔ lab w') :=
    fun {t} ht hm {w w'} hw hw' => hlab _ _ (((TorusTheorem.isPathConnected_setOf_carrier_subset
      hS.piece.covered hS.piece.image_space t.2.1).joinedIn w hw w' hw').mono fun u hu =>
        ⟨hbdy ht hu, fun s hs => hm ⟨u, hu, _, hs⟩⟩)
  -- the value at a boundary triangle is the label of any point off the middle of the strip
  have hPval : ∀ {t : LiftedCell p K ρ 2}, C.rim t ≠ 0 → ∀ {y}, carrier p K ρ y ⊆ t.1 →
      y ∉ L '' {c | |c.2| < 1 / 2} → P t = ind (lab y) := by
    intro t ht y hy hym
    by_cases hm : MeetsStrip p K ρ L t.1
    · obtain ⟨x, hxt, hxL⟩ := hm
      obtain ⟨c, hc, hct, hcl⟩ := hS.exists_bandLift_label hlab
        (A := {w | carrier p K ρ w ⊆ t.1}) (fun w hw => hbdy ht hw)
        ((TorusTheorem.isPathConnected_setOf_carrier_subset hS.piece.covered hS.piece.image_space
          t.2.1).joinedIn y hy x hxt) hym hxL
      have hcD := hS.bandLift_mem_part hc
      have hval : triangleValue hS n z t =
          Φ (hS.piece.universal.pieceAt (L 0) D (L c) hcD.1) := by
        rw [hΦdef, hJ.linePotential_eq hcD, hJ.pointValue_eq (hS.isLineFree_of_part hcD) ht hct]
      simp only [P, if_pos (show MeetsStrip p K ρ L t.1 from ⟨x, hxt, hxL⟩)]
      rw [← hind ((hlabD _ hcD.1).symm.trans hcl), hval]
      rcases hS.pieceAt_eq_side c hcD.1 with e | e <;> rw [e]
      · simp [ind, Z, hφ.left_notMem]
      · simp [ind, Z, hφ.right_mem, ← hd, inv_mul_cancel₀ hd0]
    · simp only [P, if_neg hm]
      refine hind ⟨fun ⟨v, hv, hl⟩ => (hsimplex ht hm (hvert t hv) hy).1 hl, fun hl => ?_⟩
      obtain ⟨v, hv⟩ : t.1.Nonempty := Finset.card_pos.1 (by rw [t.2.2]; omega)
      exact ⟨v, hv, (hsimplex ht hm (hvert t hv) hy).2 hl⟩
  -- the invariance under the translation
  let ζ : LiftedCell p K ρ 2 → ℚ := fun t =>
    C.dhat 2 (fun q => C.weight q * f q) t - C.rim t * P t
  have hak : ∀ w, (a ^ k • w ∈ Z ↔ w ∈ Z) := fun w =>
    hφ.isCut_level.smul_mem (Subgroup.zpow_mem _ (Subgroup.mem_zpowers a) k) w
  have hmeets : ∀ t : C.Cell 2, MeetsStrip p K ρ L
      ((C.action 2).smul (a ^ k) t : LiftedCell p K ρ 2).1 ↔
        MeetsStrip p K ρ L (show LiftedCell p K ρ 2 from t).1 := fun t => by
    refine ⟨fun h => ?_, hS.meetsStrip_smul k⟩
    have h' := hS.meetsStrip_smul (-k) h
    rwa [show (hS.system.action 2).smul (a ^ (-k)) ((hS.system.action 2).smul (a ^ k) t) = t by
      rw [zpow_neg]; exact inv_smul_smul _ t] at h'
  have hstep : ∀ t : C.Cell 2, ζ (a ^ k • t) = ζ t := fun t => by
    have hd' : C.dhat 2 (fun q => C.weight q * f q) (a ^ k • t) =
        C.dhat 2 (fun q => C.weight q * f q) t := by
      have e := Incidence.dhat_smul (C := C) 2 (a ^ k)⁻¹ (fun q => C.weight q * f q) t
      rw [inv_inv] at e
      rw [← e]
      exact congrArg (C.dhat 2 · t) (funext fun q => by
        show C.weight (a ^ k • q) * f (a ^ k • q) = C.weight q * f q
        rw [show C.weight (a ^ k • q) = C.weight q from C.weight_smul _ q]
        exact congrArg (C.weight q * ·) (hind (by rw [hθ]; exact hak _)))
    show C.dhat 2 (fun q => C.weight q * f q) (a ^ k • t) -
      C.rim (a ^ k • t) * P (a ^ k • t) = _
    rw [hd', Incidence.rim_smul]
    by_cases h0 : C.rim t = 0
    · simp [ζ, h0]
    refine congrArg (C.dhat 2 (fun q => C.weight q * f q) t - C.rim t * ·) ?_
    show (if MeetsStrip p K ρ L ((C.action 2).smul (a ^ k) t : LiftedCell p K ρ 2).1 then
      _ else _) = _
    simp only [P, hmeets]
    split_ifs with hm
    · exact congrArg (fun r => d⁻¹ * (r - Φ hS.leftPart)) (hJ.triangleValue_smul h0)
    · have hmv : ∀ v ∈ (show LiftedCell p K ρ 2 from t).1,
          (lab ((δ ^ k) • v) ↔ lab v) := fun v hv => by
        obtain ⟨w, hw⟩ := hrep v (hbdy h0 (hvert (show LiftedCell p K ρ 2 from t) hv))
        have e1 := hw 1 fun s hs => hm ⟨v, hvert (show LiftedCell p K ρ 2 from t) hv, _,
          hs.trans (one_smul _ v)⟩
        rw [one_smul] at e1
        refine (hw (δ ^ k) fun s hs => hm ?_).trans (Iff.trans ?_ e1.symm)
        · refine ⟨v, hvert (show LiftedCell p K ρ 2 from t) hv, ?_⟩
          rw [← inv_smul_smul (δ ^ k) v, ← hs, ← zpow_neg, hS.zpow_deck]
          exact mem_range_self _
        · rw [hS.deckLoop_zpow, hak, show (1 : Canon.deckTransformations p) = δ ^ (0 : ℤ) from
            (zpow_zero δ).symm, hS.deckLoop_zpow, zpow_zero, one_smul]
      refine hind ?_
      show (∃ v ∈ ((C.action 2).smul (a ^ k) t : LiftedCell p K ρ 2).1, lab v) ↔
        ∃ v ∈ (show LiftedCell p K ρ 2 from t).1, lab v
      rw [show ((C.action 2).smul (a ^ k) t : LiftedCell p K ρ 2).1 =
          (show LiftedCell p K ρ 2 from t).1.image ((δ ^ k) • ·) from hS.zpow_smul_val k t]
      simp only [Finset.mem_image, exists_exists_and_eq_and]
      exact exists_congr fun v => and_congr_right (hmv v)
  have hinv : ∀ g ∈ hS.lineGroup, ∀ t : C.Cell 2, ζ (g • t) = ζ t := by
    rintro _ ⟨m, rfl⟩
    show ∀ t : C.Cell 2, ζ ((a ^ k) ^ m • t) = ζ t
    induction m using Int.induction_on with
    | zero => exact fun t => by rw [zpow_zero, one_smul]
    | succ i ih => exact fun t => by rw [zpow_add_one, mul_smul, ih, hstep]
    | pred i ih => exact fun t => by rw [zpow_sub_one, mul_smul, ih, ← hstep, smul_inv_smul]
  -- finitely many orbits
  obtain ⟨F₂, hF₂⟩ := hS.piece.finite_orbits (L 0) 2
  obtain ⟨Fm, hFm⟩ := hS.exists_finset_middle 2
  have hw : ∀ r : LiftedCell p K ρ 2, ∃ w, C.rim r ≠ 0 → ∃ v ∈ r.1,
      ∀ ε : Canon.deckTransformations p, (∀ s, L (s, 0) ≠ ε • v) →
        (lab (ε • v) ↔ hS.piece.universal.deckLoop (L 0) ε • w ∈ Z) := fun r => by
    by_cases h0 : C.rim r = 0
    · exact ⟨hS.leftPart, fun h => absurd h0 h⟩
    obtain ⟨v, hv⟩ : r.1.Nonempty := Finset.card_pos.1 (by rw [r.2.2]; omega)
    obtain ⟨w, hw⟩ := hrep v (hbdy h0 (hvert r hv))
    exact ⟨w, fun _ => ⟨v, hv, hw⟩⟩
  choose wr hwr using hw
  choose F' hF' using hφ.isCut_level.2
  let near : C.Cell 2 → Finset (Piece (p (L 0)) D) := fun r =>
    insert (wr r) ((C.coface 2 r).image θ)
  obtain ⟨c, hc⟩ := Incidence.exists_lift_eq (C := C) (H := hS.lineGroup) (z := ζ) hinv
    (Fm ∪ F₂.biUnion fun r => (near r ×ˢ near r).biUnion fun u => (F' u.1 u.2).biUnion fun x =>
      (Finset.range k.natAbs).image fun i : ℕ => (a ^ (i : ℤ) * x) • r)
    fun t ht => by
      by_cases hmid : ∃ x, carrier p K ρ x ⊆ (show LiftedCell p K ρ 2 from t).1 ∧
          x ∈ L '' {c | |c.2| < 1 / 2}
      · obtain ⟨h, hh, r, hr, e⟩ := hFm t hmid
        exact ⟨h, hh, r, Finset.mem_union_left _ hr, e⟩
      obtain ⟨g, r, hr, rfl⟩ := hF₂ t
      suffices hdiff : ∃ u ∈ near r, ∃ u' ∈ near r, ¬ (g • u ∈ Z ↔ g • u' ∈ Z) by
        obtain ⟨u, hu, u', hu', hne⟩ := hdiff
        obtain ⟨x, hx, hgx⟩ := hF' u u' g hne
        obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 hgx
        refine ⟨(a ^ k) ^ (m / k), Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _,
          (a ^ (((m % k).toNat : ℕ) : ℤ) * x) • r, Finset.mem_union_right _
            (Finset.mem_biUnion.2 ⟨r, hr, Finset.mem_biUnion.2 ⟨(u, u'),
              Finset.mem_product.2 ⟨hu, hu'⟩, Finset.mem_biUnion.2 ⟨x, hx,
                Finset.mem_image.2 ⟨_, Finset.mem_range.2 ?_, rfl⟩⟩⟩⟩), ?_⟩
        · have h1 := Int.emod_lt m hS.ne_zero
          have h2 := Int.emod_nonneg m hS.ne_zero
          omega
        · rw [← mul_smul, ← mul_assoc, ← zpow_mul,
            Int.toNat_of_nonneg (Int.emod_nonneg m hS.ne_zero), ← zpow_add, Int.mul_ediv_add_emod,
            hm, inv_mul_cancel_right]
      by_contra! hsame
      refine ht ?_
      have hsame' : ∀ u ∈ near r, (g • u ∈ Z ↔ g • wr r ∈ Z) := fun u hu =>
        hsame u hu _ (Finset.mem_insert_self _ _)
      have hq : ∀ q ∈ C.coface 2 (g • r), f q = ind (g • wr r ∈ Z) := fun q hq => by
        have hq' : g⁻¹ • q ∈ C.coface 2 r :=
          (Incidence.smul_mem_coface (C := C) (g := g)).1 (by rwa [smul_inv_smul])
        refine hind ?_
        have := hsame' _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem θ hq'))
        rwa [← hθ, smul_inv_smul] at this
      have hdhat : C.dhat 2 (fun q => C.weight q * f q) (g • r) =
          C.rim (g • r) * ind (g • wr r ∈ Z) := by
        show ∑ q ∈ C.coface 2 (g • r), C.weight q * f q * C.face 2 q (g • r) =
          (∑ q ∈ C.coface 2 (g • r), C.weight q * C.face 2 q (g • r)) * ind (g • wr r ∈ Z)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q hq' => ?_
        rw [hq q hq']
        ring
      show C.dhat 2 (fun q => C.weight q * f q) (g • r) - C.rim (g • r) * P (g • r) = 0
      rw [hdhat, sub_eq_zero]
      by_cases h0 : C.rim (g • r) = 0
      · simp [h0]
      refine congrArg (C.rim (g • r) * ·) ?_
      obtain ⟨v, hv, hwv⟩ := hwr r (by rwa [Incidence.rim_smul] at h0)
      let ε := (deckLoopEquiv hS.piece.universal (L 0)).symm g
      have hgε : hS.piece.universal.deckLoop (L 0) ε = g :=
        (deckLoopEquiv hS.piece.universal (L 0)).apply_symm_apply g
      have hvt : carrier p K ρ (ε • v) ⊆ ((C.action 2).smul g r : LiftedCell p K ρ 2).1 := by
        rw [TorusTheorem.carrier_smul hS.piece.covered hS.piece.image_space]
        exact Finset.image_subset_image (hvert (show LiftedCell p K ρ 2 from r) hv)
      have hout : ε • v ∉ L '' {c | |c.2| < 1 / 2} := fun h => hmid ⟨_, hvt, h⟩
      rw [← hgε, hind (hwv ε fun s hs => hout ⟨(s, 0), by norm_num, hs⟩).symm, hgε]
      exact (hPval (t := (C.action 2).smul g r) h0 hvt hout).symm
  refine inv_ne_zero hd0 (hJ.eq_zero_of_bandValue f P d⁻¹ (Φ hS.leftPart)
    (fun t _ hm => by simp only [P, if_pos hm]) (fun e he => ?_) c fun t => congrFun hc t)
  obtain ⟨v, hv⟩ : e.1.Nonempty := Finset.card_pos.1 (by rw [e.2.2]; omega)
  have hterm : ∀ t ∈ cellCofaces hS.piece.covered 1 e,
      C.rim t * P t * cellFace p K ρ coord 1 t e =
        ind (lab v) * (C.rim t * cellFace p K ρ coord 1 t e) := fun t ht => by
    by_cases h0 : C.rim t = 0
    · simp [h0]
    rw [hPval h0 ((hvert e hv).trans ((TorusTheorem.mem_cellCofaces hS.piece.covered).1 ht))
      fun ⟨c', _, hc'⟩ => he ⟨v, hvert e hv, c', hc'⟩]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  exact mul_eq_zero_of_right _ (congrFun (Incidence.dhat_dhat (C := C) 1 C.weight) e)

end IsLineSetting

end AnnulusLemma
