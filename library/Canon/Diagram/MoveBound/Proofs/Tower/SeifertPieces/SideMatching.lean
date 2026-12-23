/-
The sides of matched split levels are matched.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.MatchedPeriods
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.ChartFunctional
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.Shear

/-!
# Matched sides

Matched toral levels are split.  A shear of the inner tori that carries the periods over the solid
tori to each other matches the solid tori, and with the given map it matches the outer levels if
with that map it carries pairs of periods to pairs.

## Main results

* `LowDimensionalTopology.Tower.IsFibreClass.exists_line`: the fibre through every point of the chart.
* `LowDimensionalTopology.Tower.isSeifertMatched_solid`: the solid tori.
* `LowDimensionalTopology.Tower.IsSeifertMatched.outer`: the outer levels.
-/

open Set Complex Diagram
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath)
open NormalSurfaces.TorusUniqueness (IsToralPiece)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Euclidean three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {N : ℕ} {c : ℂ → E3} {d : E3 → ℂ} {T : Set E3}

/-- **The fibre through every point.**  If the first circle of a chart at the origin has the class
of the fibre, so has the one at every point. -/
theorem IsFibreClass.exists_line {X : Set E3} {h : ∀ x : X, FundamentalGroup X x}
    (hh : IsFibreClass X h) (hc : IsTorusChart N T c d) (hTX : T ⊆ X)
    (hfib : ∀ x : X, (x : E3) = c 0 → ∃ l : Path x x,
      (∀ s : unitInterval, (l s : E3) = c (s : ℝ)) ∧ fromPath (qmk l) = h x)
    (z : ℂ) (x : X) (hx : (x : E3) = c z) : ∃ l : Path x x,
      (∀ s : unitInterval, (l s : E3) = c (z + (s : ℝ))) ∧ fromPath (qmk l) = h x := by
  obtain ⟨F, hF⟩ := hc.exists_straightCircles 1 0
  have hF' : ∀ (s : ℝ) (z : ℂ), F (Circle.exp (2 * Real.pi * s), z) = c (z + s) := fun s z => by
    rw [hF]
    congr 1
    simp [Complex.real_smul]
  have hFX : ∀ w, F w ∈ X := fun ⟨w, z⟩ => by
    obtain ⟨r, rfl⟩ := Circle.exp_surjective w
    have := hF' (r / (2 * Real.pi)) z
    rw [mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0)] at this
    exact this ▸ hTX (hc.apply_mem _)
  let G : C(Circle × ℂ, X) := ⟨fun w => ⟨F w, hFX w⟩, F.continuous.subtype_mk _⟩
  have hG1 : ∀ w, (G (1, w) : E3) = c w := fun w => by
    show F (1, w) = _
    simpa using hF' 0 w
  obtain rfl : x = G (1, z) := Subtype.ext (hx.trans (hG1 z).symm)
  obtain ⟨l₀, hl₀, hl₀h⟩ := hfib (G (1, 0)) (hG1 0)
  obtain ⟨l, hl, hlh⟩ := exists_turn hh.natural G l₀ (fun s => Subtype.ext (by
    show _ = F (_, 0)
    rw [hl₀, hF', zero_add])) hl₀h 1 z
  refine ⟨l, fun s => ?_, hlh⟩
  rw [hl, one_mul]
  exact hF' s z

/-- A bijection of a torus, continuous on it, is a homeomorphism onto its image. -/
theorem IsTorusChart.exists_homeomorph (hc : IsTorusChart N T c d) {T' : Set E3} {g : E3 → E3}
    (hg : ContinuousOn g T) (hbij : BijOn g T T') :
    ∃ H : T ≃ₜ T', ∀ x, (H x : E3) = g x := by
  have hT : T = c '' (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) := (hc.image_square).symm
  have : CompactSpace T := isCompact_iff_compactSpace.1
    (hT ▸ (isCompact_Icc.reProdIm isCompact_Icc).image hc.continuous)
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := hbij.equiv g)
    ((hg.mapsToRestrict hbij.mapsTo : Continuous (hbij.mapsTo.restrict))), fun _ => rfl⟩

/-- The two tori of a split level are apart. -/
theorem IsSolidSplit.disjoint_frontiers {B : ℕ} {X V C : Set E3}
    {h : ∀ x : X, FundamentalGroup X x} {hV : ∀ x : V, FundamentalGroup V x}
    {hC : ∀ x : C, FundamentalGroup C x} (hs : IsSolidSplit B X h V C hV hC) :
    Disjoint (frontier X) (frontier V) :=
  disjoint_left.2 fun _ hzX hzV => hzX.2
    (hs.subset_interior (hs.level_left.polyhedron.isCompact.isClosed.frontier_subset hzV))

variable {V V' C C' X X' : Set E3} {hV : ∀ x : V, FundamentalGroup V x}
  {hV' : ∀ x : V', FundamentalGroup V' x} {cV cV' : ℂ → E3} {dV dV' : E3 → ℂ} {NV NV' : ℕ}
  {gV : E3 → E3} {k ε : ℤ}

/-- **The solid tori.**  A shear of the tori that carries the periods over one level to those over
the other matches them. -/
theorem isSeifertMatched_solid (hhV : IsFibreClass V hV) (hhV' : IsFibreClass V' hV')
    (hVc : IsClosed V) (hVc' : IsClosed V')
    (hcV : IsTorusChart NV (frontier V) cV dV) (hcV' : IsTorusChart NV' (frontier V') cV' dV')
    (hfib : ∀ x : V, (x : E3) = cV 0 → ∃ l : Path x x,
      (∀ s : unitInterval, (l s : E3) = cV (s : ℝ)) ∧ fromPath (qmk l) = hV x)
    (hfib' : ∀ x : V', (x : E3) = cV' 0 → ∃ l : Path x x,
      (∀ s : unitInterval, (l s : E3) = cV' (s : ℝ)) ∧ fromPath (qmk l) = hV' x)
    {bV : C(ℂ, frontier V)} {bV' : C(ℂ, frontier V')} (hbV : ∀ z, (bV z : E3) = cV z)
    (hbV' : ∀ z, (bV' z : E3) = cV' z) (hg : ContinuousOn gV (frontier V))
    (hbij : BijOn gV (frontier V) (frontier V'))
    (hgc : ∀ z, gV (cV z) = cV' (shearPlane k ε z))
    (hper : ∀ x : ℤ × ℤ, (x.1, k * x.1 + ε * x.2) ∈ sidePeriods bV V ↔ x ∈ sidePeriods bV' V')
    (hord : fibreOrders hV = fibreOrders hV') : IsSeifertMatched V hV V' hV' gV := by
  have hsub := hVc.frontier_subset
  have hsub' := hVc'.frontier_subset
  have hlat := hcV.isLatticeCover hbV
  have hlat' := hcV'.isLatticeCover hbV'
  obtain ⟨H, hH⟩ := hcV.exists_homeomorph hg hbij
  have hcomp : ∀ f : C(frontier V', Circle), periods bV (f.comp H) =
      ((periods bV' f).1, k * (periods bV' f).1 + ε * (periods bV' f).2) :=
    periods_comp_shear hlat hlat' fun z => Subtype.ext (by
      simp [hH, hbV, hbV', hgc])
  refine ⟨hg, hbij, fun x x' hx hxg => ?_, fun F' => ?_, fun F => ?_, hord⟩
  · have hz := (hcV.section_spec x hx).1
    obtain ⟨l, hl, hlh⟩ := hhV.exists_line hcV hsub hfib (dV x) x hz.symm
    obtain ⟨l', hl', hlh'⟩ := hhV'.exists_line hcV' hsub' hfib' (shearPlane k ε (dV x)) x'
      (by rw [hxg, ← hgc, hz])
    refine ⟨l, l', fun s => ⟨hl s ▸ hcV.apply_mem _, ?_⟩, hlh, hlh'⟩
    rw [hl, hl', hgc, shearPlane_add_ofReal]
  · obtain ⟨F, hF, hFg⟩ := exists_extension_of_mem_sidePeriods hlat isClosed_frontier _
      (hcomp _ ▸ (hper _).2 (periods_comp_inclusion_mem hsub' bV' F'))
    exact ⟨⟨V.domRestrict F, hF.domRestrict⟩, fun x x' hx hxg =>
      (hFg ⟨x, hx⟩).trans (congrArg F' (Subtype.ext ((hH _).trans hxg.symm)))⟩
  · have hf : ∀ f : C(frontier V, Circle),
        (f.comp (H.symm : C(frontier V', frontier V))).comp
          (H : C(frontier V, frontier V')) = f := fun f =>
      ContinuousMap.ext fun y => by simp
    obtain ⟨F', hF', hFg⟩ := exists_extension_of_mem_sidePeriods hlat' isClosed_frontier
      ((F.comp ⟨inclusion hsub, continuous_inclusion hsub⟩).comp
        (H.symm : C(frontier V', frontier V)))
      ((hper _).1 (hcomp _ ▸ (hf _).symm ▸ periods_comp_inclusion_mem hsub bV F))
    refine ⟨⟨V'.domRestrict F', hF'.domRestrict⟩, fun x x' hx hxg => ?_⟩
    have := hFg (H ⟨x, hx⟩)
    rw [hH, ← hxg] at this
    refine Eq.symm (this.trans ?_)
    simp [inclusion]

/-- **A loop of the torus of the level has the class of the fibre in the outer level** if it has
it in the level: the torus injects. -/
theorem IsSolidSplit.exists_loop_right {B t : ℕ} {X V C : Set E3}
    {h : ∀ x : X, FundamentalGroup X x} {hV : ∀ x : V, FundamentalGroup V x}
    {hC : ∀ x : C, FundamentalGroup C x} (hs : IsSolidSplit B X h V C hV hC)
    (hX : IsSeifertLevel t X h) (hT : IsToralPiece X) {χ : ℂ → E3}
    (hχ : IsTorusChart N (frontier X) χ d)
    (hfibX : ∀ x : C, (x : E3) = χ 0 → ∃ l : Path x x,
      (∀ s : unitInterval, (l s : E3) = χ (s : ℝ)) ∧ fromPath (qmk l) = hC x)
    (x : X) (y : C) (hxy : (x : E3) = y) (L : Path x x)
    (hL : ∀ s, (L s : E3) ∈ frontier X) (hLh : fromPath (qmk L) = h x) :
    ∃ l : Path y y, (∀ s, (l s : E3) = L s) ∧ fromPath (qmk l) = hC y := by
  have hxfr : (x : E3) ∈ frontier X := by simpa using hL 0
  have hCsub : frontier X ⊆ C := fun z hz =>
    hs.level_right.polyhedron.isCompact.isClosed.frontier_subset (hs.frontier_right ▸ Or.inl hz)
  obtain ⟨l₁, hl₁, hl₁h⟩ := hs.level_right.isFibreClass.exists_line hχ hCsub hfibX (d x) y
    (hxy.symm.trans (hχ.section_spec _ hxfr).1.symm)
  let i : C(C, X) := ⟨inclusion hs.subset_right, continuous_inclusion _⟩
  obtain rfl : i y = x := Subtype.ext hxy.symm
  let B := Canon.manifoldBoundary 3 X
  have hmem : ∀ {z : X}, (z : E3) ∈ frontier X → z ∈ B := fun hz =>
    hX.manifoldBoundary_eq.superset hz
  let x₀ : B := ⟨i y, hmem hxfr⟩
  let lb : Path x₀ x₀ := ⟨⟨fun s => ⟨L s, hmem (hL s)⟩, by fun_prop⟩, Subtype.ext L.source,
    Subtype.ext L.target⟩
  let lb₁ : Path x₀ x₀ :=
    ⟨⟨fun s => ⟨i (l₁ s), hmem (show (l₁ s : E3) ∈ _ from hl₁ s ▸ hχ.apply_mem _)⟩, by fun_prop⟩,
      Subtype.ext (congrArg i l₁.source), Subtype.ext (congrArg i l₁.target)⟩
  have he : fromPath (qmk lb) = fromPath (qmk lb₁) := hT.isPi1Injective x₀ (by
    show FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X)) x₀ _ =
      FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X)) x₀ _
    refine hLh.trans ?_
    rw [show h (i y) = FundamentalGroup.map i y (hC y) from (hs.map_right hs.subset_right y).symm,
      ← hl₁h]
    rfl)
  let κ : C(B, C) :=
    ⟨fun z => ⟨z.1.1, hCsub (hX.manifoldBoundary_eq.subset z.2)⟩, by fun_prop⟩
  have hκ : κ x₀ = y := Subtype.ext rfl
  refine ⟨(lb.map κ.continuous).cast hκ.symm hκ.symm, fun s => rfl, ?_⟩
  rw [← hl₁h]
  exact congrArg (FundamentalGroup.map κ x₀) he

/-- **The outer levels.**  With the given map, a shear of the inner tori that carries pairs of
periods to pairs matches the outer levels. -/
theorem IsSeifertMatched.outer {t t' B B' N' : ℕ} {h : ∀ x : X, FundamentalGroup X x}
    {h' : ∀ x : X', FundamentalGroup X' x} {hC : ∀ x : C, FundamentalGroup C x}
    {hC' : ∀ x : C', FundamentalGroup C' x} {g gC : E3 → E3} (hm : IsSeifertMatched X h X' h' g)
    (hX : IsSeifertLevel t X h) (hX' : IsSeifertLevel t' X' h') (hT : IsToralPiece X)
    (hT' : IsToralPiece X') (hs : IsSolidSplit B X h V C hV hC)
    (hs' : IsSolidSplit B' X' h' V' C' hV' hC') {χ χ' : ℂ → E3} {d' : E3 → ℂ}
    (hχ : IsTorusChart N (frontier X) χ d) (hχ' : IsTorusChart N' (frontier X') χ' d')
    (hcV : IsTorusChart NV (frontier V) cV dV) (hcV' : IsTorusChart NV' (frontier V') cV' dV')
    (hfibC : ∀ x : C, (x : E3) = cV 0 → ∃ l : Path x x,
      (∀ s : unitInterval, (l s : E3) = cV (s : ℝ)) ∧ fromPath (qmk l) = hC x)
    (hfibX : ∀ x : C, (x : E3) = χ 0 → ∃ l : Path x x,
      (∀ s : unitInterval, (l s : E3) = χ (s : ℝ)) ∧ fromPath (qmk l) = hC x)
    (hfibC' : ∀ x : C', (x : E3) = cV' 0 → ∃ l : Path x x,
      (∀ s : unitInterval, (l s : E3) = cV' (s : ℝ)) ∧ fromPath (qmk l) = hC' x)
    (hfibX' : ∀ x : C', (x : E3) = χ' 0 → ∃ l : Path x x,
      (∀ s : unitInterval, (l s : E3) = χ' (s : ℝ)) ∧ fromPath (qmk l) = hC' x)
    {bV : C(ℂ, frontier V)} {bV' : C(ℂ, frontier V')} {bX : C(ℂ, frontier X)}
    {bX' : C(ℂ, frontier X')} (hbV : ∀ z, (bV z : E3) = cV z)
    (hbV' : ∀ z, (bV' z : E3) = cV' z) (hbX : ∀ z, (bX z : E3) = χ z)
    (hbX' : ∀ z, (bX' z : E3) = χ' z) (hg : ContinuousOn gV (frontier V))
    (hbij : BijOn gV (frontier V) (frontier V'))
    (hgc : ∀ z, gV (cV z) = cV' (shearPlane k ε z))
    (hCV : EqOn gC gV (frontier V)) (hCX : EqOn gC g (frontier X)) {j δ : ℤ}
    (hlin : let gT : C(frontier X, frontier X') :=
        ⟨hm.bijOn.mapsTo.restrict, hm.continuousOn.mapsToRestrict hm.bijOn.mapsTo⟩
      ∀ f : C(frontier X', Circle), periods bX (f.comp gT) =
        ((periods bX' f).1, j * (periods bX' f).1 + δ * (periods bX' f).2))
    (hper : ∀ x y : ℤ × ℤ, ((x.1, k * x.1 + ε * x.2), (y.1, j * y.1 + δ * y.2)) ∈
      pairPeriods bV bX C ↔ (x, y) ∈ pairPeriods bV' bX' C')
    (hord : fibreOrders hC = fibreOrders hC') : IsSeifertMatched C hC C' hC' gC := by
  have hclC := hs.level_right.polyhedron.isCompact.isClosed
  have hclC' := hs'.level_right.polyhedron.isCompact.isClosed
  have hVC : frontier V ⊆ C := fun z hz =>
    hclC.frontier_subset (hs.frontier_right ▸ Or.inr hz)
  have hXC : frontier X ⊆ C := fun z hz =>
    hclC.frontier_subset (hs.frontier_right ▸ Or.inl hz)
  have hVC' : frontier V' ⊆ C' := fun z hz =>
    hclC'.frontier_subset (hs'.frontier_right ▸ Or.inr hz)
  have hXC' : frontier X' ⊆ C' := fun z hz =>
    hclC'.frontier_subset (hs'.frontier_right ▸ Or.inl hz)
  have hdis := hs.disjoint_frontiers
  have hdis' := hs'.disjoint_frontiers
  have hlatV := hcV.isLatticeCover hbV
  have hlatV' := hcV'.isLatticeCover hbV'
  have hlatX := hχ.isLatticeCover hbX
  have hlatX' := hχ'.isLatticeCover hbX'
  obtain ⟨H, hH⟩ := hcV.exists_homeomorph hg hbij
  obtain ⟨K, hK⟩ := hχ.exists_homeomorph hm.continuousOn hm.bijOn
  have hcompV : ∀ f : C(frontier V', Circle), periods bV (f.comp H) =
      ((periods bV' f).1, k * (periods bV' f).1 + ε * (periods bV' f).2) :=
    periods_comp_shear hlatV hlatV' fun z => Subtype.ext (by simp [hH, hbV, hbV', hgc])
  have hcompX : ∀ f : C(frontier X', Circle), periods bX (f.comp K) =
      ((periods bX' f).1, j * (periods bX' f).1 + δ * (periods bX' f).2) := fun f => by
    rw [← hlin f]
    exact congrArg (periods bX) (ContinuousMap.ext fun y => congrArg f (Subtype.ext (hK y)))
  refine ⟨?_, ?_, fun x x' hx hxg => ?_, fun F' => ?_, fun F => ?_, hord⟩
  · rw [hs.frontier_right]
    exact (hm.continuousOn.congr hCX).union_of_isClosed (hg.congr hCV) isClosed_frontier
      isClosed_frontier
  · rw [hs.frontier_right, hs'.frontier_right]
    have h1 : BijOn gC (frontier X) (frontier X') := hm.bijOn.congr hCX.symm
    have h2 : BijOn gC (frontier V) (frontier V') := hbij.congr hCV.symm
    exact h1.union h2 ((injOn_union hdis).2 ⟨h1.injOn, h2.injOn, fun a ha b hb e =>
      disjoint_left.1 hdis' (h1.mapsTo ha) (e ▸ h2.mapsTo hb)⟩)
  · rcases hs.frontier_right.subset hx with hxX | hxV
    · rw [hCX hxX] at hxg
      obtain ⟨L, L', hLL, hLh, hLh'⟩ := hm.fibre (inclusion hs.subset_right x)
        (inclusion hs'.subset_right x') hxX hxg
      obtain ⟨l, hl, hlh⟩ := hs.exists_loop_right hX hT hχ hfibX _ x rfl L
        (fun s => (hLL s).1) hLh
      obtain ⟨l', hl', hlh'⟩ := hs'.exists_loop_right hX' hT' hχ' hfibX' _ x' rfl L'
        (fun s => (hLL s).2 ▸ hm.bijOn.mapsTo (hLL s).1) hLh'
      exact ⟨l, l', fun s => ⟨hl s ▸ hs.frontier_right ▸ Or.inl (hLL s).1,
        by rw [hl', (hLL s).2, hl, hCX (hLL s).1]⟩, hlh, hlh'⟩
    · rw [hCV hxV] at hxg
      have hz := (hcV.section_spec x hxV).1
      obtain ⟨l, hl, hlh⟩ := hs.level_right.isFibreClass.exists_line hcV hVC hfibC (dV x) x hz.symm
      obtain ⟨l', hl', hlh'⟩ := hs'.level_right.isFibreClass.exists_line hcV' hVC' hfibC'
        (shearPlane k ε (dV x)) x' (by rw [hxg, ← hgc, hz])
      refine ⟨l, l', fun s => ⟨hl s ▸ hs.frontier_right ▸ Or.inr (hcV.apply_mem _), ?_⟩,
        hlh, hlh'⟩
      rw [hl, hl', hCV (hcV.apply_mem _), hgc, shearPlane_add_ofReal]
  · have hmem := (hper _ _).2 (periods_comp_inclusion_mem_pair hVC' hXC' bV' bX' F')
    rw [← hcompV, ← hcompX] at hmem
    obtain ⟨F, hF, hFV, hFX⟩ := exists_extension_of_mem_pairPeriods hlatV hlatX isClosed_frontier
      isClosed_frontier hdis.symm _ _ hmem
    refine ⟨⟨C.domRestrict F, hF.domRestrict⟩, fun x x' hx hxg => ?_⟩
    rcases hs.frontier_right.subset hx with hxX | hxV
    · exact (hFX ⟨x, hxX⟩).trans
        (congrArg F' (Subtype.ext ((hK _).trans ((hCX hxX).symm.trans hxg.symm))))
    · exact (hFV ⟨x, hxV⟩).trans
        (congrArg F' (Subtype.ext ((hH _).trans ((hCV hxV).symm.trans hxg.symm))))
  · set fV := (F.comp ⟨inclusion hVC, continuous_inclusion hVC⟩).comp
      (H.symm : C(frontier V', frontier V)) with hfV
    set fX := (F.comp ⟨inclusion hXC, continuous_inclusion hXC⟩).comp
      (K.symm : C(frontier X', frontier X)) with hfX
    have hmem := periods_comp_inclusion_mem_pair hVC hXC bV bX F
    rw [show F.comp ⟨inclusion hVC, continuous_inclusion hVC⟩ = fV.comp H from
        ContinuousMap.ext fun y => by simp [hfV],
      show F.comp ⟨inclusion hXC, continuous_inclusion hXC⟩ = fX.comp K from
        ContinuousMap.ext fun y => by simp [hfX], hcompV, hcompX, hper] at hmem
    obtain ⟨F', hF', hFV, hFX⟩ := exists_extension_of_mem_pairPeriods hlatV' hlatX'
      isClosed_frontier isClosed_frontier hdis'.symm fV fX hmem
    refine ⟨⟨C'.domRestrict F', hF'.domRestrict⟩, fun x x' hx hxg => ?_⟩
    rcases hs.frontier_right.subset hx with hxX | hxV
    · have := hFX (K ⟨x, hxX⟩)
      rw [hK, show g x = (x' : E3) from (hCX hxX).symm.trans hxg.symm] at this
      refine Eq.symm (this.trans ?_)
      simp [hfX, inclusion]
    · have := hFV (H ⟨x, hxV⟩)
      rw [hH, show gV x = (x' : E3) from (hCV hxV).symm.trans hxg.symm] at this
      refine Eq.symm (this.trans ?_)
      simp [hfV, inclusion]

end LowDimensionalTopology.Tower

end
