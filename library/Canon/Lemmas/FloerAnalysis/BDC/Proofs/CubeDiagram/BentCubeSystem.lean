/-
The resolutions of the system of a pictured layout.
-/
import Canon.Lemmas.BranchedCover.Existence
import Canon.Lemmas.BranchedCover.Connected
import Canon.Lemmas.FloerAnalysis.BDC.CoverHomology
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.BentDiagram
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.BentPicture
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.CubeSystem
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripModelled

/-!
# The double covers of the resolutions on the system of a layout

In a smooth model of the circles of a pictured layout let each crossing have a square whose
crosscut lies over the bend of the smoothings.  Then the circle through a square, changed by the
crosscut and one of its arcs, lies over a bent chord, so the changed systems are Heegaard diagrams
of the double covers of every link that a resolution presents.

## Main definitions

* `FloerAnalysis.BDC.StripLayout.IsBentCut`: where the squares and crosscuts lie.

## Main results

* `FloerAnalysis.BDC.StripLayout.IsBentCut.isDiagram`: a smoothing on the system.
* `FloerAnalysis.BDC.StripLayout.IsBentCut.cover`,
  `FloerAnalysis.BDC.StripLayout.IsBentCut.exists_isDiagram`: the resolutions of a code.
* `FloerAnalysis.BDC.StripLayout.IsPictured.exists_isDoubleBranchedCover`: the double covers.
-/

open Set Metric Topology Manifold Manifold3 Diagram BranchedCover BranchedCover.BridgeModel
open scoped Manifold

noncomputable section

namespace FloerAnalysis.BDC.StripLayout

open StripModel Canon.Floer.Heegaard

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

variable {g : ℕ} {X : Type} (L : StripLayout g X)

/-- The branch points of the under strand are its ends. -/
theorem eq_underEnd_of_carrier {x : X} {v : ℝ} (hv : v ∈ Icc (-1 : ℝ) (1 / 2))
    (h : L.stripPoint x ⟨0, v⟩ ∈ L.data.carrier) : v = -1 ∨ v = 1 / 2 := by
  have hmem : (⟨0, v⟩ : ℂ) ∈ lowerArc (L.turn x) (.cross : LowerRole (L.num x)) :=
    mem_lowerArc_cross.2 ⟨rfl, hv⟩
  obtain ⟨r, b, e⟩ := L.exists_lowerEnd_of_mem_points (lowerArc_subset_strip _ hmem)
    ((L.data.equatorPoint_mem_carrier_iff g.succ_pos _).1 h)
  have hr : r = .cross := by
    by_contra hne
    have hd := L.data.disjoint_lower (fun h' => hne (Sigma.mk.inj_iff.1
      (L.lowerIdx.injective h')).2.eq : L.lowerIdx ⟨x, r⟩ ≠ L.lowerIdx ⟨x, .cross⟩)
    simp only [L.lower_eq] at hd
    refine disjoint_left.1 hd (mem_image_of_mem _ ?_) (mem_image_of_mem _ hmem)
    rw [e]
    cases b
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  subst hr
  cases b
  · exact Or.inl (congrArg Complex.im e)
  · exact Or.inr (congrArg Complex.im e)

/-- The heights of the part of the under strand that stays in a smoothing. -/
def keptHeights (y : ℝ) (c : Bool) : Set ℝ :=
  bif c then Ioc y (1 / 2) else Ico (-1) y

/-- The bent chord is the part that stays with the bend. -/
theorem stripPoint_bentChord (x : X) {y : ℝ} (hy : y ∈ Ioo (-(2 / 5)) 0) (c : Bool) :
    L.stripPoint x '' bentChord y c = L.stripPoint x '' segment ℝ ⟨0, y⟩ ⟨-(1 / 2), 0⟩ ∪
      (fun v : ℝ => L.stripPoint x ⟨0, v⟩) '' keptHeights y c := by
  obtain ⟨hy0, hy1⟩ := hy
  rw [← image_image (L.stripPoint x) (fun v : ℝ => (⟨0, v⟩ : ℂ)), ← image_union]
  refine congrArg (L.stripPoint x '' ·) (Subset.antisymm ?_ ?_)
  · rintro z (hz | hz)
    · have key : z.re = 0 ∧ (z.im = y ∨ z.im ∈ keptHeights y c) := by
        cases c
        · rw [show underEnd false = (⟨0, -1⟩ : ℂ) from rfl,
            mem_segment_im (show (-1 : ℝ) ≤ y by linarith)] at hz
          obtain ⟨h0, h1, h2⟩ := hz
          exact ⟨h0, h2.eq_or_lt.imp id fun h => ⟨h1, h⟩⟩
        · rw [show underEnd true = (⟨0, 1 / 2⟩ : ℂ) from rfl, segment_symm,
            mem_segment_im (show y ≤ (1 : ℝ) / 2 by linarith)] at hz
          obtain ⟨h0, h1, h2⟩ := hz
          exact ⟨h0, (h1.eq_or_lt.imp Eq.symm fun h => ⟨h, h2⟩)⟩
      obtain ⟨h0, h | h⟩ := key
      · rw [show z = ⟨0, y⟩ from Complex.ext h0 h]
        exact Or.inl (left_mem_segment ℝ _ _)
      · exact Or.inr ⟨z.im, h, Complex.ext h0.symm rfl⟩
    · exact Or.inl hz
  · rintro z (hz | ⟨v, hv, rfl⟩)
    · exact Or.inr hz
    · left
      cases c
      · exact (mem_segment_im (show (-1 : ℝ) ≤ y by linarith)).2 ⟨rfl, hv.1, hv.2.le⟩
      · rw [segment_symm]
        exact (mem_segment_im (show y ≤ (1 : ℝ) / 2 by linarith)).2 ⟨rfl, hv.1.le, hv.2⟩

section Cut

variable {Y : Type*} [TopologicalSpace Y] {π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {s : Fin 2 → C(L.data.upperOff, Y)} {root : X} {α β : Fin g → Circle → Y}
  {H : PointedHeegaardDiagram} {j : H.surface → Y} {K : CutSquares H X}

/-- The first corners of the squares lie over the under strand below the bend, the corners across
above it, and the crosscuts over the segment from the bend to the inner end of the gap. -/
structure IsBentCut (π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (j : H.surface → Y)
    (K : CutSquares H X) (y : ℝ) : Prop where
  height : y ∈ Ioo (-(2 / 5)) 0
  corner : ∀ x, ∃ v ∈ Ico (-1) y, π (j (K.corner x).1) = L.stripPoint x ⟨0, v⟩
  across : ∀ x, ∃ v ∈ Ioc y (1 / 2),
    π (j (K.frame.edgeStep false (K.corner x)).1) = L.stripPoint x ⟨0, v⟩
  cut_zero : ∀ x, π (j (K.cut x 0)) = L.stripPoint x ⟨0, y⟩
  cut_one : ∀ x, π (j (K.cut x 1)) = L.stripPoint x ⟨0, y⟩
  cut_image : ∀ x, j '' (K.cut x '' Icc 0 1) =
    π ⁻¹' (L.stripPoint x '' segment ℝ ⟨0, y⟩ ⟨-(1 / 2), 0⟩)

namespace IsBentCut

variable [T2Space Y] {L} {y : ℝ} (hb : L.IsBentCut π j K y)

include hb

omit [T2Space Y] in
/-- The two ends of a crosscut are the two points over the bend. -/
theorem eq_cut_of_bend (hπ : IsDoubleBranchedCover π L.data.carrier) (hj : IsEmbedding j)
    (x : X) {p : H.surface} (hp : π (j p) = L.stripPoint x ⟨0, y⟩) :
    p = K.cut x 0 ∨ p = K.cut x 1 := by
  have hB : L.stripPoint x ⟨0, y⟩ ∉ L.data.carrier := fun h => by
    rcases L.eq_underEnd_of_carrier ⟨by linarith [hb.height.1], by linarith [hb.height.2]⟩ h with
      e | e <;> linarith [hb.height.1, hb.height.2]
  obtain ⟨-, U, hxU, -, -, E, hE⟩ := hπ.1 _ hB
  have hmem : ∀ {q : H.surface}, π (j q) = L.stripPoint x ⟨0, y⟩ → j q ∈ π ⁻¹' U := fun h => by
    rw [mem_preimage, h]
    exact hxU
  have hfst : ∀ {q : H.surface} (h : π (j q) = L.stripPoint x ⟨0, y⟩),
      (E ⟨j q, hmem h⟩).1 = ⟨_, hxU⟩ := fun h => Subtype.ext ((hE _).trans h)
  have hkey : ∀ {q q' : H.surface} (h : π (j q) = L.stripPoint x ⟨0, y⟩)
      (h' : π (j q') = L.stripPoint x ⟨0, y⟩),
      (E ⟨j q, hmem h⟩).2 = (E ⟨j q', hmem h'⟩).2 → q = q' := fun h h' e =>
    hj.injective (congrArg Subtype.val
      (E.injective (Prod.ext ((hfst h).trans (hfst h').symm) e)))
  have hne : (E ⟨j (K.cut x 0), hmem (hb.cut_zero x)⟩).2 ≠
      (E ⟨j (K.cut x 1), hmem (hb.cut_one x)⟩).2 := fun e =>
    zero_ne_one (K.cut_injOn x (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
      (hkey (hb.cut_zero x) (hb.cut_one x) e))
  have h2 : ∀ a b c : Fin 2, b ≠ c → a = b ∨ a = c := by decide
  exact (h2 (E ⟨j p, hmem hp⟩).2 _ _ hne).imp (hkey hp (hb.cut_zero x)) (hkey hp (hb.cut_one x))

omit [T2Space Y] hb in
/-- The circle of a corner over the under strand is the one over that strand. -/
theorem image_alpha_of_corner (x : X) {v : ℝ} (hv : v ∈ Icc (-1) (1 / 2))
    (hcor : π (j (K.corner x).1) = L.stripPoint x ⟨0, v⟩)
    (hover : L.IsOverLayout π root α β)
    (hd : Pairwise fun a b => Disjoint (range (α a)) (range (α b)))
    {e : Fin (H.genus + H.numBasepoints - 1) → Fin g}
    (he : ∀ i, j '' H.curves.alpha i = range (α (e i))) :
    j '' H.curves.alpha (K.circle x) = L.crossCircle π x := by
  obtain ⟨a, ha⟩ := L.exists_alpha_cross hover x
  have h1 : j (K.corner x).1 ∈ range (α a) := ha.ge (by
    rw [crossCircle, mem_preimage, hcor]
    exact mem_image_of_mem _ (mem_lowerArc_cross.2 ⟨rfl, hv⟩))
  have h2 : j (K.corner x).1 ∈ range (α (e (K.circle x))) :=
    (he _).le (mem_image_of_mem j (K.corner_mem_circle x))
  obtain rfl : e (K.circle x) = a := by
    by_contra hne
    exact disjoint_left.1 (hd hne) h2 h1
  rw [he, ha]

omit [T2Space Y] in
/-- **The arcs that stay.**  They lie over the parts of the under strand that stay. -/
theorem image_keptArc (hπ : IsDoubleBranchedCover π L.data.carrier) (hj : IsEmbedding j)
    (hjr : range j = π ⁻¹' equator) (x : X)
    (hcirc : j '' H.curves.alpha (K.circle x) = L.crossCircle π x) (c : Bool) :
    j '' K.keptArc (K.cut x) x c =
      π ⁻¹' ((fun v : ℝ => L.stripPoint x ⟨0, v⟩) '' keptHeights y c) := by
  obtain ⟨hy0, hy1⟩ := hb.height
  set P : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun v => L.stripPoint x ⟨0, v⟩ with hP
  have hPc : Continuous P := (continuous_equatorPoint.comp (L.place x).continuous).comp
    (Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id))
  have hPi : Function.Injective P := fun a b e =>
    congrArg Complex.im ((L.place x).injective (equatorPoint_injective e))
  have hcross : ∀ p : H.surface, p ∈ H.curves.alpha (K.circle x) ↔
      π (j p) ∈ P '' Icc (-1 : ℝ) (1 / 2) := fun p => by
    rw [← hj.injective.mem_set_image (s := H.curves.alpha (K.circle x)), hcirc, crossCircle,
      mem_preimage]
    constructor
    · rintro ⟨z, hz, e⟩
      obtain ⟨h0, h⟩ := mem_lowerArc_cross.1 hz
      exact ⟨z.im, h, (congrArg (L.stripPoint x) (Complex.ext h0.symm rfl :
        (⟨0, z.im⟩ : ℂ) = z)).trans e⟩
    · rintro ⟨v, hv, e⟩
      exact ⟨_, mem_lowerArc_cross.2 ⟨rfl, hv⟩, e⟩
  set S : Set H.surface := H.curves.alpha (K.circle x) \ {K.cut x 0, K.cut x 1}
  set A : Set H.surface := (fun p => π (j p)) ⁻¹' (P '' keptHeights y c)
  have hne : ∀ p ∈ S, π (j p) ≠ P y := fun p hp e => hp.2 (by
    rcases hb.eq_cut_of_bend hπ hj x e with h | h
    exacts [Or.inl h, Or.inr h])
  have hsub : keptHeights y c ⊆ Icc (-1) (1 / 2) := by
    cases c
    exacts [fun v hv => ⟨hv.1, by linarith [hv.2]⟩, fun v hv => ⟨by linarith [hv.1], hv.2⟩]
  have hynot : y ∉ keptHeights y c := by
    cases c <;> simp [keptHeights]
  have hAS : A ⊆ S := fun p hp => by
    obtain ⟨v, hv, e⟩ := hp
    refine ⟨(hcross p).2 ⟨v, hsub hv, e⟩, ?_⟩
    rintro (rfl | rfl)
    · exact hynot (hPi (e.trans (hb.cut_zero x)) ▸ hv)
    · exact hynot (hPi (e.trans (hb.cut_one x)) ▸ hv)
  -- the part that stays is connected
  have hA : IsPreconnected A := by
    have hpre : IsPreconnected (π ⁻¹' (P '' keptHeights y c)) := by
      have hbr : ∀ b, L.stripPoint x (underEnd b) ∈ L.data.carrier := fun b =>
        (L.data.equatorPoint_mem_carrier_iff g.succ_pos _).2
          (L.dir_place_lowerEnd_mem_points x .cross b)
      refine isPreconnected_preimage_of_mem hπ (IsPreconnected.image ?_ _ hPc.continuousOn)
        (b := P (bif c then 1 / 2 else -1)) ?_ ?_
      · cases c
        exacts [isPreconnected_Ico, isPreconnected_Ioc]
      · refine mem_image_of_mem _ ?_
        cases c
        exacts [⟨le_rfl, show (-1 : ℝ) < y by linarith⟩, ⟨show y < 1 / 2 by linarith, le_rfl⟩]
      · cases c
        exacts [hbr false, hbr true]
    have hAimg : j '' A = π ⁻¹' (P '' keptHeights y c) := by
      refine Subset.antisymm (image_subset_iff.2 fun p hp => hp) fun w hw => ?_
      obtain ⟨p, rfl⟩ : w ∈ range j := hjr.ge (by
        obtain ⟨v, -, e⟩ := hw
        show π w ∈ equator
        rw [← e]
        exact equatorPoint_mem_equator _)
      exact mem_image_of_mem _ hw
    exact hj.isInducing.isPreconnected_image.1 (hAimg ▸ hpre)
  obtain ⟨p₀, hp₀, hdef⟩ : ∃ p₀, p₀ ∈ A ∧ K.keptArc (K.cut x) x c = connectedComponentIn S p₀ := by
    cases c
    · obtain ⟨v, hv, e⟩ := hb.corner x
      exact ⟨_, ⟨v, hv, e.symm⟩, rfl⟩
    · obtain ⟨v, hv, e⟩ := hb.across x
      exact ⟨_, ⟨v, hv, e.symm⟩, rfl⟩
  have hcomp : connectedComponentIn S p₀ = A := by
    refine Subset.antisymm (fun p hp => ?_)
      (hA.subset_connectedComponentIn hp₀ hAS)
    set C := connectedComponentIn S p₀
    have hcont : Continuous fun p => π (j p) :=
      (continuous_of_isDoubleBranchedCover hπ).comp hj.continuous
    let T : Bool → Set ℝ := fun b => bif b then Icc y (1 / 2) else Icc (-1) y
    have hTc : ∀ b, IsClosed ((fun p => π (j p)) ⁻¹' (P '' T b)) := fun b => by
      refine IsClosed.preimage hcont (IsCompact.isClosed (IsCompact.image ?_ hPc))
      cases b <;> exact isCompact_Icc
    have hcase : ∀ q ∈ C, ∀ b, q ∈ (fun p => π (j p)) ⁻¹' (P '' T b) →
        π (j q) ∈ P '' keptHeights y b := by
      intro q hq b hqb
      obtain ⟨v, hv, e⟩ := hqb
      have hvy : v ≠ y := fun h => hne q (connectedComponentIn_subset _ _ hq) (h ▸ e.symm)
      refine ⟨v, ?_, e⟩
      cases b
      exacts [⟨hv.1, lt_of_le_of_ne hv.2 hvy⟩, ⟨lt_of_le_of_ne hv.1 (Ne.symm hvy), hv.2⟩]
    have hdisj : ∀ {q : H.surface}, π (j q) ∈ P '' keptHeights y c →
        π (j q) ∉ P '' keptHeights y (!c) := by
      rintro q ⟨v, hv, e⟩ ⟨w, hw, e'⟩
      obtain rfl := hPi (e.trans e'.symm)
      cases c
      · exact absurd hv.2 (not_lt.2 hw.1.le)
      · exact absurd hw.2 (not_lt.2 hv.1.le)
    have hsplit := (isPreconnected_iff_subset_of_disjoint_closed.1
      (isPreconnected_connectedComponentIn (F := S) (x := p₀))) _ _ (hTc c) (hTc (!c))
      (fun q hq => by
        obtain ⟨v, hv, e⟩ := (hcross q).1 (connectedComponentIn_subset _ _ hq).1
        rcases le_total v y with h | h <;> cases c
        exacts [Or.inl ⟨v, ⟨hv.1, h⟩, e⟩, Or.inr ⟨v, ⟨hv.1, h⟩, e⟩,
          Or.inr ⟨v, ⟨h, hv.2⟩, e⟩, Or.inl ⟨v, ⟨h, hv.2⟩, e⟩])
      (eq_empty_iff_forall_notMem.2 fun q ⟨hq, h1, h2⟩ =>
        hdisj (hcase q hq c h1) (hcase q hq (!c) h2))
    rcases hsplit with h | h
    · exact hcase p hp c (h hp)
    · exact absurd (hcase p₀ (mem_connectedComponentIn (hAS hp₀)) (!c)
        (h (mem_connectedComponentIn (hAS hp₀)))) (hdisj hp₀)
  rw [hdef, hcomp]
  refine Subset.antisymm (image_subset_iff.2 fun p hp => hp) fun w hw => ?_
  obtain ⟨p, rfl⟩ : w ∈ range j := hjr.ge (by
    obtain ⟨v, -, e⟩ := hw
    show π w ∈ equator
    rw [← e]
    exact equatorPoint_mem_equator _)
  exact mem_image_of_mem _ hw

/-- **A smoothing on the system.** -/
theorem isDiagram (hπ : IsDoubleBranchedCover π L.data.carrier)
    (hM : L.IsModel π s α β H j) (hover : L.IsOverLayout π root α β)
    (hd : Pairwise fun a b => Disjoint (range (α a)) (range (α b))) [DecidableEq X] (S : Finset X)
    (t : X → Bool) {Y' : Type} [TopologicalSpace Y'] [T2Space Y']
    {π' : Y' → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hπ' : IsDoubleBranchedCover π'
      (L.smoothedData hb.height (fun c => if c ∈ S then some (t c) else none) fun _ => true).carrier) :
    ∃ (ι : H.surface → Y') (H₁ H₂ : Set Y'),
      K.IsDiagram K.cut H.curves.beta S t ι H₁ H₂ := by
  obtain ⟨hj, hjr, hgen, hnum, hα, hβ, -⟩ := hM
  obtain rfl : H.genus + H.numBasepoints - 1 = g := by omega
  set v : X → Option Bool := fun c => if c ∈ S then some (t c) else none
  have : Nonempty Y' :=
    ⟨(surjective_of_isDoubleBranchedCover hπ' (equatorPoint 0)).choose⟩
  obtain ⟨T, a, b, hTc, hTi, hTim, hD, hbeq, hakeep, hachange⟩ :=
    L.exists_smoothed_diagram hb.height hπ hover v hπ'
  have hmem : ∀ p, j p ∈ π ⁻¹' equator := fun p => hjr.le (mem_range_self p)
  have hι : IsEmbedding (T ∘ j) :=
    ((hTc.comp_continuous hj.continuous hmem).isClosedEmbedding
      fun p q e => hj.injective (hTi (hmem p) (hmem q) e)).isEmbedding
  have hrange : range (T ∘ j) = π' ⁻¹' range (ClosedBall.hemisphere (n := 3) (-1)) ∩
      π' ⁻¹' range (ClosedBall.hemisphere (n := 3) 1) := by
    rw [range_comp, hjr, hTim]
  refine ⟨T ∘ j, _, _, hι, hrange, a, b, hD, fun i => ?_, fun i => ?_⟩
  · have hcirc : ∀ x, j '' H.curves.alpha (K.circle x) = L.crossCircle π x := fun x => by
      obtain ⟨w, hw, hcor⟩ := hb.corner x
      exact image_alpha_of_corner x ⟨hw.1, by linarith [hw.2, hb.height.2]⟩ hcor hover hd
        (e := id) fun i => hα i i rfl
    have hinj : ∀ x x', L.crossCircle π x = L.crossCircle π x' → x = x' := fun x x' e => by
      rw [← hcirc, ← hcirc] at e
      have hcor := (hj.injective.image_injective e).le (K.corner_mem_circle x)
      obtain ⟨w, hw, h⟩ := hb.corner x
      have hcor' : j (K.corner x).1 ∈ L.crossCircle π x' :=
        (hcirc x').le (mem_image_of_mem j hcor)
      obtain ⟨z, hz, e'⟩ := hcor'
      exact (L.place_inj (lowerArc_subset_strip _ hz) (lowerArc_subset_strip _
        (mem_lowerArc_cross.2 ⟨rfl, hw.1, by linarith [hw.2, hb.height.2]⟩ :
          (⟨0, w⟩ : ℂ) ∈ lowerArc (L.turn x) (.cross : LowerRole (L.num x))))
        (equatorPoint_injective (e'.trans h))).1.symm
    rw [image_comp]
    by_cases hi : ∃ c ∈ S, K.circle c = i
    · obtain ⟨c, hc, rfl⟩ := hi
      rw [hachange (K.circle c) c (t c) (if_pos hc) ((hα _ _ rfl).symm.trans (hcirc c)),
        K.resolved_circle hc, image_union, hb.cut_image,
        hb.image_keptArc hπ hj hjr c (hcirc c), ← preimage_union,
        L.stripPoint_bentChord c hb.height]
    · have hne : ∀ c ∈ S, K.circle c ≠ i := fun c hc e => hi ⟨c, hc, e⟩
      rw [K.resolved_of_forall_ne hne, hα i i rfl]
      refine hakeep i fun x hx e => ?_
      have hxS : x ∈ S := by
        by_contra h
        exact hx (if_neg h)
      have hce : j '' H.curves.alpha i = j '' H.curves.alpha (K.circle x) := by
        rw [hα i i rfl, e, hcirc]
      refine hne x hxS ?_
      by_contra hii
      refine disjoint_left.1 (hd hii) (show j (K.corner x).1 ∈ _ from
        (hα _ _ rfl).le (mem_image_of_mem j (K.corner_mem_circle x))) ?_
      rw [← hα i i rfl, hce]
      exact mem_image_of_mem j (K.corner_mem_circle x)
  · rw [image_comp, hβ i i rfl, hbeq]

end IsBentCut

end Cut

section Picture

variable {D : PD} {L : StripLayout g D.Crossing} {path : D.Dart → List (ℝ × ℝ)}
  {q : D.Crossing → ℝ × ℝ} {y : ℝ}

/-- The links of the resolutions exist. -/
theorem IsPictured.exists_link (h : L.IsPictured path q) (v : D.Crossing → Option Bool) :
    ∃ (R : PD) (_ : D.IsResolution v R) (o : R.Orientation) (k : ℕ)
      (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k),
      R.IsDiagramOfSphere o K := by
  obtain ⟨R, hR⟩ := PD.exists_isResolution D v
  obtain ⟨path', loops', -, h', -⟩ := h.picture.exists_of_isResolution hR
    (s := fun c => (v c).map fun b => (b, q c)) (fun c => by cases v c <;> rfl)
    (fun c x hx => by
      obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.1 hx
      exact h.scale c)
  obtain ⟨k, m, w, hw, -⟩ := h'.exists_isDiagramOfPolygons
  obtain ⟨o, M, hM, -⟩ := hw.exists_isDiagramOf_ambientIsotopic
  exact ⟨R, hR, o, k, M.toSphere, M, Knot.Link.IsotopicB.refl _, hM⟩

/-- A double cover branched along every smoothing. -/
theorem IsPictured.exists_isDoubleBranchedCover (h : L.IsPictured path q)
    (hy : y ∈ Ioo (-(2 / 5)) 0) (v : D.Crossing → Option Bool) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y)
      (π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsDoubleBranchedCover π (L.smoothedData hy v fun _ => true).carrier := by
  obtain ⟨R, hR, o, k, K, hK⟩ := h.exists_link v
  obtain ⟨M, _, p, hp⟩ := K.exists_isDoubleBranchedCover
  obtain ⟨f, hf⟩ := h.coarseEquivalent hy v hR hK
  exact ⟨M, inferInstance, t2Space_of_isDoubleBranchedCover hp, f ∘ p,
    hf ▸ isDoubleBranchedCover_homeomorph_comp hp f⟩

/-- The smoothing of no crossing is the layout. -/
theorem carrier_smoothedData_none (L : StripLayout g D.Crossing) (hy : y ∈ Ioo (-(2 / 5)) 0)
    (bent : D.Crossing → Bool) :
    (L.smoothedData hy (fun _ => none) bent).carrier = L.data.carrier := by
  have hl : L.smoothedLower y (fun _ => none) bent = L.data.lower := funext fun i => by
    obtain ⟨⟨x, r⟩, rfl⟩ := L.lowerIdx.surjective i
    exact L.smoothedLower_none y _ _ (Or.inl rfl)
  simp only [BridgeData.carrier, BridgeData.bridges, BridgeData.points, smoothedData, hl]

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  {π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {s : Fin 2 → C(L.data.upperOff, Y)}
  {root : D.Crossing} {α β : Fin g → Circle → Y} {H : PointedHeegaardDiagram}
  {j : H.surface → Y} {K : CutSquares H D.Crossing}

/-- **Every resolution on the system is a diagram of the double cover of its links.** -/
theorem IsBentCut.cover (hb : L.IsBentCut π j K y) (h : L.IsPictured path q)
    (hπ : IsDoubleBranchedCover π L.data.carrier) (hM : L.IsModel π s α β H j)
    (hover : L.IsOverLayout π root α β)
    (hd : Pairwise fun a b => Disjoint (range (α a)) (range (α b))) (S : Finset D.Crossing)
    (t : D.State) (R : PD) (hR : D.IsResolution (fun c => if c ∈ S then some (t c) else none) R)
    (o' : R.Orientation) {n : ℕ}
    (Lk : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (hLk : R.IsDiagramOfSphere o' Lk) :
    ∃ (Y' : Type) (_ : TopologicalSpace Y') (_ : T2Space Y')
      (π' : Y' → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (ι : H.surface → Y')
      (H₁ H₂ : Set Y'), IsDoubleBranchedCover π' Lk.carrier ∧
        K.IsDiagram K.cut H.curves.beta S t ι H₁ H₂ := by
  classical
  obtain ⟨Y', _, _, π', hπ'⟩ := h.exists_isDoubleBranchedCover hb.height
    fun c => if c ∈ S then some (t c) else none
  obtain ⟨f, hf⟩ := h.coarseEquivalent hb.height _ hR hLk
  obtain ⟨ι, H₁, H₂, hι⟩ := hb.isDiagram hπ hM hover hd S t hπ'
  refine ⟨Y', inferInstance, inferInstance, f.symm ∘ π', ι, H₁, H₂, ?_, hι⟩
  have := isDoubleBranchedCover_homeomorph_comp hπ' f.symm
  rwa [← hf, f.image_symm, f.preimage_image] at this

/-- Every resolution on the system is a Heegaard diagram. -/
theorem IsBentCut.exists_isDiagram (hb : L.IsBentCut π j K y) (h : L.IsPictured path q)
    (hπ : IsDoubleBranchedCover π L.data.carrier) (hM : L.IsModel π s α β H j)
    (hover : L.IsOverLayout π root α β)
    (hd : Pairwise fun a b => Disjoint (range (α a)) (range (α b))) (S : Finset D.Crossing)
    (t : D.State) :
    ∃ (Y' : Type) (_ : TopologicalSpace Y') (_ : T2Space Y') (ι : H.surface → Y')
      (H₁ H₂ : Set Y'), K.IsDiagram K.cut H.curves.beta S t ι H₁ H₂ := by
  classical
  obtain ⟨Y', _, _, π', hπ'⟩ := h.exists_isDoubleBranchedCover hb.height
    fun c => if c ∈ S then some (t c) else none
  exact ⟨Y', inferInstance, inferInstance, hb.isDiagram hπ hM hover hd S t hπ'⟩

end Picture

end FloerAnalysis.BDC.StripLayout
