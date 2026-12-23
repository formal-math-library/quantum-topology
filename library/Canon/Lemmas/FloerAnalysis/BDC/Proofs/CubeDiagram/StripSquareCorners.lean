/-
The darts of the squares of a layout at their corners.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripCornerRegions
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripRegionSide
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripRegionSquare

/-!
# The corners of the squares

At each corner the square at a crossing, and the square across its side, fill one quadrant of the
coordinates of the corner on its sheet, so each is the region of exactly one dart there.

## Main results

* `FloerAnalysis.BDC.StripLayout.IsModel.exists_squareDart`,
  `FloerAnalysis.BDC.StripLayout.IsModel.exists_sideDart`: the dart.
-/

open Set Filter Topology Manifold BranchedCover BranchedCover.BridgeModel Manifold3

noncomputable section

namespace FloerAnalysis.BDC

open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

namespace StripModel

variable {e : ℤˣ} {n : ℕ} {w : ℂ}

/-- The quadrant of the square at a crossing at each of its corners. -/
def squareQuadrant : Fin 6 → Fin 4 :=
  ![3, 2, 2, 3, 0, 0]

/-- The quadrant of the square across the side at each of its corners. -/
def sideQuadrant : Fin 6 → Fin 4 :=
  ![0, 0, 1, 0, 1, 2]

end StripModel

namespace StripLayout

open StripModel

variable {g : ℕ} {X : Type} (L : StripLayout g X) {Y : Type*} [TopologicalSpace Y]
  {π : Y → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {root : X}
  {s : Fin 2 → C(L.data.upperOff, Y)} {α β : Fin g → Circle → Y}
  (hs : ∀ i y, π (s i y) = (y : Metric.sphere _ _)) (hne : ∀ y, s 0 y ≠ s 1 y)

include hs in
theorem onSheet_mem_squareSet {x : X} {i : Fin 2} {z : ℂ}
    (h : z ∈ westInner ∨ z ∈ squareQuad ∧ i = parity (L.num x + 1)) (hu : z ∈ L.offSet x) :
    L.onSheet s i x z ∈ L.squareSet π s x := by
  rw [squareSet_eq]
  rcases h with h | ⟨h, rfl⟩
  · exact Or.inl ⟨z, h, (L.pi_onSheet hs i hu).symm⟩
  · exact Or.inr ⟨z, ⟨h, L.notMem_upperSet_of_offSet (squareQuad_subset_coreBox h) hu⟩, rfl⟩

include hs hne in
theorem mem_of_onSheet_mem_squareSet {x : X} {i : Fin 2} {z : ℂ} (hu : z ∈ L.offSet x)
    (h : L.onSheet s i x z ∈ L.squareSet π s x) :
    z ∈ westInner ∨ z ∈ squareQuad ∧ i = parity (L.num x + 1) := by
  obtain ⟨w, hw, e, h'⟩ := L.exists_mem_of_mem_squareSet hs h
  rw [L.pi_onSheet hs i hu] at e
  obtain rfl := (L.isEmbedding_stripPoint x).injective e
  exact h'.imp id fun h' => ⟨hw, L.onSheet_injective hne hu h'⟩

theorem onSheet_mem_sideSet {x : X} {i : Fin 2} {z : ℂ}
    (h : z ∈ eastHigh ∧ i = parity (L.num x) ∨
      z ∈ eastLow (L.turn x) (L.num x) ∧ i = parity (L.num x + 1)) (hu : z ∈ L.offSet x) :
    L.onSheet s i x z ∈ L.sideSet π s x := by
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact Or.inl (Or.inl
      ⟨z, ⟨h, L.notMem_upperSet_of_offSet (eastHigh_subset_coreBox h) hu⟩, rfl⟩)
  · exact Or.inl (Or.inr
      ⟨z, ⟨h, L.notMem_upperSet_of_offSet (eastLow_subset_coreBox h) hu⟩, rfl⟩)

include hs hne in
theorem mem_of_onSheet_mem_sideSet {x : X} {i : Fin 2} {z : ℂ} (hu : z ∈ L.offSet x)
    (h0 : z.im ≠ 0) (h : L.onSheet s i x z ∈ L.sideSet π s x) :
    z ∈ eastHigh ∧ i = parity (L.num x) ∨
      z ∈ eastLow (L.turn x) (L.num x) ∧ i = parity (L.num x + 1) := by
  rcases h with (h | h) | ⟨⟨w, ⟨h0', -⟩, e⟩, -⟩
  · obtain ⟨w, hw, -, e, e'⟩ := L.exists_mem_of_mem_liftSet hs eastHigh_subset_coreBox h
    rw [L.pi_onSheet hs i hu] at e
    obtain rfl := (L.isEmbedding_stripPoint x).injective e
    exact Or.inl ⟨hw, L.onSheet_injective hne hu e'⟩
  · obtain ⟨w, hw, -, e, e'⟩ := L.exists_mem_of_mem_liftSet hs eastLow_subset_coreBox h
    rw [L.pi_onSheet hs i hu] at e
    obtain rfl := (L.isEmbedding_stripPoint x).injective e
    exact Or.inr ⟨hw, L.onSheet_injective hne hu e'⟩
  · rw [L.pi_onSheet hs i hu] at e
    exact absurd ((L.isEmbedding_stripPoint x).injective e ▸ h0') h0

theorem mem_offSet_of_cornerWindow (x : X) {k : Fin 6} {w : ℂ} (hw : w ∈ cornerWindow k) :
    w ∈ L.offSet x :=
  (L.stripPoint_mem_upperOff_iff (notMem_of_cornerWindow hw).1).2 (notMem_of_cornerWindow hw).2.1

include hs hne in
/-- Near its corners the square is one quadrant. -/
theorem squareSet_near_corner (x : X) {k : Fin 6} (hk : (k : ℕ) < 4) {w : ℂ}
    (hw : w ∈ cornerWindow k) :
    (cornerMap k w ∈ openQuadrant (squareQuadrant k) →
        L.onSheet s (siteSheet (L.num x) (k.castLE (by norm_num))) x w ∈ L.squareSet π s x) ∧
      (L.onSheet s (siteSheet (L.num x) (k.castLE (by norm_num))) x w ∈ L.squareSet π s x →
        cornerMap k w 0 ≠ 0 → cornerMap k w 1 ≠ 0 →
        cornerMap k w ∈ openQuadrant (squareQuadrant k)) := by
  have hu := L.mem_offSet_of_cornerWindow x hw
  have hne' := parity_succ_ne (L.num x)
  refine ⟨fun hq => L.onSheet_mem_squareSet hs ?_ hu, fun h _ _ => ?_⟩
  · fin_cases k <;> simp [cornerWindow, Complex.mem_reProdIm] at hw hk ⊢ <;>
      simp [cornerMap, shearMap, squareQuadrant, openQuadrant, quadrant,
        siteSheet] at hq ⊢ <;> first
      | exact Or.inl (mem_westInner.2 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
      | exact Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩
  · have h' := L.mem_of_onSheet_mem_squareSet hs hne hu h
    fin_cases k <;> simp [cornerWindow, Complex.mem_reProdIm] at hw hk <;>
      simp [siteSheet, Fin.castLE, hne'.symm] at h' <;>
      simp [cornerMap, shearMap, squareQuadrant, openQuadrant, quadrant] <;> first
      | (obtain ⟨⟨a1, a2⟩, a3, a4⟩ := mem_westInner.1 h'; constructor <;> linarith)
      | (rcases h' with h' | h'
         · obtain ⟨a1, a2, a3, a4⟩ := westInner_subset_squareQuad h'
           constructor <;> linarith
         · obtain ⟨a1, a2, a3, a4⟩ := h'
           constructor <;> linarith)

include hs hne in
/-- Near its corners the square across the side is one quadrant. -/
theorem sideSet_near_corner (x : X) {k : Fin 6} (hk : 2 ≤ (k : ℕ)) {w : ℂ}
    (hw : w ∈ cornerWindow k) :
    (cornerMap k w ∈ openQuadrant (sideQuadrant k) →
        L.onSheet s (siteSheet (L.num x) (k.castLE (by norm_num))) x w ∈ L.sideSet π s x) ∧
      (L.onSheet s (siteSheet (L.num x) (k.castLE (by norm_num))) x w ∈ L.sideSet π s x →
        cornerMap k w 0 ≠ 0 → cornerMap k w 1 ≠ 0 →
        cornerMap k w ∈ openQuadrant (sideQuadrant k)) := by
  have hu := L.mem_offSet_of_cornerWindow x hw
  have hne' := parity_succ_ne (L.num x)
  refine ⟨fun hq => L.onSheet_mem_sideSet ?_ hu, fun h _ h1 => ?_⟩
  · fin_cases k <;> simp [cornerWindow, Complex.mem_reProdIm] at hw hk ⊢ <;>
      simp [cornerMap, shearMap, legMap, sideQuadrant, openQuadrant, quadrant,
        siteSheet, hne'.symm, hne'] at hq ⊢ <;> first
      | exact mem_eastHigh.2 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      | exact mem_eastLow.2 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · have h0 : w.im ≠ 0 := by
      fin_cases k <;> simp [cornerWindow, Complex.mem_reProdIm] at hw hk <;> first
        | (simp [cornerMap, legMap] at h1; exact h1)
        | exact fun e => by linarith
    have h' := L.mem_of_onSheet_mem_sideSet hs hne hu h0 h
    fin_cases k <;> simp [cornerWindow, Complex.mem_reProdIm] at hw hk <;>
      simp [siteSheet, Fin.castLE, hne'.symm, hne'] at h' <;>
      simp [cornerMap, shearMap, legMap, sideQuadrant, openQuadrant, quadrant] <;> first
      | (obtain ⟨⟨a1, a2⟩, a3, a4⟩ := mem_eastHigh.1 h'; constructor <;> linarith)
      | (obtain ⟨⟨a1, a2⟩, a3, a4⟩ := mem_eastLow.1 h'; constructor <;> linarith)

namespace IsModel

variable {L} {H : PointedHeegaardDiagram} {ι : H.surface → Y} [T2Space Y]
  (hM : L.IsModel π s α β H ι)
include hM

/-- **The dart of the square at each of its corners.** -/
theorem exists_squareDart (hπ : IsDoubleBranchedCover π L.data.carrier)
    (hs : ∀ i y, π (s i y) = (y : Metric.sphere _ _)) (hne : ∀ y, s 0 y ≠ s 1 y)
    (hall : ∀ y, ∀ hy : π y ∈ L.data.upperOff, ∃ k, s k ⟨π y, hy⟩ = y)
    (hc : L.IsStripCircles π root s α β)
    (F : (ownSystem H H.curves).CurveFrame H.orientation) (x : X) {k : Fin 6} (hk : (k : ℕ) < 4) :
    ∃ D : Fin 4 → (ownSystem H H.curves).Dart,
      (∀ q, ι (D q).1 = L.sitePoint π s x (k.castLE (by norm_num))) ∧
      (∀ a q, D (flipSide a q) = (ownSystem H H.curves).flipDart a (D q)) ∧
      (∀ q, ∀ᶠ w in 𝓝 (sitePlace (k.castLE (by norm_num))), cornerMap k w ∈ openQuadrant q →
        L.onSheet s (siteSheet (L.num x) (k.castLE (by norm_num))) x w ∈
          ι '' (ownSystem H H.curves).regionSet (dartRegion F.isTransverse (D q))) ∧
      ι '' (ownSystem H H.curves).regionSet (dartRegion F.isTransverse (D (squareQuadrant k))) =
        L.squareSet π s x ∧
      ∀ d : (ownSystem H H.curves).Dart, ι d.1 = L.sitePoint π s x (k.castLE (by norm_num)) →
        ι '' (ownSystem H H.curves).regionSet (dartRegion F.isTransverse d) = L.squareSet π s x →
        d = D (squareQuadrant k) :=
  hM.exists_regionDart hπ hs hne hall hc F x k
    (fun _ _ hu huP => hM.image_regionSet_eq (L.squareSet_subset_off hs hne hc)
      (L.isPreconnected_squareSet hs hne hall hπ x)
      (L.exists_isOpen_squareSet hs hne hall (continuous_of_isDoubleBranchedCover hπ))
      (L.closure_squareSet_inter_subset hs hne hall hc (continuous_of_isDoubleBranchedCover hπ))
      hu huP)
    (cornerWindow_mem_nhds k) fun _ hw => L.squareSet_near_corner hs hne x hk hw

/-- **The dart of the square across the side at each of its corners.** -/
theorem exists_sideDart (hπ : IsDoubleBranchedCover π L.data.carrier)
    (hs : ∀ i y, π (s i y) = (y : Metric.sphere _ _)) (hne : ∀ y, s 0 y ≠ s 1 y)
    (hall : ∀ y, ∀ hy : π y ∈ L.data.upperOff, ∃ k, s k ⟨π y, hy⟩ = y)
    (hc : L.IsStripCircles π root s α β)
    (F : (ownSystem H H.curves).CurveFrame H.orientation) (x : X) {k : Fin 6} (hk : 2 ≤ (k : ℕ)) :
    ∃ D : Fin 4 → (ownSystem H H.curves).Dart,
      (∀ q, ι (D q).1 = L.sitePoint π s x (k.castLE (by norm_num))) ∧
      (∀ a q, D (flipSide a q) = (ownSystem H H.curves).flipDart a (D q)) ∧
      (∀ q, ∀ᶠ w in 𝓝 (sitePlace (k.castLE (by norm_num))), cornerMap k w ∈ openQuadrant q →
        L.onSheet s (siteSheet (L.num x) (k.castLE (by norm_num))) x w ∈
          ι '' (ownSystem H H.curves).regionSet (dartRegion F.isTransverse (D q))) ∧
      ι '' (ownSystem H H.curves).regionSet (dartRegion F.isTransverse (D (sideQuadrant k))) =
        L.sideSet π s x ∧
      ∀ d : (ownSystem H H.curves).Dart, ι d.1 = L.sitePoint π s x (k.castLE (by norm_num)) →
        ι '' (ownSystem H H.curves).regionSet (dartRegion F.isTransverse d) = L.sideSet π s x →
        d = D (sideQuadrant k) :=
  hM.exists_regionDart hπ hs hne hall hc F x k
    (fun _ _ hu huP => hM.image_regionSet_eq (L.sideSet_subset_off hs hne hc)
      (L.isPreconnected_sideSet hs hne hall hπ x)
      (L.exists_isOpen_sideSet hs hne hall hπ x)
      (L.closure_sideSet_inter_subset hs hne hall hc hπ)
      hu huP)
    (cornerWindow_mem_nhds k) fun _ hw => L.sideSet_near_corner hs hne x hk hw

end IsModel

end StripLayout

end FloerAnalysis.BDC

end
