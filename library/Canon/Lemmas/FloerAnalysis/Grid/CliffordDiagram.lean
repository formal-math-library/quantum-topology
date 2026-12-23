/-
The diagram of a grid diagram on the Clifford torus of the three-sphere.
-/
import Canon.Lemmas.FloerAnalysis.Grid.CliffordCrossing
import Canon.Lemmas.FloerAnalysis.Grid.TorusAdmissible
import Canon.Lemmas.FloerAnalysis.Grid.TorusNice
import Canon.Lemmas.HeegaardFloer.CliffordFrame
import Canon.Lemmas.HeegaardFloer.CliffordSurface
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding
import Canon.Lemmas.Manifold3.CliffordTorusChart
import Canon.Lemmas.Manifold3.DiagramTransport
import Canon.Lemmas.Manifold3.HeegaardDiagram

/-!
# A grid diagram on the Clifford torus

The torus of two angles is included in the three-sphere as the Clifford torus, the common
boundary of the two solid tori.  The horizontal grid circles bound discs in the first solid torus
and the vertical ones in the second, so the pointed diagram of a grid diagram becomes a pointed
Heegaard diagram of the three-sphere with a complex structure on its surface (Manolescu,
Ozsváth and Sarkar, Section 3).

## Main results

* `FloerAnalysis.Grid.isPointedHeegaardDiagram_cliffordGrid`: the diagram of the three-sphere.
* `FloerAnalysis.Grid.isComplexHeegaardDiagram_cliffordGrid`: its complex structure.
* `FloerAnalysis.Grid.isNiceDiagram_cliffordGrid`,
  `FloerAnalysis.Grid.isAdmissibleDiagram_cliffordGrid`: it is nice and admissible.
-/

noncomputable section

open Set Metric HeegaardFloer
open scoped Manifold ContDiff Real

namespace FloerAnalysis.Grid

open Manifold3 (cliffordLowerSide cliffordUpperSide circleSet)

variable {n : ℕ}

/-- The inclusion of the torus of two angles as the Clifford torus of the three-sphere. -/
def cliffordInclusion (p : AngleTorus) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Manifold3.cliffordTorusMap (p.1, p.2)

/-- The coordinates of a point of the included torus. -/
theorem coe_cliffordInclusion (u v : Circle) :
    (cliffordInclusion (AngleTorus.mk u v) : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, (v : ℂ).re / √2, (v : ℂ).im / √2] :=
  rfl

/-- The inclusion is an embedding. -/
theorem isEmbedding_cliffordInclusion : Topology.IsEmbedding cliffordInclusion :=
  (isEmbedding_and_range_of_coe_eq coe_cliffordInclusion).1

/-- The inclusion is onto the common boundary of the two solid tori. -/
theorem range_cliffordInclusion :
    range cliffordInclusion = cliffordLowerSide ∩ cliffordUpperSide :=
  (isEmbedding_and_range_of_coe_eq coe_cliffordInclusion).2

/-- The horizontal grid circles in the three-sphere. -/
def lowerGridCircle (n : ℕ) (k : Fin (1 + n - 1)) :
    Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  cliffordInclusion ∘ horizontal n (k.cast (Nat.add_sub_cancel_left 1 n))

/-- The vertical grid circles in the three-sphere. -/
def upperGridCircle (n : ℕ) (k : Fin (1 + n - 1)) :
    Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  cliffordInclusion ∘ vertical n (k.cast (Nat.add_sub_cancel_left 1 n))

/-- The points of the horizontal circles in the sphere are the included points of the horizontal
circles of the torus. -/
theorem circleSet_lowerGridCircle (n : ℕ) :
    circleSet (lowerGridCircle n) = cliffordInclusion '' circleSet (horizontal n) := by
  rw [← Manifold3.circleSet_comp]
  exact (finCongr (Nat.add_sub_cancel_left 1 n)).surjective.iUnion_comp
    fun j => range (cliffordInclusion ∘ horizontal n j)

/-- The points of the vertical circles in the sphere are the included points of the vertical
circles of the torus. -/
theorem circleSet_upperGridCircle (n : ℕ) :
    circleSet (upperGridCircle n) = cliffordInclusion '' circleSet (vertical n) := by
  rw [← Manifold3.circleSet_comp]
  exact (finCongr (Nat.add_sub_cancel_left 1 n)).surjective.iUnion_comp
    fun j => range (cliffordInclusion ∘ vertical n j)

/-- A meridian and a longitude of the Clifford torus form a Heegaard diagram of the sphere. -/
theorem isHeegaardDiagram_cliffordInclusion (a b : Circle) :
    Manifold3.IsHeegaardDiagram 1 cliffordLowerSide cliffordUpperSide
      (fun _ => cliffordInclusion ∘ fun u => AngleTorus.mk u a)
      (fun _ => cliffordInclusion ∘ fun u => AngleTorus.mk b u) :=
  Manifold3.isHeegaardDiagram_clifford_sphere a b (fun _ _ => rfl) fun _ _ => rfl

/-- **The grid diagram on the Clifford torus**: with the centres of the squares of the `O`s the
grid circles form a pointed Heegaard diagram of the three-sphere. -/
theorem isPointedHeegaardDiagram_cliffordGrid (G : _root_.Grid.Diagram n) (hn : n ≠ 0) :
    Manifold3.IsPointedHeegaardDiagram 1 n cliffordLowerSide cliffordUpperSide
      (lowerGridCircle n) (upperGridCircle n) (cliffordInclusion ∘ whitePoint G) := by
  have hι := isEmbedding_cliffordInclusion
  have hne : ∀ {k k' : Fin (1 + n - 1)}, k ≠ k' →
      k.cast (Nat.add_sub_cancel_left 1 n) ≠ k'.cast (Nat.add_sub_cancel_left 1 n) :=
    fun hk h => hk (Fin.cast_injective _ h)
  have hlow := fun k : Fin (1 + n - 1) => isHeegaardDiagram_cliffordInclusion
    (gridAngle n ((k.cast (Nat.add_sub_cancel_left 1 n) : Fin n) : ℝ))
    (gridAngle n ((k.cast (Nat.add_sub_cancel_left 1 n) : Fin n) : ℝ))
  have hS : cliffordInclusion '' univ = cliffordLowerSide ∩ cliffordUpperSide := by
    rw [image_univ, range_cliffordInclusion]
  have hcomp : ∀ (C : Set AngleTorus),
      (∀ p ∉ C, ∃! i, whitePoint G i ∈ connectedComponentIn Cᶜ p) →
      ∀ x ∈ (cliffordLowerSide ∩ cliffordUpperSide) \ cliffordInclusion '' C,
        ∃! i, (cliffordInclusion ∘ whitePoint G) i ∈ connectedComponentIn
          ((cliffordLowerSide ∩ cliffordUpperSide) \ cliffordInclusion '' C) x := by
    intro C hC x hx
    obtain ⟨p, -, rfl⟩ : x ∈ cliffordInclusion '' univ := hS ▸ hx.1
    have himg : cliffordInclusion '' Cᶜ =
        (cliffordLowerSide ∩ cliffordUpperSide) \ cliffordInclusion '' C := by
      rw [compl_eq_univ_sdiff, image_sdiff hι.injective, hS]
    rw [← BordismB.image_connectedComponentIn_of_isEmbedding hι himg]
    refine (existsUnique_congr fun i => ?_).2 (hC p fun h => hx.2 (mem_image_of_mem _ h))
    exact hι.injective.mem_set_image
  exact
  { isHeegaardSplitting := Manifold3.isHeegaardSplitting_clifford_sphere
    lower_isEmbedding := fun k => (hlow k).lower_isEmbedding 0
    upper_isEmbedding := fun k => (hlow k).upper_isEmbedding 0
    lower_subset := fun k => (hlow k).lower_subset 0
    upper_subset := fun k => (hlow k).upper_subset 0
    lower_disjoint := fun k k' hk => by
      simp only [lowerGridCircle, range_comp]
      exact (disjoint_image_iff hι.injective).2 (pairwise_disjoint_horizontal (hne hk))
    upper_disjoint := fun k k' hk => by
      simp only [upperGridCircle, range_comp]
      exact (disjoint_image_iff hι.injective).2 (pairwise_disjoint_vertical (hne hk))
    lower_bounds := fun k => (hlow k).lower_bounds 0
    upper_bounds := fun k => (hlow k).upper_bounds 0
    transverse := fun p hp => by
      rw [circleSet_lowerGridCircle, circleSet_upperGridCircle, ← image_inter hι.injective] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨i, j, rfl⟩ := exists_eq_gridPoint hq.1 hq.2
      obtain ⟨c, hc⟩ := exists_isCrossingChart_gridPoint i j
      rw [circleSet_lowerGridCircle, circleSet_upperGridCircle, ← hS]
      exact ⟨_, hc.imageChart hι⟩
    basepoint_pos := Nat.pos_of_ne_zero hn
    basepoint_injective := hι.injective.comp fun _ _ h => (squareCentre_inj h).1
    basepoint_mem := fun i => by
      rw [circleSet_lowerGridCircle, circleSet_upperGridCircle, ← image_union]
      exact ⟨hS ▸ mem_image_of_mem _ (mem_univ _),
        fun h => squareCentre_notMem i (G.O i) (hι.injective.mem_set_image.1 h)⟩
    lower_component := by
      rw [circleSet_lowerGridCircle]
      exact hcomp _ (torusDiagram G hn).lower_component
    upper_component := by
      rw [circleSet_upperGridCircle]
      exact hcomp _ (torusDiagram G hn).upper_component }

/-- **The complex structure**: the torus of two angles is the Riemann surface of the diagram. -/
theorem isComplexHeegaardDiagram_cliffordGrid (G : _root_.Grid.Diagram n) (hn : n ≠ 0) :
    IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) 1 n cliffordLowerSide
      cliffordUpperSide (lowerGridCircle n) (upperGridCircle n) (cliffordInclusion ∘ whitePoint G)
      cliffordInclusion := by
  have hd := isPointedHeegaardDiagram_cliffordGrid G hn
  have hs := AngleTorus.contMDiff_and_injective_mfderiv_of_coe_eq coe_cliffordInclusion
  refine ⟨hd, ⟨hd.isHeegaardSplitting, isEmbedding_cliffordInclusion, hs.1, hs.2,
      range_cliffordInclusion,
      fun c c' s t ε hv hv' hc => by
        open AngleTorus in
        exact pos_of_isHeegaardCrossing_clifford coe_cliffordInclusion hv hv' hc⟩,
    fun k => SmoothEmbedding.isSmoothEmbedding_comp_circle hs.1 hs.2 (fun _ => rfl)
      (hd.lower_isEmbedding k).injective (AngleTorus.contMDiff_fst _) fun s => ?_,
    fun k => SmoothEmbedding.isSmoothEmbedding_comp_circle hs.1 hs.2 (fun _ => rfl)
      (hd.upper_isEmbedding k).injective (AngleTorus.contMDiff_snd _) fun t => ?_,
    fun k m s t hst => ?_⟩
  · exact (AngleTorus.deriv_chartAt_fst _ s).trans_ne one_ne_zero
  · exact (AngleTorus.deriv_chartAt_snd _ t).trans_ne Complex.I_ne_zero
  · set a := gridAngle n ((k.cast (Nat.add_sub_cancel_left 1 n) : Fin n) : ℝ)
    set b := gridAngle n ((m.cast (Nat.add_sub_cancel_left 1 n) : Fin n) : ℝ)
    have hst' : AngleTorus.mk s a = AngleTorus.mk b t :=
      isEmbedding_cliffordInclusion.injective hst
    obtain rfl : s = b := congrArg Prod.fst hst'
    obtain rfl : t = a := (congrArg Prod.snd hst').symm
    have hl : lowerGridCircle n k = Manifold3.cliffordLower a :=
      funext fun u => Subtype.ext (Manifold3.coe_cliffordLower a u).symm
    have hu : upperGridCircle n m = Manifold3.cliffordUpper b :=
      funext fun u => Subtype.ext (Manifold3.coe_cliffordUpper b u).symm
    exact ⟨1, hl ▸ hu ▸ isHeegaardCrossing_cliffordLower_cliffordUpper a b⟩

/-- The circles of the included diagram are the included circles, by the numbering of the torus. -/
theorem gridCircle_image_eq (n : ℕ) :
    circleSet (fun j => cliffordInclusion ∘ horizontal n j) = circleSet (lowerGridCircle n) ∧
      circleSet (fun j => cliffordInclusion ∘ vertical n j) = circleSet (upperGridCircle n) := by
  rw [circleSet_lowerGridCircle, circleSet_upperGridCircle, Manifold3.circleSet_comp,
    Manifold3.circleSet_comp]
  exact ⟨rfl, rfl⟩

/-- **The diagram on the Clifford torus is nice.** -/
theorem isNiceDiagram_cliffordGrid (G : _root_.Grid.Diagram n) (hn : n ≠ 0) :
    Manifold3.IsNiceDiagram (cliffordLowerSide ∩ cliffordUpperSide) (lowerGridCircle n)
      (upperGridCircle n) (range (cliffordInclusion ∘ whitePoint G)) := by
  have h := (isNiceDiagram_torusDiagram G hn).image isEmbedding_cliffordInclusion
  rw [image_univ, range_cliffordInclusion, ← range_comp] at h
  unfold Manifold3.IsNiceDiagram at h ⊢
  rwa [(gridCircle_image_eq n).1, (gridCircle_image_eq n).2] at h

/-- **The diagram on the Clifford torus is admissible.** -/
theorem isAdmissibleDiagram_cliffordGrid (G : _root_.Grid.Diagram n) (hn : n ≠ 0) :
    Manifold3.IsAdmissibleDiagram (cliffordLowerSide ∩ cliffordUpperSide) (lowerGridCircle n)
      (upperGridCircle n) (range (cliffordInclusion ∘ whitePoint G)) := by
  have h0 : Manifold3.IsAdmissibleDiagram (univ : Set AngleTorus) (horizontal n) (vertical n)
      (range (whitePoint G)) := isAdmissible_torusDiagram G hn
  have h := Manifold3.IsAdmissibleDiagram.image isEmbedding_cliffordInclusion h0
  rw [image_univ, range_cliffordInclusion, ← range_comp] at h
  unfold Manifold3.IsAdmissibleDiagram at h ⊢
  rwa [(gridCircle_image_eq n).1, (gridCircle_image_eq n).2] at h

end FloerAnalysis.Grid
