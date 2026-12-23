/-
A grid diagram as a pointed diagram on the torus of two angles, with data for holomorphic discs.
-/
import Canon.FloerAnalysis.Diagram
import Canon.Grid.Diagram
import Canon.Lemmas.FloerAnalysis.Grid.NearDiagonalData
import Canon.Lemmas.FloerAnalysis.Grid.TorusCircles
import Canon.Lemmas.HeegaardFloer.AngleTorusMetric
import Canon.Lemmas.HeegaardFloer.SmoothCircle
import Canon.Lemmas.Surface.TorusType

/-!
# The pointed diagram of a grid diagram

A grid diagram of grid number `n` gives a diagram of genus one with `n` basepoints on the torus of
two angles: the horizontal circles are the lower circles, the vertical circles the upper ones and
the basepoints are the centres of the squares with an `O` (Manolescu, Ozsváth and Sarkar,
Section 3).  The centres of all squares are marked points for nearly symmetric structures.

## Main results

* `FloerAnalysis.Grid.torusDiagram`: the pointed diagram.
* `FloerAnalysis.Grid.exists_analyticData`: it has analytic data marked at all centres.
-/

noncomputable section

namespace FloerAnalysis.Grid

open Set HeegaardFloer
open scoped Manifold ContDiff Real

variable {n : ℕ}

/-- The centre of the square of column `i` and row `j`. -/
def squareCentre (n : ℕ) (i j : Fin n) : AngleTorus :=
  gridPoint n ((i : ℝ) + 1 / 2, (j : ℝ) + 1 / 2)

/-- The centre of a square lies in it. -/
theorem squareCentre_mem_openSquare (i j : Fin n) : squareCentre n i j ∈ openSquare n i j :=
  gridPoint_mem_openSquare i j ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩

/-- Distinct squares have distinct centres. -/
theorem squareCentre_inj {i j i' j' : Fin n} (h : squareCentre n i j = squareCentre n i' j') :
    i = i' ∧ j = j' :=
  eq_of_mem_openSquare (squareCentre_mem_openSquare i j) (h ▸ squareCentre_mem_openSquare i' j')

/-- The centre of a square is on no circle. -/
theorem squareCentre_notMem (i j : Fin n) :
    squareCentre n i j ∉
      Manifold3.circleSet (horizontal n) ∪ Manifold3.circleSet (vertical n) :=
  openSquare_subset_compl i j (squareCentre_mem_openSquare i j)

/-- The component off the horizontal circles of a point at a height strictly between `j` and
`j + 1` is the band of these heights. -/
theorem connectedComponentIn_compl_horizontal (hn : n ≠ 0) {j : Fin n} {p : AngleTorus}
    (hp : p.2 ∈ gridAngle n '' Ioo (j : ℝ) (j + 1)) :
    connectedComponentIn (⋃ i, range (horizontal n i))ᶜ p =
      {q | q.2 ∈ gridAngle n '' Ioo (j : ℝ) (j + 1)} := by
  have hsub : ∀ k : Fin n, {q : AngleTorus | q.2 ∈ gridAngle n '' Ioo (k : ℝ) (k + 1)} ⊆
      (⋃ i, range (horizontal n i))ᶜ := by
    intro k q ⟨y, hy, hq⟩ h
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
    exact gridAngle_ne_of_mem_Ioo hy (hq.trans (mem_range_horizontal.1 hi))
  have hopen : ∀ k : Fin n,
      IsOpen {q : AngleTorus | q.2 ∈ gridAngle n '' Ioo (k : ℝ) (k + 1)} := fun k =>
    (isOpenMap_gridAngle hn _ isOpen_Ioo).preimage AngleTorus.continuous_snd
  have hconn : IsPreconnected {q : AngleTorus | q.2 ∈ gridAngle n '' Ioo (j : ℝ) (j + 1)} := by
    have : {q : AngleTorus | q.2 ∈ gridAngle n '' Ioo (j : ℝ) (j + 1)} =
        (univ : Set Circle) ×ˢ (gridAngle n '' Ioo (j : ℝ) (j + 1)) := by
      ext q
      exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
    rw [this]
    exact isPreconnected_univ.prod (isPreconnected_Ioo.image _ continuous_gridAngle.continuousOn)
  refine subset_antisymm ?_ (hconn.subset_connectedComponentIn hp (hsub j))
  let O : Set AngleTorus :=
    ⋃ (k : Fin n) (_ : k ≠ j), {q | q.2 ∈ gridAngle n '' Ioo (k : ℝ) (k + 1)}
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (hopen j)
    (isOpen_biUnion fun k _ => hopen k : IsOpen O) ?_ ?_
    ⟨p, mem_connectedComponentIn (hsub j hp), hp⟩
  · refine Set.disjoint_left.2 fun q ⟨y, hy, hq⟩ hq' => ?_
    obtain ⟨k, hk, y', hy', hq''⟩ := Set.mem_iUnion₂.1 hq'
    exact hk (eq_of_mem_openSquare (p := gridPoint n (y', y'))
      ⟨_, ⟨hy', hy'⟩, rfl⟩ ⟨(y, y), ⟨hy, hy⟩, Prod.ext (hq.trans hq''.symm)
        (hq.trans hq''.symm)⟩).1
  · intro q hq
    obtain ⟨y, hy, hyq⟩ := exists_gridAngle_eq hn q.2
    obtain ⟨k, hk⟩ := exists_mem_Ioo_of_ne hy fun k hk => connectedComponentIn_subset _ _ hq
      (Set.mem_iUnion.2 ⟨k, mem_range_horizontal.2 (hyq.symm.trans hk)⟩)
    by_cases h : k = j
    · exact Or.inl (h ▸ ⟨y, hk, hyq⟩)
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨k, h, y, hk, hyq⟩)

/-- The component off the vertical circles of a point at an abscissa strictly between `i` and
`i + 1` is the band of these abscissae. -/
theorem connectedComponentIn_compl_vertical (hn : n ≠ 0) {i : Fin n} {p : AngleTorus}
    (hp : p.1 ∈ gridAngle n '' Ioo (i : ℝ) (i + 1)) :
    connectedComponentIn (⋃ j, range (vertical n j))ᶜ p =
      {q | q.1 ∈ gridAngle n '' Ioo (i : ℝ) (i + 1)} := by
  let σ : AngleTorus ≃ₜ AngleTorus := Homeomorph.prodComm Circle Circle
  have hσ : ∀ q : AngleTorus, (σ q).1 = q.2 ∧ (σ q).2 = q.1 := fun q => ⟨rfl, rfl⟩
  have himg : σ '' (⋃ j, range (horizontal n j))ᶜ = (⋃ j, range (vertical n j))ᶜ := by
    rw [Homeomorph.image_eq_preimage_symm]
    ext q
    simp only [mem_preimage, mem_compl_iff, mem_iUnion, mem_range_horizontal, mem_range_vertical]
    rfl
  have hmem : σ p ∈ (⋃ j, range (horizontal n j))ᶜ := fun h => by
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 h
    obtain ⟨y, hy, hyp⟩ := hp
    exact gridAngle_ne_of_mem_Ioo hy (hyp.trans (mem_range_horizontal.1 hk))
  have h := Homeomorph.image_connectedComponentIn σ hmem
  rw [himg, connectedComponentIn_compl_horizontal hn (p := σ p) hp] at h
  refine h.symm.trans ?_
  rw [Homeomorph.image_eq_preimage_symm]
  rfl

/-- A smooth closed curve of non-zero velocity on the torus is a smoothly embedded circle when
it is injective. -/
theorem isSmoothEmbedding_of_velocity {c : Circle → AngleTorus} (hinj : Function.Injective c)
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c (Circle.exp θ))
    (hv : ∀ s, velocity c s ≠ 0) : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c :=
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ AngleTorus := SmoothEmbedding.isManifold_real _
  SmoothEmbedding.isSmoothEmbedding_comp_circle (ι := id) contMDiff_id
    (fun x => by rw [mfderiv_id]; exact fun _ _ h => h) (fun _ => rfl) hinj hc hv

/-- The basepoints of a grid diagram: the centres of the squares with an `O`, by columns. -/
def whitePoint (G : _root_.Grid.Diagram n) (i : Fin n) : AngleTorus :=
  squareCentre n i (G.O i)

/-- The torus of two angles is a closed surface of genus one. -/
theorem isOfType_angleTorus : Surface.IsOfType AngleTorus 1 0 0 :=
  Surface.isOfType_torus

/-- The pointed diagram of genus one of a grid diagram on the torus of two angles. -/
def torusDiagram (G : _root_.Grid.Diagram n) (hn : n ≠ 0) : PointedDiagram where
  genus := 1
  k := n
  d := n
  d_add_one := Nat.add_comm n 1
  d_pos := Nat.pos_of_ne_zero hn
  Surface := AngleTorus
  topology := inferInstance
  chartedSpace := inferInstance
  riemannSurface := inferInstance
  nonemptySurface := inferInstance
  isOfType := isOfType_angleTorus
  lower := horizontal n
  upper := vertical n
  w := whitePoint G
  lower_isSmoothEmbedding j := isSmoothEmbedding_of_velocity
    (isCurveFamily_horizontal.injective j) (AngleTorus.contMDiff_fst _)
    (isCurveFamily_horizontal.velocity_ne_zero j)
  upper_isSmoothEmbedding i := isSmoothEmbedding_of_velocity
    (isCurveFamily_vertical.injective i) (AngleTorus.contMDiff_snd _)
    (isCurveFamily_vertical.velocity_ne_zero i)
  lower_disjoint := pairwise_disjoint_horizontal
  upper_disjoint := pairwise_disjoint_vertical
  transverse := crosses_horizontal_vertical
  w_injective _ _ h := (squareCentre_inj h).1
  w_notMem i := squareCentre_notMem i (G.O i)
  lower_component p hp := by
    obtain ⟨y, hy, hyp⟩ := exists_gridAngle_eq hn p.2
    obtain ⟨j, hj⟩ := exists_mem_Ioo_of_ne hy fun k hk =>
      hp (Set.mem_iUnion.2 ⟨k, mem_range_horizontal.2 (hyp.symm.trans hk)⟩)
    rw [connectedComponentIn_compl_horizontal hn ⟨y, hj, hyp⟩]
    have key : ∀ m, (whitePoint G m).2 ∈ gridAngle n '' Ioo (j : ℝ) (j + 1) ↔ G.O m = j := by
      refine fun m => ⟨fun ⟨z, hz, hzm⟩ => ?_, fun h => ?_⟩
      · exact (eq_of_mem_openSquare (squareCentre_mem_openSquare m (G.O m))
          (⟨((m : ℝ) + 1 / 2, z), ⟨⟨by linarith, by linarith⟩, hz⟩, Prod.ext rfl hzm⟩ :
            squareCentre n m (G.O m) ∈ openSquare n m j)).2
      · subst h
        exact ⟨_, ⟨by linarith, by linarith⟩, rfl⟩
    exact ⟨G.O.symm j, (key _).2 (G.O.apply_symm_apply j),
      fun m hm => G.O.eq_symm_apply.2 ((key m).1 hm)⟩
  upper_component p hp := by
    obtain ⟨x, hx, hxp⟩ := exists_gridAngle_eq hn p.1
    obtain ⟨i, hi⟩ := exists_mem_Ioo_of_ne hx fun k hk =>
      hp (Set.mem_iUnion.2 ⟨k, mem_range_vertical.2 (hxp.symm.trans hk)⟩)
    rw [connectedComponentIn_compl_vertical hn ⟨x, hi, hxp⟩]
    refine ⟨i, ⟨_, ⟨by linarith, by linarith⟩, rfl⟩, fun m ⟨z, hz, hzm⟩ => ?_⟩
    exact (eq_of_mem_openSquare (squareCentre_mem_openSquare m (G.O m))
      (⟨(z, (G.O m : ℝ) + 1 / 2), ⟨hz, ⟨by linarith, by linarith⟩⟩, Prod.ext hzm rfl⟩ :
        squareCentre n m (G.O m) ∈ openSquare n i (G.O m))).1

/-- The centres of the squares meet every region. -/
theorem meetsEveryRegion_squareCentre (hn : n ≠ 0) :
    MeetsEveryRegion (range ∘ horizontal n) (range ∘ vertical n)
      (range fun a : Fin n × Fin n => squareCentre n a.1 a.2) := by
  have hC : (⋃ k, (range ∘ horizontal n) k ∪ (range ∘ vertical n) k) =
      Manifold3.circleSet (horizontal n) ∪ Manifold3.circleSet (vertical n) :=
    Set.iUnion_union_distrib _ _
  intro p hp
  rw [hC] at hp ⊢
  obtain ⟨i, j, hij⟩ := exists_mem_openSquare hn hp
  exact ⟨squareCentre n i j, ⟨(i, j), rfl⟩,
    connectedComponentIn_eq_openSquare hn hij ▸ squareCentre_mem_openSquare i j⟩

/-- The diagram of a grid diagram has data for nearly symmetric structures whose marked points
are the centres of all the squares. -/
theorem exists_analyticData (G : _root_.Grid.Diagram n) (hn : n ≠ 0) :
    ∃ A : AnalyticData (torusDiagram G hn),
      A.marked = (range fun a : Fin n × Fin n => squareCentre n a.1 a.2 : Set AngleTorus) := by
  have hB : Disjoint (range fun a : Fin n × Fin n => squareCentre n a.1 a.2)
      (⋃ k, (range ∘ horizontal n) k ∪ (range ∘ vertical n) k) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨a, rfl⟩ h
    rw [Set.iUnion_union_distrib] at h
    exact squareCentre_notMem a.1 a.2 h
  obtain ⟨V, hJ, hV⟩ := exists_isNearlySymmetric_disjoint_closure
    (fun k => (isCompact_range (isCurveFamily_horizontal.continuous k)).isClosed)
    (fun k => (isCompact_range (isCurveFamily_vertical.continuous k)).isClosed)
    pairwise_disjoint_horizontal pairwise_disjoint_vertical (Set.finite_range _) hB
    AngleTorus.flatMetric AngleTorus.flatMetric_mul_I
  exact ⟨{ marked := (range fun a : Fin n × Fin n => squareCentre n a.1 a.2 : Set AngleTorus)
           nearDiagonal := V
           metric := AngleTorus.flatMetric
           isData := hJ.elim fun _ h => h.1
           meetsEveryRegion := meetsEveryRegion_squareCentre hn
           w_mem := fun i => ⟨(i, G.O i), rfl⟩
           disjoint_closure := hV }, rfl⟩

end FloerAnalysis.Grid
