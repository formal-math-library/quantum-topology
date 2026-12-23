/-
A standard marking of a surface of genus zero is the marking of a bracketing.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.NodeMap
import Canon.Lemmas.BordismPresentation.GenusZero.PantsReparam
import Canon.Lemmas.BordismPresentation.GenusZero.PlaneCircle
import Canon.Lemmas.BordismPresentation.GenusZero.Planar.Piece
import Canon.Lemmas.BordismPresentation.GenusZero.Pullback
import Canon.Lemmas.BordismPresentation.GenusZero.TreeGeometry
import Canon.Lemmas.Jordan.Annulus
import Canon.Lemmas.Jordan.Mesh

/-!
# Standard markings are markings of bracketings

Given, inside each curve of a marking read in the model, a homeomorphism carrying the standard pair
of pants onto the piece there, the marking is that of a bracketing in a new parametrisation.  By
induction on the curves inside a curve, a homeomorphism of the plane carries the disc of a block
onto the cell of the curve, circles, points and seams of the subtree onto those of the marking:
on a node it is the piece map after a change of the parameters of the circles, and inside the two
smaller discs it is the map of each block.

## Main results

* `BordismPresentation.GenusZero.exists_replace`: two homeomorphisms of the plane which agree on
  a circle are glued along it.
* `BordismPresentation.GenusZero.exists_isTreeMarking_of_pieceMaps`.
* `BordismPresentation.GenusZero.exists_isTreeMarking_of_isStandard`: every standard marking is
  the marking of a bracketing in some parametrisation with the same outer circle.
-/

open scoped Manifold ContDiff Topology
open Metric Set Surface Filter

noncomputable section

namespace BordismPresentation.GenusZero

/-! ### Homeomorphisms of the plane and discs -/

/-- **Gluing along a circle.**  A homeomorphism of the plane can be replaced inside a circle by
one which agrees with it there. -/
theorem exists_replace {a : ℂ} {r : ℝ} (hr : 0 < r) (T T' : ℂ ≃ₜ ℂ)
    (hT : ∀ z, IsOrientationPreservingAt T z) (heq : ∀ z ∈ sphere a r, T z = T' z) :
    ∃ U : ℂ ≃ₜ ℂ, (∀ z, IsOrientationPreservingAt U z) ∧ (∀ z ∈ closedBall a r, U z = T' z) ∧
      ∀ z ∉ ball a r, U z = T z := by
  classical
  set h : ℂ ≃ₜ ℂ := T'.trans T.symm with hh
  have hfix : ∀ z ∈ sphere a r, h z = z := fun z hz => by
    rw [hh, Homeomorph.trans_apply, ← heq z hz, T.symm_apply_apply]
  have hfix' : ∀ z ∈ sphere a r, h.symm z = z := fun z hz => by
    conv_lhs => rw [← hfix z hz]
    exact h.symm_apply_apply z
  have hmaps : ∀ g : ℂ ≃ₜ ℂ, (∀ z ∈ sphere a r, g z = z) →
      ∀ z ∈ closedBall a r, g z ∈ closedBall a r := fun g hg z hz => by
    rcases (mem_closedBall.1 hz).lt_or_eq with hlt | he
    · exact ball_subset_closedBall (mapsTo_ball_of_fixes_sphere hr g hg hlt)
    · rw [hg z he]
      exact hz
  have hcont : ∀ g : ℂ ≃ₜ ℂ, (∀ z ∈ sphere a r, g z = z) →
      Continuous fun z => if dist z a ≤ r then g z else z := fun g hg =>
    g.continuous.if_le continuous_id (by fun_prop) continuous_const fun z hz => hg z hz
  have hinv : ∀ g : ℂ ≃ₜ ℂ, (∀ z ∈ sphere a r, g z = z) → ∀ z,
      (if dist (if dist z a ≤ r then g z else z) a ≤ r then
        g.symm (if dist z a ≤ r then g z else z) else (if dist z a ≤ r then g z else z)) = z := by
    intro g hg z
    by_cases hz : dist z a ≤ r
    · rw [if_pos hz, if_pos (mem_closedBall.1 (hmaps g hg z hz)), g.symm_apply_apply]
    · simp [hz]
  let V : ℂ ≃ₜ ℂ :=
    { toFun := fun z => if dist z a ≤ r then h z else z
      invFun := fun z => if dist z a ≤ r then h.symm z else z
      left_inv := hinv h hfix
      right_inv := fun z => by simpa using hinv h.symm hfix' z
      continuous_toFun := hcont h hfix
      continuous_invFun := hcont h.symm hfix' }
  have hV : ∀ x, IsOrientationPreservingAt V x :=
    isOrientationPreservingAt_of_eventuallyEq_id V (p := a + ((r + 1 : ℝ) : ℂ)) (by
      filter_upwards [(isClosed_closedBall (x := a) (ε := r)).isOpen_compl.mem_nhds
        (show a + ((r + 1 : ℝ) : ℂ) ∈ (closedBall a r)ᶜ by
          rw [mem_compl_iff, mem_closedBall, dist_eq_norm, add_sub_cancel_left,
            Complex.norm_real, Real.norm_of_nonneg (by linarith)]
          linarith)] with z hz
      exact if_neg hz)
  refine ⟨V.trans T, fun z => (hT _).comp (hV z), fun z hz => ?_, fun z hz => ?_⟩
  · show T (if dist z a ≤ r then h z else z) = T' z
    rw [if_pos (mem_closedBall.1 hz), hh, Homeomorph.trans_apply, T.apply_symm_apply]
  · show T (if dist z a ≤ r then h z else z) = T z
    split_ifs with h'
    · rw [hfix z (le_antisymm h' (not_lt.1 hz))]
    · rfl

/-- The inside of a round circle is the open disc. -/
theorem inside_round (a : ℂ) {r : ℝ} (hr : 0 < r) : Jordan.inside (sphere a r) = ball a r := by
  have hs : Homeomorph.addLeft a '' sphere 0 r = sphere a r := by
    ext w
    simp [sub_eq_neg_add]
  rw [← hs, Jordan.inside_image, Jordan.inside_sphere hr]
  ext w
  simp [sub_eq_neg_add]

/-- A homeomorphism carries the disc onto the cell of the image of its circle. -/
theorem image_closedBall_eq_cell (T : ℂ ≃ₜ ℂ) {a : ℂ} {r : ℝ} (hr : 0 < r) :
    T '' closedBall a r = Jordan.cell (T '' sphere a r) := by
  rw [Jordan.cell_image, Jordan.cell, inside_round a hr, ball_union_sphere]

/-- The standard seams lie in the closed pair of pants. -/
theorem standardSeam_subset {A : Set ℂ} (hA : A ∈ Planar.standardSeams) {z : ℂ} (hz : z ∈ A) :
    ‖z‖ ≤ 2 ∧ 1 / 2 ≤ ‖z + 1‖ ∧ 1 / 2 ≤ ‖z - 1‖ := by
  have h := PantsModel.carrier_eq ▸
    (PantsModel.seams_subset Planar.isPantsSeams_standardSeams hA).1 hz
  simpa [Planar.holedDisc, Planar.pantsHoles, dist_eq_norm] using h

/-- The lift which changes nothing. -/
def CircleLift.refl : CircleLift :=
  ⟨id, continuous_id, strictMono_id, fun _ => rfl, rfl⟩

/-- The circles, seams and lowest points of the nodes of a bracketing lie in its disc. -/
theorem node_subset_disc {k s : ℕ} {t : Bracketing Unit} {x : ℕ × ℕ × ℕ} (hx : x ∈ pieces s t) :
    nodeCircle k x ⊆ closedBall (nodeCentre k s (size t)) (nodeRadius (size t)) ∧
      nodePoint k x ∈ closedBall (nodeCentre k s (size t)) (nodeRadius (size t)) ∧
      ∀ A ∈ nodeSeams k x, A ⊆ closedBall (nodeCentre k s (size t)) (nodeRadius (size t)) := by
  obtain ⟨hp, hq, hs, he⟩ := mem_pieces hx
  have hsub : closedBall (nodeCentre k x.1 (x.2.1 + x.2.2)) (nodeRadius (x.2.1 + x.2.2)) ⊆
      closedBall (nodeCentre k s (size t)) (nodeRadius (size t)) :=
    closedBall_node_subset (by omega) hs (by omega)
  exact ⟨sphere_subset_closedBall.trans hsub,
    hsub (sphere_subset_closedBall (nodePoint_mem_nodeCircle (by omega))),
    fun A hA => ((nodeSeam_subset hp hq hA).trans nodeClosure_subset_closedBall).trans hsub⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {k : ℕ} {Φ : ℂ → S} {M : Marking X}

/-- The homeomorphism `F` carries the disc of the block of the bracketing `t` at `s` onto the cell
of `J`, with the circles, points and seams of `t` onto those of the marking there. -/
structure IsBlockMap (k : ℕ) (Φ : ℂ → S) (M : Marking X) (J : Set ℂ) (t : Bracketing Unit)
    (s : ℕ) (F : ℂ ≃ₜ ℂ) : Prop where
  /-- It preserves orientation. -/
  preserves : ∀ z, IsOrientationPreservingAt F z
  /-- The circle of the block goes onto `J`. -/
  image_sphere : F '' sphere (nodeCentre k s (size t)) (nodeRadius (size t)) = J
  /-- Its lowest point goes to a distinguished point. -/
  point : F (nodeCentre k s (size t) - nodeRadius (size t) * Complex.I) ∈ distinguished k Φ M
  /-- The holes of the block go onto those in the cell. -/
  holes : {K | K ∈ holeCircles k ∧
      K ⊆ F '' closedBall (nodeCentre k s (size t)) (nodeRadius (size t))} =
    (fun i => F '' sphere (holeCentre k i) (1 / 2)) '' Ico s (s + size t)
  /-- Their lowest points go to distinguished points. -/
  hole_points : ∀ i ∈ Ico s (s + size t),
    F (holeCentre k i - Complex.I / 2) ∈ distinguished k Φ M
  /-- The circles of the nodes go onto the curves in the cell. -/
  curves : {K | K ∈ nodeCurves k Φ M ∧
      K ⊆ F '' closedBall (nodeCentre k s (size t)) (nodeRadius (size t))} =
    (fun x => F '' nodeCircle k x) '' {x | x ∈ pieces s t}
  /-- Their lowest points go to distinguished points. -/
  node_points : ∀ x ∈ pieces s t, F (nodePoint k x) ∈ distinguished k Φ M
  /-- The seams of the nodes go onto those in the cell. -/
  seams : {A | A ∈ pullSet k Φ '' M.seams ∧
      A ⊆ F '' closedBall (nodeCentre k s (size t)) (nodeRadius (size t))} =
    (fun A => F '' A) '' ⋃ x ∈ {x | x ∈ pieces s t}, nodeSeams k x

variable (hΦ : IsParam X k Φ) (hk : 2 ≤ k)
include hΦ hk

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- The circle of a hole is the image of a block with one letter. -/
theorem isBlockMap_leaf {j : ℕ} (hj : j < k) (s : ℕ) :
    ∃ F, IsBlockMap k Φ M (sphere (holeCentre k j) (1 / 2)) (.leaf ()) s F := by
  set F : ℂ ≃ₜ ℂ := Homeomorph.addLeft (holeCentre k j - holeCentre k s) with hF
  have hc : nodeCentre k s (size (Bracketing.leaf ())) = holeCentre k s := by
    rw [size_leaf, ← holeCentre_eq_nodeCentre]
  have hr : nodeRadius (size (Bracketing.leaf ())) = 1 / 2 := by rw [size_leaf, nodeRadius_one]
  have hsph : ∀ r, F '' sphere (holeCentre k s) r = sphere (holeCentre k j) r := fun r => by
    rw [hF, Homeomorph.coe_addLeft, image_add_left]
    ext w
    rw [mem_preimage, mem_sphere, mem_sphere, dist_eq_norm, dist_eq_norm,
      show -(holeCentre k j - holeCentre k s) + w - holeCentre k s = w - holeCentre k j by ring]
  have hcell : F '' closedBall (holeCentre k s) (1 / 2) = closedBall (holeCentre k j) (1 / 2) := by
    rw [image_closedBall_eq_cell F one_half_pos, hsph, Jordan.cell,
      inside_round _ one_half_pos, ball_union_sphere]
  have hpt : F (holeCentre k s - Complex.I / 2) ∈ distinguished k Φ M := by
    refine modelVertices_subset_distinguished hΦ hk (.inr ⟨_, mem_holeCentres.2 ⟨j, hj, rfl⟩, ?_⟩)
    simp [hF]
  have hoff : ∀ K : Set ℂ, K ⊆ closedBall (holeCentre k j) (1 / 2) →
      Disjoint K (modelRegion k) := fun K hK => disjoint_left.2 fun z hz hz' => by
    have h1 := (mem_modelRegion.1 hz').2 j hj
    have h2 := mem_closedBall.1 (hK hz)
    rw [dist_eq_norm] at h2
    linarith
  have hone : Ico s (s + 1) = {s} := by
    ext i
    simp
    omega
  refine ⟨F, fun z => (isOrientationPreservingAt_add_left _ z), ?_, ?_, ?_, fun i hi => ?_, ?_,
    fun x hx => (List.not_mem_nil hx).elim, ?_⟩
  · rw [hc, hr, hsph]
  · rw [hc, hr]
    convert hpt using 2
    push_cast
    ring
  · rw [hc, hr, hcell, size_leaf, hone, image_singleton, hsph]
    refine subset_antisymm ?_ (singleton_subset_iff.2 ⟨⟨j, hj, rfl⟩, sphere_subset_closedBall⟩)
    rintro K ⟨⟨i, -, rfl⟩, hK⟩
    rcases eq_or_ne i j with rfl | hij
    · rfl
    exfalso
    have hb := hK (show holeCentre k i + (1 / 2 : ℝ) ∈ sphere (holeCentre k i) (1 / 2) by simp)
    rw [mem_closedBall, dist_eq_norm] at hb
    have h1 := norm_sub_le_norm_sub_add_norm_sub (holeCentre k i)
      (holeCentre k i + (1 / 2 : ℝ)) (holeCentre k j)
    simp at h1 hb
    linarith [two_le_norm_holeCentre_sub (k := k) hij]
  · rw [size_leaf, hone] at hi
    exact hi ▸ hpt
  · rw [hc, hr, hcell]
    refine Eq.trans (eq_empty_iff_forall_notMem.2 ?_) (by simp [pieces])
    rintro K ⟨hK | ⟨c, hc', rfl⟩, hKb⟩
    · have hz : -(nodeRadius k : ℂ) * Complex.I ∈ K := by
        rw [hK, mem_sphere_zero_iff_norm]
        simp [abs_of_pos (nodeRadius_pos (m := k) (by omega))]
      have h1 := hKb hz
      rw [mem_closedBall, dist_eq_norm] at h1
      have h2 := norm_le_norm_sub_add (-(nodeRadius k : ℂ) * Complex.I) (holeCentre k j)
      rw [mem_sphere_zero_iff_norm.1 (hK ▸ hz)] at h2
      linarith [norm_holeCentre_add_lt hk hj]
    · obtain ⟨y, hy⟩ := (M.isSimpleClosedCurve c hc').infinite.nonempty
      obtain ⟨z, hz, rfl⟩ := (image_pullSet hΦ c).symm.subset hy
      exact disjoint_left.1 (hoff _ hKb) hz (pullSet_curve_subset hΦ hk hc' hz)
  · rw [hc, hr, hcell]
    refine Eq.trans (eq_empty_iff_forall_notMem.2 ?_) (by simp [pieces])
    rintro A ⟨hA, hAb⟩
    obtain ⟨z, hz, hz'⟩ := seam_inter_modelRegion hΦ hk hA
    exact disjoint_left.1 (hoff A hAb) hz hz'

omit [FiniteDimensional ℝ E] in
/-- **Joining two blocks at a piece.** -/
theorem isBlockMap_join {J : Set ℂ} {T Fl Fr : ℂ ≃ₜ ℂ} {l r : Bracketing Unit} {s : ℕ}
    (hT : IsPieceMap k Φ M J T) (hJ : J ∈ nodeCurves k Φ M)
    (hl : IsBlockMap k Φ M (T '' sphere (-1) (1 / 2)) l s Fl)
    (hr : IsBlockMap k Φ M (T '' sphere 1 (1 / 2)) r (s + size l) Fr) :
    ∃ F, IsBlockMap k Φ M J (.join l r) s F := by
  obtain ⟨p, hpdef⟩ : ∃ p, size l = p := ⟨_, rfl⟩
  obtain ⟨q, hqdef⟩ : ∃ q, size r = q := ⟨_, rfl⟩
  have hp : 1 ≤ p := hpdef ▸ one_le_size l
  have hq : 1 ≤ q := hqdef ▸ one_le_size r
  have hm : size (Bracketing.join l r) = p + q := by rw [size_join, hpdef, hqdef]
  rw [hpdef] at hr
  set cl := nodeCentre k s p with hcl
  set cr := nodeCentre k (s + p) q with hcr
  set c := nodeCentre k s (p + q) with hc
  set μ := nodeMap k s p q with hμ
  have hρl := nodeRadius_pos hp
  have hρr := nodeRadius_pos hq
  have hρ := nodeRadius_pos (m := p + q) (by omega)
  -- the lifts with which the piece map meets the two block maps
  have hlift : ∀ (F : ℂ ≃ₜ ℂ) (e a : ℂ) (ρ : ℝ), 0 < ρ → e ∈ Planar.pantsHoles →
      (∀ z, IsOrientationPreservingAt F z) → F '' sphere a ρ = T '' sphere e (1 / 2) →
      F (a - ρ * Complex.I) ∈ distinguished k Φ M →
      ∃ G : CircleLift, ∀ x, F (circlePoint a ρ x) = T (circlePoint e (1 / 2) (G.toFun x)) := by
    intro F e a ρ hρ he hF himg hpt
    have hlow : F (circlePoint a ρ 0) = T (circlePoint e (1 / 2) 0) := by
      refine subsingleton_distinguished_inter hΦ hk (hT.image_inner e he) ⟨?_, ?_⟩ ⟨?_, ?_⟩
      · rwa [circlePoint_zero]
      · exact himg.subset (mem_image_of_mem F
          (mem_sphere_iff_norm.2 (norm_circlePoint_sub a hρ.le 0)))
      · refine hT.mapsTo_vertices (.inr ⟨e, he, ?_⟩)
        rw [circlePoint_zero]
        push_cast
        ring
      · exact mem_image_of_mem T
          (mem_sphere_iff_norm.2 (norm_circlePoint_sub e one_half_pos.le 0))
    obtain ⟨G, hG⟩ := exists_circleLift_of_homeomorph (F.trans T.symm)
      (fun z => (isOrientationPreservingAt_symm hT.preserves _).comp (hF z)) (a := a) (b := e)
      hρ one_half_pos
      (by
        rw [show ⇑(F.trans T.symm) = T.symm ∘ F from rfl, image_comp, himg, ← image_comp,
          T.symm_comp_self, image_id])
      (by rw [Homeomorph.trans_apply, hlow, Homeomorph.symm_apply_apply])
    exact ⟨G, fun x => by rw [← hG x, Homeomorph.trans_apply, T.apply_symm_apply]⟩
  obtain ⟨Gl, hGl⟩ := hlift Fl (-1) cl _ hρl (by simp [Planar.pantsHoles]) hl.preserves
    (by simpa only [hpdef] using hl.image_sphere) (by simpa only [hpdef] using hl.point)
  obtain ⟨Gr, hGr⟩ := hlift Fr 1 cr _ hρr (by simp [Planar.pantsHoles]) hr.preserves
    (by simpa only [hqdef] using hr.image_sphere) (by simpa only [hqdef] using hr.point)
  obtain ⟨R, hR, -, -, hRC, hRseam, hR0, hRl, hRr⟩ := exists_pants_reparam CircleLift.refl Gl Gr
  -- on the node
  set W : ℂ ≃ₜ ℂ := (μ.symm.trans R).trans T with hW
  have hWμ : ∀ z, W (μ z) = T (R z) := fun z => by simp [hW]
  have hWp : ∀ z, IsOrientationPreservingAt W z := fun z => (hT.preserves _).comp
    ((hR _).comp (isOrientationPreservingAt_symm
      (isOrientationPreservingAt_nodeMap hp hq) z))
  have hμl : ∀ x, μ (circlePoint (-1) (1 / 2) x) = circlePoint cl (nodeRadius p) x := fun x => by
    have h := norm_circlePoint_sub (-1) one_half_pos.le x
    rw [sub_neg_eq_add] at h
    rw [hμ, nodeMap_of_left hp hq h.le, circlePoint, circlePoint]
    push_cast
    ring
  have hμr : ∀ x, μ (circlePoint 1 (1 / 2) x) = circlePoint cr (nodeRadius q) x := fun x => by
    rw [hμ, nodeMap_of_right hp hq (norm_circlePoint_sub 1 one_half_pos.le x).le, circlePoint,
      circlePoint]
    push_cast
    ring
  have hWl : ∀ z ∈ sphere cl (nodeRadius p), W z = Fl z := fun z hz => by
    obtain ⟨x, rfl⟩ := (range_circlePoint cl hρl.le).symm.subset hz
    rw [← hμl, hWμ, hRl, hμl, hGl]
  have hWr : ∀ z ∈ sphere cr (nodeRadius q), W z = Fr z := fun z hz => by
    obtain ⟨x, rfl⟩ := (range_circlePoint cr hρr.le).symm.subset hz
    rw [← hμr, hWμ, hRr, hμr, hGr]
  have hdisj : Disjoint (closedBall cl (nodeRadius p)) (closedBall cr (nodeRadius q)) :=
    disjoint_closedBall_node hp (le_refl (s + p))
  -- gluing
  obtain ⟨U, hUp, hUin, hUout⟩ := exists_replace hρl W Fl hWp hWl
  obtain ⟨F, hFp, hFin, hFout⟩ := exists_replace hρr U Fr hUp fun z hz => by
    rw [hUout z fun h => disjoint_left.1 hdisj (ball_subset_closedBall h)
      (sphere_subset_closedBall hz), hWr z hz]
  have hFl : ∀ z ∈ closedBall cl (nodeRadius p), F z = Fl z := fun z hz => by
    rw [hFout z fun h => disjoint_left.1 hdisj hz (ball_subset_closedBall h), hUin z hz]
  have hFW : ∀ z, ¬ ‖z + 1‖ < 1 / 2 → ¬ ‖z - 1‖ < 1 / 2 → F (μ z) = T (R z) := fun z h1 h2 => by
    rw [hFout, hUout, hWμ]
    · rwa [mem_ball, dist_eq_norm, (norm_nodeMap_sub_left hp hq z).2]
    · rwa [mem_ball, dist_eq_norm, (norm_nodeMap_sub_right hp hq z).2]
  have houter : ∀ z : ℂ, ‖z‖ = 2 → ¬ ‖z + 1‖ < 1 / 2 ∧ ¬ ‖z - 1‖ < 1 / 2 := fun z hz => by
    have h1 := norm_add_le (z + 1) (-1)
    have h2 := norm_add_le (z - 1) 1
    simp at h1 h2
    constructor <;> linarith
  have hsphere : F '' sphere c (nodeRadius (p + q)) = J := by
    rw [hc, ← image_nodeMap_outerCircle hp hq, image_image]
    rw [image_congr (g := fun z => T (R z)) fun z hz => hFW z
      (houter z (mem_sphere_zero_iff_norm.1 hz)).1 (houter z (mem_sphere_zero_iff_norm.1 hz)).2]
    rw [← image_image T R, hRC _ (mem_insert _ _), hT.image_outer]
  have hcell : F '' closedBall c (nodeRadius (p + q)) = T '' closedBall 0 2 := by
    rw [image_closedBall_eq_cell F hρ, image_closedBall_eq_cell T two_pos, hsphere, hT.image_outer]
  have hcelll : Fl '' closedBall cl (nodeRadius p) = T '' closedBall (-1) (1 / 2) := by
    rw [image_closedBall_eq_cell Fl hρl, image_closedBall_eq_cell T one_half_pos]
    congr 1
    simpa only [hpdef] using hl.image_sphere
  have hcellr : Fr '' closedBall cr (nodeRadius q) = T '' closedBall 1 (1 / 2) := by
    rw [image_closedBall_eq_cell Fr hρr, image_closedBall_eq_cell T one_half_pos]
    congr 1
    simpa only [hqdef] using hr.image_sphere
  have hsub : ∀ e ∈ Planar.pantsHoles,
      T '' closedBall e (1 / 2) ⊆ T '' closedBall 0 2 := fun e he => by
    refine image_mono (closedBall_subset_closedBall' ?_)
    simp [Planar.pantsHoles] at he
    rcases he with rfl | rfl <;> norm_num
  -- sets in the discs of the blocks
  have hcongl : ∀ C ⊆ closedBall cl (nodeRadius p), F '' C = Fl '' C := fun C hC =>
    image_congr fun z hz => hFl z (hC hz)
  have hcongr : ∀ C ⊆ closedBall cr (nodeRadius q), F '' C = Fr '' C := fun C hC =>
    image_congr fun z hz => hFin z (hC hz)
  have hholel : ∀ i ∈ Ico s (s + p),
      closedBall (holeCentre k i) (1 / 2) ⊆ closedBall cl (nodeRadius p) := fun i hi => by
    rw [holeCentre_eq_nodeCentre, ← nodeRadius_one]
    exact closedBall_node_subset le_rfl hi.1 hi.2
  have hholer : ∀ i ∈ Ico (s + p) (s + p + q),
      closedBall (holeCentre k i) (1 / 2) ⊆ closedBall cr (nodeRadius q) := fun i hi => by
    rw [holeCentre_eq_nodeCentre, ← nodeRadius_one]
    exact closedBall_node_subset le_rfl hi.1 hi.2
  have hsplit : Ico s (s + (p + q)) = Ico s (s + p) ∪ Ico (s + p) (s + p + q) := by
    rw [Ico_union_Ico_eq_Ico (Nat.le_add_right _ _) (Nat.le_add_right _ _), add_assoc]
  have hpieces : {x | x ∈ pieces s (Bracketing.join l r)} =
      insert (s, p, q) ({x | x ∈ pieces s l} ∪ {x | x ∈ pieces (s + p) r}) := by
    ext x
    simp [pieces, hpdef, hqdef]
  have hdiscl : ∀ x ∈ pieces s l, nodeCircle k x ⊆ closedBall cl (nodeRadius p) ∧
      nodePoint k x ∈ closedBall cl (nodeRadius p) ∧
      ∀ A ∈ nodeSeams k x, A ⊆ closedBall cl (nodeRadius p) := fun x hx => by
    simpa only [hpdef] using node_subset_disc (k := k) hx
  have hdiscr : ∀ x ∈ pieces (s + p) r, nodeCircle k x ⊆ closedBall cr (nodeRadius q) ∧
      nodePoint k x ∈ closedBall cr (nodeRadius q) ∧
      ∀ A ∈ nodeSeams k x, A ⊆ closedBall cr (nodeRadius q) := fun x hx => by
    simpa only [hqdef] using node_subset_disc (k := k) hx
  refine ⟨F, hFp, by rw [hm]; exact hsphere, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hm, ← nodeMap_outerPoint hp hq, hFW]
    · rw [show Planar.outerPoint = circlePoint 0 2 0 by
        rw [circlePoint_zero, Planar.outerPoint]; push_cast; ring, hR0]
      refine hT.mapsTo_vertices (.inl ?_)
      show circlePoint 0 2 0 = _
      rw [circlePoint_zero]
      ring
    · exact (houter _ (by simp [Planar.outerPoint])).1
    · exact (houter _ (by simp [Planar.outerPoint])).2
  · have el := hl.holes
    have er := hr.holes
    rw [hpdef, ← hcl, hcelll] at el
    rw [hqdef, ← hcr, hcellr] at er
    rw [hm, hcell, hsplit, image_union,
      image_congr fun i hi => hcongl _ (sphere_subset_closedBall.trans (hholel i hi)), ← el,
      image_congr fun i hi => hcongr _ (sphere_subset_closedBall.trans (hholer i hi)), ← er]
    ext K
    refine ⟨fun hK => ?_, ?_⟩
    · rcases hT.circle_cases K (.inr hK.1) hK.2 with rfl | ⟨e, he, hKe⟩
      · exact absurd hK.1 (notMem_holeCircles hΦ hk hJ)
      · simp [Planar.pantsHoles] at he
        rcases he with rfl | rfl
        exacts [.inl ⟨hK.1, hKe⟩, .inr ⟨hK.1, hKe⟩]
    · rintro (h | h) <;> exact ⟨h.1, h.2.trans (hsub _ (by simp [Planar.pantsHoles]))⟩
  · intro i hi
    rw [hm, hsplit] at hi
    have hmem : holeCentre k i - Complex.I / 2 ∈ closedBall (holeCentre k i) (1 / 2) := by
      simp [mem_closedBall]
    rcases hi with hi | hi
    · rw [hFl _ (hholel i hi hmem)]
      exact hl.hole_points i (by rwa [hpdef])
    · rw [hFin _ (hholer i hi hmem)]
      exact hr.hole_points i (by rwa [hqdef])
  · have el := hl.curves
    have er := hr.curves
    rw [hpdef, ← hcl, hcelll] at el
    rw [hqdef, ← hcr, hcellr] at er
    rw [hm, hcell, hpieces, image_insert_eq, image_union,
      image_congr (s := {x | x ∈ pieces s l}) fun x hx => hcongl _ (hdiscl x hx).1, ← el,
      image_congr (s := {x | x ∈ pieces (s + p) r}) fun x hx => hcongr _ (hdiscr x hx).1, ← er]
    have hroot : F '' nodeCircle k (s, p, q) = J := hsphere
    rw [hroot]
    ext K
    refine ⟨fun hK => ?_, ?_⟩
    · rcases hT.circle_cases K (.inl hK.1) hK.2 with rfl | ⟨e, he, hKe⟩
      · exact .inl rfl
      · simp [Planar.pantsHoles] at he
        rcases he with rfl | rfl
        exacts [.inr (.inl ⟨hK.1, hKe⟩), .inr (.inr ⟨hK.1, hKe⟩)]
    · rintro (rfl | h | h)
      · exact ⟨hJ, hT.image_outer ▸ image_mono sphere_subset_closedBall⟩
      all_goals exact ⟨h.1, h.2.trans (hsub _ (by simp [Planar.pantsHoles]))⟩
  · intro x hx
    have hx' : x ∈ insert (s, p, q) ({x | x ∈ pieces s l} ∪ {x | x ∈ pieces (s + p) r}) :=
      hpieces.subset hx
    rcases hx' with rfl | hx' | hx'
    · rw [nodePoint, ← nodeMap_outerPoint hp hq, hFW _
        (houter _ (by simp [Planar.outerPoint])).1 (houter _ (by simp [Planar.outerPoint])).2,
        show Planar.outerPoint = circlePoint 0 2 0 by
          rw [circlePoint_zero, Planar.outerPoint]; push_cast; ring, hR0]
      refine hT.mapsTo_vertices (.inl ?_)
      show circlePoint 0 2 0 = _
      rw [circlePoint_zero]
      ring
    · rw [hFl _ (hdiscl x hx').2.1]
      exact hl.node_points x hx'
    · rw [hFin _ (hdiscr x hx').2.1]
      exact hr.node_points x hx'
  · have el := hl.seams
    have er := hr.seams
    rw [hpdef, ← hcl, hcelll] at el
    rw [hqdef, ← hcr, hcellr] at er
    have hroot : (fun A => F '' A) '' nodeSeams k (s, p, q) =
        (fun A => T '' A) '' Planar.standardSeams := by
      rw [nodeSeams, image_image]
      refine image_congr fun A hA => ?_
      rw [image_image]
      refine image_congr fun z hz => ?_
      obtain ⟨-, h1, h2⟩ := standardSeam_subset hA hz
      rw [hFW z (not_lt.2 h1) (not_lt.2 h2), hRseam A hA z hz]
    have hgl : (fun A => F '' A) '' (⋃ x ∈ {x | x ∈ pieces s l}, nodeSeams k x) =
        (fun A => Fl '' A) '' ⋃ x ∈ {x | x ∈ pieces s l}, nodeSeams k x :=
      image_congr fun A hA => by
        obtain ⟨x, hx, hAx⟩ := mem_iUnion₂.1 hA
        exact hcongl A ((hdiscl x hx).2.2 A hAx)
    have hgr : (fun A => F '' A) '' (⋃ x ∈ {x | x ∈ pieces (s + p) r}, nodeSeams k x) =
        (fun A => Fr '' A) '' ⋃ x ∈ {x | x ∈ pieces (s + p) r}, nodeSeams k x :=
      image_congr fun A hA => by
        obtain ⟨x, hx, hAx⟩ := mem_iUnion₂.1 hA
        exact hcongr A ((hdiscr x hx).2.2 A hAx)
    rw [hm, hcell, hpieces, biUnion_insert, biUnion_union, image_union, image_union, hroot, hgl,
      hgr, ← el, ← er]
    ext A
    refine ⟨fun hA => ?_, ?_⟩
    · rcases hT.seam_cases A hA.1 hA.2 with ⟨A', hA', rfl⟩ | ⟨e, he, hAe⟩
      · exact .inl ⟨A', hA', rfl⟩
      · simp [Planar.pantsHoles] at he
        rcases he with rfl | rfl
        exacts [.inr (.inl ⟨hA.1, hAe⟩), .inr (.inr ⟨hA.1, hAe⟩)]
    · rintro (⟨A', hA', rfl⟩ | h | h)
      · exact ⟨hT.image_seam A' hA', image_mono fun z hz =>
          mem_closedBall_zero_iff.2 (standardSeam_subset hA' hz).1⟩
      all_goals exact ⟨h.1, h.2.trans (hsub _ (by simp [Planar.pantsHoles]))⟩

omit [FiniteDimensional ℝ E] in
/-- Every curve bounds the image of a block. -/
theorem exists_isBlockMap (hpiece : ∀ J ∈ nodeCurves k Φ M, ∃ T, IsPieceMap k Φ M J T)
    {J : Set ℂ} (hJ : J ∈ nodeCurves k Φ M) :
    ∃ t, ∀ s, ∃ F, IsBlockMap k Φ M J t s F := by
  have hfin : (nodeCurves k Φ M).Finite := (M.finite_curves.image _).insert _
  induction hn : {K | K ∈ nodeCurves k Φ M ∧ K ⊆ Jordan.cell J}.ncard using Nat.strong_induction_on
    generalizing J with
  | _ n ih =>
    obtain ⟨T, hT⟩ := hpiece J hJ
    have key : ∀ e ∈ Planar.pantsHoles,
        ∃ t, ∀ s, ∃ F, IsBlockMap k Φ M (T '' sphere e (1 / 2)) t s F := by
      intro e he
      rcases hT.image_inner e he with h | ⟨j, hj, h⟩
      · refine ih _ ?_ h rfl
        rw [← hn]
        refine ncard_lt_ncard ⟨fun K hK => ⟨hK.1, hK.2.trans ?_⟩, fun hsub => ?_⟩
          (hfin.subset fun _ hK => hK.1)
        · rw [← hT.image_outer, ← image_closedBall_eq_cell T two_pos,
            ← image_closedBall_eq_cell T one_half_pos]
          refine image_mono (closedBall_subset_closedBall' ?_)
          simp [Planar.pantsHoles] at he
          rcases he with rfl | rfl <;> norm_num
        · have hJe := (hsub ⟨hJ, subset_union_right⟩).2
          rw [← image_closedBall_eq_cell T one_half_pos, ← hT.image_outer,
            image_subset_image_iff T.injective] at hJe
          have h2 := mem_closedBall.1 (hJe (show (-2 : ℂ) * Complex.I ∈ sphere 0 2 by simp))
          rw [dist_eq_norm] at h2
          have h3 := norm_le_norm_sub_add ((-2 : ℂ) * Complex.I) e
          simp [Planar.pantsHoles] at he
          rcases he with rfl | rfl <;> simp at h2 h3 <;> linarith
      · exact ⟨.leaf (), fun s => h ▸ isBlockMap_leaf hΦ hk hj s⟩
    obtain ⟨l, hl⟩ := key (-1) (by simp [Planar.pantsHoles])
    obtain ⟨r, hr⟩ := key 1 (by simp [Planar.pantsHoles])
    refine ⟨.join l r, fun s => ?_⟩
    obtain ⟨Fl, hFl⟩ := hl s
    obtain ⟨Fr, hFr⟩ := hr (s + size l)
    exact isBlockMap_join hΦ hk hT hJ hFl hFr

omit [FiniteDimensional ℝ E] in
/-- **A marking with a piece map inside every curve is the marking of a bracketing.** -/
theorem exists_isTreeMarking_of_pieceMaps
    (hpiece : ∀ J ∈ nodeCurves k Φ M, ∃ T, IsPieceMap k Φ M J T) :
    ∃ (Ψ : ℂ → S) (t : Bracketing Unit), IsParam X k Ψ ∧ size t = k ∧
      Ψ '' sphere 0 (nodeRadius k) = Φ '' sphere 0 (nodeRadius k) ∧ IsTreeMarking X Ψ t M := by
  set O := sphere (0 : ℂ) (nodeRadius k) with hO
  have hρ : 0 < nodeRadius k := nodeRadius_pos (by omega)
  have hOm : O ∈ nodeCurves k Φ M := mem_insert _ _
  obtain ⟨t, ht⟩ := exists_isBlockMap hΦ hk hpiece hOm
  obtain ⟨F, hF⟩ := ht 0
  have hcell : F '' closedBall (nodeCentre k 0 (size t)) (nodeRadius (size t)) =
      closedBall 0 (nodeRadius k) := by
    rw [image_closedBall_eq_cell F (nodeRadius_pos (one_le_size t)), hF.image_sphere, hO,
      Jordan.cell, inside_round 0 hρ, ball_union_sphere]
  have hhole_sub : ∀ K ∈ holeCircles k, K ⊆ closedBall (0 : ℂ) (nodeRadius k) := by
    rintro _ ⟨i, hi, rfl⟩
    exact (circle_subset_modelDisc hk (holeCircle_mem_modelCircles hi)).trans sdiff_subset
  have hholes := hF.holes
  simp only [hcell, zero_add] at hholes
  rw [sep_eq_self_iff_mem_true.2 hhole_sub] at hholes
  have hinj : Function.Injective fun i => sphere (holeCentre k i) (1 / 2) := fun i j h => by
    by_contra hij
    have h1 := h.subset (show holeCentre k i + (1 / 2 : ℝ) ∈ sphere (holeCentre k i) (1 / 2) by
      simp)
    rw [mem_sphere, dist_eq_norm] at h1
    have h2 := norm_sub_le_norm_sub_add_norm_sub (holeCentre k i)
      (holeCentre k i + (1 / 2 : ℝ)) (holeCentre k j)
    simp at h1 h2
    linarith [two_le_norm_holeCentre_sub (k := k) hij]
  have hsize : size t = k := by
    have h := congrArg ncard hholes
    rw [ncard_image_of_injective _ (fun i j h => hinj (image_injective.2 F.injective h)),
      holeCircles, ncard_image_of_injective _ hinj] at h
    simpa using h.symm
  rw [hsize] at hcell hholes
  rw [nodeCentre_self] at hcell
  have hsph : F '' O = O := by simpa [hsize, nodeCentre_self, hO] using hF.image_sphere
  have hball : F '' ball 0 (nodeRadius k) = ball 0 (nodeRadius k) := by
    rw [← inside_round 0 hρ, ← hO, ← Jordan.inside_image, hsph]
  have hunion : ∀ f : Set ℂ → Set ℂ, (∀ i < k, F '' f (sphere (holeCentre k i) (1 / 2)) =
      f (F '' sphere (holeCentre k i) (1 / 2))) →
      F '' ⋃ K ∈ holeCircles k, f K = ⋃ K ∈ holeCircles k, f K := fun f hf => by
    conv_rhs => rw [hholes]
    rw [image_iUnion₂, holeCircles, biUnion_image, biUnion_image]
    refine iUnion_congr fun i => ?_
    simp only [mem_Iio, mem_Ico, zero_le, true_and]
    exact iUnion_congr fun hi => hf i hi
  have hb : ∀ r, (⋃ z ∈ holeCentres k, ball z r) = ⋃ i ∈ Iio k, ball (holeCentre k i) r :=
    fun r => by simp [holeCentres]
  have hcb : (⋃ z ∈ holeCentres k, closedBall z (1 / 2)) =
      ⋃ i ∈ Iio k, closedBall (holeCentre k i) (1 / 2) := by simp [holeCentres]
  have hins : (⋃ i ∈ Iio k, ball (holeCentre k i) (1 / 2)) =
      ⋃ K ∈ holeCircles k, Jordan.inside K := by
    rw [holeCircles, biUnion_image]
    exact iUnion₂_congr fun i _ => (inside_round _ one_half_pos).symm
  have hcl : (⋃ i ∈ Iio k, closedBall (holeCentre k i) (1 / 2)) =
      ⋃ K ∈ holeCircles k, Jordan.cell K := by
    rw [holeCircles, biUnion_image]
    exact iUnion₂_congr fun i _ => by rw [Jordan.cell, inside_round _ one_half_pos,
      ball_union_sphere]
  have hdisc : F '' modelDisc k = modelDisc k := by
    rw [modelDisc, Planar.holedDisc, image_sdiff F.injective, hcell, hb, hins,
      hunion _ fun i _ => (Jordan.inside_image F _).symm]
  have hreg : F '' modelRegion k = modelRegion k := by
    rw [modelRegion, Planar.openHoledDisc, image_sdiff F.injective, hball, hcb, hcl,
      hunion _ fun i _ => (Jordan.cell_image F _).symm]
  have hcirc : F '' ⋃₀ modelCircles k = ⋃₀ modelCircles k := by
    rw [← union_sdiff_cancel_left (s := modelRegion k)
      (t := ⋃₀ modelCircles k) ((modelDisc_eq k hk).2.inter_eq.le),
      ← (modelDisc_eq k hk).1, image_sdiff F.injective, hdisc, hreg]
  have hvert : MapsTo F (modelVertices k) (modelVertices k) := by
    intro z hz
    rcases hz with rfl | ⟨a, ha, rfl⟩
    · refine .inl (subsingleton_distinguished_inter hΦ hk (.inl hOm) ⟨?_, hsph.subset
        (mem_image_of_mem F ?_)⟩ ⟨modelVertices_subset_distinguished hΦ hk (.inl rfl), ?_⟩)
      · simpa [hsize, nodeCentre_self, neg_mul] using hF.point
      all_goals exact mem_sphere_zero_iff_norm.2 (by simp [abs_of_pos hρ])
    · obtain ⟨i, hi, rfl⟩ := mem_holeCentres.1 ha
      obtain ⟨j, hj, hji⟩ : F '' sphere (holeCentre k i) (1 / 2) ∈ holeCircles k :=
        hholes.symm.subset ⟨i, ⟨Nat.zero_le i, hi⟩, rfl⟩
      refine .inr ⟨_, mem_holeCentres.2 ⟨j, hj, rfl⟩, subsingleton_distinguished_inter (M := M)
        hΦ hk
        (.inr ⟨j, hj, rfl⟩) ⟨modelVertices_subset_distinguished hΦ hk
          (.inr ⟨_, mem_holeCentres.2 ⟨j, hj, rfl⟩, rfl⟩), ?_⟩ ⟨?_, ?_⟩⟩
      · simp
      · exact hF.hole_points i ⟨Nat.zero_le i, by rw [hsize, zero_add]; exact hi⟩
      · exact hji.symm.subset (mem_image_of_mem F (by simp))
  have hmaps : MapsTo F (modelDisc k) (modelDisc k) := fun z hz =>
    hdisc.subset (mem_image_of_mem F hz)
  have hΨ : IsParam X k (Φ ∘ F) :=
    { continuousOn := hΦ.continuousOn.comp F.continuous.continuousOn hmaps
      injOn := hΦ.injOn.comp F.injective.injOn hmaps
      image_eq := by rw [image_comp, hdisc, hΦ.image_eq]
      preserves := fun z hz =>
        (hΦ.preserves _ (hreg.subset (mem_image_of_mem F hz))).comp_right (hF.preserves z)
      boundary_eq := by rw [hΦ.boundary_eq, image_comp, hcirc]
      mapsTo_vertices := hΦ.mapsTo_vertices.comp hvert }
  refine ⟨Φ ∘ F, t, hΨ, hsize, by rw [image_comp, hsph], ?_⟩
  -- the curves
  have hall : ∀ K ∈ nodeCurves k Φ M, K ⊆ closedBall (0 : ℂ) (nodeRadius k) := by
    rintro K (rfl | ⟨c, hc, rfl⟩)
    exacts [sphere_subset_closedBall, inter_subset_left.trans sdiff_subset]
  have hcurves := hF.curves
  simp only [hsize, nodeCentre_self, hcell] at hcurves
  rw [sep_eq_self_iff_mem_true.2 hall] at hcurves
  obtain ⟨root, rest, hpc, hroot⟩ : ∃ root rest, pieces 0 t = root :: rest ∧
      nodeCircle k root = O := by
    cases t with
    | leaf a => simp [size_leaf] at hsize; omega
    | join a b =>
      refine ⟨_, _, rfl, ?_⟩
      rw [size_join] at hsize
      simp [nodeCircle, hsize, nodeCentre_self, hO]
  have hrest : ∀ x ∈ rest, x.2.1 + x.2.2 < k := fun x hx =>
    hsize ▸ mem_pieces_tail (s := 0) (t := t) (by rwa [hpc, List.tail_cons])
  have hne : ∀ x ∈ rest, nodeCircle k x ≠ O := by
    intro x hx he
    obtain ⟨hp, hq, hs, hle⟩ := mem_pieces (s := 0) (t := t) (x := x)
      (by rw [hpc]; exact List.mem_cons_of_mem _ hx)
    rw [hsize] at hle
    set a := nodeCentre k x.1 (x.2.1 + x.2.2)
    have hρ' := nodeRadius_pos (m := x.2.1 + x.2.2) (by omega)
    have h1 : a + (nodeRadius (x.2.1 + x.2.2) : ℂ) ∈ O :=
      he.subset (by simp [nodeCircle, a, abs_of_pos hρ'])
    rw [hO, mem_sphere_zero_iff_norm] at h1
    have h2 := norm_nodeCentre_sub_add_lt (k := k) (s := 0) (m := k) (s' := x.1)
      (m' := x.2.1 + x.2.2) (by omega) (hrest x hx) hs (by omega)
    have h3 := norm_add_le a (nodeRadius (x.2.1 + x.2.2) : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg hρ'.le] at h3
    rw [nodeCentre_self, sub_zero] at h2
    linarith
  have hMc : pullSet k Φ '' M.curves = (fun x => F '' nodeCircle k x) '' {x | x ∈ rest} := by
    have hne' : O ∉ pullSet k Φ '' M.curves := by
      rintro ⟨c, hc, e⟩
      have hz : -(nodeRadius k : ℂ) * Complex.I ∈ pullSet k Φ c :=
        e ▸ mem_sphere_zero_iff_norm.2 (by simp [abs_of_pos hρ])
      have h1 := (mem_modelRegion.1 (pullSet_curve_subset hΦ hk hc hz)).1
      simp [abs_of_pos hρ] at h1
    have hne'' : O ∉ (fun x => F '' nodeCircle k x) '' {x | x ∈ rest} := by
      rintro ⟨x, hx, e⟩
      exact hne x hx (image_injective.2 F.injective (e.trans hsph.symm))
    have h : insert O (pullSet k Φ '' M.curves) =
        insert O ((fun x => F '' nodeCircle k x) '' {x | x ∈ rest}) := by
      refine hcurves.trans ?_
      rw [hpc, show {x | x ∈ root :: rest} = insert root {x | x ∈ rest} by ext x; simp,
        image_insert_eq, hroot, hsph]
    rw [← insert_sdiff_self_of_notMem hne', h, insert_sdiff_self_of_notMem hne'']
  have htail : {x | x ∈ (pieces 0 t).tail} = {x | x ∈ rest} := by rw [hpc, List.tail_cons]
  have hMcurves : M.curves = (fun C => (Φ ∘ F) '' C) '' treeCircles t := by
    have h := congrArg (fun Y => (fun K => Φ '' K) '' Y) hMc
    simp only [image_image, image_pullSet hΦ, image_id'] at h
    rw [treeCircles, hsize, htail, image_image, h]
    rfl
  have hpt : ∀ x ∈ rest, Φ (F (nodePoint k x)) ∈ M.points ∧
      Φ (F (nodePoint k x)) ∈ (Φ ∘ F) '' nodeCircle k x := fun x hx => by
    have hxp : x ∈ pieces 0 t := by rw [hpc]; exact List.mem_cons_of_mem _ hx
    obtain ⟨hp, -, -, -⟩ := mem_pieces hxp
    have hin : nodePoint k x ∈ nodeCircle k x := by
      simp [nodePoint, nodeCircle,
        abs_of_pos (nodeRadius_pos (m := x.2.1 + x.2.2) (by omega))]
    have hc : (Φ ∘ F) '' nodeCircle k x ∈ M.curves := by
      rw [hMcurves, treeCircles, hsize, htail]
      exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨(hF.node_points x hxp).2.resolve_right fun h =>
      disjoint_left.1 (M.disjoint_boundary _ hc) (mem_image_of_mem _ hin)
        (X.markedPoints_subset h), mem_image_of_mem _ hin⟩
  refine ⟨hMcurves, ?_, ?_⟩
  · rw [treePoints, hsize, htail]
    refine subset_antisymm (fun y hy => ?_) ?_
    · obtain ⟨c, hc, hyc⟩ := M.points_subset hy
      obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := (hMcurves ▸ hc :)
      rw [htail] at hx
      rw [hsize] at hyc
      have hc' : (Φ ∘ F) '' nodeCircle k x ∈ M.curves := by
        rw [hMcurves, treeCircles, hsize, htail]
        exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩,
        (M.existsUnique_point _ hc').unique (hpt x hx) ⟨hy, hyc⟩⟩
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact (hpt x hx).1
  · have hseams := hF.seams
    simp only [hsize, nodeCentre_self, hcell] at hseams
    rw [sep_eq_self_iff_mem_true.2 (by
      rintro _ ⟨A, -, rfl⟩
      exact inter_subset_left.trans sdiff_subset)] at hseams
    have h := congrArg (fun Y => (fun K => Φ '' K) '' Y) hseams
    simp only [image_image, image_pullSet hΦ, image_id'] at h
    rw [treeSeams, hsize, h]
    rfl

/-- **A standard marking is the marking of a bracketing**, in a parametrisation which sends the
outer circle of the model onto the same boundary circle. -/
theorem exists_isTreeMarking_of_isStandard (hM : M.IsStandard) :
    ∃ (Ψ : ℂ → S) (t : Bracketing Unit), IsParam X k Ψ ∧ size t = k ∧
      Ψ '' sphere 0 (nodeRadius k) = Φ '' sphere 0 (nodeRadius k) ∧ IsTreeMarking X Ψ t M :=
  exists_isTreeMarking_of_pieceMaps hΦ hk fun _ hJ => exists_isPieceMap hΦ hk hM hJ

end BordismPresentation.GenusZero
