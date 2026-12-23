/-
Tests for the quotient of the category of topological cobordisms by the local relations.
-/
import Canon.BarNatan.Bracket.DiskCob3.Sanity
import Canon.Lemmas.BarNatan.CylinderSphereModels
import Canon.Lemmas.BarNatan.DiskCob3.EmptyCobordism
import Canon.Lemmas.BarNatan.DiskCob3.FourTube
import Canon.Lemmas.BarNatan.DiskCob3l.ClosedComponent
import Canon.Lemmas.BarNatan.DiskCob3l.Forget
import Canon.Lemmas.BarNatan.KhovanovFunctor
import Canon.Lemmas.Surface.TorusMeridians
import Canon.Lemmas.TopManifold.ConvexFrontier
import Mathlib.Analysis.Convex.PathConnected

/-!
# Tests for the category `Cob³/l(B)` with topological cobordisms

The relations `S` and `T` apply exactly to the cobordisms that have a sphere or a torus among their
connected components.  For instance a cobordism with the boundary of a convex body next to it is
zero, and one with a torus of revolution next to it is twice the cobordism.  The relation `4Tu`
holds for every cobordism that a ball meets in four discs: the surfaces in which two of the discs
are replaced by a tube are always cobordisms.  In the standard picture each box joins the two blocks
that it should join.

The relations do not collapse the category: no multiple of a smoothing without boundary points is
zero.
-/

namespace BarNatan.DiskCob3l

open Set Metric Topology CategoryTheory DiskCob3
open CylinderCobordism (solidCylinder)

variable {B : Set ℂ} {S S' : DiskCob3 B} {C K : Set (ℂ × ℝ)}

/-! ### The relations `S` and `T` -/

/-- **The relation `S`** applies to a cobordism exactly if a sphere is among its connected
components. -/
theorem isSphereRelation_iff {x : freeOf S ⟶ freeOf S'} : IsSphereRelation x ↔
    ∃ (C : Set (ℂ × ℝ)) (hC : IsCobordism S S' C), (∃ p ∈ C, Nonempty
      (connectedComponentIn C p ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧ x = freeMk C hC := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := Subtype.connectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  constructor
  · rintro ⟨C, C', hC, hC', h, ⟨f⟩, rfl⟩
    obtain ⟨p, hp, hpC⟩ := hC'.sdiff_mem_pieces h f
    exact ⟨C, hC, ⟨p, hp, ⟨(Homeomorph.setCongr hpC).trans f⟩⟩, rfl⟩
  · rintro ⟨C, hC, ⟨p, hp, ⟨f⟩⟩, rfl⟩
    exact ⟨C, _, hC, hC.sdiff_component ⟨p, hp, rfl⟩
      TopManifold.boundary_eq_empty_of_chartedSpace f, sdiff_subset, ⟨(Homeomorph.setCongr
        (sdiff_sdiff_cancel_left (connectedComponentIn_subset C p))).trans f⟩, rfl⟩

/-- **The relation `T`**: a torus among the connected components of a cobordism is dropped and
replaced by the factor `2`. -/
theorem isTorusRelation_iff {x : freeOf S ⟶ freeOf S'} : IsTorusRelation x ↔
    ∃ (C : Set (ℂ × ℝ)) (hC : IsCobordism S S' C), ∃ p ∈ C,
      Nonempty (connectedComponentIn C p ≃ₜ Circle × Circle) ∧
        ∃ h : IsCobordism S S' (C \ connectedComponentIn C p),
          x = freeMk C hC - 2 • freeMk _ h := by
  constructor
  · rintro ⟨C, C', hC, hC', h, ⟨f⟩, rfl⟩
    obtain ⟨p, hp, hpC⟩ := hC'.sdiff_mem_pieces h f
    obtain rfl : C \ connectedComponentIn C p = C' := by rw [hpC, sdiff_sdiff_cancel_left h]
    exact ⟨C, hC, p, hp, ⟨(Homeomorph.setCongr hpC).trans f⟩, hC', rfl⟩
  · rintro ⟨C, hC, p, hp, ⟨f⟩, h, rfl⟩
    exact ⟨C, _, hC, h, sdiff_subset, ⟨(Homeomorph.setCongr
      (sdiff_sdiff_cancel_left (connectedComponentIn_subset C p))).trans f⟩, rfl⟩

/-- A torus among the connected components of a cobordism may always be dropped: the other
components form a cobordism. -/
theorem exists_homMk_eq_two_nsmul (hC : IsCobordism S S' C) {p : ℂ × ℝ} (hp : p ∈ C)
    (f : connectedComponentIn C p ≃ₜ Circle × Circle) :
    ∃ h : IsCobordism S S' (C \ connectedComponentIn C p), homMk C hC = 2 • homMk _ h :=
  ⟨hC.sdiff_component ⟨p, hp, rfl⟩ (TopManifold.boundary_eq_empty_of_forall_exists_chart
    TopManifold.exists_chart_circle_prod_circle) f, homMk_eq_two_nsmul _ _ sdiff_subset
      ((Homeomorph.setCongr (sdiff_sdiff_cancel_left (connectedComponentIn_subset C p))).trans f)⟩

/-- A cobordism with the boundary of a convex body next to it is zero. -/
theorem homMk_union_frontier (hC : IsCobordism S S' C) (hK : Convex ℝ K) (hc : IsCompact K)
    (hi : (interior K).Nonempty) (hKi : K ⊆ interior solidCylinder)
    (hd : Disjoint C (frontier K)) :
    ∃ h : IsCobordism S S' (C ∪ frontier K), homMk (C ∪ frontier K) h = 0 := by
  have hfr : frontier K ⊆ K := hc.isClosed.frontier_subset
  obtain ⟨f⟩ := TopManifold.nonempty_frontier_homeomorph_sphere (n := 3) (by simp) hK hc hi
  exact ⟨hC.union (isCobordism_of_subset_interior (E := emptySmoothing) (E' := emptySmoothing) rfl
    rfl (hc.of_isClosed_subset isClosed_frontier hfr) (hfr.trans hKi)
    fun p hp => TopManifold.hasFlatChartAt_frontier_of_convex (by simp) hK hc.isClosed hi hp) rfl
    rfl hd,
    homMk_eq_zero _ hC subset_union_left ((Homeomorph.setCongr
      (union_sdiff_cancel_left (disjoint_iff_inter_eq_empty.1 hd).subset)).trans f)⟩

theorem hasFlatChartAt_torus {p : ℂ × ℝ} (hp : p ∈ SphereModels.torus) :
    TopManifold.HasFlatChartAt 3 2 SphereModels.torus p := by
  obtain ⟨-, -, -, -, hT, -⟩ := SphereModels.isCobordism_torus
  obtain ⟨U, g, hU, hpU, hg, hd, hT⟩ := hT p hp
  obtain ⟨v, -, hv⟩ := hd p hpU
  refine TopManifold.hasFlatChartAt_of_fderiv_ne_zero (by simp) (hg.of_le (by simp)).contDiffAt
    (fun h => hv (by rw [h]; rfl)) ?_
  filter_upwards [hU.mem_nhds hpU,
    (isOpen_ball.prod isOpen_Ioo).mem_nhds (SphereModels.torus_subset hp)] with q hqU hq
  have h := Set.ext_iff.1 hT q
  exact ⟨fun hqT => (h.1 ⟨hqT, hqU⟩).2.2, fun h0 =>
    (h.2 ⟨hqU, ⟨ball_subset_closedBall hq.1, Ioo_subset_Icc_self hq.2⟩, h0⟩).1⟩

/-- A cobordism with a torus of revolution next to it is twice the cobordism. -/
theorem homMk_union_torus (hC : IsCobordism S S' C) (hd : Disjoint C SphereModels.torus) :
    ∃ h : IsCobordism S S' (C ∪ SphereModels.torus),
      homMk (C ∪ SphereModels.torus) h = 2 • homMk C hC := by
  obtain ⟨f⟩ := SphereModels.nonempty_homeomorph_torus
  exact ⟨hC.union (isCobordism_of_subset_interior (E := emptySmoothing) (E' := emptySmoothing) rfl
    rfl SphereModels.isCompact_torus (fun p hp => mem_interior_solidCylinder.2
      ⟨mem_ball_zero_iff.1 (SphereModels.torus_subset hp).1, (SphereModels.torus_subset hp).2⟩)
    fun p hp => hasFlatChartAt_torus hp) rfl rfl hd,
    homMk_eq_two_nsmul _ hC subset_union_left ((Homeomorph.setCongr
      (union_sdiff_cancel_left (disjoint_iff_inter_eq_empty.1 hd).subset)).trans f.symm)⟩

/-! ### The relation `4Tu` -/

/-- The relation `4Tu` holds for every cobordism that a ball meets in four discs. -/
theorem fourTube (hC : IsCobordism S S' C) {e : ℂ × ℝ → ℂ × ℝ} (he : IsOpenEmbedding e)
    (hball : e '' closedBall 0 4 ⊆ interior solidCylinder)
    (hdiscs : C ∩ e '' closedBall 0 4 = e '' (closedBall 0 4 ∩ frontier blocks)) :
    ∃ (h₁₂ : IsCobordism S S' (replaceInBall e (blocks ∪ box₁₂) C))
      (h₃₄ : IsCobordism S S' (replaceInBall e (blocks ∪ box₃₄) C))
      (h₁₃ : IsCobordism S S' (replaceInBall e (blocks ∪ box₁₃) C))
      (h₂₄ : IsCobordism S S' (replaceInBall e (blocks ∪ box₂₄) C)),
      homMk _ h₁₂ + homMk _ h₃₄ = homMk _ h₁₃ + homMk _ h₂₄ :=
  have h {P} := isCobordism_replaceInBall (P := P) hC he hball hdiscs
  ⟨h (.inl rfl), h (.inr (.inl rfl)), h (.inr (.inr (.inl rfl))), h (.inr (.inr (.inr rfl))),
    homMk_add_homMk hC he hball hdiscs _ _ _ _⟩

/-- Inside the ball the new surface is the boundary of the solid `W`, and outside the ball it is the
old one. -/
theorem mem_replaceInBall {e : ℂ × ℝ → ℂ × ℝ} (he : Function.Injective e) (W : Set (ℂ × ℝ)) :
    (∀ q ∈ closedBall 0 4, (e q ∈ replaceInBall e W C ↔ q ∈ frontier W)) ∧
      ∀ p ∉ e '' closedBall 0 4, (p ∈ replaceInBall e W C ↔ p ∈ C) := by
  refine ⟨fun q hq => ?_, fun p hp => ?_⟩
  · rw [replaceInBall, mem_union, he.mem_set_image, or_iff_right]
    · exact and_iff_right hq
    · exact fun h => h.2 (mem_image_of_mem e hq)
  · rw [replaceInBall, mem_union, or_iff_left fun h => hp (image_mono inter_subset_left h)]
    exact and_iff_left hp

/-- A point in each of the four blocks. -/
noncomputable def blockPoint : Fin 4 → ℂ × ℝ :=
  ![(0, 2), (0, -2), (⟨-4, 7 / 4⟩, 2), (⟨4, 7 / 4⟩, -2)]

theorem mem_blocks_union {a b c d c' d' : ℝ} {w : ℂ × ℝ} :
    w ∈ blocks ∪ (Icc a b ×ℂ Icc c d) ×ˢ Icc c' d' ↔
      (-1 ≤ w.1.re ∧ w.1.re ≤ 1 ∧ -1 ≤ w.1.im ∧ w.1.im ≤ 1) ∧ (2 ≤ w.2 ∨ w.2 ≤ -2) ∨
        w.1.re ≤ -2 ∨ 2 ≤ w.1.re ∨
          a ≤ w.1.re ∧ w.1.re ≤ b ∧ c ≤ w.1.im ∧ w.1.im ≤ d ∧ c' ≤ w.2 ∧ w.2 ≤ d' := by
  simp only [blocks, mem_union, mem_prod, Complex.mem_reProdIm, mem_Icc, mem_Ici, mem_Iic,
    mem_univ, and_true]
  tauto

theorem pos_iff_of_joinedIn {W : Set (ℂ × ℝ)} {p q : ℂ × ℝ} (h : JoinedIn W p q) {g : ℂ × ℝ → ℝ}
    (hg : Continuous g) (h0 : ∀ w ∈ W, g w ≠ 0) : 0 < g p ↔ 0 < g q := by
  have key : ∀ {p q}, JoinedIn W p q → 0 < g p → 0 < g q := by
    rintro p q ⟨γ, hγ⟩ hp
    by_contra hq
    obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge (hg.comp γ.continuous)
      ⟨1, by simpa using hq⟩ ⟨0, by simpa using hp.le⟩
    exact h0 _ (hγ t) ht
  exact ⟨key h, key h.symm⟩

theorem joinedIn_of_forall {W : Set (ℂ × ℝ)} {p q : ℂ × ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, p + s • (q - p) ∈ W) : JoinedIn W p q := by
  refine JoinedIn.of_segment_subset ?_
  rw [segment_eq_image']
  exact image_subset_iff.2 h

/-- In the picture of `C₁₂` the blocks `1` and `2` are joined, and no others. -/
theorem joinedIn_box₁₂ {i j : Fin 4} (hij : i < j) :
    JoinedIn (blocks ∪ box₁₂) (blockPoint i) (blockPoint j) ↔ i = 0 ∧ j = 1 := by
  constructor
  · intro h
    have h1 := pos_iff_of_joinedIn h (g := fun w => w.1.re + 3 / 2)
      (by fun_prop) fun w hw => by
        rw [box₁₂, mem_blocks_union] at hw
        grind
    have h2 := pos_iff_of_joinedIn h (g := fun w => w.1.re - 3 / 2)
      (by fun_prop) fun w hw => by
        rw [box₁₂, mem_blocks_union] at hw
        grind
    fin_cases i <;> fin_cases j <;> simp [blockPoint] at hij h1 h2 ⊢ <;> grind
  · rintro ⟨rfl, rfl⟩
    refine joinedIn_of_forall fun s hs => ?_
    rw [box₁₂, mem_blocks_union]
    simp [blockPoint]
    grind

/-- In the picture of `C₃₄` the blocks `3` and `4` are joined, and no others. -/
theorem joinedIn_box₃₄ {i j : Fin 4} (hij : i < j) :
    JoinedIn (blocks ∪ box₃₄) (blockPoint i) (blockPoint j) ↔ i = 2 ∧ j = 3 := by
  constructor
  · intro h
    have h1 := pos_iff_of_joinedIn h (g := fun w => max (3 / 2 - w.2) (|w.1.re| - 3 / 2))
      (by fun_prop) fun w hw => by
        rw [box₃₄, mem_blocks_union] at hw
        grind
    have h2 := pos_iff_of_joinedIn h (g := fun w => max (3 / 2 + w.2) (|w.1.re| - 3 / 2))
      (by fun_prop) fun w hw => by
        rw [box₃₄, mem_blocks_union] at hw
        grind
    fin_cases i <;> fin_cases j <;> simp [blockPoint] at hij h1 h2 ⊢ <;> grind
  · rintro ⟨rfl, rfl⟩
    refine joinedIn_of_forall fun s hs => ?_
    rw [box₃₄, mem_blocks_union]
    simp [blockPoint]
    grind

/-- In the picture of `C₁₃` the blocks `1` and `3` are joined, and no others. -/
theorem joinedIn_box₁₃ {i j : Fin 4} (hij : i < j) :
    JoinedIn (blocks ∪ box₁₃) (blockPoint i) (blockPoint j) ↔ i = 0 ∧ j = 2 := by
  constructor
  · intro h
    have h1 := pos_iff_of_joinedIn h (g := fun w => max (3 / 2 + w.2) (|w.1.re| - 3 / 2))
      (by fun_prop) fun w hw => by
        rw [box₁₃, mem_blocks_union] at hw
        grind
    have h2 := pos_iff_of_joinedIn h (g := fun w => w.1.re - 3 / 2)
      (by fun_prop) fun w hw => by
        rw [box₁₃, mem_blocks_union] at hw
        grind
    fin_cases i <;> fin_cases j <;> simp [blockPoint] at hij h1 h2 ⊢ <;> grind
  · rintro ⟨rfl, rfl⟩
    refine joinedIn_of_forall fun s hs => ?_
    rw [box₁₃, mem_blocks_union]
    simp [blockPoint]
    grind

/-- In the picture of `C₂₄` the blocks `2` and `4` are joined, and no others. -/
theorem joinedIn_box₂₄ {i j : Fin 4} (hij : i < j) :
    JoinedIn (blocks ∪ box₂₄) (blockPoint i) (blockPoint j) ↔ i = 1 ∧ j = 3 := by
  constructor
  · intro h
    have h1 := pos_iff_of_joinedIn h (g := fun w => max (3 / 2 - w.2) (|w.1.re| - 3 / 2))
      (by fun_prop) fun w hw => by
        rw [box₂₄, mem_blocks_union] at hw
        grind
    have h2 := pos_iff_of_joinedIn h (g := fun w => w.1.re + 3 / 2)
      (by fun_prop) fun w hw => by
        rw [box₂₄, mem_blocks_union] at hw
        grind
    fin_cases i <;> fin_cases j <;> simp [blockPoint] at hij h1 h2 ⊢ <;> grind
  · rintro ⟨rfl, rfl⟩
    refine joinedIn_of_forall fun s hs => ?_
    rw [box₂₄, mem_blocks_union]
    simp [blockPoint]
    grind

/-- The tubes are the sides of a quadrilateral: opposite ones do not meet. -/
theorem disjoint_boxes : Disjoint box₁₂ box₃₄ ∧ Disjoint box₁₃ box₂₄ := by
  constructor <;> refine disjoint_left.2 fun w h h' => ?_
  · linarith [h.1.2.2, h'.1.2.1]
  · linarith [h.2.1, h'.2.2]

/-! ### The empty cobordism is not zero -/

theorem replaceInBall_ne_empty {e : ℂ × ℝ → ℂ × ℝ} {W : Set (ℂ × ℝ)} (h : (-4, 0) ∈ W)
    (h' : (3 * Complex.I, 0) ∉ W) : replaceInBall e W C ≠ ∅ := by
  intro h0
  have h1 : closedBall (0 : ℂ × ℝ) 4 ∩ frontier W = ∅ :=
    image_eq_empty.1 (union_empty_iff.1 h0).2
  rcases Surface.TorusMeridian.subset_or_disjoint_of_disjoint_frontier
    (convex_closedBall (0 : ℂ × ℝ) 4).isPreconnected (disjoint_iff_inter_eq_empty.2 h1) with h2 | h2
  · exact h' (h2 (by simp [Prod.norm_def]; norm_num))
  · exact disjoint_left.1 h2 (by simp [Prod.norm_def]) h

/-- Modulo two, the local relations hold for the function that is `1` at the empty cobordism and `0`
at all others. -/
theorem lift_emptyFunctor {x : freeOf S ⟶ freeOf S'} (hx : LocalRelation B x) :
    (Free.lift ℤ (emptyFunctor 2 B)).map x = 0 := by
  have hne : ∀ {C C' : Set (ℂ × ℝ)} {M : Type} [TopologicalSpace M] [Nonempty M],
      Nonempty (↥(C \ C') ≃ₜ M) → C ≠ ∅ := fun ⟨f⟩ h => by
    obtain ⟨x, hx⟩ := f.symm (Classical.arbitrary _)
    exact h.subset hx.1
  refine lift_map_eq_zero _ (fun hC _ _ f => ?_) (fun hC hC' _ f => ?_)
    (fun _ _ _ _ h₁₂ h₃₄ h₁₃ h₂₄ => ?_) hx
  · have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
    exact emptyFunctor_map_eq_zero 2 hC (hne f)
  · rw [emptyFunctor_map_eq_zero 2 hC (hne f), two_nsmul]
    exact (Idempotents.Karoubi.hom_ext _ _ (CharTwo.add_self_eq_zero (R := ZMod 2) _)).symm
  · have h {C e} (a b c d c' d' : ℝ) (hb : d < 3) := replaceInBall_ne_empty (C := C) (e := e)
      (W := blocks ∪ (Icc a b ×ℂ Icc c d) ×ˢ Icc c' d') (mem_blocks_union.2 (by norm_num))
      (mem_blocks_union.not.2 (by norm_num; grind))
    rw [emptyFunctor_map_eq_zero 2 h₁₂ (h _ _ _ _ _ _ (by norm_num)),
      emptyFunctor_map_eq_zero 2 h₃₄ (h _ _ _ _ _ _ (by norm_num)),
      emptyFunctor_map_eq_zero 2 h₁₃ (h _ _ _ _ _ _ (by norm_num)),
      emptyFunctor_map_eq_zero 2 h₂₄ (h _ _ _ _ _ _ (by norm_num))]

/-- Only even multiples of the empty cobordism can be zero. -/
theorem even_of_zsmul_eq_zero {E : DiskCob3 ∅} (hE : E.curve = ∅) {n : ℤ}
    (h : n • 𝟙 ((proj ∅).obj E) = 0) : Even n := by
  classical
  have h1 := congrArg (lift (emptyFunctor 2 ∅) lift_emptyFunctor).map h
  rw [Functor.map_zsmul, CategoryTheory.Functor.map_id, Functor.map_zero] at h1
  have h2 := congrArg (Idempotents.Karoubi.inclusionHom _ _) h1
  rw [map_zsmul, map_zero] at h2
  have h3 : n • emptyCoeff 2 (𝟙 E) = 0 := h2
  rw [id_eq_homMk, emptyCoeff_homMk, hE, if_pos (show EmbeddedCob3.curtain ∅ = ∅ from empty_prod),
    zsmul_one] at h3
  exact even_iff_two_dvd.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd n 2).1 h3)

/-- **The local relations do not collapse the category**: no multiple of a smoothing without
boundary points is zero. -/
theorem zsmul_id_eq_zero_iff (S : DiskCob3 (circlePoints 0)) {n : ℤ} :
    n • 𝟙 ((proj _).obj S) = 0 ↔ n = 0 := by
  refine ⟨fun h => (Cob3l.zsmul_id_eq_zero_iff S.type n).1 ?_, fun h => by rw [h, zero_smul]⟩
  have h1 := congrArg (forget 0).map h
  rw [Functor.map_zsmul, CategoryTheory.Functor.map_id, Functor.map_zero] at h1
  exact h1

end BarNatan.DiskCob3l
