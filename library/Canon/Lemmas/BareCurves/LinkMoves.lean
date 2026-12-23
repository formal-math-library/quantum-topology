/-
Lemmas only: a framed link is moved inside a cube.
-/
import Canon.Lemmas.BareCurves.SkeinValue
import Canon.Lemmas.Homfly.Annulus.CrossingTriple
import Canon.Lemmas.SkeinStructure.AnnulusBridge.Circle

/-!
# Moving a framed link inside a cube

A family of maps of a cube that is injective on a link, and the identity near the boundary of the
cube, moves the link. Its value does not change.

## Main results

* `BareCurves.exists_isCurvesIn`: a link over `F` is given by framed closed curves.
* `BareCurves.IsSkeinValue.exists_move`: the link is moved.
-/

open Function Homfly Set Skein SkeinStructure.BandBridge Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {F : Set ℂ} {ι R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {part : R3 → ι} {a : ι → Rˣ} {z : R} {Φ : ClosedLink F → V} {J φ : R3 → R3}

/-- A link over `F` has the framed points of disjoint framed closed curves. -/
theorem exists_isCurvesIn (T : ClosedLink F) : ∃ (n : ℕ) (γ f : Fin n → ℝ → R3),
    IsCurvesIn F γ f ∧ T.1.points = ⋃ j, framedPointsOn (γ j) (f j) univ := by
  refine ⟨T.1.2.1, fun j => (T.1.2.2.2 j).1, fun j => (T.1.2.2.2 j).2,
    ⟨T.2.isFramed, fun j t => T.2.2.2.2.2.2.2.1 j t⟩, ?_⟩
  have : IsEmpty (Fin T.1.1) := by
    rw [IsEmbeddingFamily.arcs_eq_zero T.2]
    infer_instance
  simp [FramedCurves.points]

/-- A value with the relation of a curl depends on the class of a link only. -/
theorem IsFramingValue.eq_of_mk (hΦ : IsFramingValue part a Φ) {T T' : ClosedLink F}
    (h : Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle F ∅ ∅)) T = Quot.mk _ T') : Φ T = Φ T' :=
  congrArg (Quot.lift Φ hΦ.isotopic) h

/-- The map of space that moves the points of a cube by `g`. -/
def cubeMove (J φ : R3 → R3) (g : R3 → R3) (p : R3) : R3 :=
  p + (φ (g (J p)) - φ (J p))

theorem contDiff_cubeMove (hC : IsCubeChart J φ) {G : ℝ → R3 → R3}
    (hG : ContDiff ℝ ∞ fun q : ℝ × R3 => G q.1 q.2) :
    ContDiff ℝ ∞ fun q : ℝ × R3 => cubeMove J φ (G q.1) q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × R3 => J q.2 := hC.contDiff_inv.comp contDiff_snd
  exact contDiff_snd.add ((hC.contDiff.comp (hG.comp (contDiff_fst.prodMk h1))).sub
    (hC.contDiff.comp h1))

/-- In the cube the framed points are moved as in its coordinates. -/
theorem pushPoints_cubeMove (hC : IsCubeChart J φ) {g : R3 → R3} (hg : Differentiable ℝ g)
    {q : R3 × R3 × R3} (hq : q.1 ∈ standardBall) :
    pushPoints (cubeMove J φ g) (pushPoints φ q) = pushPoints φ (pushPoints g q) := by
  have hφ : Differentiable ℝ φ := hC.contDiff.differentiable (by simp)
  have hJ : Differentiable ℝ J := hC.contDiff_inv.differentiable (by simp)
  have hd : ∀ v, fderiv ℝ (cubeMove J φ g) (φ q.1) v = v +
      (fderiv ℝ φ (g (J (φ q.1))) (fderiv ℝ g (J (φ q.1)) (fderiv ℝ J (φ q.1) v)) -
        fderiv ℝ φ (J (φ q.1)) (fderiv ℝ J (φ q.1) v)) := fun v => by
    have h := (hasFDerivAt_id (φ q.1)).add
      (((hφ _).hasFDerivAt.comp (φ q.1) ((hg _).hasFDerivAt.comp (φ q.1) (hJ _).hasFDerivAt)).sub
        ((hφ _).hasFDerivAt.comp (φ q.1) (hJ (φ q.1)).hasFDerivAt))
    have h' : fderiv ℝ (cubeMove J φ g) (φ q.1) = _ := HasFDerivAt.fderiv h
    rw [h']
    rfl
  simp only [pushPoints, hd, hC.left_inv _ hq, hC.fderiv_left_inv _ hq, add_sub_cancel]
  simp [cubeMove, hC.left_inv _ hq]

/-- Outside the cube the framed points stay. -/
theorem pushPoints_cubeMove_of_notMem (hC : IsCubeChart J φ) {g : R3 → R3}
    (hg : ∀ x k, 5 / 2 ≤ |x k| → g x = x) {q : R3 × R3 × R3} (hq : q.1 ∉ φ '' standardBall) :
    pushPoints (cubeMove J φ g) q = q := by
  have h : cubeMove J φ g =ᶠ[𝓝 q.1] id := by
    filter_upwards [hC.isClosed_cube.isOpen_compl.mem_nhds hq] with p hp
    obtain ⟨k, hk⟩ : ∃ k, 3 < |J p k| := by
      by_contra h
      push Not at h
      exact hp ((hC.mem_iff p).1 h)
    simp [cubeMove, hg (J p) k (by linarith)]
  rw [pushPoints, h.fderiv_eq, h.eq_of_nhds]
  simp

/-- **A link is moved in a cube** by a family of maps that is injective on it. -/
theorem IsSkeinValue.exists_move (hΦ : IsSkeinValue part a z Φ) (hφ : IsChartIn (thickening F) φ)
    {T : ClosedLink F} {P : Set (R3 × R3 × R3)} (hT : ShowsPicture φ P T) {G : ℝ → R3 → R3}
    (hG : ContDiff ℝ ∞ fun q : ℝ × R3 => G q.1 q.2) (hG0 : ∀ x, G 0 x = x)
    (hG2 : ∀ u x k, 5 / 2 ≤ |x k| → G u x = x)
    (hin : ∀ u ∈ Icc (0 : ℝ) 1, ∀ q ∈ P, q.1 ∈ standardBall → G u q.1 ∈ standardBall)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ q ∈ P, ∀ q' ∈ P, q.1 ∈ standardBall → q'.1 ∈ standardBall →
      G u q.1 = G u q'.1 → q.1 = q'.1)
    (hind : ∀ u ∈ Icc (0 : ℝ) 1, ∀ q ∈ P, q.1 ∈ standardBall →
      LinearIndependent ℝ ![fderiv ℝ (G u) q.1 q.2.1, fderiv ℝ (G u) q.1 q.2.2]) :
    ∃ T' : ClosedLink F, Φ T' = Φ T ∧
      ShowsPicture φ (pushPoints (G 1) '' (P ∩ Prod.fst ⁻¹' standardBall)) T' ∧
      AgreeOff φ T T' := by
  obtain ⟨J, hC⟩ := exists_isCubeChart hφ.1
  obtain ⟨n, γ, f, hγ, hpts⟩ := exists_isCurvesIn T
  have hGu : ∀ u, Differentiable ℝ (G u) := fun u => by
    have h : ContDiff ℝ ∞ fun x => G u x := hG.comp (contDiff_const.prodMk contDiff_id)
    exact h.differentiable (by simp)
  have hmem : ∀ i t, (γ i t, deriv (γ i) t, f i t) ∈ T.1.points := fun i t =>
    hpts ▸ mem_iUnion.2 ⟨i, t, mem_univ _, 1, 1, 0, one_pos, one_pos, by simp⟩
  -- a framed point lies outside the cube or comes from the picture
  have hcase : ∀ q ∈ T.1.points, q.1 ∉ φ '' standardBall ∨
      ∃ q' ∈ P, q'.1 ∈ standardBall ∧ q = pushPoints φ q' := fun q hq => by
    by_cases h : q.1 ∈ φ '' standardBall
    · have h' : q ∈ T.1.points ∩ Prod.fst ⁻¹' (φ '' standardBall) := ⟨hq, h⟩
      rw [show T.1.points ∩ _ = _ from hT] at h'
      obtain ⟨q', ⟨h1, h2⟩, rfl⟩ := h'
      exact Or.inr ⟨q', h1, h2, rfl⟩
    · exact Or.inl h
  have hH := contDiff_cubeMove hC hG
  let H : ℝ → R3 → R3 := fun u => cubeMove J φ (G u)
  have hHd : ∀ u, Differentiable ℝ (H u) := fun u => by
    have h : ContDiff ℝ ∞ fun x => H u x := hH.comp (contDiff_const.prodMk contDiff_id)
    exact h.differentiable (by simp)
  have hHφ : ∀ u, ∀ x ∈ standardBall, H u (φ x) = φ (G u x) := fun u x hx => by
    simp [H, cubeMove, hC.left_inv _ hx]
  have hHo : ∀ u, ∀ x ∉ φ '' standardBall, H u x = x := fun u x hx =>
    congrArg Prod.fst (pushPoints_cubeMove_of_notMem hC (hG2 u) (q := (x, 0, 0)) hx)
  have hfam : ∀ u ∈ Icc (0 : ℝ) 1, IsCurvesIn F (fun i => H u ∘ γ i)
      fun i t => fderiv ℝ (H u) (γ i t) (f i t) := by
    intro u hu
    have hd : ∀ i t, deriv (H u ∘ γ i) t = fderiv ℝ (H u) (γ i t) (deriv (γ i) t) := fun i t =>
      ((hHd u _).hasFDerivAt.comp_hasDerivAt t
        ((hγ.1.contDiff i).differentiable (by simp) t).hasDerivAt).deriv
    have hHs : ContDiff ℝ ∞ (H u) := hH.comp (contDiff_const.prodMk contDiff_id)
    refine ⟨⟨fun i => hHs.comp (hγ.1.contDiff i), fun i =>
      ((hHs.fderiv_right (by simp)).comp (hγ.1.contDiff i)).clm_apply (hγ.1.contDiff_field i),
      fun i t => by simp [hγ.1.periodic i t], fun i t => by
        simp [hγ.1.periodic i t, hγ.1.periodic_field i t], fun i j s t e => ?_, fun i t => ?_⟩,
      fun i t => ?_⟩
    · refine hγ.1.inj i j s t ?_
      simp only [comp_apply] at e
      rcases hcase _ (hmem i s) with h | ⟨q, hq, hqb, hqe⟩ <;>
        rcases hcase _ (hmem j t) with h' | ⟨q', hq', hqb', hqe'⟩
      · rwa [hHo u _ h, hHo u _ h'] at e
      · have e1 : γ j t = φ q'.1 := congrArg Prod.fst hqe'
        rw [hHo u _ h, e1, hHφ u _ hqb'] at e
        exact absurd (e ▸ mem_image_of_mem φ (hin u hu q' hq' hqb')) h
      · have e1 : γ i s = φ q.1 := congrArg Prod.fst hqe
        rw [hHo u _ h', e1, hHφ u _ hqb] at e
        exact absurd (e ▸ mem_image_of_mem φ (hin u hu q hq hqb)) h'
      · have e1 : γ i s = φ q.1 := congrArg Prod.fst hqe
        have e2 : γ j t = φ q'.1 := congrArg Prod.fst hqe'
        rw [e1, e2, hHφ u _ hqb, hHφ u _ hqb'] at e
        rw [e1, e2, hinj u hu q hq q' hq' hqb hqb'
          (hC.injOn (hin u hu q hq hqb) (hin u hu q' hq' hqb') e)]
    · rw [hd]
      rcases hcase _ (hmem i t) with h | ⟨q, hq, hqb, hqe⟩
      · have h1 := pushPoints_cubeMove_of_notMem hC (hG2 u) h
        simp only [pushPoints, Prod.mk.injEq] at h1
        rw [show fderiv ℝ (H u) (γ i t) (deriv (γ i) t) = _ from h1.2.1,
          show fderiv ℝ (H u) (γ i t) (f i t) = _ from h1.2.2]
        exact hγ.1.indep i t
      · have h1 := pushPoints_cubeMove hC (hGu u) hqb
        rw [← hqe] at h1
        simp only [pushPoints, Prod.mk.injEq] at h1
        rw [show fderiv ℝ (H u) (γ i t) (deriv (γ i) t) = _ from h1.2.1,
          show fderiv ℝ (H u) (γ i t) (f i t) = _ from h1.2.2, LinearIndependent.pair_iff]
        intro x y e
        refine LinearIndependent.pair_iff.1 (hind u hu q hq hqb) x y
          (eq_zero_of_fderiv_eq_zero hC (hin u hu q hq hqb) ?_)
        rw [map_add, map_smul, map_smul]
        exact e
    · show H u (γ i t) ∈ thickening F
      rcases hcase _ (hmem i t) with h | ⟨q, hq, hqb, hqe⟩
      · rw [hHo u _ h]
        exact hγ.2 i t
      · rw [show γ i t = φ q.1 from congrArg Prod.fst hqe, hHφ u _ hqb]
        exact hφ.2 (mem_image_of_mem φ (hin u hu q hq hqb))
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hpts' : ∀ u (hu : u ∈ Icc (0 : ℝ) 1),
      (closedCurves (fun i => H u ∘ γ i) fun i t => fderiv ℝ (H u) (γ i t) (f i t)).points =
        pushPoints (H u) '' T.1.points := fun u hu => by
    rw [points_closedCurves, hpts, image_iUnion]
    exact iUnion_congr fun i => (AnnulusLoop.image_pushPoints_framedPointsOn
      ((hγ.1.contDiff i).differentiable (by simp)) fun t _ => hHd u _).symm
  have hH0 : H 0 = id := funext fun x => by simp [H, cubeMove, hG0]
  -- the framed points of the moved link
  have hmove : ∀ q ∈ T.1.points, (q.1 ∉ φ '' standardBall ∧ pushPoints (H 1) q = q) ∨
      ∃ q' ∈ P, q'.1 ∈ standardBall ∧ q = pushPoints φ q' ∧
        pushPoints (H 1) q = pushPoints φ (pushPoints (G 1) q') := fun q hq => by
    rcases hcase q hq with h | ⟨q', hq', hqb, rfl⟩
    · exact Or.inl ⟨h, pushPoints_cubeMove_of_notMem hC (hG2 1) h⟩
    · exact Or.inr ⟨q', hq', hqb, rfl, pushPoints_cubeMove hC (hGu 1) hqb⟩
  refine ⟨⟨_, (hfam 1 h1).isSurfaceTangle⟩, ?_, ?_, ?_⟩
  · refine (hΦ.eq_of_mk (curveClass_eq_of_family (hfam 0 h0) (hfam 1 h1) (fun u i => H u ∘ γ i)
      (fun u i t => fderiv ℝ (H u) (γ i t) (f i t)) (fun i => ?_) (fun i => ?_) hfam
      rfl rfl rfl rfl)).symm.trans
      (hΦ.eq_of_mk (IsSurfaceTangle.mk_eq_of_points_eq _ _ ((hpts' 0 h0).trans (by simp [hH0]))))
    · exact hH.comp (contDiff_fst.prodMk ((hγ.1.contDiff i).comp contDiff_snd))
    · refine ContDiff.clm_apply (ContDiff.fderiv (f := fun p : ℝ × ℝ => H p.1)
        (g := fun p => γ i p.2) (m := ∞) ?_ ((hγ.1.contDiff i).comp contDiff_snd) le_rfl)
        ((hγ.1.contDiff_field i).comp contDiff_snd)
      exact hH.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  · rw [ShowsPicture, hpts' 1 h1]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨q, hq, rfl⟩, hqb⟩
      rcases hmove q hq with ⟨h, h'⟩ | ⟨q', hq', hb, -, h'⟩
      · rw [h'] at hqb
        exact absurd hqb h
      · rw [h']
        exact ⟨_, ⟨⟨q', ⟨hq', hb⟩, rfl⟩, hin 1 h1 q' hq' hb⟩, rfl⟩
    · rintro _ ⟨_, ⟨⟨q', ⟨hq', hb⟩, rfl⟩, hb'⟩, rfl⟩
      have hq : pushPoints φ q' ∈ T.1.points := by
        have : pushPoints φ q' ∈ T.1.points ∩ Prod.fst ⁻¹' (φ '' standardBall) := by
          rw [show T.1.points ∩ _ = _ from hT]
          exact ⟨q', ⟨hq', hb⟩, rfl⟩
        exact this.1
      exact ⟨⟨_, hq, pushPoints_cubeMove hC (hGu 1) hb⟩, mem_image_of_mem φ hb'⟩
  · rw [AgreeOff, hpts' 1 h1]
    refine Subset.antisymm ?_ ?_
    · rintro q ⟨hq, hqb⟩
      exact ⟨⟨q, hq, pushPoints_cubeMove_of_notMem hC (hG2 1) hqb⟩, hqb⟩
    · rintro _ ⟨⟨q, hq, rfl⟩, hqb⟩
      rcases hmove q hq with ⟨h, h'⟩ | ⟨q', hq', hb, -, h'⟩
      · rw [h']
        exact ⟨hq, h⟩
      · refine absurd ?_ hqb
        rw [h']
        exact mem_image_of_mem φ (hin 1 h1 q' hq' hb)

end BareCurves
