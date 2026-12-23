/-
Lemmas only: functions of links in three-space and in a ring.
-/
import Canon.Lemmas.BareCurves.Brane.DiscPoint
import Canon.Lemmas.BareCurves.Tube.Product

/-!
# Functions of links in the zero section and in the shifted conormal

The thickened surface of the zero section and the shifted conormal of a knot has a part over a disc,
which is three-space, and a part over a ring.

## Main definition

* `BareCurves.phaseInclude`: three-space as the thickened disc, and the thickened ring.

## Main result

* `BareCurves.exists_isSkeinValue_phaseRegion`: products of functions of links in space and of links
  in the ring.
-/

open Homfly hiding thickening
open Set SkeinCount
open scoped ContDiff Manifold

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Three-space as the thickened disc, and the thickened ring. -/
def phaseInclude (k : Fin 2) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  if k = 0 then discInverse p else p

/-! ### Orientations -/

/-- The factor of the map of the plane onto the disc, at points of square length `s`. -/
private def shrink (s : ℝ) : ℝ :=
  (2 * √(1 + s))⁻¹

private theorem hasDerivAt_shrink {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt shrink (-(4 * (1 + s) * √(1 + s))⁻¹) s := by
  have h1 : 0 < 1 + s := by linarith
  have h2 := Real.sqrt_pos.2 h1
  have h3 : HasDerivAt (fun s : ℝ => 2 * √(1 + s)) (2 * (1 / (2 * √(1 + s)))) s :=
    (((hasDerivAt_id s).const_add 1).sqrt h1.ne').const_mul 2
  refine (h3.inv (by positivity)).congr_deriv ?_
  have h4 := Real.sq_sqrt h1.le
  field_simp
  rw [h4]
  ring

/-- The differential of the map of three-space onto the thickened disc. -/
private theorem fderiv_discInverse (p v : R3) : fderiv ℝ discInverse p v =
    let c := -(4 * (1 + (p 0 ^ 2 + p 1 ^ 2)) * √(1 + (p 0 ^ 2 + p 1 ^ 2)))⁻¹
    !₂[c * (2 * p 0 * v 0 + 2 * p 1 * v 1) * p 0 + shrink (p 0 ^ 2 + p 1 ^ 2) * v 0,
      c * (2 * p 0 * v 0 + 2 * p 1 * v 1) * p 1 + shrink (p 0 ^ 2 + p 1 ^ 2) * v 1, v 2] := by
  have h0 := (contDiff_discInverse.differentiable (by simp) p).hasFDerivAt
  let q (i : Fin 3) : R3 →L[ℝ] ℝ := EuclideanSpace.proj i
  have hq (i : Fin 3) : HasFDerivAt (fun p : R3 => p i) (q i) p := (q i).hasFDerivAt
  have h2 : HasFDerivAt (fun p : R3 => shrink (p 0 ^ 2 + p 1 ^ 2)) _ p :=
    (hasDerivAt_shrink (by positivity)).comp_hasFDerivAt p (((hq 0).pow 2).add ((hq 1).pow 2))
  have h3 (i : Fin 3) : HasFDerivAt (fun p : R3 => discInverse p i) _ p :=
    (q i).hasFDerivAt.comp p h0
  have h4 (i : Fin 3) (hi : i ≠ 2) (p : R3) :
      discInverse p i = shrink (p 0 ^ 2 + p 1 ^ 2) * p i := by
    fin_cases i <;> simp [discInverse, shrink, div_eq_inv_mul, add_assoc] at hi ⊢
  ext i
  fin_cases i
  · have h5 := (h3 0).unique
      ((h2.mul (hq 0)).congr_of_eventuallyEq (.of_forall (h4 0 (by decide))))
    refine (DFunLike.congr_fun h5 v).trans ?_
    simp [q]
    ring
  · have h5 := (h3 1).unique
      ((h2.mul (hq 1)).congr_of_eventuallyEq (.of_forall (h4 1 (by decide))))
    refine (DFunLike.congr_fun h5 v).trans ?_
    simp [q]
    ring
  · exact DFunLike.congr_fun ((h3 2).unique (hq 2)) v

private theorem preservesAt_discInverse (p : R3) :
    (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      discInverse p := by
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, Module.Basis.det_apply,
    Matrix.det_fin_three]
  have hs : 0 ≤ p 0 ^ 2 + p 1 ^ 2 := by positivity
  have h1 : 0 < √(1 + (p 0 ^ 2 + p 1 ^ 2)) := Real.sqrt_pos.2 (by positivity)
  suffices 0 < shrink (p 0 ^ 2 + p 1 ^ 2) * (shrink (p 0 ^ 2 + p 1 ^ 2) + 2 * (p 0 ^ 2 + p 1 ^ 2) *
      -(4 * (1 + (p 0 ^ 2 + p 1 ^ 2)) * √(1 + (p 0 ^ 2 + p 1 ^ 2)))⁻¹) by
    refine this.trans_eq ?_
    simp [Module.Basis.toMatrix_apply, fderiv_discInverse]
    ring
  generalize p 0 ^ 2 + p 1 ^ 2 = s at *
  have h2 : shrink s + 2 * s * -(4 * (1 + s) * √(1 + s))⁻¹ = (2 * (1 + s) * √(1 + s))⁻¹ := by
    rw [shrink]
    field_simp
    ring
  rw [h2, shrink]
  positivity

/-! ### The two parts -/

private theorem isOpen_disc : IsOpen {w : ℂ | ‖w‖ < 1 / 2} :=
  isOpen_lt continuous_norm continuous_const

private theorem isOpen_ring : IsOpen {w : ℂ | ‖w‖ ∈ Ioo 1 2} :=
  isOpen_Ioo.preimage continuous_norm

/-- Three-space is embedded onto the thickened disc. -/
theorem isEmbeddingFamily_discInverse :
    IsEmbeddingFamily (fun _ : Fin 1 => univ) {w | ‖w‖ < 1 / 2} fun _ => discInverse :=
  ⟨fun _ => contDiff_discInverse.contDiffOn, fun _ p _ => preservesAt_discInverse p,
    fun _ _ p _ q _ h => ⟨Subsingleton.elim _ _, by
      rw [← discPoint_discInverse p, h, discPoint_discInverse]⟩,
    fun _ p _ => isOpen_disc.interior_eq.ge (norm_shadow_discInverse_lt p)⟩

/-- The thickened disc is embedded in three-space. -/
theorem isEmbeddingFamily_discPoint :
    IsEmbeddingFamily (fun _ : Fin 1 => {w | ‖w‖ < 1 / 2}) univ fun _ => discPoint := by
  have h0 (p : R3) (hp : shadow p ∈ interior {w : ℂ | ‖w‖ < 1 / 2}) : ‖shadow p‖ < 1 / 2 :=
    isOpen_disc.interior_eq.le hp
  refine ⟨fun _ p hp => (contDiffAt_discPoint (h0 p hp)).contDiffWithinAt, fun _ p hp => ?_,
    fun _ _ p hp q hq h => ⟨Subsingleton.elim _ _, by
      rw [← discInverse_discPoint (h0 p hp), h, discInverse_discPoint (h0 q hq)]⟩,
    fun _ p _ => by simp [Homfly.thickening]⟩
  have h := (preservesAt_discInverse (discPoint p)).of_comp_right (ψ := discPoint)
    (o'' := Manifold.Orientation.euclidean 3)
    ((funext discPoint_discInverse : discPoint ∘ discInverse = id) ▸
      Manifold.Orientation.preservesAt_id _ _)
  rw [discInverse_discPoint (h0 p hp)] at h
  exact h ((contDiffAt_discPoint (h0 p hp)).contMDiffAt.mdifferentiableAt (by simp))
    (contDiff_discInverse.contMDiff.mdifferentiableAt (by simp))

/-- Space over a surface is embedded in the space over a larger surface. -/
private theorem isEmbeddingFamily_id {F F' : Set ℂ} (h : interior F ⊆ interior F') :
    IsEmbeddingFamily (fun _ : Fin 1 => F) F' fun _ => id :=
  ⟨fun _ => contDiffOn_id, fun _ p _ => Manifold.Orientation.preservesAt_id _ p,
    fun _ _ _ _ _ _ h => ⟨Subsingleton.elim _ _, h⟩, fun _ _ hp => h hp⟩

/-- Framed points are moved by a composition in two steps. -/
private theorem pushPoints_comp {g h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hg : DifferentiableAt ℝ g (h q.1)) (hh : DifferentiableAt ℝ h q.1) :
    pushPoints (g ∘ h) q = pushPoints g (pushPoints h q) := by
  simp [pushPoints, _root_.fderiv_comp q.1 hg hh]

/-- Pushing points by the identity changes nothing. -/
private theorem pushPoints_id :
    pushPoints (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) = id := by
  funext q
  simp [pushPoints]

/-- Space and the ring, as the thickened disc and the thickened ring. -/
theorem isEmbeddingFamily_phaseInclude :
    IsEmbeddingFamily ![univ, Annulus.region] phaseRegion phaseInclude := by
  have hF : interior phaseRegion = phaseRegion := (isOpen_disc.union isOpen_ring).interior_eq
  have hd (p : R3) (q : R3) (hq : shadow q ∈ interior Annulus.region) : discInverse p ≠ q := by
    rintro rfl
    have h := (Annulus.mem_interior_region.1 hq).1
    linarith [norm_shadow_discInverse_lt p]
  refine ⟨fun i => ?_, fun i p hp => ?_, fun i j p hp q hq h => ?_, fun i p hp => ?_⟩
  · fin_cases i
    exacts [isEmbeddingFamily_discInverse.contDiffOn 0, contDiffOn_id]
  · fin_cases i
    exacts [preservesAt_discInverse p, Manifold.Orientation.preservesAt_id _ p]
  · fin_cases i <;> fin_cases j
    · exact ⟨rfl, (isEmbeddingFamily_discInverse.eq_imp 0 0 p hp q hq h).2⟩
    · exact (hd p q hq h).elim
    · exact (hd q p hp h.symm).elim
    · exact ⟨rfl, h⟩
  · fin_cases i
    · exact hF.ge (.inl (norm_shadow_discInverse_lt p))
    · exact hF.ge (.inr (Annulus.mem_interior_region.1 hp))

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- **Products of functions of links** in space and of links in the ring. -/
theorem exists_isSkeinValue_phaseRegion {a : Fin 2 → Rˣ} {z : R} {P : ClosedLink (univ : Set ℂ) → R}
    {Q : ClosedLink Annulus.region → V} (hP : IsSkeinValue (fun _ => ()) (fun _ => a 0) z P)
    (hQ : IsSkeinValue (fun _ => ()) (fun _ => a 1) z Q) :
    ∃ Φ : ClosedLink phaseRegion → V, IsSkeinValue phasePart a z Φ ∧
      ∀ D₀ D₁ (L : ClosedLink phaseRegion),
        L.1.points = (pushUnion phaseInclude ![D₀.1, D₁.1]).points → Φ L = P D₀ • Q D₁ := by
  have hφ := isEmbeddingFamily_discInverse
  have hψ := isEmbeddingFamily_discPoint
  have hr : interior Annulus.region = {w : ℂ | ‖w‖ ∈ Ioo 1 2} :=
    Set.ext fun w => Annulus.mem_interior_region
  have hι := isEmbeddingFamily_id (hr.le.trans isOpen_ring.interior_eq.ge)
  have hι' := isEmbeddingFamily_id (isOpen_ring.interior_eq.le.trans hr.ge)
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_isSkeinValue_prod isOpen_disc isOpen_ring
    (disjoint_left.2 fun w (h : ‖w‖ < 1 / 2) h' => by linarith [h'.1]) (hP.push hψ) (hQ.push hι')
  have ha : ∀ φ, IsChartIn (Homfly.thickening phaseRegion) φ →
      ∀ _ : Decidable (shadow (φ 0) ∈ {w : ℂ | ‖w‖ < 1 / 2}),
        Sum.elim (fun _ : Unit => a 0) (fun _ : Unit => a 1)
          (if shadow (φ 0) ∈ {w : ℂ | ‖w‖ < 1 / 2} then Sum.inl () else Sum.inr ()) =
            a (phasePart (φ 0)) := by
    intro φ hφ _
    have h1 := interior_subset (hφ.2 (mem_image_of_mem _ Skein.zero_mem_standardBall))
    split_ifs with h2
    · rw [phasePart, if_pos (lt_trans h2 (by norm_num))]
      rfl
    · rw [phasePart, if_neg (by linarith [(h1.resolve_left h2).1])]
      rfl
  refine ⟨Φ, ⟨⟨hΦ.isotopic, fun φ T T' hφ => ha φ hφ _ ▸ hΦ.curl φ T T' hφ⟩, hΦ.crossing,
    fun φ T T' hφ => ha φ hφ _ ▸ hΦ.circle φ T T' hφ⟩, fun D₀ D₁ L hL => ?_⟩
  have h1 : (hφ.push fun _ => D₀).1.points = pushPoints discInverse '' D₀.1.points :=
    (hφ.points_pushUnion fun _ => D₀.2).trans (iUnion_const _)
  have h2 : (hι.push fun _ => D₁).1.points = D₁.1.points := by
    rw [← image_id D₁.1.points, ← pushPoints_id]
    exact (hι.points_pushUnion fun _ => D₁.2).trans (iUnion_const _)
  have h3 : (hι'.push fun _ => hι.push fun _ => D₁).1.points = D₁.1.points := by
    rw [← h2, ← image_id (hι.push fun _ => D₁).1.points, ← pushPoints_id]
    exact (hι'.points_pushUnion fun _ => (hι.push fun _ => D₁).2).trans (iUnion_const _)
  have h4 : (hψ.push fun _ => hφ.push fun _ => D₀).1.points = D₀.1.points := by
    refine ((hψ.points_pushUnion fun _ => (hφ.push fun _ => D₀).2).trans (iUnion_const _)).trans ?_
    rw [h1, ← image_comp]
    refine (image_congr fun q _ => ?_).trans (image_id _)
    exact (pushPoints_comp ((contDiffAt_discPoint (norm_shadow_discInverse_lt _)).differentiableAt
      (by simp)) (contDiff_discInverse.differentiable (by simp) _)).symm.trans
        (congrFun ((congrArg _ (funext discPoint_discInverse)).trans pushPoints_id) q)
  have eP : ∀ {D D' : ClosedLink (univ : Set ℂ)}, D.1.points = D'.1.points → P D = P D' :=
    fun h => hP.isotopic _ _ (AnnulusLoop.isotopic_of_points_eq _ _ h)
  have eQ : ∀ {D D' : ClosedLink Annulus.region}, D.1.points = D'.1.points → Q D = Q D' :=
    fun h => hQ.isotopic _ _ (AnnulusLoop.isotopic_of_points_eq _ _ h)
  rw [hΦ' (hφ.push fun _ => D₀) (hι.push fun _ => D₁) L, eP h4, eQ h3]
  have h8 : (pushUnion phaseInclude ![D₀.1, D₁.1]).points =
      ⋃ i, pushPoints (phaseInclude i) '' (![D₀.1, D₁.1] i).points :=
    isEmbeddingFamily_phaseInclude.points_pushUnion fun i => by fin_cases i; exacts [D₀.2, D₁.2]
  rw [hL, h8, h1, h2, ← image_id D₁.1.points, ← pushPoints_id]
  ext q
  simp only [mem_iUnion, mem_union, Fin.exists_fin_two]
  rfl

end BareCurves
