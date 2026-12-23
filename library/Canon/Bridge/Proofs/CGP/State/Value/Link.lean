/-
A surgery gluing moved into the cube together with a compact piece of the exterior.
-/
import Canon.Bridge.Proofs.CGP.State.Value.Moves
import Canon.Bridge.Proofs.CGP.State.Value.TubeRadius
import Canon.Bridge.Proofs.CGP.Torsion.ValueGluing
import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Casson.GenericPresentation
import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Existence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingPostcomp
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PresentationUnique

/-!
# Surgery gluings placed in the cube

A surgery gluing is carried by an isotopy of space to one along straight tubes around a scaled
translate of the link in the cube. The isotopy takes a given compact set into the cube and sets
given squares off the link upright.

## Main results

* `CGP.exists_placed_gluing`
-/

noncomputable section

open Set Function Metric Filter
open scoped Manifold ContDiff Topology

namespace CGP

open Canon RibbonGraphB RibbonGraphB.Exists
open Canon.SolidTorus (coverManifoldOrientation)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private theorem injective_fderiv_comp_isotopy (φ : AmbientIsotopy) {f : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hf : ContDiff ℝ ∞ f) {q : ℝ × ℝ} (h : Injective (fderiv ℝ f q)) :
    Injective (fderiv ℝ (fun z => Knot.coords3 (φ.toFun 1 (Skein.ofCoords3 (f z)))) q) := by
  have hd : HasFDerivAt (fun z => Knot.coords3 (φ.toFun 1 (Skein.ofCoords3 (f z))))
      (Knot.coords3.comp ((fderiv ℝ (φ.toFun 1) (Skein.ofCoords3 (f q))).comp
        (Skein.ofCoords3.comp (fderiv ℝ f q)))) q :=
    Knot.coords3.hasFDerivAt.comp q (((φ.smooth_at 1).differentiable (by simp) _).hasFDerivAt.comp q
      (Skein.ofCoords3.hasFDerivAt.comp q (hf.differentiable (by simp) q).hasFDerivAt))
  rw [hd.fderiv]
  have hA : Injective (fderiv ℝ (φ.toFun 1) (Skein.ofCoords3 (f q))) := by
    have hne : LinearMap.det (fderiv ℝ (φ.toFun 1) (Skein.ofCoords3 (f q))).toLinearMap ≠ 0 :=
      (φ.det_fderiv_pos 1 _).ne'
    exact (LinearMap.equivOfDetNeZero _ hne).injective
  exact Knot.coords3_injective.comp (hA.comp (injective_ofCoords3.comp h))

private theorem exists_pos_of_disjoint {L : SpatialFramedLink} {C : Set E3} (hC : IsCompact C)
    (hd : Disjoint C L.toLink.image) :
    ∃ η : ℝ, 0 < η ∧ ∀ i t, ∀ x : ℝ, |x| ≤ η →
      L.curve i t + x • L.framing i t ∉ C ∧
        L.curve i t + x • L.framing i t ∈ cthickening 1 L.toLink.image := by
  obtain ⟨η, hη, hη'⟩ := hd.exists_cthickenings hC L.toLink.isCompact_image.isClosed
  have hb : ∀ i, ∃ W, ∀ t, ‖L.framing i t‖ ≤ W := fun i =>
    ⟨_, fun t => ((L.isFraming i).periodic.compact_of_continuous one_ne_zero
      (L.isFraming i).smooth.continuous).isBounded.exists_norm_le.choose_spec _
        (mem_range_self t)⟩
  choose W hW using hb
  set B := ∑ i, |W i|
  have hB : ∀ i t, ‖L.framing i t‖ ≤ B := fun i t =>
    (hW i t).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |W i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)))
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hm : 0 < min η 1 := lt_min hη one_pos
  refine ⟨min η 1 / (B + 1), by positivity, fun i t x hx => ?_⟩
  have hnear : L.curve i t + x • L.framing i t ∈ cthickening (min η 1) L.toLink.image := by
    refine mem_cthickening_of_dist_le _ (L.curve i t) _ _ (mem_iUnion.2 ⟨i, t, rfl⟩) ?_
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    calc |x| * ‖L.framing i t‖ ≤ min η 1 / (B + 1) * B :=
          mul_le_mul hx (hB i t) (norm_nonneg _) (by positivity)
      _ ≤ min η 1 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          nlinarith
  exact ⟨fun hmem => disjoint_left.1 hη' (self_subset_cthickening C hmem)
    (cthickening_mono (min_le_left _ _) _ hnear), cthickening_mono (min_le_right _ _) _ hnear⟩

variable {X₀ : ClosedOrientedManifold 3}

/-- **A surgery gluing placed in the cube**: the link becomes a scaled translate of itself in the
cube with straight tubes, an isotopy of space that carries the exteriors onto each other takes a
compact set into the cube and sets squares off the link upright. -/
theorem exists_placed_gluing {L : SpatialFramedLink}
    {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → X₀.carrier}
    {σ : Fin L.numComponents → ℝ × ℂ → X₀.carrier}
    (hτ : L.toLink.HasTubeFramings τ L.framingNumber)
    (g : L.toLink.IsSurgeryGluing X₀.orientation τ ψ σ)
    {m : ℕ} {f : Fin m → ℝ × ℝ → ℝ × ℝ × ℝ} (hf : ∀ c, ContDiff ℝ ∞ (f c))
    (himm : ∀ c, ∀ q ∈ unitSquare, Injective (fderiv ℝ (f c) q))
    (hinj : ∀ c c', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare, f c q = f c' q' → c = c' ∧ q = q')
    (hoff : ∀ c, ∀ q ∈ unitSquare, Skein.ofCoords3 (f c q) ∉ L.toLink.image)
    {S : Set E3} (hS : IsCompact S) :
    ∃ (a : ℝ) (ha : a ≠ 0) (v : E3) (e : Fin L.numComponents ≃ Fin L.numComponents)
      (D : AmbientIsotopy) (τ' : Fin L.numComponents → ℝ × ℂ → E3) (ε : ℝ)
      (ψ' : SphereThree → X₀.carrier) (σ' : Fin L.numComponents → ℝ × ℂ → X₀.carrier),
      0 < ε ∧ (∀ i t, Knot.coords3 ((L.moved ha v).curve i t) ∈ openCube) ∧
      (∀ i t, ∀ s ∈ Icc (0 : ℝ) 1,
        τ' i (t, (s : ℂ)) = (L.moved ha v).curve i t + (s * ε) • (L.moved ha v).framing i t) ∧
      (∀ i p, PreservesOrientationAt coverManifoldOrientation (standardOrientation 3) (τ' i) p) ∧
      (L.moved ha v).toLink.IsSurgeryGluing X₀.orientation τ' ψ' σ' ∧
      (∀ i t, D.toFun 1 (L.curve i t) = (L.moved ha v).curve (e i) t) ∧
      (∀ x ∉ L.toLink.image, ψ' (toSphereThree (D.toFun 1 x)) = ψ (toSphereThree x)) ∧
      (∀ x ∈ S, Knot.coords3 (D.toFun 1 x) ∈ openCube) ∧
      ∀ c, IsUpright fun q => Knot.coords3 (D.toFun 1 (Skein.ofCoords3 (f c q))) := by
  classical
  -- straight tubes around the same link, with the same exterior up to an isotopy
  obtain ⟨τ₁, ε₁, hε₁, hτ₁, hline, hder⟩ := L.exists_hasTubeFramings_straight
  obtain ⟨M', ψN, σN, gN⟩ := hτ₁.1.exists_isSurgeryGluing
  obtain ⟨f₀, φ₁, Φ₁, e, hf₀, hφ₁c, hΦ₁, hφ₁, -, hmem₁, hfψ⟩ :=
    SpatialFramedLink.exists_diffeomorph_eqOn_of_isSurgeryGluing L.isIsotopic_refl hτ g hτ₁ gN
  have g₁ := gN.postcomp_diffeomorph f₀.symm hf₀.symm_diffeomorph
  have himg₁ : ∀ x, φ₁.toFun 1 x ∈ L.toLink.image → x ∈ L.toLink.image := fun x hx => by
    simp only [Link.image, mem_iUnion, mem_range] at hx ⊢
    obtain ⟨k, t, hk⟩ := hx
    obtain ⟨k, rfl⟩ := e.surjective k
    exact ⟨k, t, φ₁.injective_at 1 ((hφ₁ k t).trans hk)⟩
  -- squares upright
  set f₁ : Fin m → ℝ × ℝ → ℝ × ℝ × ℝ :=
    fun c q => Knot.coords3 (φ₁.toFun 1 (Skein.ofCoords3 (f c q))) with hf₁
  have hf₁' : ∀ c, ContDiff ℝ ∞ (f₁ c) := fun c => Knot.coords3.contDiff.comp
    ((φ₁.smooth_at 1).comp (Skein.ofCoords3.contDiff.comp (hf c)))
  obtain ⟨φ₂, C, hC, hCL, hφ₂fix, hup⟩ := exists_ambientIsotopy_upright hf₁'
    (fun c q hq => injective_fderiv_comp_isotopy φ₁ (hf c) (himm c q hq))
    (fun c c' q hq q' hq' h => hinj c c' q hq q' hq'
      (injective_ofCoords3 (φ₁.injective_at 1 (Knot.coords3_injective h))))
    L.toLink.isCompact_image fun c q hq h => hoff c q hq (himg₁ _ (by
      simpa [hf₁, Skein.ofCoords3_coords3] using h))
  have hφ₂c : φ₂.toFun 1 =ᶠ[cocompact E3] id :=
    mem_cocompact.2 ⟨C, hC, fun y hy => hφ₂fix 1 y hy⟩
  -- tubes so thin that their segments are fixed
  obtain ⟨η, hη, hηC⟩ := exists_pos_of_disjoint hC hCL
  set δ := min 1 (η / ε₁)
  have hδ : 0 < δ := lt_min one_pos (div_pos hη hε₁)
  have hδε : δ * ε₁ ≤ η :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hε₁.le).trans_eq (div_mul_cancel₀ η hε₁.ne')
  have g₂ := isSurgeryGluing_radius g₁ hδ
  have hder₂ : ∀ i t (q : ℝ × ℂ), fderiv ℝ (fun p : ℝ × ℂ => τ₁ i (p.1, δ • p.2)) (t, 0) q =
      q.1 • deriv (L.curve i) t + (q.2.re * (δ * ε₁)) • L.framing i t +
        (q.2.im * (δ * ε₁)) • normalVector (deriv (L.curve i) t) (L.framing i t) := fun i t q => by
    rw [fderiv_tube_radius hτ₁.1, smul_zero, hder]
    simp [mul_assoc, mul_left_comm]
  have hpos₂ := SpatialFramedLink.preservesOrientationAt_straightTube (isOpenTubeFamily_radius hτ₁.1 hδ.ne')
    (mul_pos hδ hε₁) hder₂
  have hseg : ∀ i t, ∀ s ∈ Icc (0 : ℝ) 1,
      φ₂.toFun 1 (τ₁ i (t, δ • (s : ℂ))) = L.curve i t + (s * (δ * ε₁)) • L.framing i t ∧
        L.curve i t + (s * (δ * ε₁)) • L.framing i t ∈ cthickening 1 L.toLink.image := by
    intro i t s hs
    have hb : |s * (δ * ε₁)| ≤ η := by
      rw [abs_of_nonneg (mul_nonneg hs.1 (by positivity))]
      exact (mul_le_of_le_one_left (by positivity) hs.2).trans hδε
    have e1 : δ • (s : ℂ) = ((δ * s : ℝ) : ℂ) := by simp [Complex.real_smul]
    rw [e1, hline i t _ ⟨mul_nonneg hδ.le hs.1, mul_le_one₀ (min_le_left _ _) hs.1 hs.2⟩,
      show δ * s * ε₁ = s * (δ * ε₁) by ring]
    exact ⟨hφ₂fix 1 _ (hηC i t _ hb).1, (hηC i t _ hb).2⟩
  -- the affine move into the cube
  obtain ⟨R₀, hR₀⟩ := ((hS.image ((φ₁.trans φ₂).smooth_at 1).continuous).union
    ((L.toLink.isCompact_image.cthickening (r := 1)).union
      (isCompact_iUnion fun c => (show IsCompact unitSquare from isCompact_Icc.prod isCompact_Icc).image
        ((φ₂.smooth_at 1).continuous.comp (Skein.ofCoords3.continuous.comp
          (hf₁' c).continuous))))).isBounded.subset_closedBall (0 : E3)
  set R := |R₀|
  have hR : ∀ x ∈ closedBall (0 : E3) R₀, x ∈ closedBall (0 : E3) R := fun x hx =>
    closedBall_subset_closedBall (le_abs_self R₀) hx
  set a : ℝ := 1 / (2 * (R + 1)) with ha'
  have ha : 0 < a := by positivity
  set v : E3 := !₂[1 / 2, 1 / 2, 1 / 2]
  have hcube : ∀ x ∈ closedBall (0 : E3) R, Knot.coords3 (v + a • x) ∈ openCube := fun x hx => by
    rw [mem_closedBall, dist_zero_right] at hx
    have hk : ∀ k : Fin 3, |a * x k| < 1 / 2 := fun k => by
      rw [abs_mul, abs_of_pos ha]
      calc a * |x k| ≤ a * ‖x‖ := by
            refine mul_le_mul_of_nonneg_left ?_ ha.le
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x k
        _ < a * (R + 1) := mul_lt_mul_of_pos_left (by linarith) ha
        _ = 1 / 2 := by
            rw [ha']
            field_simp
            simp [show (R + 1) ≠ 0 by positivity]
    obtain ⟨h0, h0'⟩ := abs_lt.1 (hk 0)
    obtain ⟨h1, h1'⟩ := abs_lt.1 (hk 1)
    obtain ⟨h2, h2'⟩ := abs_lt.1 (hk 2)
    simp only [Knot.coords3_apply, openCube, openSquare, mem_prod, mem_Ioo, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, v, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> linarith
  obtain ⟨φ₃, C₃, hC₃, hφ₃fix, hφ₃⟩ := exists_ambientIsotopy_affine R ha v
  have hφ₃c : φ₃.toFun 1 =ᶠ[cocompact E3] id :=
    mem_cocompact.2 ⟨C₃, hC₃, fun y hy => hφ₃fix 1 y hy⟩
  set φ := φ₂.trans φ₃
  obtain ⟨Φ, hΦ, -⟩ := AmbientIsotopy.exists_sphereDiffeomorph (AmbientIsotopy.compactEnd_trans hφ₂c hφ₃c)
  have hnear : ∀ x ∈ cthickening 1 L.toLink.image, x ∈ closedBall (0 : E3) R := fun x hx =>
    hR x (hR₀ (Or.inr (Or.inl hx)))
  have hφ : ∀ i t, ∀ s ∈ Icc (0 : ℝ) 1, φ.toFun 1 (τ₁ i (t, δ • (s : ℂ))) =
      v + a • L.curve i t + (s * (a * (δ * ε₁))) • L.framing i t := fun i t s hs => by
    show φ₃.toFun 1 (φ₂.toFun 1 _) = _
    rw [(hseg i t s hs).1, hφ₃ _ (hnear _ (hseg i t s hs).2), smul_add, smul_smul, add_assoc,
      show a * (s * (δ * ε₁)) = s * (a * (δ * ε₁)) by ring]
  have hcore : ∀ i t, φ.toFun 1 (L.curve i t) = (L.moved ha.ne' v).curve i t := fun i t => by
    have h := hφ i t 0 (left_mem_Icc.2 zero_le_one)
    rw [show δ • ((0 : ℝ) : ℂ) = 0 by simp, hτ₁.1.core] at h
    exact h.trans (by simp; rfl)
  refine ⟨a, ha.ne', v, e, φ₁.trans φ, fun i p => φ.toFun 1 (τ₁ i (p.1, δ • p.2)),
    a * (δ * ε₁), (f₀.symm ∘ ψN) ∘ Φ.symm, fun i p => f₀.symm (σN i (p.1, δ • p.2)),
    by positivity, fun i t => hcube _ (hnear _ (self_subset_cthickening _
      (mem_iUnion.2 ⟨i, t, rfl⟩))), hφ, fun i p => ?_, ?_, fun i t => ?_, fun x hx => ?_,
    fun x hx => ?_, fun c => ?_⟩
  · exact (φ.preservesOrientationAt_toFun 1 _).comp (hpos₂ i p)
      ((φ.smooth_at 1).differentiable (by simp) _).mdifferentiableAt
      (((isOpenTubeFamily_radius hτ₁.1 hδ.ne').smooth i).differentiable (by simp) _).mdifferentiableAt
  · exact g₂.transport (L' := (L.moved ha.ne' v).toLink)
      (e := Equiv.refl (Fin L.numComponents)) hcore Φ hΦ
  · show φ.toFun 1 (φ₁.toFun 1 _) = _
    rw [hφ₁, hcore]
  · have hq : toSphereThree x ∉ L.toLink.sphereImage := fun h =>
      hx (toSphereThree_injective.mem_set_image.1 h)
    show f₀.symm (ψN (Φ.symm (toSphereThree (φ.toFun 1 (φ₁.toFun 1 x))))) = _
    rw [← hΦ, Φ.symm_apply_apply, ← hΦ₁, ← hfψ _ hq, f₀.symm_apply_apply]
  · show Knot.coords3 (φ₃.toFun 1 ((φ₁.trans φ₂).toFun 1 x)) ∈ openCube
    have h := hR _ (hR₀ (Or.inl (mem_image_of_mem _ hx)))
    rw [hφ₃ _ h]
    exact hcube _ h
  · intro q hq
    have hd : ∀ c, ContDiff ℝ ∞ fun q =>
        Knot.coords3 (φ₂.toFun 1 (Skein.ofCoords3 (f₁ c q))) := fun c =>
      Knot.coords3.contDiff.comp ((φ₂.smooth_at 1).comp
        (Skein.ofCoords3.contDiff.comp (hf₁' c)))
    set F := fun q => Knot.coords3 (φ₂.toFun 1 (Skein.ofCoords3 (f₁ c q)))
    have hA : EqOn (fun q => Knot.coords3 ((φ₁.trans φ).toFun 1 (Skein.ofCoords3 (f c q))))
        (fun q => Knot.coords3 v + a • F q) unitSquare := fun q hq => by
      show Knot.coords3 (φ₃.toFun 1 (φ₂.toFun 1 (φ₁.toFun 1 (Skein.ofCoords3 (f c q))))) = _
      have hin := hR _ (hR₀ (Or.inr (Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem
        (φ₂.toFun 1 ∘ Skein.ofCoords3 ∘ f₁ c) hq⟩))))
      simp only [hf₁, comp_apply, Skein.ofCoords3_coords3] at hin
      rw [hφ₃ _ hin, map_add, map_smul]
      simp [F, hf₁, Skein.ofCoords3_coords3]
    have hL : Differentiable ℝ fun q =>
        Knot.coords3 ((φ₁.trans φ).toFun 1 (Skein.ofCoords3 (f c q))) :=
      (Knot.coords3.contDiff.comp (((φ₁.trans φ).smooth_at 1).comp
        (Skein.ofCoords3.contDiff.comp (hf c)))).differentiable (by simp)
    have hF : Differentiable ℝ fun q => Knot.coords3 v + a • F q :=
      (contDiff_const.add ((hd c).const_smul a)).differentiable (by simp)
    rw [fderiv_eq_of_eqOn_square hL hF hA hq, fderiv_const_add,
      fderiv_fun_const_smul ((hd c).differentiable (by simp) q)]
    simpa using mul_pos ha (hup c q hq)

end CGP
