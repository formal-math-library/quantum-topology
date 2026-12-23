/-
Smooth parametrisations around the squares of coupons.
-/
import Canon.DefectTQFT.Proofs.FRS.Filling.Carried
import Canon.DefectTQFT.Proofs.FRS.NormalForm.SettledLaws
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.SquareCoords
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.StrandVelocity
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Splice.Along

/-!
# Parametrisations around coupons

The square of a coupon is read from the square `[-1, 1]²`, a given vertical line becoming the
axis, by a smooth injective map of a neighbourhood; in it the attached ribbons leave the square
transversally, as graphs over the height.

## Main definitions

* `DefectTQFT.FRS.Network.IsCouponParam N c x₀ O G`: the parametrisations.

## Main results

* `DefectTQFT.FRS.Network.exists_couponParam`: they exist.
* `DefectTQFT.FRS.Network.IsCouponParam.exists_stub`: the attached ribbons are graphs.
-/

open CategoryTheory MonoidalCategory MonObj Set Filter Function
open RibbonGraphB (level outward unitSquare)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {N : Network X}
  {D : Double X}

/-- The coordinate on `[0, 1]` in which `x₀` is the origin and the ends are `-1` and `1`. -/
def centredPlace (x₀ x : ℝ) : ℝ := (x - x₀) / (x + x₀ - 2 * x₀ * x)

/-- The coordinates of a square in which `x₀` is the axis. -/
def centredCoord (x₀ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ := (centredPlace x₀ q.1, 2 * q.2 - 1)

theorem centredPlace_denom_pos {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : 0 < x + x₀ - 2 * x₀ * x := by
  rcases le_or_gt x x₀ with h | h <;> nlinarith [hx₀.1, hx₀.2, hx.1, hx.2]

theorem centredPlace_mem {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    centredPlace x₀ x ∈ Icc (-1 : ℝ) 1 ∧ (x ∈ Ioo (0 : ℝ) 1 → centredPlace x₀ x ∈ Ioo (-1 : ℝ) 1) ∧
      (centredPlace x₀ x = 0 ↔ x = x₀) ∧ (0 < centredPlace x₀ x ↔ x₀ < x) := by
  have h := centredPlace_denom_pos hx₀ hx
  have h0 := hx₀.1
  have h1 := hx₀.2
  refine ⟨⟨?_, ?_⟩, fun hx' => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [centredPlace, le_div_iff₀ h]; nlinarith [hx.1]
  · rw [centredPlace, div_le_one h]; nlinarith [hx.2]
  · rw [centredPlace, lt_div_iff₀ h]; nlinarith [hx'.1]
  · rw [centredPlace, div_lt_one h]; nlinarith [hx'.2]
  · rw [centredPlace, div_eq_zero_iff]; simp [h.ne', sub_eq_zero]
  · rw [centredPlace, lt_div_iff₀ h, zero_mul, sub_pos]

/-- The parametrisation `G` of a neighbourhood `O` of the square extends the coupon read in the
coordinates in which `x₀` is the axis. -/
structure IsCouponParam (N : Network X) (c : Fin N.graph.coupons) (x₀ : ℝ) (O : Set (ℝ × ℝ))
    (G : ℝ × ℝ → X.carrier) : Prop where
  place : x₀ ∈ Ioo (0 : ℝ) 1
  isOpen : IsOpen O
  square : Plane.closedSquare ⊆ O
  smooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ G O
  injOn : InjOn G O
  bijective : ∀ q ∈ O, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) G q)
  apply : ∀ q ∈ unitSquare, G (centredCoord x₀ q) = N.plaque c q
  image : G '' Plane.closedSquare = N.plaque c '' unitSquare

/-- The place on `[0, 1]` with a centred coordinate. -/
def placeOf (x₀ u : ℝ) : ℝ := x₀ * (u + 1) / (1 + (2 * x₀ - 1) * u)

theorem placeOf_denom_pos {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) {u : ℝ}
    (hu : u ∈ Icc (-1 : ℝ) 1) : 0 < 1 + (2 * x₀ - 1) * u := by
  rcases le_or_gt 0 u with h | h <;> nlinarith [hx₀.1, hx₀.2, hu.1, hu.2]

/-- **Parametrisations exist.** -/
theorem exists_couponParam (D : Double X) (c : Fin N.graph.coupons) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) : ∃ O G, N.IsCouponParam c x₀ O G := by
  obtain ⟨O₁, g, hO₁, hsub, hg, hgeq⟩ :=
    D.exists_extension_square (N.plaque_contMDiffOn c) (N.plaque_interior c)
  set φ : ℝ × ℝ → ℝ × ℝ := fun q => (placeOf x₀ q.1, (q.2 + 1) / 2) with hφ
  set O₂ : Set (ℝ × ℝ) := {q | 0 < 1 + (2 * x₀ - 1) * q.1}
  have hO₂ : IsOpen O₂ := isOpen_lt continuous_const (by fun_prop)
  have hφs : ContDiffOn ℝ ∞ φ O₂ := by
    refine (ContDiffOn.div ?_ ?_ fun q hq => (ne_of_gt hq)).prodMk ?_ <;> fun_prop
  have hφQ : MapsTo φ Plane.closedSquare unitSquare := fun q hq => by
    have h := placeOf_denom_pos hx₀ hq.1
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · exact div_nonneg (mul_nonneg hx₀.1.le (by linarith [hq.1.1])) h.le
    · rw [hφ]
      show placeOf x₀ q.1 ≤ 1
      rw [placeOf, div_le_one h]
      nlinarith [hx₀.2, hq.1.2]
    · show 0 ≤ (q.2 + 1) / 2
      linarith [hq.2.1]
    · show (q.2 + 1) / 2 ≤ 1
      linarith [hq.2.2]
  have hcc : ∀ q ∈ unitSquare,
      centredCoord x₀ q ∈ Plane.closedSquare ∧ φ (centredCoord x₀ q) = q := fun q hq => by
    refine ⟨⟨(centredPlace_mem hx₀ hq.1).1, ?_, ?_⟩, Prod.ext ?_ ?_⟩
    · show -1 ≤ 2 * q.2 - 1
      linarith [hq.2.1]
    · show 2 * q.2 - 1 ≤ 1
      linarith [hq.2.2]
    · show placeOf x₀ (centredPlace x₀ q.1) = q.1
      have h := centredPlace_denom_pos hx₀ hq.1
      have h' := placeOf_denom_pos hx₀ (centredPlace_mem hx₀ hq.1).1
      rw [centredPlace] at h' ⊢
      rw [placeOf, div_eq_iff h'.ne']
      refine mul_right_cancel₀ h.ne' ?_
      linear_combination (x₀ - q.1 * (2 * x₀ - 1)) * div_mul_cancel₀ (q.1 - x₀) h.ne' 
    · show (2 * q.2 - 1 + 1) / 2 = q.2
      ring
  have hφi : InjOn φ O₂ := fun q hq q' hq' h => by
    obtain ⟨h1, h2⟩ := Prod.mk_inj.1 h
    refine Prod.ext ?_ (by linarith)
    rw [placeOf, placeOf, div_eq_div_iff (ne_of_gt hq) (ne_of_gt hq')] at h1
    have h3 : x₀ * (2 * (1 - x₀)) * (q.1 - q'.1) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 h3 with h4 | h4
    · nlinarith [hx₀.1, hx₀.2]
    · linarith
  set O₃ : Set (ℝ × ℝ) := O₂ ∩ φ ⁻¹' O₁
  have hO₃ : IsOpen O₃ := hφs.continuousOn.isOpen_inter_preimage hO₂ hO₁
  have hQ₃ : Plane.closedSquare ⊆ O₃ := fun q hq =>
    ⟨placeOf_denom_pos hx₀ hq.1, hsub (hφQ hq)⟩
  set G := g ∘ φ with hG
  have hGs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ G O₃ :=
    hg.comp (hφs.mono inter_subset_left).contMDiffOn fun q hq => hq.2
  have hGbij : ∀ q ∈ Plane.closedSquare, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) G q) :=
      fun q hq => by
    have hgd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g (φ q) :=
      (hg.contMDiffAt (hO₁.mem_nhds (hsub (hφQ hq)))).mdifferentiableAt (by simp)
    have hφd : DifferentiableAt ℝ φ q :=
      (hφs.contDiffAt (hO₂.mem_nhds (hQ₃ hq).1)).differentiableAt (by simp)
    have hginj : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g (φ q)) := by
      obtain ⟨b, hb, -⟩ := N.plaque_positive c (φ q) (hφQ hq)
      let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g (φ q)
      have hL : ∀ v, L v = squareDeriv (N.plaque c) (φ q) v :=
        IsFitted.mfderiv_eq_squareDeriv (hφQ hq) hgd hgeq
      refine (injective_iff_map_eq_zero L).2 fun v hv => ?_
      obtain ⟨σ, -, hσ⟩ := exists_sign_isPositivePair X.orientation (N.plaque c (φ q))
      have hpos := (hσ _ _).1 (N.plaque_positive c (φ q) (hφQ hq))
      rw [← hL, ← hL] at hpos
      rw [show v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) by ext <;> simp, map_add,
        map_smul, map_smul] at hv
      have e0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hv
      have e1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) hv
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at e0 e1
      have hpos' : 0 < σ * area (L (1, 0)) (L (0, 1)) := hpos
      have hne : area (L (1, 0)) (L (0, 1)) ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at hpos'
        exact lt_irrefl _ hpos' 
      simp only [area] at hne
      refine Prod.ext ((mul_eq_zero.1 ?_).resolve_right hne) ((mul_eq_zero.1 ?_).resolve_right hne)
      · linear_combination (L (0, 1)) 1 * e0 - (L (0, 1)) 0 * e1
      · linear_combination (L (1, 0)) 0 * e1 - (L (1, 0)) 1 * e0
    have hφinj : Injective (fderiv ℝ φ q) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have hden := placeOf_denom_pos hx₀ hq.1
      have h1 : HasDerivAt (placeOf x₀)
          (2 * x₀ * (1 - x₀) / (1 + (2 * x₀ - 1) * q.1) ^ 2) q.1 := by
        refine ((((hasDerivAt_id q.1).add_const (1 : ℝ)).const_mul x₀).div
          (((hasDerivAt_id q.1).const_mul (2 * x₀ - 1)).const_add 1) hden.ne').congr_deriv ?_
        simp only [id]
        ring
      have hd : HasFDerivAt φ (((2 * x₀ * (1 - x₀) / (1 + (2 * x₀ - 1) * q.1) ^ 2) •
          ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((2 : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by
        refine (h1.comp_hasFDerivAt q hasFDerivAt_fst).prodMk ?_
        simpa [div_eq_inv_mul] using
          (hasFDerivAt_snd (𝕜 := ℝ) (p := q) (E := ℝ) (F := ℝ)).add_const (1 : ℝ)
            |>.const_mul (2 : ℝ)⁻¹
      rw [hd.fderiv] at hv
      obtain ⟨e1, e2⟩ := Prod.mk_inj.1 hv
      change _ * v.1 = (0 : ℝ) at e1
      change _ * v.2 = (0 : ℝ) at e2
      refine Prod.ext ((mul_eq_zero.1 e1).resolve_left (ne_of_gt ?_))
        ((mul_eq_zero.1 e2).resolve_left (by norm_num))
      exact div_pos (by nlinarith [hx₀.1, hx₀.2]) (pow_pos hden 2)
    have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) G q =
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g (φ q)).comp (fderiv ℝ φ q) := by
      rw [hG, mfderiv_comp q hgd hφd.mdifferentiableAt, mfderiv_eq_fderiv]
      rfl
    let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) G q
    have hinjL : Injective L := by
      show Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) G q)
      rw [hcomp]
      exact hginj.comp hφinj
    exact ⟨hinjL, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap)
      (by simp)).1 hinjL⟩
  have hint : ∀ q ∈ Plane.closedSquare, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ G q :=
    fun q hq => Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      ((hO₃.eventually_mem (hQ₃ hq)).mono fun y hy => hGs.contMDiffAt (hO₃.mem_nhds hy))
      (hGbij q hq)
  obtain ⟨T, hT, hQT, hTinj⟩ := InjOn.exists_isOpen_superset
    (fun q hq q' hq' h => hφi (hQ₃ hq).1 (hQ₃ hq').1
      (N.plaque_injective c c _ (hφQ hq) _ (hφQ hq')
        (by rwa [← hgeq (hφQ hq), ← hgeq (hφQ hq')])).2)
    Plane.isCompact_closedSquare
    (fun q hq => (hGs.contMDiffAt (hO₃.mem_nhds (hQ₃ hq))).continuousAt)
    fun q hq => ⟨(hint q hq).localInverse.target,
      (hint q hq).localInverse.open_target.mem_nhds (hint q hq).localInverse_mem_target,
      fun a ha b hb h => by
        rw [← (hint q hq).localInverse_left_inv ha, ← (hint q hq).localInverse_left_inv hb, h]⟩
  set O : Set (ℝ × ℝ) := {q | q ∈ O₃ ∩ T ∧ IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ G q}
  have hO : IsOpen O := (hO₃.inter hT).inter (isOpen_iff_eventually.2 fun q hq => by
    obtain ⟨Φ, hx, hΦ⟩ := hq
    filter_upwards [Φ.open_source.mem_nhds hx] with y hy using ⟨Φ, hy, hΦ⟩)
  refine ⟨O, G, hx₀, hO, fun q hq => ⟨⟨hQ₃ hq, hQT hq⟩, hint q hq⟩,
    hGs.mono fun q hq => hq.1.1, hTinj.mono fun q hq => hq.1.2, fun q hq => ?_, fun q hq => ?_,
    ?_⟩
  · exact (hq.2.mfderivToContinuousLinearEquiv (by simp)).bijective
  · show g (φ (centredCoord x₀ q)) = _
    rw [(hcc q hq).2, hgeq hq]
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨φ q, hφQ hq, (hgeq (hφQ hq)).symm⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨centredCoord x₀ q, (hcc q hq).1, by
        rw [hG, Function.comp_apply, (hcc q hq).2, hgeq hq]⟩

namespace IsCouponParam

variable {c : Fin N.graph.coupons} {x₀ : ℝ} {O : Set (ℝ × ℝ)} {G : ℝ × ℝ → X.carrier}
  (h : N.IsCouponParam c x₀ O G)
include h

/-- The values lie inside the world sheet and form an open set. -/
theorem isOpen_image : IsOpen (G '' O) ∧ G '' O ⊆ (𝓡∂ 2).interior X.carrier :=
  Clasper.SupportedIsotopy.isOpen_image_of_bijective_mfderiv h.isOpen
    (fun _ _ => BoundarylessManifold.isInteriorPoint) h.smooth h.bijective

/-- The inverse is smooth. -/
theorem contMDiffOn_inverse :
    ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ (invFunOn G O) (G '' O) := by
  rintro _ ⟨q, hq, rfl⟩
  exact (Clasper.SupportedIsotopy.contMDiffAt_invFunOn h.isOpen
    (fun _ _ => BoundarylessManifold.isInteriorPoint) h.smooth h.injOn h.bijective
    hq).contMDiffWithinAt

/-- The square is the inverse image of the coupon. -/
theorem mem_square_iff {q : ℝ × ℝ} (hq : q ∈ O) :
    G q ∈ N.plaque c '' unitSquare ↔ q ∈ Plane.closedSquare := by
  rw [← h.image]
  exact h.injOn.mem_image_iff h.square hq

/-- **An attached ribbon is a graph over the height** next to its base, beyond it. -/
theorem exists_stub {r : Fin N.graph.ribbons} {e top : Bool} (hl : (r, e) ∈ N.graph.legs c top) :
    ∃ (x : ℝ) (f : ℝ → ℝ) (σ ε : ℝ), x ∈ Ioo (-1 : ℝ) 1 ∧ 0 < σ ∧ σ ≤ 1 ∧ 0 < ε ∧
      ContDiff ℝ ∞ f ∧ f (outward top) = x ∧
      (N.strand r (level e)).1 = G (x, outward top) ∧
      (∀ s ∈ Icc 0 σ, ∃ q ∈ O, G q = (N.strand r (level e - outward e * s)).1 ∧
        q.1 = f q.2 ∧ 1 ≤ q.2 * outward top) ∧
      ∀ b, b * outward top ∈ Icc 1 (1 + ε) → (f b, b) ∈ O ∧
        ∃ s ∈ Icc 0 σ, G (f b, b) = (N.strand r (level e - outward e * s)).1 := by
  obtain ⟨xs, -, hxs, hF⟩ := N.legs_attached c top
  obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hl
  obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.1 hF
  have hat := hget i hi (hlen ▸ hi)
  simp only [List.get_eq_getElem, hie] at hat
  obtain ⟨hpt, ⟨a, β, hβ, hvel⟩, -⟩ := hat
  set x₁ := xs[i]'(hlen ▸ hi)
  have hx₁ : x₁ ∈ Ioo (0 : ℝ) 1 := hxs _ (List.getElem_mem (hlen ▸ hi))
  have hq : ((x₁, level top) : ℝ × ℝ) ∈ unitSquare :=
    mk_level_mem_unitSquare hx₁ top
  have hout : ∀ b : Bool, outward b = 2 * level b - 1 ∧ (outward b = 1 ∨ outward b = -1) := fun b =>
    by cases b <;> norm_num [level, outward]
  set x := centredPlace x₀ x₁
  set o := outward top
  have hxI : x ∈ Ioo (-1 : ℝ) 1 := (centredPlace_mem h.place (Ioo_subset_Icc_self hx₁)).2.1 hx₁
  have hco : centredCoord x₀ (x₁, level top) = (x, o) := Prod.ext rfl (hout top).1.symm
  set p := (N.strand r (level e)).1
  have hp : p = G (x, o) := by
    rw [← hco, h.apply _ hq]
    exact congrArg Prod.fst hpt
  have hqO : (x, o) ∈ O := by
    refine h.square ⟨Ioo_subset_Icc_self hxI, ?_⟩
    rcases (hout top).2 with h' | h' <;> simp [o, h']
  -- the ribbon in the coordinates
  have hlI : level e ∈ Icc (0 : ℝ) 1 := level_mem_Icc e
  set pt : ℝ → X.carrier := fun u => (N.strand r u).1
  set kk : ℝ → ℝ × ℝ := invFunOn G O ∘ pt with hkk
  have hkp : kk (level e) = (x, o) := by
    show invFunOn G O p = _
    rw [hp, h.injOn.leftInvOn_invFunOn hqO]
  have hnear : ∀ᶠ u in 𝓝[Icc 0 1] level e, pt u ∈ G '' O :=
    (N.continuousOn_fst_strand r _ hlI).eventually_mem
      (h.isOpen_image.1.mem_nhds (show p ∈ G '' O from hp ▸ mem_image_of_mem G hqO))
  obtain ⟨σ₀, hσ₀, hσ₀s⟩ := Metric.mem_nhdsWithin_iff.1 hnear
  -- the velocity in the coordinates
  let dG : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) G (x, o)
  have hGd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) G (x, o) :=
    (h.smooth.contMDiffAt (h.isOpen.mem_nhds hqO)).mdifferentiableAt (by simp)
  have hcs : DifferentiableAt ℝ (centredCoord x₀) (x₁, level top) := by
    have hne := (centredPlace_denom_pos h.place (Ioo_subset_Icc_self hx₁)).ne'
    unfold centredCoord centredPlace
    fun_prop (disch := exact hne)
  set M := fderiv ℝ (centredCoord x₀) (x₁, level top)
  have hM2 : ∀ w, (M w).2 = 2 * w.2 := fun w => by
    have h1 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp (x₁, level top) hcs.hasFDerivAt
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => 2 * q.2 - 1)
        ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₁, level top) :=
      ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul (2 : ℝ)).sub_const 1
    exact DFunLike.congr_fun (h1.unique h2) w
  have hsq : ∀ w, squareDeriv (N.plaque c) (x₁, level top) w = dG (M w) := fun w => by
    have hm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (G ∘ centredCoord x₀) (x₁, level top) :=
      (hco ▸ hGd).comp _ hcs.mdifferentiableAt
    rw [← IsFitted.mfderiv_eq_squareDeriv hq hm (fun q hq' => h.apply q hq') w]
    rw [mfderiv_comp _ (hco ▸ hGd) hcs.mdifferentiableAt, mfderiv_eq_fderiv]
    show (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) G (centredCoord x₀ (x₁, level top))) (M w) = dG (M w)
    rw [hco]
    rfl
  have hdk : ∃ w : ℝ × ℝ, HasDerivWithinAt kk w (Icc 0 1) (level e) ∧
      -outward e * w.2 = 2 * β * o := by
    have hsm : ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ kk (Icc 0 1) (level e) :=
      ContMDiffAt.comp_contMDiffWithinAt (level e)
        (h.contMDiffOn_inverse.contMDiffAt (h.isOpen_image.1.mem_nhds
          (show p ∈ G '' O from hp ▸ mem_image_of_mem G hqO)))
        (N.contMDiffOn_fst_strand r _ hlI)
    obtain ⟨w, hw⟩ : ∃ w, HasDerivWithinAt kk w (Icc 0 1) (level e) :=
      ⟨_, ((contMDiffWithinAt_iff_contDiffWithinAt.1 hsm).differentiableWithinAt
        (by simp)).hasDerivWithinAt⟩
    refine ⟨w, hw, ?_⟩
    have hu := (uniqueDiffOn_Icc zero_lt_one (level e) hlI).uniqueMDiffWithinAt
    have h1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (G ∘ kk) (Icc 0 1) (level e)
        (dG.comp (ContinuousLinearMap.toSpanSingleton ℝ w)) := by
      have hG' : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) G (kk (level e)) dG := by
        rw [hkp]; exact hGd.hasMFDerivAt
      exact hG'.comp_hasMFDerivWithinAt (level e)
        (hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 hw.hasFDerivWithinAt)
    have h2 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) pt (Icc 0 1) (level e)
        (dG.comp (ContinuousLinearMap.toSpanSingleton ℝ w)) := by
      refine h1.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [hnear] with u hu'
        exact (invFunOn_eq hu').symm
      · exact (invFunOn_eq (show p ∈ G '' O from hp ▸ mem_image_of_mem G hqO)).symm
    have h3 := ((hasMFDerivAt_fst (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ))
      (N.strand r (level e))).comp_hasMFDerivWithinAt (level e)
      ((N.strand_contMDiffOn r _ hlI).mdifferentiableWithinAt
        (n := ∞) (by simp)).hasMFDerivWithinAt).mfderivWithin hu
    have h4 : (curveVelocity (N.strand r) (level e)).1 = dG w := by
      have e1 := DFunLike.congr_fun ((h2.mfderivWithin hu).symm.trans h3) (1 : ℝ)
      change dG ((1 : ℝ) • w) = _ at e1
      rw [one_smul] at e1
      exact e1.symm
    have h5 := congrArg Prod.fst hvel
    simp only [Prod.smul_fst, h4, hsq, ← map_smul, ← map_add] at h5
    have h6 := congrArg Prod.snd ((h.bijective _ hqO).injective h5)
    simp only [Prod.smul_snd, smul_eq_mul, Prod.snd_add, hM2] at h6
    rw [h6]
    ring
  obtain ⟨w, hw, hw2⟩ := hdk
  -- the germ
  set σ₁ := min (σ₀ / 2) 1
  have hσ₁ : 0 < σ₁ := lt_min (half_pos hσ₀) one_pos
  set T : ℝ → ℝ := fun s => level e - outward e * s
  have hTI : MapsTo T (Icc 0 1) (Icc 0 1) := fun s hs => by
    cases e <;> simp [T, level, outward, hs.1, hs.2]
  have hT0 : T 0 = level e := by simp [T]
  have hTin : ∀ s ∈ Icc 0 σ₁, pt (T s) ∈ G '' O := fun s hs => by
    refine hσ₀s ⟨?_, hTI ⟨hs.1, hs.2.trans (min_le_right _ _)⟩⟩
    rw [Metric.mem_ball, Real.dist_eq]
    show |level e - outward e * s - level e| < σ₀
    rcases (hout e).2 with h' | h' <;> rw [h'] <;>
      rw [abs_lt] <;> constructor <;> linarith [hs.1, hs.2, min_le_left (σ₀ / 2) 1]
  set F : ℝ → ℝ × ℝ := kk ∘ T with hFdef
  have hFs : ContDiffOn ℝ ∞ F (Icc 0 σ₁) := by
    refine contMDiffOn_iff_contDiffOn.1 (ContMDiffOn.comp (f := pt ∘ T) h.contMDiffOn_inverse
      ((N.contMDiffOn_fst_strand r).comp
        (contDiff_const.sub (contDiff_const.mul contDiff_id) :
          ContDiff ℝ ∞ T).contMDiff.contMDiffOn ?_) fun s hs => hTin s hs)
    exact fun s hs => hTI ⟨hs.1, hs.2.trans (min_le_right _ _)⟩
  have hFd : HasDerivWithinAt F ((-outward e) • w) (Icc 0 σ₁) 0 := by
    have hTd : HasDerivWithinAt T (-outward e) (Icc 0 σ₁) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).const_mul (outward e)).const_sub (level e)).congr_deriv
        (by simp)).hasDerivWithinAt
    exact hw.scomp_of_eq (x := (0 : ℝ)) (h := T) hTd
      (fun s hs => hTI ⟨hs.1, hs.2.trans (min_le_right _ _)⟩) hT0.symm
  have hF0 : F 0 = (x, o) := by rw [hFdef, Function.comp_apply, hT0, hkp]
  have hder : (derivWithin F (Icc 0 σ₁) 0).2 = 2 * β * o := by
    rw [hFd.derivWithin (uniqueDiffOn_Icc hσ₁ 0 (left_mem_Icc.2 hσ₁.le))]
    exact hw2
  have ho2 : o * o = 1 := by rcases (hout top).2 with h' | h' <;> simp [o, h']
  obtain ⟨f, hfs, hf0, ν, hν, hfF⟩ := Plane.exists_graph hσ₁ hFs (by
    rw [hder]
    exact mul_ne_zero (by linarith) fun h0 => by simp [h0] at ho2)
  rw [hF0] at hf0
  -- the height grows
  have hgrow : ∀ᶠ s in 𝓝[Icc 0 σ₁ \ {0}] (0 : ℝ), 1 < (F s).2 * o := by
    have h1 : HasDerivWithinAt (fun s => (F s).2 * o) (2 * β) (Icc 0 σ₁) 0 := by
      refine (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt 0
        hFd).mul_const o).congr_deriv ?_
      show ((-outward e) • w).2 * o = _
      rw [Prod.smul_snd, smul_eq_mul, hw2, _root_.mul_assoc, ho2, _root_.mul_one]
    filter_upwards [(hasDerivWithinAt_iff_tendsto_slope.1 h1).eventually
      (lt_mem_nhds (show (0 : ℝ) < 2 * β by linarith)), self_mem_nhdsWithin] with s hs hsI
    have hs0 : 0 < s := hsI.1.1.lt_of_ne' hsI.2
    rw [slope_def_field, hF0, ho2, sub_zero] at hs
    have := (div_pos_iff_of_pos_right hs0).1 hs
    linarith
  obtain ⟨θ, hθ, hθs⟩ := Metric.mem_nhdsWithin_iff.1 hgrow
  set σ := min (θ / 2) ν
  have hσ : 0 < σ := lt_min (half_pos hθ) hν.1
  have hσσ : σ ≤ σ₁ := (min_le_right _ _).trans hν.2
  have hge : ∀ s ∈ Icc 0 σ, 1 ≤ (F s).2 * o ∧ (s ≠ 0 → 1 < (F s).2 * o) := fun s hs => by
    rcases eq_or_lt_of_le hs.1 with rfl | h0
    · exact ⟨by rw [hF0]; exact ho2.ge, fun hne => absurd rfl hne⟩
    · have h1 : 1 < (F s).2 * o := hθs ⟨by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos h0]
        linarith [hs.2, min_le_left (θ / 2) ν], ⟨hs.1, hs.2.trans hσσ⟩, h0.ne'⟩
      exact ⟨h1.le, fun _ => h1⟩
  have hmain : ∀ s ∈ Icc 0 σ, F s ∈ O ∧ G (F s) = pt (T s) ∧ (F s).1 = f (F s).2 := fun s hs => by
    have hin := hTin s ⟨hs.1, hs.2.trans hσσ⟩
    exact ⟨invFunOn_mem hin, invFunOn_eq hin, hfF s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩⟩
  refine ⟨x, f, σ, (F σ).2 * o - 1, hxI, hσ, hσσ.trans (min_le_right _ _),
    sub_pos.2 ((hge σ ⟨hσ.le, le_rfl⟩).2 hσ.ne'), hfs, hf0, hp, fun s hs => ?_, fun b hb => ?_⟩
  · exact ⟨F s, (hmain s hs).1, (hmain s hs).2.1, (hmain s hs).2.2, (hge s hs).1⟩
  · obtain ⟨s, hs, hsb⟩ := intermediate_value_Icc hσ.le
      (f := fun s => (F s).2 * o)
      ((continuous_snd.comp_continuousOn (hFs.continuousOn.mono (Icc_subset_Icc le_rfl hσσ))).mul
        continuousOn_const)
      (show b * o ∈ Icc _ _ by
        refine ⟨?_, hb.2.trans (le_of_eq (by ring))⟩
        rw [hF0]
        exact ho2.le.trans hb.1)
    have hbe : (F s).2 = b := by
      exact mul_right_cancel₀ (fun h0 => by simp [h0] at ho2) hsb
    obtain ⟨h1, h2, h3⟩ := hmain s hs
    rw [hbe] at h3
    have hq : F s = (f b, b) := Prod.ext h3 hbe
    rw [hq] at h1 h2
    exact ⟨h1, s, hs, h2⟩

end IsCouponParam

end DefectTQFT.FRS.Network

end
