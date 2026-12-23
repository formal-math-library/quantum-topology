/-
The link of a cusp in the model is a torus.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.CuspLevel
import Canon.Lemmas.Covering.ProdMap
import Canon.Lemmas.Hyperbolic.CuspRegion

/-!
# The link of a cusp

In the coordinate of a cusp the directions seen from it are the points of the boundary plane, and
its stabiliser translates them by a lattice.  The points at which the bare label of the cusp weighs
one half are parametrised by an open set of the plane, invariant under the lattice, and they
develop onto the link of the cusp, which is compact.  So the image of the open set in the torus of
the lattice is open and compact, the open set is the whole plane and the link is the torus.

## Main definitions

* `LowDimensionalTopology.Tower.cuspHeight`, `LowDimensionalTopology.Tower.cuspPlane`,
  `LowDimensionalTopology.Tower.cuspCoordinate`, `LowDimensionalTopology.Tower.latticeTorus`.

## Main results

* `LowDimensionalTopology.Tower.exists_levelChart`: the points where a cusp label weighs one half are a
  plane, and they develop with the fibres of a lattice.
* `LowDimensionalTopology.Tower.exists_torus_cuspLink`: the link is a torus.
-/

open Set Filter Topology Pointwise Hyperbolic Hyperbolic.UpperHalfSpace Manifold3.Straighten
open scoped MatrixGroups Classical

noncomputable section

namespace LowDimensionalTopology.Tower

/-! ### The coordinate of a cusp -/

/-- The form whose value at the vector of a point is the reciprocal of its height in the
coordinate `g`. -/
def cuspHeight (g : SL(2, ℂ)) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) -
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3)).comp
    (lorentzRep (moebius g)).symm.toContinuousLinearMap

/-- The map whose value at the vector of a point is its place over its height in the coordinate
`g`. -/
def cuspPlane (g : SL(2, ℂ)) : (Fin 4 → ℝ) →L[ℝ] ℂ :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).smulRight (1 : ℂ) +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2).smulRight Complex.I).comp
      (lorentzRep (moebius g)).symm.toContinuousLinearMap

/-- The place in the coordinate `g`, the same along rays. -/
def cuspCoordinate (g : SL(2, ℂ)) (v : Fin 4 → ℝ) : ℂ :=
  (cuspHeight g v)⁻¹ • cuspPlane g v

/-- The vector of a point in the coordinate `g`. -/
theorem lorentzRep_symm_toHyperboloid (g : SL(2, ℂ)) (p : UpperHalfSpace) :
    (lorentzRep (moebius g)).symm (toHyperboloid p) = toHyperboloid (g⁻¹ • p) := by
  rw [ContinuousLinearEquiv.symm_apply_eq, lorentzRep_toHyperboloid]
  exact congrArg toHyperboloid (smul_inv_smul g p).symm

/-- The height form at a point. -/
theorem cuspHeight_toHyperboloid (g : SL(2, ℂ)) (p : UpperHalfSpace) :
    cuspHeight g (toHyperboloid p) = 1 / (g⁻¹ • p).t := by
  have := (g⁻¹ • p).t_pos.ne'
  show (lorentzRep (moebius g)).symm (toHyperboloid p) 0 -
    (lorentzRep (moebius g)).symm (toHyperboloid p) 3 = _
  rw [lorentzRep_symm_toHyperboloid]
  simp [toHyperboloid]
  field_simp
  ring

/-- The height form is positive on the cone. -/
theorem cuspHeight_pos (g : SL(2, ℂ)) {v : Fin 4 → ℝ} (hv : v ∈ futureCone) :
    0 < cuspHeight g v := by
  rw [← smul_toHyperboloid_rayPoint hv, map_smul, cuspHeight_toHyperboloid, smul_eq_mul]
  exact mul_pos (Real.sqrt_pos.2 (neg_pos.2 hv.1)) (one_div_pos.2 (t_pos _))

/-- Both vanish at the null vector of the cusp. -/
theorem cuspHeight_cuspVector (g : SL(2, ℂ)) :
    cuspHeight g (cuspVector g) = 0 ∧ cuspPlane g (cuspVector g) = 0 := by
  simp [cuspHeight, cuspPlane, cuspVector]

/-- The place of a point of the cone. -/
theorem cuspCoordinate_eq (g : SL(2, ℂ)) {v : Fin 4 → ℝ} (hv : v ∈ futureCone) :
    cuspCoordinate g v = (g⁻¹ • Manifold3.Straighten.rayPoint v).z := by
  have hr := (Real.sqrt_pos.2 (neg_pos.2 hv.1)).ne'
  have ht := (g⁻¹ • Manifold3.Straighten.rayPoint v).t_pos.ne'
  have hplane : cuspPlane g (toHyperboloid (Manifold3.Straighten.rayPoint v)) =
      (g⁻¹ • Manifold3.Straighten.rayPoint v).t⁻¹ • (g⁻¹ • Manifold3.Straighten.rayPoint v).z := by
    show ((lorentzRep (moebius g)).symm (toHyperboloid _) 1 • (1 : ℂ) +
      (lorentzRep (moebius g)).symm (toHyperboloid _) 2 • Complex.I) = _
    rw [lorentzRep_symm_toHyperboloid]
    simp [toHyperboloid, Complex.ext_iff, div_eq_inv_mul]
  conv_lhs => rw [cuspCoordinate, ← smul_toHyperboloid_rayPoint hv]
  rw [map_smul, map_smul, cuspHeight_toHyperboloid, hplane, smul_eq_mul, smul_smul, smul_smul]
  convert one_smul ℝ (g⁻¹ • Manifold3.Straighten.rayPoint v).z using 2
  field_simp

/-- A scalar multiple has the same place. -/
theorem cuspCoordinate_smul (g : SL(2, ℂ)) {c : ℝ} (hc : c ≠ 0) (v : Fin 4 → ℝ) :
    cuspCoordinate g (c • v) = cuspCoordinate g v := by
  rw [cuspCoordinate, cuspCoordinate, map_smul, map_smul, smul_eq_mul, smul_smul]
  congr 1
  field_simp

/-- A translation in the coordinate translates the places. -/
theorem cuspCoordinate_lorentzRep {η : UpperHalfSpace ≃ᵢ UpperHalfSpace} {g : SL(2, ℂ)} {b : ℂ}
    (hη : ∀ p, η (g • p) = g • UpperHalfSpace.mk (p.z + b) p.t p.t_pos) {v : Fin 4 → ℝ}
    (hv : v ∈ futureCone) :
    cuspCoordinate g (lorentzRep η v) = cuspCoordinate g v + b := by
  conv_lhs => rw [← smul_toHyperboloid_rayPoint hv, map_smul, lorentzRep_toHyperboloid]
  rw [cuspCoordinate_smul g (Real.sqrt_pos.2 (neg_pos.2 hv.1)).ne', cuspCoordinate_eq g
    (toHyperboloid_mem_futureCone _), rayPoint_toHyperboloid, cuspCoordinate_eq g hv]
  have h2 := hη (g⁻¹ • Manifold3.Straighten.rayPoint v)
  rw [smul_inv_smul] at h2
  rw [h2, inv_smul_smul]
  rfl

/-- The torus of a lattice of the plane. -/
def latticeTorus (e : ℂ ≃L[ℝ] (Fin 2 → ℝ)) (z : ℂ) : Canon.Torus :=
  (Circle.exp (2 * Real.pi * e z 0), Circle.exp (2 * Real.pi * e z 1))

/-- The fibres of the torus of a lattice. -/
theorem latticeTorus_eq_iff (e : ℂ ≃L[ℝ] (Fin 2 → ℝ)) {z w : ℂ} :
    latticeTorus e z = latticeTorus e w ↔ ∀ j, ∃ a : ℤ, e w j = e z j + a := by
  simp only [latticeTorus, Prod.ext_iff, Circle.exp_eq_exp, Fin.forall_fin_two]
  refine and_congr ?_ ?_ <;>
    exact ⟨fun ⟨a, ha⟩ => ⟨-a, mul_left_cancel₀ Real.two_pi_pos.ne' (by
      push_cast
      linear_combination -ha)⟩, fun ⟨a, ha⟩ => ⟨-a, by rw [ha]; push_cast; ring⟩⟩

/-- The plane covers the torus of a lattice. -/
theorem isCoveringMap_latticeTorus (e : ℂ ≃L[ℝ] (Fin 2 → ℝ)) :
    IsCoveringMap (latticeTorus e) :=
  (Circle.isCoveringMap_exp.prodMap Circle.isCoveringMap_exp).comp_homeomorph
    (e.toHomeomorph.trans (Homeomorph.finTwoArrow.trans
      ((Homeomorph.mulLeft₀ _ Real.two_pi_pos.ne').prodCongr
        (Homeomorph.mulLeft₀ _ Real.two_pi_pos.ne'))))

/-- Every point of the torus of a lattice is reached. -/
theorem surjective_latticeTorus (e : ℂ ≃L[ℝ] (Fin 2 → ℝ)) :
    Function.Surjective (latticeTorus e) := fun ⟨u, u'⟩ => by
  refine ⟨e.symm ![Complex.arg u / (2 * Real.pi), Complex.arg u' / (2 * Real.pi)], ?_⟩
  simp [latticeTorus, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]

/-- A map of the plane onto a Hausdorff space with the fibres of the torus of a lattice is a
covering, and its image is that torus. -/
theorem exists_homeomorph_latticeTorus {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {e : ℂ ≃L[ℝ] (Fin 2 → ℝ)} {F : ℂ → Y} (hF : Continuous F) (hs : Function.Surjective F)
    (hiff : ∀ z w, F z = F w ↔ latticeTorus e z = latticeTorus e w) :
    IsCoveringMap F ∧ Nonempty (Canon.Torus ≃ₜ Y) := by
  have hΘs := surjective_latticeTorus e
  let f : Canon.Torus → Y := fun t => F (Function.surjInv hΘs t)
  have hf : ∀ z, f (latticeTorus e z) = F z := fun z =>
    (hiff _ _).2 (Function.surjInv_eq hΘs _)
  have hfc : Continuous f :=
    ((isCoveringMap_latticeTorus e).isQuotientMap hΘs).continuous_iff.2
      (hF.congr fun z => (hf z).symm)
  have hfb : Function.Bijective f := by
    refine ⟨fun t t' he => ?_, fun y => ?_⟩
    · rw [← Function.surjInv_eq hΘs t, ← Function.surjInv_eq hΘs t']
      exact (hiff _ _).1 he
    · obtain ⟨z, rfl⟩ := hs y
      exact ⟨_, hf z⟩
  let φ := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb) hfc
  refine ⟨?_, ⟨φ⟩⟩
  rw [show F = φ ∘ latticeTorus e from funext fun z => (hf z).symm]
  exact (isCoveringMap_latticeTorus e).homeomorph_comp φ

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}
  {g : Fin k → SL(2, ℂ)} {α β : Fin k → ℂ} {m l : Fin k → S.Γ} {o : UpperHalfSpace}
  {C : Set (Fin 4 → ℝ)} {q : Set S.Γ → Fin 4 → ℝ}

/-- The elements that fix the label of a cusp are its translations. -/
theorem smul_eq_iff_exists_translation (hc : S.IsCuspCoordinates m l g α β)
    (h : IsDeveloped (lorentzRep.comp S.Γ.subtype) (distanceForm S.Γ o) timeForm futureCone C q)
    {i : Fin k} {A : Set S.Γ} (hA : A ∈ labels (distanceForm S.Γ o) '' C) {r : ℝ} (hr : r ≠ 0)
    (hq : q A = r • cuspVector (g i)) (hAl : labels (distanceForm S.Γ o) (cuspVector (g i)) = A)
    (γ : S.Γ) :
    γ • A = A ↔ ∃ a b : ℤ, ∀ p : UpperHalfSpace,
      γ.1 (g i • p) = g i • UpperHalfSpace.mk (p.z + (a * α i + b * β i)) p.t p.t_pos := by
  rw [← mem_closure_pair_iff_of_translation (hc.shift_meridian i) (hc.shift_longitude i)]
  constructor
  · intro hγ
    have hfix : lorentzRep γ.1 (cuspVector (g i)) = cuspVector (g i) := by
      have h1 := h.mark_map γ A hA
      rw [hγ, hq, map_smul] at h1
      exact (smul_right_injective _ hr h1).symm
    -- the heights are kept
    have hheight : ∀ p, ((g i)⁻¹ • γ.1 p).t = ((g i)⁻¹ • p).t := fun p => by
      have h1 := (isLabelSpace_lorentz S p).equivariant γ 1 (cuspVector (g i))
      rw [mul_one, show (lorentzRep.comp S.Γ.subtype) γ = lorentzRep γ.1 from rfl, hfix,
        distanceForm_cuspVector, distanceForm_cuspVector, one_div, one_div, inv_inj] at h1
      simpa using h1
    set p := UpperHalfSpace.mk 0 2 two_pos
    refine (hc.eq_of_nonempty i i γ.1 γ.2 ⟨γ.1 (g i • p), mem_image_of_mem _ ⟨p, by simp [p], rfl⟩,
      (g i)⁻¹ • γ.1 (g i • p), ?_, smul_inv_smul _ _⟩).2
    show 1 < ((g i)⁻¹ • γ.1 (g i • p)).t
    rw [hheight, inv_smul_smul]
    simp [p]
  · intro hγ
    obtain ⟨b, hb⟩ :=
      exists_translation_of_mem_closure (hc.shift_meridian i) (hc.shift_longitude i) hγ
    have hval : ∀ d : S.Γ, distanceForm S.Γ o d (lorentzRep γ.1 (cuspVector (g i))) =
        distanceForm S.Γ o d (cuspVector (g i)) := fun d => by
      have h1 := (isLabelSpace_lorentz S o).equivariant γ (γ⁻¹ * d) (cuspVector (g i))
      rw [mul_inv_cancel_left] at h1
      refine h1.trans ?_
      rw [distanceForm_cuspVector, distanceForm_cuspVector]
      have h2 := hb ((g i)⁻¹ • (γ⁻¹ * d : S.Γ).1 o)
      rw [smul_inv_smul, ← IsometryEquiv.mul_apply, ← Subgroup.coe_mul, mul_inv_cancel_left] at h2
      rw [h2, inv_smul_smul]
      rfl
    have hlab : labels (distanceForm S.Γ o) (lorentzRep γ.1 (cuspVector (g i))) =
        labels (distanceForm S.Γ o) (cuspVector (g i)) := by
      ext d
      simp only [mem_labels, hval]
    rw [show lorentzRep γ.1 = (lorentzRep.comp S.Γ.subtype) γ from rfl,
      (isLabelSpace_lorentz S o).labels_map, hAl] at hlab
    exact hlab

/-- **The chart of a level.**  The points where a cusp label weighs one half are a plane, and two
of them develop to one point when they differ by a lattice. -/
theorem exists_levelChart (hc : S.IsCuspCoordinates m l g α β)
    [Fintype (ChainOrbit (labels (distanceForm S.Γ o) '' C))]
    (h : IsDeveloped (lorentzRep.comp S.Γ.subtype) (distanceForm S.Γ o) timeForm futureCone C q)
    (hcusp : ∀ x ∈ C, x ∉ futureCone →
      ∃ i, ∃ γ : S.Γ, ∃ r : ℝ, x = r • lorentzRep γ.1 (cuspVector (g i)))
    {A₁ : Set S.Γ} (hA₁ : A₁ ∈ labels (distanceForm S.Γ o) '' C) (hA₁i : A₁.Infinite) :
    ∃ (e : ℂ ≃L[ℝ] (Fin 2 → ℝ)) (s : C(ℂ, Fin 4 → ℝ)),
      (∀ z, (s z ∈ C ∧ s z ∈ futureCone) ∧
        starWeight (distanceForm S.Γ o) timeForm C q A₁ (s z) = 1 / 2) ∧
      Function.Injective s ∧
      (∀ x, (x ∈ C ∧ x ∈ futureCone) →
        starWeight (distanceForm S.Γ o) timeForm C q A₁ x = 1 / 2 → ∃ z, s z = x) ∧
      ∀ z w, developedPoint (distanceForm S.Γ o) timeForm C q (s z) =
        developedPoint (distanceForm S.Γ o) timeForm C q (s w) ↔
          latticeTorus e z = latticeTorus e w := by
  let B := distanceForm S.Γ o
  set ρ := lorentzRep.comp S.Γ.subtype
  -- a translate of the label is that of the cusp itself
  obtain ⟨hnC, hnf⟩ := h.mark_mem hA₁ hA₁i
  obtain ⟨i, δ, r₁, hn⟩ := hcusp _ hnC hnf
  set A : Set S.Γ := δ⁻¹ • A₁ with hAdef
  have hAi : A.Infinite := hA₁i.smul_set
  have hA : A ∈ labels B '' C := h.family.smul_mem _ A₁ hA₁
  set cv := cuspVector (g i)
  obtain ⟨-, hcvc, -, hcv0⟩ := cuspVector_mem (g i)
  have hτcv : 0 < timeForm cv := h.labelSpace.time_pos _ hcvc hcv0
  have hr₁ : r₁ ≠ 0 := fun h0 => by
    have := h.time_eq _ hnC
    rw [hn, h0, zero_smul, map_zero] at this
    exact zero_ne_one this
  set r := timeForm (q A₁) * r₁
  have hr : r ≠ 0 := mul_ne_zero (h.mark_pos A₁ hA₁).ne' hr₁
  have hq : q A = r • cv := by
    have hq₁ : q A₁ = r • lorentzRep δ.1 cv := by
      conv_lhs => rw [← one_smul ℝ (q A₁), ← mul_inv_cancel₀ (h.mark_pos A₁ hA₁).ne', mul_smul, hn]
      rw [smul_smul]
    rw [hAdef, h.mark_map _ A₁ hA₁, hq₁, map_smul]
    congr 1
    show ρ δ⁻¹ (ρ δ cv) = cv
    rw [show ρ δ⁻¹ (ρ δ cv) = (ρ δ⁻¹ * ρ δ) cv from rfl, ← map_mul, inv_mul_cancel, map_one]
    rfl
  have hrpos : 0 < r := by
    have := h.mark_pos A hA
    rw [hq, map_smul, smul_eq_mul] at this
    exact pos_of_mul_pos_left this hτcv.le
  set n := (timeForm (q A))⁻¹ • q A with hndef
  have hAl : labels B cv = A := by
    obtain ⟨y, hy, hyA⟩ := hA
    have h1 := OrderDual.toDual.injective (h.labelling.mark y hy).2
    rw [OrderDual.ofDual_toDual, hyA, hq, smul_smul, labels_smul (mul_pos (inv_pos.2 (by
      simpa using mul_pos hrpos hτcv)) hrpos)] at h1
    exact h1
  have hstab := fun γ => smul_eq_iff_exists_translation hc h hA hr hq hAl γ
  -- the places of the level set fill an open set of the plane
  set ℓ := cuspHeight (g i)
  have hℓ : ℓ (q A) = 0 := by rw [hq, map_smul, (cuspHeight_cuspVector (g i)).1, smul_zero]
  have hℓf : ∀ w ∈ futureCone, 0 < ℓ w := fun w hw => cuspHeight_pos (g i) hw
  set e₀ : Fin 4 → ℝ := ![1, 0, 0, 0]
  have he₀ : e₀ ∈ futureCone := ⟨by simp [e₀, lorentz_apply], by simp [e₀]⟩
  obtain ⟨U, E, hU, hE⟩ := h.exists_starHomeomorph hℓ hℓf hA hAi he₀ (by simp [e₀, timeForm])
  let W := LinearMap.ker ℓ.toLinearMap ⊓ LinearMap.ker timeForm.toLinearMap
  let Z : W →ₗ[ℝ] ℂ := (cuspPlane (g i)).toLinearMap.comp W.subtype
  have hZcv : cuspPlane (g i) cv = 0 := (cuspHeight_cuspVector (g i)).2
  have hZbij : Function.Bijective Z := by
    refine ⟨(injective_iff_map_eq_zero Z).2 fun w hw => ?_, fun z => ?_⟩
    · obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 w.2
      set y := (lorentzRep (moebius (g i))).symm (w : Fin 4 → ℝ) with hy
      have hy0 : y 0 - y 3 = 0 := h1
      have hy12 : y 1 = 0 ∧ y 2 = 0 := by
        have : (y 1 : ℂ) + y 2 * Complex.I = 0 := by
          simpa [Z, cuspPlane, hy] using hw
        simpa [Complex.ext_iff] using this
      have hyv : y = y 0 • ![1, 0, 0, 1] := by
        funext j
        fin_cases j <;> simp [hy12.1, hy12.2]
        linarith
      have hwv : (w : Fin 4 → ℝ) = y 0 • cv := by
        rw [← (lorentzRep (moebius (g i))).apply_symm_apply (w : Fin 4 → ℝ), ← hy, hyv, map_smul]
        simp [cv, cuspVector]
      have hy00 : y 0 = 0 := by
        have h2' : timeForm (w : Fin 4 → ℝ) = 0 := h2
        rw [hwv, map_smul, smul_eq_mul, mul_eq_zero] at h2'
        exact h2'.resolve_right hτcv.ne'
      exact Subtype.ext (by rw [hwv, hy00, zero_smul]; rfl)
    · set y := lorentzRep (moebius (g i)) ![0, z.re, z.im, 0] with hy
      have hℓy : ℓ y = 0 := by simp [ℓ, hy, cuspHeight]
      refine ⟨⟨y - (timeForm y / timeForm cv) • cv, Submodule.mem_inf.2 ⟨?_, ?_⟩⟩, ?_⟩
      · show ℓ (y - (timeForm y / timeForm cv) • cv) = 0
        rw [map_sub, map_smul, hℓy, (cuspHeight_cuspVector (g i)).1, smul_zero, sub_zero]
      · show timeForm (y - (timeForm y / timeForm cv) • cv) = 0
        rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hτcv.ne', sub_self]
      · show cuspPlane (g i) (y - (timeForm y / timeForm cv) • cv) = z
        rw [map_sub, map_smul, hZcv, smul_zero, sub_zero]
        simp [hy, cuspPlane]
  let Ze : W ≃L[ℝ] ℂ := (LinearEquiv.ofBijective Z hZbij).toContinuousLinearEquiv
  set ζ := cuspCoordinate (g i)
  have hdir : ∀ x, cuspPlane (g i) (starDirection ℓ e₀ n x) = ζ x - ζ e₀ := fun x => by
    simp [starDirection, map_sub, map_smul, ℓ, ζ, cuspCoordinate, hndef, hq, hZcv]
  let D := cuspStar B timeForm futureCone C q A
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  set Ωset : Set ℂ := (fun z => z + ζ e₀) '' (Ze '' U)
  have hΩ : IsOpen Ωset := (Homeomorph.addRight (ζ e₀)).isOpenMap _ (Ze.toHomeomorph.isOpenMap _ hU)
  have hΩmem : ∀ x : D, ζ x.1 ∈ Ωset := fun x => by
    refine ⟨_, mem_image_of_mem _ (E x).1.2, ?_⟩
    show cuspPlane (g i) ((E x).1.1 : Fin 4 → ℝ) + ζ e₀ = ζ x.1
    rw [(hE x).1, hdir, sub_add_cancel]
  -- the stabiliser translates the places
  have hmove : ∀ {x}, x ∈ futureCone → ∀ (γ : S.Γ) (a b : ℤ), (∀ p : UpperHalfSpace,
      γ.1 (g i • p) = g i • UpperHalfSpace.mk (p.z + (a * α i + b * β i)) p.t p.t_pos) →
      ζ (actOnSlice ρ timeForm γ x) = ζ x + (a * α i + b * β i) := by
    intro x hx γ a b hγ
    have hpos : 0 < timeForm (ρ γ x) := by
      have hf := h.labelSpace.map_future γ x hx
      exact h.labelSpace.time_pos _ (_root_.subset_closure hf) fun h0 => by
        simpa [h0] using (show 0 < (ρ γ x) 0 from hf.2)
    rw [actOnSlice, show ζ = cuspCoordinate (g i) from rfl,
      cuspCoordinate_smul (g i) (inv_ne_zero hpos.ne')]
    exact cuspCoordinate_lorentzRep hγ hx
  let bas := basisOfLinearIndependentOfCardEqFinrank (hc.linearIndependent i)
    (by rw [Complex.finrank_real_complex]; rfl)
  let e : ℂ ≃L[ℝ] (Fin 2 → ℝ) := bas.equivFun.toContinuousLinearEquiv
  set Θ := latticeTorus e
  have heα : e (α i) = ![1, 0] ∧ e (β i) = ![0, 1] := by
    have hb : ∀ j, e (![α i, β i] j) = Pi.single j 1 := fun j => by
      show bas.equivFun _ = _
      rw [show ![α i, β i] j = bas j by simp [bas]]
      ext j'
      simp [Pi.single_apply, eq_comm]
    refine ⟨(hb 0).trans ?_, (hb 1).trans ?_⟩ <;> ext j <;> fin_cases j <;> simp
  have hsplit : ∀ a b : ℤ, e (a * α i + b * β i) = ![(a : ℝ), (b : ℝ)] := fun a b => by
    rw [map_add, show (a : ℂ) * α i = (a : ℝ) • α i by simp [Complex.real_smul],
      show (b : ℂ) * β i = (b : ℝ) • β i by simp [Complex.real_smul], map_smul, map_smul,
      heα.1, heα.2]
    ext j
    fin_cases j <;> simp
  have hΘeq : ∀ z w, Θ z = Θ w ↔ ∃ a b : ℤ, w = z + (a * α i + b * β i) := by
    intro z w
    rw [show Θ = latticeTorus e from rfl, latticeTorus_eq_iff, Fin.forall_fin_two]
    constructor
    · rintro ⟨⟨a, ha⟩, b, hb⟩
      refine ⟨a, b, e.injective ?_⟩
      rw [map_add, hsplit]
      ext j
      fin_cases j <;> simp [ha, hb]
    · rintro ⟨a, b, rfl⟩
      rw [map_add, hsplit]
      exact ⟨⟨a, by simp⟩, b, by simp⟩
  have hΘc : Continuous Θ := (isCoveringMap_latticeTorus e).continuous
  have hΘo : IsOpenMap Θ := (isCoveringMap_latticeTorus e).isOpenMap
  -- the open set is the whole plane
  obtain ⟨K, hK, hKsub, hKall⟩ := h.exists_isCompact_level hAi hA
  have hLD : ∀ {x}, (x ∈ C ∧ x ∈ futureCone) → starWeight B timeForm C q A x = 1 / 2 → x ∈ D :=
    fun hx hs => ⟨hx, by rw [hs]; norm_num⟩
  let s₀ : U → D := fun u => E.symm (u, ⟨1 / 2, hhalf⟩)
  have hs₀ : ∀ u : U, starWeight B timeForm C q A (s₀ u).1 = 1 / 2 ∧
      ζ (s₀ u).1 = Ze u.1 + ζ e₀ := fun u => by
    obtain ⟨h1, h2, -⟩ := hE (s₀ u)
    simp only [s₀, E.apply_symm_apply] at h1 h2
    refine ⟨h2.symm, ?_⟩
    show _ = cuspPlane (g i) (u.1 : Fin 4 → ℝ) + ζ e₀
    rw [h1, hdir, sub_add_cancel]
  have htrans : ∀ a b : ℤ, ∃ γ : S.Γ, γ • A = A ∧ ∀ p : UpperHalfSpace,
      γ.1 (g i • p) = g i • UpperHalfSpace.mk (p.z + (a * α i + b * β i)) p.t p.t_pos := by
    intro a b
    have hconj : (m i ^ a * l i ^ b : S.Γ).1 =
        moebius (g i) * translation (a * α i + b * β i) * (moebius (g i))⁻¹ := by
      rw [Subgroup.coe_mul, Subgroup.coe_zpow, Subgroup.coe_zpow,
        eq_conj_translation (hc.shift_meridian i), eq_conj_translation (hc.shift_longitude i),
        conj_zpow, conj_zpow, translation_zpow, translation_zpow, translation_add]
      group
    have hγ : ∀ p : UpperHalfSpace, (m i ^ a * l i ^ b : S.Γ).1 (g i • p) =
        g i • UpperHalfSpace.mk (p.z + (a * α i + b * β i)) p.t p.t_pos := fun p => by
      rw [hconj]
      change moebius (g i) (translation _ ((moebius (g i))⁻¹ (moebius (g i) p))) = _
      rw [show (moebius (g i))⁻¹ (moebius (g i) p) = p from (moebius (g i)).symm_apply_apply p]
      rfl
    exact ⟨_, (hstab _).2 ⟨a, b, hγ⟩, hγ⟩
  have hshift : ∀ (γ : S.Γ), γ • A = A → ∀ x : D, starWeight B timeForm C q A x.1 = 1 / 2 →
      actOnSlice ρ timeForm γ x.1 ∈ D ∧
        starWeight B timeForm C q A (actOnSlice ρ timeForm γ x.1) = 1 / 2 := by
    intro γ hγ x hx
    have hsw : starWeight B timeForm C q A (actOnSlice ρ timeForm γ x.1) = 1 / 2 := by
      have := h.starWeight_act (A := A) γ x.2.1.1
      rwa [hγ, hx] at this
    have hf := h.labelSpace.map_future γ x.1 x.2.1.2
    exact ⟨hLD ⟨h.act_mem _ _ x.2.1.1, h.labelSpace.smul_mem _ hf _ (inv_pos.2 hf.2)⟩ hsw, hsw⟩
  have hperiodic : ∀ z ∈ Ωset, ∀ w, Θ z = Θ w → w ∈ Ωset := by
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ w hw
    obtain ⟨hs, hz⟩ := hs₀ ⟨u, hu⟩
    obtain ⟨a, b, hab⟩ := (hΘeq _ _).1 hw
    obtain ⟨γ, hγA, hγ⟩ := htrans a b
    obtain ⟨hd, hsw⟩ := hshift γ hγA _ hs
    have := hΩmem ⟨_, hd⟩
    rwa [hmove (s₀ ⟨u, hu⟩).2.1.2 γ a b hγ, hz, ← hab] at this
  have hne : Ωset.Nonempty := by
    obtain ⟨y, hy, hypos⟩ := h.exists_starWeight_pos hA hAi
    exact ⟨_, hΩmem ⟨y, hy, hypos⟩⟩
  have hζc : ContinuousOn ζ K := fun x hx =>
    ((ℓ.continuous.continuousAt.inv₀ (hℓf x (hKsub hx).1.2).ne').smul
      (cuspPlane (g i)).continuous.continuousAt).continuousWithinAt
  have himage : Θ '' Ωset = (fun x => Θ (ζ x)) '' K := by
    refine Subset.antisymm ?_ (image_subset_iff.2 fun x hx => mem_image_of_mem _ ?_)
    · rintro _ ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
      obtain ⟨hs, hz⟩ := hs₀ ⟨u, hu⟩
      obtain ⟨y, hy, γ, hγA, hγy⟩ := hKall _ (s₀ ⟨u, hu⟩).2.1 hs
      obtain ⟨a, b, hab⟩ := (hstab γ).1 hγA
      refine ⟨y, hy, (hΘeq _ _).2 ⟨a, b, ?_⟩⟩
      show Ze u + ζ e₀ = _
      rw [← hz, ← hγy, hmove (hKsub hy).1.2 γ a b hab]
    · exact hΩmem ⟨x, hLD (hKsub hx).1 (hKsub hx).2⟩
  have hall : ∀ z, z ∈ Ωset := by
    have hcl : IsClosed (Θ '' Ωset) := himage ▸
      (hK.image_of_continuousOn (hΘc.comp_continuousOn hζc)).isClosed
    have huniv : Θ '' Ωset = univ :=
      IsClopen.eq_univ ⟨hcl, hΘo _ hΩ⟩ (hne.image Θ)
    intro z
    obtain ⟨w, hw, hwz⟩ := huniv.symm.subset (mem_univ (Θ z))
    exact hperiodic w hw z hwz
  have hUall : ∀ z : ℂ, Ze.symm (z - ζ e₀) ∈ U := fun z => by
    obtain ⟨_, ⟨u, hu, rfl⟩, hz⟩ := hall z
    rwa [← hz, add_sub_cancel_right, Ze.symm_apply_apply]
  -- the torus maps onto the link
  let s : ℂ → D := fun z => s₀ ⟨_, hUall z⟩
  have hsc : Continuous s := E.symm.continuous.comp
    (((Ze.symm.continuous.comp (continuous_id.sub continuous_const)).subtype_mk _).prodMk
      continuous_const)
  have hsz : ∀ z, starWeight B timeForm C q A (s z).1 = 1 / 2 ∧ ζ (s z).1 = z := fun z => by
    obtain ⟨hs, hz⟩ := hs₀ ⟨_, hUall z⟩
    exact ⟨hs, hz.trans (by rw [Ze.apply_symm_apply, sub_add_cancel])⟩
  have hinj : ∀ x : D, starWeight B timeForm C q A x.1 = 1 / 2 → s (ζ x.1) = x := fun x hx => by
    refine E.injective
      (Eq.trans (E.apply_symm_apply _) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)))
    · refine Ze.injective ?_
      show Ze (Ze.symm (ζ x.1 - ζ e₀)) = cuspPlane (g i) ((E x).1.1 : Fin 4 → ℝ)
      rw [Ze.apply_symm_apply, (hE x).1, hdir]
    · show (1 / 2 : ℝ) = _
      rw [(hE x).2.1, hx]
  have hfiber : ∀ z w, developedPoint B timeForm C q (s z).1 =
      developedPoint B timeForm C q (s w).1 ↔ Θ z = Θ w := by
    intro z w
    rw [hΘeq]
    refine (h.developedPoint_eq_iff (s z).2.1.1 (s w).2.1.1).trans ⟨?_, ?_⟩
    · rintro ⟨γ, hγ⟩
      have hγA : γ • A = A := (h.eq_of_starWeight_pos (s w).2.1.1 hA hAi hAi.smul_set (s w).2.2 (by
        rw [← hγ, h.starWeight_act γ (s z).2.1.1]
        exact (s z).2.2)).symm
      obtain ⟨a, b, hab⟩ := (hstab γ).1 hγA
      refine ⟨a, b, ?_⟩
      rw [← (hsz w).2, ← hγ, hmove (s z).2.1.2 γ a b hab, (hsz z).2]
    · rintro ⟨a, b, hab⟩
      obtain ⟨γ, hγA, hγ⟩ := htrans a b
      obtain ⟨hd, hsw⟩ := hshift γ hγA _ (hsz z).1
      refine ⟨γ, ?_⟩
      have h4 := congrArg Subtype.val (hinj ⟨_, hd⟩ hsw)
      rwa [hmove (s z).2.1.2 γ a b hγ, (hsz z).2, ← hab, eq_comm] at h4
  -- back to the label itself
  have hfut : ∀ (γ : S.Γ) {x}, x ∈ C → x ∈ futureCone →
      actOnSlice ρ timeForm γ x ∈ C ∧ actOnSlice ρ timeForm γ x ∈ futureCone := fun γ x hx hxf =>
    ⟨h.act_mem _ x hx, h.labelSpace.smul_mem _ (h.labelSpace.map_future γ x hxf) _
      (inv_pos.2 (h.labelSpace.map_future γ x hxf).2)⟩
  have hback : ∀ (γ : S.Γ) {x}, x ∈ C →
      actOnSlice ρ timeForm γ⁻¹ (actOnSlice ρ timeForm γ x) = x := fun γ x hx => by
    rw [← h.act_mul hx, inv_mul_cancel, h.act_one hx]
  let sδ : C(ℂ, Fin 4 → ℝ) := ⟨fun z => actOnSlice ρ timeForm δ (s z).1, by
    have hl : Continuous fun z => ρ δ (s z).1 :=
      (ρ δ).continuous.comp (continuous_subtype_val.comp hsc)
    exact ((timeForm.continuous.comp hl).inv₀
      fun z => (h.labelSpace.map_future δ _ (s z).2.1.2).2.ne').smul hl⟩
  refine ⟨e, sδ, fun z => ⟨hfut δ (s z).2.1.1 (s z).2.1.2, ?_⟩, fun z w hzw => ?_, ?_, ?_⟩
  · have := h.starWeight_act (A := A) δ (s z).2.1.1
    rwa [hAdef, smul_inv_smul, ← hAdef, (hsz z).1] at this
  · have h5 := congrArg (actOnSlice ρ timeForm δ⁻¹) hzw
    have h6 : (s z).1 = (s w).1 :=
      (hback δ (s z).2.1.1).symm.trans (h5.trans (hback δ (s w).2.1.1))
    rw [← (hsz z).2, h6, (hsz w).2]
  · rintro x ⟨hx, hxf⟩ hxw
    have hsw : starWeight B timeForm C q A (actOnSlice ρ timeForm δ⁻¹ x) = 1 / 2 :=
      (h.starWeight_act (A := A₁) δ⁻¹ hx).trans hxw
    refine ⟨ζ (actOnSlice ρ timeForm δ⁻¹ x), ?_⟩
    show actOnSlice ρ timeForm δ (s _).1 = x
    rw [show s (ζ (actOnSlice ρ timeForm δ⁻¹ x)) = ⟨_, hLD (hfut δ⁻¹ hx hxf) hsw⟩ from
      hinj ⟨_, hLD (hfut δ⁻¹ hx hxf) hsw⟩ hsw]
    simpa using hback δ⁻¹ hx
  · intro z w
    show developedPoint B timeForm C q (actOnSlice ρ timeForm δ (s z).1) =
      developedPoint B timeForm C q (actOnSlice ρ timeForm δ (s w).1) ↔ _
    rw [h.developedPoint_act (s z).2.1.1, h.developedPoint_act (s w).2.1.1]
    exact hfiber z w

/-- **The link of a cusp is a torus.** -/
theorem exists_torus_cuspLink (hc : S.IsCuspCoordinates m l g α β)
    [Fintype (ChainOrbit (labels (distanceForm S.Γ o) '' C))]
    (h : IsDeveloped (lorentzRep.comp S.Γ.subtype) (distanceForm S.Γ o) timeForm futureCone C q)
    (hcusp : ∀ x ∈ C, x ∉ futureCone →
      ∃ i, ∃ γ : S.Γ, ∃ r : ℝ, x = r • lorentzRep γ.1 (cuspVector (g i)))
    (v : ChainOrbit (labels (distanceForm S.Γ o) '' C)) (hv : IsCuspVertex v) :
    Nonempty
      (Canon.Torus ≃ₜ cuspLink (chainComplex (labels (distanceForm S.Γ o) '' C)) v (1 / 2)) := by
  obtain ⟨c, rfl, hcinf⟩ := hv
  obtain ⟨A, hAi, hcA⟩ := h.family.eq_singleton_of_forall_infinite hcinf
  have hA : A ∈ labels (distanceForm S.Γ o) '' C :=
    c.2.2.1 (by rw [hcA]; exact Finset.mem_singleton_self A)
  obtain ⟨e, s, hs, -, hsurj, hiff⟩ := exists_levelChart hc h hcusp hA hAi
  let F : ℂ → cuspLink (chainComplex (labels (distanceForm S.Γ o) '' C)) c.orbit (1 / 2) :=
    fun z => ⟨developedPoint (distanceForm S.Γ o) timeForm C q (s z),
      (h.markWeight_spec (hs z).1.1).1.modelPoint_mem,
      (h.developedPoint_orbit (hs z).1.1 (by rw [(hs z).2]; norm_num) hcA).trans (hs z).2⟩
  refine (exists_homeomorph_latticeTorus (e := e) (F := F)
    (Continuous.subtype_mk
      (h.continuousOn_developedPoint.comp_continuous s.continuous fun z => (hs z).1) _)
    (fun y => ?_) fun z w => Subtype.ext_iff.trans (hiff z w)).2
  obtain ⟨x, hx, hxw, hxy⟩ := h.exists_mem_level hAi hcA y.2
  obtain ⟨z, rfl⟩ := hsurj x hx hxw
  exact ⟨z, Subtype.ext hxy⟩

end LowDimensionalTopology.Tower
