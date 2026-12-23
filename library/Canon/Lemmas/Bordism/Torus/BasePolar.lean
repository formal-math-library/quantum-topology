import Canon.Lemmas.Bordism.Torus.BasePlane

/-!
# Polar coordinates on the plane factor

On `B × ℝ²` the squared distance `S` from a point of the plane and the direction identify the part
away from that point with part of `B × S¹ × ℝ`, the last coordinate being `S - L`.  A cell whose
second function depends on `S` only corresponds to a cell on `B × S¹ × ℝ`.

## Main definitions

* `HigherBord.Torus.polarRadius`: the radius, smooth at all values.
* `HigherBord.Torus.polarParam`, `HigherBord.Torus.polarChart`: the coordinates.
* `HigherBord.Torus.polarStr`: a structure in these coordinates.

## Main results

* `HigherBord.Torus.piZero_mk_cell_polarStr`: the correspondence of the cells.
-/

noncomputable section

open Bundle Set Function CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
open scoped ContDiff

namespace HigherBord.Torus

variable {κ : Type} {b : κ → ℕ}

/-- The radius at squared distance `r`, exact where `μ r ≥ 1/8`. -/
def polarRadius (μ r : ℝ) : ℝ := √(liftPos (μ * r)) / √μ

/-- The radius is positive. -/
theorem polarRadius_pos {μ : ℝ} (hμ : 0 < μ) (r : ℝ) : 0 < polarRadius μ r :=
  div_pos (Real.sqrt_pos.2 (liftPos_pos _)) (Real.sqrt_pos.2 hμ)

/-- The radius is smooth. -/
theorem contDiff_polarRadius (μ : ℝ) : ContDiff ℝ ∞ (polarRadius μ) :=
  (contDiff_sqrt_liftPos.comp (contDiff_const.mul contDiff_id)).div_const _

/-- The square of the radius. -/
theorem polarRadius_sq {μ : ℝ} (hμ : 0 < μ) {r : ℝ} (h : 1 / 8 ≤ μ * r) :
    polarRadius μ r ^ 2 = r := by
  rw [polarRadius, div_pow, Real.sq_sqrt (liftPos_pos _).le, liftPos_of_le h,
    Real.sq_sqrt hμ.le, mul_div_cancel_left₀ _ hμ.ne']

/-- The direction of a point of the product with a circle. -/
abbrev polarDir (z : LineSpace (sphereDims b 1)) : Fin (1 + 1) → ℝ := z.1 none

/-- The point of the plane factor with given polar coordinates. -/
def polarParam (q : Fin (1 + 1) → ℝ) (L μ : ℝ) (z : LineSpace (sphereDims b 1)) : PlaneSpace b :=
  (fun i => z.1 (some i), q + polarRadius μ (z.2 + L) • polarDir z)

/-- The polar coordinates of a point. -/
def polarChart (q : Fin (1 + 1) → ℝ) (L μ : ℝ) (v : PlaneSpace b) : LineSpace (sphereDims b 1) :=
  (fun o => match o with
    | none => (polarRadius μ (sumSq (v.2 - q)))⁻¹ • (v.2 - q)
    | some i => v.1 i, sumSq (v.2 - q) - L)

variable [Fintype κ]

/-- The parametrisation is smooth. -/
theorem contDiff_polarParam (q : Fin (1 + 1) → ℝ) (L μ : ℝ) :
    ContDiff ℝ ∞ (polarParam (b := b) q L μ) := by
  refine ((contDiff_pi (F' := fun i : κ => Fin (b i + 1) → ℝ)).2 fun i => ?_).prodMk
    (contDiff_const.add ((((contDiff_polarRadius μ).comp
      (contDiff_snd.add contDiff_const)).smul (?_ : ContDiff ℝ ∞ (polarDir (b := b))))))
  · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun o => Fin (sphereDims b 1 o + 1) → ℝ)
      (some i)).comp (ContinuousLinearMap.fst ℝ _ ℝ)).contDiff (𝕜 := ℝ)
  · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun o => Fin (sphereDims b 1 o + 1) → ℝ)
      none).comp (ContinuousLinearMap.fst ℝ _ ℝ)).contDiff (𝕜 := ℝ)

/-- The coordinates are smooth. -/
theorem contDiff_polarChart (q : Fin (1 + 1) → ℝ) (L : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ ∞ (polarChart (b := b) q L μ) := by
  have h : ContDiff ℝ ∞ fun v : PlaneSpace b => sumSq (v.2 - q) :=
    contDiff_sumSq.comp (contDiff_snd.sub contDiff_const)
  refine (contDiff_pi.2 fun o => ?_).prodMk (h.sub contDiff_const)
  rcases o with _ | i
  · exact (((contDiff_polarRadius μ).comp h).inv fun v => (polarRadius_pos hμ _).ne').smul
      (contDiff_snd.sub contDiff_const)
  · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun i : κ => Fin (b i + 1) → ℝ) i).comp
      (ContinuousLinearMap.fst ℝ _ (Fin (1 + 1) → ℝ))).contDiff (𝕜 := ℝ)

/-- The points whose squared distance from the centre is not too small for the coordinates. -/
def polarDomain (b : κ → ℕ) (L μ : ℝ) : Set (LineSpace (sphereDims b 1)) :=
  {z | 1 / 8 < μ * (z.2 + L)}

/-- A retraction to the part where the coordinates are exact. -/
def polarClamp (L μ : ℝ) (z : LineSpace (sphereDims b 1)) : LineSpace (sphereDims b 1) :=
  (z.1, max z.2 (1 / (4 * μ) - L))

variable {q : Fin (1 + 1) → ℝ} {L μ : ℝ}

omit [Fintype κ] in
/-- The squared distance from the centre in polar coordinates. -/
theorem sumSq_polarParam (hμ : 0 < μ) {z : LineSpace (sphereDims b 1)}
    (hz : z.1 ∈ sphereProd (sphereDims b 1)) (h : 1 / 8 ≤ μ * (z.2 + L)) :
    sumSq ((polarParam q L μ z).2 - q) = z.2 + L := by
  show sumSq (q + polarRadius μ (z.2 + L) • polarDir z - q) = z.2 + L
  rw [add_sub_cancel_left, sumSq_smul, polarRadius_sq hμ h,
    show sumSq (polarDir z) = 1 from hz none, mul_one]

omit [Fintype κ] in
/-- The chart takes the coordinates back. -/
theorem leftInvOn_polarChart (q : Fin (1 + 1) → ℝ) (L : ℝ) (hμ : 0 < μ) :
    LeftInvOn (polarChart q L μ) (polarParam (b := b) q L μ)
      ((sphereProd (sphereDims b 1) ×ˢ univ) ∩ polarDomain b L μ) := fun z hz => by
  have h8 : 1 / 8 < μ * (z.2 + L) := hz.2
  have e := sumSq_polarParam (q := q) hμ hz.1.1 h8.le
  refine Prod.ext (funext fun o => ?_) ?_
  · rcases o with _ | i
    · show (polarRadius μ (sumSq ((polarParam q L μ z).2 - q)))⁻¹ • ((polarParam q L μ z).2 - q) =
        polarDir z
      rw [e, show (polarParam q L μ z).2 - q = polarRadius μ (z.2 + L) • polarDir z from
        add_sub_cancel_left q _, smul_smul, inv_mul_cancel₀ (polarRadius_pos hμ _).ne', one_smul]
    · rfl
  · show sumSq ((polarParam q L μ z).2 - q) - L = z.2
    rw [e, add_sub_cancel_right]

omit [Fintype κ] in
/-- The retraction leads to the domain. -/
theorem polarClamp_mem (hμ : 0 < μ) {z : LineSpace (sphereDims b 1)}
    (hz : z ∈ sphereProd (sphereDims b 1) ×ˢ (univ : Set ℝ)) :
    polarClamp L μ z ∈ (sphereProd (sphereDims b 1) ×ˢ univ) ∩ polarDomain b L μ := by
  refine ⟨⟨hz.1, mem_univ _⟩, ?_⟩
  show 1 / 8 < μ * (max z.2 (1 / (4 * μ) - L) + L)
  have h1 : μ * (1 / (4 * μ) - L + L) ≤ μ * (max z.2 (1 / (4 * μ) - L) + L) :=
    mul_le_mul_of_nonneg_left (add_le_add (le_max_right _ _) le_rfl) hμ.le
  rw [sub_add_cancel, show μ * (1 / (4 * μ)) = 1 / 4 by field_simp] at h1
  linarith

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {n p r : ℕ}

/-- The product of the spheres, a circle and a line has the dimension of the product with the
plane. -/
theorem isSubmanifold_sphereDims_line (hn : n = ∑ i, b i + 2) :
    IsSubmanifold n (sphereProd (sphereDims b 1) ×ˢ (univ : Set ℝ)) := by
  have h := isSubmanifold_sphereProd (W := ℝ) (sphereDims b 1)
  rwa [Fintype.sum_option, Module.finrank_self, show sphereDims b 1 none +
    ∑ i, sphereDims b 1 (some i) + 1 = n from (by omega : 1 + ∑ i, b i + 1 = n)] at h

/-- **A structure on the product with the plane in polar coordinates** round the point `q`. -/
def polarStr (N : StructuredSubset F E n (PlaneSpace b)) (hN : N.carrier = sphereProd b ×ˢ univ)
    (hn : n = ∑ i, b i + 2) (q : Fin (1 + 1) → ℝ) (L : ℝ) (hμ : 0 < μ) :
    StructuredSubset F E n (LineSpace (sphereDims b 1)) :=
  N.pullChart (isSubmanifold_sphereDims_line hn) (contDiff_polarParam q L μ)
    (contDiff_polarChart q L hμ) (O := polarDomain b L μ)
    (isOpen_lt continuous_const (continuous_const.mul (continuous_snd.add continuous_const)))
    (fun z hz => hN ▸ ⟨fun i => hz.1.1 (some i), mem_univ _⟩) (leftInvOn_polarChart q L hμ)
    (ψ := polarClamp L μ) (continuous_fst.prodMk (continuous_snd.max continuous_const))
    (fun _ hz => polarClamp_mem hμ hz) fun _ hz => by
      ext u
      exact (mem_tangentSpace_sphereProd (z := polarClamp L μ _) hz.1).trans
        (mem_tangentSpace_sphereProd hz.1).symm

variable [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- **Cells round a point of the plane are cells on the product with a circle.** -/
theorem piZero_mk_cell_polarStr (N : StructuredSubset F E n (PlaneSpace b))
    (hN : N.carrier = sphereProd b ×ˢ univ) (hn : n = ∑ i, b i + 2) {q : Fin (1 + 1) → ℝ}
    {L μ : ℝ} (hμ : 0 < μ) {s : PlaneSpace b → ℝ} (hs : ContDiff ℝ ∞ s)
    {τ : (Fin (1 + 1) → ℝ) → ℝ} (hτ : ContDiff ℝ ∞ τ) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    {I : Cuts r p} {U K : Set ℝ} (hU : IsOpen U) (hK : IsClosed K)
    (hKU : K ⊆ U) (hKμ : ∀ w ∈ K, 1 / 3 ≤ μ * (w + L))
    (hστ : ∀ x, 1 / 4 < μ * sumSq (x - q) → sumSq (x - q) - L ∈ U →
      τ x = σ (sumSq (x - q) - L))
    (hw : ∀ w, I.left 1 0 < σ w → σ w < I.right 1 (Fin.last _) → w ∈ K)
    (hx : ∀ x, I.left 1 0 < τ x → τ x < I.right 1 (Fin.last _) → sumSq (x - q) - L ∈ K)
    (h : N.Fits (planeFun s τ) I)
    (h' : (polarStr N hN hn q L hμ).Fits (fun z => ![s (polarParam q L μ z), σ z.2]) I) :
    SSet.π₀.mk ((polarStr N hN hn q L hμ).cell (fun z => ![s (polarParam q L μ z), σ z.2])
        (contDiff_pi.2 (Fin.forall_fin_two.2
          ⟨hs.comp (contDiff_polarParam q L μ), hσ.comp contDiff_snd⟩)) I h') =
      SSet.π₀.mk (N.cell (planeFun s τ) (contDiff_planeFun hs hτ) I h) := by
  have hc : Continuous fun z : LineSpace (sphereDims b 1) => μ * (z.2 + L) :=
    continuous_const.mul (continuous_snd.add continuous_const)
  have hS : Continuous fun v : PlaneSpace b => sumSq (v.2 - q) :=
    contDiff_sumSq.continuous.comp (continuous_snd.sub continuous_const)
  refine StructuredSubset.piZero_mk_cell_pullChart N _ _ _ _ _ _ _ _ _
    (O₁ := {z : LineSpace (sphereDims b 1) | 1 / 4 < μ * (z.2 + L) ∧ z.2 ∈ U})
    ((isOpen_lt continuous_const hc).inter (hU.preimage continuous_snd)) ?_
    (O₂ := {v : PlaneSpace b | 1 / 4 < μ * sumSq (v.2 - q) ∧ sumSq (v.2 - q) - L ∈ U})
    ((isOpen_lt continuous_const (continuous_const.mul hS)).inter
      (hU.preimage (hS.sub continuous_const))) ?_ ?_ ?_ (contDiff_planeFun hs hτ) _ ?_
    (K₁ := {z : LineSpace (sphereDims b 1) | z.2 ∈ K}) (hK.preimage continuous_snd)
    (fun z hz => ⟨lt_of_lt_of_le (by norm_num) (hKμ _ hz), hKU hz⟩)
    (fun z _ hb => hw _ (hb 1).1 (hb 1).2)
    (K₂ := {v : PlaneSpace b | sumSq (v.2 - q) - L ∈ K}) (hK.preimage (hS.sub continuous_const))
    (fun v hv => ?_) (fun v _ hb => hx _ (hb 1).1 (hb 1).2) h h'
  · intro z hz
    have h4 : 1 / 4 < μ * (z.2 + L) := hz.2.1
    refine Prod.ext rfl (max_eq_left ?_)
    have h5 : 1 / (4 * μ) < z.2 + L := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    linarith
  · intro z hz
    have h4 : 1 / 4 < μ * (z.2 + L) := hz.2.1
    have e := sumSq_polarParam (q := q) (L := L) hμ hz.1.1 (by linarith)
    refine ⟨hN ▸ ⟨fun i => hz.1.1 (some i), mem_univ _⟩, ?_, ?_⟩
    · rwa [e]
    · show sumSq ((polarParam q L μ z).2 - q) - L ∈ U
      rw [e, add_sub_cancel_right]
      exact hz.2.2
  · intro v hv
    have h4 : 1 / 4 < μ * sumSq (v.2 - q) := hv.2.1
    refine ⟨⟨?_, mem_univ _⟩, show 1 / 4 < μ * (sumSq (v.2 - q) - L + L) by rwa [sub_add_cancel],
      hv.2.2⟩
    rintro (_ | i)
    · show sumSq ((polarRadius μ (sumSq (v.2 - q)))⁻¹ • (v.2 - q)) = 1
      rw [sumSq_smul, inv_pow, polarRadius_sq hμ (by linarith),
        inv_mul_cancel₀ (fun h0 => by rw [h0, mul_zero] at h4; norm_num at h4)]
    · exact (hN ▸ hv.1 : v ∈ sphereProd b ×ˢ univ).1 i
  · intro v hv
    refine Prod.ext rfl ?_
    show q + polarRadius μ (sumSq (v.2 - q) - L + L) •
      (polarRadius μ (sumSq (v.2 - q)))⁻¹ • (v.2 - q) = v.2
    rw [sub_add_cancel, smul_smul, mul_inv_cancel₀ (polarRadius_pos hμ _).ne', one_smul,
      add_sub_cancel]
  · intro z hz
    have h4 : 1 / 4 < μ * (z.2 + L) := hz.2.1
    have e := sumSq_polarParam (q := q) (L := L) hμ hz.1.1 (by linarith)
    show planeFun s τ (polarParam q L μ z) = ![s (polarParam q L μ z), σ z.2]
    rw [planeFun, hστ _ (by rwa [e]) (by rw [e, add_sub_cancel_right]; exact hz.2.2), e,
      add_sub_cancel_right]
  · refine ⟨?_, hKU hv⟩
    have := hKμ _ hv
    rw [sub_add_cancel] at this
    linarith

end HigherBord.Torus
