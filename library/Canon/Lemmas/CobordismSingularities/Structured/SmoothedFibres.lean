import Canon.CobordismSingularities.Structured.SmoothedFibres
import Canon.Lemmas.Bordism.Higher.PBordSimplex
import Canon.Lemmas.Bordism.Higher.TangentSpace

/-!
# Moved fibres under restriction and rotation of the frames

Restriction takes preimages, and a rotation of the frames only turns the components of the
vectors in the last directions, which take every value, so moved fibres that form a simplex of
closed bordisms along a family of frames form one along its restrictions and rotations.

## Main results

* `CobordismSingularities.StructuredSingularityDatum.isTuple_smoothedCylinder_spatial`,
  `CobordismSingularities.StructuredSingularityDatum.isTuple_smoothedCylinder_smul`: the two
  closure properties.
-/

open CategoryTheory Bundle HigherBord Function Matrix Filter
open scoped Topology

namespace CobordismSingularities

variable {n k l l' : ℕ}

/-- The matrix `g` acting on the components of a time vector in the directions greater than `k`,
the others being kept. -/
def timeRotation (k : ℕ) (g : orthogonalGroup (Fin (n - (k + 1))) ℝ) :
    (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ where
  toFun u d := if h : k < (d : ℕ) then
      (g.1 *ᵥ fun e : Fin (n - (k + 1)) => u ⟨(e : ℕ) + (k + 1), by omega⟩)
        ⟨(d : ℕ) - (k + 1), by omega⟩
    else u d
  map_add' u u' := funext fun d => by
    simp only [Pi.add_apply]
    split_ifs
    · exact congrFun (Matrix.mulVec_add _ _ _) _
    · rfl
  map_smul' a u := funext fun d => by
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs
    · exact congrFun (g.1.mulVec_smul a fun e : Fin (n - (k + 1)) =>
        u ⟨(e : ℕ) + (k + 1), by omega⟩) _
    · rfl

/-- The first directions are kept. -/
theorem timeRotation_of_le (g : orthogonalGroup (Fin (n - (k + 1))) ℝ) (u : Fin n → ℝ)
    {d : Fin n} (hd : (d : ℕ) ≤ k) : timeRotation k g u d = u d :=
  dif_neg (not_lt.2 hd)

/-- On the box components of the vectors of a link the matrix acts on the frame coordinates. -/
theorem timeRotation_linkDirection (g : orthogonalGroup (Fin (n - (k + 1))) ℝ) (b : ℝ)
    (v : EuclideanSpace ℝ (Fin (n - (k + 1)))) :
    timeRotation k g (linkDirection n k b v) =
      linkDirection n k b (WithLp.toLp 2 (g.1 *ᵥ v.ofLp)) := by
  funext d
  simp only [timeRotation, LinearMap.coe_mk, AddHom.coe_mk, linkDirection]
  split_ifs with h
  · refine congrFun (congrArg _ (funext fun e => ?_)) _
    simp [show k < (e : ℕ) + (k + 1) by omega]
  all_goals rfl

/-- Rotations compose. -/
theorem timeRotation_mul (g g' : orthogonalGroup (Fin (n - (k + 1))) ℝ) (u : Fin n → ℝ) :
    timeRotation k (g * g') u = timeRotation k g (timeRotation k g' u) := by
  funext d
  simp only [timeRotation, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with h
  · rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
    refine congrFun (congrArg _ (funext fun e => ?_)) _
    simp [show k < (e : ℕ) + (k + 1) by omega]
  · rfl

/-- The identity rotates nothing. -/
theorem timeRotation_one (u : Fin n → ℝ) :
    timeRotation k (1 : orthogonalGroup (Fin (n - (k + 1))) ℝ) u = u := by
  funext d
  simp only [timeRotation, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with h
  · rw [OneMemClass.coe_one, Matrix.one_mulVec]
    exact congrArg u (Fin.ext (by simp only; omega))
  · rfl

/-- The rotated vector depends continuously on the matrix and the vector. -/
theorem continuous_timeRotation :
    Continuous fun p : orthogonalGroup (Fin (n - (k + 1))) ℝ × (Fin n → ℝ) =>
      timeRotation k p.1 p.2 := by
  refine continuous_pi fun d => ?_
  simp only [timeRotation, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h : k < (d : ℕ)
  · simp only [dif_pos h]
    exact (continuous_apply (A := fun _ : Fin (n - (k + 1)) => ℝ) ⟨(d : ℕ) - (k + 1), _⟩).comp
      ((continuous_subtype_val.comp continuous_fst).matrix_mulVec
        (continuous_pi fun e => (continuous_apply _).comp continuous_snd))
  · simp only [dif_neg h]
    exact (continuous_apply _).comp continuous_snd

namespace StructuredSingularityDatum

variable {X : StructuredSingularityDatum n (k + 1)} {β : C(ExtSimplex l, X.TopFrame)}
  {S : SmoothingGraph k l}

/-- The vectors of a moved fibre have no component in the first `k` directions. -/
theorem smoothedCylinder_time_eq_zero {j : Fin (k + 1)}
    {z : X.below.toStructuredShape.Graph j l} (hz : z ∈ X.smoothedCylinder β S j) {d : Fin n}
    (hd : (d : ℕ) < k) : z.1.2.2 d = 0 := by
  obtain ⟨-, -, e, -, b, v, hbv, -⟩ := hz
  rw [hbv, linkDirection, dif_neg (by omega), if_neg (by omega)]

/-- The moved fibres do not depend on the times of the last directions. -/
theorem smoothedCylinder_time {j : Fin (k + 1)} {z : X.below.toStructuredShape.Graph j l}
    (hz : z ∈ X.smoothedCylinder β S j) {t : Fin n → ℝ}
    (hbox : ((t, z.1.1.2.2) : (Fin n → ℝ) × ExtSimplex l) ∈ boxFamily (linkIntervalsOver n k l))
    (ht : ∀ d : Fin n, (d : ℕ) < k → t d = 1 / 2) :
    ((((z.1.1.1, t, z.1.1.2.2), z.1.2), z.2) : X.below.toStructuredShape.Graph j l) ∈
      X.smoothedCylinder β S j :=
  ⟨hbox, ht, hz.2.2⟩

/-- The identifications inside the moved fibres do not depend on the components of the vectors
in the last directions. -/
theorem smoothedWalls_time {i : Fin k} {j : Fin ((i : ℕ) + 1)} {w : WallGraph n l}
    (hw : w ∈ X.smoothedWalls β S i j) {u : Fin n → ℝ}
    (hu : ∀ d : Fin n, (d : ℕ) < k → u d = 0) :
    (((w.1.1.1, w.1.1.2.1, u), w.1.2), w.2) ∈ X.smoothedWalls β S i j :=
  ⟨hw.1, fun d hd => ⟨(hw.2.1 d hd).1, hu d hd⟩, hw.2.2⟩

/-- At a point of moved fibres that form a bordism every component in the last directions
completes a vector, with an image over the same label. -/
theorem exists_mem_time_vector_of_isBundleStratum {j : Fin (k + 1)}
    (hS : IsBundleStratum (K := fun d => (morphismIndex n k d).len) (k - (j : ℕ))
      (linkIntervalsOver n k l) fun _ : Fin 1 => X.smoothedCylinder β S j)
    {z : X.below.toStructuredShape.Graph j l} (hz : z ∈ X.smoothedCylinder β S j)
    {u : Fin n → ℝ} (hu : ∀ d : Fin n, (d : ℕ) < k → u d = 0) :
    ∃ y : (X.below.bundle j).Total, y.proj = z.2.proj ∧
      (((z.1.1, z.1.2.1, u), y) : X.below.toStructuredShape.Graph j l) ∈
        X.smoothedCylinder β S j := by
  obtain ⟨r, σ, -, hσ⟩ := hS
  obtain ⟨hI, -, F, -, hlin, hG⟩ := hσ 0
  change X.smoothedCylinder β S j = _ at hG
  have hz' := hz
  rw [hG] at hz'
  obtain ⟨⟨⟨x, v⟩, ⟨hx, hv⟩, hpos⟩, rfl⟩ := hz'
  obtain ⟨a, e, he⟩ := hlin x hx hpos
  let Γ : cornerBundle (σ 0).M (k - (j : ℕ)) → X.below.toStructuredShape.Graph j l :=
    fun q => ((q.1.1.toInf, (extendZero r q.1.2.1, q.1.2.2)), F q)
  have hmem : ∀ q, Γ q ∈ X.smoothedCylinder β S j := fun q => hG ▸ ⟨q, rfl⟩
  obtain ⟨-, hhalf, -⟩ := hmem ⟨(x, v), ⟨hx, hv⟩, hpos⟩
  have hv0 : ∀ d : Fin n, (d : ℕ) < k → v.2 d = 0 := fun d hd =>
    smoothedCylinder_time_eq_zero (hmem ⟨(x, v), ⟨hx, hv⟩, hpos⟩) hd
  let w : Fin n → ℝ := u - v.2
  have hw0 : ∀ d : Fin n, (d : ℕ) < k → w d = 0 := fun d hd => by simp [w, hu d hd, hv0 d hd]
  obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box r (σ 0).I
  have hw : ((0, w) : (Fin r → ℝ) × (Fin n → ℝ)) ∈ verticalSpace (σ 0).M x := by
    let γ : ℝ → Ambient r n l := fun h => x.toAmbient + h • ((0, w, 0) : Ambient r n l)
    have hγ : HasDerivAt γ ((0, w, 0) : Ambient r n l) 0 := by
      simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const
        ((0, w, 0) : Ambient r n l)).const_add x.toAmbient
    have hγ₀ : γ 0 = x.toAmbient :=
      (congrArg (x.toAmbient + ·) (zero_smul ℝ _)).trans (add_zero _)
    refine mem_tangentSpace_of_hasDerivAt hγ hγ₀ ?_
    have hγc : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    filter_upwards [(hWo.preimage hγc).mem_nhds
      (show (0 : ℝ) ∈ γ ⁻¹' W from
        show γ 0 ∈ W from hγ₀.symm ▸ (hW x).2 ((σ 0).subset_box x hx))] with h hh
    have hbe : Total.toAmbient ((x.1, x.2.1 + h • w, x.2.2) : Total r n l) = γ h := by
      simp [γ, Total.toAmbient]
    refine ⟨_, ?_, hbe⟩
    have hb : ((x.2.1 + h • w, x.2.2) : (Fin n → ℝ) × ExtSimplex l) ∈
        boxFamily (linkIntervalsOver n k l) :=
      hI ▸ (hW (x.1, x.2.1 + h • w, x.2.2)).1 (hbe ▸ hh)
    have h0 := smoothedCylinder_time (hmem ⟨(x, 0), ⟨hx, Submodule.zero_mem _⟩, hpos⟩) hb
      fun d hd => by
        have h' : x.2.1 d = 1 / 2 := hhalf d hd
        simp [hw0 d hd, h']
    rw [hG] at h0
    obtain ⟨q, hq⟩ := h0
    have hq1 : q.1.1 = (x.1, x.2.1 + h • w, x.2.2) :=
      Total.toInf_injective (congrArg (fun y => y.1.1) hq :)
    exact hq1 ▸ q.2.1.1
  have hu' : (v.1, u) ∈ verticalSpace (σ 0).M x := by
    have h := Submodule.add_mem _ hv hw
    have e : v + (0, w) = (v.1, u) := Prod.ext (by simp) (by simp [w])
    rwa [e] at h
  refine ⟨F ⟨(x, (v.1, u)), ⟨hx, hu'⟩, hpos⟩, ?_, hmem ⟨(x, (v.1, u)), ⟨hx, hu'⟩, hpos⟩⟩
  rw [he ⟨(x, (v.1, u)), ⟨hx, hu'⟩, hpos⟩ rfl]
  exact (congrArg TotalSpace.proj (he ⟨(x, v), ⟨hx, hv⟩, hpos⟩ rfl)).symm

/-- Frame coordinates in a rotated frame are rotated frame coordinates. -/
theorem topFrame_smul_repr_symm (g : orthogonalGroup (Fin (n - (k + 1))) ℝ) (p : X.TopFrame)
    (v : EuclideanSpace ℝ (Fin (n - (k + 1)))) :
    (⟨(g • p).proj, (g • p).basis.repr.symm v⟩ : X.topBundle.Total) =
      ⟨p.proj, p.basis.repr.symm (WithLp.toLp 2
        ((g⁻¹).1 *ᵥ v.ofLp))⟩ := by
  refine congrArg (TotalSpace.mk (F := EuclideanSpace ℝ (Fin (n - (k + 1)))) p.proj) ?_
  show (rotateBasis g p.basis).repr.symm v = _
  rw [← OrthonormalBasis.sum_repr_symm, ← OrthonormalBasis.sum_repr_symm]
  conv_rhs => rw [← sum_mulVec_smul_rotateBasis g]
  simp [Matrix.mulVec_mulVec]

/-- A vector lies in the moved fibres read through rotated frames exactly when, rotated back in
the last directions, it lies in those read through the frames. -/
theorem mem_smoothedCylinder_smul
    (γ : ExtSimplex l → orthogonalGroup (Fin (n - (k + 1))) ℝ) (α : ExtSimplex l → X.TopFrame)
    {j : Fin (k + 1)} {z : X.below.toStructuredShape.Graph j l} :
    z ∈ X.smoothedCylinder (fun s => γ s • α s) S j ↔
      (((z.1.1, z.1.2.1, timeRotation k (γ z.1.1.2.2)⁻¹ z.1.2.2), z.2) :
        X.below.toStructuredShape.Graph j l) ∈ X.smoothedCylinder α S j := by
  constructor
  · rintro ⟨hb, hh, e, he, b, v, hv, hl⟩
    rw [topFrame_smul_repr_symm] at hl
    refine ⟨hb, hh, e, he, b, _, ?_, hl⟩
    dsimp only
    rw [hv, timeRotation_linkDirection]
  · rintro ⟨hb, hh, e, he, b, v, hv, hl⟩
    dsimp only at hb hh he hv hl
    refine ⟨hb, hh, e, he, b,
      WithLp.toLp 2 ((γ z.1.1.2.2).1 *ᵥ v.ofLp), ?_, ?_⟩
    · rw [← timeRotation_linkDirection, ← hv, ← timeRotation_mul, mul_inv_cancel,
        timeRotation_one]
    · rw [topFrame_smul_repr_symm]
      simpa [Matrix.mulVec_mulVec, ← Submonoid.coe_mul] using hl

/-- Moved fibres that are a bundle stratum remain one when the frames are rotated. -/
theorem isBundleStratum_smoothedCylinder_smul {α : C(ExtSimplex l, X.TopFrame)}
    (γ : C(ExtSimplex l, orthogonalGroup (Fin (n - (k + 1))) ℝ)) {j : Fin (k + 1)}
    (h : IsBundleStratum (K := fun d => (morphismIndex n k d).len) (k - (j : ℕ))
      (linkIntervalsOver n k l) fun _ : Fin 1 => X.smoothedCylinder α S j) :
    IsBundleStratum (K := fun d => (morphismIndex n k d).len) (k - (j : ℕ))
      (linkIntervalsOver n k l)
      fun _ : Fin 1 => X.smoothedCylinder (fun s => γ s • α s) S j := by
  obtain ⟨r, σ, hdisj, hσ⟩ := id h
  refine ⟨r, σ, hdisj, fun c => ?_⟩
  obtain ⟨hI, hsym, F, hF, hlin, hG⟩ := hσ c
  change X.smoothedCylinder α S j = _ at hG
  let Γ : cornerBundle (σ c).M (k - (j : ℕ)) → X.below.toStructuredShape.Graph j l :=
    fun q => ((q.1.1.toInf, (extendZero r q.1.2.1, q.1.2.2)), F q)
  have hmem : ∀ (g : orthogonalGroup (Fin (n - (k + 1))) ℝ)
      (q : cornerBundle (σ c).M (k - (j : ℕ))),
      (q.1.1, (q.1.2.1, timeRotation k g q.1.2.2)) ∈ cornerBundle (σ c).M (k - (j : ℕ)) := by
    intro g q
    have hq : Γ q ∈ X.smoothedCylinder α S j := hG ▸ ⟨q, rfl⟩
    obtain ⟨y, -, hy⟩ := exists_mem_time_vector_of_isBundleStratum h hq
      (u := timeRotation k g q.1.2.2) fun d hd =>
        (timeRotation_of_le g _ hd.le).trans (smoothedCylinder_time_eq_zero hq hd)
    rw [hG] at hy
    obtain ⟨q', hq'⟩ := hy
    have h1 : q'.1.1 = q.1.1 := Total.toInf_injective (congrArg (fun y => y.1.1) hq' :)
    have h2 : q'.1.2 = (q.1.2.1, timeRotation k g q.1.2.2) :=
      Prod.ext (extendZero_injective r (congrArg (fun y => y.1.2.1) hq' :))
        (congrArg (fun y => y.1.2.2) hq' :)
    have h3 : q'.1 = (q.1.1, (q.1.2.1, timeRotation k g q.1.2.2)) := Prod.ext h1 h2
    exact h3 ▸ q'.2
  have hγ : Continuous fun q : cornerBundle (σ c).M (k - (j : ℕ)) => γ q.1.1.2.2 :=
    γ.continuous.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_fst.comp continuous_subtype_val)))
  let φ : cornerBundle (σ c).M (k - (j : ℕ)) → cornerBundle (σ c).M (k - (j : ℕ)) :=
    fun q => ⟨_, hmem (γ q.1.1.2.2)⁻¹ q⟩
  have hφ : Continuous φ := Continuous.subtype_mk
    ((continuous_fst.comp continuous_subtype_val).prodMk
      (((continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).prodMk
        (continuous_timeRotation.comp (hγ.inv.prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))))) _
  refine ⟨hI, hsym, F ∘ φ, hF.comp hφ, fun x hx hpos => ?_, ?_⟩
  · obtain ⟨a, e, he⟩ := hlin x hx hpos
    let T : verticalSpace (σ c).M x ≃ₗ[ℝ] verticalSpace (σ c).M x :=
      { toFun := fun v => ⟨(v.1.1, timeRotation k (γ x.2.2)⁻¹ v.1.2),
          (hmem _ ⟨(x, v.1), ⟨hx, v.2⟩, hpos⟩).1.2⟩
        map_add' := fun v w => Subtype.ext (Prod.ext rfl (map_add _ _ _))
        map_smul' := fun t v => Subtype.ext (Prod.ext rfl (map_smul _ t _))
        invFun := fun v => ⟨(v.1.1, timeRotation k (γ x.2.2) v.1.2),
          (hmem _ ⟨(x, v.1), ⟨hx, v.2⟩, hpos⟩).1.2⟩
        left_inv := fun v => Subtype.ext (Prod.ext rfl (by
          simp [← timeRotation_mul, timeRotation_one]))
        right_inv := fun v => Subtype.ext (Prod.ext rfl (by
          simp [← timeRotation_mul, timeRotation_one])) }
    exact ⟨a, T.trans e, fun q hq => by subst hq; exact he (φ q) rfl⟩
  · ext z
    rw [mem_smoothedCylinder_smul, hG]
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨⟨_, hmem (γ q.1.1.2.2) q⟩, ?_⟩
      have hx : q.1.1.toInf = z.1.1 := (congrArg (fun y => y.1.1) hq :)
      have hs : q.1.1.2.2 = z.1.1.2.2 := congrArg (fun y => y.2.2) hx
      refine Prod.ext (Prod.ext hx (Prod.ext (congrArg (fun y => y.1.2.1) hq :) ?_)) ?_
      · show timeRotation k (γ q.1.1.2.2) q.1.2.2 = z.1.2.2
        rw [(congrArg (fun y => y.1.2.2) hq :), hs, ← timeRotation_mul, mul_inv_cancel,
          timeRotation_one]
      · have hq2 : F q = z.2 := (congrArg Prod.snd hq :)
        refine Eq.trans (congrArg F ?_) hq2
        refine Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_))
        show timeRotation k (γ q.1.1.2.2)⁻¹ (timeRotation k (γ q.1.1.2.2) q.1.2.2) = q.1.2.2
        rw [← timeRotation_mul, inv_mul_cancel, timeRotation_one]
    · rintro ⟨q, rfl⟩
      exact ⟨φ q, rfl⟩

/-- Moved fibres that form a simplex of closed bordisms still form one when the frames are
rotated. -/
theorem isTuple_smoothedCylinder_smul {α : C(ExtSimplex l, X.TopFrame)}
    (γ : C(ExtSimplex l, orthogonalGroup (Fin (n - (k + 1))) ℝ))
    (h : X.below.toStructuredShape.IsTuple (K := fun d => (morphismIndex n k d).len) (m := 1)
      (linkIntervalsOver n k l) (fun j _ => X.smoothedCylinder α S j)
      fun i j _ => X.smoothedWalls α S i j) :
    X.below.toStructuredShape.IsTuple (K := fun d => (morphismIndex n k d).len) (m := 1)
      (linkIntervalsOver n k l) (fun j _ => X.smoothedCylinder (fun s => γ s • α s) S j)
      fun i j _ => X.smoothedWalls (fun s => γ s • α s) S i j := by
  change X.below.toStructuredShape.IsTuple (K := fun d => (morphismIndex n k d).len) (m := 1)
      (linkIntervalsOver n k l) (fun j _ => X.smoothedCylinder (fun s => γ s • α s) S j)
      fun i j _ => X.smoothedWalls α S i j
  have hrot : ∀ {i : Fin k} {j : Fin ((i : ℕ) + 1)} {zS : FamilyVector n l} {e p : PointVector}
      (g : orthogonalGroup (Fin (n - (k + 1))) ℝ),
      ((zS, e), p) ∈ X.smoothedWalls α S i j →
        (((zS.1, zS.2.1, timeRotation k g zS.2.2), e), p) ∈ X.smoothedWalls α S i j :=
    fun g hw => smoothedWalls_time (u := timeRotation k g _) hw fun d hd =>
      (timeRotation_of_le g _ hd.le).trans (hw.2.1 d hd).2
  have hback : ∀ {i : Fin k} {j : Fin ((i : ℕ) + 1)} {zS : FamilyVector n l} {e p : PointVector}
      (g : orthogonalGroup (Fin (n - (k + 1))) ℝ),
      (((zS.1, zS.2.1, timeRotation k g⁻¹ zS.2.2), e), p) ∈ X.smoothedWalls α S i j →
        ((zS, e), p) ∈ X.smoothedWalls α S i j := fun {i j zS e p} g hw => by
    have h' := hrot g hw
    rwa [← timeRotation_mul, mul_inv_cancel, timeRotation_one] at h'
  refine ⟨fun j => isBundleStratum_smoothedCylinder_smul γ (h.1 j),
    fun j c z hz p hp => h.2.1 j c _ ((mem_smoothedCylinder_smul γ α).1 hz) p hp,
    fun i j c => ?_, fun i j c => ?_, fun i i' j c => ?_, h.isDatumShape⟩
  · convert h.2.2.1 i j c using 1
    ext p
    constructor
    · rintro ⟨zS, hS, zE, hE, hx, rfl⟩
      have hS' := (mem_smoothedCylinder_smul γ α).1 hS
      obtain ⟨y, hy, hy'⟩ := exists_mem_time_vector_of_isBundleStratum (h.1 i.succ) hS'
        (u := zS.1.2.2) fun d hd =>
          (timeRotation_of_le _ _ hd.le).symm.trans (smoothedCylinder_time_eq_zero hS' hd)
      exact ⟨_, hy', zE, hE, hx.trans hy.symm, rfl⟩
    · rintro ⟨zS, hS, zE, hE, hx, rfl⟩
      obtain ⟨y, hy, hy'⟩ := exists_mem_time_vector_of_isBundleStratum (h.1 i.succ) hS
        (u := timeRotation k (γ zS.1.1.2.2)⁻¹ zS.1.2.2) fun d hd =>
          (timeRotation_of_le _ _ hd.le).trans (smoothedCylinder_time_eq_zero hS hd)
      exact ⟨(zS.1, y), (mem_smoothedCylinder_smul γ α).2 hy', zE, hE, hx.trans hy.symm, rfl⟩
  · obtain ⟨ε, hc, hpos, hε⟩ := h.2.2.2.1 i j c
    refine ⟨ε, hc, hpos, fun z hz =>
      (mem_smoothedCylinder_smul γ α).trans ((Iff.trans
        (hε ((z.1.1, z.1.2.1, timeRotation k (γ z.1.1.2.2)⁻¹ z.1.2.2), z.2) hz)
        ?_))⟩
    constructor
    · rintro ⟨zS, hS, zE, hE, p, hp, a, b, ha, hv, h1, h2, h3⟩
      have hs : z.1.1.2.2 = zS.1.1.2.2 := (congrArg (fun y => y.2.2) h1 :)
      refine ⟨((zS.1.1, zS.1.2.1, timeRotation k (γ zS.1.1.2.2) zS.1.2.2), zS.2), ?_, zE, hE,
        p, hrot _ hp, a, b, ha, hv, h1, ?_, h3⟩
      · refine (mem_smoothedCylinder_smul γ α).2 ?_
        dsimp only
        rwa [← timeRotation_mul, inv_mul_cancel, timeRotation_one]
      · refine Prod.ext (congrArg Prod.fst h2 :) ?_
        show z.1.2.2 = timeRotation k (γ zS.1.1.2.2) zS.1.2.2
        rw [← (congrArg Prod.snd h2 :), hs, ← timeRotation_mul, mul_inv_cancel, timeRotation_one]
    · rintro ⟨zS, hS, zE, hE, p, hp, a, b, ha, hv, h1, h2, h3⟩
      have hs : z.1.1.2.2 = zS.1.1.2.2 := (congrArg (fun y => y.2.2) h1 :)
      refine ⟨((zS.1.1, zS.1.2.1, timeRotation k (γ zS.1.1.2.2)⁻¹ zS.1.2.2), zS.2),
        (mem_smoothedCylinder_smul γ α).1 hS, zE, hE, p, hrot _ hp, a, b, ha, hv, h1, ?_, h3⟩
      refine Prod.ext (congrArg Prod.fst h2 :) ?_
      show timeRotation k (γ z.1.1.2.2)⁻¹ z.1.2.2 = timeRotation k (γ zS.1.1.2.2)⁻¹ zS.1.2.2
      rw [(congrArg Prod.snd h2 :), hs]
  · obtain ⟨ε, hc, hpos, hε⟩ := h.2.2.2.2.1 i i' j c
    refine ⟨ε, hc, hpos,
      fun zS hS eS heS y e' q q' a a' b b' ha ha1 ha' ha'1 hv hy hq hq' => ?_⟩
    exact hback (γ zS.1.1.2.2) (hε _ ((mem_smoothedCylinder_smul γ α).1 hS) eS heS y e' q q' a
      a' b b' ha ha1 ha' ha'1 hv (hrot _ hy) (hrot _ hq) hq')

/-- Moved fibres that form a simplex of closed bordisms restrict to one along maps of extended
simplices. -/
theorem isTuple_smoothedCylinder_spatial {β : C(ExtSimplex l, X.TopFrame)}
    (f : Fin (l' + 1) → Fin (l + 1))
    (h : X.below.toStructuredShape.IsTuple (K := fun d => (morphismIndex n k d).len) (m := 1)
      (linkIntervalsOver n k l) (fun j _ => X.smoothedCylinder β S j)
      fun i j _ => X.smoothedWalls β S i j) :
    X.below.toStructuredShape.IsTuple (K := fun d => (morphismIndex n k d).len) (m := 1)
      (linkIntervalsOver n k l')
      (fun j _ => X.smoothedCylinder (fun s => β (ExtSimplex.map f s)) (S.spatial f) j)
      fun i j _ => X.smoothedWalls (fun s => β (ExtSimplex.map f s)) (S.spatial f) i j := by
  let p : X.below.toStructuredShape.Tuple 1 (fun d => (morphismIndex n k d).len) l :=
    ⟨(linkIntervalsOver n k l, fun j _ => X.smoothedCylinder β S j,
      fun i j _ => X.smoothedWalls β S i j), h⟩
  have hp := StructuredShape.Tuple.spatial_property f p
  have hI : (fun d => (linkIntervalsOver n k l d).spatial f) = linkIntervalsOver n k l' :=
    funext fun d => (IntSimplex.spatial_comp f (fun _ => 0) (linkIntervals n k d)).symm
  have hbox : ∀ q : (Fin n → ℝ) × ExtSimplex l',
      (q.1, ExtSimplex.map f q.2) ∈ boxFamily (linkIntervalsOver n k l) ↔
        q ∈ boxFamily (linkIntervalsOver n k l') := fun q => by
    rw [← hI]
    rfl
  convert hp using 1
  · exact hI.symm
  · funext j _
    ext z
    exact ⟨fun ⟨hb, h'⟩ => ⟨(hbox _).2 hb, h'⟩, fun ⟨hb, h'⟩ => ⟨(hbox _).1 hb, h'⟩⟩
  · funext i j _
    ext w
    exact ⟨fun ⟨hb, h'⟩ => ⟨(hbox _).2 hb, h'⟩, fun ⟨hb, h'⟩ => ⟨(hbox _).1 hb, h'⟩⟩

end StructuredSingularityDatum

end CobordismSingularities
