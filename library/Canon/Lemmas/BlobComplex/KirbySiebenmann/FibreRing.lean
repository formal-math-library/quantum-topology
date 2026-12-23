/-
Loops of the fibre product over a ring.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.FibreLoops
import Canon.Lemmas.FundamentalGroup.TubeComplement
import Mathlib.Topology.Homotopy.Product

/-!
# The fibre product over a ring

Over a ring that `φ` turns inside out, the fibre product of `f` and `φ` is the part of `ℝ³ × ℝ²` on
which the value of `f` is neither small nor large. This is the complement of a tube round the zeros
of `f`, so its loops die with the loops round the tube, which may be chosen far out.

## Main results

* `KirbySiebenmann.IsPlug.loopsDieOver_ring`.
-/

open Set FundamentalGroup Topology

namespace KirbySiebenmann

variable {f : (Fin 3 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ} {φ : (Fin 2 → ℝ) → Fin 2 → ℝ}
  {r : OpenPartialHomeomorph (Fin 2 → ℝ) (Fin 2 → ℝ)} {a b s q ε : ℝ}

/-- **The part over a ring round a lattice point.** -/
theorem IsPlug.loopsDieOver_ring {P : Type*} [TopologicalSpace P] [PathConnectedSpace P]
    (hφ : IsPlug φ r a b s q ε) (hf : Continuous f) (h : ∀ z, f (1, z) = z)
    (hM : ∀ u, ‖f u‖ < s * a ↔ ‖u.2‖ < s * a) {δ : ℝ}
    (e : P × Metric.ball (0 : Fin 2 → ℝ) δ ≃ₜ {u | ‖f u‖ < δ}) (he : ∀ z, f (e z) = z.2)
    (hq : 0 ≤ q) (hqδ : q < δ) (hδ : δ ≤ s * a) (v : Fin 2 → ℤ) :
    LoopsDieOver (toPlane f φ) {t | ‖t - fun i => (v i : ℝ)‖ ∈ Ioo a b} := by
  -- the complement of the tube
  let X : Set ((Fin 3 → ℝ) × (Fin 2 → ℝ)) := {u | ‖f u‖ < s * a}
  have hXo : IsOpen X := isOpen_lt hf.norm continuous_const
  have hX : Convex ℝ X := by
    simp_rw [X, hM, ← mem_ball_zero_iff]
    exact (convex_ball _ _).linear_preimage (LinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))
  have := hX.contractibleSpace ⟨(0, 0), by simpa [X, hM] using mul_pos hφ.scale_pos hφ.pos⟩
  let E : Set X := {x | q < ‖f x‖}
  have hE : IsOpen E := isOpen_lt continuous_const (hf.comp continuous_subtype_val).norm
  let t : C(P × Metric.ball (0 : Fin 2 → ℝ) δ, X) :=
    ⟨fun z => ⟨e z, (e z).2.trans_le hδ⟩, by fun_prop⟩
  have ht : IsOpenEmbedding t := by
    have h1 : IsOpenEmbedding fun z => (e z : (Fin 3 → ℝ) × (Fin 2 → ℝ)) :=
      (isOpen_lt hf.norm continuous_const).isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
    exact .of_comp _ hXo.isOpenEmbedding_subtypeVal h1
  have hcover : E ∪ range t = univ := by
    refine eq_univ_of_forall fun x => ?_
    rcases lt_or_ge q ‖f x‖ with hx | hx
    · exact .inl hx
    · exact .inr ⟨e.symm ⟨x, hx.trans_lt hqδ⟩, Subtype.ext (by simp [t])⟩
  let A : Set (Metric.ball (0 : Fin 2 → ℝ) δ) := {z | q < ‖(z : Fin 2 → ℝ)‖}
  have hA : IsPathConnected A := by
    have h1 := isPathConnected_ring (E := Fin 2 → ℝ) (by simp) hq hqδ 0
    convert h1.preimage_coe (U := Metric.ball 0 δ) fun z hz => by simpa using hz.2 using 1
    ext z
    have h2 : ‖(z : Fin 2 → ℝ)‖ < δ := mem_ball_zero_iff.1 z.2
    simp [A, h2]
  have hEA : ∀ p d, t (p, d) ∈ E ↔ d ∈ A := fun p d => by
    change q < ‖f (e (p, d))‖ ↔ _
    rw [he]
    rfl
  have hEc : IsPathConnected E := HandleCalculus.isPathConnected_left_of_union hE ht.isOpen_range
    hcover (isPathConnected_inter_range hA hEA)
  have := isPathConnected_iff_pathConnectedSpace.1 hEc
  -- the parametrisation of the part over the ring
  have hmem (x : E) : f x ∈ r.target := by
    rw [hφ.target_eq]
    exact ⟨x.2, x.1.2⟩
  have hr (x : E) : φ ((fun i => (v i : ℝ)) + r.symm (f x)) = f x := by
    rw [← hφ.sub_intCast _ v, add_sub_cancel_left, ← hφ.ring_eq _ (r.map_target (hmem x)),
      r.right_inv (hmem x)]
  have hrc : Continuous fun x : E => r.symm (f x) :=
    r.continuousOn_symm.comp_continuous (by fun_prop) hmem
  let j : C(E, {q : ((Fin 3 → ℝ) × (Fin 2 → ℝ)) × (Fin 2 → ℝ) | f q.1 = φ q.2}) :=
    ⟨fun x => ⟨(x.1, (fun i => (v i : ℝ)) + r.symm (f x)), (hr x).symm⟩, by fun_prop⟩
  have hring (w : toPlane f φ ⁻¹' {t | ‖t - fun i => (v i : ℝ)‖ ∈ Ioo a b}) :
      (w.1.1.2 - fun i => (v i : ℝ)) ∈ r.source ∧
        r (w.1.1.2 - fun i => (v i : ℝ)) = f w.1.1.1 := by
    have h1 : (w.1.1.2 - fun i => (v i : ℝ)) ∈ r.source := by
      rw [hφ.source_eq]
      exact w.2
    refine ⟨h1, ?_⟩
    rw [hφ.ring_eq _ h1, hφ.sub_intCast]
    exact w.1.2.symm
  have hring' (w) : f (w : toPlane f φ ⁻¹' {t | ‖t - fun i => (v i : ℝ)‖ ∈ Ioo a b}).1.1.1 ∈
      {z : Fin 2 → ℝ | ‖z‖ ∈ Ioo q (s * a)} := by
    rw [← (hring w).2, ← hφ.target_eq]
    exact r.map_source (hring w).1
  refine .of_section j (fun x => ?_) ⟨fun w => ⟨⟨w.1.1.1, (hring' w).2⟩, (hring' w).1⟩, by fun_prop⟩
    (fun w => ?_) ?_
  · have h1 := r.map_target (hmem x)
    rw [hφ.source_eq] at h1
    simpa [toPlane, j] using h1
  · refine Subtype.ext (Prod.ext rfl ?_)
    change (fun i => (v i : ℝ)) + r.symm (f w.1.1.1) = _
    rw [← (hring w).2, r.left_inv (hring w).1, add_sub_cancel]
  -- the loops round the tube
  have := (convex_ball (0 : Fin 2 → ℝ) δ).contractibleSpace ⟨0, by simpa using hq.trans_lt hqδ⟩
  have hy (z : Metric.ball (0 : Fin 2 → ℝ) δ) : ‖f (1, z)‖ < δ := by
    rw [h]
    exact mem_ball_zero_iff.1 z.2
  let u : C(Metric.ball (0 : Fin 2 → ℝ) δ, P) := ⟨fun z => (e.symm ⟨(1, z), hy z⟩).1, by fun_prop⟩
  have hu (z : Metric.ball (0 : Fin 2 → ℝ) δ) : e (u z, z) = ⟨(1, z), hy z⟩ := by
    have h1 : e.symm ⟨(1, z), hy z⟩ = (u z, z) := by
      refine Prod.ext rfl (Subtype.ext ?_)
      rw [← he, e.apply_symm_apply]
      exact h z
    rw [← h1, e.apply_symm_apply]
  obtain ⟨p, ⟨H⟩⟩ := (id_nullhomotopic (Metric.ball (0 : Fin 2 → ℝ) δ)).comp_right u
  obtain ⟨a₀, ha₀⟩ := hA.nonempty
  refine map_eq_one_of_tube hE ht hcover hA hEA j p ha₀ fun g =>
    map_eq_one_of_nullhomotopic _ ?_ _ g
  let J : C(P × A, {q : ((Fin 3 → ℝ) × (Fin 2 → ℝ)) × (Fin 2 → ℝ) | f q.1 = φ q.2}) :=
    j.comp ⟨fun z => ⟨t (z.1, z.2), (hEA _ _).2 z.2.2⟩, by fun_prop⟩
  let i : C(A, Metric.ball (0 : Fin 2 → ℝ) δ) := ⟨Subtype.val, continuous_subtype_val⟩
  let c : C(A, Fin 2 → ℝ) := ⟨fun x => (J (u x.1, x)).1.2, by fun_prop⟩
  have h1 : J.comp ((u.comp i).prodMk (.id A)) = (farSection h hφ.continuous).comp c := by
    refine ContinuousMap.ext fun x => Subtype.ext (Prod.ext ?_ rfl)
    change ((e (u x.1, x.1) : {u | ‖f u‖ < δ}) : (Fin 3 → ℝ) × (Fin 2 → ℝ)) = (1, φ (c x))
    have h2 : f (e (u x.1, x.1)) = φ (c x) := (J (u x.1, x)).2
    rw [← h2, hu, h]
  obtain ⟨w, hw⟩ := nullhomotopic_farSection_comp h hφ.continuous c
  have h2 : ((ContinuousMap.const A p).prodMk (.id A)).Homotopic ((u.comp i).prodMk (.id A)) :=
    ⟨((H.comp (.refl i)).prod (.refl (.id A))).symm⟩
  have h3 := ContinuousMap.Homotopic.comp (.refl J) h2
  exact ⟨w, h3.trans (h1 ▸ hw)⟩

end KirbySiebenmann
