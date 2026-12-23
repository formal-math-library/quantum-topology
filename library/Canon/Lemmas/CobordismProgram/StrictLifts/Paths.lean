import Canon.Lemmas.CobordismProgram.StrictLifts.FrameSpace
import Canon.Lemmas.CobordismProgram.StrictLifts.LocalLift
import Canon.Lemmas.CobordismProgram.StrictLifts.PlaneExtension
import Canon.Topology.Category.DeltaGenerated.Quillen.Box
import Canon.Topology.Homotopy.SerreFibration

/-!
# Paths from isomorphisms of planes to points of a tangential structure

The isomorphisms of a fixed plane of `ℝ^∞` with the planes of the points of `X` are joined by paths
to points of `X` with this plane.  When `θ : X → BO(d)` is a Serre fibration, families of such paths
over cubes exist with any given starts, and extend given ones over the boundary.

## Main definitions

* `CobordismProgram.StrictLifts.PathSpace θ`: the paths.

## Main results

* `CobordismProgram.StrictLifts.hasCubeLifts_pathStart`
-/

open CobordismProgram.BaseChange CobordismProgram.Theta CobordismProgram.Topological Set TopCat
open FurtherTheorems.TangentialFibration
open scoped Topology Topology.Homotopy unitInterval

noncomputable section

namespace CobordismProgram.StrictLifts

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, infiniteGrassmannian d))

/-- The points of `X` with a path that ends there, in the space of isomorphisms of their plane with
the planes of points of `X`. -/
abbrev PathSpace : Type :=
  {p : X × C(I, FrameSpace θ) // (∀ t, frames θ (p.2 t) = θ p.1) ∧ p.2 1 = toFrames θ p.1}

/-- The start of a path. -/
def pathStart : C(PathSpace θ, FrameSpace θ) :=
  ⟨fun p ↦ p.1.2 0, by fun_prop⟩

/-- The inverse of the identity isomorphism. -/
theorem inverseColumn_toFrames (x : X) :
    inverseColumn θ (toFrames θ x) = fun m ↦ ⇑(projColumn (θ x) m) :=
  funext fun m ↦ inverseColumn_frameOf θ x (θ x) (θ x) rfl (.refl ℝ _) m

/-- The inverse isomorphism of a frame, from a plane equal to its own. -/
theorem exists_equiv_inverseColumn {e : FrameSpace θ} {W : infiniteGrassmannian d}
    (h : frames θ e = W) : ∃ f : W.1 ≃ₗ[ℝ] (θ e.1.1).1,
      ∀ m, ⇑(f ⟨projColumn W m, (projColumn_spec _ m).1⟩ : ℕ →₀ ℝ) = inverseColumn θ e m := by
  subst h
  exact ⟨(frameEquiv θ e).symm, fun _ ↦ rfl⟩

variable {θ}

/-- **Paths with given starts.** -/
theorem hasCubeLifts_pathStart (hθ : θ.IsSerreFibration) : HasCubeLifts (pathStart θ) :=
  fun k b a h ↦ by
  classical
  let D := Cube.boundary (Fin k)
  have hD : IsClosed {q : (I^(Fin k)) × I | q.1 ∈ D} :=
    (DeltaGeneratedQuillen.isClosed_boundary k).preimage continuous_fst
  have h0 : IsClosed {q : (I^(Fin k)) × I | q.2 = 0} := isClosed_eq continuous_snd continuous_const
  have h1 : IsClosed {q : (I^(Fin k)) × I | q.2 = 1} := isClosed_eq continuous_snd continuous_const
  -- the given isomorphisms
  let E (q : (I^(Fin k)) × I) : FrameSpace θ :=
    if hq : q.1 ∈ D then (a ⟨q.1, hq⟩).1.2 q.2 else b q.1
  have hEa : ∀ z hz t, E (z, t) = (a ⟨z, hz⟩).1.2 t := fun z hz t ↦ dif_pos hz
  have hEb : ∀ z, E (z, 0) = b z := fun z ↦ by
    by_cases hz : z ∈ D
    · exact (hEa z hz 0).trans (h ⟨z, hz⟩)
    · exact dif_neg hz
  have hE : ContinuousOn E (DeltaGeneratedQuillen.openBox k) := by
    refine ContinuousOn.union_of_isClosed (s := {q : (I^(Fin k)) × I | q.2 = 0})
      (t := {q | q.1 ∈ D}) ?_ ?_ h0 hD
    · refine (b.continuous.comp continuous_fst).continuousOn.congr ?_
      rintro ⟨z, t⟩ (rfl : t = 0)
      exact hEb z
    · rw [continuousOn_iff_continuous_domRestrict]
      have : Continuous fun q : {q : (I^(Fin k)) × I | q.1 ∈ D} ↦ (a ⟨q.1.1, q.2⟩).1.2 q.1.2 := by
        fun_prop
      exact this.congr fun q ↦ (hEa q.1.1 q.2 q.1.2).symm
  let V : C((I^(Fin k)) × I, infiniteGrassmannian d) := (frames θ).comp (b.comp .fst)
  have hEV : ∀ q ∈ DeltaGeneratedQuillen.openBox k, frames θ (E q) = V q := by
    rintro ⟨z, t⟩ (rfl | hz)
    · exact congrArg (frames θ) (hEb z)
    · exact (congrArg (frames θ) (hEa z hz t)).trans (((a ⟨z, hz⟩).2.1 t).trans
        (((a ⟨z, hz⟩).2.1 0).symm.trans (congrArg (frames θ) (h ⟨z, hz⟩))))
  -- the planes and isomorphisms over the box and its top
  let G (q : (I^(Fin k)) × I) : infiniteGrassmannian d × (ℕ → ℕ → ℝ) :=
    if q.2 = 1 then (V q, fun m ↦ ⇑(projColumn (V q) m)) else (θ (E q).1.1, inverseColumn θ (E q))
  have hG1 : ∀ q, q.2 = 1 → G q = (V q, fun m ↦ ⇑(projColumn (V q) m)) :=
    fun q h ↦ if_pos h
  have hGE : ∀ q ∈ DeltaGeneratedQuillen.openBox k,
      G q = (θ (E q).1.1, inverseColumn θ (E q)) := fun q hq ↦ by
    by_cases h : q.2 = 1
    · obtain ⟨z, t⟩ := q
      obtain rfl : t = 1 := h
      obtain hz : z ∈ D := hq.resolve_left (one_ne_zero (α := I))
      have e := (hEa z hz 1).trans (a ⟨z, hz⟩).2.2
      rw [hG1 _ rfl, ← hEV _ hq, e, inverseColumn_toFrames]
      rfl
    · exact if_neg h
  let s : C((I^(Fin k)) × I, ℝ) :=
    ⟨fun q ↦ q.2 * (1 - q.2) * ∏ i, (q.1 i * (1 - q.1 i) : ℝ), by fun_prop⟩
  have hs : {q | s q = 0} = DeltaGeneratedQuillen.openBox k ∪ {q | q.2 = 1} := by
    ext ⟨z, t⟩
    simp only [s, DeltaGeneratedQuillen.openBox, Cube.boundary, ContinuousMap.coe_mk, mul_eq_zero,
      Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero, mem_ofPred_eq, mem_union,
      Subtype.ext_iff, Icc.coe_zero, Icc.coe_one, eq_comm (a := (1 : ℝ))]
    exact or_right_comm
  have hG : ContinuousOn G {q | s q = 0} := by
    rw [hs]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (h0.union hD) h1
    · refine ContinuousOn.congr ?_ hGE
      exact (θ.continuous.comp_continuousOn (continuous_fst.comp_continuousOn
        (continuous_subtype_val.comp_continuousOn hE))).prodMk
          ((continuous_inverseColumn θ).comp_continuousOn hE)
    · refine Continuous.continuousOn ?_ |>.congr hG1
      exact V.continuous.prodMk (continuous_pi fun m ↦ continuous_pi fun n ↦
        (continuous_projColumn m n).comp V.continuous)
  obtain ⟨P, l, hl, hlc⟩ := exists_extend_planes V s (P₀ := fun q ↦ (G q).1) (c := fun q ↦ (G q).2)
    (continuous_fst.comp_continuousOn hG) (continuous_snd.comp_continuousOn hG) fun q hq ↦ by
      rcases hs.subset hq with h | h
      · rw [hGE q h]
        exact exists_equiv_inverseColumn θ (hEV q h)
      · rw [hG1 q h]
        exact ⟨.refl ℝ _, fun _ ↦ rfl⟩
  have hlE : ∀ q ∈ DeltaGeneratedQuillen.openBox k, P q = θ (E q).1.1 ∧ ∀ m,
      ⇑(l q ⟨projColumn (V q) m, (projColumn_spec _ m).1⟩ : ℕ →₀ ℝ) = inverseColumn θ (E q) m :=
    fun q hq ↦ by
      have := hl q (hs.superset (.inl hq))
      simpa only [hGE q hq] using this
  have hl1 : ∀ q : (I^(Fin k)) × I, q.2 = 1 → P q = V q ∧
      ∀ m, ⇑(l q ⟨projColumn (V q) m, (projColumn_spec _ m).1⟩ : ℕ →₀ ℝ) = projColumn (V q) m :=
    fun q hq ↦ by
      have := hl q (hs.superset (.inr hq))
      simpa only [hG1 q hq] using this
  obtain ⟨L, hL, hLP⟩ := DeltaGeneratedQuillen.exists_lift_openBox hθ k
    ⟨fun q : DeltaGeneratedQuillen.openBox k ↦ (E q).1.1, continuous_fst.comp
      (continuous_subtype_val.comp hE.domRestrict)⟩ P fun q ↦ (hlE q q.2).1
  have hLP' : ∀ q, θ (L q) = P q := DFunLike.congr_fun hLP
  let Γ : C((I^(Fin k)) × I, FrameSpace θ) :=
    ⟨fun q ↦ frameOf θ (L q) (P q) (V q) (hLP' q) (l q).symm,
      continuous_frameOf L.continuous hLP' V.continuous (fun q ↦ (l q).symm) hlc⟩
  have hΓE : ∀ q ∈ DeltaGeneratedQuillen.openBox k, Γ q = E q := fun q hq ↦
    frame_eq_of_inverseColumn (hL ⟨q, hq⟩) (hEV q hq).symm (funext fun m ↦
      (inverseColumn_frameOf θ (L q) (P q) (V q) (hLP' q) (l q).symm m).trans ((hlE q hq).2 m))
  have hΓ1 : ∀ z, Γ (z, 1) = toFrames θ (L (z, 1)) := fun z ↦ by
    have e : θ (L (z, 1)) = V (z, 1) := (hLP' _).trans (hl1 (z, 1) rfl).1
    refine frame_eq_of_inverseColumn rfl e.symm (funext fun m ↦
      (inverseColumn_frameOf θ (L (z, 1)) (P (z, 1)) (V (z, 1)) (hLP' _) (l (z, 1)).symm m).trans
        (((hl1 (z, 1) rfl).2 m).trans ?_))
    rw [inverseColumn_toFrames, e]
  refine ⟨⟨fun z ↦ ⟨(L (z, 1), Γ.curry z), fun t ↦ ?_, hΓ1 z⟩, by fun_prop⟩, fun z ↦ ?_, fun z ↦ ?_⟩
  · exact ((hLP' _).trans (hl1 (z, 1) rfl).1).symm
  · refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun t ↦ ?_))
    · exact (hL ⟨(z, 1), .inr z.2⟩).trans
        (congrArg (fun e : FrameSpace θ ↦ e.1.1) ((hEa z z.2 1).trans (a z).2.2))
    · exact (hΓE (z, t) (.inr z.2)).trans (hEa z z.2 t)
  · exact (hΓE (z, 0) (.inl rfl)).trans (hEb z)

end CobordismProgram.StrictLifts
