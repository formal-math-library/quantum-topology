/-
Continuous positive frames of the tangent bundle of an oriented manifold.
-/
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Manifold.Pontryagin.CollarField

/-!
# Positive frames of an oriented manifold
-/

open Bundle Module Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComparisonTheorems.FramingNumber

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Local positive frames.**  Near each point an oriented manifold of positive dimension has a
continuous frame that carries the orientation of a given basis to that of the manifold. -/
theorem exists_positive_frame (o : Manifold.Orientation I N) (hd : 0 < finrank ℝ E)
    (b : Basis (Fin (finrank ℝ E)) ℝ G) (x₀ : N) :
    ∃ (U : Set N) (g : ∀ x : N, G ≃ₗ[ℝ] TangentSpace I x), IsOpen U ∧ x₀ ∈ U ∧
      (∀ v, ContinuousOn (fun x => TotalSpace.mk' E x (g x v)) U) ∧
      ∀ x ∈ U, _root_.Orientation.map (Fin (finrank ℝ E)) (g x) b.orientation = o.toFun x := by
  have : Nonempty (Fin (finrank ℝ E)) := ⟨⟨0, hd⟩⟩
  let t := trivializationAt E (TangentSpace I : N → Type _) x₀
  have hx₀ : x₀ ∈ t.baseSet := mem_baseSet_trivializationAt E _ x₀
  obtain ⟨b', hb'⟩ : ∃ b' : Basis (Fin (finrank ℝ E)) ℝ E, b'.orientation = o.toFun x₀ :=
    ⟨_, _root_.Orientation.someBasis_orientation
      (show _root_.Orientation ℝ E (Fin (finrank ℝ E)) from o.toFun x₀) (Fintype.card_fin _)⟩
  let B : G ≃ₗ[ℝ] E := b.equiv b' (Equiv.refl _)
  have hB : _root_.Orientation.map (Fin (finrank ℝ E)) B b.orientation = o.toFun x₀ := by
    rw [← hb', ← Basis.orientation_map]
    congr 1
    exact Basis.eq_of_apply_eq fun i => by simp [B]
  classical
  let g : ∀ x : N, G ≃ₗ[ℝ] TangentSpace I x := fun x =>
    if h : x ∈ t.baseSet then B.trans (t.linearEquivAt ℝ x h).symm else B
  have hg : ∀ x (h : x ∈ t.baseSet), g x = B.trans (t.linearEquivAt ℝ x h).symm :=
    fun x h => dif_pos h
  have hev : ∀ᶠ x in 𝓝 x₀, x ∈ t.baseSet ∧
      _root_.Orientation.map (Fin (finrank ℝ E)) (g x) b.orientation = o.toFun x := by
    filter_upwards [o.locally_const x₀, t.open_baseSet.mem_nhds hx₀] with x hx hxt
    refine ⟨hxt, ?_⟩
    obtain ⟨A, hA, ho⟩ := hx
    have he : _root_.Orientation.map (Fin (finrank ℝ E)) (t.linearEquivAt ℝ x hxt) (o.toFun x) =
        o.toFun x₀ := by
      rw [← ho]
      exact congrArg (fun f : E ≃ₗ[ℝ] E => _root_.Orientation.map (Fin (finrank ℝ E)) f
        (show _root_.Orientation ℝ E (Fin (finrank ℝ E)) from o.toFun x))
        (LinearEquiv.ext fun v => (hA v).symm)
    rw [hg x hxt, _root_.Manifold.Orientation.map_trans_apply, hB, ← _root_.Orientation.map_symm]
    exact (Equiv.symm_apply_eq _).2 he.symm
  obtain ⟨U, hU, hUo, hxU⟩ := mem_nhds_iff.1 hev
  refine ⟨U, g, hUo, hxU, fun v => ?_, fun x hx => (hU hx).2⟩
  refine (t.continuousOn_symm.comp (continuousOn_id.prodMk continuousOn_const)
    fun x hx => ⟨(hU hx).1, mem_univ (B v)⟩).congr fun x hx => ?_
  rw [hg x (hU hx).1]
  rfl

end ComparisonTheorems.FramingNumber
