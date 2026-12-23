/-
Lifts moved along a homotopy, and roots at vertices.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.PieceSide
import Canon.Diagram.MoveBound.Proofs.Tower.PieceSections
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Lifts along a homotopy

When a map into a hyperbolic manifold moves by a homotopy, the lifts of its points move along the
tracks and every path keeps its element; so lifts and bounds found with one push into the interior
serve a later push.  A marked part with bounded edges also has a vertex whose translate of the
horoball is moved boundedly, once one of its points has one.

## Main results

* `LowDimensionalTopology.Tower.exists_shifted_lifts`: the moved lifts.
* `LowDimensionalTopology.Tower.exists_vertex_root`: the vertex.
* `LowDimensionalTopology.Tower.image_highPart_of_lattice`: the lattice of a cusp keeps its horoball.
-/

open Set Hyperbolic Hyperbolic.UpperHalfSpace Manifold3.Straighten
open scoped MatrixGroups unitInterval

noncomputable section

namespace LowDimensionalTopology.Tower

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- **The moved lifts.** -/
theorem exists_shifted_lifts {Y : Type*} [TopologicalSpace Y] {f f' : C(Y, X)}
    (F : ContinuousMap.Homotopy f f') (x : Y → UpperHalfSpace) (hx : ∀ v, S.proj (x v) = f v) :
    ∃ x₁ : Y → UpperHalfSpace, (∀ v, S.proj (x₁ v) = f' v) ∧
      (∀ v, ∃ V : Path (x v) (x₁ v), ∀ s, S.proj (V s) = F (s, v)) ∧
      ∀ (u v : Y) (γ : Path u v) (e : S.Γ),
        (∃ G : Path (x u) (e.1 (x v)), ∀ t, S.proj (G t) = f (γ t)) →
        ∃ G : Path (x₁ u) (e.1 (x₁ v)), ∀ t, S.proj (G t) = f' (γ t) := by
  choose x₁ V hV using fun v => exists_lift_path S (F.evalAt v) (hx v)
  have hV' : ∀ v s, S.proj (V v s) = F (s, v) := fun v s => hV v s
  refine ⟨x₁, fun v => ?_, fun v => ⟨V v, hV' v⟩, fun u v γ e ⟨G₀, hG₀⟩ => ?_⟩
  · have h := hV' v 1
    rw [(V v).target] at h
    exact h.trans (F.apply_one v)
  let Φ : C(I × I, X) := F.toContinuousMap.comp ⟨fun p => (p.1, γ p.2), by fun_prop⟩
  have hH0 : ∀ s, Φ (0, s) = S.proj (G₀.toContinuousMap s) := fun s =>
    (F.apply_zero _).trans (hG₀ s).symm
  let G := S.proj_isCoveringMap.liftHomotopy Φ G₀.toContinuousMap hH0
  have hG : ∀ t s, S.proj (G (t, s)) = F (t, γ s) := fun t s =>
    congrFun (S.proj_isCoveringMap.liftHomotopy_lifts Φ G₀.toContinuousMap hH0) (t, s)
  have hG0 : ∀ s, G (0, s) = G₀ s :=
    fun s => S.proj_isCoveringMap.liftHomotopy_zero Φ G₀.toContinuousMap hH0 s
  have hleft : ∀ t, G (t, 0) = V u t := fun t => DFunLike.congr_fun (lift_unique
    (c := Φ.comp ⟨fun t => (t, 0), by fun_prop⟩) (G := G.comp ⟨fun t => (t, 0), by fun_prop⟩)
    (G' := (V u).toContinuousMap) (fun t => hG t 0)
    (fun t => (hV' u t).trans (congrArg (fun y => F (t, y)) γ.source.symm))
    ((hG0 0).trans (G₀.source.trans (V u).source.symm))) t
  have hright : ∀ t, G (t, 1) = e.1 (V v t) := fun t => DFunLike.congr_fun (lift_unique
    (c := Φ.comp ⟨fun t => (t, 1), by fun_prop⟩) (G := G.comp ⟨fun t => (t, 1), by fun_prop⟩)
    (G' := (⟨e.1, e.1.continuous⟩ : C(UpperHalfSpace, UpperHalfSpace)).comp (V v).toContinuousMap)
    (fun t => hG t 1)
    (fun t => (S.proj_apply_of_mem e.2 _).trans
      ((hV' v t).trans (congrArg (fun y => F (t, y)) γ.target.symm)))
    ((hG0 1).trans (G₀.target.trans (congrArg e.1 (V v).source.symm)))) t
  exact ⟨⟨G.comp ⟨fun s => (1, s), by fun_prop⟩, (hleft 1).trans (V u).target,
    (hright 1).trans (congrArg e.1 (V v).target)⟩, fun s => (hG 1 s).trans (F.apply_one _)⟩

/-- Lifts of one track from points that an element carries into each other do so at the ends. -/
theorem apply_eq_of_tracks {p q p₁ q₁ : UpperHalfSpace} {e : S.Γ} (V : Path p p₁) (W : Path q q₁)
    (h : ∀ s, S.proj (V s) = S.proj (W s)) (hpq : q = e.1 p) : q₁ = e.1 p₁ := by
  have h' := DFunLike.congr_fun (lift_unique (S := S)
    (c := ⟨fun s => S.proj (W s), S.proj_continuous.comp W.continuous⟩) (G := W.toContinuousMap)
    (G' := (⟨e.1, e.1.continuous⟩ : C(UpperHalfSpace, UpperHalfSpace)).comp V.toContinuousMap)
    (fun _ => rfl) (fun s => (S.proj_apply_of_mem e.2 _).trans (h s))
    (W.source.trans (hpq.trans (congrArg e.1 V.source.symm)))) 1
  simpa using h'

variable {k : ℕ} (C : CuspSystem S k)

/-- The lattice of a cusp keeps its horoball. -/
theorem image_highPart_of_lattice (i : Fin k) (p q : ℤ) (T : ℝ) :
    (C.m i ^ p * C.l i ^ q : S.Γ).1 '' highPart (C.g i) T = highPart (C.g i) T := by
  refine image_smul_setOf_t_mem_of_mem_closure (C.apply_m i) (C.apply_l i) ?_ (Ioi T)
  rw [Subgroup.coe_mul, Subgroup.coe_zpow, Subgroup.coe_zpow]
  exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) p)
    (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) q)

variable {q₀ : UpperHalfSpace}

/-- **The vertex.** -/
theorem exists_vertex_root {Q : Set (EuclideanSpace ℝ (Fin 3))}
    {s : Finset (EuclideanSpace ℝ (Fin 3))} (hsQ : convexHull ℝ (s : Set _) ⊆ Q) (jQ : C(↥Q, X))
    (x : Q → UpperHalfSpace) {D : ℝ}
    (hedge : ∀ (u v : Q) (γ : Path u v),
      (∀ t, (γ t).1 ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))) →
      ∃ e : S.Γ, (∃ G : Path (x u) (e.1 (x v)), ∀ t, S.proj (G t) = jQ (γ t)) ∧
        dist (e.1 q₀) q₀ ≤ D)
    {i : Fin k} (hregion : ∀ y : Q, y.1 ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) →
      jQ y ∈ S.proj '' highPart (C.g i) 1)
    (y : Q) (hy : y.1 ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))) {δ : S.Γ}
    (hroot : x y ∈ δ.1 '' highPart (C.g i) 1) :
    ∃ v : Q, v.1 ∈ s ∧ ∃ δ' : S.Γ, x v ∈ δ'.1 '' highPart (C.g i) 1 ∧
      dist (δ'.1 q₀) q₀ ≤ dist (δ.1 q₀) q₀ + D := by
  obtain ⟨v, hv⟩ : (s : Set (EuclideanSpace ℝ (Fin 3))).Nonempty :=
    (convexHull_nonempty_iff (𝕜 := ℝ)).1 ⟨y.1, hy⟩
  have hv' := subset_convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) hv
  have hmem : ∀ t : I, (1 - (t : ℝ)) • y.1 + (t : ℝ) • v ∈ convexHull ℝ (s : Set _) := fun t =>
    convex_convexHull ℝ _ hy hv' (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)
  let γ : Path y (⟨v, hsQ hv'⟩ : Q) :=
    { toFun := fun t => ⟨_, hsQ (hmem t)⟩
      continuous_toFun := (by fun_prop : Continuous fun t : I =>
        (1 - (t : ℝ)) • y.1 + (t : ℝ) • v).subtype_mk _
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  obtain ⟨e, ⟨G, hG⟩, he⟩ := hedge _ _ γ hmem
  obtain ⟨p, hp, hpe⟩ := subset_translate_of_isPreconnected C (isPreconnected_range G.continuous)
    (by rintro _ ⟨t, rfl⟩; rw [hG]; exact hregion _ (hmem t))
    ⟨0, G.source⟩ hroot ⟨1, G.target⟩
  refine ⟨⟨v, hsQ hv'⟩, Finset.mem_coe.1 hv, e⁻¹ * δ, ⟨p, hp, ?_⟩, ?_⟩
  · rw [Subgroup.coe_mul, Subgroup.coe_inv, IsometryEquiv.mul_apply, hpe]
    exact e.1.symm_apply_apply _
  · have h : dist ((e⁻¹ * δ : S.Γ).1 q₀) q₀ = dist (δ.1 q₀) (e.1 q₀) := by
      rw [← e.1.dist_eq, Subgroup.coe_mul, Subgroup.coe_inv, IsometryEquiv.mul_apply,
        IsometryEquiv.apply_inv_self]
    rw [h]
    exact (dist_triangle _ q₀ _).trans (by rw [dist_comm q₀]; linarith)

end LowDimensionalTopology.Tower

end
