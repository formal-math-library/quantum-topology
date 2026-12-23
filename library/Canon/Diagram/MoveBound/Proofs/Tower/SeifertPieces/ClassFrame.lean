/-
The pair of the fibre on a torus from a bounded cocycle on a listed level.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.ListClass
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.ClassTorus
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.KillingClass

/-!
# The pair of the fibre from a cocycle

Let a level be the linear image of a listed complex.  The map of a bounded cocycle is affine, mod
`1`, on the images of the faces, so if it winds trivially along the fibre and has no lift on a
torus of the frontier, it bounds the pair of the fibre there.

## Main results

* `LowDimensionalTopology.Tower.IsSeifertLevel.exists_classTorus_of_cocycle`: the pair and the map.
-/

open Set Real
open Manifold3 (tetrahedraSpace)
open NormalSurfaces.Conjugacy (faceSet mem_faceSet mem_tetrahedraSpace convex_faceSet)
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Weighted sums of values of size at most `M` differ by at most `2 * M`. -/
theorem abs_weightedSum_sub_le {κ : Type*} [Fintype κ] {u v : κ → ℝ} (hu : u ∈ stdSimplex ℝ κ)
    (hv : v ∈ stdSimplex ℝ κ) {a : κ → ℝ} {M : ℝ} (ha : ∀ i, |a i| ≤ M) :
    |∑ i, u i * a i - ∑ i, v i * a i| ≤ 2 * M := by
  have key : ∀ {w : κ → ℝ}, w ∈ stdSimplex ℝ κ → |∑ i, w i * a i| ≤ M := fun {w} hw => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |w i * a i| ≤ ∑ i, w i * M := Finset.sum_le_sum fun i _ => by
          rw [abs_mul, abs_of_nonneg (hw.1 i)]
          exact mul_le_mul_of_nonneg_left (ha i) (hw.1 i)
      _ = M := by rw [← Finset.sum_mul, hw.2, one_mul]
  have := abs_sub (∑ i, u i * a i) (∑ i, v i * a i)
  linarith [key hu, key hv]

namespace IsSeifertLevel

variable {t : ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))} {h : ∀ x : X, FundamentalGroup X x}

/-- **The pair of the fibre from a cocycle.**  A bounded cocycle on a level given by a linear map,
trivial on the fibre and without a lift on a torus covered by the images of the faces in a list
`L`, gives the chart, the pair with its straight circles, bounded by the length of `L` and the
size of the cocycle, and the map as a non-zero power of the pair. -/
theorem exists_classTorus_of_cocycle (hX : IsSeifertLevel t X h) {c : ℕ × List (List ℕ)}
    (P : (Fin (c.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) (e : tetrahedraSpace c ≃ₜ X)
    (he : ∀ u, (e u : EuclideanSpace ℝ (Fin 3)) = P u.1) {z : ℕ → ℕ → ℤ}
    {G : C(tetrahedraSpace c, Circle)} (hG : IsCocycleMap c z G) {L : List (List ℕ)}
    (hL : ∀ m ∈ L, m ∈ c.2) {M : ℕ}
    (hM : ∀ u v, (z u v).natAbs ≤ M)
    (hkill : ∀ x : X, circleHom (G.comp (e.symm : C(X, tetrahedraSpace c))) x (h x) = 1)
    {y₀ : EuclideanSpace ℝ (Fin 3)} (hy₀ : y₀ ∈ frontier X)
    (hcov : ∀ u, (e u : EuclideanSpace ℝ (Fin 3)) ∈ connectedComponentIn (frontier X) y₀ →
      u.1 ∈ tetrahedraSpace (c.1, L))
    (hne : ¬ ∃ θ : X → ℝ,
      ContinuousOn θ {x : X | x.1 ∈ connectedComponentIn (frontier X) y₀} ∧
      ∀ x : X, x.1 ∈ connectedComponentIn (frontier X) y₀ → Circle.exp (θ x) = G (e.symm x)) :
    let T := connectedComponentIn (frontier X) y₀
    let B := Diagram.iteratedExp 14 (t + (L.length + 2 * M) + 10)
    ∃ χ d, ∃ p : ℤ × ℤ, IsTorusChart B T χ d ∧ IsCoprime p.1 p.2 ∧ |p.1| ≤ B ∧ |p.2| ≤ B ∧
      (∃ k : ℤ, k ≠ 0 ∧ ∃ θ : EuclideanSpace ℝ (Fin 3) → ℝ, ContinuousOn θ T ∧
        ∀ x : X, (x : EuclideanSpace ℝ (Fin 3)) ∈ T →
          G (e.symm x) = Circle.exp (2 * π * (k * periodFunctional p (d x) + θ x))) ∧
      ∀ r : ℝ, ∃ ρ : Circle → EuclideanSpace ℝ (Fin 3), Continuous ρ ∧ Function.Injective ρ ∧
        range ρ = {y ∈ T | Circle.exp (2 * π * periodFunctional p (d y)) =
          Circle.exp (2 * π * r)} ∧
        ∀ x : X, (x : EuclideanSpace ℝ (Fin 3)) = ρ 1 → ∃ l : Path x x,
          (∀ s : unitInterval,
            (l s : EuclideanSpace ℝ (Fin 3)) = ρ (Circle.exp (2 * π * (s : ℝ)))) ∧
          fromPath (qmk l) = h x := by
  classical
  intro T B
  have hTX : T ⊆ X :=
    (connectedComponentIn_subset _ _).trans hX.polyhedron.isClosed.frontier_subset
  let w : EuclideanSpace ℝ (Fin 3) → Fin (c.1 + 1) → ℝ := fun y =>
    if hy : y ∈ X then (e.symm ⟨y, hy⟩).1 else 0
  let S : Fin L.length → Set (EuclideanSpace ℝ (Fin 3)) := fun i => P '' faceSet c.1 (L.get i)
  let o : Fin L.length → Fin (c.1 + 1) := fun i =>
    if h : ∃ v : Fin (c.1 + 1), (v : ℕ) ∈ L.get i then h.choose else 0
  let φ : Fin L.length → EuclideanSpace ℝ (Fin 3) → ℝ := fun i y =>
    ∑ v : Fin (c.1 + 1), w y v * z (o i) v
  have hw : ∀ x : X, w x = (e.symm x).1 := fun x => dif_pos x.2
  have hwS : ∀ i, ∀ x : X, (x : EuclideanSpace ℝ (Fin 3)) ∈ S i →
      (e.symm x).1 ∈ faceSet c.1 (L.get i) := by
    rintro i x ⟨u, hu, hux⟩
    have hus : u ∈ tetrahedraSpace c :=
      mem_tetrahedraSpace.2 ⟨_, hL _ (List.get_mem _ _), mem_faceSet.1 hu⟩
    rw [show x = e ⟨u, hus⟩ from Subtype.ext ((he _).trans hux).symm, e.symm_apply_apply]
    exact hu
  have ho : ∀ i u, u ∈ faceSet c.1 (L.get i) → (o i : ℕ) ∈ L.get i := fun i u hu => by
    have hex : ∃ v : Fin (c.1 + 1), (v : ℕ) ∈ L.get i := by
      obtain ⟨⟨-, hs⟩, h0⟩ := mem_faceSet.1 hu
      by_contra hno
      push Not at hno
      exact zero_ne_one (hs ▸ (Finset.sum_eq_zero fun v _ => h0 v (hno v)).symm : (0 : ℝ) = 1)
    simp only [o, dif_pos hex]
    exact hex.choose_spec
  obtain ⟨χ, d, p, hc, hp, hp1, hp2, ⟨k, hk, θ, hθc, hθ⟩, hρ⟩ :=
    hX.exists_classTorus hy₀ (G.comp (e.symm : C(X, tetrahedraSpace c))) hkill
      (fun ⟨θ, hθc, hθ⟩ => hne ⟨fun x => 2 * π * θ x.1,
        continuousOn_const.mul (hθc.comp continuous_subtype_val.continuousOn fun x hx => hx),
        fun x hx => (hθ x hx).symm⟩)
      S (fun i => (convex_faceSet _ _).linear_image P) (fun y hy => by
        obtain ⟨m, hm, hu⟩ := mem_tetrahedraSpace.1
          (hcov (e.symm ⟨y, hTX hy⟩) (by rw [e.apply_symm_apply]; exact hy))
        obtain ⟨i, hi⟩ := List.mem_iff_get.1 hm
        refine ⟨i, (e.symm ⟨y, hTX hy⟩).1, hi ▸ mem_faceSet.2 hu, ?_⟩
        rw [← he, e.apply_symm_apply])
      φ (L.length + 2 * M) (by simp)
      (fun i => by
        refine (continuousOn_finsetSum _ fun v _ => ?_)
        refine ContinuousOn.mul ?_ continuousOn_const
        refine ((continuousOn_iff_continuous_domRestrict.2 ?_ :
          ContinuousOn (fun y => w y v) X)).mono fun y hy => hTX hy.2
        exact ((continuous_apply v).comp (continuous_subtype_val.comp e.symm.continuous)).congr
          fun x => (congrFun (hw x) v).symm)
      (fun i x hx => by
        have hu := hwS i x hx.1
        refine ((hG _ (hL _ (List.get_mem _ _)) (o i) (ho i _ hu) (e.symm x)
          (mem_faceSet.1 hu).2).trans ?_).symm
        simp only [φ, hw])
      (fun i y hy y' hy' => by
        have h1 := hwS i ⟨y, hTX hy.2⟩ hy.1
        have h2 := hwS i ⟨y', hTX hy'.2⟩ hy'.1
        simp only [φ, hw ⟨y, hTX hy.2⟩, hw ⟨y', hTX hy'.2⟩]
        refine (abs_weightedSum_sub_le (mem_faceSet.1 h1).1 (mem_faceSet.1 h2).1
          (M := (M : ℝ)) fun v => ?_).trans ?_
        · rw [← Int.cast_abs, Int.abs_eq_natAbs]
          exact_mod_cast hM (o i) v
        · push_cast
          linarith [show (0 : ℝ) ≤ L.length from Nat.cast_nonneg _])
  exact ⟨χ, d, p, hc, hp, hp1, hp2, ⟨k, hk, θ, hθc, hθ⟩, hρ⟩

end IsSeifertLevel

end LowDimensionalTopology.Tower
