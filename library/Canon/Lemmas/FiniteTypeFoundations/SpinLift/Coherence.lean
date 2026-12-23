/-
Potentials of flat weights on all tetrahedra.
-/
import Canon.Lemmas.FiniteTypeFoundations.SpinLift.EdgePotential
import Canon.Lemmas.FundamentalGroup.Sphere
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Potentials of flat weights

Flat weights of the faces have a potential at every point of the open cone. At a centre the
tetrahedra there form a simply connected sphere of the points near it, at each of which a
potential is given; the open cone itself is convex, so a potential on all tetrahedra follows.

## Main results

* `FiniteTypeFoundations.SpinLift.IsFlat.exists_potential`
-/

noncomputable section

open Filter Topology Set Metric
open Hyperbolic.SiteCells Hyperbolic.SiteCells.Sites

namespace FiniteTypeFoundations.SpinLift

variable {ι : Type*} {S : Sites ι} {C : S.Centres}

/-- Nonnegative combinations of the centres of a tetrahedron are in its cone. -/
theorem sum_mem_coneOn (T : S.Tetrahedron) {a : Fin 4 → ℝ} (ha : ∀ j, 0 ≤ a j) :
    ∑ j, a j • C.centre (T.vertex j) ∈ C.coneOn T.cells := by
  classical
  refine ⟨fun A => ∑ j, if T.vertex j = A then a j else 0, fun A _ =>
    Finset.sum_nonneg fun j _ => by split_ifs; exacts [ha j, le_rfl], ?_⟩
  rw [Tetrahedron.cells, Finset.sum_image T.strictMono_vertex.injective.injOn]
  simp [T.strictMono_vertex.injective.eq_iff]

/-- A point in the cone of a tetrahedron is a nonnegative combination of its centres. -/
theorem exists_coefficients_of_mem (T : S.Tetrahedron) {x : Space}
    (hx : x ∈ C.coneOn T.cells) :
    ∃ a : Fin 4 → ℝ, (∀ j, 0 ≤ a j) ∧ ∑ j, a j • C.centre (T.vertex j) = x := by
  classical
  obtain ⟨w, hw, rfl⟩ := hx
  exact ⟨fun j => w (T.vertex j), fun j => hw _ (T.vertex_mem_cells j),
    by rw [Tetrahedron.cells, Finset.sum_image T.strictMono_vertex.injective.injOn]⟩

/-- The spatial directions. -/
def spatial : EuclideanSpace ℝ (Fin 3) →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (0, w 0, ⟨w 1, w 2⟩)
      map_add' := fun w w' => Prod.ext (by simp) (Prod.ext (by simp) (Complex.ext (by simp)
        (by simp)))
      map_smul' := fun c w => Prod.ext (by simp) (Prod.ext (by simp) (Complex.ext (by simp)
        (by simp))) }

/-- The spatial part of a point off a vector. -/
def spatialPart (v : Space) : Space →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun y := !₂[y.2.1 - y.1 / v.1 * v.2.1, y.2.2.re - y.1 / v.1 * v.2.2.re,
    y.2.2.im - y.1 / v.1 * v.2.2.im]
  map_add' y y' := by
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp <;> ring
  map_smul' c y := by
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp <;> ring

/-- A point is a multiple of a future vector and a spatial vector. -/
theorem spatial_spatialPart {v : Space} (hv : v ∈ future) (y : Space) :
    spatial (spatialPart v y) = y - (y.1 / v.1) • v := by
  refine Prod.ext ?_ (Prod.ext ?_ (Complex.ext ?_ ?_)) <;>
    simp [spatial, spatialPart, hv.1.ne']

/-- The spatial part of a spatial vector. -/
theorem spatialPart_spatial (v : Space) (w : EuclideanSpace ℝ (Fin 3)) :
    spatialPart v (spatial w) = w := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [spatial, spatialPart]

/-- The spatial part of the vector itself vanishes. -/
theorem spatialPart_self {v : Space} (hv : v ∈ future) : spatialPart v v = 0 := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [spatialPart, hv.1.ne']

variable {G : Type*} [Group G] {u : S.Tetrahedron → Fin 4 → G}

/-- **Flat weights have a potential at a centre.** -/
theorem IsFlat.exists_potential_centre (hu : IsFlat C u) {A : Finset ι}
    {w₀ : Finset ι → ℝ} {x : Space} (hr : C.IsRep {A} w₀ x) (hx : x ∈ future) :
    ∃ p, IsPotentialOn (Tetrahedron.neighbour C) u (starAt C x) p := by
  classical
  set v := C.centre A
  have hw₀ : 0 < w₀ A := hr.pos A (Finset.mem_singleton_self A)
  have hxv : w₀ A • v = x := by simpa using hr.sum_eq
  have hv : v ∈ future := by
    have := smul_mem_future (inv_pos.2 hw₀) hx
    rwa [← hxv, inv_smul_smul₀ hw₀.ne'] at this
  have hrv : C.IsRep {A} (fun _ => 1) v :=
    ⟨hr.nonempty, hr.isCell, hr.chain, fun _ _ => one_pos, by simp [v]⟩
  rw [starAt_eq hr hx, ← starAt_eq hrv hv]
  have hStar := starAt_eq hrv hv
  have hfin := finite_starAt C hv
  obtain ⟨T₁, hT₁⟩ := starAt_nonempty C hv
  have hA₁ : A ∈ T₁.cells := by
    rw [hStar] at hT₁
    exact hT₁ (Finset.mem_singleton_self A)
  obtain ⟨i₀, hi₀⟩ := T₁.mem_cells.1 hA₁
  have hidx : ∀ T ∈ starAt C v, T.vertex i₀ = A := fun T hT => by
    rw [hStar] at hT
    rw [vertex_eq_of_subset (T := T₁) hT (by rw [hi₀]; exact Finset.mem_singleton_self A) C, hi₀]
  let basis : S.Tetrahedron → Module.Basis (Fin 4) ℝ Space := fun T =>
    basisOfLinearIndependentOfCardEqFinrank (T.linearIndependent C)
      (by rw [Fintype.card_fin, finrank_space])
  let coef : S.Tetrahedron → Space →ₗ[ℝ] ℝ := fun T => (basis T).coord i₀
  have hcoef : ∀ T j, coef T (C.centre (T.vertex j)) = if j = i₀ then 1 else 0 := fun T j => by
    have e : basis T j = C.centre (T.vertex j) :=
      congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) j
    rw [← e]
    simp [coef, Finsupp.single_apply]
  have hcoef' : ∀ T (a : Fin 4 → ℝ), coef T (∑ j, a j • C.centre (T.vertex j)) = a i₀ :=
    fun T a => by simp [map_sum, hcoef]
  have hev : ∀ᶠ z in 𝓝 v, z ∈ future ∧ starAt C z ⊆ starAt C v ∧
      ∀ T ∈ starAt C v, 0 < coef T z := by
    refine (isOpen_future.eventually_mem hv).and ((eventually_starAt_subset C hv).and
      ((eventually_all_finite hfin).2 fun T hT => ?_))
    refine (((coef T).continuous_of_finiteDimensional).tendsto v).eventually_const_lt ?_
    rw [show v = C.centre (T.vertex i₀) by rw [hidx T hT], hcoef, if_pos rfl]
    exact one_pos
  obtain ⟨r, hr0, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set δ := r / (‖spatial‖ + 1)
  have hδ : 0 < δ := div_pos hr0 (by positivity)
  let z : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Space := fun e => v + δ • spatial e.1
  have hz : ∀ e, z e ∈ future ∧ starAt C (z e) ⊆ starAt C v ∧
      ∀ T ∈ starAt C v, 0 < coef T (z e) := fun e => by
    refine hball ?_
    show dist (v + δ • spatial e.1) v < r
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
    have h1 : ‖spatial e.1‖ ≤ ‖spatial‖ := by
      simpa [norm_eq_of_mem_sphere e] using spatial.le_opNorm e.1
    calc δ * ‖spatial e.1‖ ≤ δ * ‖spatial‖ := mul_le_mul_of_nonneg_left h1 hδ.le
      _ < δ * (‖spatial‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hδ
      _ = r := div_mul_cancel₀ r (by positivity)
  have hzv : ∀ (e : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (c : ℝ), z e ≠ c • v := fun e c h => by
    have h' := congrArg (spatialPart v) h
    simp only [z, map_add, map_smul, spatialPart_self hv, spatialPart_spatial, smul_zero, zero_add,
      smul_eq_zero, hδ.ne', false_or] at h'
    exact one_ne_zero (by rw [← norm_eq_of_mem_sphere e, h', norm_zero] : (1 : ℝ) = 0)
  have hzc : Continuous z := by fun_prop
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  -- a triangle opposite the centre gives the points of the sphere in its tetrahedron
  let Δ : Set (Fin 4 → ℝ) := {c | (∀ j, 0 ≤ c j) ∧ c i₀ = 0 ∧ ∑ j, c j = 1}
  let proj : S.Tetrahedron → (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin 3) := fun T c =>
    spatialPart v (∑ j, c j • C.centre (T.vertex j))
  have hproj : ∀ T ∈ starAt C v, ∀ c ∈ Δ, proj T c ≠ 0 := by
    rintro T hT c ⟨-, hc0, hc1⟩ h
    have e := spatial_spatialPart hv (∑ j, c j • C.centre (T.vertex j))
    rw [show spatialPart v _ = 0 from h, map_zero, eq_comm, sub_eq_zero] at e
    have hall : ∀ j, c j = 0 := by
      intro j
      rcases eq_or_ne j i₀ with rfl | hj
      · exact hc0
      · have h' := congrArg ((basis T).coord j) e
        rw [map_sum, map_smul, show v = C.centre (T.vertex i₀) by rw [hidx T hT]] at h'
        simp only [map_smul, ← show ∀ i, basis T i = C.centre (T.vertex i) from
          congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _)] at h'
        simpa [Finsupp.single_apply, hj.symm] using h'
    simp [hall] at hc1
  have hmem : ∀ T ∈ starAt C v, ∀ c ∈ Δ, ∀ e : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      e.1 = ‖proj T c‖⁻¹ • proj T c → T ∈ starAt C (z e) := by
    rintro T hT c ⟨hc, hc0, hc1⟩ e he
    set y := ∑ j, c j • C.centre (T.vertex j)
    set s := δ * ‖proj T c‖⁻¹
    have hs : 0 ≤ s := mul_nonneg hδ.le (inv_nonneg.2 (norm_nonneg _))
    have hze : z e = ∑ j, (if j = i₀ then 1 - s * (y.1 / v.1) else s * c j) •
        C.centre (T.vertex j) := by
      have hy : ∀ j, (if j = i₀ then 1 - s * (y.1 / v.1) else s * c j) • C.centre (T.vertex j) =
          (if j = i₀ then (1 - s * (y.1 / v.1)) • v else 0) +
            s • (c j • C.centre (T.vertex j)) := by
        intro j
        split_ifs with hj
        · rw [hj, hidx T hT, hc0]; simp [v]
        · rw [zero_add, smul_smul]
      rw [Finset.sum_congr rfl fun j _ => hy j, Finset.sum_add_distrib, Finset.sum_ite_eq',
        if_pos (Finset.mem_univ i₀), ← Finset.smul_sum]
      show v + δ • spatial e.1 = _ + s • y
      rw [he, map_smul, smul_smul, show spatial (proj T c) = y - (y.1 / v.1) • v from
        spatial_spatialPart hv y]
      module
    have hpos := (hz e).2.2 T hT
    rw [hze, hcoef', if_pos rfl] at hpos
    rw [starAt, mem_ofPred_eq, hze]
    refine sum_mem_coneOn T fun j => ?_
    split_ifs
    exacts [hpos.le, mul_nonneg hs (hc j)]
  obtain ⟨Ψ, hΨ⟩ := exists_potential (nb := Tetrahedron.neighbour C) (u := u)
    (fun e => starAt C (z e)) (fun e => starAt_nonempty C (hz e).1)
    (fun e => hzc.continuousAt.eventually (eventually_starAt_subset C (hz e).1))
    (fun e => isStepConnected_starAt C (hz e).1)
    (fun e => by
      obtain ⟨σ, w, hrep⟩ := C.exists_isRep (hz e).1
      refine hu.exists_potential_starAt hrep (hz e).1 ?_
      obtain ⟨T, hT⟩ := starAt_nonempty C (hz e).1
      have hTv := (hz e).2.1 hT
      rw [starAt_eq hrep (hz e).1] at hT
      have hA : A ∈ σ := by
        by_contra hA
        refine ((hz e).2.2 T hTv).ne' ?_
        rw [← hrep.sum_eq, map_sum]
        refine Finset.sum_eq_zero fun B hB => ?_
        obtain ⟨j, rfl⟩ := T.mem_cells.1 (hT hB)
        rw [map_smul, hcoef, if_neg, smul_zero]
        rintro rfl
        exact hA (hidx T hTv ▸ hB)
      by_contra hcard
      have h1 : σ = {A} := (Finset.eq_singleton_iff_unique_mem).2
        ⟨hA, fun B hB => Finset.card_le_one.1 (by omega) B hB A hA⟩
      refine hzv e (w A) ?_
      rw [← hrep.sum_eq, h1, Finset.sum_singleton])
    (fun T => by
      by_cases hT : T ∈ starAt C v
      swap
      · have : {e | T ∈ starAt C (z e)} = ∅ :=
          eq_empty_of_forall_notMem fun e he => hT ((hz e).2.1 he)
        rw [this]
        exact isPreconnected_empty
      rw [← IsInducing.subtypeVal.isPreconnected_image]
      have hΔ : IsPreconnected Δ := by
        refine (Convex.isPreconnected ?_)
        rintro c ⟨hc, hc0, hc1⟩ d ⟨hd, hd0, hd1⟩ p q hp hq hpq
        refine ⟨fun j => add_nonneg (mul_nonneg hp (hc j)) (mul_nonneg hq (hd j)), ?_, ?_⟩
        · simp [hc0, hd0]
        · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hc1, hd1, hpq]
      suffices himg : Subtype.val '' {e | T ∈ starAt C (z e)} =
          (fun c => ‖proj T c‖⁻¹ • proj T c) '' Δ by
        rw [himg]
        have hpc : Continuous (proj T) :=
          (spatialPart v).continuous_of_finiteDimensional.comp (by fun_prop)
        exact hΔ.image _ ((hpc.norm.continuousOn.inv₀ fun c hc =>
          norm_ne_zero_iff.2 (hproj T hT c hc)).smul hpc.continuousOn)
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨e, he, rfl⟩
        obtain ⟨a, ha, hae⟩ := exists_coefficients_of_mem T he
        set s := ∑ j, Function.update a i₀ 0 j
        have hsum : ∑ j, Function.update a i₀ 0 j • C.centre (T.vertex j) = z e - a i₀ • v := by
          rw [← hae, eq_sub_iff_add_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
            Function.update_self, zero_smul, zero_add,
            show v = C.centre (T.vertex i₀) by rw [hidx T hT],
            Finset.sum_congr rfl fun j hj => by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)],
            add_comm]
          exact Finset.add_sum_erase _ (fun j => a j • C.centre (T.vertex j)) (Finset.mem_univ i₀)
        have hnn : ∀ j, 0 ≤ Function.update a i₀ 0 j := fun j => by
          rw [Function.update_apply]
          split_ifs
          exacts [le_rfl, ha j]
        have hs : 0 < s := by
          refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ => hnn j) fun h0 => ?_
          have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnn j).1 h0.symm
          rw [Finset.sum_eq_zero fun j hj => by rw [hall j hj, zero_smul], eq_comm,
            sub_eq_zero] at hsum
          exact hzv e _ hsum
        refine ⟨fun j => s⁻¹ * Function.update a i₀ 0 j, ⟨fun j =>
          mul_nonneg (inv_nonneg.2 hs.le) (hnn j), by simp, ?_⟩, ?_⟩
        · rw [← Finset.mul_sum]
          exact inv_mul_cancel₀ hs.ne'
        · have hp : proj T (fun j => s⁻¹ * Function.update a i₀ 0 j) = (s⁻¹ * δ) • e.1 := by
            simp only [proj, mul_smul, ← Finset.smul_sum, hsum, z]
            rw [map_smul, map_sub, map_add, map_smul, map_smul, spatialPart_self hv,
              spatialPart_spatial, smul_zero, sub_zero, zero_add]
          dsimp only
          rw [hp, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs,
            abs_of_pos (mul_pos (inv_pos.2 hs) hδ), smul_smul,
            inv_mul_cancel₀ (mul_pos (inv_pos.2 hs) hδ).ne', one_smul]
      · rintro _ ⟨c, hc, rfl⟩
        refine ⟨⟨‖proj T c‖⁻¹ • proj T c, ?_⟩, hmem T hT c hc _ rfl, rfl⟩
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 (hproj T hT c hc))])
  refine ⟨Ψ, fun T hT k hk => ?_⟩
  obtain ⟨j, hj₀, hjk⟩ : ∃ j, j ≠ i₀ ∧ j ≠ k :=
    (show ∀ a b : Fin 4, ∃ j, j ≠ a ∧ j ≠ b by decide) i₀ k
  have hc : Pi.single j (1 : ℝ) ∈ Δ :=
    ⟨fun i => by rw [Pi.single_apply]; split_ifs <;> simp, by simp [hj₀.symm], by simp⟩
  have hsame : proj (Tetrahedron.neighbour C T k) (Pi.single j 1) = proj T (Pi.single j 1) := by
    simp [proj, Tetrahedron.neighbour_vertex C T hjk]
  let e : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨‖proj T (Pi.single j 1)‖⁻¹ • proj T (Pi.single j 1), by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (hproj T hT _ hc))]⟩
  exact hΨ e T (hmem T hT _ hc e rfl) k (hmem _ hk _ hc e (by rw [hsame]))

/-- **Flat weights have a potential.** -/
theorem IsFlat.exists_potential (hu : IsFlat C u) :
    ∃ Ψ : S.Tetrahedron → G, ∀ T k, Ψ (Tetrahedron.neighbour C T k) = u T k * Ψ T := by
  classical
  have hne : future.Nonempty := ⟨(1, 1, 0), one_pos, by simp [quad]⟩
  have : ContractibleSpace future := convex_future.contractibleSpace hne
  have : SimplyConnectedSpace future := SimplyConnectedSpace.ofContractible future
  have := isOpen_future.locallyPathConnectedSpace
  obtain ⟨Ψ, hΨ⟩ := SpinLift.exists_potential (nb := Tetrahedron.neighbour C) (u := u)
    (fun x : future => starAt C x.1) (fun x => starAt_nonempty C x.2)
    (fun x => continuous_subtype_val.continuousAt.eventually (eventually_starAt_subset C x.2))
    (fun x => isStepConnected_starAt C x.2)
    (fun x => by
      obtain ⟨σ, w, hr⟩ := C.exists_isRep x.2
      by_cases h2 : 2 ≤ σ.card
      · exact hu.exists_potential_starAt hr x.2 h2
      · have := hr.nonempty.card_pos
        obtain ⟨A, rfl⟩ := Finset.card_eq_one.1 (by omega : σ.card = 1)
        exact hu.exists_potential_centre hr x.2)
    (fun T => by
      rw [← IsInducing.subtypeVal.isPreconnected_image]
      convert ((convex_future.inter (convex_coneOn C T.cells)).isPreconnected) using 1
      ext y
      exact ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h1, h2⟩ => ⟨⟨y, h1⟩, h2, rfl⟩⟩)
  refine ⟨Ψ, fun T k => ?_⟩
  set σ := T.cells.erase (T.vertex k)
  have hcard : σ.card = 3 := by
    rw [Finset.card_erase_of_mem (T.vertex_mem_cells k), T.card_cells]
  have hchain : Centres.IsChainOfCells S σ :=
    T.isChainOfCells_cells.subset (Finset.erase_subset _ _) (Finset.card_pos.1 (by omega))
  have hy := hchain.sum_mem_future (C := C) (w := fun _ => 1) (fun _ _ => one_pos) (by omega)
  have hr : C.IsRep σ (fun _ => 1) (∑ B ∈ σ, (1 : ℝ) • C.centre B) :=
    ⟨hchain.nonempty, hchain.isCell, hchain.chain, fun _ _ => one_pos, rfl⟩
  have hst := starAt_eq hr hy
  refine hΨ ⟨_, hy⟩ T (hst ▸ Finset.erase_subset _ _) k (hst ▸ fun B hB => ?_)
  obtain ⟨hne', hB⟩ := Finset.mem_erase.1 hB
  obtain ⟨i, rfl⟩ := T.mem_cells.1 hB
  rw [← Tetrahedron.neighbour_vertex C T (show i ≠ k from fun e => hne' (e ▸ rfl))]
  exact Tetrahedron.vertex_mem_cells _ i

end FiniteTypeFoundations.SpinLift

end
