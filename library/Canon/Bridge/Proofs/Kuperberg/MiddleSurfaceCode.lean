/-
Every closed connected oriented 3-manifold has the code of a Heegaard diagram.
-/
import Canon.Bridge.Proofs.Kuperberg.CollarCrossing
import Canon.Bridge.Proofs.Manifold3.HeegaardSplitting
import Canon.Lemmas.Manifold3.PointedDiagramCongr
import Canon.Other.Proofs.Lemmas.Manifold.LevelEmbedding
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.TransverseSystems
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Parallels

/-!
# Heegaard codes from middle surfaces

A middle surface of a Morse flow carries two transverse cut systems which bound discs on the two
sides of its collar. With base points chosen off the crossings they form a Heegaard diagram
with a code.

## Main results

* `Manifold3.exists_isHeegaardCode_ofOther`: the existence of a code.
-/

noncomputable section

open Set Function Topology Metric
open scoped Manifold ContDiff Real

namespace Manifold3

/-- A finite set is listed in strictly increasing order of a function injective on it. -/
theorem exists_list_pairwise_lt {X : Type*} [DecidableEq X] (f : X → ℝ) (s : Finset X) :
    InjOn f s → ∃ l : List X, l.Pairwise (fun x y => f x < f y) ∧ ∀ x, x ∈ l ↔ x ∈ s := by
  induction s using Finset.induction_on_max_value f with
  | empty => exact fun _ => ⟨[], List.Pairwise.nil, by simp⟩
  | insert a s ha hmax ih =>
    intro hf
    obtain ⟨l, hl, hm⟩ := ih (hf.mono (by simp))
    refine ⟨l ++ [a], List.pairwise_append.2 ⟨hl, List.pairwise_singleton _ _, ?_⟩, ?_⟩
    · intro x hx y hy
      rw [List.mem_singleton] at hy
      subst hy
      have hxs := (hm x).1 hx
      refine (hmax x hxs).lt_of_ne fun e => ?_
      exact ha (hf (by simp [hxs]) (by simp) e ▸ hxs)
    · intro x
      simp [hm, or_comm]

variable {M : Type*} [TopologicalSpace M]

/-- A product disc of a system gives a disc bounded by any parametrisation of its middle
circle. -/
theorem exists_disc_of_boundsDiscSystem {m : ℕ} {U F : Set M} {c : Fin m → Set M}
    (h : Canon.Floer.Heegaard.BoundsDiscSystem U F c) (i : Fin m) {α : Circle → M} (hα : IsEmbedding α)
    (hr : range α = c i) :
    ∃ D : closedBall (0 : ℂ) 1 → M, IsEmbedding D ∧ range D ⊆ U ∧
      (∀ z, D z ∈ F ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → D z = α u := by
  obtain ⟨e, he, -, -⟩ := h
  obtain ⟨hei, heU, heF, hec⟩ := he i
  let L := Complex.orthonormalBasisOneI.repr
  let j : closedBall (0 : ℂ) 1 → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (-1 : ℝ) 1 :=
    fun z => (⟨L z, mem_closedBall_zero_iff.2
      ((L.norm_map z).trans_le (mem_closedBall_zero_iff.1 z.2))⟩, ⟨0, by norm_num⟩)
  have hj : IsEmbedding j := by
    have : CompactSpace (closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    refine (Continuous.isClosedEmbedding (by fun_prop) fun z w e => ?_).isEmbedding
    exact Subtype.ext (L.injective (congrArg (fun p => (p.1 : EuclideanSpace ℝ (Fin 2))) e))
  let D₀ : closedBall (0 : ℂ) 1 → M := e i ∘ j
  have hD₀ : IsEmbedding D₀ := hei.comp hj
  let ι : Circle → closedBall (0 : ℂ) 1 := fun u =>
    ⟨(u : ℂ), mem_closedBall_zero_iff.2 u.norm_coe.le⟩
  have hι : IsEmbedding ι := (Continuous.isClosedEmbedding (by fun_prop)
    fun u v (e : ι u = ι v) => Circle.ext (congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ)) e)).isEmbedding
  have hrι : range (D₀ ∘ ι) = c i := by
    rw [← hec]
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨j (ι u), ⟨(L.norm_map _).trans u.norm_coe, rfl⟩, rfl⟩
    · rintro ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
      have hu : ‖L.symm (z : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
        rw [L.symm.norm_map]
        exact hz
      refine ⟨⟨L.symm z, mem_sphere_zero_iff_norm.2 hu⟩, congrArg (e i) (Prod.ext ?_ ?_)⟩
      · exact Subtype.ext (L.apply_symm_apply _)
      · exact Subtype.ext ht.symm
  obtain ⟨D, hD, hDr, hDn, hDb⟩ := exists_disc_of_range_eq (hD₀.comp hι) hα (hr.trans hrι.symm)
    hD₀ fun z u hz => congrArg D₀ (Subtype.ext hz)
  refine ⟨D, hD, hDr ▸ (range_comp_subset_range _ _).trans heU, fun z => ?_, hDb⟩
  obtain ⟨z', hz', hn⟩ := hDn z
  rw [hz', ← hn]
  refine (heF (j z')).trans ?_
  simp [j]

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- Off finitely many crossings a curve has base points. -/
theorem exists_param_notMem_ranges [T2Space S] [IsManifold (𝓡 2) ∞ S]
    (o : Canon.ManifoldOrientation (𝓡 2) S) (a : Canon.SimpleClosedCurve (𝓡 2) S) {g : ℕ}
    (b : Fin g → Canon.SimpleClosedCurve (𝓡 2) S) (ht : ∀ j, a.IsTransverse (b j)) :
    ∃ σ : ℝ, a σ ∉ ⋃ j, (b j).range := by
  have hfin : (⋃ j, Icc (0 : ℝ) 1 ∩ a.toFun ⁻¹' (b j).range).Finite :=
    finite_iUnion fun j => Canon.finite_crossings o (ht j).symm 0 1
  obtain ⟨σ, hσ, hn⟩ := (Icc_infinite (zero_lt_one' ℝ)).exists_notMem_finite hfin
  refine ⟨σ, fun h => hn ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 h
  exact mem_iUnion.2 ⟨j, hσ, hj⟩

/-- A closed connected oriented 3-manifold has a Heegaard diagram with a code. -/
theorem exists_isHeegaardCode_ofOther (T : Canon.ClosedOrientedManifold 3)
    [ConnectedSpace T.carrier] :
    ∃ (g n : ℕ) (H₁ H₂ : Set T.carrier) (α β : Fin g → Circle → T.carrier)
      (lower upper : Fin g → List (Fin n)) (ε : Fin n → ℤˣ),
      IsHeegaardCode (Manifold.Orientation.ofOther T.orientation) H₁ H₂ α β lower upper ε := by
  classical
  obtain ⟨F, m, g, a, b, hab, hs, hr, -, hlow, hhigh⟩ :=
    Canon.exists_middleSurface_transverse_systems T
  have hsplit := Bridge.isHeegaardSplitting_ofOther hs
  set H₁ := m.sideBelow 0
  set H₂ := m.reverse.sideBelow 0
  have h₁ : ∀ p t, m.collar (p, t) ∈ H₁ ↔ t ≤ 0 := fun p t => m.collar_mem_sideBelow_iff
  have h₂ : ∀ p t, m.collar (p, t) ∈ H₂ ↔ 0 ≤ t := fun p t => by
    rw [show m.collar (p, t) = m.reverse.collar (p, -t) by rw [m.reverse_collar, neg_neg]]
    exact m.reverse.collar_mem_sideBelow_iff.trans neg_nonpos
  let C₀ : m.surface.carrier → T.carrier := fun p => m.collar (p, 0)
  have hC₀ : IsEmbedding C₀ := (Continuous.isClosedEmbedding
    (m.isLocalDiffeomorph.contMDiff.continuous.comp (by fun_prop))
    fun p q e => congrArg Prod.fst (m.injective e)).isEmbedding
  -- the parametrised circles
  choose fa hfa hfaγ using fun i => (a.curve i).exists_isSmoothEmbedding_circle m.surface.orientation
  choose fb hfb hfbγ using fun j => (b.curve j).exists_isSmoothEmbedding_circle m.surface.orientation
  choose σ hσ using fun i => exists_param_notMem_ranges m.surface.orientation (a.curve i) b.curve
    (hab i)
  choose τ hτ using fun j => exists_param_notMem_ranges m.surface.orientation (b.curve j) a.curve
    fun i => (hab i j).symm
  let α : Fin g → Circle → T.carrier := fun i z =>
    C₀ (fa i (Circle.exp (2 * π * σ i) * z))
  let β : Fin g → Circle → T.carrier := fun j z =>
    C₀ (fb j (Circle.exp (2 * π * τ j) * z))
  have hα : ∀ i (u : ℝ), α i (Circle.exp (2 * π * u)) = C₀ (a.curve i (σ i + u)) := fun i u => by
    show C₀ _ = _
    rw [← Circle.exp_add, ← mul_add, hfaγ]
  have hβ : ∀ j (u : ℝ), β j (Circle.exp (2 * π * u)) = C₀ (b.curve j (τ j + u)) := fun j u => by
    show C₀ _ = _
    rw [← Circle.exp_add, ← mul_add, hfbγ]
  have hexp : ∀ z : Circle, ∃ u ∈ Ico (0 : ℝ) 1, Circle.exp (2 * π * u) = z := fun z => by
    obtain ⟨r, rfl⟩ := Circle.exp_surjective z
    refine ⟨Int.fract (r / (2 * π)), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
    rw [Circle.exp_eq_exp]
    refine ⟨-⌊r / (2 * π)⌋, ?_⟩
    rw [Int.fract]
    push_cast
    field_simp
    ring
  have hrange : ∀ (γ : Canon.SimpleClosedCurve (𝓡 2) m.surface.carrier) (δ : Circle → T.carrier)
      (c : ℝ), (∀ u : ℝ, δ (Circle.exp (2 * π * u)) = C₀ (γ (c + u))) →
      range δ = C₀ '' γ.range := by
    intro γ δ c hδ
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨u, -, rfl⟩ := hexp z
      exact ⟨_, mem_range_self (c + u), (hδ u).symm⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨Circle.exp (2 * π * (t - c)), by rw [hδ, add_sub_cancel]⟩
  have hrα : ∀ i, range (α i) = C₀ '' (a.curve i).range := fun i => hrange _ _ (σ i) (hα i)
  have hrβ : ∀ j, range (β j) = C₀ '' (b.curve j).range := fun j => hrange _ _ (τ j) (hβ j)
  have hαe : ∀ i, IsEmbedding (α i) := fun i =>
    (hC₀.comp (hfa i).isEmbedding).comp (Homeomorph.mulLeft _).isEmbedding
  have hβe : ∀ j, IsEmbedding (β j) := fun j =>
    (hC₀.comp (hfb j).isEmbedding).comp (Homeomorph.mulLeft _).isEmbedding
  have hαs : ∀ i, range (α i) ⊆ H₁ ∩ H₂ := fun i => by
    rw [← hr, hrα]
    exact image_subset_range _ _
  have hβs : ∀ j, range (β j) ⊆ H₁ ∩ H₂ := fun j => by
    rw [← hr, hrβ]
    exact image_subset_range _ _
  have hdiag : IsHeegaardDiagram g H₁ H₂ α β :=
    { isHeegaardSplitting := hsplit
      lower_isEmbedding := hαe
      upper_isEmbedding := hβe
      lower_subset := hαs
      upper_subset := hβs
      lower_disjoint := fun i i' h => by
        simp only [hrα]
        exact (disjoint_image_iff hC₀.injective).2 (a.isCutSystem.1 h)
      upper_disjoint := fun i i' h => by
        simp only [hrβ]
        exact (disjoint_image_iff hC₀.injective).2 (b.isCutSystem.1 h)
      lower_bounds := fun i => by
        obtain ⟨D, hD, hDU, hDF, hDb⟩ := exists_disc_of_boundsDiscSystem hlow i (hαe i) (hrα i)
        exact ⟨D, hD, hDU, fun z => Iff.trans
          ⟨fun h => ⟨hDU (mem_range_self z), h⟩, fun h => h.2⟩ (hDF z), hDb⟩
      upper_bounds := fun j => by
        obtain ⟨D, hD, hDU, hDF, hDb⟩ := exists_disc_of_boundsDiscSystem hhigh j (hβe j) (hrβ j)
        exact ⟨D, hD, hDU, fun z => Iff.trans
          ⟨fun h => ⟨h, hDU (mem_range_self z)⟩, fun h => h.1⟩ (hDF z), hDb⟩
      lower_connected := by
        simp only [hrα, ← image_iUnion, ← hr]
        rw [← image_univ, ← image_sdiff hC₀.injective, ← compl_eq_univ_sdiff]
        exact a.isCutSystem.2.image C₀ hC₀.continuous.continuousOn
      upper_connected := by
        simp only [hrβ, ← image_iUnion, ← hr]
        rw [← image_univ, ← image_sdiff hC₀.injective, ← compl_eq_univ_sdiff]
        exact b.isCutSystem.2.image C₀ hC₀.continuous.continuousOn }
  -- the labels of the crossings
  let A : Fin g → Set ℝ := fun i =>
    Ioo 0 1 ∩ (fun u => a.curve i (σ i + u)) ⁻¹' ⋃ j, (b.curve j).range
  have hA : ∀ i, (A i).Finite := fun i => by
    refine Finite.subset ((finite_iUnion fun j => Canon.finite_crossings m.surface.orientation
      (hab i j).symm (σ i) (σ i + 1)).image fun t => t - σ i) ?_
    rintro u ⟨hu, hj⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hj
    exact ⟨σ i + u, mem_iUnion.2 ⟨j, ⟨by linarith [hu.1], by linarith [hu.2]⟩, hj⟩, by ring⟩
  let P := Σ i, A i
  have : ∀ i, Fintype (A i) := fun i => (hA i).fintype
  let lab : Fin (Fintype.card P) ≃ P := (Fintype.equivFin P).symm
  let iI : Fin (Fintype.card P) → Fin g := fun x => (lab x).1
  let u : Fin (Fintype.card P) → ℝ := fun x => ((lab x).2 : ℝ)
  have hu : ∀ x, u x ∈ Ioo (0 : ℝ) 1 := fun x => (lab x).2.2.1
  have hv : ∀ x, ∃ j, ∃ v ∈ Ioo (0 : ℝ) 1,
      b.curve j (τ j + v) = a.curve (iI x) (σ (iI x) + u x) := by
    intro x
    obtain ⟨j, t, ht⟩ := mem_iUnion.1 (lab x).2.2.2
    have hper : b.curve j (τ j + Int.fract (t - τ j)) = b.curve j t := by
      have e : τ j + Int.fract (t - τ j) = t - (⌊t - τ j⌋ : ℤ) * 1 := by
        rw [Int.fract]; ring
      rw [e]
      exact (b.curve j).periodic.sub_int_mul_eq _
    refine ⟨j, _, ⟨(Int.fract_nonneg _).lt_of_ne fun e => hτ j ?_, Int.fract_lt_one _⟩,
      hper.trans ht⟩
    rw [← e, add_zero] at hper
    exact mem_iUnion.2 ⟨iI x, σ (iI x) + u x, (hper.trans ht).symm⟩
  choose jJ v hvI hpt using hv
  have hcross : ∀ x, ∃ ε : ℤˣ, IsHeegaardCrossing (Manifold.Orientation.ofOther T.orientation)
      H₁ H₂ (α (iI x)) (β (jJ x)) (Circle.exp (2 * π * u x)) (Circle.exp (2 * π * v x)) ε := by
    intro x
    refine exists_isHeegaardCrossing_of_collar T m.isLocalDiffeomorph m.injective hsplit h₁ h₂
      (hab (iI x) (jJ x)) (hpt x).symm (hαe _) (hβe _) (hαs _) (hβs _) (fun w => ?_) fun w => ?_
    · rw [← Circle.exp_add, ← mul_add, hα, add_assoc]
    · rw [← Circle.exp_add, ← mul_add, hβ, add_assoc]
  choose ε hε using hcross
  have hinjA : ∀ i, ∀ w ∈ Ioo (0 : ℝ) 1, ∀ w' ∈ Ioo (0 : ℝ) 1,
      a.curve i (σ i + w) = a.curve i (σ i + w') → w = w' := by
    intro i w hw w' hw' e
    obtain ⟨k, hk⟩ := (a.curve i).injective_mod _ _ e
    have hk1 : (k : ℝ) < 1 := by linarith [hw.1, hw'.2]
    have hk2 : (-1 : ℝ) < k := by linarith [hw.2, hw'.1]
    have hk0 : k = 0 := by
      have : k < 1 := by exact_mod_cast hk1
      have : -1 < k := by exact_mod_cast hk2
      omega
    rw [hk0, Int.cast_zero] at hk
    linarith
  have hinj : ∀ x y, a.curve (iI x) (σ (iI x) + u x) = a.curve (iI y) (σ (iI y) + u y) →
      x = y := by
    intro x y e
    have hi : iI x = iI y := by
      by_contra h
      exact disjoint_left.1 (a.isCutSystem.1 h) (mem_range_self (σ (iI x) + u x))
        (e ▸ mem_range_self (σ (iI y) + u y))
    refine lab.injective (Sigma.subtype_ext hi ?_)
    rw [← hi] at e
    exact hinjA _ _ (hu x) _ (hu y) e
  have hkey : ∀ x, C₀ (a.curve (iI x) (σ (iI x) + u x)) = α (iI x) (Circle.exp (2 * π * u x)) :=
    fun x => (hα _ _).symm
  choose lower hlower hlower' using fun i₀ => exists_list_pairwise_lt
    (fun x => 2 * π * u x) (Finset.univ.filter fun x => iI x = i₀) fun x hx y hy e => by
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at hx hy
      refine hinj x y ?_
      rw [hx, hy, mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) e]
  choose upper hupper hupper' using fun j₀ => exists_list_pairwise_lt
    (fun x => 2 * π * v x) (Finset.univ.filter fun x => jJ x = j₀) fun x hx y hy e => by
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at hx hy
      refine hinj x y ?_
      rw [← hpt x, ← hpt y, hx, hy, mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) e]
  have h2π : (0 : ℝ) < 2 * π := by positivity
  refine ⟨g, _, H₁, H₂, α, β, lower, upper, ε, hdiag, iI, jJ, fun x => 2 * π * u x,
    fun x => 2 * π * v x, fun x => ⟨⟨mul_pos h2π (hu x).1, mul_lt_of_lt_one_right h2π (hu x).2⟩,
      mul_pos h2π (hvI x).1, mul_lt_of_lt_one_right h2π (hvI x).2⟩, hε,
    fun x y e => hinj x y (hC₀.injective (by rwa [hkey, hkey])), fun i₀ j₀ w z e => ?_,
    fun i₀ => ⟨hlower i₀, fun x => (hlower' i₀ x).trans (by simp)⟩,
    fun j₀ => ⟨hupper j₀, fun x => (hupper' j₀ x).trans (by simp)⟩⟩
  obtain ⟨r, hr', rfl⟩ := hexp w
  obtain ⟨r', -, rfl⟩ := hexp z
  rw [hα, hβ] at e
  have e' := hC₀.injective e
  have hr0 : r ≠ 0 := fun h0 => hσ i₀ (mem_iUnion.2 ⟨j₀, _, by rw [← e', h0, add_zero]⟩)
  refine ⟨lab.symm ⟨i₀, r, ⟨hr'.1.lt_of_ne hr0.symm, hr'.2⟩, mem_iUnion.2 ⟨j₀, _, e'.symm⟩⟩, ?_⟩
  exact congrArg (fun q : P => α q.1 (Circle.exp (2 * π * (q.2 : ℝ)))) (lab.apply_symm_apply _)

end Manifold3

end
