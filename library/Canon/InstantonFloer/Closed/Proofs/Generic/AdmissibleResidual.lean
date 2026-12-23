/-
Admissible perturbations are residual among the small ones, from pieces of the trajectories.
-/
import Canon.InstantonFloer.Closed.Proofs.Compact.CriticalLimit
import Canon.InstantonFloer.Closed.Proofs.Generic.Nondegenerate
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.Residual

/-!
# Admissible perturbations are residual

The small perturbations whose critical points are all non-degenerate form a dense open subset of
the small ones.  If over it the trajectories are decided by countably many pieces with compactness
and regularity models, then the admissible perturbations are residual among the small ones.

## Main results

* `FarTopology.InstantonClosed.dense_nondegenerate_small`: non-degenerate ones are dense.
* `FarTopology.InstantonClosed.eventually_residual_isAdmissible_of_pieces`: admissible ones are
  residual.
-/

open Set Filter Topology InstantonFloer.Closed
open scoped ContDiff Manifold

noncomputable section

namespace FarTopology.InstantonClosed

/-- What is residual in a dense open subset is residual. -/
theorem eventually_residual_of_dense_open {X : Type*} [TopologicalSpace X] {D : Set X}
    (hD : IsOpen D) (hd : Dense D) {Q : X → Prop} (h : ∀ᶠ p : D in residual D, Q p.1) :
    ∀ᶠ x in residual X, Q x := by
  obtain ⟨S, ho, hden, hc, hsub⟩ := mem_residual_iff.1 h
  refine mem_residual_iff.2 ⟨insert D ((fun U => Subtype.val '' U) '' S), ?_, ?_,
    (hc.image _).insert _, fun x hx => ?_⟩
  · rintro t (rfl | ⟨U, hU, rfl⟩)
    exacts [hD, hD.isOpenMap_subtype_val U (ho U hU)]
  · rintro t (rfl | ⟨U, hU, rfl⟩)
    · exact hd
    · refine Dense.of_closure (hd.mono fun y hy => ?_)
      exact closure_subtype.1 (hden U hU ⟨y, hy⟩)
  · refine hsub (show (⟨x, hx D (mem_insert _ _)⟩ : D) ∈ ⋂₀ S from fun U hU => ?_)
    obtain ⟨y, hy, hyx⟩ := hx _ (mem_insert_of_mem _ (mem_image_of_mem _ hU))
    exact (Subtype.ext hyx : y = ⟨x, hx D (mem_insert _ _)⟩) ▸ hy

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- **Non-degenerate perturbations are dense among the small ones.** -/
theorem dense_nondegenerate_small (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (P : PerturbationSpace e) :
    Dense {π : {π : P.Element // IsSmall P.toPerturbationFamily π} |
      ∀ A ∈ criticalSet P.toPerturbationFamily π.1,
        IsNondegenerate P.toPerturbationFamily π.1 A} := by
  have : ConnectedSpace M := hM.2.2.2.2.1
  refine Metric.dense_iff.2 fun π ε hε => ?_
  obtain ⟨r, hr, hall⟩ := π.2
  obtain ⟨π', hπ', hnd⟩ := exists_norm_sub_lt_nondegenerate P.toPerturbationFamily
    (fun p p₀ A hp hA => exists_subseq_gauge_tendsto P.toPerturbationFamily p p₀ A hp hA)
    (fun _ α hα δ hδ => by
      obtain ⟨ρ, hρ, h⟩ := exists_coulombGauge hα hδ
      exact ⟨ρ, hρ, 3, h⟩)
    π.1 (fun α hα b hb hk ho => eq_zero_of_orthogonal_kernel P (hall π.1 hr) hα hb hk ho)
    (lt_min hε (sub_pos.2 (show ‖π.1‖ < r from hr)))
  have hlt : ‖π'‖ < r := by
    have h1 := norm_le_insert' π' π.1
    have h2 := hπ'.trans_le (min_le_right _ _)
    linarith
  refine ⟨⟨π', r, hlt, hall⟩, ?_, hnd⟩
  rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
  exact hπ'.trans_le (min_le_left _ _)

/-- **Admissible perturbations are residual among the small ones**, given countably many pieces
of paths which over the small non-degenerate perturbations are compact on classes, have
regularity models and decide the regularity of every trajectory. -/
theorem eventually_residual_isAdmissible_of_pieces
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (P : PerturbationSpace e)
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [RegularSpace X] [T0Space X]
    (cls : (ℝ → Form M) → X) (pieces : ℕ → P.Element → Set (ℝ → Form M))
    (dirs : Set P.Element)
    (hcover : ∀ π, IsSmall P.toPerturbationFamily π →
      (∀ A ∈ criticalSet P.toPerturbationFamily π, IsNondegenerate P.toPerturbationFamily π A) →
      ∀ α ∈ criticalSet P.toPerturbationFamily π, ∀ β ∈ criticalSet P.toPerturbationFamily π, ∀ A,
        IsFlowLine P.toPerturbationFamily π α β A → IsRegular P.toPerturbationFamily π A ∨
          ∃ k, ∃ B ∈ pieces k π, IsRegular P.toPerturbationFamily π B →
            IsRegular P.toPerturbationFamily π A)
    (hcpt : ∀ k (q : ℕ → P.Element), (∀ n, IsSmall P.toPerturbationFamily (q n)) →
      ∀ π, IsSmall P.toPerturbationFamily π →
      (∀ A ∈ criticalSet P.toPerturbationFamily π, IsNondegenerate P.toPerturbationFamily π A) →
      Tendsto q atTop (𝓝 π) → ∀ B : ℕ → ℝ → Form M, (∀ n, B n ∈ pieces k (q n)) →
        ∃ (φ : ℕ → ℕ) (B₀ : ℝ → Form M), StrictMono φ ∧ B₀ ∈ pieces k π ∧
          Tendsto (fun n => cls (B (φ n))) atTop (𝓝 (cls B₀)))
    (hmodel : ∀ k π, IsSmall P.toPerturbationFamily π →
      (∀ A ∈ criticalSet P.toPerturbationFamily π, IsNondegenerate P.toPerturbationFamily π A) →
      ∀ B ∈ pieces k π,
        HasRegularityModel (pieces k) (IsRegular P.toPerturbationFamily) cls dirs π B) :
    ∀ᶠ π in residual {π : P.Element // IsSmall P.toPerturbationFamily π},
      IsAdmissible P.toPerturbationFamily π.1 := by
  have := P.toPerturbationFamily.completeSpace_element
  have : ConnectedSpace M := hM.2.2.2.2.1
  set G : Set P.Element := {π | IsSmall P.toPerturbationFamily π ∧
    ∀ A ∈ criticalSet P.toPerturbationFamily π, IsNondegenerate P.toPerturbationFamily π A}
  have hsmall : IsOpen {π : P.Element | IsSmall P.toPerturbationFamily π} :=
    isOpen_iff_mem_nhds.2 fun π ⟨r, hr, h⟩ => Filter.mem_of_superset
      ((isOpen_lt continuous_norm continuous_const).mem_nhds (hr : ‖π‖ < r))
      fun π' hπ' => ⟨r, hπ', h⟩
  have hnd := isOpen_nondegenerate P.toPerturbationFamily
    fun p p₀ A hp hA => exists_subseq_gauge_tendsto P.toPerturbationFamily p p₀ A hp hA
  have hG : IsOpen G := hsmall.inter hnd
  have hreg := eventually_residual_regular (Reg := IsRegular P.toPerturbationFamily) (cls := cls)
    (dirs := dirs) hG pieces
    (fun k q hq π hπ hlim B hB => hcpt k q (fun n => (hq n).1) π hπ.1 hπ.2 hlim B hB)
    (fun k π hπ B hB => hmodel k π hπ.1 hπ.2 B hB)
  set D : Set {π : P.Element // IsSmall P.toPerturbationFamily π} := {π | π.1 ∈ G}
  have hD : IsOpen D := hG.preimage continuous_subtype_val
  have hDd : Dense D := (dense_nondegenerate_small hM P).mono fun π hπ => ⟨π.2, hπ⟩
  refine eventually_residual_of_dense_open hD hDd ?_
  let i : D ≃ₜ G :=
    { toFun := fun p => ⟨p.1.1, p.2⟩
      invFun := fun p => ⟨⟨p.1, p.2.1⟩, p.2⟩
      left_inv := fun p => rfl
      right_inv := fun p => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  rw [← i.residual_map_eq] at hreg
  refine (Filter.eventually_map.1 hreg).mono fun p hp =>
    ⟨p.1.2, p.2.2, fun α hα β hβ A hA => ?_⟩
  obtain hr | ⟨k, B, hB, hBA⟩ := hcover p.1.1 p.1.2 p.2.2 α hα β hβ A hA
  exacts [hr, hBA (hp k B hB)]

end FarTopology.InstantonClosed

end
