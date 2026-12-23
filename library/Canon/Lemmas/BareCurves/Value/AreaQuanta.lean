/-
Lemmas only: curves whose areas are multiples of a number.
-/
import Canon.Lemmas.BareCurves.Components
import Canon.Lemmas.BareCurves.NearbyTimes
import Canon.Lemmas.BareCurves.Part
import Canon.Lemmas.BareCurves.Value.Local

/-!
# Curves whose areas are multiples of a number

If all areas are multiples of `α`, then a curve of area `k α` has at most `k` components, so its
Euler characteristic is at most `2 k`.

## Main results

* `BareCurves.mul_card_le_area`: the bound for tame maps.
* `BareCurves.IsAdmissiblePath.exists_card_le`: the number of components of holomorphic curves.
* `BareCurves.IsAdmissiblePath.exists_eulerCharacteristic_le`: their Euler characteristics.
-/

open AlgebraicTopology Manifold Set SkeinCount TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {L U : Set X} {V : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V] {σ : SymplecticForm 𝓘(ℝ, E) X} {w : X → V} {C ħ α : ℝ}

/-- **The number of components of curves** whose areas are multiples of `α`. -/
theorem mul_card_le_area (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) (hħ : 0 < ħ) (hα : 0 < α)
    (h1 : ∀ u : BareMap L, IsTameMap σ u w C → (∀ p, u.toFun p ∈ U) →
      ħ * Nat.card (ConnectedComponents u.carrier) ≤ area u σ)
    (h2 : ∀ u : BareMap L, ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun → (∀ p, u.toFun p ∈ U) →
      ∃ k : ℤ, area u σ = k * α) {u : BareMap L} (hu : IsTameMap σ u w C)
    (huU : ∀ p, u.toFun p ∈ U) : α * Nat.card (ConnectedComponents u.carrier) ≤ area u σ := by
  induction hn : Nat.card (ConnectedComponents u.carrier) generalizing u with
  | zero => simpa [hn] using h1 u hu huU
  | succ n ih =>
    obtain ⟨x⟩ := (Nat.card_ne_zero.1 (hn.trans_ne n.succ_ne_zero)).1
    obtain ⟨p, -⟩ := ConnectedComponents.surjective_coe x
    have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
    let O : Opens u.carrier := ⟨connectedComponent p, isOpen_connectedComponent⟩
    let O' : Opens u.carrier := ⟨(connectedComponent p)ᶜ, isClosed_connectedComponent.isOpen_compl⟩
    have hOO' : IsCompl (O : Set u.carrier) O' := isCompl_compl
    have hO : IsClosed (O : Set u.carrier) := isClosed_connectedComponent
    have hO' : IsClosed (O' : Set u.carrier) := isOpen_connectedComponent.isClosed_compl
    let v := part (L' := L) u O hO fun q _ hq => u.mapsTo_boundary hq
    let v' := part (L' := L) u O' hO' fun q _ hq => u.mapsTo_boundary hq
    have hv : IsTameMap σ v w C := isTameMap_part hw hu
    have hOc : ConnectedSpace O := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
    have h3 : Nat.card (ConnectedComponents v.carrier) = 1 :=
      Nat.card_eq_one_iff_unique.2 ⟨ConnectedComponents.subsingleton (α := O),
        inferInstanceAs (Nonempty (ConnectedComponents O))⟩
    have h4 : Nat.card (ConnectedComponents u.carrier) =
        Nat.card (ConnectedComponents v.carrier) + Nat.card (ConnectedComponents v'.carrier) := by
      have h5 := Nat.card_congr (ConnectedComponents.equivOfIsClopen
        (U := fun b : Bool => bif b then (O : Set u.carrier) else O')
        (by rintro (_ | _); exacts [⟨hO', O'.isOpen⟩, ⟨hO, O.isOpen⟩])
        (by
          rintro (_ | _) (_ | _) h
          exacts [absurd rfl h, hOO'.symm.disjoint, hOO'.disjoint, absurd rfl h])
        (eq_univ_of_forall fun q => mem_iUnion.2 <|
          (em (q ∈ O)).elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩))
      have h6 (b : Bool) :
          Finite (ConnectedComponents ↥(bif b then (O : Set u.carrier) else O')) := by
        cases b
        · exact (StatementNotions.CurveArea.eulerCharacteristic_le_two_mul_card v'.carrier).1
        · exact (StatementNotions.CurveArea.eulerCharacteristic_le_two_mul_card v.carrier).1
      rw [h5, Nat.card_sigma, Fintype.sum_bool]
      rfl
    obtain ⟨k, hk⟩ := h2 v hv.contMDiff fun q => huU q.1
    have h5 := h1 v hv fun q => huU q.1
    rw [h3, Nat.cast_one, mul_one, hk] at h5
    have h6 : (1 : ℝ) ≤ k := by
      exact_mod_cast Int.cast_pos.1 (pos_of_mul_pos_left (hħ.trans_le h5) hα.le)
    have h7 := ih (u := v') (isTameMap_part hw hu) (fun q => huU q.1) (by lia)
    have h8 : area u σ = area v σ + area v' σ := area_eq_add hOO' hu.contMDiff σ
    rw [h8, hk]
    push_cast
    nlinarith

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
  {closes : C(Circle, OrientedFrameBundle o) → Prop} {i : M → X} {J : EndoField E X}

/-- **The number of components of holomorphic curves** for structures near `J`, if their areas are
multiples of `α`. -/
theorem IsAdmissiblePath.exists_card_le [FiniteDimensional ℝ E]
    (h : IsAdmissiblePath closes σ (fun _ => J) i) (hU : IsCompact (closure U)) (hα : 0 < α)
    (harea : ∀ u : BareMap (range i), ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun →
      (∀ q, u.toFun q ∈ U) → ∃ k : ℤ, area u σ = k * α) :
    ∃ ε > 0, ∀ (u : BareMap (range i)) (J' : u.carrier → EndoField E X),
      (∀ q, IsWithin σ J ε (u.toFun q) (J' q (u.toFun q)) (J (u.toFun q))) → u.IsHolomorphic J' →
        (∀ q, u.toFun q ∈ U) → ∀ k : ℕ, area u σ = k * α →
          Nat.card (ConnectedComponents u.carrier) ≤ k := by
  obtain ⟨V, _, _, _, w, hw⟩ := h.exists_isSmoothEmbedding
  obtain ⟨ε, hε, C, h1⟩ := exists_forall_isTameMap σ (h.isSmoothFamily 0).isAlmostComplexStructure
    (h.isTamed 0) hw.contMDiff hU
  obtain ⟨ħ, hħ, h2⟩ := exists_forall_mul_card_le hw h.isLagrangianEmbedding h.isClosed_range hU C
  refine ⟨ε, hε, fun u J' h3 h4 h5 k hk => ?_⟩
  have h6 := mul_card_le_area hw.contMDiff hħ hα
    (fun v hv hvU => (h2 v hv fun q => subset_closure (hvU q)).2) harea
    (h1 u J' h3 h4 fun q => subset_closure (h5 q)) h5
  rw [hk, mul_comm, mul_le_mul_iff_left₀ hα] at h6
  exact_mod_cast h6

/-- **The Euler characteristics of holomorphic curves** for structures near `J`, if their areas are
multiples of `α`. -/
theorem IsAdmissiblePath.exists_eulerCharacteristic_le [FiniteDimensional ℝ E]
    (h : IsAdmissiblePath closes σ (fun _ => J) i) (hU : IsCompact (closure U)) (hα : 0 < α)
    (harea : ∀ u : BareMap (range i), ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun →
      (∀ q, u.toFun q ∈ U) → ∃ k : ℤ, area u σ = k * α) :
    ∃ ε > 0, ∀ (u : BareMap (range i)) (J' : u.carrier → EndoField E X),
      (∀ q, IsWithin σ J ε (u.toFun q) (J' q (u.toFun q)) (J (u.toFun q))) → u.IsHolomorphic J' →
        (∀ q, u.toFun q ∈ U) → ∀ k : ℕ, area u σ = k * α →
          eulerCharacteristic u.carrier ≤ 2 * k := by
  obtain ⟨ε, hε, h1⟩ := h.exists_card_le hU hα harea
  exact ⟨ε, hε, fun u J' h2 h3 h4 k hk =>
    (StatementNotions.CurveArea.eulerCharacteristic_le_two_mul_card u.carrier).2.trans
      (by exact_mod_cast Nat.mul_le_mul_left 2 (h1 u J' h2 h3 h4 k hk))⟩

end BareCurves
