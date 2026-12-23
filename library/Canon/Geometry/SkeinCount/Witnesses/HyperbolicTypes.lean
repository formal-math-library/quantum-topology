/-
The topological types of the curves about a hyperbolic crossing.
-/
import Canon.Geometry.SkeinCount.Witnesses.DiscTypes
import Canon.Lemmas.SkeinCount.Hyperbolic.Family

/-!
# Types about a hyperbolic crossing

## Main result

* `SkeinsOnBranes.Hyperbolic.card_quot_nodal`: the node joins the two boundary circles of the pair
  of discs to one of the smoothed domain.
-/

open Set Filter Topology
open Canon.Models.CayleyDisc
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.Hyperbolic

open SkeinsOnBranes.Torus

/-- The boundary circles of a pair of discs. -/
theorem isBoundaryLoops_pair {γ : Fin 1 → ℝ → Surface} (hγ : IsBoundaryLoops γ) :
    IsBoundaryLoops (S := Surface ⊕ Surface) ![Sum.inl ∘ γ 0, Sum.inr ∘ γ 0] := by
  obtain ⟨h1, h2⟩ := hγ
  obtain ⟨h1, h1'⟩ := h1 0
  have hspeed (θ : ℝ) := (h1' θ).2.2
  refine ⟨fun k => ?_, fun p hp => ?_⟩
  · fin_cases k
    · refine ⟨ContMDiff.inl.comp h1, fun θ => ⟨congrArg Sum.inl (h1' θ).1, ?_, ?_⟩⟩
      · rw [ModelWithCorners.boundary_disjointUnion]
        exact .inl ⟨_, (h1' θ).2.1, rfl⟩
      · show 0 < BorderedRiemannSurface.boundarySpeed (fun θ => Sum.inl (γ 0 θ)) univ θ
        simpa only [BorderedRiemannSurface.boundarySpeed, sum_chartAt_inl_apply] using hspeed θ
    · refine ⟨ContMDiff.inr.comp h1, fun θ => ⟨congrArg Sum.inr (h1' θ).1, ?_, ?_⟩⟩
      · rw [ModelWithCorners.boundary_disjointUnion]
        exact .inr ⟨_, (h1' θ).2.1, rfl⟩
      · show 0 < BorderedRiemannSurface.boundarySpeed (fun θ => Sum.inr (γ 0 θ)) univ θ
        simpa only [BorderedRiemannSurface.boundarySpeed, sum_chartAt_inr_apply] using hspeed θ
  · rw [ModelWithCorners.boundary_disjointUnion] at hp
    rcases hp with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · obtain ⟨⟨i, θ⟩, ⟨hθ, h⟩, hu⟩ := h2 p hp
      obtain rfl := Subsingleton.elim i 0
      refine ⟨(0, θ), ⟨hθ, congrArg Sum.inl h⟩, ?_⟩
      rintro ⟨k, θ'⟩ ⟨hθ', h'⟩
      fin_cases k
      · have h3 : θ' = θ := congrArg Prod.snd (hu (0, θ') ⟨hθ', Sum.inl_injective h'⟩)
        exact Prod.ext rfl h3
      · exact absurd h' Sum.inr_ne_inl
    · obtain ⟨⟨i, θ⟩, ⟨hθ, h⟩, hu⟩ := h2 p hp
      obtain rfl := Subsingleton.elim i 0
      refine ⟨(1, θ), ⟨hθ, congrArg Sum.inr h⟩, ?_⟩
      rintro ⟨k, θ'⟩ ⟨hθ', h'⟩
      fin_cases k
      · exact absurd h' Sum.inl_ne_inr
      · have h3 : θ' = θ := congrArg Prod.snd (hu (0, θ') ⟨hθ', Sum.inr_injective h'⟩)
        exact Prod.ext rfl h3

theorem card_quot_smoothing {r : ℝ} (hr : 0 < r) :
    Nat.card (Quot (smoothing hr).IsBoundaryStep) = 1 := by
  obtain ⟨γ, hγ⟩ := Cylinder.exists_boundaryLoops
  exact Cylinder.card_quot_isBoundaryStep (u := smoothing hr) hγ fun _ _ _ => Finset.notMem_empty _

/-- **The node joins the two boundary circles** of the pair to one of the smoothed domain. -/
theorem card_quot_nodal : Nat.card (Quot nodal.IsBoundaryStep) = 1 := by
  obtain ⟨γ, hγ⟩ := Cylinder.exists_boundaryLoops
  have hγ' := isBoundaryLoops_pair hγ
  have hp : Function.Periodic (γ 0) 1 := fun θ => ((hγ.1 0).2 θ).1
  obtain ⟨⟨i, a₀⟩, ⟨-, ha₀⟩, -⟩ := hγ.2 pole pole_mem_boundary
  obtain rfl := Subsingleton.elim i 0
  let P (k : Fin 2) : (𝓡∂ 2).boundary nodal.carrier :=
    ⟨![Sum.inl pole, Sum.inr pole] k, mem_boundary_of_mem_node (by fin_cases k <;> simp [node])⟩
  have hnode (k : Fin 2) (θ : ℝ) (r : nodal.carrier)
      (h : s(![Sum.inl ∘ γ 0, Sum.inr ∘ γ 0] k θ, r) ∈ nodal.nodes) : γ 0 θ = pole := by
    have h1 : ![Sum.inl ∘ γ 0, Sum.inr ∘ γ 0] k θ ∈ node :=
      (Finset.mem_singleton.1 h) ▸ Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.1 h1 with h1 | h1 <;> fin_cases k
    exacts [Sum.inl_injective h1, absurd h1 Sum.inr_ne_inl, absurd h1 Sum.inl_ne_inr,
      Sum.inr_injective h1]
  have key (k : Fin 2) (a : ℝ) (p : (𝓡∂ 2).boundary nodal.carrier)
      (h : ![Sum.inl ∘ γ 0, Sum.inr ∘ γ 0] k a = p.1) :
      Quot.mk nodal.IsBoundaryStep p = Quot.mk _ (P (1 - k)) := by
    obtain ⟨c, hc, hc'⟩ := hp.exists_mem_Ioc one_pos a₀ a
    refine Quot.sound (NodalMap.isBoundaryStep_of_loops (u := nodal) hγ' (k := k) hc.1
      (fun θ hθ r hr => ?_) h (.inl ?_))
    · obtain ⟨-, m, hm⟩ := hγ.eq_iff ((hnode k θ r hr).trans (ha₀.symm.trans hc'))
      have h1 : ((-1 : ℤ) : ℝ) < m := by
        push_cast
        linarith [hθ.1, hc.2]
      have h2 : (m : ℝ) < ((0 : ℤ) : ℝ) := by
        push_cast
        linarith [hθ.2]
      have h3 := Int.cast_lt.1 h1
      have h4 := Int.cast_lt.1 h2
      omega
    · refine Finset.mem_singleton.2 ?_
      have h1 : γ 0 c = pole := hc'.symm.trans ha₀
      fin_cases k
      · exact congrArg (fun x => s(Sum.inl x, Sum.inr pole)) h1
      · exact (congrArg (fun x => s(Sum.inr x, Sum.inl pole)) h1).trans Sym2.eq_swap
  have : Nonempty (Quot nodal.IsBoundaryStep) := ⟨Quot.mk _ (P 0)⟩
  have h10 : Quot.mk nodal.IsBoundaryStep (P 0) = Quot.mk _ (P 1) :=
    key 0 a₀ (P 0) (congrArg Sum.inl ha₀)
  have : Subsingleton (Quot nodal.IsBoundaryStep) := by
    refine ⟨fun x y => ?_⟩
    have hall (x : Quot nodal.IsBoundaryStep) : x = Quot.mk _ (P 0) := by
      induction x using Quot.ind with | _ p
      obtain ⟨⟨k, a⟩, ⟨-, ha⟩, -⟩ := hγ'.2 p p.2
      rw [key k a p ha]
      fin_cases k
      exacts [h10.symm, rfl]
    rw [hall x, hall y]
  exact Nat.card_unique

end SkeinsOnBranes.Hyperbolic
