import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Defs
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

noncomputable section
open CategoryTheory Geometry Geometry.SimplicialComplex Set Topology TensorProduct
open ExtendedSurface ModularFunctor.LabelSet

namespace DijkgraafWitten

variable (n : ℕ) [NeZero n]

namespace Subordinate
open scoped unitInterval

attribute [local instance] contractibleSpace_unitInterval

/-- the affine path from s to t in the unit interval -/
def seg (s t : I) : Path s t where
  toFun u := ⟨(1 - (u : ℝ)) * s + u * t, by
    obtain ⟨hs0, hs1⟩ := s.2
    obtain ⟨ht0, ht1⟩ := t.2
    obtain ⟨hu0, hu1⟩ := u.2
    constructor <;> nlinarith⟩
  continuous_toFun := by fun_prop
  source' := by ext; simp
  target' := by ext; simp

lemma seg_mem {s t : I} (h : s ≤ t) (u : I) : seg s t u ∈ Icc s t := by
  obtain ⟨hu0, hu1⟩ := u.2
  have h' : (s : ℝ) ≤ t := h
  constructor
  · show (s : ℝ) ≤ (1 - (u : ℝ)) * s + u * t
    nlinarith
  · show (1 - (u : ℝ)) * s + u * t ≤ t
    nlinarith

variable {A : Type} [AddCommGroup A]

lemma ev_eq_seg (r : Coc A I) {s t : I} (q : Path s t) : ev r q = ev r (seg s t) :=
  ev_homotopic r (SimplyConnectedSpace.paths_homotopic q (seg s t))

lemma seg_trans (r : Coc A I) (s t u : I) :
    ev r (seg s u) = ev r (seg s t) + ev r (seg t u) := by
  rw [← ev_trans, ev_eq_seg r ((seg s t).trans (seg t u))]

lemma seg_self (r : Coc A I) (s : I) : ev r (seg s s) = 0 := by
  rw [← ev_eq_seg r (Path.refl s), ev_refl]

end Subordinate

open DijkgraafWitten.Subordinate in
theorem subordEq (A : Type) [AddCommGroup A] : SubordEq A := by
  intro X _ ρ ρ' h
  choose U hU hUev using h
  refine coc_ext fun a b γ => ?_
  set σ : Coc A unitInterval := pull γ.toContinuousMap ρ
  set σ' : Coc A unitInterval := pull γ.toContinuousMap ρ'
  have hγ : ((Path.id).map γ.continuous).cast γ.source.symm γ.target.symm = γ := by
    ext; rfl
  have hσ : ev ρ γ = ev σ (seg 0 1) := by
    rw [← hγ, ev_cast, ← ev_eq_seg]; rfl
  have hσ' : ev ρ' γ = ev σ' (seg 0 1) := by
    rw [← hγ, ev_cast, ← ev_eq_seg]; rfl
  obtain ⟨t, ht0, htm, ⟨m, hm⟩, htc⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun x : X => γ ⁻¹' interior (U x))
    (fun x => isOpen_interior.preimage γ.continuous)
    (fun s _ => mem_iUnion.2 ⟨γ s, mem_interior_iff_mem_nhds.2 (hU (γ s))⟩)
  have piece : ∀ k, ev σ (seg (t k) (t (k + 1))) = ev σ' (seg (t k) (t (k + 1))) := by
    intro k
    obtain ⟨x, hx⟩ := htc k
    refine hUev x _ _ _ ?_
    rintro _ ⟨u, rfl⟩
    exact interior_subset (hx (seg_mem (htm (Nat.le_succ k)) u))
  have key : ∀ k, ev σ (seg 0 (t k)) = ev σ' (seg 0 (t k)) := by
    intro k
    induction k with
    | zero => rw [ht0, seg_self, seg_self]
    | succ k ih => rw [seg_trans σ 0 (t k), seg_trans σ' 0 (t k), ih, piece]
  rw [hσ, hσ', ← hm m le_rfl, key]

end DijkgraafWitten
