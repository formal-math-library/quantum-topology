import Canon.Manifold.FundamentalCycle
import Canon.Bridge.Proofs.Manifold.SingularChain
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Other.Proofs.Manifold.FundamentalCycle

/-!
# Fundamental cycles in the two parts of the library

`Manifold.IsFundamentalCycle` compared with `Canon.IsFundamentalCycle` along the isomorphism
`AlgebraicTopology.otherChainEquiv` of chains and the bijection of orientations.

## Main results

* `Manifold.isFundamentalCycle_iff_other`: in the dimension of the manifold the two notions agree.
* `Manifold.IsFundamentalCycle.toOther`, `Manifold.IsFundamentalCycle.ofOther`: either direction.
-/

open Module Set AlgebraicTopology
open scoped Manifold

noncomputable section

namespace Manifold

/-- A set contains the convex hull of finitely many points exactly when it contains every
combination of them with weights in the standard simplex. -/
theorem convexHull_range_subset_iff {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*}
    [Fintype ι] (v : ι → V) (S : Set V) :
    convexHull ℝ (range v) ⊆ S ↔ ∀ t : stdSimplex ℝ ι, ∑ k, t.1 k • v k ∈ S := by
  classical
  have h : convexHull ℝ (range v) = Fintype.linearCombination ℝ v '' stdSimplex ℝ ι := by
    rw [← convexHull_basis_eq_stdSimplex, LinearMap.image_convexHull, ← range_comp]
    congr 1
    exact congrArg range (funext fun i => by simp [Fintype.linearCombination_apply])
  rw [h, image_subset_iff]
  exact ⟨fun hs t => by simpa [Fintype.linearCombination_apply] using hs t.2,
    fun hs t ht => by simpa [Fintype.linearCombination_apply] using hs ⟨t, ht⟩⟩

/-- A positive frame of full size is a basis. -/
theorem exists_basis_of_isPositiveFrame {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {o : _root_.Orientation ℝ V (Fin (finrank ℝ V))}
    {w : Fin (finrank ℝ V) → V} (h : Canon.IsPositiveFrame o w) :
    ∃ b : Basis (Fin (finrank ℝ V)) ℝ V, ⇑b = w ∧ b.orientation = o := by
  obtain ⟨f, hf, ho, hpos⟩ := h
  have hli : LinearIndependent ℝ w := by
    by_contra hd
    exact hpos.ne' (f.map_linearDependent w hd)
  have hsp : ⊤ ≤ Submodule.span ℝ (range w) :=
    (hli.span_eq_top_of_card_eq_finrank' (by simp)).ge
  have hb : ⇑(Basis.mk hli hsp) = w := Basis.coe_mk hli hsp
  refine ⟨Basis.mk hli hsp, hb, ((Canon.isPositiveFrame_basis_iff o _).1 ?_).symm⟩
  rw [hb]
  exact ⟨f, hf, ho, hpos⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Orientation I M} {n : ℕ}

/-- A fundamental cycle of this library gives one of the other. -/
theorem IsFundamentalCycle.toOther {z : singularChain M n} (h : IsFundamentalCycle o z) :
    Canon.IsFundamentalCycle o.toOther (otherChainEquiv M n z) := by
  obtain ⟨hn, hbd, hloc⟩ := h
  refine ⟨?_, fun x hx => ?_⟩
  · rw [← otherChainEquiv_d, otherChainEquiv_mem_chainsWithin_iff]
    exact hbd
  obtain ⟨a, b, t₀, τ, w, u, c, hb, hsign, ht₀, hsum, hτ, hu, hw⟩ := hloc x hx
  refine ⟨SingularSimplex.toMap τ, c, otherChainEquiv M (n + 1) w, ?_, ?_⟩
  · refine ⟨hn, a, (convexHull_range_subset_iff a _).2 fun t => (hτ t).1, ⟨t₀, ht₀, hsum⟩,
      fun t => (hτ t).2, ?_⟩
    have hframe : (fun k => a (Fin.cast hn k).succ - a 0) = (b : Fin (finrank ℝ E) → E) :=
      funext fun k => (hb k (Fin.cast hn k).succ (by simp)).symm
    rw [hframe]
    rcases hsign with ⟨hp, hc⟩ | ⟨hp, hc⟩
    · exact Or.inl ⟨hc, (Canon.isPositiveFrame_basis_iff (E := E) _ b).2 hp.symm⟩
    · exact Or.inr ⟨hc, (Canon.isPositiveFrame_basis_iff (E := E) _ b).2 hp.symm⟩
  · have hu' := (otherChainEquiv_mem_chainsWithin_iff u).2 hu
    have he := congrArg (otherChainEquiv M n) hw
    rw [otherChainEquiv_boundary, map_sub, map_sub] at he
    rw [he, ← otherChainEquiv_single_ofMap, SingularSimplex.ofMap_toMap]
    simpa using hu'

/-- A fundamental cycle of the other part of the library gives one of this library, once its degree is the
dimension; that is automatic when there is an interior point. -/
theorem IsFundamentalCycle.ofOther {c : Canon.singularChains M n} (hn : finrank ℝ E = n)
    (h : Canon.IsFundamentalCycle o.toOther c) :
    IsFundamentalCycle o ((otherChainEquiv M n).symm c) := by
  obtain ⟨hbd, hloc⟩ := h
  refine ⟨hn, ?_, fun x hx => ?_⟩
  · rw [← otherChainEquiv_mem_chainsWithin_iff, otherChainEquiv_d, AddEquiv.apply_symm_apply]
    exact hbd
  obtain ⟨σ, s, w, ⟨hn', v, hv, ⟨t₀, ht₀, hsum⟩, hσ, hsign⟩, hw⟩ := hloc x hx
  have key : ∃ b : Basis (Fin (finrank ℝ E)) ℝ E,
      ⇑b = (fun k => v (Fin.cast hn' k).succ - v 0) ∧
      (b.orientation = o.toFun x ∧ s = 1 ∨ b.orientation = -o.toFun x ∧ s = -1) := by
    rcases hsign with ⟨hs, hp⟩ | ⟨hs, hp⟩ <;>
      obtain ⟨b, hb, hbo⟩ := exists_basis_of_isPositiveFrame hp
    · exact ⟨b, hb, Or.inl ⟨hbo, hs⟩⟩
    · exact ⟨b, hb, Or.inr ⟨hbo, hs⟩⟩
  obtain ⟨b, hb, hbo⟩ := key
  refine ⟨v, b, t₀, SingularSimplex.ofMap σ, (otherChainEquiv M (n + 1)).symm w,
    (otherChainEquiv M n).symm (c - s • σ.toChain - Canon.singularBoundary M n w), s,
    fun i k hk => ?_, hbo, ht₀, hsum, fun t => ⟨(convexHull_range_subset_iff v _).1 hv t, ?_⟩,
    (otherChainEquiv_symm_mem_iff _).2 hw, ?_⟩
  · rw [show k = (Fin.cast hn' i).succ from Fin.ext (by simpa using hk)]
    exact congrFun hb i
  · exact (DFunLike.congr_fun (SingularSimplex.toMap_ofMap σ) t).trans (hσ t)
  · apply (otherChainEquiv M n).injective
    rw [otherChainEquiv_boundary, map_sub, map_sub, AddEquiv.apply_symm_apply,
      AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, otherChainEquiv_single_ofMap]
    abel

/-- In the dimension of the manifold the two notions of a fundamental cycle agree. -/
theorem isFundamentalCycle_iff_other {z : singularChain M n} :
    IsFundamentalCycle o z ↔
      finrank ℝ E = n ∧ Canon.IsFundamentalCycle o.toOther (otherChainEquiv M n z) :=
  ⟨fun h => ⟨h.1, h.toOther⟩, fun h => by
    simpa using IsFundamentalCycle.ofOther h.1 h.2⟩

end Manifold
