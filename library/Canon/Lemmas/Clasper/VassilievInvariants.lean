/-
V_k-equivalence by invariants with values in abelian groups.
-/
import Canon.Clasper.Vassiliev

/-!
# `V_k`-equivalence and invariants of finite type

Two links are `V_k`-equivalent exactly when no invariant of type `k` with values in an abelian group
tells them apart.

## Main results

* `Clasper.Link.vEquivalent_iff_forall_invariant`
-/

open scoped Manifold ContDiff

namespace Clasper.Link

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {a c : ℕ} {P : Fin a × Bool → M}

/-- **Invariants of finite type detect `V_k`-equivalence.** Two links are `V_k`-equivalent exactly
when every additive map from the free abelian group on the classes of links to an abelian group that
vanishes on `J_{k+1}(γ)` has the same value at both. -/
theorem vEquivalent_iff_forall_invariant {o : Manifold.Orientation I M} {k : ℕ}
    {γ γ' : Link I M P c} : γ.VEquivalent o k γ' ↔ ∀ (A : Type u) [AddCommGroup A]
      (v : FreeAbelianGroup (Quot fun L L' : Link I M P c => L.Equivalent L') →+ A),
      vassilievFiltration o γ (k + 1) ≤ v.ker → v (.of (Quot.mk _ γ)) = v (.of (Quot.mk _ γ')) := by
  refine ⟨fun h A _ v hv => sub_eq_zero.1 ((map_sub v _ _).symm.trans (hv h)), fun h => ?_⟩
  have := h _ (QuotientAddGroup.mk' (vassilievFiltration o γ (k + 1)))
    (QuotientAddGroup.ker_mk' _).ge
  exact (QuotientAddGroup.ker_mk' (vassilievFiltration o γ (k + 1))).le
    (AddMonoidHom.mem_ker.2 ((map_sub _ _ _).trans (sub_eq_zero.2 this)))

end Clasper.Link
