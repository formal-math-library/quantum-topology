/-
Proof of Habiro's Corollary 6.8: links that are `C_{k+1}`-equivalent are `V_k`-equivalent.
-/
import Canon.Clasper.Vassiliev.Statements
import Canon.Lemmas.Clasper.TreeSurgery.TreeMove

/-!
# `C_{k+1}`-equivalence implies `V_k`-equivalence

A `C_{k+1}`-move changes the class of a link within `J_{k+1}`
(`Clasper.Link.IsCMove.sub_mem`).  Every term of positive index is killed by the indicator of a
homotopy class, so the links related by the moves are homotopic and have one filtration; hence
the moves generate a relation inside `V_k`-equivalence.

## Main results

* `Clasper.Link.CEquivalent.vEquivalent_proved`: Corollary 6.8.
-/

open scoped Manifold ContDiff

namespace Clasper.Link

section Homotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {a c : ℕ} {P : Fin a × Bool → M} {o : Manifold.Orientation I M}

/-- Links whose difference lies in a term of positive index at the first are homotopic. -/
private theorem curveHomotopic_of_sub_mem {γ γ' : Link I M P c} {n : ℕ}
    (h : FreeAbelianGroup.of (Quot.mk _ γ) - FreeAbelianGroup.of (Quot.mk _ γ') ∈
      vassilievFiltration o γ (n + 1)) : CurveHomotopic γ.curves γ'.curves := by
  classical
  let Q : Quot (Equivalent (I := I) (M := M) (P := P) (c := c)) → Prop :=
    Quot.lift (fun L => CurveHomotopic L.curves γ.curves) fun L L' hLL =>
      propext ⟨(hLL.curveHomotopic).symm.trans, hLL.curveHomotopic.trans⟩
  let φ := FreeAbelianGroup.lift fun q => if Q q then (1 : ℤ) else 0
  have hJ : vassilievFiltration o γ (n + 1) ≤ φ.ker := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro x ⟨F, A, B, R, hF, h0, hR, rfl⟩
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sum]
    have hQ : ∀ ε, Q (Quot.mk _ (R ε)) := fun ε => by
      show CurveHomotopic (R ε).curves γ.curves
      rw [hR ε]
      exact (TreeSurgery.curveHomotopic_of_isUnfolding hF _).symm.trans h0
    simp only [map_zsmul, φ, FreeAbelianGroup.lift_apply_of, hQ, if_true, smul_eq_mul, mul_one]
    exact sum_prod_sign_eq_zero n
  have h1 : φ (FreeAbelianGroup.of (Quot.mk _ γ) - FreeAbelianGroup.of (Quot.mk _ γ')) = 0 :=
    hJ h
  have hγ : Q (Quot.mk _ γ) :=
    CurveHomotopic.refl γ.continuous_curves fun _ _ => γ.curves_eq_of_sameParam
  rw [map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, if_pos hγ] at h1
  by_contra hne
  rw [if_neg (fun hQ : Q (Quot.mk _ γ') => hne hQ.symm)] at h1
  norm_num at h1

end Homotopy

/-- **Habiro, Corollary 6.8.**

Route: the corollary follows from a `C_k`-move changing a link within `J_k`
(`Clasper.Link.IsCMove.sub_mem`, the part of Theorem 6.7 that Habiro uses here) and the filtration
being the same along homotopic links (`Clasper.TreeSurgery.vassilievFiltration_le`).  Departure:
Habiro's calculus of claspers is not used.  A strict tree clasper becomes a tree of standard places
(`Clasper.GraphClasper.exists_placeSystem`), and surgery on it is composed edge by edge: by
induction on the tree (`Clasper.TreeSurgery.PlaceSystem.exists_lowers`), signed sums of the change
of classes over singular links with `j` double points lie in `J_{j+m}`, each step pushing one
generic crossing of the two newest fingers out of the branching node
(`Clasper.TreeSurgery.PlaceSystem.IsBranch.lowers`). -/
theorem CEquivalent.vEquivalent_proved {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (T : Manifold3.Oriented I M)
    {a c : ℕ} {P : Fin a × Bool → M} {γ γ' : Link I M P c} (k : ℕ)
    (h : γ.CEquivalent T.orientation (k + 1) γ') : γ.VEquivalent T.orientation k γ' := by
  have : T2Space M := T.t2Space
  have : FiniteDimensional ℝ E :=
    Module.finite_of_finrank_pos (by rw [T.finrank_eq_three]; norm_num)
  have hJ : ∀ {L L' : Link I M P c}, L.VEquivalent T.orientation k L' →
      vassilievFiltration T.orientation L (k + 1) = vassilievFiltration T.orientation L' (k + 1) :=
    fun hv => le_antisymm
      (TreeSurgery.vassilievFiltration_le _ (curveHomotopic_of_sub_mem hv) _)
      (TreeSurgery.vassilievFiltration_le _ (curveHomotopic_of_sub_mem hv).symm _)
  induction h with
  | rel L L' hLL =>
    rcases hLL with hm | he
    · exact hm.sub_mem
    · show _ ∈ _
      rw [Quot.sound he, sub_self]
      exact zero_mem _
  | refl L =>
    show _ ∈ _
    rw [sub_self]
    exact zero_mem _
  | symm L L' _ ih =>
    show _ ∈ _
    rw [← hJ ih, ← neg_sub]
    exact neg_mem ih
  | trans L L' L'' _ _ ih ih' =>
    show _ ∈ _
    rw [← sub_add_sub_cancel _ (FreeAbelianGroup.of (Quot.mk _ L'))]
    refine add_mem ih ?_
    rw [hJ ih]
    exact ih'

end Clasper.Link
