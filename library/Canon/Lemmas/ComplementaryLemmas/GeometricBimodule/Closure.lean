import Canon.Lemmas.ComplementaryLemmas.GeometricBimodule.Bimodule
import Canon.Topology.Knot.Khovanov.ArcAlgebra.Geometric

/-!
# Geometric bimodules

The geometric bimodules are the bimodules that are obtained from those of flat tangles by shifts and
finite direct sums.
-/

open CategoryTheory

noncomputable section

namespace ComplementaryLemmas.GeometricBimodule

open Khovanov

variable {m n : ℕ}

/-- The bijection of an isomorphism. -/
def equivOfIso {M N : ArcBimodule m n} (e : M ≅ N) : M.carrier ≃ₗ[ℤ] N.carrier :=
  LinearEquiv.ofLinearMap e.hom.1 e.inv.1 (congrArg Subtype.val e.inv_hom_id)
    (congrArg Subtype.val e.hom_inv_id)

/-- An isomorphism respects the degrees. -/
theorem equivOfIso_mem_iff {M N : ArcBimodule m n} (e : M ≅ N) (j : ℤ) (v : M.carrier) :
    equivOfIso e v ∈ N.grading j ↔ v ∈ M.grading j := by
  refine ⟨fun h => ?_, e.hom.2.2.2 j v⟩
  have h' := e.inv.2.2.2 j _ h
  rwa [show e.inv.1 (equivOfIso e v) = v from (equivOfIso e).symm_apply_apply v] at h'

/-- A decomposition into bimodules of flat tangles is carried along an isomorphism. -/
theorem isDiagramSum_of_iso {M N : ArcBimodule m n} (e : M ≅ N) {r : ℕ}
    {a : Fin r → FlatTangle m n} {s : Fin r → ℤ} {f : M.carrier ≃ₗ[ℤ] ∀ i, DiagramBimodule (a i)}
    (hf : M.IsDiagramSum a s f) : N.IsDiagramSum a s ((equivOfIso e.symm).trans f) := by
  refine ⟨fun j v => ?_, fun x v i => ?_, fun v y i => ?_⟩
  · rw [← equivOfIso_mem_iff e.symm]
    exact hf.1 j _
  · rw [LinearEquiv.trans_apply, show equivOfIso e.symm (N.actLeft x v) = _ from e.inv.2.1 x v]
    exact hf.2 x _ i
  · rw [LinearEquiv.trans_apply, show equivOfIso e.symm (N.actRight v y) = _ from e.inv.2.2.1 v y]
    exact hf.3 _ y i

/-- A bimodule isomorphic to a geometric one is geometric. -/
theorem isGeometric_of_iso {M N : ArcBimodule m n} (e : M ≅ N) (h : M.IsGeometric) :
    N.IsGeometric := by
  obtain ⟨r, a, s, f, hf⟩ := h
  exact ⟨r, a, s, _, isDiagramSum_of_iso e hf⟩

/-- The zero bimodule is geometric. -/
theorem isGeometric_zero : (ArcBimodule.zero m n).IsGeometric :=
  ⟨0, Fin.elim0, Fin.elim0, LinearEquiv.ofSubsingleton _ _, fun j v => ⟨fun _ i => i.elim0,
    fun _ => by rw [Subsingleton.elim v 0]; exact zero_mem _⟩, fun _ _ i => i.elim0,
      fun _ _ i => i.elim0⟩

/-- The direct sum of two geometric bimodules is geometric. -/
theorem isGeometric_prod {M N : ArcBimodule m n} (hM : M.IsGeometric) (hN : N.IsGeometric) :
    (M.prod N).IsGeometric :=
  (GeometricBimodule.prodBicone ⟨M, hM⟩ ⟨N, hN⟩).pt.property

/-- A shift of a geometric bimodule is geometric. -/
theorem isGeometric_shift (s : ℤ) {M : ArcBimodule m n} (hM : M.IsGeometric) :
    ((ArcBimodule.shift s).obj M).IsGeometric :=
  ((GeometricBimodule.shift s).obj ⟨M, hM⟩).property

/-- The bimodule of a flat tangle is a sum of one bimodule of a flat tangle. -/
theorem isDiagramSum_flat (T : FlatTangle m n) : (flat T).IsDiagramSum (fun _ : Fin 1 => T)
    (fun _ => 0) (LinearEquiv.funUnique (Fin 1) ℤ _).symm :=
  ⟨fun j v => ⟨fun h _ => by rw [sub_zero]; exact h, fun h => by
      have h0 := h 0
      rwa [sub_zero] at h0⟩,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- The bimodule of a flat tangle is geometric. -/
theorem isGeometric_flat (T : FlatTangle m n) : (flat T).IsGeometric :=
  ⟨1, _, _, _, isDiagramSum_flat T⟩

/-- The direct sum of shifted bimodules of flat tangles. -/
def sumObj : ∀ r : ℕ, (Fin r → FlatTangle m n) → (Fin r → ℤ) → ArcBimodule m n
  | 0, _, _ => ArcBimodule.zero m n
  | r + 1, a, s => ((ArcBimodule.shift (s 0)).obj (flat (a 0))).prod
      (sumObj r (fun i => a i.succ) fun i => s i.succ)

/-- It is such a direct sum. -/
theorem exists_isDiagramSum_sumObj : ∀ (r : ℕ) (a : Fin r → FlatTangle m n) (s : Fin r → ℤ),
    ∃ e : (sumObj r a s).carrier ≃ₗ[ℤ] ∀ i, DiagramBimodule (a i), (sumObj r a s).IsDiagramSum a s e
  | 0, _, _ => ⟨LinearEquiv.ofSubsingleton (ArcBimodule.zero m n).carrier _, fun j v =>
      ⟨fun _ i => i.elim0, fun _ => by
        rw [show v = 0 from Subsingleton.elim (α := (ArcBimodule.zero m n).carrier) v 0]
        exact zero_mem _⟩, fun _ _ i => i.elim0, fun _ _ i => i.elim0⟩
  | r + 1, a, s => by
    obtain ⟨e, he⟩ := exists_isDiagramSum_sumObj r (fun i => a i.succ) fun i => s i.succ
    refine ⟨((LinearEquiv.refl ℤ (DiagramBimodule (a 0))).prodCongr e).trans
      (Fin.consLinearEquiv ℤ fun i => DiagramBimodule (a i)), fun j v => ?_, fun x v i => ?_,
        fun v y i => ?_⟩
    · refine Iff.trans ?_ Fin.forall_fin_succ.symm
      exact Submodule.mem_prod.trans (and_congr_right fun _ => he.1 j v.2)
    · refine Fin.cases ?_ (fun i => ?_) i
      · rfl
      · exact he.2 x v.2 i
    · refine Fin.cases ?_ (fun i => ?_) i
      · rfl
      · exact he.3 v.2 y i

/-- **Induction on geometric bimodules**: what holds for the shifted bimodules of flat tangles, and
passes to finite direct sums and isomorphic bimodules, holds for all geometric bimodules. -/
theorem isGeometric_induction {P : ArcBimodule m n → Prop}
    (iso : ∀ {M N : ArcBimodule m n}, (M ≅ N) → P M → P N) (zero : P (ArcBimodule.zero m n))
    (prod : ∀ {M N}, P M → P N → P (ArcBimodule.prod M N))
    (flat_shift : ∀ T s, P ((ArcBimodule.shift s).obj (flat T))) {M : ArcBimodule m n}
    (hM : M.IsGeometric) : P M := by
  obtain ⟨r, a, s, f, hf⟩ := hM
  obtain ⟨e, he⟩ := exists_isDiagramSum_sumObj r a s
  refine iso (M := sumObj r a s) (isoOfEquiv (e.trans f.symm) (fun x v => ?_) (fun v y => ?_)
    fun j v => ?_) ?_
  · refine f.injective (funext fun i => ?_)
    rw [hf.2]
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    exact he.2 x v i
  · refine f.injective (funext fun i => ?_)
    rw [hf.3]
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    exact he.3 v y i
  · rw [hf.1, he.1]
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  · clear he e hf f
    induction r with
    | zero => exact zero
    | succ r ih => exact prod (flat_shift _ _) (ih _ _)

end ComplementaryLemmas.GeometricBimodule
