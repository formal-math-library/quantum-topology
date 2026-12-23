import Canon.Lemmas.ComplementaryLemmas.EnAlgebra.InitialAlgebras
import Canon.Lemmas.ComplementaryLemmas.EnAlgebra.TrivialProducts
import Canon.Lemmas.InfinityCat.DerivedCategory.Reindex
import Canon.Lemmas.InfinityCat.NerveEdges

/-!
# The initial algebra over a field is small

Let `k` be a field.  The ring `π₀` of an initial `E₁`-algebra over `k` is `k`, and an initial
`E_n`-algebra over `k` is small, for `n ≥ 1`.

## Main results

* `ComplementaryLemmas.EnAlgebra.isPiZero_of_isCoCartesianEdge`
* `ComplementaryLemmas.EnAlgebra.IsComplexFunctor.isSmall`
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat

noncomputable section

namespace ComplementaryLemmas.EnAlgebra

variable {k : Type u} [Field k] {T : mod k ⟶ derivedInfinityCategory (ModuleCat.{u} k)}

/-- The map on `π₀` of a composite is the composite of the maps on `π₀`. -/
theorem piZeroMap_eq_comp {x y z : (mod k) _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (H : Truncated.HomotopyCategory.homMk h.toTruncated =
      Truncated.HomotopyCategory.homMk f.toTruncated ≫
        Truncated.HomotopyCategory.homMk g.toTruncated) :
    piZeroMap T h = piZeroMap T f ≫ piZeroMap T g := by
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff f g h).2 H.symm
  exact ((nonempty_compStruct_iff_homEquiv _ _ _).1 ⟨(s.map T).map (derivedHomologyZero _)⟩).symm

/-- The vector space `π₀` of the unit is the field. -/
theorem nonempty_piZero_equiv (hT : IsComplexFunctor k T) {x : (mod k) _⦋0⦌}
    (hx : IsUnitVertex (modules k).proj x.1) : Nonempty (piZero T x ≃ₗ[k] k) := by
  obtain ⟨-, ⟨ψ⟩⟩ := hT.2 x hx
  exact ⟨(homologyReindexIso _ 0 0 neg_zero ≪≫ ψ).toLinearEquiv⟩

/-- The module that underlies an algebra is its value at one cube. -/
theorem forget_app_val {n : ℕ} (A : (algebras k n) _⦋0⦌) : ((forget k n).app _ A).1 =
    ((homVertexEquiv _ _).symm A.1).app _ (LittleCubesTower.vertex n 1) :=
  (congrArg _ (Equiv.apply_symm_apply (homVertexEquiv _ _) A.1).symm).trans
    (evalVertex_homVertexEquiv _ _)

/-- An algebra over `k` is a map over pointed finite sets. -/
theorem homVertexEquiv_symm_comp_proj {n : ℕ} (A : (algebras k n) _⦋0⦌) :
    (homVertexEquiv _ _).symm A.1 ≫ (modules k).proj = LittleCubesOperad.liftProj n :=
  (homVertexEquiv_mem_operadAlgebras.1 ((Equiv.apply_symm_apply _ A.1).symm ▸ A.2)).1

/-- **The ring `π₀` of a trivial algebra is the field.** -/
theorem isPiZero_of_isCoCartesianEdge (hT : IsComplexFunctor k T) {A : (algebras k 1) _⦋0⦌}
    (hc : ∀ e, IsCoCartesianEdge (modules k).proj (((homVertexEquiv _ _).symm A.1).app _ e)) :
    IsPiZero A (AlgCat.of k k) := by
  have hF := homVertexEquiv_symm_comp_proj A
  obtain ⟨i⟩ := nonempty_unique_hom 1 1
  let u := (forget k 1).app _ A
  have hu := forget_app_val A
  obtain ⟨φ⟩ := nonempty_piZero_equiv hT (hu ▸ isUnitVertex_of_isCoCartesianEdge hF hc)
  refine ⟨T, u, ((homVertexEquiv _ _).symm A.1).app _ (cubeEdge i.default).edge, φ.symm 1, φ, hT,
    φ.symm.map_ne_zero_iff.2 one_ne_zero, ⟨?_, hc _, ?_⟩, fun a b c h => ?_⟩
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app hF _) _).trans
      ((liftProj_edge i.default).trans ?_)
    exact congrArg (fun f : FinPtd.of.{u + 1} 0 ⟶ FinPtd.of 1 => ComposableArrows.mk₁ f)
      (funext fun j => (j : Fin 0).elim0)
  · exact ((cubeEdge i.default).map ((homVertexEquiv _ _).symm A.1)).tgt_eq.trans hu.symm
  · have hx : ∀ x : piZero T u, φ x • φ.symm 1 = x := fun x => by
      rw [← φ.symm.map_smul, smul_eq_mul, mul_one, φ.symm_apply_apply]
    have hab : piZeroMap T c (φ.symm 1) =
        φ (piZeroMap T a (φ.symm 1)) • piZeroMap T b (φ.symm 1) := by
      rw [piZeroMap_eq_comp (homMk_eq_comp_of_isProduct hF hc i.default hu h),
        ModuleCat.comp_apply, ← map_smul, hx]
    exact ((congrArg φ hab).trans (φ.map_smul _ _)).symm

/-- The unit is connective with finite-dimensional homotopy. -/
theorem IsComplexFunctor.isConnectiveFinite (hT : IsComplexFunctor k T) {x : (mod k) _⦋0⦌}
    (hx : IsUnitVertex (modules k).proj x.1) : IsConnectiveFinite x := by
  obtain ⟨⟨h₀, h₁⟩, ⟨e⟩⟩ := hT.2 x hx
  refine ⟨T, hT, h₀, ⟨0, h₁⟩, fun i => ?_⟩
  obtain h | rfl | h := lt_trichotomy i 0
  · have := ModuleCat.subsingleton_of_isZero (h₀ i h)
    infer_instance
  · exact Module.Finite.equiv e.symm.toLinearEquiv
  · have := ModuleCat.subsingleton_of_isZero (h₁ i h)
    infer_instance

/-- A trivial algebra over the little intervals is small. -/
theorem isSmallE1_of_isCoCartesianEdge (hT : IsComplexFunctor k T) {A : (algebras k 1) _⦋0⦌}
    (hc : ∀ e, IsCoCartesianEdge (modules k).proj (((homVertexEquiv _ _).symm A.1).app _ e)) :
    IsSmallE1 A := by
  refine ⟨hT.isConnectiveFinite (forget_app_val A ▸
    isUnitVertex_of_isCoCartesianEdge (homVertexEquiv_symm_comp_proj A) hc), AlgCat.of k k,
    isPiZero_of_isCoCartesianEdge hT hc, fun h => ?_, fun a => ⟨a, (sub_self a).symm ▸ zero_mem _⟩⟩
  rw [IsSemisimpleRing.jacobson_eq_bot (R := k)] at h
  exact one_ne_zero h

/-- **An initial `E_n`-algebra over a field is small.** -/
theorem IsComplexFunctor.isSmall (hT : IsComplexFunctor k T) {n : ℕ} (hn : 1 ≤ n)
    {A : (algebras k n) _⦋0⦌} (hA : IsHomInitial (algebras k n) A) : IsSmall hn A := by
  refine isSmallE1_of_isCoCartesianEdge hT fun e => ?_
  have h : (homVertexEquiv _ _).symm ((toE1 k hn).app _ A).1 =
      LittleCubesTower.incl hn ≫ (homVertexEquiv _ _).symm A.1 :=
    homVertexEquiv_symm_restrictAlgebras (isOperadMap_incl hn) A
  rw [h]
  exact isCoCartesianEdge_app_of_isHomInitial hA _

end ComplementaryLemmas.EnAlgebra

end
