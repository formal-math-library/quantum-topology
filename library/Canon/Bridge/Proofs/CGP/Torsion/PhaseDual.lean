/-
Poincaré duality of the first cohomology of a closed oriented 3-manifold, in every universe.
-/
import Canon.Bridge.Proofs.CGP.Torsion.PhaseDual.Loop
import Canon.Bridge.Proofs.Kuperberg.UniverseTransport
import Canon.Lemmas.CGP.QuadraticLinking
import Canon.Lemmas.Manifold.TopHomologyNonzero

/-!
# Existence and injectivity of Poincaré duality

A closed oriented 3-manifold of any universe is homeomorphic to one of the lowest universe with
the same charts.  So every class of the first cohomology has a Poincaré dual, and the class
determines its values on loops: for each loop the value is that of an integral two-cocycle on
the dual cycle.

## Main results

* `Manifold.exists_isFundamentalCycle_three`: fundamental cycles in every universe.
* `CGP.IsQuadraticLinkingValue.exists_isPoincareDual_three`: every class has a dual.
* `CGP.IsQuadraticLinkingValue.exists_cocycle_cup_eq_evalLoop`: loops as cup products.
* `CGP.IsQuadraticLinkingValue.IsPoincareDual.evalLoop_eq`: two classes with the same dual have
  the same value on every loop.
* `CGP.IsQuadraticLinkingValue.IsPoincareDual.evalLoop_eq_half`: the class dual to half the dual
  of `w` is half `w` on loops.
-/

noncomputable section

universe u

open Set AlgebraicTopology CategoryTheory Simplicial Opposite
open scoped Manifold ContDiff

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] {N : Type} [TopologicalSpace N] (ψ : N ≃ₜ X)

/-- The bijection of singular simplices of a homeomorphism commutes with the faces of all
dimensions. -/
theorem singularSimplexCongr_map {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    (σ : (TopCat.toSSet.obj (TopCat.of N)) _⦋n⦌) :
    singularSimplexCongr ψ m ((TopCat.toSSet.obj (TopCat.of N)).map f.op σ) =
      (TopCat.toSSet.obj (TopCat.of X)).map f.op (singularSimplexCongr ψ n σ) := by
  refine SingularSimplex.ext_toMap fun t => ?_
  rw [SingularSimplex.toMap_map_op_apply]
  show ψ (SingularSimplex.toMap _ t) = ψ (SingularSimplex.toMap σ _)
  rw [SingularSimplex.toMap_map_op_apply]
  rfl

/-- The bijection of singular simplices of a homeomorphism carries a path to its image. -/
theorem singularSimplexCongr_ofPath {a b : N} (γ : Path a b) :
    singularSimplexCongr ψ 1 (SingularSimplex.ofPath γ) =
      SingularSimplex.ofPath (γ.map ψ.continuous) :=
  SingularSimplex.ext_toMap fun _ => rfl

/-- The coboundary of a cochain read through a homeomorphism. -/
theorem singularCoboundary_comp_singularSimplexCongr {A : Type} [AddCommGroup A] {n : ℕ}
    (φ : singularCochain X A n) :
    singularCoboundary ℤ N A n (fun s => φ (singularSimplexCongr ψ n s)) =
      fun s => singularCoboundary ℤ X A n φ (singularSimplexCongr ψ (n + 1) s) := by
  funext s
  rw [singularCoboundary_apply_eq_sum, singularCoboundary_apply_eq_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [singularSimplexCongr_δ]

end AlgebraicTopology

namespace Manifold

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]

/-- A closed oriented 3-manifold of any universe has a fundamental cycle. -/
theorem exists_isFundamentalCycle_three (o : Orientation (𝓡 3) M) :
    ∃ μ : singularChain M 3, IsFundamentalCycle o μ := by
  have : Small.{0} M := small_of_compactSpace_chartedSpace (EuclideanSpace ℝ (Fin 3)) M
  let ψ : Shrink.{0} M ≃ₜ M := (Shrink.homeomorph M).symm
  let _ := ψ.chartedSpacePullback (H := EuclideanSpace ℝ (Fin 3))
  have := ψ.isManifold_pullback (𝓡 3) ∞
  have : CompactSpace (Shrink.{0} M) := ψ.symm.compactSpace
  have : T2Space (Shrink.{0} M) := ψ.symm.t2Space
  obtain ⟨μ, hμ⟩ := exists_isFundamentalCycle_of_compactSpace (o.pullbackHomeomorph ψ)
    finrank_euclideanSpace_fin
  exact ⟨_, hμ.of_pullback ψ⟩

end Manifold

namespace CGP.IsQuadraticLinkingValue

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {A : Type} [AddCommGroup A]

/-- **Every class has a Poincaré dual**, on a closed oriented 3-manifold of any universe. -/
theorem exists_isPoincareDual_three (o : Manifold.Orientation (𝓡 3) M)
    (w : singularCohomologyB ℤ M A 1) : ∃ y : SecondHomology M A, IsPoincareDual o w y :=
  let ⟨_, hμ⟩ := Manifold.exists_isFundamentalCycle_three o
  exists_isPoincareDual_of_isFundamentalCycle hμ w

variable [ConnectedSpace M]

/-- **Loops as cup products.**  For every loop some integral two-cocycle has with every
one-cocycle the cup product whose value on a fundamental cycle is the value on the loop. -/
theorem exists_cocycle_cup_eq_evalLoop (o : Manifold.Orientation (𝓡 3) M) {x : M}
    (γ : Path x x) :
    ∃ φ : singularCochain M ℤ 2, singularCoboundary ℤ M ℤ 2 φ = 0 ∧
      ∀ {A : Type} [AddCommGroup A] (a : singularCocyclesB ℤ M A 1) (μ : singularChain M 3),
        Manifold.IsFundamentalCycle o μ →
          Finsupp.linearCombination ℤ
              (cochainCupAux (LinearMap.lsmul ℤ A) 2 1 3 φ (a : singularCochain M A 1)) μ =
            singularCohomologyB.evalLoop ℤ A γ (Submodule.Quotient.mk a) := by
  have : Small.{0} M :=
    Manifold.small_of_compactSpace_chartedSpace (EuclideanSpace ℝ (Fin 3)) M
  let ψ : Shrink.{0} M ≃ₜ M := (Shrink.homeomorph M).symm
  let _ := ψ.chartedSpacePullback (H := EuclideanSpace ℝ (Fin 3))
  have := ψ.isManifold_pullback (𝓡 3) ∞
  have : CompactSpace (Shrink.{0} M) := ψ.symm.compactSpace
  have : T2Space (Shrink.{0} M) := ψ.symm.t2Space
  have : ConnectedSpace (Shrink.{0} M) :=
    ψ.symm.surjective.connectedSpace ψ.symm.continuous
  obtain ⟨φ₀, hφ₀, hval⟩ := Canon.exists_cocycle_cup_eq_apply_ofPath (o.pullbackHomeomorph ψ)
    (γ.map ψ.symm.continuous)
  have hinv : ∀ (n : ℕ) (s : (TopCat.toSSet.obj (TopCat.of (Shrink.{0} M))) _⦋n⦌),
      (singularSimplexCongr ψ n).symm (singularSimplexCongr ψ n s) = s :=
    fun n s => Equiv.symm_apply_apply _ s
  refine ⟨fun s => φ₀ ((singularSimplexCongr ψ 2).symm s), ?_, fun {A} _ a μ hμ => ?_⟩
  · funext s
    obtain ⟨s, rfl⟩ := (singularSimplexCongr ψ 3).surjective s
    rw [singularCoboundary_apply_eq_sum]
    simp only [← singularSimplexCongr_δ, hinv]
    exact congrFun hφ₀ s
  let a₀ : singularCocyclesB ℤ (Shrink.{0} M) A 1 :=
    ⟨fun s => (a : singularCochain M A 1) (singularSimplexCongr ψ 1 s),
      mem_singularCocycles_iff.2 (by
        rw [singularCoboundary_comp_singularSimplexCongr, mem_singularCocycles_iff.1 a.2]
        rfl)⟩
  have h1 := hval a₀ (singularChainMapHomeomorph ψ.symm 3 μ) (hμ.to_pullback ψ)
  have hpath : (a₀ : singularCochain _ A 1) (SingularSimplex.ofPath (γ.map ψ.symm.continuous)) =
      (a : singularCochain M A 1) (SingularSimplex.ofPath γ) := by
    show (a : singularCochain M A 1) (singularSimplexCongr ψ 1 _) = _
    rw [singularSimplexCongr_ofPath]
    refine congrArg _ (SingularSimplex.ext_toMap fun t => ?_)
    show ψ (ψ.symm _) = _
    rw [ψ.apply_symm_apply]
    rfl
  rw [hpath, singularChainMapHomeomorph, Finsupp.lmapDomain_apply,
    Finsupp.linearCombination_mapDomain] at h1
  rw [singularCohomologyB.evalLoop_mk, ← h1]
  congr 2
  funext s
  obtain ⟨s, rfl⟩ := (singularSimplexCongr ψ 3).surjective s
  have hs : singularSimplexCongr ψ.symm 3 (singularSimplexCongr ψ 3 s) = s :=
    SingularSimplex.ext_toMap fun t => ψ.symm_apply_apply _
  simp only [Function.comp_apply, cochainCupAux_apply, hs, a₀,
    ← singularSimplexCongr_map, hinv]

/-- **Poincaré duality is injective on the values on loops.**  Two classes with the same dual
have the same value on every loop. -/
theorem IsPoincareDual.evalLoop_eq {o : Manifold.Orientation (𝓡 3) M}
    {u u' : singularCohomologyB ℤ M A 1} {y : SecondHomology M A} (h : IsPoincareDual o u y)
    (h' : IsPoincareDual o u' y) {x : M} (γ : Path x x) :
    singularCohomologyB.evalLoop ℤ A γ u = singularCohomologyB.evalLoop ℤ A γ u' := by
  obtain ⟨μ, a, z, hμ, rfl, hz, hy⟩ := h
  obtain ⟨μ', a', z', hμ', rfl, hz', hy'⟩ := h'
  obtain ⟨φ, hφ, hval⟩ := exists_cocycle_cup_eq_evalLoop o γ
  rw [← hval a μ hμ, ← hval a' μ' hμ', ← sum_capChainWith, ← sum_capChainWith, ← hz, ← hz']
  let K := ((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{u} A))).obj (TopCat.of M)
  let e := (singularCoeffChainEquivFinsupp.{u, 0, 0} ℤ M (ULift.{u} A) 2).toAddEquiv
  let ev : K.X 2 →+ A := (Finsupp.liftAddHom fun σ => ((φ σ • AddMonoidHom.id A).comp
      AddEquiv.ulift.toAddMonoidHom)).comp e.toAddMonoidHom
  obtain ⟨c, hc⟩ := (Torsion.homologyπ_eq_zero_iff K 2 (z - z')).1 (by
    rw [map_sub, hy, hy']
    exact sub_self y)
  show ev ((K.iCycles 2).hom z) = ev ((K.iCycles 2).hom z')
  rw [← sub_eq_zero, ← map_sub, ← map_sub, ← hc]
  refine (sum_d_eq_sum_singularCoboundary 2 φ c).trans ?_
  rw [hφ]
  simp

/-- The class dual to the half of the dual of `w` has half the values of `w` on loops. -/
theorem IsPoincareDual.evalLoop_eq_half {o : Manifold.Orientation (𝓡 3) M}
    {w : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {y : SecondHomology M (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))}
    {u : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) 1}
    (hw : IsPoincareDual o w y) (hu : IsPoincareDual o u (halfHomology M y)) {x : M}
    (γ : Path x x) :
    singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) γ u =
      half (singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ w) := by
  obtain ⟨u₀, hu₀, hdual⟩ := exists_isPoincareDual_halfHomology hw
  rw [hu.evalLoop_eq hdual γ, hu₀]

end CGP.IsQuadraticLinkingValue
