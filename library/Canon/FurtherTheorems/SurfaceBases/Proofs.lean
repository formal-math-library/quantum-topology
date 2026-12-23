/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.LoopPositivity.BraceletBasis
import Canon.Lemmas.FurtherTheorems.LoopPositivity.LoopElement
import Canon.MarkedSurface.BandGraph.Proofs.AtSeed
import Canon.MarkedSurface.BandGraph.Proofs.Bracelets
import Canon.MarkedSurface.BandGraph.Proofs.CurveElement
import Canon.MarkedSurface.SnakeGraph.Proofs
import Canon.FurtherTheorems.SnakeGraph.Proofs.CoefficientFree
import Canon.FurtherTheorems.SurfaceBases.Proofs.Bracelet
import Canon.FurtherTheorems.SurfaceBases.Statements

/-!
# The bangle and the bracelet basis

## Main results

* `FurtherTheorems.SurfaceBases.exists_bases_and_mem_positiveLaurent_proved`: with coefficients, both
  are bases and positive in every cluster.
* `FurtherTheorems.SurfaceBases.upperClusterAlgebra_eq_and_exists_bases_proved`: without coefficients,
  both are bases of the upper cluster algebra.
-/

open Set Function Cluster ClusterAlgebra MarkedSurface Polynomial
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.SurfaceBases

universe u v

/-- Over a semifield with one element, a family that is independent and spans a subalgebra is a
basis of it over the integers. -/
theorem exists_basis_int {P F ι : Type*} [CoefficientSemifield P] [Subsingleton P] [Field F]
    [Algebra (MonoidAlgebra ℤ P) F] {A : Subalgebra (MonoidAlgebra ℤ P) F} {f : ι → F}
    (hf : LinearIndependent (MonoidAlgebra ℤ P) f)
    (hs : Submodule.span (MonoidAlgebra ℤ P) (range f) = A.toSubmodule) :
    ∃ b : Module.Basis ι ℤ A, ∀ i, (b i : F) = f i := by
  let b : Module.Basis ι (MonoidAlgebra ℤ P) A :=
    (Module.Basis.span hf).map (LinearEquiv.ofEq _ _ hs)
  refine ⟨b.mapCoeffs (MonoidAlgebra.uniqueRingEquiv P) fun c x => ?_, fun i => ?_⟩
  · obtain ⟨r, rfl⟩ := (MonoidAlgebra.uniqueRingEquiv P).symm.surjective c
    rw [RingEquiv.apply_symm_apply, ← Int.cast_smul_eq_zsmul (MonoidAlgebra ℤ P),
      ← map_intCast (MonoidAlgebra.uniqueRingEquiv P).symm, Int.cast_id]
  · rw [Module.Basis.mapCoeffs_apply]
    exact congrArg Subtype.val (Module.Basis.span_apply hf i)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]

/-- The elements of arcs, of loops and of their bracelets are positive in every cluster. -/
theorem curveElement_mem_positiveLaurent {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {n : ℕ}
    {T : Fin n → Arc (𝓡∂ 2) M} {P F : Type*} [CoefficientSemifield P] [Field F]
    [Algebra (MonoidAlgebra ℤ P) F] {S₀ U : SemifieldSeed P F (Fin n)} (hS : IsBordered o M)
    (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hT : Injective T)
    (hTri : IsIdealTriangulation (range T)) (R : Realisation o T) (hB₀ : S₀.B = R.matrix)
    (hU : S₀.Reachable U) :
    (∀ γ : Arc (𝓡∂ 2) M, curveElement hS hbd hT hTri R hB₀ (Sum.inl γ) ∈ U.positiveLaurent) ∧
      (∀ ℓ, curveElement hS hbd hT hTri R hB₀ (Sum.inr ℓ) ∈ U.positiveLaurent) ∧
      ∀ (ℓ : EssentialLoop (𝓡∂ 2) M) (k : ℕ), k ≠ 0 →
        curveElement hS hbd hT hTri R hB₀ (Sum.inl (Sum.inr (Sum.inr (ℓ.bracelet k), 0))) ∈
          U.positiveLaurent := by
  obtain ⟨hvar, hloop⟩ :=
    LoopPositivity.mem_positiveLaurent_of_reachable hS hbd hT hTri R hB₀ hU
  obtain ⟨harc, hu⟩ := curveElement_spec hS hbd hT hTri R hB₀
  obtain ⟨φ, hφ⟩ := FurtherTheory.MarkedSurface.exists_isClusterArcCorrespondence hS ⟨R, hB₀.symm⟩
  refine ⟨fun γ => ?_, fun ℓ => ?_, fun ℓ k hk => ?_⟩
  · obtain ⟨z, rfl⟩ := (hφ.bijective_arc hbd).2 γ
    exact harc φ hφ z ▸ hvar z.2
  · obtain ⟨ζ, hζ, h⟩ := hu ℓ
    exact hloop ζ _ hζ.not_nullhomotopic h
  · exact hloop _ _ (FurtherTheory.not_nullhomotopic_pow R
      ℓ.exists_isParametrisation.choose_spec.not_nullhomotopic hk)
      (existsUnique_isCurveElement hS hbd hT hTri R hB₀
        (Sum.inl (Sum.inr (Sum.inr (ℓ.bracelet k), 0)))).exists.choose_spec.2

/-- **Positivity of the two bases.**

Route: Musiker, Schiffler and Williams read positivity off their expansion formulas, sums over
matchings in the triangulation of each cluster.  Here, in the cluster of any triangulation, the
elements of all paths between marked points are first shown to be positive, by induction over the
arcs crossed (`FurtherTheorems.LoopPositivity.clusterVar_mem`).  A closed loop that does not contract
crosses an arc of the triangulation, and its element times the variable of this arc is the sum of
the elements of two paths with coefficients
(`FurtherTheorems.LoopPositivity.mem_positiveLaurent_of_reachable`).  The bangles are a basis by
`MarkedSurface.bangles_basis_at`, and so are the bracelets, since the element of a bracelet is a
coefficient times a monic polynomial in that of its loop. -/
theorem exists_bases_and_mem_positiveLaurent_proved {o : Manifold.Orientation (𝓡∂ 2) S}
    {M : Finset S} (hS : IsBordered o M) (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hM : 2 ≤ M.card)
    {n : ℕ} (T : Fin n → Arc (𝓡∂ 2) M) (hT : Function.Injective T)
    (hTri : IsIdealTriangulation (Set.range T)) :
    Nonempty (Realisation o T) ∧
    ∀ (R : Realisation o T) {m : ℕ} {P : Type u} [CoefficientSemifield P] {F : Type v} [Field F]
      [Algebra (MonoidAlgebra ℤ P) F] (S₀ : SemifieldSeed P F (Fin n)) (gen : Fin m → P)
      (E : Matrix (Fin n ⊕ Fin m) (Fin n) ℤ), S₀.IsGeometricType gen E →
      ∀ hB₀ : S₀.B = R.matrix, (E.map (fun z : ℤ => (z : ℚ))).rank = n →
      (∃ b : Module.Basis (CompatibleCollection (𝓡∂ 2) M) (MonoidAlgebra ℤ P) S₀.clusterAlgebra,
        ∀ C, (b C : F) = bangleElement hS hbd hT hTri R hB₀ C) ∧
      (∃ b : Module.Basis (CompatibleCollection (𝓡∂ 2) M) (MonoidAlgebra ℤ P) S₀.clusterAlgebra,
        ∀ C, (b C : F) = braceletProduct hS hbd hT hTri R hB₀ C) ∧
      ∀ U, S₀.Reachable U → ∀ C, bangleElement hS hbd hT hTri R hB₀ C ∈ U.positiveLaurent ∧
        braceletProduct hS hbd hT hTri R hB₀ C ∈ U.positiveLaurent := by
  refine ⟨(clusterVariable_eq_snakeGraph_sum_proved.{u, v} hS T hT hTri).1,
    fun R m P _ F _ _ S₀ gen E hE hB₀ hrank => ?_⟩
  obtain ⟨⟨φ, hφ, -⟩, -, hbasis⟩ := bangles_basis_at hS hbd hM hT hTri R hE.isTropicalSemifield hB₀
    hE.y_eq (by rwa [← hE.toRows₁_eq, Matrix.fromRows_toRows])
  obtain ⟨harc, hu⟩ := curveElement_spec hS hbd hT hTri R hB₀
  obtain ⟨-, -, -, hind, hspan⟩ := hbasis φ (fun γ => curveElement hS hbd hT hTri R hB₀ (Sum.inl γ))
    (fun ℓ => curveElement hS hbd hT hTri R hB₀ (Sum.inr ℓ)) hφ (harc φ hφ) hu
  have hbr := LoopPositivity.basis_of_bangleProd _ _
    (fun (ℓ : EssentialLoop (𝓡∂ 2) M) k =>
      curveElement hS hbd hT hTri R hB₀ (Sum.inl (Sum.inr (Sum.inr (ℓ.bracelet k), 0))))
    (fun ℓ k hk => by
      obtain ⟨a, y, h⟩ := exists_curveElement_bracelet_eq hS hbd hT hTri R hB₀ ℓ hk
      obtain ⟨hm, hd⟩ := LoopPositivity.monic_dickson (MonoidAlgebra.of ℤ P y) k hk
      refine ⟨((Group.isUnit a).map (MonoidAlgebra.of ℤ P)).unit, _, hm, hd, h.trans ?_⟩
      rw [Units.smul_def, Algebra.smul_def, aeval_def, ← eval_map, map_dickson]
      rfl) hind
  have heq : braceletProduct hS hbd hT hTri R hB₀ = fun μ : CompatibleCollection (𝓡∂ 2) M =>
      μ.1.prod fun c k => Sum.elim
        (fun γ : Arc (𝓡∂ 2) M => curveElement hS hbd hT hTri R hB₀ (Sum.inl γ) ^ k)
        (fun ℓ => curveElement hS hbd hT hTri R hB₀
          (Sum.inl (Sum.inr (Sum.inr (ℓ.bracelet k), 0)))) c := funext fun μ =>
    Finsupp.prod_congr fun c _ => by rcases c with γ | ℓ <;> rfl
  rw [← heq] at hbr
  have hb : ∀ {f : CompatibleCollection (𝓡∂ 2) M → F}, LinearIndependent (MonoidAlgebra ℤ P) f →
      Submodule.span (MonoidAlgebra ℤ P) (range f) = S₀.clusterAlgebra.toSubmodule →
      ∃ b : Module.Basis (CompatibleCollection (𝓡∂ 2) M) (MonoidAlgebra ℤ P) S₀.clusterAlgebra,
        ∀ C, (b C : F) = f C := fun hf hs =>
    ⟨(Module.Basis.span hf).map (LinearEquiv.ofEq _ _ hs),
      fun C => congrArg Subtype.val (Module.Basis.span_apply hf C)⟩
  refine ⟨hb hind hspan, hb hbr.1 (hbr.2.trans hspan), fun U hU C => ?_⟩
  obtain ⟨h1, h2, h3⟩ := curveElement_mem_positiveLaurent hS hbd hT hTri R hB₀ hU
  refine ⟨Subsemiring.prod_mem _ fun c _ => ?_, Subsemiring.prod_mem _ fun c hc => ?_⟩
  · rcases c with γ | ℓ
    exacts [pow_mem (h1 γ) _, pow_mem (h2 ℓ) _]
  · rcases c with γ | ℓ
    exacts [pow_mem (h1 γ) _, h3 ℓ _ (Finsupp.mem_support_iff.1 hc)]

/-- Without coefficients the `k`-th bracelet of a loop has the `k`-th Chebyshev polynomial of the
element of the loop. -/
theorem curveElement_bracelet {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {n : ℕ}
    {T : Fin n → Arc (𝓡∂ 2) M} {P F : Type*} [CoefficientSemifield P] [Subsingleton P] [Field F]
    [Algebra (MonoidAlgebra ℤ P) F] {S₀ : SemifieldSeed P F (Fin n)} (hS : IsBordered o M)
    (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hT : Injective T)
    (hTri : IsIdealTriangulation (range T)) (R : Realisation o T) (hB₀ : S₀.B = R.matrix)
    (ℓ : EssentialLoop (𝓡∂ 2) M) {k : ℕ} (hk : k ≠ 0) :
    curveElement hS hbd hT hTri R hB₀ (Sum.inl (Sum.inr (Sum.inr (ℓ.bracelet k), 0))) =
      (Polynomial.dickson 1 1 k).eval (curveElement hS hbd hT hTri R hB₀ (Sum.inr ℓ)) := by
  obtain ⟨a, y, h⟩ := exists_curveElement_bracelet_eq hS hbd hT hTri R hB₀ ℓ hk
  rw [h, Subsingleton.elim a 1, Subsingleton.elim y 1, map_one, one_mul]

/-- **The two bases without coefficients, and with coefficients of full rank.**

Route: Musiker, Schiffler and Williams compare the bracelets with the basis of the upper cluster
algebra that Fock and Goncharov construct.  Here the cluster algebra is first shown to be its own
upper cluster algebra, by Muller's induction on the labels that are not frozen
(`FurtherTheorems.UpperClusterAlgebra.clusterAlgebra_eq_upperClusterAlgebra`).  With the boundary
segments as coefficients the rank is full and the bangles are a basis.  They stay one when these
coefficients are set to `1`, one after the other, since an element that then vanishes is divisible
in the upper cluster algebra (`FurtherTheorems.SnakeGraph.bangles_basis_of_subsingleton`).  A bracelet
is a bangle plus smaller bangles, so the bracelets are a basis too.  Coefficients of full rank are
the case of `exists_bases_and_mem_positiveLaurent_proved`. -/
theorem upperClusterAlgebra_eq_and_exists_bases_proved {o : Manifold.Orientation (𝓡∂ 2) S}
    {M : Finset S} (hS : IsBordered o M) (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hM : 2 ≤ M.card)
    {n : ℕ} (T : Fin n → Arc (𝓡∂ 2) M) (hT : Function.Injective T)
    (hTri : IsIdealTriangulation (Set.range T)) :
    Nonempty (Realisation o T) ∧
    ∀ R : Realisation o T,
      (∀ {P : Type u} [CoefficientSemifield P] [Subsingleton P] {F : Type v} [Field F]
        [Algebra (MonoidAlgebra ℤ P) F] (S₀ : SemifieldSeed P F (Fin n)) (hB₀ : S₀.B = R.matrix),
        StatementNotions.upperClusterAlgebra (MonoidAlgebra.of ℤ P) S₀.algebraicIndependent
          S₀.generates S₀.y S₀.skewSymmetrizable = S₀.clusterAlgebra ∧
        (∃ b : Module.Basis (CompatibleCollection (𝓡∂ 2) M) ℤ S₀.clusterAlgebra,
          ∀ C, (b C : F) = braceletProduct hS hbd hT hTri R hB₀ C) ∧
        ∃ b : Module.Basis (CompatibleCollection (𝓡∂ 2) M) ℤ S₀.clusterAlgebra,
          ∀ C, (b C : F) = bangleElement hS hbd hT hTri R hB₀ C) ∧
      ∀ {m : ℕ} {P : Type u} [CoefficientSemifield P] {F : Type v} [Field F]
        [Algebra (MonoidAlgebra ℤ P) F] (S₀ : SemifieldSeed P F (Fin n)) (gen : Fin m → P)
        (E : Matrix (Fin n ⊕ Fin m) (Fin n) ℤ), S₀.IsGeometricType gen E →
        ∀ hB₀ : S₀.B = R.matrix, (E.map (fun z : ℤ => (z : ℚ))).rank = n →
        (∃ b : Module.Basis (CompatibleCollection (𝓡∂ 2) M) (MonoidAlgebra ℤ P) S₀.clusterAlgebra,
          ∀ C, (b C : F) = bangleElement hS hbd hT hTri R hB₀ C) ∧
        (∃ b : Module.Basis (CompatibleCollection (𝓡∂ 2) M) (MonoidAlgebra ℤ P) S₀.clusterAlgebra,
          ∀ C, (b C : F) = braceletProduct hS hbd hT hTri R hB₀ C) ∧
        ∀ U, S₀.Reachable U → ∀ C, bangleElement hS hbd hT hTri R hB₀ C ∈ U.positiveLaurent ∧
          braceletProduct hS hbd hT hTri R hB₀ C ∈ U.positiveLaurent := by
  obtain ⟨hR, hfull⟩ := exists_bases_and_mem_positiveLaurent_proved.{u, v} hS hbd hM T hT hTri
  refine ⟨hR, fun R => ⟨fun {P} _ _ F _ _ S₀ hB₀ => ?_, hfull R⟩⟩
  obtain ⟨φ, hφ⟩ := FurtherTheory.MarkedSurface.exists_isClusterArcCorrespondence hS ⟨R, hB₀.symm⟩
  obtain ⟨harc, hu⟩ := curveElement_spec hS hbd hT hTri R hB₀
  have hb := SnakeGraph.bangles_basis_of_subsingleton
    (a := fun γ => curveElement hS hbd hT hTri R hB₀ (Sum.inl γ)) hS hbd hM hT hTri hB₀
    ⟨⟨φ, hφ, harc φ hφ⟩, hu⟩
  obtain ⟨-, hbr⟩ := braceletElement_basis _ _ 1 (fun _ => rfl) hb.1 hb.2
  have heq : braceletProduct hS hbd hT hTri R hB₀ = CompatibleCollection.braceletProd
      (fun γ => curveElement hS hbd hT hTri R hB₀ (Sum.inl γ))
      (fun ℓ => curveElement hS hbd hT hTri R hB₀ (Sum.inr ℓ)) 1 := funext fun μ =>
    Finsupp.prod_congr fun e he => by
      rcases e with γ | ℓ
      exacts [rfl, curveElement_bracelet hS hbd hT hTri R hB₀ ℓ (Finsupp.mem_support_iff.1 he)]
  exact ⟨(UpperClusterAlgebra.clusterAlgebra_eq_upperClusterAlgebra hbd hM R hB₀).symm,
    exists_basis_int (heq ▸ hbr.1) (heq ▸ hbr.2), exists_basis_int hb.1 hb.2⟩

end FurtherTheorems.SurfaceBases

end
