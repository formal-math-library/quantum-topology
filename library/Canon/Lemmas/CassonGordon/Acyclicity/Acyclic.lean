import Canon.Lemmas.CassonGordon.Acyclicity.SurgeryCover
import Canon.Lemmas.CassonGordon.Acyclicity.TwistedTorsion

/-!
# The twisted homology of the zero surgery is torsion

Let `M` have finite first homology and let `a` be a cocycle of the zero surgery `N` with values in
`ℤ/m × ℤ`, `m` a power of a prime `l`, whose second component is on the complement of the lift a
homomorphism that is `1` on the meridian.  The infinite cyclic cover of `N` has finitely many
`1`-cycles modulo `l`, hence so has its cyclic `m`-fold cover, and so the twisted first homology is
killed by a nonzero Laurent polynomial.  In degree zero a loop of degree one gives such a
polynomial.

## Main results

* `Knot.IsSmoothCyclicBranchedCover.exists_smul_mem_range_twistedBoundary_one`.
* `Knot.IsSmoothCyclicBranchedCover.exists_smul_mem_range_twistedBoundary_zero`.
-/

open scoped Manifold ContDiff Topology LaurentPolynomial
open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Metric Set
open SingularHomology (integralH1)
open Knot.CassonGordon
open Knot.IsTwistedIntersectionMatrix (monomial monomial_add)
open Knot.IsZeroSurgeryOfLift (chainImage chainClass)

noncomputable section

namespace Knot

namespace CassonGordon

variable {X E E' : Type} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace E']
  {G H : Type} [AddCommGroup G] [AddCommGroup H]

/-- An isomorphism of the values carries covers to covers. -/
theorem IsCocycleCover.map_addEquiv {a : singularCochain X G 1} {p : C(E, X)} {b : E → G}
    (hp : IsCocycleCover a p b) (φ : G ≃+ H) :
    IsCocycleCover (fun σ => φ (a σ)) p fun e => φ (b e) where
  edge e := (map_add φ _ _).symm.trans (congrArg φ (hp.edge e))
  lift n σ g := by
    obtain ⟨τ, ⟨hτ, hg⟩, hu⟩ := hp.lift n σ (φ.symm g)
    exact ⟨τ, ⟨hτ, by rw [hg, φ.apply_symm_apply]⟩, fun τ' ⟨h1, h2⟩ =>
      hu τ' ⟨h1, by rw [← h2, φ.symm_apply_apply]⟩⟩

/-- The first edge of an edge is the edge. -/
theorem firstEdge_eq (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) : firstEdge σ = σ := by
  have h : (frontFace 1 1 : ⦋1⦌ ⟶ ⦋1⦌) = 𝟙 _ := by
    ext i
    fin_cases i <;> rfl
  rw [firstEdge, h, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- The twisted boundary of the simplex of a path. -/
theorem twistedBoundary_ofPath {R : Type} [CommRing R] (u : singularCochain X R 1) {x y : X}
    (γ : Path x y) (r : R) :
    twistedBoundary u 1 (Finsupp.single (ofPath γ) r) =
      Finsupp.single (vertexAt y) (r * u (ofPath γ)) - Finsupp.single (vertexAt x) r := by
  rw [twistedBoundary, Finsupp.linearCombination_single, Fin.sum_univ_one, firstEdge_eq,
    show (0 : Fin 1).succ = (1 : Fin 2) from rfl, δ_zero_ofPath, δ_one_ofPath, smul_add]
  simp [sub_eq_add_neg]

/-- A monomial of positive degree is not one. -/
theorem monomial_sub_one_ne_zero {m : ℕ} (j : ZMod m) {k : ℤ} (hk : k ≠ 0) :
    monomial (j, k) - 1 ≠ 0 := fun h => by
  rw [sub_eq_zero, monomial, ← LaurentPolynomial.single_eq_C_mul_T] at h
  rcases AddMonoidAlgebra.single_inj.1 (h.trans AddMonoidAlgebra.one_def) with h' | h'
  · exact hk h'.1
  · exact one_ne_zero h'.2

/-- Twisted `0`-chains of a path connected space with a loop of nonzero degree are torsion. -/
theorem smul_mem_range_twistedBoundary_zero [PathConnectedSpace X] {m : ℕ} [NeZero m]
    (a : singularCochain X (ZMod m × ℤ) 1) {x₀ : X} (γ : Path x₀ x₀)
    (c : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌ →₀ ℂ[T;T⁻¹]) :
    (monomial (a (ofPath γ)) - 1) • c ∈ LinearMap.range (twistedBoundary (multiplier a) 1) := by
  induction c using Finsupp.induction_linear with
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add f g hf hg => rw [smul_add]; exact Submodule.add_mem _ hf hg
  | single σ r =>
    obtain ⟨x, rfl⟩ := exists_vertexAt σ
    let β := PathConnectedSpace.somePath x₀ x
    set u := monomial (a (ofPath γ))
    set w := monomial (a (ofPath β))
    set v := monomial (-a (ofPath β))
    have hvw : v * w = 1 := by
      rw [← monomial_add, neg_add_cancel]
      simp [monomial]
    refine ⟨Finsupp.single (ofPath β) ((u - 1) * r * v) +
      Finsupp.single (ofPath γ) (r * v), ?_⟩
    rw [map_add, twistedBoundary_ofPath, twistedBoundary_ofPath, Finsupp.smul_single,
      smul_eq_mul, mul_assoc _ v w, hvw, mul_one]
    simp only [Finsupp.single_sub, sub_mul, one_mul]
    change _ + (Finsupp.single _ (r * v * u) - _) = _
    rw [show r * v * u = u * r * v by ring]
    abel

end CassonGordon

variable {n : ℕ} {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {M N : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {oN : Manifold.Orientation (𝓡 3) N} {f : C(↥((p ⁻¹' K.carrier)ᶜ), N)} {μ : integralH1 N}
  {m : ℕ} {a : singularCochain N (ZMod m × ℤ) 1}

omit [IsManifold (𝓡 3) ∞ N] in
/-- A manifold is modelled on convex sets. -/
theorem convexModel_charts (x : N) : ∃ (C : Set (EuclideanSpace ℝ (Fin 3))), Convex ℝ C ∧
    ∃ Φ : OpenPartialHomeomorph N C, x ∈ Φ.source :=
  ⟨univ, convex_univ,
    (chartAt (H := EuclideanSpace ℝ (Fin 3)) x).transHomeomorph (Homeomorph.Set.univ _).symm,
    mem_chart_source (EuclideanSpace ℝ (Fin 3)) x⟩

namespace IsSmoothCyclicBranchedCover

variable (h : IsSmoothCyclicBranchedCover n K o p)
  (hN : IsLiftMeridian K o p oN f μ)
  (htors : ∀ x : integralH1 M, ∃ k : ℤ, k ≠ 0 ∧ k • x = 0) {d : integralH1 N →+ ℤ} (hd : d μ = 1)
  (ha : a ∈ singularCocyclesB ℤ N (ZMod m × ℤ) 1)
  (had : ∀ c : singularChain ↥((p ⁻¹' K.carrier)ᶜ) 1, singularChainBoundary _ 1 c = 0 →
    (Finsupp.linearCombination ℤ a (chainImage f c)).2 = d (chainClass (chainImage f c)))
include h hN htors hd ha had

omit ha in
/-- The twisted `0`-chains of the surgery are killed by one nonzero polynomial. -/
theorem exists_smul_mem_range_twistedBoundary_zero [NeZero m] :
    ∃ r : ℂ[T;T⁻¹], r ≠ 0 ∧ ∀ c : (TopCat.toSSet.obj (TopCat.of N)) _⦋0⦌ →₀ ℂ[T;T⁻¹],
      r • c ∈ LinearMap.range (twistedBoundary (multiplier a) 1) := by
  have hd₂ : ∀ c, Finsupp.linearCombination ℤ (fun σ => (a σ).2) c =
      (Finsupp.linearCombination ℤ a c).2 := fun c =>
    ((AddMonoidHom.snd (ZMod m) ℤ).toIntLinearMap.map_finsupp_linearCombination c).symm
  obtain ⟨-, hval⟩ := h.cocycle_degree hN htors hd (a := fun σ => (a σ).2)
    fun c hc => (hd₂ _).trans (had c hc)
  obtain ⟨hNc, c₀, hc₀⟩ := hN.exists_surjective_fundamentalGroup h
  obtain ⟨γ, hγ⟩ := hval c₀ hc₀ hNc 1
  refine ⟨monomial (a (ofPath γ)) - 1, ?_, smul_mem_range_twistedBoundary_zero a γ⟩
  exact monomial_sub_one_ne_zero (a (ofPath γ)).1 (by rw [hγ]; exact one_ne_zero)

/-- **The first twisted homology of the surgery is torsion.** -/
theorem exists_smul_mem_range_twistedBoundary_one {l α : ℕ} (hl : l.Prime) (hm : m = l ^ α) :
    ∃ r : ℂ[T;T⁻¹], r ≠ 0 ∧ ∀ c : (TopCat.toSSet.obj (TopCat.of N)) _⦋1⦌ →₀ ℂ[T;T⁻¹],
      twistedBoundary (multiplier a) 1 c = 0 →
        r • c ∈ LinearMap.range (twistedBoundary (multiplier a) 2) := by
  have : Fact l.Prime := ⟨hl⟩
  have : NeZero m := ⟨hm ▸ pow_ne_zero _ hl.ne_zero⟩
  obtain ⟨-, _ν, ψ, _γ, _, hψ, -⟩ := id hN
  have : T2Space N := hψ.1
  have : CompactSpace N := hψ.2.1
  have hX := convexModel_charts (N := N)
  have := locallyPathConnectedSpace_of_convexModel hX
  -- the infinite cyclic cover
  have hsnd := comp_mem_singularCocycles ha (AddMonoidHom.snd (ZMod m) ℤ)
  obtain ⟨E, tE, actE, q, b, hq, hE, -⟩ :=
    exists_isCocycleCover hsnd (exists_primitive_near hX hsnd)
  have hqc : IsCoveringMap q := hq.isCoveringMap
  have hd₂ : ∀ c, Finsupp.linearCombination ℤ (fun σ => (a σ).2) c =
      (Finsupp.linearCombination ℤ a c).2 := fun c =>
    ((AddMonoidHom.snd (ZMod m) ℤ).toIntLinearMap.map_finsupp_linearCombination c).symm
  obtain ⟨hpc, hfin⟩ := h.exists_finset_homology_mod_surgeryCover hN htors hd hsnd
    (fun c hc => (hd₂ _).trans (had c hc)) hE hqc
  -- its cover of prime power degree
  have hEm := convexModel_of_isLocalHomeomorph hX hqc.isLocalHomeomorph
  have := locallyPathConnectedSpace_of_convexModel hEm
  have hfst : (fun σ => (a (singularSimplexMap 1 q σ)).1) ∈ singularCocyclesB ℤ E (ZMod m) 1 :=
    (singularCocycleMap ℤ (ZMod m) 1 q
      ⟨_, comp_mem_singularCocycles ha (AddMonoidHom.fst (ZMod m) ℤ)⟩).2
  obtain ⟨E', tE', actE', r, b', hr, hE', hb'⟩ :=
    exists_isCocycleCover hfst (exists_primitive_near hEm hfst)
  have hrc : IsCoveringMap r := hr.isCoveringMap
  have := locallyPathConnectedSpace_of_convexModel
    (convexModel_of_isLocalHomeomorph hEm hrc.isLocalHomeomorph)
  let G : E' ≃ₜ E' :=
    { toFun := fun y => (1 : ZMod m) +ᵥ y
      invFun := fun y => (-1 : ZMod m) +ᵥ y
      left_inv := fun y => neg_vadd_vadd 1 y
      right_inv := fun y => vadd_neg_vadd 1 y
      continuous_toFun := hr.continuous_const_vadd 1
      continuous_invFun := hr.continuous_const_vadd (-1) }
  have hG : ∀ (i : ℕ) y, (G ^ i) y = (i : ZMod m) +ᵥ y := by
    intro i
    induction i with
    | zero => intro y; simp
    | succ i ih =>
      intro y
      rw [pow_succ', Homeomorph.mul_apply, ih, Nat.cast_succ, add_comm, add_vadd]
      rfl
  have hsub : ∀ (B : ModuleCat.{0} ℤ) (_ : B ≃ₗ[ℤ] ℤ),
      Subsingleton {x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj B).obj
        (TopCat.of E) // l • x = 0} := fun B e₀ => by
    let e := (singularHomologyZeroLinearEquiv B E).trans (Finsupp.mapRange.linearEquiv e₀)
    have hz : ∀ x : {x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj B).obj
        (TopCat.of E) // l • x = 0}, x.1 = 0 := fun x => by
      have h := congrArg e x.2
      rw [map_nsmul, map_zero] at h
      exact e.map_eq_zero_iff.1 ((smul_eq_zero.1 h).resolve_left hl.ne_zero)
    exact ⟨fun x y => Subtype.ext ((hz x).trans (hz y).symm)⟩
  have := hsub (ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ)
  have := hsub (ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv
  refine exists_smul_mem_range_of_finset_cycles hX ha 0 (p' := q.comp r)
    (b' := fun e => (b' e, b (r e))) ((IsCocycleCover.prod
      (a := fun σ => ((a σ).2, (a σ).1)) hE hE').map_addEquiv AddEquiv.prodComm)
    (hqc.isLocalHomeomorph.comp hrc.isLocalHomeomorph)
    (exists_finset_cycles_of_decomposition hl.ne_zero 0
      (_root_.CassonGordon.exists_finset_cycles_mod_of_covering G hrc hr.toIsQuotientMap.surjective
        (fun y => hr.apply_eq_iff_mem_orbit.2 ⟨1, rfl⟩) (fun y z hyz => ?_) (a := α) ?_ ?_ 0
        (_root_.CassonGordon.exists_finset_cycles_mod_of_homology 0 (hfin l hl))))
  · obtain ⟨g, hg⟩ := hr.apply_eq_iff_mem_orbit.1 hyz.symm
    exact ⟨g.val, by rw [hG, ZMod.natCast_zmod_val]; exact hg.symm⟩
  · refine Homeomorph.ext fun y => ?_
    rw [← hm, hG, ZMod.natCast_self, zero_vadd]
    rfl
  · intro y i hi him heq
    have h0 := congrArg b' heq
    rw [hG, hb', add_eq_right, ZMod.natCast_eq_zero_iff] at h0
    exact absurd (Nat.le_of_dvd hi h0) (hm ▸ him).not_ge

end IsSmoothCyclicBranchedCover

end Knot
