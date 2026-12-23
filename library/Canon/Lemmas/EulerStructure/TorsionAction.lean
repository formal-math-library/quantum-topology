/-
The torsion of an Euler structure is equivariant for the action of the first homology group.
-/
import Canon.Lemmas.EulerStructure.TorsionSign
import Canon.Lemmas.EulerStructure.VertexShift
import Canon.Lemmas.SingularHomology.PointClass

/-!
# The torsion and the action of `H₁(X)` on Euler structures

* The torsion is equivariant: `τ^φ(X, h e, ω) = φ(h) τ^φ(X, e, ω)` for `h` in `H₁(X)`;
  translating the lifted cell of dimension `n` of a fundamental family of cells by `h` moves its
  Euler structure by `(-1) ^ n h`.
* Every Euler structure arises from a fundamental family of cells of a maximal abelian covering;
  so, in a maximal abelian covering, the torsion has a value for every ring homomorphism, Euler
  structure and homology orientation.

## Main results

* `Topology.CWComplex.IsEulerTorsion.vadd`, `Topology.CWComplex.IsEulerTorsion.vadd_iff`: the
  values of the torsion of the translated Euler structure.
* `Topology.CWComplex.IsEulerTorsion.exists_isFamilyOf_eq`: every Euler structure is that of a
  fundamental family.
* `Topology.CWComplex.IsEulerTorsion.exists_of_isMaximalAbelianCovering`: the torsion has a
  value.
-/

namespace Topology.CWComplex.IsEulerTorsion

universe u v

open CategoryTheory AlgebraicTopology

section Vadd

variable {X : Type u} [TopologicalSpace X] [T2Space X] [cw : CWComplex (Set.univ : Set X)]
  [fin : Finite (Set.univ : Set X)] {F : Type v} [Field F]

omit [T2Space X] in
/-- **Translating a lifted cell moves the Euler structure.** In a maximal abelian covering, let
the fundamental family `f'` of cells be obtained from the family `f` by translating the lift of
one cell of `X`, of dimension `n₀`, by a class `g` of `H₁(X)`. If `e` is an Euler structure of
`f`, then `(-1) ^ n₀ g + e` is an Euler structure of `f'`: the leg of the spider to the cell is
prolonged by a path to the translated cell, which projects to a loop of class `g`, and the leg
counts with the sign `(-1) ^ n₀`. -/
theorem IsFamilyOf.vadd_cell {E : Type u} [TopologicalSpace E]
    [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E]
    {p : C(E, X)} (hp : IsMaximalAbelianCovering p) {f f' : FundamentalFamily p}
    {e : EulerStructure X} (hf : IsEulerTorsion.IsFamilyOf f e)
    (n₀ : ℕ) (i₀ : cell (Set.univ : Set X) n₀)
    (g : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))
    (hf0 : ∀ v, f'.lift n₀ i₀ v = g +ᵥ f.lift n₀ i₀ v)
    (hf' : ∀ n i, (⟨n, i⟩ : Σ n, cell (Set.univ : Set X) n) ≠ ⟨n₀, i₀⟩ →
      f'.lift n i = f.lift n i) :
    IsEulerTorsion.IsFamilyOf f' (((-1 : ℤ) ^ n₀ • g) +ᵥ e) := by
  classical
  obtain ⟨x, σ, ξ, hx, hσ, hξ, rfl⟩ := hf
  have hpc := hp.2.1
  have hfinc : _root_.Finite (Σ n, cell (Set.univ : Set X) n) :=
    RelCWComplex.finite_cells_of_finite
  let c₀ : Σ n, cell (Set.univ : Set X) n := ⟨n₀, i₀⟩
  obtain ⟨v₀, hv₀, hy₀⟩ := hσ c₀
  let ρ : Path (σ c₀ (stdSimplex.vertex 1)) (g +ᵥ σ c₀ (stdSimplex.vertex 1)) :=
    PathConnectedSpace.somePath _ _
  obtain ⟨β, γ, w, hβ0, hβ1, hγ0, hγ1, hw⟩ := exists_d_eq_simplexChain_trans (σ c₀) ρ
  obtain ⟨z, hz, hzc⟩ := hp.2.2 β g (by rw [hβ1, hβ0])
  -- the projection of the 2-chain
  let pw := ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom p)).f 2).hom w
  have hpw : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom pw =
      simplexChain (p.comp (σ c₀)) + simplexChain (p.comp β) - simplexChain (p.comp γ) := by
    have hcomm := (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom p)).comm 2 1
    have h1 := congrArg (fun k => k.hom w) hcomm
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
    rw [h1, hw, map_sub, map_add, map_simplexChain, map_simplexChain, map_simplexChain]
  -- the cycle `(-1) ^ n₀ (p ∘ γ - p ∘ σ c₀)`, of class `(-1) ^ n₀ g`
  let z' := (-1 : ℤ) ^ n₀ • (z - ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).toCycles 2 1).hom pw)
  have hz' : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles 1).hom z' =
      (-1 : ℤ) ^ n₀ • (simplexChain (p.comp γ) - simplexChain (p.comp (σ c₀))) := by
    show ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles 1).hom (_ • (z - _)) = _
    rw [map_zsmul, map_sub, hz, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      HomologicalComplex.toCycles_i, hpw]
    congr 1
    abel
  have hzc' : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ 1).hom z' =
      (-1 : ℤ) ^ n₀ • g := by
    show ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ 1).hom (_ • (z - _)) = _
    rw [map_zsmul, map_sub, hzc, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      HomologicalComplex.toCycles_comp_homologyπ]
    congr 1
    exact sub_zero g
  rw [EulerStructure.vadd_mk ξ z' hzc']
  refine ⟨x, Function.update σ c₀ γ, ξ.addCycle z', ?_, ?_, ?_, rfl⟩
  · intro c
    by_cases hc : c = c₀
    · subst hc
      rw [Function.update_self, hγ0, hx]
    · rw [Function.update_of_ne hc, hx]
  · intro c
    by_cases hc : c = c₀
    · subst hc
      rw [Function.update_self, hγ1]
      exact ⟨v₀, hv₀, by rw [hf0, hy₀]⟩
    · rw [Function.update_of_ne hc, hf' c.1 c.2 hc]
      exact hσ c
  · show ξ.chain + ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles 1).hom z' = _
    rw [hz', hξ]
    have hsum : ∀ c : Σ n, cell (Set.univ : Set X) n,
        ((-1) ^ c.1 : ℤ) • simplexChain (p.comp (Function.update σ c₀ γ c)) =
          ((-1) ^ c.1 : ℤ) • simplexChain (p.comp (σ c)) +
            (if c = c₀ then (-1 : ℤ) ^ n₀ •
              (simplexChain (p.comp γ) - simplexChain (p.comp (σ c₀))) else 0) := by
      intro c
      by_cases hc : c = c₀
      · subst hc
        rw [Function.update_self, if_pos rfl]
        show ((-1) ^ n₀ : ℤ) • _ = ((-1) ^ n₀ : ℤ) • _ + _
        rw [zsmul_sub]
        abel
      · rw [Function.update_of_ne hc, if_neg hc, add_zero]
    rw [finsum_congr hsum, finsum_add_distrib (Set.toFinite _) (Set.toFinite _),
      finsum_eq_single _ c₀ (fun c hc => if_neg hc), if_pos rfl]

omit [T2Space X] in
/-- **Translating the lifted vertex moves the Euler structure.** If the fundamental family `f'`
is obtained from the family `f` by translating the lift of one vertex of `X` by a class `g` of
`H₁(X)` and `e` is an Euler structure of `f`, then `g + e` is an Euler structure of `f'`. -/
theorem IsFamilyOf.vadd_vertex {E : Type u} [TopologicalSpace E]
    [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E]
    {p : C(E, X)} (hp : IsMaximalAbelianCovering p) {f f' : FundamentalFamily p}
    {e : EulerStructure X} (hf : IsEulerTorsion.IsFamilyOf f e)
    (i₀ : cell (Set.univ : Set X) 0)
    (g : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))
    (hf0 : ∀ v, f'.lift 0 i₀ v = g +ᵥ f.lift 0 i₀ v)
    (hf' : ∀ n i, (⟨n, i⟩ : Σ n, cell (Set.univ : Set X) n) ≠ ⟨0, i₀⟩ →
      f'.lift n i = f.lift n i) :
    IsEulerTorsion.IsFamilyOf f' (g +ᵥ e) := by
  have h := hf.vadd_cell hp 0 i₀ g hf0 hf'
  rwa [pow_zero, one_smul] at h

/-- **The torsion is equivariant**: `τ^φ(X, h e, ω) = φ(h) τ^φ(X, e, ω)` for every class `h` of
`H₁(X)`. The value for `e` computed from a fundamental family of cells gives the value for
`h e` computed from the family in which the lift of one vertex is translated by `h`. -/
theorem vadd
    {φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) →+* F}
    {e : EulerStructure X} {ω : HomologyOrientation X} {t : F}
    (h : IsEulerTorsion φ e ω t)
    (g : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) :
    IsEulerTorsion φ (g +ᵥ e) ω (φ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd g)) * t) := by
  have hpc := pathConnectedSpace h
  obtain ⟨E, _, _, p, hp, f, N, ord, ε, cR, k, hR, hS, m, t₀, hfam, htor, hcR, hrep, hω, hm,
    rfl⟩ := h
  obtain ⟨i₀⟩ := nonempty_cell_zero (X := X)
  have := hp.1.toMultiplicative.toContinuousConstSMul
  classical
  let f' : FundamentalFamily p := .mk f.isCoveringMap
    (fun n i => if (⟨n, i⟩ : Σ n, cell (Set.univ : Set X) n) = ⟨0, i₀⟩ then
      (RelCWComplex.smulMap (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) (Multiplicative.ofAdd g)).comp
          (f.lift n i) else f.lift n i)
    (fun n i v => by
      split_ifs
      · exact (hp.1.toMultiplicative.map_smul _).trans (f.apply_lift n i v)
      · exact f.apply_lift n i v)
  have hf0 : f'.lift 0 i₀ = (RelCWComplex.smulMap (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) (Multiplicative.ofAdd g)).comp
          (f.lift 0 i₀) := if_pos rfl
  have hfne : ∀ n i, (⟨n, i⟩ : Σ n, cell (Set.univ : Set X) n) ≠ ⟨0, i₀⟩ →
      f'.lift n i = f.lift n i := fun n i hne => if_neg hne
  have hm' : ∀ i, m < i → N i = 0 := fun i hi => by
    by_contra hne
    exact absurd (Finset.mem_Iic.1 (hm i hne)) (not_le.2 hi)
  have htor' := htor.of_smul_vertex m hm' i₀ (Multiplicative.ofAdd g) hf0 hfne
  have hfam' : IsEulerTorsion.IsFamilyOf f' (g +ᵥ e) :=
    hfam.vadd_vertex hp i₀ g (fun v => by rw [hf0]; rfl) hfne
  refine ⟨E, inferInstance, inferInstance, p, hp, f', N, ord, ε, cR, k, hR, hS, m, _, hfam',
    htor', ?_, hrep, hω, hm, ?_⟩
  · intro n j
    have hcomp : p.comp (f'.lift n (ord n j)) = p.comp (f.lift n (ord n j)) :=
      ContinuousMap.ext fun v => (f'.apply_lift n _ v).trans (f.apply_lift n _ v).symm
    rw [hcR, hcomp]
  · ring

/-- The values of the torsion of the Euler structure `h e` are the products by `φ(h)` of the
values of the torsion of `e`. -/
theorem vadd_iff
    {φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) →+* F}
    {e : EulerStructure X} {ω : HomologyOrientation X} {t : F}
    (g : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) :
    IsEulerTorsion φ (g +ᵥ e) ω (φ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd g)) * t) ↔
      IsEulerTorsion φ e ω t := by
  refine ⟨fun h => ?_, fun h => h.vadd g⟩
  have h' := h.vadd (-g)
  rwa [neg_vadd_vadd, ← mul_assoc, ← map_mul, ← map_mul, ← ofAdd_add, neg_add_cancel,
    ofAdd_zero, map_one, map_one, one_mul] at h'

end Vadd

section Arises

variable {X : Type u} [TopologicalSpace X] [T2Space X] [cw : CWComplex (Set.univ : Set X)]
  [fin : Finite (Set.univ : Set X)] {E : Type u} [TopologicalSpace E]
  [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E] {p : C(E, X)}

omit [T2Space X] fin in
/-- In a quotient covering of a CW complex `X` by an action of `H₁(X)`, the cell of a
fundamental family over one cell of `X` can be translated by any class, the other cells being
kept. -/
theorem exists_family_vadd_cell
    (hp : IsAddQuotientCoveringMap p (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))
    (f : FundamentalFamily p) (c₀ : Σ n, cell (Set.univ : Set X) n)
    (g : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) :
    ∃ f' : FundamentalFamily p, (∀ v, f'.lift c₀.1 c₀.2 v = g +ᵥ f.lift c₀.1 c₀.2 v) ∧
      ∀ n i, (⟨n, i⟩ : Σ n, cell (Set.univ : Set X) n) ≠ c₀ → f'.lift n i = f.lift n i := by
  classical
  have := hp.toMultiplicative.toContinuousConstSMul
  let f' : FundamentalFamily p := .mk f.isCoveringMap
    (fun n i => if (⟨n, i⟩ : Σ n, cell (Set.univ : Set X) n) = c₀ then
      (RelCWComplex.smulMap (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) (Multiplicative.ofAdd g)).comp
          (f.lift n i) else f.lift n i)
    (fun n i v => by
      split_ifs
      · exact (hp.toMultiplicative.map_smul _).trans (f.apply_lift n i v)
      · exact f.apply_lift n i v)
  refine ⟨f', fun v => ?_, fun n i hne => if_neg hne⟩
  have h1 : f'.lift c₀.1 c₀.2 = (RelCWComplex.smulMap (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) (Multiplicative.ofAdd g)).comp
          (f.lift c₀.1 c₀.2) := if_pos rfl
  rw [h1]
  rfl

omit [T2Space X] in
/-- **Every Euler structure arises from a fundamental family of cells** of a maximal abelian
covering: the Euler structure of any family is moved to the given one by a class of `H₁(X)`, and
the lift of a vertex is translated by this class. -/
theorem exists_isFamilyOf_eq (hp : IsMaximalAbelianCovering p) (e : EulerStructure X) :
    ∃ f : FundamentalFamily p, IsEulerTorsion.IsFamilyOf f e := by
  have hpc := hp.2.1
  obtain ⟨ξ, rfl⟩ := e.exists_mk_eq
  obtain ⟨y⟩ := (inferInstance : Nonempty E)
  have : Nonempty X := ⟨p y⟩
  obtain ⟨i₀⟩ := nonempty_cell_zero (X := X)
  obtain ⟨f₀⟩ := FundamentalFamily.nonempty_iff.2 ⟨hp.isCoveringMap, hp.surjective⟩
  obtain ⟨e₀, he₀⟩ := exists_isFamilyOf ξ.signedCellSum_one f₀
  obtain ⟨h, hh⟩ := EulerStructure.exists_vadd_eq e₀ (EulerStructure.mk ξ)
  obtain ⟨f, hf0, hf⟩ := exists_family_vadd_cell hp.1 f₀ ⟨0, i₀⟩ h
  exact ⟨f, hh ▸ he₀.vadd_vertex hp i₀ h hf0 hf⟩

/-- The real homology of a finite CW complex has a graded basis with finitely many non-zero
degrees: the homology is finite dimensional in each degree and vanishes above the dimensions of
the cells. -/
theorem exists_gradedBasis :
    ∃ (k : ℕ → ℕ) (_ : ∀ n, Module.Basis (Fin (k n)) ℝ
      (((singularHomologyFunctor (ModuleCat.{u} ℝ) n).obj
        (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of X))), {i | k i ≠ 0}.Finite := by
  have hfin : ∀ n, Module.Finite ℝ (((singularHomologyFunctor (ModuleCat.{u} ℝ) n).obj
      (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of X)) := fun n =>
    have : Module.Finite ℝ (((singularHomologyFunctor (ModuleCat.{u} ℝ) n).obj
        (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of (Set.univ : Set X))) :=
      finite_homology ℝ (Set.univ : Set X) n
    Module.Finite.equiv (singularHomologyLinearEquivOfHomeomorph
      (ModuleCat.of ℝ (ULift.{u} ℝ)) n (Homeomorph.Set.univ X))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := (Set.univ : Set X)) (D := ∅))
  refine ⟨fun n => Module.finrank ℝ (((singularHomologyFunctor (ModuleCat.{u} ℝ) n).obj
      (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of X)), fun n => Module.finBasis ℝ _,
    (Set.finite_lt_nat N).subset fun n hn => ?_⟩
  by_contra hNn
  have hsub : Subsingleton (((singularHomologyFunctor (ModuleCat.{u} ℝ) n).obj
      (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of (Set.univ : Set X))) :=
    subsingleton_homology_of_isEmpty_cell ℝ (Set.univ : Set X) n
      fun j hj => hN j ((not_lt.1 hNn).trans hj)
  have : Subsingleton (((singularHomologyFunctor (ModuleCat.{u} ℝ) n).obj
      (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of X)) :=
    (singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℝ (ULift.{u} ℝ)) n
      (Homeomorph.Set.univ X)).symm.injective.subsingleton
  exact hn (Module.finrank_zero_of_subsingleton)

/-- **The torsion has a value.** If the finite CW complex `X` has a maximal abelian covering,
then for every ring homomorphism `φ : ℤ[H₁(X)] → F`, every Euler structure `e` and every homology
orientation `ω` of `X`, the torsion `τ^φ(X, e, ω)` has a value: `e` arises from a fundamental
family of cells, and `ω` or `-ω` is determined by a graded basis of the real homology. -/
theorem exists_of_isMaximalAbelianCovering {F : Type v} [Field F]
    (hp : IsMaximalAbelianCovering p)
    (φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) →+* F)
    (e : EulerStructure X) (ω : HomologyOrientation X) : ∃ t, IsEulerTorsion φ e ω t := by
  obtain ⟨f, hf⟩ := exists_isFamilyOf_eq hp e
  obtain ⟨k, hS, hk⟩ := exists_gradedBasis (X := X)
  rcases HomologyOrientation.isPositive_or_isPositive_neg hS hk ω with hω | hω
  · obtain ⟨t, ht⟩ := exists_ofCovering p hp.1 φ hf hω
    exact ⟨t, E, inferInstance, inferInstance, p, hp, ht⟩
  · obtain ⟨t, ht⟩ := exists_ofCovering p hp.1 φ hf hω
    exact ⟨-t, neg_iff.1 ⟨E, inferInstance, inferInstance, p, hp, ht⟩⟩

end Arises

end Topology.CWComplex.IsEulerTorsion
