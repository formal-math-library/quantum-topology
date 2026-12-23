/-
Euler structures of a disjoint union.
-/
import Canon.Lemmas.CWComplex.Sum
import Canon.Lemmas.SingularHomology.SumChain
import Canon.Lemmas.EulerStructure.Quotient

/-!
# Euler structures of a disjoint union

Turaev: `Eul(X) = ∏ Eul(X₀)`, the product over the components `X₀` of `X`.  Here the two-piece
case is proved, for the disjoint union `X ⊕ Y` of two finite CW complexes with its CW structure
`Topology.CWComplex.sum`:

* an Euler chain of `X` and an Euler chain of `Y` make an Euler chain of `X ⊕ Y`
  (`Topology.CWComplex.EulerChain.sum`), and every Euler chain of `X ⊕ Y` is of this form
  (`Topology.CWComplex.EulerChain.exists_eq_sum`);
* the quotient of two such Euler chains is the sum of the images of the quotients in `X` and in
  `Y` (`Topology.CWComplex.EulerChain.IsQuotient.sum`);
* hence a map `Eul(X) × Eul(Y) → Eul(X ⊕ Y)` (`Topology.CWComplex.EulerStructure.sum`), which is
  a bijection (`Topology.CWComplex.EulerStructure.sum_bijective`) and is compatible with the
  actions of `H₁(X)`, `H₁(Y)` and `H₁(X ⊕ Y)` (`Topology.CWComplex.EulerStructure.vadd_sum`);
* in particular `X ⊕ Y` has an Euler structure exactly when both `X` and `Y` have one
  (`Topology.CWComplex.nonempty_eulerStructure_sum_iff`), and it has none when the alternating
  number of the cells of one of the two pieces does not vanish, even if that of all cells does
  (`Topology.CWComplex.isEmpty_eulerStructure_sum_left`,
  `Topology.CWComplex.isEmpty_eulerStructure_sum_right`).
-/

namespace Topology.CWComplex

universe u

open CategoryTheory AlgebraicTopology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [cwX : CWComplex (Set.univ : Set X)] [cwY : CWComplex (Set.univ : Set Y)]
  [finX : Finite (Set.univ : Set X)] [finY : Finite (Set.univ : Set Y)]

attribute [local instance] sum finite_sum

section Chains

/-- The alternating sum over the cells of a disjoint union is the sum of the alternating sums
over the cells of the two pieces. -/
theorem signedCellSum_sum {M : Type*} [AddCommGroup M]
    (f : (Σ n, cell (Set.univ : Set (X ⊕ Y)) n) → M) :
    signedCellSum f =
      signedCellSum (fun c : Σ n, cell (Set.univ : Set X) n => f ⟨c.1, Sum.inl c.2⟩) +
        signedCellSum (fun c : Σ n, cell (Set.univ : Set Y) n => f ⟨c.1, Sum.inr c.2⟩) := by
  have h1 : _root_.Finite (Σ n, cell (Set.univ : Set X) n) := RelCWComplex.finite_cells_of_finite
  have h2 : _root_.Finite (Σ n, cell (Set.univ : Set Y) n) := RelCWComplex.finite_cells_of_finite
  let _ := Fintype.ofFinite (Σ n, cell (Set.univ : Set X) n)
  let _ := Fintype.ofFinite (Σ n, cell (Set.univ : Set Y) n)
  rw [signedCellSum_eq_finsum, signedCellSum_eq_finsum, signedCellSum_eq_finsum,
    ← finsum_comp_equiv (sumCellEquiv (X := X) (Y := Y)), finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
  rfl

/-- **The disjoint union of two Euler chains.** An Euler chain of `X` and an Euler chain of `Y`
make an Euler chain of the disjoint union `X ⊕ Y`: the sum of the images of the two singular
chains, with the points of both. -/
noncomputable def EulerChain.sum (ξ : EulerChain X) (η : EulerChain Y) : EulerChain (X ⊕ Y) where
  chain := ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom
      (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)))).f 1).hom ξ.chain +
    ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
        (TopCat.ofHom (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)))).f 1).hom η.chain
  point c := Sum.elim (fun i => Sum.inl (ξ.point ⟨c.1, i⟩)) (fun j => Sum.inr (η.point ⟨c.1, j⟩))
    c.2
  point_mem := by
    rintro ⟨n, i | j⟩
    · rw [openCell_sum_inl]
      exact Set.mem_image_of_mem _ (ξ.point_mem ⟨n, i⟩)
    · rw [openCell_sum_inr]
      exact Set.mem_image_of_mem _ (η.point_mem ⟨n, j⟩)
  d_chain := by
    have c1 := congrArg (fun k => k.hom ξ.chain)
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
          (TopCat.ofHom (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)))).comm 1 0)
    have c2 := congrArg (fun k => k.hom η.chain)
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
          (TopCat.ofHom (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)))).comm 1 0)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at c1 c2
    rw [map_add, c1, c2, ξ.d_chain, η.d_chain, signedCellSum_sum]
    congr 1
    · rw [← AddMonoidHom.coe_coe, map_signedCellSum]
      congr 1
      funext c
      exact map_simplexChain _ _
    · rw [← AddMonoidHom.coe_coe, map_signedCellSum]
      congr 1
      funext c
      exact map_simplexChain _ _

/-- The singular chain of the disjoint union of two Euler chains. -/
theorem EulerChain.sum_chain (ξ : EulerChain X) (η : EulerChain Y) :
    (ξ.sum η).chain =
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
          (TopCat.ofHom (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)))).f 1).hom ξ.chain +
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
          (TopCat.ofHom (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)))).f 1).hom η.chain :=
  rfl

/-- **Every Euler chain of a disjoint union is the disjoint union of two Euler chains.** -/
theorem EulerChain.exists_eq_sum (ζ : EulerChain (X ⊕ Y)) :
    ∃ (ξ : EulerChain X) (η : EulerChain Y), ζ = ξ.sum η := by
  obtain ⟨a, b, hab⟩ := exists_eq_map_inl_add_map_inr ζ.chain
  -- the points of `ζ` in the cells of `X` and of `Y`
  have hp : ∀ c : Σ n, cell (Set.univ : Set X) n, ∃ x ∈ openCell c.1 c.2,
      Sum.inl x = ζ.point ⟨c.1, Sum.inl c.2⟩ := fun c => by
    have h := ζ.point_mem ⟨c.1, Sum.inl c.2⟩
    rwa [openCell_sum_inl] at h
  have hq : ∀ c : Σ n, cell (Set.univ : Set Y) n, ∃ y ∈ openCell c.1 c.2,
      Sum.inr y = ζ.point ⟨c.1, Sum.inr c.2⟩ := fun c => by
    have h := ζ.point_mem ⟨c.1, Sum.inr c.2⟩
    rwa [openCell_sum_inr] at h
  choose p hpm hpe using hp
  choose q hqm hqe using hq
  -- the boundaries of the two pieces
  have c1 := congrArg (fun k => k.hom a)
    ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
        (TopCat.ofHom (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)))).comm 1 0)
  have c2 := congrArg (fun k => k.hom b)
    ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
        (TopCat.ofHom (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)))).comm 1 0)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at c1 c2
  have hd := ζ.d_chain
  rw [hab, map_add, c1, c2, signedCellSum_sum] at hd
  have e1 : signedCellSum (fun c : Σ n, cell (Set.univ : Set X) n => simplexChain
      (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (ζ.point ⟨c.1, Sum.inl c.2⟩))) =
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
          (TopCat.ofHom (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)))).f 0).hom
        (signedCellSum fun c => simplexChain
          (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (p c))) := by
    rw [← AddMonoidHom.coe_coe, map_signedCellSum]
    congr 1
    funext c
    rw [← hpe c]
    exact (map_simplexChain (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y))
      (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (p c))).symm
  have e2 : signedCellSum (fun c : Σ n, cell (Set.univ : Set Y) n => simplexChain
      (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (ζ.point ⟨c.1, Sum.inr c.2⟩))) =
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
          (TopCat.ofHom (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)))).f 0).hom
        (signedCellSum fun c => simplexChain
          (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (q c))) := by
    rw [← AddMonoidHom.coe_coe, map_signedCellSum]
    congr 1
    funext c
    rw [← hqe c]
    exact (map_simplexChain (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y))
      (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (q c))).symm
  rw [e1, e2] at hd
  have hz : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom
      (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)))).f 0).hom
        (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj
            (TopCat.of X)).d 1 0).hom a - signedCellSum fun c => simplexChain
          (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (p c))) +
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
          (TopCat.ofHom (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)))).f 0).hom
        (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj
            (TopCat.of Y)).d 1 0).hom b - signedCellSum fun c => simplexChain
          (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (q c))) = 0 := by
    rw [map_sub, map_sub, sub_add_sub_comm, hd, sub_self]
  obtain ⟨ha, hb⟩ := eq_zero_of_map_inl_add_map_inr_eq_zero hz
  refine ⟨⟨a, p, hpm, sub_eq_zero.1 ha⟩, ⟨b, q, hqm, sub_eq_zero.1 hb⟩,
    EulerChain.eq_of_chain_eq hab⟩

/-- **The quotient of disjoint unions of Euler chains.** If `h` is the quotient of the Euler
chains `ξ` and `ξ'` of `X` and `h'` is the quotient of the Euler chains `η` and `η'` of `Y`,
then the quotient of the disjoint unions is the sum of the images of `h` and `h'` in
`H₁(X ⊕ Y)`. -/
theorem EulerChain.IsQuotient.sum {ξ ξ' : EulerChain X} {η η' : EulerChain Y}
    {h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj
        (TopCat.of X)} {h' : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of Y)}
    (hq : ξ.IsQuotient ξ' h) (hq' : η.IsQuotient η' h') :
    (ξ.sum η).IsQuotient (ξ'.sum η')
      ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
          (TopCat.ofHom (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)))).hom h +
        (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
            (TopCat.ofHom (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)))).hom h') := by
  obtain ⟨γ, r, s0, s1, z, hz, rfl⟩ := hq
  obtain ⟨γ', r', s0', s1', z', hz', rfl⟩ := hq'
  have n1 := congrArg (fun k => k.hom z) (HomologicalComplex.homologyπ_naturality
    (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
        (TopCat.ofHom (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)))) 1)
  have n2 := congrArg (fun k => k.hom z') (HomologicalComplex.homologyπ_naturality
    (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
        (TopCat.ofHom (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)))) 1)
  have i1 := congrArg (fun k => k.hom z) (HomologicalComplex.cyclesMap_i
    (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
        (TopCat.ofHom (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)))) 1)
  have i2 := congrArg (fun k => k.hom z') (HomologicalComplex.cyclesMap_i
    (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
        (TopCat.ofHom (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)))) 1)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at n1 n2 i1 i2
  refine ⟨fun c => Sum.elim
      (fun i => (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)).comp (γ ⟨c.1, i⟩))
      (fun j => (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)).comp (γ' ⟨c.1, j⟩)) c.2, ?_, ?_, ?_,
    (HomologicalComplex.cyclesMap
      (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
          (TopCat.ofHom (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)))) 1).hom z +
    (HomologicalComplex.cyclesMap
      (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
          (TopCat.ofHom (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)))) 1).hom z', ?_, ?_⟩
  · rintro ⟨n, i | j⟩
    · rw [openCell_sum_inl]
      rintro _ ⟨s, rfl⟩
      exact Set.mem_image_of_mem _ (r ⟨n, i⟩ ⟨s, rfl⟩)
    · rw [openCell_sum_inr]
      rintro _ ⟨s, rfl⟩
      exact Set.mem_image_of_mem _ (r' ⟨n, j⟩ ⟨s, rfl⟩)
  · rintro ⟨n, i | j⟩
    · exact congrArg Sum.inl (s0 ⟨n, i⟩)
    · exact congrArg Sum.inr (s0' ⟨n, j⟩)
  · rintro ⟨n, i | j⟩
    · exact congrArg Sum.inl (s1 ⟨n, i⟩)
    · exact congrArg Sum.inr (s1' ⟨n, j⟩)
  · rw [map_add, i1, i2, hz, hz', signedCellSum_sum, EulerChain.sum_chain, EulerChain.sum_chain,
      map_add, map_add, map_sub, map_sub]
    have e1 : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom
        (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)))).f 1).hom
        (signedCellSum fun c => simplexChain (γ c)) =
        signedCellSum fun c : Σ n, cell (Set.univ : Set X) n => simplexChain
          ((⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)).comp (γ c)) := by
      rw [← AddMonoidHom.coe_coe, map_signedCellSum]
      congr 1
      funext c
      exact map_simplexChain _ _
    have e2 : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom
        (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)))).f 1).hom
        (signedCellSum fun c => simplexChain (γ' c)) =
        signedCellSum fun c : Σ n, cell (Set.univ : Set Y) n => simplexChain
          ((⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)).comp (γ' c)) := by
      rw [← AddMonoidHom.coe_coe, map_signedCellSum]
      congr 1
      funext c
      exact map_simplexChain _ _
    rw [e1, e2]
    show _ = _ - _ + (signedCellSum (fun c : Σ n, cell (Set.univ : Set X) n => simplexChain
        ((⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)).comp (γ c))) +
      signedCellSum (fun c : Σ n, cell (Set.univ : Set Y) n => simplexChain
        ((⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)).comp (γ' c))))
    abel
  · rw [map_add, ← n1, ← n2]
    rfl

end Chains

section Structures

/-- **The disjoint union of two Euler structures**: the Euler structure of `X ⊕ Y` represented
by the disjoint union of Euler chains representing an Euler structure of `X` and an Euler
structure of `Y`. -/
noncomputable def EulerStructure.sum (e : EulerStructure X) (e' : EulerStructure Y) :
    EulerStructure (X ⊕ Y) :=
  Quot.map₂ EulerChain.sum
    (fun ξ η η' hq => by
      have h := ξ.isQuotient_self.sum hq
      rwa [map_zero, map_zero, zero_add] at h)
    (fun ξ ξ' η hq => by
      have h := hq.sum η.isQuotient_self
      rwa [map_zero, map_zero, add_zero] at h) e e'

/-- The disjoint union of the Euler structures represented by two Euler chains is represented
by their disjoint union. -/
theorem EulerStructure.sum_mk (ξ : EulerChain X) (η : EulerChain Y) :
    EulerStructure.sum (EulerStructure.mk ξ) (EulerStructure.mk η) =
      EulerStructure.mk (ξ.sum η) :=
  rfl

/-- **The disjoint union of Euler structures is equivariant**: acting with a class of `H₁(X)` on
the first Euler structure and with a class of `H₁(Y)` on the second amounts to acting on their
disjoint union with the sum of the images of the two classes in `H₁(X ⊕ Y)`. -/
theorem EulerStructure.vadd_sum (h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) (h' :
    ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj
    (TopCat.of Y)) (e : EulerStructure X) (e' : EulerStructure Y) :
    ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
        (TopCat.ofHom (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)))).hom h +
        (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
            (TopCat.ofHom (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)))).hom h') +ᵥ
      EulerStructure.sum e e' = EulerStructure.sum (h +ᵥ e) (h' +ᵥ e') := by
  obtain ⟨ξ, rfl⟩ := e.exists_mk_eq
  obtain ⟨η, rfl⟩ := e'.exists_mk_eq
  obtain ⟨ξ₁, hξ₁⟩ := (h +ᵥ EulerStructure.mk ξ).exists_mk_eq
  obtain ⟨η₁, hη₁⟩ := (h' +ᵥ EulerStructure.mk η).exists_mk_eq
  rw [← hξ₁, ← hη₁, EulerStructure.sum_mk, EulerStructure.sum_mk,
    EulerStructure.vadd_mk_eq_mk_iff]
  exact ((EulerStructure.vadd_mk_eq_mk_iff ξ₁ ξ h).1 hξ₁.symm).sum
    ((EulerStructure.vadd_mk_eq_mk_iff η₁ η h').1 hη₁.symm)

/-- Every Euler structure of a disjoint union is the disjoint union of two Euler structures. -/
theorem EulerStructure.exists_eq_sum (e : EulerStructure (X ⊕ Y)) :
    ∃ (e₁ : EulerStructure X) (e₂ : EulerStructure Y), e = EulerStructure.sum e₁ e₂ := by
  obtain ⟨ζ, rfl⟩ := e.exists_mk_eq
  obtain ⟨ξ, η, rfl⟩ := ζ.exists_eq_sum
  exact ⟨EulerStructure.mk ξ, EulerStructure.mk η, rfl⟩

/-- The disjoint union of two Euler structures determines both. -/
theorem EulerStructure.sum_eq_sum_iff (e₁ e₂ : EulerStructure X) (e₁' e₂' : EulerStructure Y) :
    EulerStructure.sum e₁ e₁' = EulerStructure.sum e₂ e₂' ↔ e₁ = e₂ ∧ e₁' = e₂' := by
  refine ⟨fun he => ?_, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
  obtain ⟨ξ₁, rfl⟩ := e₁.exists_mk_eq
  obtain ⟨ξ₂, rfl⟩ := e₂.exists_mk_eq
  obtain ⟨η₁, rfl⟩ := e₁'.exists_mk_eq
  obtain ⟨η₂, rfl⟩ := e₂'.exists_mk_eq
  rw [EulerStructure.sum_mk, EulerStructure.sum_mk, EulerStructure.mk_eq_mk_iff] at he
  obtain ⟨h, hq⟩ := ξ₁.exists_isQuotient ξ₂
  obtain ⟨h', hq'⟩ := η₁.exists_isQuotient η₂
  obtain ⟨h0, h0'⟩ := eq_zero_of_homologyMap_inl_add_homologyMap_inr_eq_zero
    ((hq.sum hq').unique he)
  subst h0 h0'
  exact ⟨(EulerStructure.mk_eq_mk_iff ξ₁ ξ₂).2 hq, (EulerStructure.mk_eq_mk_iff η₁ η₂).2 hq'⟩

/-- **Euler structures of a disjoint union**: `Eul(X ⊕ Y) = Eul(X) × Eul(Y)`.  The disjoint
union of Euler structures is a bijection from the pairs of an Euler structure of `X` and an
Euler structure of `Y` onto the Euler structures of `X ⊕ Y`. -/
theorem EulerStructure.sum_bijective :
    Function.Bijective fun p : EulerStructure X × EulerStructure Y =>
      EulerStructure.sum p.1 p.2 := by
  refine ⟨fun p p' hpp' => ?_, fun e => ?_⟩
  · obtain ⟨h1, h2⟩ := (EulerStructure.sum_eq_sum_iff p.1 p'.1 p.2 p'.2).1 hpp'
    exact Prod.ext h1 h2
  · obtain ⟨e₁, e₂, rfl⟩ := e.exists_eq_sum
    exact ⟨(e₁, e₂), rfl⟩

/-- A disjoint union of two finite CW complexes has an Euler structure exactly when both of
them have one. -/
theorem nonempty_eulerStructure_sum_iff :
    Nonempty (EulerStructure (X ⊕ Y)) ↔
      Nonempty (EulerStructure X) ∧ Nonempty (EulerStructure Y) := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨e₁, e₂, -⟩ := e.exists_eq_sum
    exact ⟨⟨e₁⟩, ⟨e₂⟩⟩
  · rintro ⟨⟨e₁⟩, ⟨e₂⟩⟩
    exact ⟨EulerStructure.sum e₁ e₂⟩

/-- The Euler characteristic of a disjoint union, counted on the cells, is the sum of those of
the two pieces. -/
theorem signedCellSum_one_sum :
    signedCellSum (fun _ : Σ n, cell (Set.univ : Set (X ⊕ Y)) n => (1 : ℤ)) =
      signedCellSum (fun _ : Σ n, cell (Set.univ : Set X) n => (1 : ℤ)) +
        signedCellSum (fun _ : Σ n, cell (Set.univ : Set Y) n => (1 : ℤ)) :=
  signedCellSum_sum _

/-- **A non-example.** If the alternating number of the cells of `X` does not vanish, then the
disjoint union `X ⊕ Y` has no Euler structure, whatever `Y` is: also when the alternating
number of all cells of `X ⊕ Y` vanishes. -/
theorem isEmpty_eulerStructure_sum_left
    (hX : signedCellSum (fun _ : Σ n, cell (Set.univ : Set X) n => (1 : ℤ)) ≠ 0) :
    IsEmpty (EulerStructure (X ⊕ Y)) := by
  refine ⟨fun e => hX ?_⟩
  obtain ⟨e₁, -, -⟩ := e.exists_eq_sum
  obtain ⟨ξ, -⟩ := e₁.exists_mk_eq
  exact ξ.signedCellSum_one

/-- **A non-example.** If the alternating number of the cells of `Y` does not vanish, then the
disjoint union `X ⊕ Y` has no Euler structure, whatever `X` is. -/
theorem isEmpty_eulerStructure_sum_right
    (hY : signedCellSum (fun _ : Σ n, cell (Set.univ : Set Y) n => (1 : ℤ)) ≠ 0) :
    IsEmpty (EulerStructure (X ⊕ Y)) := by
  refine ⟨fun e => hY ?_⟩
  obtain ⟨-, e₂, -⟩ := e.exists_eq_sum
  obtain ⟨η, -⟩ := e₂.exists_mk_eq
  exact η.signedCellSum_one

end Structures

end Topology.CWComplex
