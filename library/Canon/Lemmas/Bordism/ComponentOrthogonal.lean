/-
A Lagrangian subgroup of the first cohomology of a closed oriented surface is its own orthogonal.
-/
import Canon.Lemmas.Bordism.ComponentCup
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.SingularCohomology.ComponentCut

/-!
# A Lagrangian subgroup is its own orthogonal

A subgroup `L` of the first integral cohomology of a closed oriented surface which is Lagrangian
component by component contains every class whose cup product pairing with all classes of `L`
vanishes.  A closed surface has finitely many connected components, so a class is the sum of its
parts in the summands of the components; the part of the class in one summand is orthogonal to
the part of `L` there, because classes of different components pair to zero, and it belongs to
`L` because the part of `L` in the summand is maximal isotropic.

Together with the isotropy of `L` this makes `L` equal to its orthogonal, which is the property
carried over to the real vector space `ℝ ⊗ H¹(S; ℤ)`, where it makes `ℝ ⊗ L` a Lagrangian
subspace.

## Main results

* `BordismB.ClosedOrientedManifold.finite_connectedComponents`: a closed manifold has finitely
  many connected components.
* `BordismB.ClosedOrientedManifold.exists_sum_eq_of_componentClasses`: a class of degree one is
  a sum of classes of the summands of the components.
* `BordismB.ClosedOrientedManifold.IsCupLagrangian.mem_of_forall_apply_eq_zero`: a class
  orthogonal to a Lagrangian subgroup belongs to it.
-/

open AlgebraicTopology

namespace BordismB.ClosedOrientedManifold

/-- A closed manifold has finitely many connected components: it is compact and its components
are open. -/
theorem finite_connectedComponents {m : ℕ} (M : ClosedOrientedManifold m) :
    Finite (ConnectedComponents M.carrier) := by
  have : LocallyConnectedSpace M.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin m)) M.carrier
  have : DiscreteTopology (ConnectedComponents M.carrier) := inferInstance
  exact finite_of_compact_of_discrete

/-- **A class is the sum of its parts in the summands of the components.**  For a family `q` of
points, one in each connected component of the closed oriented surface `S`, every class of the
first integral cohomology of `S` is the sum over the components `c` of classes which vanish off
the component of `q c`. -/
theorem exists_sum_eq_of_componentClasses (S : ClosedOrientedManifold 2)
    [Fintype (ConnectedComponents S.carrier)] (q : ConnectedComponents S.carrier → S.carrier)
    (hq : ∀ c, (q c : ConnectedComponents S.carrier) = c)
    (a : singularCohomologyB ℤ S.carrier ℤ 1) :
    ∃ b : ConnectedComponents S.carrier → singularCohomologyB ℤ S.carrier ℤ 1,
      (∀ c, b c ∈ S.componentClasses (q c)) ∧ ∑ c, b c = a := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  let ψ : ConnectedComponents S.carrier → singularCocyclesB ℤ S.carrier ℤ 1 := fun c =>
    ⟨componentCut (q c) 1 φ.1, componentCut_mem_singularCocycles ℤ (q c) φ.2⟩
  refine ⟨fun c => Submodule.Quotient.mk (ψ c), fun c => ?_, ?_⟩
  · change singularCohomologyB.map ℤ ℤ 1
      ((ContinuousMap.id S.carrier).restrict (connectedComponent (q c))ᶜ)
        (Submodule.Quotient.mk (ψ c)) = 0
    rw [singularCohomologyB.map_mk, singularCohomologyB.mk_eq_zero_iff]
    change singularCochainMap ℤ ℤ 1 _ (componentCut (q c) 1 φ.1) ∈ _
    rw [singularCochainMap_restrict_componentCut]
    exact Submodule.zero_mem _
  · have hsum : ∑ c, ψ c = φ := by
      refine Subtype.ext ?_
      rw [AddSubmonoidClass.coe_finsetSum]
      exact sum_componentCut q hq 1 φ.1
    change ∑ c, Submodule.mkQ _ (ψ c) = Submodule.mkQ _ φ
    rw [← map_sum, hsum]

/-- **A class orthogonal to a Lagrangian subgroup belongs to it.**  Let `L` be a Lagrangian
subgroup of the first integral cohomology of the closed oriented surface `S` and `β` the cup
product pairing of `S`.  If `β a l = 0` for every `l` in `L`, then `a` is in `L`. -/
theorem IsCupLagrangian.mem_of_forall_apply_eq_zero {S : ClosedOrientedManifold 2}
    {L : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)} (hL : S.IsCupLagrangian L)
    {β : LinearMap.BilinForm ℤ (singularCohomologyB ℤ S.carrier ℤ 1)}
    (hβ : S.IsCupPairing (p := 1) (q := 1) ℤ β) {a : singularCohomologyB ℤ S.carrier ℤ 1}
    (ha : ∀ l ∈ L, β a l = 0) : a ∈ L := by
  classical
  obtain ⟨β', hβ', -, hlag⟩ := hL
  obtain rfl : β' = β := IsCupPairing.eq (k := 1) hβ' hβ
  have hskew : ∀ x y, β' x y = -β' y x :=
    IsCupPairing.apply_eq_neg_apply (S := S) hβ'
  have halt : β'.IsAlt := IsCupPairing.isAlt (S := S) hβ'
  have := S.finite_connectedComponents
  have := Fintype.ofFinite (ConnectedComponents S.carrier)
  obtain ⟨b, hb, rfl⟩ := S.exists_sum_eq_of_componentClasses Quotient.out Quotient.out_eq a
  refine Submodule.sum_mem _ fun c _ => ?_
  -- the part `b c` is orthogonal to the part of `L` in the summand of `c`
  have horth : ∀ l ∈ L, l ∈ S.componentClasses (Quotient.out c) → β' (b c) l = 0 := by
    intro l hl hlc
    have h0 := ha l hl
    rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single c] at h0
    · exact h0
    · intro c' _ hc'
      refine hβ'.apply_eq_zero_of_connectedComponent_ne (fun h => hc' ?_)
        (LinearMap.mem_ker.1 (hb c')) (LinearMap.mem_ker.1 hlc)
      exact (Quotient.out_eq c').symm.trans
        ((ConnectedComponents.coe_eq_coe.2 h).trans (Quotient.out_eq c))
    · intro h
      exact (h (Finset.mem_univ _)).elim
  -- adjoining it to this part keeps the pairing zero, so it lies in the part by maximality
  let H := S.componentClasses (Quotient.out c)
  let x : H := ⟨b c, hb c⟩
  have hx : x ∈ L.comap H.subtype ⊔ Submodule.span ℤ {x} :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
  refine (hlag (Quotient.out c)).2 (L.comap H.subtype ⊔ Submodule.span ℤ {x}) le_sup_left ?_ hx
  intro u hu v hv
  obtain ⟨l₁, hl₁, y₁, hy₁, rfl⟩ := Submodule.mem_sup.1 hu
  obtain ⟨l₂, hl₂, y₂, hy₂, rfl⟩ := Submodule.mem_sup.1 hv
  obtain ⟨r₁, rfl⟩ := Submodule.mem_span_singleton.1 hy₁
  obtain ⟨r₂, rfl⟩ := Submodule.mem_span_singleton.1 hy₂
  have h11 : β' l₁ l₂ = 0 := (hlag (Quotient.out c)).1 l₁ hl₁ l₂ hl₂
  have h12 : β' x l₂ = 0 := horth l₂ hl₂ l₂.2
  have h21 : β' l₁ x = 0 := by rw [hskew, horth l₁ hl₁ l₁.2, neg_zero]
  have h22 : β' x x = 0 := halt (b c)
  change β' (H.subtype (l₁ + r₁ • x)) (H.subtype (l₂ + r₂ • x)) = 0
  rw [Submodule.subtype_apply, Submodule.subtype_apply, Submodule.coe_add, Submodule.coe_add,
    Submodule.coe_smul, Submodule.coe_smul, map_add, map_add, LinearMap.add_apply,
    LinearMap.add_apply, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
    map_smul, h11, h12, h21, h22, smul_zero, smul_zero, smul_zero, add_zero, add_zero]

end BordismB.ClosedOrientedManifold
