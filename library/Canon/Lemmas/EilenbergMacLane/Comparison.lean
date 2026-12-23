/-
The cohomology of an aspherical space is the cohomology of its fundamental group.
-/
import Canon.AlgebraicTopology.CohomologyRing
import Canon.GroupCohomology.TrivialCup
import Canon.Lemmas.EilenbergMacLane.Cochain

/-!
# The cohomology of an aspherical space

Let `τ` be a path transport on a path-connected space `X` with values in `G` that separates the
homotopy classes of paths and takes every value on the loops at a point, and let the homotopy
groups of `X` in degrees at least `2` be trivial.  Then pulling inhomogeneous cochains back along
`τ` induces an isomorphism of `H^*(G, k)` with `H^*(X; k)` that carries the products to the cup
products and the unit to the unit.

## Main results

* `EilenbergMacLane.exists_cohomology_equiv`: the isomorphism.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology groupCohomology

universe u

namespace EilenbergMacLane

variable {X : Type u} [TopologicalSpace X] {G : Type u} [Group G]
  {k : Type u} [CommRing k]

/-- The product of two classes of the group is the class of the product of their cocycles. -/
theorem trivialCup_π_cocycles {p q : ℕ} (z : cocycles (Rep.trivial k G k) p)
    (w : cocycles (Rep.trivial k G k) q) :
    trivialCup p q (π _ p z) (π _ q w) = π _ (p + q) (cocycleMul z w) := by
  have h : ∀ (n : ℕ) (y : cocycles (Rep.trivial k G k) n),
      ((π (Rep.trivial k G k) n).hom.quotKerEquivOfSurjective fun x =>
        groupCohomology_induction_on x fun y => ⟨y, rfl⟩).symm (π _ n y) =
          Submodule.Quotient.mk y :=
    fun n y => (LinearEquiv.symm_apply_eq _).2 rfl
  simp only [trivialCup, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, h]
  rfl

/-- The class of the constant cocycle is a right unit for the product. -/
theorem trivialCup_π_const {p : ℕ} (a : groupCohomology (Rep.trivial k G k) p) :
    trivialCup p 0 a (π _ 0 (cocyclesMk (A := Rep.trivial k G k) (fun _ => (1 : k))
      (TrivialCup.d_const k G 1))) = a := by
  induction a using groupCohomology_induction_on with
  | h z =>
    rw [trivialCup_π_cocycles]
    congr 1
    refine (ModuleCat.mono_iff_injective (iCocycles _ p)).1 inferInstance ?_
    change iCocycles (Rep.trivial k G k) (p + 0) (cocycleMul z _) = _
    rw [iCocycles_cocycleMul, iCocycles_mk]
    exact funext fun x => mul_one _

/-- The pull-back of a cocycle of the group, as a singular cocycle. -/
noncomputable def cocyclePullback (τ : PathTransport X G) (n : ℕ) :
    cocycles (Rep.trivial k G k) n →ₗ[k] singularCocyclesB k X k n :=
  LinearMap.codRestrict _ ((pullback τ k n).comp (iCocycles (Rep.trivial k G k) n).hom) fun z => by
    rw [mem_singularCocycles_iff]
    refine (singularCoboundary_pullback _).trans ?_
    exact (congrArg (pullback τ k (n + 1)) (TrivialCup.d_iCocycles z)).trans (map_zero _)

/-- The class of the pull-back of a cocycle of the group. -/
noncomputable def classPullback (τ : PathTransport X G) (n : ℕ) :
    cocycles (Rep.trivial k G k) n →ₗ[k] singularCohomologyB k X k n :=
  ((singularCoboundariesB k X k n).submoduleOf (singularCocyclesB k X k n)).mkQ.comp
    (cocyclePullback τ n)

/-- The pull-back takes the product of two cocycles to the cup product of their classes. -/
theorem classPullback_cocycleMul (τ : PathTransport X G) {p q : ℕ}
    (z : cocycles (Rep.trivial k G k) p) (w : cocycles (Rep.trivial k G k) q) :
    classPullback τ (p + q) (cocycleMul z w) =
      cupProductB (LinearMap.mul k k) (classPullback τ p z) (classPullback τ q w) := by
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change pullback τ k (p + q) (iCocycles _ (p + q) (cocycleMul z w)) = _
  rw [iCocycles_cocycleMul]
  exact pullback_mulAt _ _

/-- The pull-back takes the constant cocycle to the unit. -/
theorem classPullback_one (τ : PathTransport X G) :
    classPullback τ 0 (cocyclesMk (A := Rep.trivial k G k) (fun _ => (1 : k))
        (TrivialCup.d_const k G 1)) =
      GradedMonoid.GOne.one (A := fun n => singularCohomologyB k X k n) := by
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change pullback τ k 0 (iCocycles (Rep.trivial k G k) 0 _) = fun _ => (1 : k)
  rw [iCocycles_mk]
  rfl

section

variable {τ : PathTransport X G}
  {R : ∀ n, (Fin (n + 1) → G) → C(stdSimplex ℝ (Fin (n + 1)), X)}
  {H : ∀ n, C(stdSimplex ℝ (Fin (n + 1)), X) → C(stdSimplex ℝ (Fin (n + 1)) × unitInterval, X)}
  (hR : ∀ n, IsRealization τ n (R n))
  (hface : ∀ n v i, (R (n + 1) v).comp (stdSimplex.faceInclusion i) = R n (v ∘ i.succAbove))
  (hH : ∀ n, IsHomotopy τ n (R n) (H n))
  (hHface : ∀ n g i y s,
    H (n + 1) g (stdSimplex.faceInclusion i y, s) =
      H n (g.comp (stdSimplex.faceInclusion i)) (y, s))

include hR hface hH hHface in
/-- Every class of the space is pulled back from the group. -/
theorem classPullback_surjective (n : ℕ) :
    Function.Surjective (classPullback (k := k) τ n) := by
  intro c
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
  have hφ : singularCoboundary k X k n φ.1 = 0 := LinearMap.mem_ker.1 φ.2
  have hd : inhomogeneousCochains.d (Rep.trivial k G k) n (restrict k R n φ.1) = 0 := by
    refine (d_restrict hR hface φ.1).trans ?_
    rw [hφ]
    exact map_zero _
  refine ⟨cocyclesMk (A := Rep.trivial k G k) (restrict k R n φ.1) hd,
    singularCohomologyB.mk_eq_mk_iff.2 ?_⟩
  change pullback τ k n (iCocycles (Rep.trivial k G k) n _) - φ.1 ∈ _
  rw [iCocycles_mk]
  cases n with
  | zero =>
    rw [← homotopyOperator_coboundary_zero hH φ.1, hφ, map_zero]
    exact Submodule.zero_mem _
  | succ m =>
    refine mem_singularCoboundaries_succ_iff.2 ⟨homotopyOperator k H m φ.1, ?_⟩
    rw [← coboundary_homotopyOperator_add hH hHface φ.1, hφ, map_zero, add_zero]

include hR hface in
/-- A class of the group is zero exactly when its pull-back is. -/
theorem classPullback_eq_zero_iff (n : ℕ) (z : cocycles (Rep.trivial k G k) n) :
    classPullback τ n z = 0 ↔ π (Rep.trivial k G k) n z = 0 := by
  refine singularCohomologyB.mk_eq_zero_iff.trans ?_
  change pullback τ k n (iCocycles _ n z) ∈ _ ↔ _
  cases n with
  | zero =>
    constructor
    · intro h
      have hz : (iCocycles (Rep.trivial k G k) 0 z : (Fin 0 → G) → k) = 0 := by
        rw [← restrict_pullback hR (iCocycles (Rep.trivial k G k) 0 z),
          mem_singularCoboundaries_zero_iff.1 h]
        exact map_zero _
      rw [show z = 0 from (ModuleCat.mono_iff_injective (iCocycles _ 0)).1 inferInstance
        (hz.trans (map_zero (iCocycles (Rep.trivial k G k) 0).hom).symm)]
      exact map_zero _
    · intro h
      obtain ⟨g, rfl⟩ := (TrivialCup.π_eq_zero_iff z).1 h
      rw [iCocycles_toCocycles, (inhomogeneousCochains _).shape _ _ (by simp)]
      exact Submodule.zero_mem _
  | succ m =>
    rw [TrivialCup.π_eq_zero_iff, CochainComplex.prev_nat_succ]
    constructor
    · intro h
      obtain ⟨η, hη⟩ := mem_singularCoboundaries_succ_iff.1 h
      refine ⟨restrict k R m η, (ModuleCat.mono_iff_injective (iCocycles _ (m + 1))).1
        inferInstance ?_⟩
      rw [iCocycles_toCocycles, inhomogeneousCochains.d_def]
      refine (d_restrict hR hface η).trans ?_
      rw [hη]
      exact restrict_pullback hR _
    · rintro ⟨g, rfl⟩
      rw [iCocycles_toCocycles, inhomogeneousCochains.d_def]
      exact mem_singularCoboundaries_succ_iff.2 ⟨pullback τ k m g, singularCoboundary_pullback g⟩

end

/-- **The cohomology of an aspherical space.**  If `τ` separates the homotopy classes of paths
and takes every value on the loops at `x₀`, and the higher homotopy groups of the path-connected
space `X` vanish, then `H^*(X; k)` is `H^*(G, k)`, with its products and unit. -/
theorem exists_cohomology_equiv [PathConnectedSpace X] (τ : PathTransport X G)
    (hinj : ∀ ⦃x y : X⦄ (γ γ' : Path x y), τ.toFun γ = τ.toFun γ' → γ.Homotopic γ')
    {x₀ : X} (hsurj : ∀ g : G, ∃ γ : Path x₀ x₀, τ.toFun γ = g)
    (hπ : ∀ (x : X) (n : ℕ), 2 ≤ n → Subsingleton (HomotopyGroup (Fin n) X x)) :
    ∃ e : ∀ n : ℕ, singularCohomologyB k X k n ≃ₗ[k] groupCohomology (Rep.trivial k G k) n,
      (∀ (p q : ℕ) (x : singularCohomologyB k X k p) (y : singularCohomologyB k X k q),
        e (p + q) (cupProductB (LinearMap.mul k k) x y) =
          trivialCup p q (e p x) (e q y)) ∧
      ∀ (p : ℕ) (a : groupCohomology (Rep.trivial k G k) p),
        trivialCup p 0 a (e 0 GradedMonoid.GOne.one) = a := by
  obtain ⟨R, hR0, hR, hface⟩ := exists_realization hinj hsurj hπ
  obtain ⟨H, hH, hHface⟩ := exists_homotopy hinj hsurj hπ hR0 hR hface
  have hsL := classPullback_surjective (k := k) hR hface hH hHface
  have hsπ : ∀ n, Function.Surjective (π (Rep.trivial k G k) n).hom := fun n x =>
    groupCohomology_induction_on x fun y => ⟨y, rfl⟩
  have hker : ∀ n, LinearMap.ker (classPullback (k := k) τ n) =
      LinearMap.ker (π (Rep.trivial k G k) n).hom := fun n =>
    Submodule.ext fun z => classPullback_eq_zero_iff hR hface n z
  let e : ∀ n : ℕ, singularCohomologyB k X k n ≃ₗ[k] groupCohomology (Rep.trivial k G k) n :=
    fun n => (LinearMap.quotKerEquivOfSurjective _ (hsL n)).symm.trans
      ((Submodule.quotEquivOfEq _ _ (hker n)).trans
        (LinearMap.quotKerEquivOfSurjective _ (hsπ n)))
  have he : ∀ n z, e n (classPullback τ n z) = π (Rep.trivial k G k) n z := fun n z => by
    have h : (LinearMap.quotKerEquivOfSurjective _ (hsL n)).symm (classPullback τ n z) =
        Submodule.Quotient.mk z := (LinearEquiv.symm_apply_eq _).2 rfl
    simp only [e, LinearEquiv.trans_apply, h]
    rfl
  refine ⟨e, fun p q x y => ?_, fun p a => ?_⟩
  · obtain ⟨z, rfl⟩ := hsL p x
    obtain ⟨w, rfl⟩ := hsL q y
    rw [← classPullback_cocycleMul, he, he, he]
    exact (trivialCup_π_cocycles z w).symm
  · rw [← classPullback_one τ, he]
    exact trivialCup_π_const a

end EilenbergMacLane
