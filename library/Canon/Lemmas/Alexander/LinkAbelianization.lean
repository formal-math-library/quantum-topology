/-
The abelianised group of a link in the 3-sphere is free abelian on the meridians; every link in
the 3-sphere has a multivariable Alexander polynomial.
-/
import Canon.Lemmas.Alexander.Multivariable
import Canon.Lemmas.Knot.ComplementInclusion
import Canon.Lemmas.Knot.TubeChange
import Canon.Lemmas.Knot.TubeLoops
import Canon.Lemmas.Knot.TubeTwist
import Canon.Lemmas.LaurentPolynomial.Units
import Canon.Lemmas.SingularHomology.KnotComplement

/-!
# The abelianised group of a link in the 3-sphere

Let `L` be a link of `n` components in the 3-sphere.  The Mayer-Vietoris computation of
`Canon.Lemmas.SingularHomology.KnotComplement` shows that the complement of `L` is path-connected
and that the abelianisation of its fundamental group is free abelian of rank `n`.  The tubes of
`Canon.Lemmas.Knot` give, for each component, a homomorphism from the group of that component to
the integers that sends its meridian to `1`; composed with the inclusions of the complement of `L`
into the complements of its components, they assemble to a homomorphism `ψ` from the group of `L`
to `ℤⁿ` that sends a meridian of the `i`-th component to the `i`-th basis vector, since a meridian
bounds a disc that misses the other components.  Hence `ψ` is surjective, and a surjective
endomorphism of `ℤⁿ` being injective, its kernel is the commutator subgroup.  Meridians coming from
other tubes are conjugate to these, so they have the same images.

The ring `ℤ[ℤⁿ]` of Laurent polynomials in `n` variables is a unique factorisation domain, by
induction on the number of variables, so that every module over it has an order.

## Main results

* `Knot.Link.pathConnectedSpace_complement_sphere`: the complement of a link in the 3-sphere is
  path-connected.
* `Knot.Link.nonempty_abelianization_addEquiv_sphere`: the abelianised group of a link of `n`
  components in the 3-sphere is `ℤⁿ`.
* `Knot.Link.exists_monoidHom_meridian`: the group of a link in the 3-sphere has a surjective
  homomorphism onto `ℤⁿ` with kernel the commutator subgroup that sends every meridian of the
  `i`-th component to the `i`-th basis vector.
* `Knot.Link.toAdd_apply_eq_zero_of_map_complementInclusion_eq_one`: the `j`-th coordinate of
  such a homomorphism vanishes on the elements that are trivial in the group of the `j`-th
  component.
* `AddMonoidAlgebra.uniqueFactorizationMonoid_int_pi`, `AddMonoidAlgebra.isGCDMonoid_int_pi`:
  the ring `ℤ[ℤⁿ]` is a unique factorisation domain and has greatest common divisors.
* `Knot.Link.exists_isMultivariableAlexanderPolynomial`: every link in the 3-sphere has a
  multivariable Alexander polynomial.
* `Knot.Link.IsMultivariableAlexanderPolynomial.associated_sphere`: two multivariable Alexander
  polynomials of a link in the 3-sphere differ by a unit.
-/

open scoped Manifold
open Metric Set unitInterval FundamentalGroup

/-- A surjective homomorphism from a group whose abelianisation is free abelian of rank `n` onto
the free abelian group of rank `n` has the commutator subgroup as its kernel: a surjective
endomorphism of a finitely generated abelian group is injective. -/
theorem Abelianization.ker_eq_commutator_of_surjective {G : Type*} [Group G] {n : ℕ}
    (e : Additive (Abelianization G) ≃+ (Fin n → ℤ)) (ψ : G →* Multiplicative (Fin n → ℤ))
    (hψ : Function.Surjective ψ) : ψ.ker = commutator G := by
  have hb : Function.Surjective (Abelianization.lift ψ) := fun v => by
    obtain ⟨g, rfl⟩ := hψ v
    exact ⟨Abelianization.of g, Abelianization.lift_apply_of _ _⟩
  let f : (Fin n → ℤ) →+ (Fin n → ℤ) :=
    (MonoidHom.toAdditiveLeft (Abelianization.lift ψ)).comp e.symm.toAddMonoidHom
  have hfe : ∀ a : Abelianization G,
      f (e (Additive.ofMul a)) = Multiplicative.toAdd (Abelianization.lift ψ a) := by
    intro a
    simp only [f, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
    rfl
  have hf : Function.Surjective f.toIntLinearMap := by
    intro v
    obtain ⟨a, ha⟩ := hb (Multiplicative.ofAdd v)
    refine ⟨e (Additive.ofMul a), ?_⟩
    rw [AddMonoidHom.coe_toIntLinearMap, hfe, ha]
    rfl
  have hinj := OrzechProperty.injective_of_surjective_endomorphism f.toIntLinearMap hf
  have hbi : Function.Injective (Abelianization.lift ψ) := by
    intro a b hab
    have h1 : f.toIntLinearMap (e (Additive.ofMul a)) =
        f.toIntLinearMap (e (Additive.ofMul b)) := by
      rw [AddMonoidHom.coe_toIntLinearMap, hfe, hfe, hab]
    exact Additive.ofMul.injective (e.injective (hinj h1))
  ext g
  rw [MonoidHom.mem_ker, ← Abelianization.ker_of, MonoidHom.mem_ker]
  constructor
  · intro h
    apply hbi
    rw [Abelianization.lift_apply_of, h, map_one]
  · intro h
    rw [← Abelianization.lift_apply_of ψ g, h, map_one]

namespace AddMonoidAlgebra

/-- The splitting of `ℤⁿ⁺¹` into its first coordinate and the remaining `n` coordinates. -/
def finSuccAddEquiv (n : ℕ) : (Fin (n + 1) → ℤ) ≃+ ℤ × (Fin n → ℤ) where
  toFun v := (v 0, fun i => v i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv v := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv p := by simp
  map_add' _ _ := rfl

/-- The ring `ℤ[ℤⁿ]` of integral Laurent polynomials in `n` variables is a unique factorisation
domain: it is the ring of Laurent polynomials in one variable over `ℤ[ℤⁿ⁻¹]`. -/
theorem uniqueFactorizationMonoid_int_pi (n : ℕ) :
    UniqueFactorizationMonoid (AddMonoidAlgebra ℤ (Fin n → ℤ)) := by
  induction n with
  | zero =>
    exact (AddMonoidAlgebra.uniqueRingEquiv (R := ℤ)
      (Fin 0 → ℤ)).symm.toMulEquiv.uniqueFactorizationMonoid inferInstance
  | succ n ih =>
    have h := LaurentPolynomial.uniqueFactorizationMonoid (AddMonoidAlgebra ℤ (Fin n → ℤ))
    exact (((AddMonoidAlgebra.mapDomainRingEquiv ℤ (finSuccAddEquiv n)).trans
      AddMonoidAlgebra.curryRingEquiv).symm.toMulEquiv).uniqueFactorizationMonoid h

/-- Greatest common divisors exist in the ring `ℤ[ℤⁿ]` of integral Laurent polynomials in `n`
variables. -/
theorem isGCDMonoid_int_pi (n : ℕ) : IsGCDMonoid (AddMonoidAlgebra ℤ (Fin n → ℤ)) := by
  have := uniqueFactorizationMonoid_int_pi n
  exact nonempty_normalizedGCDMonoid_iff_isGCDMonoid.1 inferInstance

end AddMonoidAlgebra

namespace Knot

namespace Link

variable {n : ℕ} (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)

/-- The components of a link of the 3-sphere are the images of injective continuous maps from
the circle. -/
theorem exists_circle_maps :
    ∃ γ : Fin n → C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (∀ j, Function.Injective (γ j)) ∧ (∀ j, range (γ j) = range (L j)) ∧
        Pairwise (Function.onFun Disjoint fun j => range (γ j)) := by
  choose γ hγ hr using fun j => (L.periodic j).exists_circle_map (L.contMDiff j).continuous
    (fun s t h => (L.injective h).2)
  refine ⟨γ, hγ, hr, fun i j hij => ?_⟩
  simp only [Function.onFun, hr]
  rw [Set.disjoint_left]
  rintro x ⟨s, rfl⟩ ⟨t, ht⟩
  exact hij (L.injective ht).1.symm

/-- **Link complements are connected.**  The complement of a link in the 3-sphere is
path-connected. -/
theorem isPathConnected_compl_carrier_sphere : IsPathConnected L.carrierᶜ := by
  obtain ⟨γ, hγ, hr, hd⟩ := L.exists_circle_maps
  have h := SingularHomology.isPathConnected_compl_iUnion_range_circle (n := 3)
    (Homeomorph.refl _) le_rfl γ hγ hd
  have hc : (⋃ j, range (γ j)) = L.carrier := by
    simp only [hr]
    rfl
  rwa [hc] at h

/-- **Link complements are connected.**  The complement of a link in the 3-sphere is a
path-connected space. -/
theorem pathConnectedSpace_complement_sphere : PathConnectedSpace L.complement :=
  isPathConnected_iff_pathConnectedSpace.1 L.isPathConnected_compl_carrier_sphere

/-- **The abelianised group of a link.**  The abelianisation of the group of a link of `n`
components in the 3-sphere, at any base point, is free abelian of rank `n`. -/
theorem nonempty_abelianization_addEquiv_sphere (x : L.complement) :
    Nonempty (Additive (Abelianization (FundamentalGroup L.complement x)) ≃+ (Fin n → ℤ)) := by
  obtain ⟨γ, hγ, hr, hd⟩ := L.exists_circle_maps
  have key := fun y =>
    SingularHomology.nonempty_abelianization_fundamentalGroup_compl_iUnion_range_circle_addEquiv
      (Homeomorph.refl _) γ hγ hd y
  have hc : (⋃ j, range (γ j)) = L.carrier := by
    simp only [hr]
    rfl
  rw [hc] at key
  exact key x

variable {L}

/-- For a tube around a link in the 3-sphere and a component `j`, the group of the link at the
base point of the tube on the `j`-th boundary torus has a homomorphism to the integers that
sends the meridian class of the `j`-th component to `1` and the meridian classes of the other
components, carried to this base point along any path, to `0`: the class of a loop in the first
homology of the complement of the `j`-th component.  It is trivial on every element that becomes
trivial in the group of the `j`-th component alone. -/
theorem exists_monoidHom_meridianClass (T : Tube L) (j : Fin n) :
    ∃ χ : FundamentalGroup L.complement (T.basePoint j) →* Multiplicative ℤ,
      χ (T.meridianClass j) = Multiplicative.ofAdd 1 ∧
        (∀ i, i ≠ j → ∀ q : Path (T.basePoint i) (T.basePoint j),
          χ (fundamentalGroupMulEquivOfPath q (T.meridianClass i)) = 1) ∧
        ∀ g, FundamentalGroup.map (L.complementInclusion j) (T.basePoint j) g = 1 → χ g = 1 := by
  have hμ : ∀ s : I, (((T.torusLoop j 1 0).map (L.complementInclusion j).continuous s :
      ↥(range (L j))ᶜ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T j (0, Complex.exp (2 * Real.pi * s * Complex.I)) := by
    intro s
    show T j (((0 : ℤ) : ℝ) * (2 * Real.pi * s),
      Complex.exp (((1 : ℤ) : ℂ) * (2 * Real.pi * s) * Complex.I)) = _
    simp
  obtain ⟨φ, -, -, hφ⟩ := T.exists_monoidHom_ker_eq_commutator_sphere j
    ((T.torusLoop j 1 0).map (L.complementInclusion j).continuous) hμ
  refine ⟨φ.comp (FundamentalGroup.map (L.complementInclusion j) (T.basePoint j)), hφ,
    fun i hij q => ?_, fun g hg => ?_⟩
  · rw [MonoidHom.comp_apply, FundamentalGroup.map_fundamentalGroupMulEquivOfPath,
      map_complementInclusion_meridianClass_of_ne T hij, map_one, map_one]
  · rw [MonoidHom.comp_apply, hg, map_one]

variable (L)

/-- **The abelianisation of the group of a link, on the meridians.**  The group of a link of `n`
components in the 3-sphere, at any base point, has a surjective homomorphism onto `ℤⁿ` whose
kernel is the commutator subgroup and which sends every meridian of the `i`-th component to the
`i`-th basis vector. -/
theorem exists_monoidHom_meridian (x : L.complement) :
    ∃ ψ : FundamentalGroup L.complement x →* Multiplicative (Fin n → ℤ),
      Function.Surjective ψ ∧ ψ.ker = commutator (FundamentalGroup L.complement x) ∧
        ∀ (i : Fin n) (g : FundamentalGroup L.complement x), L.IsMeridian i g →
          ψ g = Multiplicative.ofAdd (Pi.single i 1) := by
  have := L.pathConnectedSpace_complement_sphere
  obtain ⟨T, -, ho, -⟩ :=
    Tube.exists_isZeroFramed_preservesOrientation_sphere L isOpen_univ (Set.subset_univ _)
  choose χ hχ1 hχ2 _ using fun j => exists_monoidHom_meridianClass T j
  let p : ∀ j, Path x (T.basePoint j) := fun j => PathConnectedSpace.somePath x (T.basePoint j)
  let ψ : FundamentalGroup L.complement x →* Multiplicative (Fin n → ℤ) :=
    (MulEquiv.funMultiplicative (Fin n) ℤ).symm.toMonoidHom.comp
      (MonoidHom.pi fun j => (χ j).comp (fundamentalGroupMulEquivOfPath (p j)).toMonoidHom)
  have hψ : ∀ g j, Multiplicative.toAdd (ψ g) j =
      Multiplicative.toAdd (χ j (fundamentalGroupMulEquivOfPath (p j) g)) := fun g j => rfl
  let m : Fin n → FundamentalGroup L.complement x :=
    fun i => fundamentalGroupMulEquivOfPath (p i).symm (T.meridianClass i)
  have hpm : ∀ i, fundamentalGroupMulEquivOfPath (p i) (m i) = T.meridianClass i := by
    intro i
    have h := fundamentalGroupMulEquivOfPath_symm_apply (p i).symm (T.meridianClass i)
    rwa [Path.symm_symm] at h
  have hm : ∀ i, ψ (m i) = Multiplicative.ofAdd (Pi.single i 1) := by
    intro i
    apply Multiplicative.toAdd.injective
    funext j
    rw [hψ]
    by_cases hij : i = j
    · subst hij
      rw [hpm, hχ1]
      simp
    · have h1 : fundamentalGroupMulEquivOfPath (p j) (m i) =
          fundamentalGroupMulEquivOfPath ((p i).symm.trans (p j)) (T.meridianClass i) :=
        (fundamentalGroupMulEquivOfPath_trans _ _ _).symm
      rw [h1, hχ2 j i hij]
      simp [Ne.symm hij]
  have hconj : ∀ g h : FundamentalGroup L.complement x, ψ (h * g * h⁻¹) = ψ g := by
    intro g h
    rw [map_mul, map_mul, map_inv, mul_comm, inv_mul_cancel_left]
  have hmer : ∀ (i : Fin n) (g : FundamentalGroup L.complement x), L.IsMeridian i g →
      ψ g = Multiplicative.ofAdd (Pi.single i 1) := by
    rintro i g ⟨T', ho', γ, rfl⟩
    have hl : ∀ (S : Tube L) (s : I), ((S.torusLoop i 1 0 s : L.complement) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        S i (0, Complex.exp (2 * Real.pi * s * Complex.I)) := by
      intro S s
      show S i (((0 : ℤ) : ℝ) * (2 * Real.pi * s),
        Complex.exp (((1 : ℤ) : ℂ) * (2 * Real.pi * s) * Complex.I)) = _
      simp
    have hl' : ∀ (S : Tube L) (s : I), ((S.torusLoop i 0 1 s : L.complement) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = S i (2 * Real.pi * s, 1) := by
      intro S s
      show S i (((1 : ℤ) : ℝ) * (2 * Real.pi * s),
        Complex.exp (((0 : ℤ) : ℂ) * (2 * Real.pi * s) * Complex.I)) = _
      simp
    obtain ⟨k, δ, hδ, -⟩ := T.exists_path_meridian_parallel T' ho ho' i (T.torusLoop i 1 0)
      (T.torusLoop i 0 1) (T'.torusLoop i 1 0) (T'.torusLoop i 0 1) (hl T) (hl' T) (hl T')
      (hl' T')
    have h5 : T'.meridianClass i =
        fundamentalGroupMulEquivOfPath δ.symm (T.meridianClass i) := by
      have h := fundamentalGroupMulEquivOfPath_symm_apply δ (T'.meridianClass i)
      rw [← h]
      exact congrArg _ hδ
    have h6 : fundamentalGroupMulEquivOfPath γ (T'.meridianClass i) =
        fundamentalGroupMulEquivOfPath ((p i).trans (δ.symm.trans γ)) (m i) := by
      rw [h5, fundamentalGroupMulEquivOfPath_trans, fundamentalGroupMulEquivOfPath_trans, hpm]
    rw [h6, fundamentalGroupMulEquivOfPath_loop, MulAut.conj_apply, hconj, hm]
  have hsurj : Function.Surjective ψ := by
    rw [← MonoidHom.range_eq_top]
    refine eq_top_iff.2 fun v _ => ?_
    have hv : v = ∏ i, (Multiplicative.ofAdd (Pi.single i 1 : Fin n → ℤ)) ^
        (Multiplicative.toAdd v i) := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_prod]
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv]
    exact Subgroup.prod_mem ψ.range fun i _ =>
      Subgroup.zpow_mem ψ.range (MonoidHom.mem_range.2 ⟨m i, hm i⟩) _
  obtain ⟨e⟩ := L.nonempty_abelianization_addEquiv_sphere x
  exact ⟨ψ, hsurj, Abelianization.ker_eq_commutator_of_surjective e ψ hsurj, hmer⟩

/-- **Every link has a multivariable Alexander polynomial.**  Every link in the 3-sphere has a
multivariable Alexander polynomial: its group maps onto `ℤⁿ` with kernel the commutator
subgroup, the meridians of the `i`-th component going to the `i`-th basis vector, and every
module over the ring of Laurent polynomials in `n` variables has an order. -/
theorem exists_isMultivariableAlexanderPolynomial :
    ∃ Δ : AddMonoidAlgebra ℤ (Fin n → ℤ), L.IsMultivariableAlexanderPolynomial Δ := by
  have := L.pathConnectedSpace_complement_sphere
  obtain ⟨x⟩ := (inferInstance : Nonempty L.complement)
  obtain ⟨ψ, hψ, hker, hmer⟩ := L.exists_monoidHom_meridian x
  have := AddMonoidAlgebra.isGCDMonoid_int_pi n
  obtain ⟨Δ, hΔ⟩ := Module.exists_isOrder (R := AddMonoidAlgebra ℤ (Fin n → ℤ))
    (M := Alexander.MultiModule ψ hψ)
  exact ⟨Δ, x, ψ, hψ, hker, hmer, hΔ⟩

variable {L}

/-- **The coordinates of the abelianisation are the linking numbers with the components.**  Let
`ψ` be a homomorphism from the group of a link in the 3-sphere to `ℤⁿ` whose kernel is the
commutator subgroup and which sends every meridian of the `i`-th component to the `i`-th basis
vector.  The `j`-th coordinate of `ψ` vanishes on every element that becomes trivial in the group
of the `j`-th component alone. -/
theorem toAdd_apply_eq_zero_of_map_complementInclusion_eq_one {x : L.complement}
    (ψ : FundamentalGroup L.complement x →* Multiplicative (Fin n → ℤ))
    (hker : ψ.ker = commutator (FundamentalGroup L.complement x))
    (hmer : ∀ (i : Fin n) (g : FundamentalGroup L.complement x), L.IsMeridian i g →
      ψ g = Multiplicative.ofAdd (Pi.single i 1))
    {j : Fin n} {g : FundamentalGroup L.complement x}
    (hg : FundamentalGroup.map (L.complementInclusion j) x g = 1) :
    Multiplicative.toAdd (ψ g) j = 0 := by
  have := L.pathConnectedSpace_complement_sphere
  obtain ⟨T, -, ho, -⟩ :=
    Tube.exists_isZeroFramed_preservesOrientation_sphere L isOpen_univ (Set.subset_univ _)
  obtain ⟨χ, hχ1, hχ2, hχ3⟩ := exists_monoidHom_meridianClass T j
  let p : Path x (T.basePoint j) := PathConnectedSpace.somePath x (T.basePoint j)
  let q : ∀ i, Path (T.basePoint i) x := fun i => PathConnectedSpace.somePath (T.basePoint i) x
  let m : Fin n → FundamentalGroup L.complement x :=
    fun i => fundamentalGroupMulEquivOfPath (q i) (T.meridianClass i)
  have hT : ∀ i, L.IsMeridian i (T.meridianClass i) := fun i =>
    ⟨T, ho, Path.refl _, fundamentalGroupMulEquivOfPath_refl _⟩
  have hm : ∀ i, ψ (m i) = Multiplicative.ofAdd (Pi.single i 1) := fun i =>
    hmer i _ ((hT i).map_path _)
  let χ' : FundamentalGroup L.complement x →* Multiplicative ℤ :=
    χ.comp (fundamentalGroupMulEquivOfPath p).toMonoidHom
  have hχ'm : ∀ i, χ' (m i) = Multiplicative.ofAdd (if i = j then 1 else 0) := by
    intro i
    show χ (fundamentalGroupMulEquivOfPath p
      (fundamentalGroupMulEquivOfPath (q i) (T.meridianClass i))) = _
    rw [← fundamentalGroupMulEquivOfPath_trans]
    by_cases hij : i = j
    · subst hij
      rw [fundamentalGroupMulEquivOfPath_loop, MulAut.conj_apply, map_mul, map_mul, map_inv,
        mul_comm, inv_mul_cancel_left, hχ1, if_pos rfl]
    · rw [hχ2 i hij, if_neg hij]
      rfl
  have hg' : χ' g = 1 := by
    refine hχ3 (fundamentalGroupMulEquivOfPath p g) ?_
    rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath, hg, map_one]
  set c : Fin n → ℤ := Multiplicative.toAdd (ψ g) with hc
  set s : FundamentalGroup L.complement x := (List.ofFn fun i => m i ^ c i).prod with hs
  have hψs : ψ s = Multiplicative.ofAdd c := by
    rw [hs, map_list_prod, List.map_ofFn, List.prod_ofFn]
    apply Multiplicative.toAdd.injective
    rw [toAdd_prod, toAdd_ofAdd]
    ext k
    simp only [Function.comp_apply, map_zpow, hm, toAdd_zpow, toAdd_ofAdd, Finset.sum_apply,
      Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hχs : χ' s = Multiplicative.ofAdd (c j) := by
    rw [hs, map_list_prod, List.map_ofFn, List.prod_ofFn]
    apply Multiplicative.toAdd.injective
    rw [toAdd_prod, toAdd_ofAdd]
    simp only [Function.comp_apply, map_zpow, hχ'm, toAdd_zpow, toAdd_ofAdd, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h1 : g⁻¹ * s ∈ commutator (FundamentalGroup L.complement x) := by
    rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, hψs, hc, ofAdd_toAdd, inv_mul_cancel]
  have h2 : χ' (g⁻¹ * s) = 1 := Abelianization.commutator_subset_ker χ' h1
  rw [map_mul, map_inv, hg', inv_one, one_mul, hχs] at h2
  exact h2

/-- **The multivariable Alexander polynomial is determined up to units.**  Any two multivariable
Alexander polynomials of a link in the 3-sphere are associated. -/
theorem IsMultivariableAlexanderPolynomial.associated_sphere
    {Δ Δ' : AddMonoidAlgebra ℤ (Fin n → ℤ)} (h : L.IsMultivariableAlexanderPolynomial Δ)
    (h' : L.IsMultivariableAlexanderPolynomial Δ') : Associated Δ Δ' :=
  have := L.pathConnectedSpace_complement_sphere
  h.associated h'

end Link

end Knot
