import Canon.AlgebraicGeometry.Spectral.MultiplicativeGroup
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.RingTheory.Finiteness.Finsupp

universe u

open CategoryTheory AlgebraicGeometry EInfinityRingSpace

namespace AlgebraicGeometry.Spectral.MultiplicativeGroupSanity

/-- A discrete space has only constant paths. -/
theorem eq_of_joined_discrete {X : Type*} [TopologicalSpace X] [DiscreteTopology X] {a b : X}
    (h : Joined a b) : a = b := by
  obtain ⟨γ⟩ := h
  exact γ.source.symm.trans
    ((PreconnectedSpace.constant inferInstance γ.continuous (x := 0) (y := 1)).trans γ.target)

/-- `π₀` of a discrete ring `R`, regarded as an `E∞` ring space, is `R` itself. -/
def discretePi0Equiv (P : Operad.EInfinityPair.{u}) (R : Type u) [CommRing R] :
    ZerothHomotopy (ofCommRing P R).carrier ≃ R where
  toFun := ZerothHomotopy.lift (fun x => (show R from x)) fun _ _ h =>
    letI : TopologicalSpace R := ⊥
    have : DiscreteTopology R := ⟨rfl⟩
    eq_of_joined_discrete (X := R) ⟨h⟩
  invFun x := ZerothHomotopy.mk (show (ofCommRing P R).carrier from x)
  left_inv x := by induction x; rfl
  right_inv _ := rfl

/-- The commutative ring `π₀R = R` of a discrete ring `R`. -/
abbrev discretePi0 (P : Operad.EInfinityPair.{u}) (R : Type u) [CommRing R] :
    (ofCommRing P R).Pi0Ring where
  ring := CommRingCat.of R
  equiv := (discretePi0Equiv P R).symm
  map_add x y := congrArg (ZerothHomotopy.mk (X := (ofCommRing P R).carrier))
    ((Fin.sum_univ_two ![x, y]).symm : (x + y : R) = ∑ i, ![x, y] i)
  map_mul x y := congrArg (ZerothHomotopy.mk (X := (ofCommRing P R).carrier))
    ((Fin.prod_univ_two ![x, y]).symm : (x * y : R) = ∏ i, ![x, y] i)

/-- The unit `3 ∈ (ℤ/4)ˣ`. -/
def unitThree : (ZMod 4)ˣ := ⟨3, 3, by decide, by decide⟩

/-- `Gm(𝔽₅) = 𝔽₅ˣ` has four elements (the additive group `Ga(𝔽₅)` has five).
Catalogue: ht-con-strict-multiplicative-group-gm-calg-mod-z-cn. -/
theorem strictMultiplicativeGroup_card_zmod_five :
    Nat.card (Spectral.strictMultiplicativeGroup.obj (CommRingCat.of (ZMod 5))) = 4 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  change Nat.card (ZMod 5)ˣ = 4
  rw [Nat.card_eq_fintype_card, ZMod.card_units]

/-- `Gm(𝔽₂) = 𝔽₂ˣ` is trivial.
Catalogue: ht-con-strict-multiplicative-group-gm-calg-mod-z-cn. -/
theorem strictMultiplicativeGroup_zmod_two_subsingleton :
    Subsingleton (Spectral.strictMultiplicativeGroup.obj (CommRingCat.of (ZMod 2))) := by
  change Subsingleton (ZMod 2)ˣ
  exact Fintype.card_le_one_iff_subsingleton.1
    (by simp only [ZMod.card_units_eq_totient, Nat.totient_two, le_refl])

/-- On every discrete ring, `Ĝm(A) = fib(Gm(A) → Gm(A_red))` is the classical
`{x ∈ Aˣ : x − 1 nilpotent}` (its π₀ shadow).
Catalogue: ht-con-formal-multiplicative-group. -/
theorem formalMultiplicativeGroup_equiv_classical (A : CommRingCat.{u}) :
    Nonempty (Spectral.formalMultiplicativeGroup.obj A ≃ formalMultiplicativeUnits A) := by
  refine ⟨Equiv.subtypeEquiv (p := fun x : Spectral.strictMultiplicativeGroup.obj A => x ∈
      (Spectral.strictMultiplicativeGroup.map
        (CommRingCat.ofHom (Ideal.Quotient.mk (nilradical A)))).hom.ker)
    (q := fun x : Aˣ => x ∈ formalMultiplicativeUnits A) Additive.toMul fun x => ?_⟩
  show Units.map (Ideal.Quotient.mk (nilradical A) : A →* A ⧸ nilradical A)
      (Additive.toMul x) = 1 ↔ IsNilpotent (((Additive.toMul x : Aˣ) : A) - 1)
  simp only [Units.ext_iff, Units.coe_map, Units.val_one, MonoidHom.coe_coe]
  rw [← map_one (Ideal.Quotient.mk (nilradical A)), Ideal.Quotient.eq, mem_nilradical]

/-- `Ĝm(𝔽₃)` is trivial: a reduced ring has no nontrivial formal units.
Catalogue: ht-con-formal-multiplicative-group. -/
theorem formalMultiplicativeGroup_zmod_three_subsingleton :
    Subsingleton (Spectral.formalMultiplicativeGroup.obj (CommRingCat.of (ZMod 3))) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨e⟩ := formalMultiplicativeGroup_equiv_classical (CommRingCat.of (ZMod 3))
  have : Subsingleton (formalMultiplicativeUnits (ZMod 3)) := ⟨fun a b => by
    have ha : ((a : (ZMod 3)ˣ) : ZMod 3) - 1 = 0 := IsNilpotent.eq_zero a.2
    have hb : ((b : (ZMod 3)ˣ) : ZMod 3) - 1 = 0 := IsNilpotent.eq_zero b.2
    rw [sub_eq_zero] at ha hb
    exact Subtype.ext (Units.ext (ha.trans hb.symm))⟩
  exact e.injective.subsingleton

/-- `Ĝm(ℤ/4) ∋ 3` is nontrivial (`3 − 1 = 2` is nilpotent).
Catalogue: ht-con-formal-multiplicative-group. -/
theorem formalMultiplicativeGroup_zmod_four_nontrivial :
    Nontrivial (Spectral.formalMultiplicativeGroup.obj (CommRingCat.of (ZMod 4))) := by
  obtain ⟨e⟩ := formalMultiplicativeGroup_equiv_classical (CommRingCat.of (ZMod 4))
  have hu : unitThree ∈ formalMultiplicativeUnits (ZMod 4) := by
    show IsNilpotent (((unitThree : (ZMod 4)ˣ) : ZMod 4) - 1)
    exact ⟨2, (by decide : ((3 : ZMod 4) - 1) ^ 2 = 0)⟩
  have : Nontrivial (formalMultiplicativeUnits (ZMod 4)) := ⟨⟨1, ⟨unitThree, hu⟩, fun h => by
    have h' : ((1 : (ZMod 4)ˣ) : ZMod 4) = 3 :=
      congrArg (fun z : formalMultiplicativeUnits (ZMod 4) => ((z : (ZMod 4)ˣ) : ZMod 4)) h
    exact absurd h' (by decide : ¬ ((1 : (ZMod 4)ˣ) : ZMod 4) = 3)⟩⟩
  exact e.nontrivial

/-- Over `R = ℤ`, `Ĝm` of the `ℤ`-algebra `𝔽₃` is trivial.
Catalogue: ht-con-formal-multiplicative-group-2. -/
theorem formalMultiplicativeGroupOver_zmod_three_subsingleton (P : Operad.EInfinityPair.{0}) :
    Subsingleton ((EInfinityRingSpace.formalMultiplicativeGroup (discretePi0 P ℤ)).obj
      (CommAlgCat.of ℤ (ZMod 3))) :=
  formalMultiplicativeGroup_zmod_three_subsingleton

/-- Over `R = ℤ`, `Ĝm` of the `ℤ`-algebra `ℤ/4` is nontrivial.
Catalogue: ht-con-formal-multiplicative-group-2. -/
theorem formalMultiplicativeGroupOver_zmod_four_nontrivial (P : Operad.EInfinityPair.{0}) :
    Nontrivial ((EInfinityRingSpace.formalMultiplicativeGroup (discretePi0 P ℤ)).obj
      (CommAlgCat.of ℤ (ZMod 4))) :=
  formalMultiplicativeGroup_zmod_four_nontrivial

/-- In the discrete ring `ℤ/4`, `3` lies in `Ω^∞gl₁(I)` (`3 − 1 = 2` is nilpotent).
Catalogue: ht-con-gl-1-i-for-i-the-fiber-of-a-map-of-e-rings. -/
theorem gl1Fiber_zmod_four_three_mem (P : Operad.EInfinityPair.{0}) :
    (show (ofCommRing P (ZMod 4)).carrier from (3 : ZMod 4)) ∈
      gl1Fiber (discretePi0 P (ZMod 4)) := by
  show IsNilpotent ((3 : ZMod 4) - 1)
  exact ⟨2, (by decide : ((3 : ZMod 4) - 1) ^ 2 = 0)⟩

/-- In `𝔽₃` the unit `2` is not in `Ω^∞gl₁(I)`: the fibre is not all of `GL₁`.
Catalogue: ht-con-gl-1-i-for-i-the-fiber-of-a-map-of-e-rings. -/
theorem gl1Fiber_zmod_three_two_not_mem (P : Operad.EInfinityPair.{0}) :
    (show (ofCommRing P (ZMod 3)).carrier from (2 : ZMod 3)) ∉
      gl1Fiber (discretePi0 P (ZMod 3)) := by
  have hne : ¬ ((2 : ZMod 3) - 1 = 0) := by decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro h
  have h' : IsNilpotent ((2 : ZMod 3) - 1) := h
  exact absurd h'.eq_zero hne

/-- `µ₄(𝔽₅)` has four elements (every unit of `𝔽₅` is a fourth root of unity).
Catalogue: ht-def-group-of-n-th-roots-of-unity. -/
theorem rootsOfUnity_four_zmod_five_card :
    Nat.card ((Spectral.rootsOfUnity 4).obj (CommRingCat.of (ZMod 5))) = 4 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h : ∀ x : Spectral.strictMultiplicativeGroup.obj (CommRingCat.of (ZMod 5)),
      x ∈ (nsmulAddMonoidHom 4 :
        _ →+ Spectral.strictMultiplicativeGroup.obj (CommRingCat.of (ZMod 5))).ker :=
    fun x => ZMod.units_pow_card_sub_one_eq_one 5 (Additive.toMul x)
  exact (Nat.card_congr (Equiv.subtypeUnivEquiv h)).trans strictMultiplicativeGroup_card_zmod_five

/-- `µ₃(𝔽₅)` is trivial (`3` is prime to `|𝔽₅ˣ| = 4`).
Catalogue: ht-def-group-of-n-th-roots-of-unity. -/
theorem rootsOfUnity_three_zmod_five_subsingleton :
    Subsingleton ((Spectral.rootsOfUnity 3).obj (CommRingCat.of (ZMod 5))) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h : ∀ x : Spectral.strictMultiplicativeGroup.obj (CommRingCat.of (ZMod 5)),
      x ∈ (nsmulAddMonoidHom 3 :
        _ →+ Spectral.strictMultiplicativeGroup.obj (CommRingCat.of (ZMod 5))).ker → x = 0 := by
    intro x hx
    have h4 : 4 • x = 0 := ZMod.units_pow_card_sub_one_eq_one 5 (Additive.toMul x)
    have h3 : 3 • x = 0 := hx
    calc x = 4 • x - 3 • x := by abel
      _ = 0 := by rw [h4, h3, sub_zero]
  exact ⟨fun a b => Subtype.ext ((h a.1 a.2).trans (h b.1 b.2).symm)⟩

/-- Degenerate `n = 0`: `µ₀(A) = fib(0 : Gm(A) → Gm(A)) = Gm(A)` on every ring.
Catalogue: ht-def-group-of-n-th-roots-of-unity. -/
theorem rootsOfUnity_zero_equiv (A : CommRingCat.{u}) :
    Nonempty ((Spectral.rootsOfUnity 0).obj A ≃ Spectral.strictMultiplicativeGroup.obj A) :=
  ⟨Equiv.subtypeUnivEquiv fun x => zero_nsmul x⟩

/-- `µ_{2^∞}(𝔽₅)` has four elements (`𝔽₅ˣ` is a `2`-group), unlike `µ₂(𝔽₅)`.
Catalogue: ht-def-multiplicative-p-divisible-group. -/
theorem multiplicativePDivisibleGroup_two_zmod_five_card :
    Nat.card ((Spectral.multiplicativePDivisibleGroup 2).obj (CommRingCat.of (ZMod 5))) = 4 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h : ∀ x : Spectral.strictMultiplicativeGroup.obj (CommRingCat.of (ZMod 5)),
      x ∈ (Submodule.torsion' ℤ (Spectral.strictMultiplicativeGroup.obj (CommRingCat.of (ZMod 5)))
        (Submonoid.powers ((2 : ℕ) : ℤ))).toAddSubgroup := fun x => by
    have h4 : 4 • x = 0 := ZMod.units_pow_card_sub_one_eq_one 5 (Additive.toMul x)
    refine (Submodule.mem_torsion'_iff (R := ℤ) _ x).2
      ⟨⟨4, (Submonoid.mem_powers_iff _ _).2 ⟨2, by norm_num⟩⟩, ?_⟩
    rw [Submonoid.smul_def]
    exact (natCast_zsmul x 4).trans h4
  exact (Nat.card_congr (Equiv.subtypeUnivEquiv h)).trans strictMultiplicativeGroup_card_zmod_five

/-- Degenerate `p = 1`: `Gm[1/1] = Gm`, so `µ_{1^∞} = fib(id) = 0` on every ring.
Catalogue: ht-def-multiplicative-p-divisible-group. -/
theorem multiplicativePDivisibleGroup_one_subsingleton (A : CommRingCat.{u}) :
    Subsingleton ((Spectral.multiplicativePDivisibleGroup 1).obj A) := by
  have h : ∀ x : Spectral.strictMultiplicativeGroup.obj A,
      x ∈ (Submodule.torsion' ℤ (Spectral.strictMultiplicativeGroup.obj A)
        (Submonoid.powers ((1 : ℕ) : ℤ))).toAddSubgroup → x = 0 := by
    intro x hx
    obtain ⟨⟨a, ha⟩, hax⟩ := (Submodule.mem_torsion'_iff (R := ℤ) _ x).1 hx
    obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 ha
    rw [Submonoid.smul_def] at hax
    simpa only [Nat.cast_one, one_pow, one_smul] using hax
  exact ⟨fun a b => Subtype.ext ((h a.1 a.2).trans (h b.1 b.2).symm)⟩

variable {P : Operad.EInfinityPair.{u}} {R : EInfinityRingSpace P} (R₀ : R.Pi0Ring)

/-- Comparison of the two presentations of `µ_m` on discrete algebras:
`GL₁^{ℤ/m}(B) = Hom(ℤ/m, Gm(B)) ≃ fib(m : Gm(B) → Gm(B))`.
Catalogue: ht-con-group-scheme-of-m-th-roots-of-unity. -/
theorem rootsOfUnity_comparison (B : CommAlgCat.{u} R₀.ring) (m : ℕ) :
    Nonempty ((EInfinityRingSpace.rootsOfUnity R₀ m).obj B ≃
      (Spectral.rootsOfUnity m).obj
        ((forget₂ (CommAlgCat.{u} R₀.ring) CommRingCat.{u}).obj B)) := by
  let G := Spectral.strictMultiplicativeGroup.obj
    ((forget₂ (CommAlgCat.{u} R₀.ring) CommRingCat.{u}).obj B)
  let e3 : {g : G // m • g = 0} ≃ {f : ℤ →+ G // f m = 0} :=
    Equiv.subtypeEquiv (zmultiplesHom G) fun g => by rw [zmultiplesHom_apply, natCast_zsmul]
  exact ⟨(AddEquiv.ulift.addMonoidHomCongrLeftEquiv :
      (ULift.{u} (ZMod m) →+ G) ≃ (ZMod m →+ G)).trans
    ((ZMod.lift m).symm.trans (e3.symm.trans
      (Equiv.subtypeEquivRight (p := fun g : G => m • g = 0)
        (q := fun g : G => g ∈ (nsmulAddMonoidHom m : G →+ G).ker) fun _ => Iff.rfl)))⟩

/-- `GL₁^ℤ = Gm`: a map of `E∞`-groups out of `ℤ` is a point of `GL₁`.
Catalogue: ht-con-group-scheme-of-m-th-roots-of-unity. -/
theorem unitsOfGroup_int_equiv (B : CommAlgCat.{u} R₀.ring) :
    Nonempty ((EInfinityRingSpace.unitsOfGroup R₀ (ULift.{u} ℤ)).obj B ≃
      Spectral.strictMultiplicativeGroup.obj
        ((forget₂ (CommAlgCat.{u} R₀.ring) CommRingCat.{u}).obj B)) :=
  ⟨AddEquiv.ulift.addMonoidHomCongrLeftEquiv.trans (zmultiplesHom _).symm⟩

/-- Test, clause (1) of `IsPDivisibleGroup` (Lurie EC2, Proposition 2.2.11, base-changed to
`R`): every point of `µ_{p^∞}` over a `π₀R`-algebra is killed by a power of `p`.
Catalogue: ht-def-multiplicative-p-divisible-group. -/
theorem multiplicativePDivisibleGroup_pow_smul_eq_zero (p : ℕ) (A : CommAlgCat.{u} R₀.ring)
    (x : (forget₂ (CommAlgCat.{u} R₀.ring) CommRingCat.{u} ⋙
      Spectral.multiplicativePDivisibleGroup p).obj A) :
    ∃ n : ℕ, p ^ n • x = 0 := by
  obtain ⟨⟨a, ha⟩, hax⟩ := (Submodule.mem_torsion'_iff (R := ℤ) _ x.1).1 x.2
  obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 ha
  refine ⟨k, Subtype.ext ?_⟩
  show (p ^ k : ℕ) • x.1 = 0
  rw [Submonoid.smul_def] at hax
  rw [← natCast_zsmul, Nat.cast_pow]
  exact hax

/-- `π₀C_*(M; A) = π₀A[M]` is a finite `π₀A`-module for finite `M`.
Catalogue: ht-con-group-scheme-of-m-th-roots-of-unity. -/
theorem groupAlgebra_finite (M : Type u) [AddCommGroup M] [Finite M] :
    Module.Finite R₀.ring (EInfinityRingSpace.groupAlgebra R₀ M) :=
  inferInstanceAs (Module.Finite R₀.ring (AddMonoidAlgebra R₀.ring M))

/-- `π₀C_*(M; A) = π₀A[M]` is a free `π₀A`-module.
Catalogue: ht-con-group-scheme-of-m-th-roots-of-unity. -/
theorem groupAlgebra_free (M : Type u) [AddCommGroup M] :
    Module.Free R₀.ring (EInfinityRingSpace.groupAlgebra R₀ M) :=
  inferInstanceAs (Module.Free R₀.ring (AddMonoidAlgebra R₀.ring M))

/-- Over a field (connected spectrum) the constant group scheme `ℤ/3` has the points `ℤ/3`.
Catalogue: ht-con-constant-finite-flat-group-scheme-attached-to-a-finite-abeli. -/
theorem constantGroupScheme_field_card (P : Operad.EInfinityPair.{0}) :
    Nat.card ((EInfinityRingSpace.constantGroupScheme (discretePi0 P ℤ) (ZMod 3)).obj
      (CommAlgCat.of ℤ (ZMod 5))) = 3 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  change Nat.card (LocallyConstant (PrimeSpectrum (ZMod 5)) (ZMod 3)) = 3
  let e : LocallyConstant (PrimeSpectrum (ZMod 5)) (ZMod 3) ≃ ZMod 3 :=
    { toFun := fun f => f default
      invFun := fun c => LocallyConstant.const _ c
      left_inv := fun f => LocallyConstant.ext fun x => (congrArg f (Unique.eq_default x)).symm
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]

/-- Degenerate zero ring: `Spec 0 = ∅`, so the constant group scheme has one point over `0`
(a constant presheaf would have `|M|`).
Catalogue: ht-con-constant-finite-flat-group-scheme-attached-to-a-finite-abeli. -/
theorem constantGroupScheme_zero_ring_subsingleton (P : Operad.EInfinityPair.{0}) :
    Subsingleton ((EInfinityRingSpace.constantGroupScheme (discretePi0 P ℤ) (ZMod 3)).obj
      (CommAlgCat.of ℤ PUnit.{1})) := by
  change Subsingleton (LocallyConstant (PrimeSpectrum PUnit.{1}) (ZMod 3))
  exact ⟨fun f g => LocallyConstant.ext fun x => isEmptyElim x⟩

end AlgebraicGeometry.Spectral.MultiplicativeGroupSanity
