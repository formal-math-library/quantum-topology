import Canon.AlgebraicGeometry.Group.ProAlgebraic.Completion
import Canon.AlgebraicGeometry.Group.Reductive.QuasiSplit
import Canon.AlgebraicGeometry.Group.Reductive.Split
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Tactic.FinCases

universe u

open WithConv MonoidAlgebra

/-- The character `n ↦ 2ⁿ` of `ℤ` on `ℚ`. -/
noncomputable def twoPowRep : Representation ℚ (Multiplicative ℤ) ℚ where
  toFun n := (2 : ℚ) ^ n.toAdd • LinearMap.id
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [zpow_add₀ (two_ne_zero : (2 : ℚ) ≠ 0), mul_comm]

/-- The unipotent representation `a ↦ [[1, a], [0, 1]]` of the additive group of `ℚ`. -/
noncomputable def unipotentRep : Representation ℚ (Multiplicative ℚ) (Fin 2 → ℚ) where
  toFun a := Matrix.toLin' !![1, a.toAdd; 0, 1]
  map_one' := by
    show _ = LinearMap.id
    rw [← Matrix.toLin'_one]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' a b := by
    show _ = (Matrix.toLin' _).comp (Matrix.toLin' _)
    rw [← Matrix.toLin'_mul]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, add_comm]

/-- The character `n ↦ 2ⁿ` of `ℤ` is a regular function on the pro-nilpotent completion of `ℤ`:
a torus quotient is nilpotent, though not unipotent.
Catalogue: rt-def-nilpotent-quotient-pro-algebraic-fundamental-group. -/
theorem twoPow_mem_pronilpotentCompletionRing :
    (fun n : Multiplicative ℤ => (2 : ℚ) ^ n.toAdd) ∈
      Representation.pronilpotentCompletionRing ℚ (Multiplicative ℤ) :=
  Algebra.subset_adjoin ⟨ℚ, _, _, twoPowRep, inferInstance,
    Group.nilpotent_of_surjective (MonoidHom.toHomUnits twoPowRep).rangeRestrict
      (MonoidHom.rangeRestrict_surjective _),
    LinearMap.id, 1, funext fun n => by simp [twoPowRep]⟩

/-- The coordinate `a ↦ a` of the unipotent representation of `(ℚ, +)` is a regular function on its
pro-nilpotent completion: a unipotent quotient is nilpotent, though not reductive.
Catalogue: rt-def-nilpotent-quotient-pro-algebraic-fundamental-group. -/
theorem toAdd_mem_pronilpotentCompletionRing :
    (fun a : Multiplicative ℚ => a.toAdd) ∈
      Representation.pronilpotentCompletionRing ℚ (Multiplicative ℚ) :=
  Algebra.subset_adjoin ⟨Fin 2 → ℚ, _, _, unipotentRep, inferInstance,
    Group.nilpotent_of_surjective (MonoidHom.toHomUnits unipotentRep).rangeRestrict
      (MonoidHom.rangeRestrict_surjective _),
    LinearMap.proj 0, Pi.single 1 1, funext fun a => by
      simp [unipotentRep, Matrix.toLin'_apply]⟩

/-- Exclusion: the perfect group `A₅` has trivial pro-nilpotent completion. A nilpotent image of
`A₅` is trivial (`A₅` is simple and not solvable), so every generating coefficient is constant;
the pro-algebraic completion of the finite group `A₅` is all functions.
Catalogue: rt-def-nilpotent-quotient-pro-algebraic-fundamental-group. -/
theorem pronilpotentCompletionRing_alternatingGroup_five :
    Representation.pronilpotentCompletionRing ℚ (alternatingGroup (Fin 5)) = ⊥ := by
  refine eq_bot_iff.2 (Algebra.adjoin_le ?_)
  rintro f ⟨V, _, _, ρ, _, hρ, φ, v, rfl⟩
  have hker : ∀ g, MonoidHom.toHomUnits ρ g = 1 := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (MonoidHom.toHomUnits ρ).ker inferInstance
      with h | h
    · exfalso
      have hinj : Function.Injective (MonoidHom.toHomUnits ρ).rangeRestrict := by
        rw [← MonoidHom.ker_eq_bot_iff, MonoidHom.ker_rangeRestrict, h]
      have := hρ
      have : Group.IsSolvable (alternatingGroup (Fin 5)) :=
        Group.isSolvable_of_isSolvable_injective hinj
      have : Group.IsSolvable ℤˣ := Group.isSolvable_of_comm fun a b => mul_comm a b
      exact Equiv.Perm.not_isSolvable_fin_5 (Group.isSolvable_of_ker_le_range
        (alternatingGroup (Fin 5)).subtype Equiv.Perm.sign
        (by rw [Subgroup.range_subtype]; exact le_rfl))
    · exact fun g => (MonoidHom.mem_ker).1 (h ▸ Subgroup.mem_top g)
  have hone : ∀ g, ρ g = 1 := fun g => by
    simpa using congrArg Units.val (hker g)
  exact Algebra.mem_bot.2 ⟨φ v, funext fun g => by simp [hone]⟩

/-- Every point `(h₁, …, hₙ) ∈ GL(V)ⁿ` is a homomorphism out of `FreePro-alg_n`: the matrix
coefficients of `FreeGroup.lift h` are regular on the envelope.
Catalogue: rt-con-pro-algebraic-envelope-free-group. -/
theorem lift_coeff_mem_proalgebraicEnvelopeRing {e : Type u} [Field e] {n : ℕ} {V : Type u}
    [AddCommGroup V] [Module e V] [FiniteDimensional e V] (h : Fin n → (V →ₗ[e] V)ˣ)
    (φ : Module.Dual e V) (v : V) :
    (fun w => φ (((FreeGroup.lift h w : (V →ₗ[e] V)ˣ) : V →ₗ[e] V) v)) ∈
      FreeGroup.proalgebraicEnvelopeRing e n :=
  Algebra.subset_adjoin
    ⟨V, _, _, (Units.coeHom _).comp (FreeGroup.lift h), inferInstance, trivial, φ, v, rfl⟩

/-- `FreePro-alg_0` is the trivial group: every function on `Free_0` is regular.
Catalogue: rt-con-pro-algebraic-envelope-free-group. -/
theorem proalgebraicEnvelopeRing_zero {e : Type u} [Field e] :
    FreeGroup.proalgebraicEnvelopeRing e 0 = ⊤ := by
  have h1 : ∀ w : FreeGroup (Fin 0), w = 1 := fun w =>
    FreeGroup.induction_on w rfl (fun i => i.elim0) (fun i _ => i.elim0)
      (fun _ _ h₁ h₂ => by rw [h₁, h₂, mul_one])
  refine eq_top_iff.2 fun f _ => ?_
  have hf : f = algebraMap e (FreeGroup (Fin 0) → e) (f 1) := funext fun w => by rw [h1 w]; rfl
  rw [hf]
  exact Subalgebra.algebraMap_mem _ _

/-- The envelope's ring is stable under right translation `f ↦ (w ↦ f (w g))` (the comodule
structure of `O(FreePro-alg_n)`), which an arbitrary subalgebra of functions need not be.
Catalogue: rt-con-pro-algebraic-envelope-free-group. -/
theorem proalgebraicEnvelopeRing_mul_right_mem {e : Type u} [Field e] {n : ℕ}
    {f : FreeGroup (Fin n) → e} (hf : f ∈ FreeGroup.proalgebraicEnvelopeRing e n)
    (g : FreeGroup (Fin n)) :
    (fun w => f (w * g)) ∈ FreeGroup.proalgebraicEnvelopeRing e n := by
  let R : (FreeGroup (Fin n) → e) →ₐ[e] (FreeGroup (Fin n) → e) :=
    AlgHom.pi fun w => Pi.evalAlgHom e _ (w * g)
  have hmap : (FreeGroup.proalgebraicEnvelopeRing e n).map R ≤
      FreeGroup.proalgebraicEnvelopeRing e n := by
    rw [FreeGroup.proalgebraicEnvelopeRing, Representation.proalgebraicCompletionRing,
      Representation.coefficientAlgebra, AlgHom.map_adjoin]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨_, ⟨V, _, _, ρ, hV, hP, φ, v, rfl⟩, rfl⟩
    exact Algebra.subset_adjoin ⟨V, _, _, ρ, hV, hP, φ, ρ g v, funext fun w => by
      simp [R, map_mul]⟩
  exact hmap ⟨f, hf, rfl⟩

/-- The coordinate ring `ℚ[t^±]` of `𝔾_m` over `ℚ`. -/
abbrev OGm : Type := MonoidAlgebra ℚ (Multiplicative ℤ)

/-- The identity `𝔾_m → 𝔾_m` is a cocharacter of `𝔾_m`.
Catalogue: rt-def-algebraic-fundamental-group-torus. -/
theorem id_mem_cocharacters : ∃ u ∈ HopfAlgebra.cocharacters ℚ OGm ℚ,
    (u : WithConv (OGm →ₐ[ℚ] OGm)) = toConv (AlgHom.id ℚ OGm) := by
  refine ⟨⟨toConv (AlgHom.id ℚ OGm), toConv (HopfAlgebra.antipodeAlgHom ℚ OGm),
    by rw [mul_comm]; exact AlgHom.antipode_id_cancel, AlgHom.antipode_id_cancel⟩, ?_, rfl⟩
  apply Units.ext
  apply WithConv.ext
  apply MonoidAlgebra.algHom_ext
  · intro m
    simp [HopfAlgebra.pointsMap, AlgHom.convMul_apply]
  · exact Subsingleton.elim _ _

/-- The constant point `t ↦ 2` of `𝔾_m(ℚ[t^±])`. -/
noncomputable def constTwo : OGm →ₐ[ℚ] OGm :=
  (Algebra.ofId ℚ OGm).comp (MonoidAlgebra.lift (R := ℚ) (A := ℚ) (M := Multiplicative ℤ)
    ((Units.coeHom ℚ).comp (zpowersHom ℚˣ (Units.mk0 2 two_ne_zero))))

/-- The constant point `t ↦ 2` of `𝔾_m` is not a cocharacter, since `2 ≠ 2 · 2`.
Catalogue: rt-def-algebraic-fundamental-group-torus. -/
theorem constTwo_not_mem_cocharacters : ∀ u ∈ HopfAlgebra.cocharacters ℚ OGm ℚ,
    (u : WithConv (OGm →ₐ[ℚ] OGm)) ≠ toConv constTwo := by
  intro u hu h
  have e := congrArg (fun w : (WithConv (OGm →ₐ[ℚ] MonoidAlgebra ℚ
    (Multiplicative ℤ × Multiplicative ℤ)))ˣ =>
      (w : WithConv (OGm →ₐ[ℚ] MonoidAlgebra ℚ (Multiplicative ℤ × Multiplicative ℤ))).ofConv
        (single (Multiplicative.ofAdd 1) 1)) hu
  simp [HopfAlgebra.pointsMap, AlgHom.convMul_apply, h, constTwo] at e

/-- The Galois action on cocharacters is an action: `(στ) · λ = σ · (τ · λ)`.
Catalogue: rt-def-algebraic-fundamental-group-torus. -/
theorem cocharacterGaloisAction_mul (K L A : Type*) [Field K] [Field L] [Algebra K L]
    [CommRing A] [HopfAlgebra K A] [Coalgebra.IsCocomm K A] (σ τ : L ≃ₐ[K] L) :
    HopfAlgebra.cocharacterGaloisAction K A L (σ * τ) =
      (HopfAlgebra.cocharacterGaloisAction K A L σ).comp
        (HopfAlgebra.cocharacterGaloisAction K A L τ) := by
  ext u a
  simp [HopfAlgebra.cocharacterGaloisAction, HopfAlgebra.pointsMap]

section CocharacterAgreement

open CategoryTheory HopfAlgebra AlgebraicGeometry.AffineGroupScheme

noncomputable section

namespace CocharacterAgreement

variable (K A L : Type u) [Field K] [CommRing A] [HopfAlgebra K A] [Coalgebra.IsCocomm K A]
  [Field L] [Algebra K L]

/-- The base change `T_L` of the points functor `R ↦ T(R)` of `T = Spec A`. -/
abbrev basePoints : CommAlgCat.{u} L ⥤ GrpCat.{u} :=
  CommAlgCat.restrictScalarsAlgebraMap K L ⋙ convPointsFunctor K A

/-- The points of `T_L` commute (`A` is cocommutative). -/
theorem basePoints_comm (R : CommAlgCat.{u} L) (a b : (basePoints K A L).obj R) :
    a * b = b * a :=
  let a' : Points K A ((CommAlgCat.restrictScalarsAlgebraMap K L).obj R) := a
  let b' : Points K A ((CommAlgCat.restrictScalarsAlgebraMap K L).obj R) := b
  Units.ext (mul_comm a'.val b'.val)

/-- `T_L` as a functor to commutative groups, through the library's `toCommGrp`. -/
abbrev baseCommPoints : CommAlgCat.{u} L ⥤ CommGrpCat.{u} :=
  toCommGrp (basePoints K A L) (basePoints_comm K A L)

variable {K L}

/-- An `L`-algebra map out of `L[M]` as a `K`-algebra map into the restricted `K`-algebra. -/
def resHom {M : Type*} [CommMonoid M] {R : CommAlgCat.{u} L} (ψ : L[M] →ₐ[L] R) :
    L[M] →ₐ[K] (CommAlgCat.restrictScalarsAlgebraMap K L).obj R :=
  { ψ.toRingHom with commutes' := fun r => ψ.commutes (algebraMap K L r) }

/-- Evaluation `L[t^±] → R`, `t ↦ x`. -/
def evAt {R : CommAlgCat.{u} L} (x : Rˣ) : L[Multiplicative ℤ] →ₐ[L] R :=
  MonoidAlgebra.lift L R (Multiplicative ℤ) ((Units.coeHom R).comp (zpowersHom Rˣ x))

/-- The identity of `L[M]`, from the restricted `K`-algebra to the native one. -/
def toNative (M : Type) [CommMonoid M] :
    (CommAlgCat.restrictScalarsAlgebraMap K L).obj (CommAlgCat.of L L[M]) →ₐ[K] L[M] :=
  { RingHom.id L[M] with commutes' := fun _ => rfl }

omit [Coalgebra.IsCocomm K A] in
/-- `T(φ ∘ ψ) = T(φ) ∘ T(ψ)`. -/
theorem pointsMap_comp {B C D : Type*} [CommRing B] [CommRing C] [CommRing D] [Algebra K B]
    [Algebra K C] [Algebra K D] (f : C →ₐ[K] D) (g : B →ₐ[K] C) (u : Points K A B) :
    pointsMap K A (f.comp g) u = pointsMap K A f (pointsMap K A g u) := Units.ext rfl

variable (K L)

/-- The generator `t` of `𝔾_m(L[t^±])`. -/
def tUnit : (CommAlgCat.of L L[Multiplicative ℤ])ˣ :=
  Units.map (MonoidAlgebra.of L (Multiplicative ℤ)) (toUnits (Multiplicative.ofAdd (1 : ℤ)))

/-- `ev_x (c · tᵐ) = c · xᵐ`. -/
theorem evAt_single {R : CommAlgCat.{u} L} (x : Rˣ) (m : Multiplicative ℤ) (c : L) :
    evAt x (single m c) = c • ((x ^ m.toAdd : Rˣ) : R) := by
  simp [evAt, MonoidAlgebra.lift_single]

/-- Forward map: a cocharacter `λ ∈ T(L[t^±])` gives `x ↦ T(ev_x)(λ)`. -/
def toFamily (u : cocharacters K A L) (R : CommAlgCat.{u} L) :
    Rˣ →* (baseCommPoints K A L).obj R :=
  MonoidHom.mk' (fun x => pointsMap K A (resHom (K := K) (evAt x)) u.1) fun x y => by
    let ev2 : L[Multiplicative ℤ × Multiplicative ℤ] →ₐ[L] R :=
      MonoidAlgebra.lift L R _ ((Units.coeHom R).comp ((zpowersHom Rˣ x).coprod (zpowersHom Rˣ y)))
    have h : ∀ (d : Multiplicative ℤ →* Multiplicative ℤ × Multiplicative ℤ) (z : Rˣ),
        (∀ m, (ev2 (single (d m) 1)) = ((z ^ m.toAdd : Rˣ) : R)) →
        resHom (K := K) (evAt z) = (resHom (K := K) ev2).comp (mapDomainAlgHom K L d) := by
      intro d z hz
      refine AlgHom.coe_ringHom_injective (MonoidAlgebra.ringHom_ext (fun c => ?_) (fun m => ?_))
      · show evAt z (single 1 c) = ev2 (mapDomain d (single 1 c))
        rw [mapDomain_single, map_one]
        simp [evAt, ev2, MonoidAlgebra.lift_single]
      · show evAt z (single m 1) = ev2 (mapDomain d (single m 1))
        rw [mapDomain_single, evAt_single, hz, one_smul]
    have hxy := h ((MonoidHom.id _).prod (MonoidHom.id _)) (x * y) fun m => by
      simp [ev2, MonoidAlgebra.lift_single, mul_zpow]
    have hx := h (MonoidHom.inl _ _) x fun m => by simp [ev2, MonoidAlgebra.lift_single]
    have hy := h (MonoidHom.inr _ _) y fun m => by simp [ev2, MonoidAlgebra.lift_single]
    have hu : _ = _ := u.2
    change pointsMap K A _ u.1 = pointsMap K A _ u.1 * pointsMap K A _ u.1
    rw [hxy, hx, hy, pointsMap_comp, pointsMap_comp, pointsMap_comp, hu, map_mul]
    rfl

/-- `x ↦ T(ev_x)(λ)` is natural in the `L`-algebra. -/
theorem toFamily_mem (u : cocharacters K A L) :
    (fun R => toFamily K A L u R) ∈ cocharacterGroup (baseCommPoints K A L) := by
  intro R S φ x
  have e : resHom (K := K) (evAt (Units.map (φ.hom : R →* S) x)) =
      ((CommAlgCat.restrictScalarsAlgebraMap K L).map φ).hom.comp (resHom (K := K) (evAt x)) := by
    refine AlgHom.coe_ringHom_injective (MonoidAlgebra.ringHom_ext (fun c => ?_) (fun m => ?_))
    · show evAt _ (single 1 c) = φ.hom (evAt x (single 1 c))
      simp [evAt, MonoidAlgebra.lift_single]
    · show evAt _ (single m 1) = φ.hom (evAt x (single m 1))
      simp only [evAt_single, one_smul, ← map_zpow]
      rfl
  change pointsMap K A _ u.1 = pointsMap K A _ (pointsMap K A _ u.1)
  rw [← pointsMap_comp, e]

/-- Inverse map: a natural family `η` gives the point `η_{L[t^±]}(t)`. -/
def ofFamily (η : cocharacterGroup (baseCommPoints K A L)) : Points K A L[Multiplicative ℤ] :=
  pointsMap K A (toNative (K := K) (L := L) (Multiplicative ℤ))
    (η.1 (CommAlgCat.of L L[Multiplicative ℤ]) (tUnit L))

/-- Naturality of `η` along `L[t^±] → L[t₁^±, t₂^±]`. -/
theorem ofFamily_natural (η : cocharacterGroup (baseCommPoints K A L))
    (d : Multiplicative ℤ →* Multiplicative ℤ × Multiplicative ℤ) :
    pointsMap K A (mapDomainAlgHom K L d) (ofFamily K A L η) =
      pointsMap K A (toNative (K := K) (L := L) (Multiplicative ℤ × Multiplicative ℤ))
        (η.1 (CommAlgCat.of L L[Multiplicative ℤ × Multiplicative ℤ])
          (Units.map (mapDomainAlgHom L L d :
            L[Multiplicative ℤ] →* L[Multiplicative ℤ × Multiplicative ℤ]) (tUnit L))) := by
  have h : η.1 (CommAlgCat.of L L[Multiplicative ℤ × Multiplicative ℤ])
      (Units.map (mapDomainAlgHom L L d :
        L[Multiplicative ℤ] →* L[Multiplicative ℤ × Multiplicative ℤ]) (tUnit L)) =
      ((baseCommPoints K A L).map (CommAlgCat.ofHom (mapDomainAlgHom L L d))).hom
        (η.1 (CommAlgCat.of L L[Multiplicative ℤ]) (tUnit L)) :=
    η.2 _ _ (CommAlgCat.ofHom (mapDomainAlgHom L L d)) (tUnit L)
  rw [h]
  exact Units.ext rfl

/-- `η_{L[t^±]}(t)` is a cocharacter. -/
theorem ofFamily_mem (η : cocharacterGroup (baseCommPoints K A L)) :
    ofFamily K A L η ∈ cocharacters K A L := by
  show pointsMap K A _ _ = pointsMap K A _ _ * pointsMap K A _ _
  rw [ofFamily_natural, ofFamily_natural, ofFamily_natural]
  have ht : Units.map (mapDomainAlgHom L L ((MonoidHom.id (Multiplicative ℤ)).prod
      (MonoidHom.id (Multiplicative ℤ))) :
        L[Multiplicative ℤ] →* L[Multiplicative ℤ × Multiplicative ℤ]) (tUnit L) =
      Units.map (mapDomainAlgHom L L (MonoidHom.inl (Multiplicative ℤ) (Multiplicative ℤ)) :
        L[Multiplicative ℤ] →* L[Multiplicative ℤ × Multiplicative ℤ]) (tUnit L) *
      Units.map (mapDomainAlgHom L L (MonoidHom.inr (Multiplicative ℤ) (Multiplicative ℤ)) :
        L[Multiplicative ℤ] →* L[Multiplicative ℤ × Multiplicative ℤ]) (tUnit L) := by
    ext1
    simp [tUnit, single_mul_single]
  rw [ht, map_mul]
  exact map_mul (pointsMap K A (toNative (K := K) (L := L) (Multiplicative ℤ × Multiplicative ℤ)))
    _ _

/-- `tᵐ = single m 1` in `L[t^±]`. -/
theorem tUnit_zpow (m : Multiplicative ℤ) :
    (((tUnit L) ^ m.toAdd : (L[Multiplicative ℤ])ˣ) : L[Multiplicative ℤ]) = single m 1 := by
  simp only [tUnit, ← map_zpow, Units.coe_map, val_toUnits_apply, of_apply]
  rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]

/-- The group isomorphism `λ ↦ (x ↦ T(ev_x)(λ))`, with inverse `η ↦ η_{L[t^±]}(t)`
(Yoneda), between `cocharacters K A L` and `cocharacterGroup` of `T_L`. -/
def cocharactersEquiv :
    cocharacters K A L ≃* cocharacterGroup (baseCommPoints K A L) where
  toFun u := ⟨fun R => toFamily K A L u R, toFamily_mem K A L u⟩
  invFun η := ⟨ofFamily K A L η, ofFamily_mem K A L η⟩
  left_inv u := by
    apply Subtype.ext
    change pointsMap K A _ (pointsMap K A _ u.1) = u.1
    rw [← pointsMap_comp]
    have : (toNative (K := K) (L := L) (Multiplicative ℤ)).comp
        (resHom (evAt (R := CommAlgCat.of L L[Multiplicative ℤ]) (tUnit L))) =
        AlgHom.id K L[Multiplicative ℤ] := by
      refine AlgHom.coe_ringHom_injective
        (MonoidAlgebra.ringHom_ext (fun c => ?_) (fun m => ?_))
      · show evAt (R := CommAlgCat.of L L[Multiplicative ℤ]) (tUnit L)
          (single (1 : Multiplicative ℤ) c) = (single 1 c : L[Multiplicative ℤ])
        simp [evAt, MonoidAlgebra.lift_single, MonoidAlgebra.one_def]
      · show evAt (R := CommAlgCat.of L L[Multiplicative ℤ]) (tUnit L)
          (single m (1 : L)) = (single m 1 : L[Multiplicative ℤ])
        rw [evAt_single, one_smul]
        exact tUnit_zpow L m
    rw [this]
    exact Units.ext rfl
  right_inv η := by
    apply Subtype.ext
    funext R
    ext1 x
    have h : η.1 R (Units.map (evAt x : L[Multiplicative ℤ] →* R) (tUnit L)) =
        ((baseCommPoints K A L).map (CommAlgCat.ofHom (evAt x))).hom
          (η.1 (CommAlgCat.of L L[Multiplicative ℤ]) (tUnit L)) :=
      η.2 _ _ (CommAlgCat.ofHom (evAt x)) (tUnit L)
    have hx : Units.map (evAt x : L[Multiplicative ℤ] →* R) (tUnit L) = x := by
      ext1
      simp [tUnit, evAt]
    rw [hx] at h
    rw [h]
    exact Units.ext rfl
  map_mul' u v := by
    apply Subtype.ext
    funext R
    ext1 x
    exact map_mul (pointsMap K A (resHom (K := K) (evAt x))) u.1 v.1

end CocharacterAgreement

end

/-- Characterisation (agreement with the library): `cocharacters K A L` is
isomorphic, as a group, to the library's cocharacter group `cocharacterGroup` of the base change
`T_L` of the points functor of `A`, for every commutative, cocommutative Hopf algebra `A` over `K`
(all in one universe).
Catalogue: rt-def-algebraic-fundamental-group-torus. -/
theorem nonempty_cocharacters_mulEquiv_cocharacterGroup (K A L : Type u) [Field K] [CommRing A]
    [HopfAlgebra K A] [Coalgebra.IsCocomm K A] [Field L] [Algebra K L] :
    Nonempty (cocharacters K A L ≃*
      cocharacterGroup (toCommGrp (CommAlgCat.restrictScalarsAlgebraMap K L ⋙
        convPointsFunctor K A) (CocharacterAgreement.basePoints_comm K A L))) :=
  ⟨CocharacterAgreement.cocharactersEquiv K A L⟩

end CocharacterAgreement

/-- Every representation `ρ : π₁(X, x) → GL_n(k)` is a `k`-point of `R_B`, with
`x^γ_ij ↦ ρ(γ)ᵢⱼ`.
Catalogue: rt-con-representation-variety-2. -/
theorem exists_bettiRepresentationRing_point {k : Type*} [Field k] [IsAlgClosed k] {X : Type u}
    [TopologicalSpace X] {x : X} {n : ℕ}
    (ρ : FundamentalGroup.Concat X x →* GL (Fin n) k) :
    ∃ f : FundamentalGroup.bettiRepresentationRing k x n →ₐ[k] k, ∀ γ i j,
      f (Ideal.Quotient.mk _ (MvPolynomial.X (γ, i, j))) = (ρ γ : Matrix (Fin n) (Fin n) k) i j :=
  ⟨Matrix.GeneralLinearGroup.RepresentationAlgebra.lift
    ((Matrix.GeneralLinearGroup.toPoints ⊤).comp (ρ.codRestrict ⊤ fun _ => Subgroup.mem_top _)),
    fun γ i j => by
      show MvPolynomial.aeval _ (MvPolynomial.X (γ, i, j)) = _
      rw [MvPolynomial.aeval_X]
      rfl⟩

/-- Conversely, every `k`-point `f` of `R_B` is a representation: `γ ↦ (f x^γ_ij)` is a
homomorphism `π₁(X, x) →* GL_n(k)` (the universal representation pushed along `f`).
Catalogue: rt-con-representation-variety-2. -/
theorem bettiRepresentationRing_point_monoidHom {k : Type*} [Field k] [IsAlgClosed k]
    {X : Type u} [TopologicalSpace X] {x : X} {n : ℕ}
    (f : FundamentalGroup.bettiRepresentationRing k x n →ₐ[k] k) :
    ∃ ρ : FundamentalGroup.Concat X x →* GL (Fin n) k, ∀ γ i j,
      (ρ γ : Matrix (Fin n) (Fin n) k) i j = f (Ideal.Quotient.mk _ (MvPolynomial.X (γ, i, j))) :=
  ⟨(Units.map (RingHom.mapMatrix (m := Fin n) (f : _ →+* k)).toMonoidHom).comp
    ((Subgroup.subtype _).comp (Matrix.GeneralLinearGroup.RepresentationAlgebra.universalRep
      (G := (⊤ : Subgroup (GL (Fin n) k))))),
    fun _ _ _ => rfl⟩

/-- For `n = 0`, `R_B = Hom(π₁, GL_0)` is a single point: its coordinate ring is `k`.
Catalogue: rt-con-representation-variety-2. -/
theorem bettiRepresentationRing_zero_surjective {k : Type*} [Field k] [IsAlgClosed k]
    {X : Type u} [TopologicalSpace X] (x : X) :
    Function.Surjective (algebraMap k (FundamentalGroup.bettiRepresentationRing k x 0)) := by
  intro r
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective (FundamentalGroup.Concat X x × Fin 0 × Fin 0) p
  exact ⟨c, rfl⟩

/-- The 2-character of `Θ³_pt(pt) = Vect` (Neumann boundary condition) is the constant function `1`.
Catalogue: rt-def-2-character. -/
theorem twoCharacter_unit {G : Type*} [Group G] (p : {p : G × G // Commute p.1 p.2}) :
    MulAction.twoCharacter ℚ G Unit p = 1 := by
  simp [MulAction.twoCharacter]

/-- For the regular `ℤ/2`-set `X = ℤ/2` (Dirichlet boundary condition), the 2-character vanishes
at `(1, t)`, `t` the generator: no point is fixed by `t`, although every point is fixed by `1`.
Catalogue: rt-def-2-character. -/
theorem twoCharacter_regular_one_gen :
    MulAction.twoCharacter ℚ (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))
      ⟨(1, Multiplicative.ofAdd 1), Commute.one_left _⟩ = 0 := by
  have : IsEmpty {y : Multiplicative (ZMod 2) //
      (1 : Multiplicative (ZMod 2)) • y = y ∧ Multiplicative.ofAdd (1 : ZMod 2) • y = y} :=
    ⟨fun ⟨y, _, h⟩ => by
      rw [smul_eq_mul] at h
      exact absurd (mul_right_cancel (h.trans (one_mul y).symm)) (by decide)⟩
  simp [MulAction.twoCharacter]
