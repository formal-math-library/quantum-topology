import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Principal parts of an algebra

The algebra of principal parts of order `n` of a `k`-algebra `R` is the quotient of `R ⊗ R` by the
`n + 1`-st power of the ideal of the diagonal, an `R`-algebra through the left factor. Its points
in a `k`-algebra are the pairs of points of `R` whose differences generate an ideal with vanishing
`n + 1`-st power. Along a formally étale map `R → S` it commutes with base change.

## Main results

* `PrincipalParts.lift`: the point given by two infinitesimally close maps.
* `PrincipalParts.algHom_ext`: a point is determined by its two maps.
* `PrincipalParts.baseChangeEquiv`: base change along formally étale maps.
-/

noncomputable section

open TensorProduct

namespace DerivedGeometry.SmoothCrystals

section Basic

variable (k R : Type*) [CommRing k] [CommRing R] [Algebra k R] (n : ℕ)

/-- The algebra of principal parts of order `n`. -/
def PrincipalParts : Type _ :=
  (R ⊗[k] R) ⧸ KaehlerDifferential.ideal k R ^ (n + 1)

namespace PrincipalParts

instance : CommRing (PrincipalParts k R n) :=
  inferInstanceAs (CommRing ((R ⊗[k] R) ⧸ KaehlerDifferential.ideal k R ^ (n + 1)))

variable {R₀ R₁ : Type*} [CommRing R₀] [CommRing R₁] [Algebra R₀ R] [Algebra R₁ R]
  [SMulCommClass k R₀ R] [SMulCommClass k R₁ R]

instance : Algebra R₀ (PrincipalParts k R n) :=
  inferInstanceAs (Algebra R₀ ((R ⊗[k] R) ⧸ KaehlerDifferential.ideal k R ^ (n + 1)))

instance [Algebra R₀ R₁] [IsScalarTower R₀ R₁ R] :
    IsScalarTower R₀ R₁ (PrincipalParts k R n) :=
  inferInstanceAs (IsScalarTower R₀ R₁ ((R ⊗[k] R) ⧸ KaehlerDifferential.ideal k R ^ (n + 1)))

/-- The quotient map to the principal parts. -/
def mk : R ⊗[k] R →ₐ[R] PrincipalParts k R n :=
  Ideal.Quotient.mkₐ R (KaehlerDifferential.ideal k R ^ (n + 1))

/-- The quotient map to the principal parts is surjective. -/
theorem mk_surjective : Function.Surjective (mk k R n) :=
  Ideal.Quotient.mk_surjective

/-- The kernel of the quotient map to the principal parts. -/
theorem ker_mk : RingHom.ker (mk k R n) = KaehlerDifferential.ideal k R ^ (n + 1) :=
  Ideal.mk_ker

/-- The second structure map of the principal parts. -/
def incl : R →ₐ[k] PrincipalParts k R n :=
  ((mk k R n).restrictScalars k).comp Algebra.TensorProduct.includeRight

variable {k R n}

/-- The second structure map sends `r` to the class of `1 ⊗ r`. -/
theorem incl_apply (r : R) : incl k R n r = mk k R n ((1 : R) ⊗ₜ[k] r) := rfl

/-- The first structure map sends `r` to the class of `r ⊗ 1`. -/
theorem algebraMap_apply (r : R) :
    algebraMap R (PrincipalParts k R n) r = mk k R n (r ⊗ₜ[k] (1 : R)) := rfl

/-- The class of `a ⊗ b` is the product of the images of `a` and `b`. -/
theorem mk_tmul (a b : R) :
    mk k R n (a ⊗ₜ[k] b) = algebraMap R (PrincipalParts k R n) a * incl k R n b := by
  rw [algebraMap_apply, incl_apply, ← map_mul]
  simp

section Lift

variable {B : Type*} [CommRing B] [Algebra k B]

/-- The point of the principal parts given by two maps whose differences generate an ideal with
vanishing `n + 1`-st power. -/
def lift (f g : R →ₐ[k] B) (h : Ideal.span (Set.range fun r => g r - f r) ^ (n + 1) = ⊥) :
    PrincipalParts k R n →ₐ[k] B :=
  Ideal.Quotient.liftₐ _ (Algebra.TensorProduct.lift f g fun a b => Commute.all (f a) (g b)) <| by
    intro x hx
    have hmem := Ideal.mem_map_of_mem
      (Algebra.TensorProduct.lift f g fun a b => Commute.all (f a) (g b)) hx
    rw [Ideal.map_pow, ← KaehlerDifferential.span_range_eq_ideal, Ideal.map_span,
      ← Set.range_comp] at hmem
    have he : (⇑(Algebra.TensorProduct.lift f g fun a b => Commute.all (f a) (g b)) ∘
        fun s : R => (1 : R) ⊗ₜ[k] s - s ⊗ₜ[k] (1 : R)) = fun r => g r - f r := by
      funext r
      simp
    rwa [he, h, Ideal.mem_bot] at hmem

/-- The first map of the point given by two maps. -/
@[simp]
theorem lift_algebraMap (f g : R →ₐ[k] B)
    (h : Ideal.span (Set.range fun r => g r - f r) ^ (n + 1) = ⊥) (r : R) :
    lift f g h (algebraMap R _ r) = f r := by
  rw [algebraMap_apply]
  exact (Algebra.TensorProduct.lift_tmul f g (fun a b => Commute.all _ _) r 1).trans (by simp)

/-- The second map of the point given by two maps. -/
@[simp]
theorem lift_incl (f g : R →ₐ[k] B)
    (h : Ideal.span (Set.range fun r => g r - f r) ^ (n + 1) = ⊥) (r : R) :
    lift f g h (incl k R n r) = g r := by
  rw [incl_apply]
  exact (Algebra.TensorProduct.lift_tmul f g (fun a b => Commute.all _ _) 1 r).trans (by simp)

/-- Maps out of the principal parts agree when they agree on both structure maps. -/
theorem ringHom_ext {C : Type*} [CommRing C] {u v : PrincipalParts k R n →+* C}
    (h₁ : ∀ r, u (algebraMap R _ r) = v (algebraMap R _ r))
    (h₂ : ∀ r, u (incl k R n r) = v (incl k R n r)) : u = v := by
  refine RingHom.ext fun y => ?_
  obtain ⟨x, rfl⟩ := mk_surjective k R n y
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp only [mk_tmul, map_mul, h₁, h₂]

/-- Algebra maps out of the principal parts agree when they agree on both structure maps. -/
theorem algHom_ext {u v : PrincipalParts k R n →ₐ[k] B}
    (h₁ : ∀ r, u (algebraMap R _ r) = v (algebraMap R _ r))
    (h₂ : ∀ r, u (incl k R n r) = v (incl k R n r)) : u = v :=
  AlgHom.coe_ringHom_injective (ringHom_ext h₁ h₂)

variable [Algebra R B] [IsScalarTower k R B]

/-- A map which is close to the structure map of an `R`-algebra gives an `R`-algebra map out of
the principal parts. -/
def liftAlgebra (g : R →ₐ[k] B)
    (h : Ideal.span (Set.range fun r => g r - algebraMap R B r) ^ (n + 1) = ⊥) :
    PrincipalParts k R n →ₐ[R] B where
  __ := lift (IsScalarTower.toAlgHom k R B) g h
  commutes' r := lift_algebraMap (IsScalarTower.toAlgHom k R B) g h r

/-- The second map of `liftAlgebra`. -/
@[simp]
theorem liftAlgebra_incl (g : R →ₐ[k] B)
    (h : Ideal.span (Set.range fun r => g r - algebraMap R B r) ^ (n + 1) = ⊥) (r : R) :
    liftAlgebra g h (incl k R n r) = g r :=
  lift_incl (IsScalarTower.toAlgHom k R B) g h r

end Lift

/-- The differences of the two structure maps generate the image of the ideal of the diagonal. -/
theorem span_incl_sub :
    Ideal.span (Set.range fun r => incl k R n r - algebraMap R (PrincipalParts k R n) r) =
      (KaehlerDifferential.ideal k R).map (mk k R n) := by
  rw [← KaehlerDifferential.span_range_eq_ideal, Ideal.map_span, ← Set.range_comp]
  exact congrArg Ideal.span (congrArg Set.range (funext fun r => by
    simp [incl_apply, algebraMap_apply]))

/-- The image of the ideal of the diagonal has vanishing `n + 1`-st power. -/
theorem map_ideal_pow : (KaehlerDifferential.ideal k R).map (mk k R n) ^ (n + 1) = ⊥ := by
  rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, ker_mk]

/-- The differences of the two structure maps generate an ideal with vanishing `n + 1`-st
power. -/
theorem span_incl_sub_pow :
    Ideal.span (Set.range fun r => incl k R n r - algebraMap R (PrincipalParts k R n) r) ^ (n + 1)
      = ⊥ := by
  rw [span_incl_sub, map_ideal_pow]

variable (k R n)

/-- The diagonal point of the principal parts. -/
def augment : PrincipalParts k R n →ₐ[R] R :=
  liftAlgebra (AlgHom.id k R) <| by
    rw [Ideal.span_eq_bot.2 (by rintro _ ⟨r, rfl⟩; simp), ← Ideal.zero_eq_bot,
      zero_pow (Nat.succ_ne_zero n)]

variable {k R n}

/-- The diagonal point on the second structure map. -/
@[simp]
theorem augment_incl (r : R) : augment k R n (incl k R n r) = r :=
  liftAlgebra_incl _ _ r

variable (k R n) in
/-- The diagonal point is surjective. -/
theorem augment_surjective : Function.Surjective (augment k R n) :=
  fun r => ⟨algebraMap R _ r, (augment k R n).commutes r⟩

variable (k R n) in
/-- The kernel of the diagonal point is the ideal of the differences. -/
theorem ker_augment : RingHom.ker (augment k R n) =
    (KaehlerDifferential.ideal k R).map (mk k R n) := by
  ext x
  obtain ⟨y, rfl⟩ := mk_surjective k R n x
  have hy : augment k R n (mk k R n y) = Algebra.TensorProduct.lmul' k y := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b => simp [mk_tmul]
  rw [RingHom.mem_ker, hy, Ideal.mem_map_iff_of_surjective _ (mk_surjective k R n)]
  refine ⟨fun h => ⟨y, h, rfl⟩, fun ⟨z, hz, hzy⟩ => ?_⟩
  have h₁ : z - y ∈ RingHom.ker (mk k R n) := by
    rw [RingHom.mem_ker, map_sub, hzy, sub_self]
  rw [ker_mk] at h₁
  have h₂ : y ∈ KaehlerDifferential.ideal k R := by
    simpa using Ideal.sub_mem _ hz (Ideal.pow_le_self (Nat.succ_ne_zero n) h₁)
  exact h₂

variable (k R n) in
/-- The `n + 1`-st power of the kernel of the diagonal point vanishes. -/
theorem ker_augment_pow : RingHom.ker (augment k R n) ^ (n + 1) = ⊥ := by
  rw [ker_augment, map_ideal_pow]

end PrincipalParts

end Basic

/-- Along a formally étale map, ring maps lift uniquely through nilpotent extensions. -/
theorem existsUnique_lift {R S B C : Type*} [CommRing R] [CommRing S] [CommRing B] [CommRing C]
    [Algebra R S] [Algebra.FormallyEtale R S] (ρ : R →+* B) (π : B →+* C)
    (hπ : Function.Surjective π) (hN : IsNilpotent (RingHom.ker π)) (σ : S →+* C)
    (h : π.comp ρ = σ.comp (algebraMap R S)) :
    ∃! τ : S →+* B, τ.comp (algebraMap R S) = ρ ∧ π.comp τ = σ := by
  let := ρ.toAlgebra
  let := (π.comp ρ).toAlgebra
  let πA : B →ₐ[R] C := ⟨π, fun _ => rfl⟩
  let σA : S →ₐ[R] C := ⟨σ, fun r => (DFunLike.congr_fun h r).symm⟩
  refine ⟨(Algebra.FormallySmooth.liftOfSurjective σA πA hπ hN).toRingHom,
    ⟨RingHom.ext fun r => (Algebra.FormallySmooth.liftOfSurjective σA πA hπ hN).commutes r,
      RingHom.ext fun s => Algebra.FormallySmooth.liftOfSurjective_apply σA πA hπ hN s⟩,
    fun τ ⟨hτ, hτ'⟩ => ?_⟩
  let τA : S →ₐ[R] B := ⟨τ, fun r => DFunLike.congr_fun hτ r⟩
  have := Algebra.FormallyUnramified.lift_unique' πA hN τA
    (Algebra.FormallySmooth.liftOfSurjective σA πA hπ hN)
    (AlgHom.ext fun s => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply,
        Algebra.FormallySmooth.liftOfSurjective_apply σA πA hπ hN s]
      exact DFunLike.congr_fun hτ' s)
  exact congrArg AlgHom.toRingHom this

namespace PrincipalParts

variable (k R S : Type*) [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  [Algebra R S] [IsScalarTower k R S] (n : ℕ)

/-- The map of principal parts along a map of algebras. -/
def map : PrincipalParts k R n →ₐ[R] PrincipalParts k S n :=
  liftAlgebra ((incl k S n).comp (IsScalarTower.toAlgHom k R S)) <| by
    refine le_bot_iff.1 ((Ideal.pow_right_mono (Ideal.span_mono ?_) _).trans
      (span_incl_sub_pow (k := k) (R := S) (n := n)).le)
    rintro _ ⟨r, rfl⟩
    exact ⟨algebraMap R S r, by simp [IsScalarTower.algebraMap_apply R S (PrincipalParts k S n)]⟩

/-- The map of principal parts on the second structure maps. -/
@[simp]
theorem map_incl (r : R) : map k R S n (incl k R n r) = incl k S n (algebraMap R S r) :=
  liftAlgebra_incl _ _ r

/-- The map from the base change of the principal parts to those of the larger algebra. -/
def baseChangeHom : S ⊗[R] PrincipalParts k R n →ₐ[S] PrincipalParts k S n :=
  Algebra.TensorProduct.lift (Algebra.ofId S _) (map k R S n) fun _ _ => Commute.all _ _

/-- The base change map on the second structure map. -/
@[simp]
theorem baseChangeHom_one_tmul (x : PrincipalParts k R n) :
    baseChangeHom k R S n ((1 : S) ⊗ₜ[R] x) = map k R S n x := by
  simp [baseChangeHom]

/-- The diagonal point of the base change of the principal parts. -/
def augmentBaseChange : S ⊗[R] PrincipalParts k R n →ₐ[S] S :=
  (Algebra.TensorProduct.rid R S S).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id S S) (augment k R n))

omit [Algebra k S] [IsScalarTower k R S] in
/-- The diagonal point of the base change on pure tensors. -/
@[simp]
theorem augmentBaseChange_tmul (s : S) (x : PrincipalParts k R n) :
    augmentBaseChange k R S n (s ⊗ₜ[R] x) = augment k R n x • s := by
  simp [augmentBaseChange]

omit [Algebra k S] [IsScalarTower k R S] in
/-- The `n + 1`-st power of the kernel of the diagonal point of the base change vanishes. -/
theorem ker_augmentBaseChange_pow :
    RingHom.ker (augmentBaseChange k R S n) ^ (n + 1) = ⊥ := by
  have h : RingHom.ker (augmentBaseChange k R S n) =
      (RingHom.ker (augment k R n)).map
        (Algebra.TensorProduct.includeRight :
          PrincipalParts k R n →ₐ[R] S ⊗[R] PrincipalParts k R n) := by
    rw [← Algebra.TensorProduct.lTensor_ker (A := S) (augment k R n) (augment_surjective k R n)]
    ext x
    simp only [RingHom.mem_ker, augmentBaseChange, AlgHom.comp_apply]
    exact map_eq_zero_iff _ (Algebra.TensorProduct.rid R S S).injective
  rw [h]
  refine (Ideal.map_pow (Algebra.TensorProduct.includeRight :
      PrincipalParts k R n →ₐ[R] S ⊗[R] PrincipalParts k R n) _ _).symm.trans ?_
  rw [ker_augment_pow, Ideal.map_bot]

variable [Algebra.FormallyEtale R S]

/-- The second point of the base change of the principal parts, as a ring map. -/
theorem existsUnique_second :
    ∃! τ : S →+* S ⊗[R] PrincipalParts k R n,
      τ.comp (algebraMap R S) =
        (Algebra.TensorProduct.includeRight :
          PrincipalParts k R n →ₐ[R] S ⊗[R] PrincipalParts k R n).toRingHom.comp
            (incl k R n).toRingHom ∧
      (augmentBaseChange k R S n).toRingHom.comp τ = RingHom.id S := by
  have hsurj : Function.Surjective (augmentBaseChange k R S n).toRingHom :=
    fun s => ⟨s ⊗ₜ[R] 1, by
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, augmentBaseChange_tmul, map_one, one_smul]⟩
  have hnil : IsNilpotent (RingHom.ker (augmentBaseChange k R S n).toRingHom) := by
    refine ⟨n + 1, ?_⟩
    rw [Ideal.zero_eq_bot, AlgHom.toRingHom_eq_coe, RingHom.ker_coe_toRingHom]
    exact ker_augmentBaseChange_pow k R S n
  refine existsUnique_lift (R := R) (S := S) (B := S ⊗[R] PrincipalParts k R n) (C := S) _
    (augmentBaseChange k R S n).toRingHom hsurj hnil (RingHom.id S) ?_
  ext r
  simp only [AlgHom.toRingHom_eq_coe, RingHom.comp_apply, RingHom.coe_coe, RingHom.id_apply,
    Algebra.TensorProduct.includeRight_apply, augmentBaseChange_tmul, augment_incl,
    Algebra.smul_def, mul_one]

/-- The base change of the principal parts along a formally étale map is isomorphic to the
principal parts of the larger algebra. -/
theorem baseChangeHom_bijective : Function.Bijective (baseChangeHom k R S n) := by
  obtain ⟨τ, ⟨hτ, hτ'⟩, -⟩ := existsUnique_second k R S n
  have hτR (r : R) : τ (algebraMap R S r) = (1 : S) ⊗ₜ[R] incl k R n r :=
    DFunLike.congr_fun hτ r
  let τk : S →ₐ[k] S ⊗[R] PrincipalParts k R n :=
    { τ with
      commutes' := fun c => by
        change τ (algebraMap k S c) = _
        rw [IsScalarTower.algebraMap_apply k R S, hτR,
          IsScalarTower.algebraMap_apply k R (S ⊗[R] PrincipalParts k R n), AlgHom.commutes,
          IsScalarTower.algebraMap_apply k R (PrincipalParts k R n)]
        exact (Algebra.TensorProduct.includeRight :
          PrincipalParts k R n →ₐ[R] S ⊗[R] PrincipalParts k R n).commutes _ }
  have hnil : Ideal.span (Set.range fun s => τk s -
      algebraMap S (S ⊗[R] PrincipalParts k R n) s) ^ (n + 1) = ⊥ := by
    refine le_bot_iff.1 ((Ideal.pow_right_mono (Ideal.span_le.2 ?_) _).trans
      (ker_augmentBaseChange_pow k R S n).le)
    rintro _ ⟨s, rfl⟩
    have hs : augmentBaseChange k R S n (τ s) = s := DFunLike.congr_fun hτ' s
    simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, AlgHom.commutes]
    exact sub_eq_zero.2 hs
  let ψ : PrincipalParts k S n →ₐ[S] S ⊗[R] PrincipalParts k R n := liftAlgebra τk hnil
  have hψ : ψ.comp (baseChangeHom k R S n) = AlgHom.id S _ := by
    refine Algebra.TensorProduct.ext (Subsingleton.elim _ _) (AlgHom.coe_ringHom_injective
      (ringHom_ext (fun r => ?_) fun r => ?_))
    · simp
    · simp only [AlgHom.coe_toRingHom, AlgHom.comp_apply, AlgHom.coe_restrictScalars',
        Algebra.TensorProduct.includeRight_apply, baseChangeHom_one_tmul, map_incl]
      exact (liftAlgebra_incl τk hnil _).trans (hτR r)
  have hφ : (baseChangeHom k R S n).comp ψ = AlgHom.id S _ := by
    refine AlgHom.coe_ringHom_injective (ringHom_ext (fun s => ?_) fun s => ?_)
    · simp
    · simp only [AlgHom.coe_toRingHom, AlgHom.comp_apply, AlgHom.id_apply]
      rw [show ψ (incl k S n s) = τ s from liftAlgebra_incl τk hnil s]
      obtain ⟨υ, -, huniq⟩ := existsUnique_lift
        ((map k R S n).toRingHom.comp (incl k R n).toRingHom)
        (augment k S n).toRingHom (augment_surjective k S n) ⟨n + 1, ker_augment_pow k S n⟩
        (RingHom.id S) (RingHom.ext fun r => by simp)
      have h₁ : (baseChangeHom k R S n).toRingHom.comp τ = υ := huniq _
        ⟨RingHom.ext fun r => by simp [hτR], by
          have : (augment k S n).comp (baseChangeHom k R S n) = augmentBaseChange k R S n := by
            refine Algebra.TensorProduct.ext (Subsingleton.elim _ _) (AlgHom.coe_ringHom_injective
              (ringHom_ext (fun r => ?_) fun r => ?_))
            · simp
            · simp [Algebra.smul_def]
          rw [← RingHom.comp_assoc]
          exact (congrArg (fun u => RingHom.comp u τ) (congrArg AlgHom.toRingHom this)).trans hτ'⟩
      have h₂ : (incl k S n).toRingHom = υ := huniq _
        ⟨RingHom.ext fun r => by simp, RingHom.ext fun s => by simp⟩
      exact DFunLike.congr_fun (h₁.trans h₂.symm) s
  exact Function.bijective_iff_has_inverse.2
    ⟨ψ, DFunLike.congr_fun hψ, DFunLike.congr_fun hφ⟩

/-- The base change of principal parts along a formally étale map, as an isomorphism. -/
def baseChangeEquiv : S ⊗[R] PrincipalParts k R n ≃ₐ[S] PrincipalParts k S n :=
  AlgEquiv.ofBijective _ (baseChangeHom_bijective k R S n)

end PrincipalParts

end DerivedGeometry.SmoothCrystals
