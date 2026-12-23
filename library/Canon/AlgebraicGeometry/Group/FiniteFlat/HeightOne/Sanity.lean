import Canon.AlgebraicGeometry.FunctorOfPoints.Frobenius
import Canon.AlgebraicGeometry.Group.FiniteFlat.HeightOne
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

universe u

open CategoryTheory Coalgebra Polynomial TensorProduct

noncomputable section

/-- The coordinate ring `𝔽₃[ℤ/3]` of `μ₃` over `𝔽₃`. -/
abbrev MuThree : Type := MonoidAlgebra (ZMod 3) (Multiplicative (ZMod 3))

/-- The generator `[1]` of `𝔽₃[ℤ/3]`. -/
abbrev muThreeGen : MuThree := MonoidAlgebra.of (ZMod 3) _ (Multiplicative.ofAdd 1)

/-- The tangent vector of `μ₃` at the unit: the algebra map `[g] ↦ 1 + g ε` to the dual numbers. -/
def muThreeTangent : MuThree →ₐ[ZMod 3] DualNumber (ZMod 3) :=
  MonoidAlgebra.lift (ZMod 3) (DualNumber (ZMod 3)) (Multiplicative (ZMod 3))
    { toFun g := TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr g.toAdd
      map_one' := by simp
      map_mul' g h := TrivSqZeroExt.ext (by simp) (by simp [add_comm]) }

/-- The `ε⁰`-part of the tangent vector is the counit. -/
theorem muThreeTangent_fst (x : MuThree) :
    (muThreeTangent x).fst = counit (R := ZMod 3) x := by
  have h : (TrivSqZeroExt.fstHom (ZMod 3) (ZMod 3) (ZMod 3)).comp muThreeTangent =
      Bialgebra.counitAlgHom (ZMod 3) MuThree := by
    apply MonoidAlgebra.algHom_ext
    · intro g
      simp [muThreeTangent]
    · exact Subsingleton.elim _ _
  exact AlgHom.congr_fun h x

/-- The tangent vector kills `I²`. -/
theorem muThreeTangent_eq_zero_of_mem_sq {x : MuThree}
    (hx : x ∈ Bialgebra.augmentationIdeal (ZMod 3) MuThree ^ 2) : muThreeTangent x = 0 := by
  have hI : ∀ y ∈ Bialgebra.augmentationIdeal (ZMod 3) MuThree, (muThreeTangent y).fst = 0 := by
    intro y hy
    rw [muThreeTangent_fst]
    simpa [Bialgebra.augmentationIdeal, RingHom.mem_ker] using hy
  rw [pow_two] at hx
  refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
  · rw [map_mul]
    ext <;> simp [hI a ha, hI b hb]
  · rw [map_add, ha, hb, add_zero]

/-- The tangent vector takes `[1] - 1` to `ε`. -/
theorem muThreeTangent_gen_sub_one :
    muThreeTangent (muThreeGen - 1) = TrivSqZeroExt.inr 1 := by
  ext <;> simp [muThreeTangent, muThreeGen]

/-- `[1] - 1 ∈ I`. -/
theorem muThreeGen_sub_one_mem :
    muThreeGen - 1 ∈ Bialgebra.augmentationIdeal (ZMod 3) MuThree := by
  simp [Bialgebra.augmentationIdeal, RingHom.mem_ker, muThreeGen]

/-- `[1] ∈ 𝔽₃[ℤ/3]` as a group-like element: the point `1 ∈ ℤ/3 = μ₃^D(𝔽₃)`. -/
def muThreeGroupLike : GroupLike (ZMod 3) MuThree :=
  ⟨muThreeGen, MonoidAlgebra.isGroupLikeElem_of _⟩

/-- `Inf¹(μ₃)` is not the zero section: the class of `[1] - 1` in `O/I²` is nonzero.
Catalogue: nt-con-first-order-infinitesimal-neighbourhood-of-the-zero-section. -/
theorem Bialgebra.firstInfNbhdRing_muThree_ne_zero :
    (Ideal.Quotient.mk _ (muThreeGen - 1) : Bialgebra.FirstInfNbhdRing (ZMod 3) MuThree) ≠ 0 := by
  rw [Ne, Ideal.Quotient.eq_zero_iff_mem]
  intro h
  have := congrArg TrivSqZeroExt.snd
    ((muThreeTangent_eq_zero_of_mem_sq h).symm.trans muThreeTangent_gen_sub_one)
  simp at this

/-- `Inf¹(N)` is first order: the square of every function vanishing on the zero section is zero.
Catalogue: nt-con-first-order-infinitesimal-neighbourhood-of-the-zero-section. -/
theorem Bialgebra.firstInfNbhdRing_sq_eq_zero {R A : Type u} [CommRing R] [CommRing A]
    [Bialgebra R A] (x : A) (hx : x ∈ Bialgebra.augmentationIdeal R A) :
    (Ideal.Quotient.mk _ (x ^ 2) : Bialgebra.FirstInfNbhdRing R A) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow hx 2)

/-- Degenerate case: for the trivial group `N = Spec R` (the Hopf algebra `A = R`, counit the
identity) the ideal of the zero section is `I = 0`, so `Inf¹(N) = Spec(R/0) = X`.
Catalogue: nt-con-first-order-infinitesimal-neighbourhood-of-the-zero-section. -/
theorem Bialgebra.augmentationIdeal_self {R : Type u} [CommRing R] :
    Bialgebra.augmentationIdeal R R = ⊥ := by
  ext x
  simp only [Bialgebra.augmentationIdeal, RingHom.mem_ker, Bialgebra.counitAlgHom_apply,
    CommSemiring.counit_apply, Ideal.mem_bot]

/-- `Inf¹(N)` is pointed by the zero section: the counit descends to `O_N/I² → R`, and the induced
`s : X → Inf¹(N)` is a section of the structure morphism `Inf¹(N) → X`.
Catalogue: nt-con-first-order-infinitesimal-neighbourhood-of-the-zero-section. -/
theorem Bialgebra.firstInfNbhd_exists_zeroSection {R A : Type u} [CommRing R] [CommRing A]
    [Bialgebra R A] :
    ∃ s : AlgebraicGeometry.Spec (.of R) ⟶ (Bialgebra.firstInfNbhd R A).left,
      s ≫ (Bialgebra.firstInfNbhd R A).hom = 𝟙 _ := by
  let ε : Bialgebra.FirstInfNbhdRing R A →ₐ[R] R :=
    Ideal.Quotient.liftₐ _ (Bialgebra.counitAlgHom R A) fun _ ha =>
      (RingHom.mem_ker).1 (Ideal.pow_le_self two_ne_zero ha)
  refine ⟨AlgebraicGeometry.Spec.map (CommRingCat.ofHom ε.toRingHom), ?_⟩
  change AlgebraicGeometry.Spec.map _ ≫ AlgebraicGeometry.Spec.map _ = _
  rw [← AlgebraicGeometry.Spec.map_comp, ← AlgebraicGeometry.Spec.map_id]
  congr 1
  ext r
  exact ε.commutes r

/-- `I` acts by zero on `ω_N = I/I²` (it is a module over `O_N/I = O_X`).
Catalogue: nt-def-cotangent-space-of-a-group-scheme. -/
theorem Bialgebra.cotangentSpace_smul_eq_zero {R A : Type u} [CommRing R] [CommRing A]
    [Bialgebra R A] (a : A) (ha : a ∈ Bialgebra.augmentationIdeal R A)
    (w : Bialgebra.CotangentSpace R A) : a • w = 0 :=
  Ideal.Cotangent.smul_eq_zero_of_mem ha w

/-- `ω_{μ₃} ≠ 0`: the class of `[1] - 1` is a nonzero cotangent vector (`ω_{μ_p}` is free of
rank one; this is its lower bound).
Catalogue: nt-def-cotangent-space-of-a-group-scheme. -/
theorem Bialgebra.cotangentSpace_muThree_ne_zero :
    Bialgebra.CotangentSpace.mk (ZMod 3) MuThree ⟨muThreeGen - 1, muThreeGen_sub_one_mem⟩ ≠ 0 := by
  intro h
  have h2 := (Ideal.toCotangent_eq_zero _ _).1 h
  have := congrArg TrivSqZeroExt.snd
    ((muThreeTangent_eq_zero_of_mem_sq h2).symm.trans muThreeTangent_gen_sub_one)
  simp at this

/-- `π` is an `ε`-derivation: `π(ab) = ε(a) π(b) + ε(b) π(a)`, since
`ab - ε(ab) = ε(a)(b - ε(b)) + ε(b)(a - ε(a)) + (a - ε(a))(b - ε(b))` and the last term is in `I²`.
Catalogue: nt-con-the-canonical-map-n-n-d-n. -/
theorem Bialgebra.CotangentSpace.proj_mul (R A : Type u) [CommRing R] [CommRing A]
    [Bialgebra R A] (a b : A) :
    Bialgebra.CotangentSpace.proj R A (a * b) =
      counit (R := R) a • Bialgebra.CotangentSpace.proj R A b +
        counit (R := R) b • Bialgebra.CotangentSpace.proj R A a := by
  have ha : a - algebraMap R A (counit a) ∈ Bialgebra.augmentationIdeal R A := by
    simp only [Bialgebra.augmentationIdeal, RingHom.mem_ker, map_sub,
      Bialgebra.counitAlgHom_apply, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
      sub_self]
  have hb : b - algebraMap R A (counit b) ∈ Bialgebra.augmentationIdeal R A := by
    simp only [Bialgebra.augmentationIdeal, RingHom.mem_ker, map_sub,
      Bialgebra.counitAlgHom_apply, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
      sub_self]
  simp only [Bialgebra.CotangentSpace.proj, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← algebraMap_smul A (counit (R := R) a), ← algebraMap_smul A (counit (R := R) b),
    ← map_smul, ← map_smul, ← map_add, Bialgebra.CotangentSpace.mk, Ideal.toCotangent_eq,
    pow_two]
  convert Ideal.mul_mem_mul ha hb using 1
  simp only [Submodule.coe_add, SetLike.val_smul, smul_eq_mul, Bialgebra.counit_mul, map_mul]
  ring

/-- `π([1]) = [[1] - 1]`. -/
theorem proj_muThreeGen :
    Bialgebra.CotangentSpace.proj (ZMod 3) MuThree muThreeGen =
      Bialgebra.CotangentSpace.mk (ZMod 3) MuThree ⟨muThreeGen - 1, muThreeGen_sub_one_mem⟩ := by
  have h : counit (R := ZMod 3) muThreeGen = 1 := (MonoidAlgebra.isGroupLikeElem_of _).counit_eq_one
  simp only [Bialgebra.CotangentSpace.proj, LinearMap.coe_mk, AddHom.coe_mk, h, map_one]

/-- `ω_{μ₃}` is free of rank one: it is spanned by the
nonzero class of `[1] - 1`, as `[2] - 1 ≡ 2([1] - 1) mod I²`.
Catalogue: nt-def-cotangent-space-of-a-group-scheme. -/
theorem Bialgebra.finrank_cotangentSpace_muThree :
    Module.finrank (ZMod 3) (Bialgebra.CotangentSpace (ZMod 3) MuThree) = 1 := by
  set v := Bialgebra.CotangentSpace.mk (ZMod 3) MuThree ⟨muThreeGen - 1, muThreeGen_sub_one_mem⟩
  have hproj : ∀ a : MuThree,
      Bialgebra.CotangentSpace.proj (ZMod 3) MuThree a ∈ Submodule.span (ZMod 3) {v} := by
    intro a
    induction a using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | single g c =>
      have hc : MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : ZMod 3) := by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hc, map_smul]
      refine Submodule.smul_mem _ c ?_
      obtain ⟨g, rfl⟩ := Multiplicative.ofAdd.surjective g
      fin_cases g
      · have h1 : MonoidAlgebra.single (Multiplicative.ofAdd (0 : ZMod 3)) (1 : ZMod 3) = 1 := rfl
        have h2 := Bialgebra.CotangentSpace.proj_mul (ZMod 3) MuThree 1 1
        rw [mul_one, Bialgebra.counit_one, one_smul, left_eq_add] at h2
        show Bialgebra.CotangentSpace.proj _ _
          (MonoidAlgebra.single (Multiplicative.ofAdd (0 : ZMod 3)) 1) ∈ _
        rw [h1, h2]
        exact Submodule.zero_mem _
      · exact proj_muThreeGen ▸ Submodule.subset_span rfl
      · have h1 : MonoidAlgebra.single (Multiplicative.ofAdd (2 : ZMod 3)) (1 : ZMod 3) =
            muThreeGen * muThreeGen := by
          show _ = MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 3)) (1 : ZMod 3) *
            MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 3)) (1 : ZMod 3)
          rw [MonoidAlgebra.single_mul_single, mul_one]
          rfl
        have hε : counit (R := ZMod 3) muThreeGen = 1 :=
          (MonoidAlgebra.isGroupLikeElem_of _).counit_eq_one
        show Bialgebra.CotangentSpace.proj _ _
          (MonoidAlgebra.single (Multiplicative.ofAdd (2 : ZMod 3)) 1) ∈ _
        rw [h1, Bialgebra.CotangentSpace.proj_mul, hε, one_smul, proj_muThreeGen]
        exact Submodule.add_mem _ (Submodule.subset_span rfl) (Submodule.subset_span rfl)
  have htop : Submodule.span (ZMod 3) {v} = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ z
    have hx : counit (R := ZMod 3) (x : MuThree) = 0 := by
      have := x.2
      simpa only [Bialgebra.augmentationIdeal, RingHom.mem_ker, Bialgebra.counitAlgHom_apply]
        using this
    have : (Bialgebra.augmentationIdeal (ZMod 3) MuThree).toCotangent x =
        Bialgebra.CotangentSpace.proj (ZMod 3) MuThree x := by
      simp only [Bialgebra.CotangentSpace.proj, LinearMap.coe_mk, AddHom.coe_mk, hx, map_zero,
        sub_zero]
    rw [this]
    exact hproj x
  rw [← finrank_top, ← htop, finrank_span_singleton Bialgebra.cotangentSpace_muThree_ne_zero]

/-- `ω` of the trivial group `N = Spec R` (the Hopf algebra `A = R`) is zero: `I = ker(id) = 0`.
Catalogue: nt-def-cotangent-space-of-a-group-scheme. -/
theorem Bialgebra.cotangentSpace_self_eq_zero {R : Type u} [CommRing R]
    (z : Bialgebra.CotangentSpace R R) : z = 0 := by
  obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ z
  have hx : x = 0 := by
    have := x.2
    simp only [Bialgebra.augmentationIdeal, RingHom.mem_ker, Bialgebra.counitAlgHom_apply,
      CommSemiring.counit_apply] at this
    exact Subtype.ext this
  rw [hx, map_zero]

/-- `V(O_X) = G_a`: a `B`-point of `V(R)` is determined by, and can take, any value `b ∈ B`.
Catalogue: nt-not-n-as-the-vector-group-v-n. -/
theorem Module.vectorGroup_self_bijective {R : Type u} [CommRing R] (B : CommAlgCat.{u} R) :
    Function.Bijective fun t : (Module.vectorGroup R R).obj B =>
      (show Module.Dual R R →ₗ[R] B from t) LinearMap.id := by
  have key : ∀ (t : Module.Dual R R →ₗ[R] B) (y : Module.Dual R R),
      t y = y 1 • t LinearMap.id := by
    intro t y
    have hy : y = y 1 • LinearMap.id := LinearMap.ext_ring (by simp)
    conv_lhs => rw [hy]
    rw [map_smul]
  constructor
  · intro t t' h
    exact LinearMap.ext fun y => by rw [key t, key t']; exact congrArg _ h
  · intro b
    exact ⟨(Module.Dual.eval R R 1).smulRight b, by simp⟩

/-- `V(0)` is the trivial group: its only `B`-point is zero.
Catalogue: nt-not-n-as-the-vector-group-v-n. -/
theorem Module.vectorGroup_punit {R : Type u} [CommRing R] (B : CommAlgCat.{u} R)
    (t : (Module.vectorGroup R PUnit.{u + 1}).obj B) :
    (show Module.Dual R PUnit →ₗ[R] B from t) = 0 := by
  refine LinearMap.ext fun y => ?_
  have hy : y = 0 := LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero]; rfl
  rw [hy, map_zero, LinearMap.zero_apply]

/-- `(R, x ↦ xᵖ)` is a p-Lie algebra (the p-Lie algebra of `μ_p`).
Catalogue: nt-def-restricted-lie-algebra. -/
theorem PLieAlgebra.exists_frobenius (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime]
    [CharP R p] : ∃ (L : PLieAlgebra R p) (e : L.carrier ≃ₗ[R] R), ∀ v, e (L.pMap v) = e v ^ p :=
  ⟨{ carrier := ModuleCat.of R R
     finitePresentation := inferInstanceAs (Module.FinitePresentation R R)
     pMap :=
      { toFun x := frobenius R p x
        map_add' x y := map_add (frobenius R p) x y
        map_smul' r x := by simp } },
    LinearEquiv.refl R R, fun _ => rfl⟩

/-- Degenerate case: the zero p-Lie algebra (`V = 0`, `φ = 0`) is admitted over every `R` of
characteristic `p`.
Catalogue: nt-def-restricted-lie-algebra. -/
theorem PLieAlgebra.exists_subsingleton (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime]
    [CharP R p] : ∃ L : PLieAlgebra R p, Subsingleton L.carrier :=
  ⟨{ carrier := ModuleCat.of R PUnit.{u + 1}
     finitePresentation := Module.finitePresentation_of_projective R PUnit
     pMap := 0 }, inferInstanceAs (Subsingleton PUnit)⟩

/-- The p-Lie algebra `(𝔽₂, x ↦ x²)` of `μ₂` over `𝔽₂`: the line `Lie μ₂ = 𝔽₂ · d/dg` with the
`p`-th power map of derivations, which is the Frobenius `x ↦ x²` (Milne, ADT, p. 315). -/
abbrev PLieAlgebra.muTwo : PLieAlgebra (ZMod 2) 2 where
  carrier := ModuleCat.of (ZMod 2) (ZMod 2)
  finitePresentation := inferInstanceAs (Module.FinitePresentation (ZMod 2) (ZMod 2))
  pMap :=
    { toFun x := frobenius (ZMod 2) 2 x
      map_add' x y := map_add (frobenius (ZMod 2) 2) x y
      map_smul' r x := by simp }

namespace PLieAlgebra.AssociatedGroupScheme.MuTwoModel

/-- The coordinate ring `𝔽₂[ℤ/2]` of `μ₂` over `𝔽₂`. -/
abbrev MuTwo : Type := MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))

/-- The tangent vector of `μ₂` at the unit: the algebra map `[g] ↦ 1 + g ε` to the dual numbers. -/
def muTwoTangent : MuTwo →ₐ[ZMod 2] DualNumber (ZMod 2) :=
  MonoidAlgebra.lift (ZMod 2) (DualNumber (ZMod 2)) (Multiplicative (ZMod 2))
    { toFun g := TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr g.toAdd
      map_one' := by simp
      map_mul' g h := TrivSqZeroExt.ext (by simp) (by simp [add_comm]) }

/-- The `ε⁰`-part of the tangent vector is the counit. -/
theorem muTwoTangent_fst (x : MuTwo) :
    (muTwoTangent x).fst = counit (R := ZMod 2) x := by
  have h : (TrivSqZeroExt.fstHom (ZMod 2) (ZMod 2) (ZMod 2)).comp muTwoTangent =
      Bialgebra.counitAlgHom (ZMod 2) MuTwo := by
    apply MonoidAlgebra.algHom_ext
    · intro g
      simp [muTwoTangent]
    · exact Subsingleton.elim _ _
  exact AlgHom.congr_fun h x

/-- The derivation `D = d/dg : 𝔽₂[ℤ/2] → 𝔽₂`, `[g] ↦ g`, as an element of the dual. -/
def muTwoDer : WithConv (MuTwo →ₗ[ZMod 2] ZMod 2) :=
  WithConv.toConv ((TrivSqZeroExt.sndHom (ZMod 2) (ZMod 2)) ∘ₗ muTwoTangent.toLinearMap)

@[simp] theorem muTwoDer_single (g : Multiplicative (ZMod 2)) :
    muTwoDer (MonoidAlgebra.single g 1) = g.toAdd := by
  simp [muTwoDer, muTwoTangent]

/-- `D` is an `ε`-derivation. -/
theorem muTwoDer_mul (a b : MuTwo) :
    muTwoDer (a * b) =
      counit (R := ZMod 2) a * muTwoDer b + counit (R := ZMod 2) b * muTwoDer a := by
  simp only [muTwoDer, WithConv.ofConv_toConv, LinearMap.coe_comp, Function.comp_apply,
    AlgHom.toLinearMap_apply, map_mul, TrivSqZeroExt.sndHom_apply, TrivSqZeroExt.snd_mul,
    ← muTwoTangent_fst, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  ring

/-- Convolution is pointwise on the group-like basis elements `[g]`. -/
@[simp] theorem conv_apply_single (f f' : WithConv (MuTwo →ₗ[ZMod 2] ZMod 2))
    (g : Multiplicative (ZMod 2)) :
    (f * f') (MonoidAlgebra.single g 1) =
      f (MonoidAlgebra.single g 1) * f' (MonoidAlgebra.single g 1) := by
  rw [LinearMap.convMul_apply, ← MonoidAlgebra.of_apply,
    (MonoidAlgebra.isGroupLikeElem_of (R := ZMod 2) g).comul_eq_tmul_self]
  simp

/-- Two dual vectors agreeing on `[0]` and `[1]` are equal. -/
theorem dual_ext₂ {f f' : WithConv (MuTwo →ₗ[ZMod 2] ZMod 2)}
    (h0 : f (MonoidAlgebra.single 1 1) = f' (MonoidAlgebra.single 1 1))
    (h1 : f (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1) =
      f' (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1)) : f = f' := by
  apply WithConv.ext
  ext g
  obtain ⟨g, rfl⟩ := Multiplicative.ofAdd.surjective g
  fin_cases g
  exacts [h0, h1]

/-- `D² = D` in the convolution algebra. -/
theorem muTwoDer_sq : muTwoDer ^ 2 = muTwoDer := by
  apply dual_ext₂ <;> simp [pow_two]

/-- The linear map `V = 𝔽₂ → 𝔽₂[ℤ/2]^∨`, `v ↦ v D`. -/
def toDualLin : ZMod 2 →ₗ[ZMod 2] WithConv (MuTwo →ₗ[ZMod 2] ZMod 2) :=
  LinearMap.toSpanSingleton (ZMod 2) (WithConv (MuTwo →ₗ[ZMod 2] ZMod 2)) muTwoDer

/-- The algebra map `Sym V → 𝔽₂[ℤ/2]^∨` extending `v ↦ v D`. -/
def symToDual : SymmetricAlgebra (ZMod 2) PLieAlgebra.muTwo.carrier →ₐ[ZMod 2]
    WithConv (MuTwo →ₗ[ZMod 2] ZMod 2) :=
  SymmetricAlgebra.lift (toDualLin : PLieAlgebra.muTwo.carrier →ₗ[ZMod 2] _)

theorem symToDual_ι (v : ZMod 2) :
    symToDual (SymmetricAlgebra.ι (ZMod 2) PLieAlgebra.muTwo.carrier v) = v • muTwoDer := by
  rw [symToDual, SymmetricAlgebra.lift_ι_apply]
  rfl

theorem symToDual_rel (v : ZMod 2) :
    symToDual (SymmetricAlgebra.ι (ZMod 2) PLieAlgebra.muTwo.carrier v ^ 2 -
      SymmetricAlgebra.ι (ZMod 2) _ (PLieAlgebra.muTwo.pMap v)) = 0 := by
  rw [map_sub, map_pow, symToDual_ι, symToDual_ι, smul_pow, muTwoDer_sq]
  exact sub_self _

/-- The algebra map `u(V) → 𝔽₂[ℤ/2]^∨`, `x ↦ D`. -/
def toDual : PLieAlgebra.muTwo.RestrictedEnvelopingAlgebra →ₐ[ZMod 2]
    WithConv (MuTwo →ₗ[ZMod 2] ZMod 2) :=
  Ideal.Quotient.liftₐ _ symToDual fun a ha => by
    refine (RingHom.mem_ker).1 ((Ideal.span_le (I := RingHom.ker symToDual)).2 ?_ ha)
    rintro _ ⟨v, rfl⟩
    exact symToDual_rel v

theorem toDual_restrictedι (v : ZMod 2) :
    toDual (PLieAlgebra.muTwo.restrictedι v) = v • muTwoDer :=
  symToDual_ι v

/-- The generator `x ∈ u(V)`, the class of `1 ∈ V`. -/
def gen : PLieAlgebra.muTwo.RestrictedEnvelopingAlgebra :=
  PLieAlgebra.muTwo.restrictedι (1 : ZMod 2)

theorem restrictedι_eq_smul_gen (v : ZMod 2) : PLieAlgebra.muTwo.restrictedι v = v • gen := by
  have h := PLieAlgebra.muTwo.restrictedι.map_smul v (1 : ZMod 2)
  rwa [smul_eq_mul, mul_one] at h

/-- `x² = x` in `u(V)` (`φ(1) = 1`). -/
theorem gen_sq : gen ^ 2 = gen := by
  rw [gen, PLieAlgebra.restrictedι, LinearMap.comp_apply, AlgHom.toLinearMap_apply, ← map_pow]
  exact Ideal.Quotient.eq.2 (Ideal.subset_span ⟨(1 : ZMod 2), rfl⟩)

/-- Scalars act on `u(V)` through `algebraMap` (stated for the instance path of linear maps). -/
theorem smul_eq_algebraMap_mul (c : ZMod 2) (y : PLieAlgebra.muTwo.RestrictedEnvelopingAlgebra) :
    c • y = algebraMap (ZMod 2) _ c * y :=
  Algebra.smul_def c y

/-- The linear map `𝔽₂[ℤ/2]^∨ → u(V)`, `f ↦ f([0]) (1 - x) + f([1]) x`. -/
def ofDualLin : WithConv (MuTwo →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2]
    PLieAlgebra.muTwo.RestrictedEnvelopingAlgebra where
  toFun f := algebraMap (ZMod 2) _ (f (MonoidAlgebra.single 1 1)) * (1 - gen) +
    algebraMap (ZMod 2) _ (f (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1)) * gen
  map_add' f f' := by
    simp only [WithConv.ofConv_add, LinearMap.add_apply, map_add]
    ring
  map_smul' c f := by
    simp only [WithConv.ofConv_smul, LinearMap.smul_apply, smul_eq_mul, map_mul,
      RingHom.id_apply]
    rw [smul_eq_algebraMap_mul]
    ring

theorem ofDualLin_apply (f : WithConv (MuTwo →ₗ[ZMod 2] ZMod 2)) :
    ofDualLin f = algebraMap (ZMod 2) _ (f (MonoidAlgebra.single 1 1)) * (1 - gen) +
      algebraMap (ZMod 2) _ (f (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1)) * gen :=
  rfl

/-- The algebra map `𝔽₂[ℤ/2]^∨ → u(V)` (`1 - x` and `x` are the idempotents of `[0]`, `[1]`). -/
def ofDual : WithConv (MuTwo →ₗ[ZMod 2] ZMod 2) →ₐ[ZMod 2]
    PLieAlgebra.muTwo.RestrictedEnvelopingAlgebra :=
  AlgHom.ofLinearMap ofDualLin (by simp [ofDualLin_apply]) (by
    intro f f'
    simp only [ofDualLin_apply, conv_apply_single, map_mul]
    linear_combination
      (-(algebraMap (ZMod 2) _ (f (MonoidAlgebra.single 1 1)) -
          algebraMap (ZMod 2) _ (f (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1))) *
        (algebraMap (ZMod 2) _ (f' (MonoidAlgebra.single 1 1)) -
          algebraMap (ZMod 2) _ (f' (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1)))) *
        gen_sq)

theorem ofDual_apply (f : WithConv (MuTwo →ₗ[ZMod 2] ZMod 2)) : ofDual f = ofDualLin f := rfl

theorem toDual_comp_ofDual : toDual.comp ofDual = AlgHom.id (ZMod 2) _ := by
  ext1 f
  have hg : toDual gen = muTwoDer := by rw [gen, toDual_restrictedι, one_smul]
  apply dual_ext₂ <;>
    simp [ofDual_apply, ofDualLin_apply, hg, Algebra.algebraMap_eq_smul_one]

theorem ofDual_comp_toDual : ofDual.comp toDual = AlgHom.id (ZMod 2) _ := by
  apply Ideal.Quotient.algHom_ext
  apply SymmetricAlgebra.algHom_ext
  refine LinearMap.ext fun (v : ZMod 2) => ?_
  change ofDual (toDual (PLieAlgebra.muTwo.restrictedι v)) = PLieAlgebra.muTwo.restrictedι v
  rw [toDual_restrictedι, restrictedι_eq_smul_gen, map_smul, ofDual_apply, ofDualLin_apply]
  simp

/-- The Demazure–Gabriel isomorphism `u(V) ≅ 𝔽₂[ℤ/2]^∨` for `V = Lie μ₂`. -/
def dualEquiv : PLieAlgebra.muTwo.RestrictedEnvelopingAlgebra ≃ₐ[ZMod 2]
    WithConv (MuTwo →ₗ[ZMod 2] ZMod 2) :=
  AlgEquiv.ofAlgHom toDual ofDual toDual_comp_ofDual ofDual_comp_toDual

end PLieAlgebra.AssociatedGroupScheme.MuTwoModel

/-- `G(V) = μ₂ = Spec 𝔽₂[ℤ/2]` for the p-Lie algebra `V = (𝔽₂, x ↦ x²)` of `μ₂` over `𝔽₂`:
`𝔽₂[ℤ/2]` is a finite free Hopf algebra, `u(V) = 𝔽₂[x]/(x² - x) ≅ 𝔽₂[ℤ/2]^∨` by `x ↦ d/dg`, and
`d/dg` is an `ε`-derivation (Milne, ADT, p. 315, Proof of Proposition B.4). -/
def PLieAlgebra.AssociatedGroupScheme.muTwo : PLieAlgebra.muTwo.AssociatedGroupScheme where
  CoordRing := MuTwoModel.MuTwo
  finite := inferInstance
  projective := by
    have : Module.Free (ZMod 2) MuTwoModel.MuTwo :=
      .of_equiv (MonoidAlgebra.coeffLinearEquiv _).symm
    infer_instance
  dualEquiv := MuTwoModel.dualEquiv
  isDerivation v a b := by
    change MuTwoModel.toDual (PLieAlgebra.muTwo.restrictedι v) (a * b) =
      counit (R := ZMod 2) a * MuTwoModel.toDual (PLieAlgebra.muTwo.restrictedι v) b +
        counit (R := ZMod 2) b * MuTwoModel.toDual (PLieAlgebra.muTwo.restrictedι v) a
    rw [MuTwoModel.toDual_restrictedι]
    simp only [WithConv.ofConv_smul, LinearMap.smul_apply, smul_eq_mul, MuTwoModel.muTwoDer_mul]
    ring

/-- The identity of `𝔽₃[X]` is not a p-map: `φ(X v) = X³ φ(v)` forces `X³ = X`.
Catalogue: nt-def-restricted-lie-algebra. -/
theorem PLieAlgebra.not_pMap_eq_id (L : PLieAlgebra (ZMod 3)[X] 3)
    (e : L.carrier ≃ₗ[(ZMod 3)[X]] (ZMod 3)[X]) : ¬ ∀ v, e (L.pMap v) = e v := by
  intro h
  have h1 := h ((X : (ZMod 3)[X]) • e.symm 1)
  rw [LinearMap.map_smulₛₗ, map_smul, map_smul, h] at h1
  simp only [LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one, frobenius_def] at h1
  have := congrArg natDegree h1
  simp at this

variable {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p] {L : PLieAlgebra R p}

/-- Elements of `V` pair with `O_{G(V)}` as tangent vectors: they kill the constant `1`.
Catalogue: nt-con-finite-flat-group-scheme-g-v-of-height-1-associated-with-a-l. -/
theorem PLieAlgebra.AssociatedGroupScheme.dualEquiv_ι_one (G : L.AssociatedGroupScheme)
    (v : L.carrier) : G.dualEquiv (L.restrictedι v) 1 = 0 := by
  have h := G.isDerivation v 1 1
  simp only [mul_one, Bialgebra.counit_one, one_mul] at h
  linear_combination -h

/-- The p-map of `V` is the convolution `p`-th power on `O_{G(V)}^∨`: `D_vᵖ = D_{φ(v)}`.
Catalogue: nt-con-finite-flat-group-scheme-g-v-of-height-1-associated-with-a-l. -/
theorem PLieAlgebra.AssociatedGroupScheme.dualEquiv_ι_pow (G : L.AssociatedGroupScheme)
    (v : L.carrier) :
    G.dualEquiv (L.restrictedι v) ^ p = G.dualEquiv (L.restrictedι (L.pMap v)) := by
  rw [← map_pow]
  congr 1
  simp only [PLieAlgebra.restrictedι, LinearMap.coe_comp, Function.comp_apply,
    AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, ← map_pow]
  exact Ideal.Quotient.eq.2 (Ideal.subset_span ⟨v, rfl⟩)

/-- `1 ∈ u(V)` corresponds to the counit `ε`, the unit of the convolution algebra `O_{G(V)}^∨`.
Catalogue: nt-con-finite-flat-group-scheme-g-v-of-height-1-associated-with-a-l. -/
theorem PLieAlgebra.AssociatedGroupScheme.dualEquiv_one (G : L.AssociatedGroupScheme)
    (a : G.CoordRing) : G.dualEquiv 1 a = counit (R := R) a := by
  rw [map_one]
  rfl

/-- Rank at the source example: every `G(V)` for `V = Lie μ₂ = (𝔽₂, x ↦ x²)` has rank
`p^{rank V} = 2` over `𝔽₂`, since `O_{G(V)}^∨ ≅ u(V) ≅ 𝔽₂[ℤ/2]^∨` (so the trivial Hopf algebra
`A = 𝔽₂` is excluded).
Catalogue: nt-con-finite-flat-group-scheme-g-v-of-height-1-associated-with-a-l. -/
theorem PLieAlgebra.AssociatedGroupScheme.finrank_coordRing_muTwo
    (G : PLieAlgebra.muTwo.AssociatedGroupScheme) :
    Module.finrank (ZMod 2) G.CoordRing = 2 := by
  let e : Module.Dual (ZMod 2) G.CoordRing ≃ₗ[ZMod 2]
      Module.Dual (ZMod 2) PLieAlgebra.AssociatedGroupScheme.MuTwoModel.MuTwo :=
    (WithConv.linearEquiv (ZMod 2) _).symm ≪≫ₗ G.dualEquiv.symm.toLinearEquiv ≪≫ₗ
      PLieAlgebra.AssociatedGroupScheme.MuTwoModel.dualEquiv.toLinearEquiv ≪≫ₗ
      WithConv.linearEquiv (ZMod 2) _
  have h := e.finrank_eq
  rw [Subspace.dual_finrank_eq, Subspace.dual_finrank_eq] at h
  rw [h, (MonoidAlgebra.coeffLinearEquiv (ZMod 2)).finrank_eq, Module.finrank_finsupp_self]
  rfl

/-- Degenerate case `V = 0`: `G(0)` is the trivial group, `R → O_{G(0)}` is bijective. Here
`u(0) = R`, so every `f ∈ A^∨` is `f(1) ε`, and `A` projective makes `a - ε(a)` zero.
Catalogue: nt-con-finite-flat-group-scheme-g-v-of-height-1-associated-with-a-l. -/
theorem PLieAlgebra.AssociatedGroupScheme.bijective_algebraMap_of_subsingleton
    [Subsingleton L.carrier] (G : L.AssociatedGroupScheme) :
    Function.Bijective (algebraMap R G.CoordRing) := by
  have hu : ∀ x : L.RestrictedEnvelopingAlgebra, ∃ r : R, algebraMap R _ r = x := by
    intro x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction s using SymmetricAlgebra.induction with
    | algebraMap r => exact ⟨r, rfl⟩
    | ι v => exact ⟨0, by rw [Subsingleton.elim v 0, map_zero, map_zero, map_zero]⟩
    | mul a b ha hb =>
      obtain ⟨r, hr⟩ := ha
      obtain ⟨r', hr'⟩ := hb
      exact ⟨r * r', by rw [map_mul, map_mul, hr, hr']⟩
    | add a b ha hb =>
      obtain ⟨r, hr⟩ := ha
      obtain ⟨r', hr'⟩ := hb
      exact ⟨r + r', by rw [map_add, map_add, hr, hr']⟩
  have hf : ∀ (f : G.CoordRing →ₗ[R] R) (a : G.CoordRing), f a = f 1 * counit (R := R) a := by
    intro f
    obtain ⟨r, hr⟩ := hu (G.dualEquiv.symm (WithConv.toConv f))
    have hf' : WithConv.toConv f = algebraMap R _ r := by
      rw [← G.dualEquiv.commutes, hr, AlgEquiv.apply_symm_apply]
    have key : ∀ a, f a = r * counit (R := R) a := by
      intro a
      have := congrArg (fun g : WithConv (G.CoordRing →ₗ[R] R) => g a) hf'
      simpa [Algebra.algebraMap_eq_smul_one] using this
    intro a
    rw [key, key 1, Bialgebra.counit_one, mul_one]
  have hε : ∀ r : R, counit (R := R) (algebraMap R G.CoordRing r) = r := fun r =>
    (Bialgebra.counitAlgHom R G.CoordRing).commutes r
  refine ⟨Function.LeftInverse.injective hε, fun a => ⟨counit (R := R) a, ?_⟩⟩
  have := G.projective
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff R]
  intro f
  rw [hf, map_sub, hε, sub_self, mul_zero]

/-- `λ(N)` is a homomorphism: `λ(gh) = λ(g) + λ(h)` (as `gh - 1 ≡ (g - 1) + (h - 1) mod I²`).
Catalogue: nt-con-the-canonical-map-n-n-d-n. -/
theorem HopfAlgebra.cartierDualToCotangent_mul {R A : Type u} [CommRing R] [CommRing A]
    [HopfAlgebra R A] (g h : GroupLike R A) :
    HopfAlgebra.cartierDualToCotangent R A (Additive.ofMul (g * h)) =
      HopfAlgebra.cartierDualToCotangent R A (Additive.ofMul g) +
        HopfAlgebra.cartierDualToCotangent R A (Additive.ofMul h) := by
  have hg : (g : A) - 1 ∈ Bialgebra.augmentationIdeal R A := by
    simp [Bialgebra.augmentationIdeal, RingHom.mem_ker]
  have hh : (h : A) - 1 ∈ Bialgebra.augmentationIdeal R A := by
    simp [Bialgebra.augmentationIdeal, RingHom.mem_ker]
  simp only [HopfAlgebra.cartierDualToCotangent, Bialgebra.CotangentSpace.mk, ← map_add]
  rw [Ideal.toCotangent_eq, pow_two]
  convert Ideal.mul_mem_mul hg hh using 1
  simp only [Submodule.coe_add, toMul_ofMul, GroupLike.val_mul]
  ring

/-- Sign of `λ`: for `μ₃`, `λ([1])` is the class of `[1] - 1`, on which the tangent vector `d/dg`
takes the value `+1` (a character `1 + t` restricts to `t`, not `-t`).
Catalogue: nt-con-the-canonical-map-n-n-d-n. -/
theorem HopfAlgebra.cartierDualToCotangent_muThree :
    ∃ x : Bialgebra.augmentationIdeal (ZMod 3) MuThree,
      HopfAlgebra.cartierDualToCotangent (ZMod 3) MuThree (Additive.ofMul muThreeGroupLike) =
        Bialgebra.CotangentSpace.mk _ _ x ∧ (muThreeTangent x).snd = 1 :=
  ⟨⟨muThreeGen - 1, muThreeGen_sub_one_mem⟩, rfl, by
    show (muThreeTangent (muThreeGen - 1)).snd = 1
    rw [muThreeTangent_gen_sub_one]
    rfl⟩

/-- A character `g` of `N` gives the character `1 ⊗ g` of `N_B`. -/
theorem isGroupLikeElem_one_tmul {R A : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A]
    (B : Type u) [CommRing B] [Algebra R B] {g : A} (hg : IsGroupLikeElem R g) :
    IsGroupLikeElem B ((1 : B) ⊗ₜ[R] g) where
  counit_eq_one := by
    rw [counit_tmul, CommSemiring.counit_apply, hg.counit_eq_one, one_smul]
  comul_eq_tmul_self := by
    rw [comul_tmul, CommSemiring.comul_apply, hg.comul_eq_tmul_self,
      AlgebraTensorModule.tensorTensorTensorComm_tmul]

/-- `λ(N)` is additive on `B`-points: `λ(gh) = λ(g) + λ(h)` for characters `g, h` of `N_B`.
Catalogue: nt-con-the-canonical-map-n-n-d-n. -/
theorem HopfAlgebra.cartierDualToVectorGroup_mul {R A : Type u} [CommRing R] [CommRing A]
    [HopfAlgebra R A] (B : CommAlgCat.{u} R) (g h : GroupLike B (B ⊗[R] A)) :
    (HopfAlgebra.cartierDualToVectorGroup R A).app B
        (show (HopfAlgebra.cartierDualPoints R A).obj B from Additive.ofMul (g * h)) =
      (HopfAlgebra.cartierDualToVectorGroup R A).app B
          (show (HopfAlgebra.cartierDualPoints R A).obj B from Additive.ofMul g) +
        (HopfAlgebra.cartierDualToVectorGroup R A).app B
          (show (HopfAlgebra.cartierDualPoints R A).obj B from Additive.ofMul h) :=
  map_add _ _ _

/-- On the base change `1 ⊗ g` of an `R`-point `g` of `N^D`, `λ(N)` is the point
`y ↦ y(λ(N)(g))` of `V(ω_N)`: the bundled map extends the `R`-points map.
Catalogue: nt-con-the-canonical-map-n-n-d-n. -/
theorem HopfAlgebra.cartierDualToVectorGroup_one_tmul {R A : Type u} [CommRing R] [CommRing A]
    [HopfAlgebra R A] (B : CommAlgCat.{u} R) (g : GroupLike R A)
    (y : Module.Dual R (Bialgebra.CotangentSpace R A)) :
    (show Module.Dual R (Bialgebra.CotangentSpace R A) →ₗ[R] B from
      (HopfAlgebra.cartierDualToVectorGroup R A).app B
        (show (HopfAlgebra.cartierDualPoints R A).obj B from
          Additive.ofMul ⟨(1 : B) ⊗ₜ[R] (g : A), isGroupLikeElem_one_tmul B g.2⟩)) y =
      algebraMap R B (y (HopfAlgebra.cartierDualToCotangent R A (Additive.ofMul g))) := by
  have hπ : Bialgebra.CotangentSpace.proj R A g =
      HopfAlgebra.cartierDualToCotangent R A (Additive.ofMul g) := by
    simp only [Bialgebra.CotangentSpace.proj, LinearMap.coe_mk, AddHom.coe_mk,
      g.2.counit_eq_one, map_one]
    rfl
  change AlgebraTensorModule.rid R B B (LinearMap.baseChange B _ ((1 : B) ⊗ₜ[R] (g : A))) = _
  rw [LinearMap.baseChange_tmul, AlgebraTensorModule.rid_tmul, LinearMap.comp_apply, hπ,
    Algebra.smul_def, mul_one]

/-- Sign of `λ` on `B`-points, for `μ₃` and `B = 𝔽₃`: at the character `1 ⊗ [1]`, `λ(μ₃)` takes the
value `+1` (not `-1`) on a covector `y` with `y([[1] - 1]) = 1`.
Catalogue: nt-con-the-canonical-map-n-n-d-n. -/
theorem HopfAlgebra.cartierDualToVectorGroup_muThree :
    ∃ y : Module.Dual (ZMod 3) (Bialgebra.CotangentSpace (ZMod 3) MuThree),
      y (Bialgebra.CotangentSpace.mk _ _ ⟨muThreeGen - 1, muThreeGen_sub_one_mem⟩) = 1 ∧
      (show Module.Dual (ZMod 3) (Bialgebra.CotangentSpace (ZMod 3) MuThree) →ₗ[ZMod 3] ZMod 3 from
        (HopfAlgebra.cartierDualToVectorGroup (ZMod 3) MuThree).app
          (CommAlgCat.of (ZMod 3) (ZMod 3))
          (show (HopfAlgebra.cartierDualPoints (ZMod 3) MuThree).obj
              (CommAlgCat.of (ZMod 3) (ZMod 3)) from
            Additive.ofMul ⟨(1 : ZMod 3) ⊗ₜ[ZMod 3] muThreeGen,
              isGroupLikeElem_one_tmul (ZMod 3) muThreeGroupLike.2⟩)) y = 1 := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero (ZMod 3)
    Bialgebra.cotangentSpace_muThree_ne_zero
  set y := (φ (Bialgebra.CotangentSpace.mk _ _ ⟨muThreeGen - 1, muThreeGen_sub_one_mem⟩))⁻¹ • φ
  have hy : y (Bialgebra.CotangentSpace.mk _ _ ⟨muThreeGen - 1, muThreeGen_sub_one_mem⟩) = 1 := by
    rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hφ]
  refine ⟨y, hy, ?_⟩
  change AlgebraTensorModule.rid (ZMod 3) (ZMod 3) (ZMod 3)
    (LinearMap.baseChange (ZMod 3) _ ((1 : ZMod 3) ⊗ₜ[ZMod 3] muThreeGen)) = 1
  rw [LinearMap.baseChange_tmul, AlgebraTensorModule.rid_tmul, LinearMap.comp_apply,
    proj_muThreeGen, smul_eq_mul, mul_one]
  exact hy

/-- Degenerate case: for the trivial group `N = Spec R` (the Hopf algebra `A = R`), `ω_N = 0`, so
`λ(N)` is zero on `B`-points for every `B`.
Catalogue: nt-con-the-canonical-map-n-n-d-n. -/
theorem HopfAlgebra.cartierDualToVectorGroup_self {R : Type u} [CommRing R]
    (B : CommAlgCat.{u} R) (g : (HopfAlgebra.cartierDualPoints R R).obj B) :
    (HopfAlgebra.cartierDualToVectorGroup R R).app B g = 0 := by
  refine LinearMap.ext fun y => ?_
  have h : y ∘ₗ Bialgebra.CotangentSpace.proj R R = 0 := LinearMap.ext fun a => by
    rw [LinearMap.comp_apply, Bialgebra.cotangentSpace_self_eq_zero
      (Bialgebra.CotangentSpace.proj R R a), map_zero, LinearMap.zero_apply]
  change AlgebraTensorModule.rid R B B
    (LinearMap.baseChange B (y ∘ₗ Bialgebra.CotangentSpace.proj R R) g.toMul.1) = 0
  rw [h, LinearMap.baseChange_zero, LinearMap.zero_apply, map_zero]

/-- The transpose `ψ = id` of `φ₀` for `μ₃` (the Frobenius of `𝔽₃` is the identity). -/
def psiMuThree : Module.Dual (ZMod 3) (ZMod 3) →ₛₗ[frobenius (ZMod 3) 3]
    Module.Dual (ZMod 3) (ZMod 3) where
  toFun y := y
  map_add' _ _ := rfl
  map_smul' r y := by rw [ZMod.frobenius_zmod]; rfl

/-- The `𝔽₃[X]`-point `y ↦ y(1) b` of `V(𝔽₃)`. -/
def pointOf (b : (ZMod 3)[X]) : Module.Dual (ZMod 3) (ZMod 3) →ₗ[ZMod 3] (ZMod 3)[X] :=
  (Module.Dual.eval (ZMod 3) (ZMod 3) 1).smulRight b

/-- `φ = φ₀ - φ₁` on the point `b` of `V(𝔽₃)` for `μ₃`: `b ↦ b - b³` (Verschiebung part minus
Frobenius part).
Catalogue: nt-con-the-map-0-1-n-n-p. -/
theorem Module.vectorGroupPhi_muThree (b : (ZMod 3)[X]) :
    Module.vectorGroupPhi (ZMod 3) (ZMod 3) 3 psiMuThree (CommAlgCat.of (ZMod 3) (ZMod 3)[X])
      (pointOf b) LinearMap.id = b - b ^ 3 := by
  simp [Module.vectorGroupPhi, Module.vectorGroupPhiZero, Module.vectorGroupRelFrobenius,
    psiMuThree, pointOf]

/-- The relative Frobenius `φ₁` of `V(𝔽₃)` is `b ↦ b³` on points.
Catalogue: nt-con-the-map-0-1-n-n-p. -/
theorem Module.vectorGroupRelFrobenius_apply (b : (ZMod 3)[X]) :
    Module.vectorGroupRelFrobenius (ZMod 3) (ZMod 3) 3 (CommAlgCat.of (ZMod 3) (ZMod 3)[X])
      (pointOf b) LinearMap.id = b ^ 3 := by
  simp [Module.vectorGroupRelFrobenius, pointOf]

/-- `φ₁` is the library's relative Frobenius `ϕ¹_{V(M)/R}` of the functor `V(M)` on `B`-points:
`Module.vectorGroupRelFrobenius` agrees with `AlgebraicGeometry.FunctorOfPoints.relativeFrobenius`.
Catalogue: nt-con-the-map-0-1-n-n-p. -/
theorem Module.vectorGroupRelFrobenius_eq_relativeFrobenius (R : Type u) [CommRing R]
    (M : Type u) [AddCommGroup M] [Module R M] (p : ℕ) [Fact p.Prime] [CharP R p]
    (B : CommAlgCat.{u} R) (t : Module.Dual R M →ₗ[R] B) (y : Module.Dual R M) :
    (show Module.Dual R M →ₗ[R] _ from
      (AlgebraicGeometry.FunctorOfPoints.relativeFrobenius p (CharP.cast_eq_zero R p) 1
        (Module.vectorGroup R M)).app B t) y =
      Module.vectorGroupRelFrobenius R M p B t y := by
  show (t y) ^ p ^ 1 = (t y) ^ p
  rw [pow_one]

/-- Degenerate case `ψ = 0` (the `α_p` case, Milne, ADT, Remark 5.5): `φ₀ = 0`, so `φ = -φ₁` on
points.
Catalogue: nt-con-the-map-0-1-n-n-p. -/
theorem Module.vectorGroupPhi_zero_apply (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M]
    [Module R M] (p : ℕ) [Fact p.Prime] [CharP R p] (B : CommAlgCat.{u} R)
    (t : Module.Dual R M →ₗ[R] B) (y : Module.Dual R M) :
    Module.vectorGroupPhi R M p 0 B t y = -(t y ^ p) := by
  simp only [Module.vectorGroupPhi, Module.vectorGroupPhiZero, Module.vectorGroupRelFrobenius,
    AddMonoidHom.sub_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk, LinearMap.sub_apply,
    LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, map_zero, zero_sub]

/-- For `(𝔽₃, φ₀ = id)` the recovered group is `ℤ/3 = μ₃^D`: the point `1` lies in it.
Catalogue: nt-con-recovering-n-from-the-pair-n-0. -/
theorem Module.vectorGroupPhiKernel_muThree_one :
    ∃ s : (Module.vectorGroupPhiKernel (ZMod 3) (ZMod 3) 3 psiMuThree).obj
      (CommAlgCat.of (ZMod 3) (ZMod 3)[X]), s.1 = pointOf 1 := by
  refine ⟨⟨pointOf 1, ?_⟩, rfl⟩
  rw [AddMonoidHom.mem_ker]
  ext y
  simp [Module.vectorGroupPhi, Module.vectorGroupPhiZero, Module.vectorGroupRelFrobenius,
    psiMuThree, pointOf, smul_pow, ZMod.pow_card]

/-- For `(𝔽₃, φ₀ = id)` the point `X` (with `X³ ≠ X`) is not in the recovered group `ℤ/3`.
Catalogue: nt-con-recovering-n-from-the-pair-n-0. -/
theorem Module.vectorGroupPhiKernel_muThree_X
    (s : (Module.vectorGroupPhiKernel (ZMod 3) (ZMod 3) 3 psiMuThree).obj
      (CommAlgCat.of (ZMod 3) (ZMod 3)[X])) : s.1 ≠ pointOf X := by
  intro hs
  have hmem := s.2
  rw [hs, AddMonoidHom.mem_ker] at hmem
  have h := DFunLike.congr_fun hmem LinearMap.id
  simp [Module.vectorGroupPhi, Module.vectorGroupPhiZero, Module.vectorGroupRelFrobenius,
    psiMuThree, pointOf, sub_eq_zero] at h
  have := congrArg natDegree h
  simp at this

/-- Degenerate case `ψ = 0` (the recovered group is `α_p`, Milne, ADT, Remark 5.5): a
`B`-point `t` of `V(M)` lies in `Ker(φ₀ - φ₁)` iff `t(y)ᵖ = 0` for every `y`.
Catalogue: nt-con-recovering-n-from-the-pair-n-0. -/
theorem Module.mem_ker_vectorGroupPhi_zero (R : Type u) [CommRing R] (M : Type u)
    [AddCommGroup M] [Module R M] (p : ℕ) [Fact p.Prime] [CharP R p] (B : CommAlgCat.{u} R)
    (t : Module.Dual R M →ₗ[R] B) :
    t ∈ (Module.vectorGroupPhi R M p 0 B).ker ↔ ∀ y, t y ^ p = 0 := by
  rw [AddMonoidHom.mem_ker, LinearMap.ext_iff]
  refine forall_congr' fun y => ?_
  simp only [Module.vectorGroupPhi, Module.vectorGroupPhiZero, Module.vectorGroupRelFrobenius,
    AddMonoidHom.sub_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk, LinearMap.sub_apply,
    LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, map_zero, zero_sub, neg_eq_zero]
