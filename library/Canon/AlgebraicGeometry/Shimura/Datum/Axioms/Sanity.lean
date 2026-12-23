import Canon.AlgebraicGeometry.Shimura.Datum.Axioms
import Mathlib.RingTheory.Complex
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.LinearAlgebra.Countable
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Topology.Instances.ZMod

noncomputable section

open CategoryTheory MeasureTheory TensorProduct
open scoped ENNReal

namespace ShimuraDatum.AxiomsSanity

open ShimuraDatum DeligneHom

open AlgebraicGeometry.AffineGroupScheme (lieAlgebra)

/-- The trivial homomorphism `h = 1 : 𝕊 → G_ℝ`. -/
def trivialHom (G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}) : DeligneHom G where
  hom :=
    { app := fun _ => GrpCat.ofHom 1
      naturality := fun _ _ f => GrpCat.hom_ext (MonoidHom.ext fun _ =>
        (map_one ((restrictScalarsReal ⋙ G).map f).hom).symm) }

/-- The additive group `𝔾_a` over `ℚ`, `R ↦ R` (written multiplicatively). -/
def Ga : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} where
  obj R := GrpCat.of (Multiplicative R)
  map f := GrpCat.ofHom (AddMonoidHom.toMultiplicative f.hom.toRingHom.toAddMonoidHom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `1 • x = x` on `Lie(G)`. -/
theorem lieAlgebra_one_smul {k : Type} [CommRing k] (G : CommAlgCat.{0} k ⥤ GrpCat.{0})
    (x : lieAlgebra G) : (1 : k) • x = x := by
  have e : CommAlgCat.ofHom (TrivSqZeroExt.map ((1 : k) • LinearMap.id (R := k) (M := k))) =
      𝟙 (CommAlgCat.of k (DualNumber k)) := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro y
    ext <;> simp
  apply Subtype.ext
  change (G.map (CommAlgCat.ofHom (TrivSqZeroExt.map ((1 : k) • LinearMap.id (R := k)
    (M := k))))).hom x.1 = x.1
  rw [e, G.map_id]
  rfl

/-- `c • 1 = 1` on `Lie(G)`. -/
theorem lieAlgebra_smul_one {k : Type} [CommRing k] (G : CommAlgCat.{0} k ⥤ GrpCat.{0}) (c : k) :
    c • (1 : lieAlgebra G) = 1 :=
  Subtype.ext (map_one _)

/-- SV1 holds for the trivial `h` on any `G`: all of `Lie(G)_ℂ` has weight `1`.
Catalogue: nt-def-axioms-sv1-sv2-sv3-for-a-homomorphism-h-s-g-r. -/
theorem sv1_trivialHom (G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}) : (trivialHom G).SV1 := by
  intro x
  have hc : ∀ t, ((CommAlgCat.restrictScalarsAlgebraMap ℚ ℂ ⋙ G).map
      (CommAlgCat.ofHom (Algebra.ofId ℂ (DualNumber ℂ)))).hom ((trivialHom G).complex t) = 1 :=
    fun _ => map_one _
  refine ⟨1, x, 1, fun t => ?_, fun t => ?_, fun t => ?_, by simp⟩
  · rw [hc, one_mul, inv_one, mul_one, lieAlgebra_smul_one]
  · rw [hc, one_mul, inv_one, mul_one, MonoidHom.one_apply, Units.val_one, lieAlgebra_one_smul]
  · rw [hc, one_mul, inv_one, mul_one, lieAlgebra_smul_one]

/-- SV1 holds for every `h` when the points of `G` are commutative: `Ad` is trivial, so all of
`Lie(G)_ℂ` has weight `1`.
Catalogue: nt-def-axioms-sv1-sv2-sv3-for-a-homomorphism-h-s-g-r. -/
theorem sv1_of_comm {G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}}
    (hG : ∀ R (a b : G.obj R), a * b = b * a) (h : DeligneHom G) : h.SV1 := by
  intro x
  refine ⟨1, x, 1, fun t => ?_, fun t => ?_, fun t => ?_, by simp⟩
  · rw [lieAlgebra_smul_one]
    simp
  · rw [MonoidHom.one_apply, Units.val_one, lieAlgebra_one_smul, hG _ _ x.1,
      mul_inv_cancel_right]
  · rw [lieAlgebra_smul_one]
    simp

/-- SV2 fails for `G = G^ad = 𝔾_a`: `𝔾_a(ℝ) = ℝ` is not compact, so no involution is Cartan.
Catalogue: nt-def-axioms-sv1-sv2-sv3-for-a-homomorphism-h-s-g-r. -/
theorem not_sv2_Ga : ¬ (trivialHom Ga).SV2 (𝟙 Ga) := by
  intro h
  obtain ⟨-, hc⟩ := h
  let c : (restrictScalarsReal ⋙ Ga) ⋙ forget GrpCat ⟶ forget (CommAlgCat.{0} ℝ) :=
    { app := fun _ => TypeCat.ofHom fun x => Multiplicative.toAdd x
      naturality := fun _ _ _ => rfl }
  have hK := hc.image (continuous_apply c)
  have hcomm : ∀ a b : Multiplicative ℂ, a * b * a⁻¹ = b := fun a b => mul_inv_cancel_comm a b
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨n, hn⟩ := exists_nat_gt r
  refine absurd (@hr (n : ℂ) ⟨_, ⟨Multiplicative.ofAdd (n : ℂ), ?_, rfl⟩, rfl⟩) ?_
  · change Multiplicative.ofAdd ((starRingEnd ℂ) (n : ℂ)) = _
    rw [Complex.conj_natCast]
    exact (hcomm _ _).symm
  · rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_natCast]
    exact not_le.2 hn

/-- SV3 fails for the trivial `h` on a nontrivial affine `G = G^ad`: `G` itself is a `ℚ`-factor
on which `h` is trivial.
Catalogue: nt-def-axioms-sv1-sv2-sv3-for-a-homomorphism-h-s-g-r. -/
theorem not_sv3_trivialHom (G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0})
    [(G ⋙ forget GrpCat).IsCorepresentable] (R : CommAlgCat.{0} ℚ) [Nontrivial (G.obj R)] :
    ¬ (trivialHom G).SV3 (𝟙 G) := by
  intro h
  have := h G (𝟙 G) inferInstance (fun R y => ⟨R, 𝟙 R,
    RingHom.FaithfullyFlat.of_bijective Function.bijective_id, RingHom.FinitePresentation.id _, y,
    by simp⟩) (fun _ _ => rfl) R
  exact false_of_nontrivial_of_subsingleton (G.obj R)

/-- The trivial group over `ℚ`, `R ↦ 1`. -/
abbrev trivQ : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} := (Functor.const _).obj (GrpCat.of PUnit)

/-- SV2 holds for the trivial `h` on the trivial group `G = G^ad`: the identity is an involution
and the twisted real form is a point, hence compact.
Catalogue: nt-def-axioms-sv1-sv2-sv3-for-a-homomorphism-h-s-g-r. -/
theorem sv2_triv : (trivialHom trivQ).SV2 (𝟙 trivQ) := by
  refine ⟨?_, (Set.Subsingleton.image (fun _ _ _ _ => rfl) _).isCompact⟩
  exact NatTrans.ext (funext fun _ => GrpCat.hom_ext (MonoidHom.ext fun _ => rfl))

/-- SV3 holds for the trivial `h` on the trivial group `G = G^ad`: an affine fppf quotient `H` of
the trivial group is trivial, since `H(R) → H(S)` is injective for faithfully flat `R → S`.
Catalogue: nt-def-axioms-sv1-sv2-sv3-for-a-homomorphism-h-s-g-r. -/
theorem sv3_triv : (trivialHom trivQ).SV3 (𝟙 trivQ) := by
  intro H π hH hsurj _ R
  obtain ⟨A, ⟨e⟩⟩ := hH.has_corepresentation
  refine ⟨fun y₁ y₂ => ?_⟩
  have key : ∀ y : H.obj R, y = 1 := by
    intro y
    obtain ⟨S, f, hf, -, g, hg⟩ := hsurj R y
    have h1 : (H.map f).hom y = (H.map f).hom 1 := by
      rw [← hg, map_one, show g = 1 from rfl, map_one]
    have hinj : Function.Injective (H.map f).hom := by
      intro a b hab
      apply e.homEquiv.symm.injective
      apply CommAlgCat.hom_ext
      apply AlgHom.ext
      intro x
      apply hf.injective
      have ha := e.homEquiv_symm_comp a f
      have hb := e.homEquiv_symm_comp b f
      have : e.homEquiv.symm ((H ⋙ forget GrpCat).map f a) =
          e.homEquiv.symm ((H ⋙ forget GrpCat).map f b) := by
        simp only [Functor.comp_map]
        exact congrArg _ hab
      rw [← ha, ← hb] at this
      exact congrArg (fun k : A ⟶ S => k.hom x) this
    exact hinj h1
  rw [key y₁, key y₂]

/-- `z ⊗ r ↦ Re(z) r` on `ℂ ⊗_ℝ A`. -/
def reTensor (A : Type) [CommRing A] [Algebra ℝ A] : ℂ ⊗[ℝ] A →ₗ[ℝ] A :=
  TensorProduct.lift ((LinearMap.lsmul ℝ A).comp Complex.reLm)

/-- `z ⊗ r ↦ Im(z) r` on `ℂ ⊗_ℝ A`. -/
def imTensor (A : Type) [CommRing A] [Algebra ℝ A] : ℂ ⊗[ℝ] A →ₗ[ℝ] A :=
  TensorProduct.lift ((LinearMap.lsmul ℝ A).comp Complex.imLm)

theorem reTensor_apply {A : Type} [CommRing A] [Algebra ℝ A] (a b : A) :
    reTensor A ((1 : ℂ) ⊗ₜ a + Complex.I ⊗ₜ b) = a := by
  simp [reTensor]

theorem imTensor_apply {A : Type} [CommRing A] [Algebra ℝ A] (a b : A) :
    imTensor A ((1 : ℂ) ⊗ₜ a + Complex.I ⊗ₜ b) = b := by
  simp [imTensor]

theorem one_tmul_add_I_tmul_mul {A : Type} [CommRing A] [Algebra ℝ A] (a b c d : A) :
    ((1 : ℂ) ⊗ₜ[ℝ] a + Complex.I ⊗ₜ b) * ((1 : ℂ) ⊗ₜ c + Complex.I ⊗ₜ d) =
      (1 : ℂ) ⊗ₜ (a * c - b * d) + Complex.I ⊗ₜ (a * d + b * c) := by
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    Complex.I_mul_I, tmul_sub, tmul_add, neg_tmul]
  abel

/-- The norm `N : ℂ ⊗_ℝ A → A`, `1 ⊗ a + i ⊗ b ↦ a² + b²`. -/
def normTensor (A : Type) [CommRing A] [Algebra ℝ A] : ℂ ⊗[ℝ] A →* A where
  toFun x := reTensor A x * reTensor A x + imTensor A x * imTensor A x
  map_one' := by
    have h : (1 : ℂ ⊗[ℝ] A) = (1 : ℂ) ⊗ₜ 1 + Complex.I ⊗ₜ 0 := by
      rw [tmul_zero, add_zero]; rfl
    rw [h, reTensor_apply, imTensor_apply]; ring
  map_mul' x y := by
    obtain ⟨a, b, rfl⟩ := exists_eq_one_tmul_add_I_tmul x
    obtain ⟨c, d, rfl⟩ := exists_eq_one_tmul_add_I_tmul y
    simp only [one_tmul_add_I_tmul_mul, reTensor_apply, imTensor_apply]
    ring

theorem normTensor_map {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    (f : A →ₐ[ℝ] B) (x : ℂ ⊗[ℝ] A) :
    normTensor B (Algebra.TensorProduct.map (AlgHom.id ℝ ℂ) f x) = f (normTensor A x) := by
  obtain ⟨a, b, rfl⟩ := exists_eq_one_tmul_add_I_tmul x
  rw [map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    AlgHom.id_apply]
  simp only [normTensor, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [reTensor_apply, imTensor_apply, reTensor_apply, imTensor_apply, map_add, map_mul, map_mul]

/-- `Aˣ` acting on `𝔾_a(A) = A` by multiplication. -/
def unitsMulAut (A : Type) [CommRing A] : Aˣ →* MulAut (Multiplicative A) where
  toFun u :=
    { toFun x := .ofAdd ((u : A) * x.toAdd)
      invFun x := .ofAdd (((u⁻¹ : Aˣ) : A) * x.toAdd)
      left_inv x := by simp
      right_inv x := by simp
      map_mul' x y := by simp [mul_add] }
  map_one' := by ext; simp
  map_mul' u v := by ext; simp [mul_assoc]

theorem unitsMulAut_apply {A : Type} [CommRing A] (u : Aˣ) (x : Multiplicative A) :
    unitsMulAut A u x = .ofAdd ((u : A) * x.toAdd) := rfl

/-- The affine group `𝔾_a ⋊ 𝔾_m` over `ℚ`, `(u, s)(u', s') = (u + s u', s s')`. -/
def GaGm : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} where
  obj A := GrpCat.of (Multiplicative A ⋊[unitsMulAut A] (A : Type)ˣ)
  map f := GrpCat.ofHom (SemidirectProduct.map
    (AddMonoidHom.toMultiplicative f.hom.toRingHom.toAddMonoidHom)
    (Units.map f.hom.toRingHom.toMonoidHom) fun u => by
      ext x
      simp [unitsMulAut_apply])
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The norm `h : 𝕊 → 𝔾_m ⊂ 𝔾_a ⋊ 𝔾_m`, `z ↦ z z̄`. -/
def normHom : DeligneHom GaGm where
  hom :=
    { app R := GrpCat.ofHom ((SemidirectProduct.inr (φ := unitsMulAut R)).comp
        (Units.map (normTensor R)))
      naturality R S f := by
        refine GrpCat.hom_ext (MonoidHom.ext fun x => ?_)
        refine SemidirectProduct.ext ?_ (Units.ext ?_)
        · exact (map_one (AddMonoidHom.toMultiplicative f.hom.toRingHom.toAddMonoidHom)).symm
        · exact normTensor_map f.hom x.1 }

/-- `(ε, 1) ∈ Lie(𝔾_a ⋊ 𝔾_m)_ℂ`, the `𝔾_a`-direction. -/
def epsGa : lieAlgebra (CommAlgCat.restrictScalarsAlgebraMap ℚ ℂ ⋙ GaGm) :=
  ⟨SemidirectProduct.inl (.ofAdd DualNumber.eps), SemidirectProduct.ext
    (congrArg Multiplicative.ofAdd (TrivSqZeroExt.fst_inr ℂ (1 : ℂ))) rfl⟩

/-- `(2, 2) ∈ 𝕊(ℂ) = ℂˣ × ℂˣ`, the real point `2`: `z/z̄`, `1` and `z̄/z` are `1` there, while
`h(2) = N(2) = 4`. -/
def twoTwo : ℂˣ × ℂˣ := (Units.mk0 2 two_ne_zero, Units.mk0 2 two_ne_zero)

/-- Conjugation by `g = (1, s)` on `𝔾_a ⋊ 𝔾_m`: `(u, s') ↦ (s u, s')`. -/
theorem conj_left {A : Type} [CommRing A] (g y : Multiplicative A ⋊[unitsMulAut A] Aˣ)
    (hg : g.left = 1) : (g * y * g⁻¹).left = .ofAdd ((g.right : A) * y.left.toAdd) := by
  simp [SemidirectProduct.mul_left, SemidirectProduct.inv_left, hg, unitsMulAut_apply]

/-- An element of `Lie(𝔾_a ⋊ 𝔾_m)_ℂ` of a weight `χ` with `χ(2, 2) = 1` under `Ad ∘ h` (`h` the
norm) has trivial `𝔾_a`-part: `Ad(h(2, 2))` multiplies the `𝔾_a`-direction by `4`. -/
theorem left_eq_one_of_isAdWeightVector {χ : ℂˣ × ℂˣ →* ℂˣ} (hχ : χ twoTwo = 1)
    {y : lieAlgebra (CommAlgCat.restrictScalarsAlgebraMap ℚ ℂ ⋙ GaGm)}
    (hy : IsAdWeightVector normHom χ y) : y.1.left = 1 := by
  have e := hy twoTwo
  rw [hχ, Units.val_one, lieAlgebra_one_smul] at e
  let A : Type := (CommAlgCat.restrictScalarsAlgebraMap ℚ ℂ).obj (.of ℂ (DualNumber ℂ))
  let g : Multiplicative A ⋊[unitsMulAut A] Aˣ :=
    ((CommAlgCat.restrictScalarsAlgebraMap ℚ ℂ ⋙ GaGm).map
      (CommAlgCat.ofHom (Algebra.ofId ℂ (DualNumber ℂ)))).hom (normHom.complex twoTwo)
  have hl : g.left = 1 :=
    map_one (AddMonoidHom.toMultiplicative (algebraMap ℂ (DualNumber ℂ)).toAddMonoidHom)
  have hr : ((g.right : Aˣ) : A) = algebraMap ℂ (DualNumber ℂ)
      (normTensor ℂ (complexSplitting.symm ((2 : ℂ), (2 : ℂ)))) := rfl
  have h2 : complexSplitting.symm ((2 : ℂ), (2 : ℂ)) = (2 : ℂ) ⊗ₜ[ℝ] (1 : ℂ) := by
    have : ((2 : ℂ), (2 : ℂ)) = algebraMap ℝ (ℂ × ℂ) 2 := by ext <;> simp
    rw [this, AlgEquiv.commutes, Algebra.TensorProduct.algebraMap_apply]
    simp
  have hN : normTensor ℂ ((2 : ℂ) ⊗ₜ[ℝ] (1 : ℂ)) = 4 := by
    simp [normTensor, reTensor, imTensor]; norm_num
  let y' : Multiplicative A ⋊[unitsMulAut A] Aˣ := y.1
  have e' : (g * y' * g⁻¹).left = y'.left := congrArg SemidirectProduct.left e
  rw [conj_left g _ hl, hr, h2, hN] at e'
  let v : DualNumber ℂ := y'.left.toAdd
  have ev : algebraMap ℂ (DualNumber ℂ) 3 * v + v = v := by
    rw [← one_mul v, ← mul_assoc, ← add_mul, mul_one, ← map_one (algebraMap ℂ (DualNumber ℂ)),
      ← map_add]
    norm_num
    exact congrArg Multiplicative.toAdd e'
  have hv : v = 0 :=
    ((Ne.isUnit (three_ne_zero (α := ℂ))).map (algebraMap ℂ (DualNumber ℂ))).mul_right_eq_zero.1
      (add_eq_right.1 ev)
  change y'.left = 1
  rw [← ofAdd_toAdd y'.left]
  exact congrArg Multiplicative.ofAdd hv

/-- SV1 fails for `G = 𝔾_a ⋊ 𝔾_m` over `ℚ` and `h` the norm `𝕊 → 𝔾_m ⊂ G`: `Ad ∘ h` acts on the
`𝔾_a`-direction of `Lie(G)_ℂ` by `z z̄`, which is none of `z/z̄`, `1`, `z̄/z`. A product of weight
vectors for these has trivial `𝔾_a`-part, so `(ε, 1)` is not one.
Catalogue: nt-def-axioms-sv1-sv2-sv3-for-a-homomorphism-h-s-g-r. -/
theorem not_sv1_normHom : ¬ normHom.SV1 := by
  intro h
  obtain ⟨a, b, c, ha, hb, hc, hx⟩ := h epsGa
  have h₁ : (MonoidHom.fst ℂˣ ℂˣ / MonoidHom.snd ℂˣ ℂˣ) twoTwo = 1 := by simp [twoTwo]
  have h₂ : (MonoidHom.snd ℂˣ ℂˣ / MonoidHom.fst ℂˣ ℂˣ) twoTwo = 1 := by simp [twoTwo]
  have la := left_eq_one_of_isAdWeightVector h₁ ha
  have lb := left_eq_one_of_isAdWeightVector (MonoidHom.one_apply _) hb
  have lc := left_eq_one_of_isAdWeightVector h₂ hc
  let A : Type := (CommAlgCat.restrictScalarsAlgebraMap ℚ ℂ).obj (.of ℂ (DualNumber ℂ))
  let a' : Multiplicative A ⋊[unitsMulAut A] Aˣ := a.1
  let b' : Multiplicative A ⋊[unitsMulAut A] Aˣ := b.1
  let c' : Multiplicative A ⋊[unitsMulAut A] Aˣ := c.1
  have e : (SemidirectProduct.inl (.ofAdd DualNumber.eps) : Multiplicative A ⋊[unitsMulAut A] Aˣ) =
      a' * b' * c' := congrArg Subtype.val hx
  have e' := congrArg (fun g => Multiplicative.toAdd (SemidirectProduct.left g)) e
  simp only [SemidirectProduct.left_inl, SemidirectProduct.mul_left] at e'
  change DualNumber.eps = Multiplicative.toAdd (a'.left * _ * _) at e'
  rw [show a'.left = 1 from la, show b'.left = 1 from lb, show c'.left = 1 from lc] at e'
  simp only [map_one, mul_one] at e'
  have e'' : (DualNumber.eps : DualNumber ℂ) = 0 := 
    e'.trans ((congrArg Multiplicative.toAdd (mul_one (1 : Multiplicative A))).trans toAdd_one)
  exact one_ne_zero (congrArg TrivSqZeroExt.snd e'' : (1 : ℂ) = 0)

open AlgebraicGeometry.AffineGroupScheme

/-- The trivial real group. -/
abbrev trivGrp : CommAlgCat.{0} ℝ ⥤ GrpCat.{0} := (Functor.const _).obj (GrpCat.of PUnit)

/-- The trivial representation of the trivial group on `ℝ`. -/
def trivRep : Representation trivGrp ℝ where
  app _ := GrpCat.ofHom 1
  naturality _ _ f := GrpCat.hom_ext (MonoidHom.ext fun _ =>
    (map_one ((Module.generalLinearGroupFunctor ℝ ℝ).map f).hom).symm)

/-- `μ₂`, `R ↦ {r ∈ Rˣ | r² = 1}`: the real algebraic group `Spec ℝ[x]/(x² - 1)`. -/
def muTwo : CommAlgCat.{0} ℝ ⥤ GrpCat.{0} where
  obj R := GrpCat.of (rootsOfUnity 2 R)
  map f := GrpCat.ofHom (restrictRootsOfUnity f.hom 2)
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- Base change of the scalar `r` is the scalar `f r`. -/
theorem baseChange_algebraMap {R S : CommAlgCat.{0} ℝ} (f : R ⟶ S) (r : R) :
    Module.End.baseChangeAlgHom (V := ℝ) f.hom (algebraMap R (Module.End R (R ⊗[ℝ] ℝ)) r) =
      algebraMap S (Module.End S (S ⊗[ℝ] ℝ)) (f.hom r) := by
  refine LinearMap.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul s v =>
    simp [Module.End.baseChangeAlgHom, Module.algebraMap_end_apply, smul_tmul', mul_comm]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- `μ₂` acting on `ℝ` by scalars. -/
def muTwoRep : Representation muTwo ℝ where
  app R := GrpCat.ofHom ((Units.map (algebraMap R (Module.End R (R ⊗[ℝ] ℝ))).toMonoidHom).comp
    (rootsOfUnity 2 R).subtype)
  naturality R _ f := GrpCat.hom_ext (MonoidHom.ext fun u => Units.ext
    (baseChange_algebraMap f (((show rootsOfUnity 2 R from u) : R ˣ) : R)).symm)

/-- For the trivial group and `C = 1`, the standard form `xy` on `ℝ` is a `C`-polarization.
Catalogue: nt-def-c-polarization. -/
theorem isCPolarization_trivRep : trivRep.IsCPolarization PUnit.unit (LinearMap.mul ℝ ℝ) where
  invariant _ _ _ _ := rfl
  symm u v := by
    change u * TensorProduct.lid ℝ ℝ (1 ⊗ₜ v) = v * TensorProduct.lid ℝ ℝ (1 ⊗ₜ u)
    simp [mul_comm]
  pos v hv := by
    change 0 < v * TensorProduct.lid ℝ ℝ (1 ⊗ₜ v)
    simpa using mul_self_pos.2 hv

/-- For the trivial group and `C = 1`, `-xy` is not a `C`-polarization (wrong sign).
Catalogue: nt-def-c-polarization. -/
theorem not_isCPolarization_trivRep_neg :
    ¬ trivRep.IsCPolarization PUnit.unit (-LinearMap.mul ℝ ℝ) := by
  intro h
  have := h.pos 1 one_ne_zero
  change 0 < -(1 * TensorProduct.lid ℝ ℝ (1 ⊗ₜ 1)) at this
  norm_num at this

/-- For `μ₂` acting on `ℝ` by scalars and `C = -1`, `φ = -xy` is a `C`-polarization: `φ` is
`μ₂`-invariant since `r² = 1`, and `φ_C = xy`.
Catalogue: nt-def-c-polarization. -/
theorem isCPolarization_muTwoRep :
    muTwoRep.IsCPolarization ⟨-1, by simp⟩ (-LinearMap.mul ℝ ℝ) where
  invariant R g' x y := by
    let g : rootsOfUnity 2 R := g'
    have hg : ((g : R ˣ) : R) * (g : R ˣ) = 1 := by
      rw [← Units.val_mul, ← sq, (mem_rootsOfUnity 2 _).1 g.2, Units.val_one]
    change LinearMap.BilinForm.baseChange R (-LinearMap.mul ℝ ℝ)
      (algebraMap R (Module.End R (R ⊗[ℝ] ℝ)) ((g : R ˣ) : R) x)
      (algebraMap R (Module.End R (R ⊗[ℝ] ℝ)) ((g : R ˣ) : R) y) = _
    rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply, LinearMap.map_smul₂,
      LinearMap.map_smul, smul_smul, hg, one_smul]
  symm u v := by
    change -(u * TensorProduct.lid ℝ ℝ (algebraMap ℝ (Module.End ℝ (ℝ ⊗[ℝ] ℝ)) (-1) (1 ⊗ₜ v))) =
      -(v * TensorProduct.lid ℝ ℝ (algebraMap ℝ (Module.End ℝ (ℝ ⊗[ℝ] ℝ)) (-1) (1 ⊗ₜ u)))
    simp [mul_comm]
  pos v hv := by
    change 0 < -(v * TensorProduct.lid ℝ ℝ (algebraMap ℝ (Module.End ℝ (ℝ ⊗[ℝ] ℝ)) (-1)
      (1 ⊗ₜ v)))
    simpa [Module.algebraMap_end_apply] using mul_self_pos.2 hv

/-- For `μ₂` acting on `ℝ` by scalars and `C = -1`, `φ = xy` is not a `C`-polarization:
`φ_C = -xy`.
Catalogue: nt-def-c-polarization. -/
theorem not_isCPolarization_muTwoRep_mul :
    ¬ muTwoRep.IsCPolarization ⟨-1, by simp⟩ (LinearMap.mul ℝ ℝ) := by
  intro h
  have := h.pos 1 one_ne_zero
  change 0 < 1 * TensorProduct.lid ℝ ℝ (algebraMap ℝ (Module.End ℝ (ℝ ⊗[ℝ] ℝ)) (-1)
    (1 ⊗ₜ 1)) at this
  norm_num [Module.algebraMap_end_apply] at this

/-- For `GL_1` acting on `ℝ` and `C = 1`, `xy` is not a `C`-polarization: it is not invariant
under `2 ∈ GL_1(ℝ)`.
Catalogue: nt-def-c-polarization. -/
theorem not_isCPolarization_GL :
    ¬ Representation.IsCPolarization (𝟙 (Module.generalLinearGroupFunctor ℝ ℝ)) 1
      (LinearMap.mul ℝ ℝ) := by
  intro h
  have := h.invariant (.of ℝ ℝ)
    (Units.map (algebraMap ℝ (Module.End ℝ (ℝ ⊗[ℝ] ℝ))).toMonoidHom (Units.mk0 2 two_ne_zero))
    (1 ⊗ₜ 1) (1 ⊗ₜ 1)
  change LinearMap.BilinForm.baseChange ℝ (LinearMap.mul ℝ ℝ)
    (algebraMap ℝ (Module.End ℝ (ℝ ⊗[ℝ] ℝ)) 2 (1 ⊗ₜ 1))
    (algebraMap ℝ (Module.End ℝ (ℝ ⊗[ℝ] ℝ)) 2 (1 ⊗ₜ 1)) =
      LinearMap.BilinForm.baseChange ℝ (LinearMap.mul ℝ ℝ) ((1 : ℝ) ⊗ₜ (1 : ℝ))
        ((1 : ℝ) ⊗ₜ (1 : ℝ)) at this
  norm_num [Module.algebraMap_end_apply] at this

/-- On `ℂ/ℝ` with complex conjugation: `(i, i)_1 = tr(i · ī) = 2`.
Catalogue: nt-not-notation-x-y-b-for-the-trace-bilinear-form-twisted-by-b. -/
theorem traceFormStar_one_I_I : Algebra.traceFormStar ℝ (1 : ℂ) Complex.I Complex.I = 2 := by
  show Algebra.trace ℝ ℂ (Complex.I * 1 * star Complex.I) = 2
  rw [Algebra.trace_complex_apply]
  simp

/-- On `ℂ/ℝ`: `(i, 1)_i = tr(i · i) = -2`.
Catalogue: nt-not-notation-x-y-b-for-the-trace-bilinear-form-twisted-by-b. -/
theorem traceFormStar_I_I_one : Algebra.traceFormStar ℝ Complex.I Complex.I 1 = -2 := by
  show Algebra.trace ℝ ℂ (Complex.I * Complex.I * star (1 : ℂ)) = -2
  rw [Algebra.trace_complex_apply]
  simp

/-- Degenerate: `ℂ` is not finite over `ℚ`, so the trace is `0` by convention and
`(x, y)_1 = 0` for every `x, y`.
Catalogue: nt-not-notation-x-y-b-for-the-trace-bilinear-form-twisted-by-b. -/
theorem traceFormStar_rat_complex : Algebra.traceFormStar ℚ (1 : ℂ) = 0 := by
  have h : ¬ ∃ s : Finset ℂ, Nonempty (Module.Basis s ℚ ℂ) := by
    rintro ⟨s, ⟨b⟩⟩
    have : Module.Finite ℚ ℂ := Module.Finite.of_basis b
    have : Countable ℂ := Finsupp.Countable.of_moduleFinite (R := ℚ)
    exact not_countable_complex Set.countable_univ
  have h0 : LinearMap.trace ℚ ℂ = 0 := by
    classical
    rw [LinearMap.trace, dif_neg h]
  ext x y
  simp [Algebra.traceFormStar, h0]

section Weil

variable {F K : Type*} [Field F] [CommRing K] [Algebra F K] [TopologicalSpace K]
  [MeasurableSpace K]

/-- The functional equation determines `γ`: two Weil constants for the same `μ` agree once some
test function has `Φ'(0) ≠ 0`.
Catalogue: nt-not-weil-index. -/
theorem isWeilConstant_unique {ψ : AddChar F Circle} {μ : Measure K} {γ γ' : ℂ}
    (h : AddChar.IsWeilConstant ψ μ γ) (h' : AddChar.IsWeilConstant ψ μ γ') (Φ : K → ℂ)
    (hc : Continuous Φ) (hs : HasCompactSupport Φ)
    (hi : Integrable (fun y => ∫ z, Φ z * (ψ (Algebra.norm F (y - z)) : ℂ) ∂μ) μ)
    (h0 : AddChar.traceFourier ψ μ Φ 0 ≠ 0) : γ = γ' := by
  have e := (h.functionalEq Φ hc hs hi 0).symm.trans (h'.functionalEq Φ hc hs hi 0)
  exact mul_right_cancel₀ (Circle.coe_ne_zero _) (mul_right_cancel₀ h0 e)

/-- Self-duality fixes the Haar measure: if `μ` is self-dual then `2μ` is not.
Catalogue: nt-not-weil-index. -/
theorem not_isWeilConstant_two_smul {ψ : AddChar F Circle} {μ : Measure K} {γ : ℂ}
    (h : AddChar.IsWeilConstant ψ μ γ) (γ' : ℂ) (Φ : K → ℂ) (hc : Continuous Φ)
    (hs : HasCompactSupport Φ) (hi : Integrable (AddChar.traceFourier ψ μ Φ) μ) (h0 : Φ 0 ≠ 0) :
    ¬ AddChar.IsWeilConstant ψ ((2 : ℝ≥0∞) • μ) γ' := by
  intro h2
  have hF : ∀ (G : K → ℂ) x, AddChar.traceFourier ψ ((2 : ℝ≥0∞) • μ) G x =
      (2 : ℝ) • AddChar.traceFourier ψ μ G x := by
    intro G x
    simp [AddChar.traceFourier, VectorFourier.fourierIntegral, integral_smul_measure]
  have hL : ∀ (G : K → ℂ) x, AddChar.traceFourier ψ μ (fun y => (2 : ℝ) • G y) x =
      (2 : ℝ) • AddChar.traceFourier ψ μ G x := by
    intro G x
    simp only [AddChar.traceFourier, VectorFourier.fourierIntegral, smul_comm _ (2 : ℝ)]
    exact integral_smul _ _
  have hint : Integrable (AddChar.traceFourier ψ ((2 : ℝ≥0∞) • μ) Φ) ((2 : ℝ≥0∞) • μ) := by
    rw [show AddChar.traceFourier ψ ((2 : ℝ≥0∞) • μ) Φ =
      fun y => (2 : ℝ) • AddChar.traceFourier ψ μ Φ y from funext (hF Φ)]
    exact (hi.smul (2 : ℝ)).smul_measure (by simp)
  have e := h2.selfDual Φ hc hs hint 0
  rw [hF, show AddChar.traceFourier ψ ((2 : ℝ≥0∞) • μ) Φ =
    fun y => (2 : ℝ) • AddChar.traceFourier ψ μ Φ y from funext (hF Φ), hL,
    h.selfDual Φ hc hs hi 0, neg_zero, smul_smul] at e
  have e' : ((2 : ℝ) * 2 - 1) • Φ 0 = 0 := by rw [sub_smul, e, one_smul, sub_self]
  rw [smul_eq_zero] at e'
  rcases e' with e' | e'
  · norm_num at e'
  · exact h0 e'

/-- `λ(K/F, ψ)` is the Weil constant `γ` when `γ` is the only one (for every Haar measure).
Catalogue: nt-not-weil-index. -/
theorem weilIndex_eq {ψ : AddChar F Circle} {γ : ℂ}
    (hex : ∃ μ : Measure K, μ.IsAddHaarMeasure ∧ AddChar.IsWeilConstant ψ μ γ)
    (huniq : ∀ (μ : Measure K) (γ' : ℂ), μ.IsAddHaarMeasure → AddChar.IsWeilConstant ψ μ γ' →
      γ' = γ) : AddChar.weilIndex K ψ = γ := by
  obtain ⟨μ, hμ, hγ⟩ := hex
  have h : ∃ (μ : Measure K) (γ : ℂ), μ.IsAddHaarMeasure ∧ AddChar.IsWeilConstant ψ μ γ :=
    ⟨μ, γ, hμ, hγ⟩
  rw [AddChar.weilIndex, dif_pos h]
  obtain ⟨h1, h2⟩ := h.choose_spec.choose_spec
  exact huniq _ _ h1 h2

end Weil

/-- Degenerate: for the trivial character no Haar measure on `𝔽₃ × 𝔽₃` is self-dual (the
transform of every `Φ` is the constant `∫ Φ`), so `λ = 0` by convention.
Catalogue: nt-not-weil-index. -/
theorem weilIndex_zmod_three_one :
    AddChar.weilIndex (ZMod 3 × ZMod 3) (1 : AddChar (ZMod 3) Circle) = 0 := by
  classical
  rw [AddChar.weilIndex, dif_neg]
  rintro ⟨μ, γ, hμ, hγ⟩
  have := hμ
  let Φ : ZMod 3 × ZMod 3 → ℂ := fun y => if y = 0 then 1 else 0
  have hF : ∀ (G : ZMod 3 × ZMod 3 → ℂ) x,
      AddChar.traceFourier (1 : AddChar (ZMod 3) Circle) μ G x = ∫ y, G y ∂μ := by
    intro G x
    simp [VectorFourier.fourierIntegral]
  have hs := hγ.selfDual Φ continuous_of_discreteTopology (HasCompactSupport.of_compactSpace _)
    (by rw [funext (hF Φ)]; exact integrable_const _)
  have e := (hs 0).symm.trans (hs (1, 0))
  simp [Φ] at e

section RootPair

variable {O : Type} [CommRing O] {G : CommAlgCat.{0} O ⥤ GrpCat.{0}}
  {T : CommAlgCat.{0} O ⥤ CommGrpCat.{0}} {ι : T ⋙ forget₂ CommGrpCat GrpCat ⟶ G}
  {O' : CommAlgCat.{0} O}

/-- `R → R ⊗_O O'` is an fppf covering for every `O`-algebra `R` when `O → O'` is one.
Catalogue: nt-con-the-rank-two-group-g-and-the-rank-one-torus-a-attached-to-a. -/
theorem includeLeft_isCover
    (h : (algebraMap O O').FaithfullyFlat ∧ (algebraMap O O').FinitePresentation)
    (R : CommAlgCat.{0} O) :
    (algebraMap R (R ⊗[O] O')).FaithfullyFlat ∧ (algebraMap R (R ⊗[O] O')).FinitePresentation :=
  ⟨RingHom.FaithfullyFlat.isStableUnderBaseChange.tensorProduct R h.1,
    RingHom.finitePresentation_isStableUnderBaseChange.tensorProduct R h.2⟩

/-- `O → O'` is a covering of `G_{±α}`: `R → R ⊗_O O'` is fppf for every `O`-algebra `R`.
Catalogue: nt-con-the-rank-two-group-g-and-the-rank-one-torus-a-attached-to-a. -/
theorem rootPairSubgroup_includeLeft_isCover (P : AlgebraicGroup.RootPairSubgroup ι O')
    (R : CommAlgCat.{0} O) :
    (algebraMap R (R ⊗[O] O')).FaithfullyFlat ∧ (algebraMap R (R ⊗[O] O')).FinitePresentation :=
  includeLeft_isCover P.cover R

/-- Over `O'`, `G_{±α}` contains the torus `T`.
Catalogue: nt-con-the-rank-two-group-g-and-the-rank-one-torus-a-attached-to-a. -/
theorem rootPairSubgroup_range_le (P : AlgebraicGroup.RootPairSubgroup ι O') (R : CommAlgCat.{0} O)
    (i : O' ⟶ R) : (ι.app R).hom.range ≤ P.carrier R := by
  rintro _ ⟨t, rfl⟩
  refine (P.mem_iff R i _).2 ⟨R, 𝟙 R, RingHom.FaithfullyFlat.of_bijective Function.bijective_id,
    RingHom.FinitePresentation.id _, ?_⟩
  rw [CategoryTheory.Functor.map_id]
  exact Subgroup.subset_closure (Or.inl ⟨t, rfl⟩)

/-- `G_{±α}` contains the torus `T` over every `O`-algebra, not only over `O'`-algebras.
Catalogue: nt-con-the-rank-two-group-g-and-the-rank-one-torus-a-attached-to-a. -/
theorem rootPairSubgroup_range_le_of_descent (P : AlgebraicGroup.RootPairSubgroup ι O')
    (R : CommAlgCat.{0} O) : (ι.app R).hom.range ≤ P.carrier R := by
  rintro _ ⟨t, rfl⟩
  rw [P.mem_iff_baseChange]
  have e := congrArg (fun φ => φ.hom t) (ι.naturality
    (CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft (R := O) (S := O) (A := R) (B := O'))))
  simp only [GrpCat.hom_comp, MonoidHom.comp_apply] at e
  refine (congrArg (· ∈ P.carrier _) e).mp ?_
  exact rootPairSubgroup_range_le P _
    (CommAlgCat.ofHom (Algebra.TensorProduct.includeRight (R := O) (A := R) (B := O'))) ⟨_, rfl⟩

/-- `α` is a character `T_{O'} → 𝔾_m`: along any map `f : R → S` of `O'`-algebras,
`α_S(T(f) t) = f(α_R(t))` in `S`.
Catalogue: nt-con-the-rank-two-group-g-and-the-rank-one-torus-a-attached-to-a. -/
theorem rootPairSubgroup_α_map (P : AlgebraicGroup.RootPairSubgroup ι O')
    {R S : CommAlgCat.{0} O} (i : O' ⟶ R) (f : R ⟶ S) (t : T.obj R) :
    ((P.α S (i ≫ f) ((T.map f).hom t) : (S : Type)ˣ) : S) = f.hom (P.α R i t : (R : Type)ˣ) :=
  congrArg Units.val (P.α_natural R S i f t)

/-- The naturality of `α` follows from that of the root group `u_α`, through
`t u_α(1) t⁻¹ = u_α(α(t))` and the injectivity of `u_α`.
Catalogue: nt-con-the-rank-two-group-g-and-the-rank-one-torus-a-attached-to-a. -/
theorem rootPairSubgroup_α_natural_of_root (P : AlgebraicGroup.RootPairSubgroup ι O')
    {R S : CommAlgCat.{0} O} (i : O' ⟶ R) (f : R ⟶ S) (t : T.obj R) :
    P.α S (i ≫ f) ((T.map f).hom t) = Units.map f.hom.toRingHom.toMonoidHom (P.α R i t) := by
  have h := congrArg (G.map f).hom (P.conj_root R i t true 1)
  have hι := congrArg (fun φ => φ.hom t) (ι.naturality f)
  simp only [GrpCat.hom_comp, MonoidHom.comp_apply] at hι
  rw [map_mul, map_mul, map_inv, ← hι, P.root_natural, P.root_natural] at h
  change (ι.app S).hom ((T.map f).hom t) * _ * ((ι.app S).hom ((T.map f).hom t))⁻¹ = _ at h
  rw [P.conj_root] at h
  have h' := congrArg Multiplicative.toAdd (P.root_injective S (i ≫ f) true h)
  simp only [if_pos, zpow_one, toAdd_ofAdd, map_one, mul_one] at h'
  exact Units.ext h'

/-- Over `O'`, `α` is trivial on `T ∩ Z_{±α}`: `α` factors through `A_{±α} = T/Z_{±α}`.
Catalogue: nt-con-the-rank-two-group-g-and-the-rank-one-torus-a-attached-to-a. -/
theorem rankOneQuotient_α_eq_one {P : AlgebraicGroup.RootPairSubgroup ι O'}
    (Q : P.RankOneQuotient) (R : CommAlgCat.{0} O) (i : O' ⟶ R) (t : T.obj R)
    (ht : (ι.app R).hom t ∈ AlgebraicGroup.centerOf G P.carrier R) : P.α R i t = 1 := by
  obtain ⟨e, he, -⟩ := Q.split
  rw [← he, (Q.ker_eq R t).2 ht, map_one]

/-- `A_{±α}` is affine, so it has a single point over the zero ring.
Catalogue: nt-con-the-rank-two-group-g-and-the-rank-one-torus-a-attached-to-a. -/
theorem rankOneQuotient_subsingleton_zero {P : AlgebraicGroup.RootPairSubgroup ι O'}
    (Q : P.RankOneQuotient) : Subsingleton (Q.A.obj (.of O PUnit)) := by
  obtain ⟨Y, ⟨e⟩⟩ := Q.corepresentable.has_corepresentation
  refine ⟨fun a b => ?_⟩
  obtain ⟨f, rfl⟩ := e.homEquiv.surjective a
  obtain ⟨g, rfl⟩ := e.homEquiv.surjective b
  exact congrArg e.homEquiv (CommAlgCat.hom_ext (AlgHom.ext fun _ => Subsingleton.elim _ _))

end RootPair

section WeilSplit

variable {F : Type} [Field F]

/-- The norm of the split algebra `F × F` is `(a, b) ↦ ab`. -/
theorem norm_prod_apply (x : F × F) : Algebra.norm F x = x.1 * x.2 := by
  have h : Algebra.lmul F (F × F) x =
      (Algebra.lmul F F x.1).prodMap (Algebra.lmul F F x.2) := by
    ext <;> simp
  rw [Algebra.norm_apply, h, LinearMap.det_prodMap, ← Algebra.norm_apply, ← Algebra.norm_apply,
    Algebra.norm_self]
  rfl

/-- The trace of the split algebra `F × F` is `(a, b) ↦ a + b`. -/
theorem trace_prod_mul (x y : F × F) :
    Algebra.trace F (F × F) (x * y) = x.1 * y.1 + x.2 * y.2 := by
  simp [Algebra.trace_prod_apply]

/-- The self-dual measure `q⁻¹ · count` on `F × F`, `q = #F`. -/
def splitMeasure (F : Type) [Fintype F] [MeasurableSpace F] : Measure (F × F) :=
  ((Fintype.card F : ℝ≥0∞)⁻¹) • Measure.count

omit [Field F] in
theorem integral_splitMeasure [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    (f : F × F → ℂ) :
    ∫ y, f y ∂splitMeasure F = (Fintype.card F : ℂ)⁻¹ * ∑ y, f y := by
  rw [splitMeasure, integral_smul_measure, integral_count, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Complex.real_smul]
  push_cast
  rfl

variable [Fintype F] [DecidableEq F]

/-- Orthogonality of the characters `y ↦ ψ(Tr(wy))` of `F × F`, for `ψ` primitive. -/
theorem sum_pair (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) (w : F × F) :
    ∑ y : F × F, ψ (y.1 * w.1 + y.2 * w.2) = if w = 0 then (Fintype.card F : ℂ) ^ 2 else 0 := by
  simp_rw [AddChar.map_add_eq_mul]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, AddChar.sum_mulShift _ hψ, AddChar.sum_mulShift _ hψ]
  rcases w with ⟨a, b⟩
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb, sq]

omit [DecidableEq F] in
theorem traceFourier_split [MeasurableSpace F] [MeasurableSingletonClass F]
    (ψ : AddChar F Circle) (Φ : F × F → ℂ) (x : F × F) :
    AddChar.traceFourier ψ (splitMeasure F) Φ x = (Fintype.card F : ℂ)⁻¹ *
      ∑ y : F × F, Circle.coeHom.compAddChar ψ (x.1 * y.1 + x.2 * y.2) * Φ y := by
  rw [AddChar.traceFourier, VectorFourier.fourierIntegral, integral_splitMeasure]
  refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
  rw [LinearMap.neg_apply, LinearMap.neg_apply, neg_neg, Algebra.traceForm_apply, trace_prod_mul,
    Circle.smul_def, mul_comm y.1, mul_comm y.2]
  rfl

theorem sum_norm_shift (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) (x : F × F) :
    ∑ w : F × F, ψ (x.1 * w.1 + x.2 * w.2) * ψ (w.1 * w.2) =
      (Fintype.card F : ℂ) * ψ (-(x.1 * x.2)) := by
  have h : ∀ w : F × F, ψ (x.1 * w.1 + x.2 * w.2) * ψ (w.1 * w.2) =
      ψ (x.1 * w.1) * ψ (w.2 * (w.1 + x.2)) := fun w => by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]; congr 1; ring
  simp_rw [h]
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, AddChar.sum_mulShift _ hψ, add_eq_zero_iff_eq_neg, Nat.cast_ite,
    Nat.cast_zero, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ (-x.2), if_pos (Finset.mem_univ _), mul_neg, mul_comm]

/-- The split algebra `K = F × F` over a finite field `F` with a primitive additive character
`ψ : F → 𝕊¹`: for the self-dual measure `q⁻¹ · count` the Weil constant is `λ(K/F, ψ) = 1`. -/
theorem isWeilConstant_split [TopologicalSpace F] [MeasurableSpace F]
    [MeasurableSingletonClass F] (ψ' : AddChar F Circle)
    (hψ : (Circle.coeHom.compAddChar ψ').IsPrimitive) :
    AddChar.IsWeilConstant (K := F × F) ψ' (splitMeasure F) 1 where
  selfDual Φ _ _ _ x := by
    have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    set ψ := Circle.coeHom.compAddChar ψ'
    simp_rw [traceFourier_split]
    calc (Fintype.card F : ℂ)⁻¹ * ∑ y : F × F, ψ (x.1 * y.1 + x.2 * y.2) *
          ((Fintype.card F : ℂ)⁻¹ * ∑ z : F × F, ψ (y.1 * z.1 + y.2 * z.2) * Φ z)
        = (Fintype.card F : ℂ)⁻¹ * ∑ z : F × F, (Fintype.card F : ℂ)⁻¹ * Φ z *
          ∑ y : F × F, ψ (y.1 * (z + x).1 + y.2 * (z + x).2) := by
          congr 1
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
          have e : ψ (y.1 * (z + x).1 + y.2 * (z + x).2) =
              ψ (x.1 * y.1 + x.2 * y.2) * ψ (y.1 * z.1 + y.2 * z.2) := by
            rw [← AddChar.map_add_eq_mul]; congr 1; simp only [Prod.fst_add, Prod.snd_add]; ring
          rw [e]; ring
      _ = (Fintype.card F : ℂ)⁻¹ * ((Fintype.card F : ℂ)⁻¹ * Φ (-x) *
          (Fintype.card F : ℂ) ^ 2) := by
          simp only [sum_pair ψ hψ, add_eq_zero_iff_eq_neg, mul_ite, mul_zero]
          rw [Finset.sum_ite_eq' Finset.univ (-x), if_pos (Finset.mem_univ _)]
      _ = Φ (-x) := by field_simp
  functionalEq Φ _ _ _ x := by
    have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    set ψ := Circle.coeHom.compAddChar ψ'
    have hg : (fun y => ∫ z, Φ z * (ψ' (Algebra.norm F (y - z)) : ℂ) ∂splitMeasure F) =
        fun y => (Fintype.card F : ℂ)⁻¹ *
          ∑ z : F × F, Φ z * ψ ((y.1 - z.1) * (y.2 - z.2)) := by
      funext y
      rw [integral_splitMeasure]
      simp_rw [norm_prod_apply]
      rfl
    rw [hg, traceFourier_split, traceFourier_split, norm_prod_apply]
    change _ = 1 * ψ (-(x.1 * x.2)) * _
    calc (Fintype.card F : ℂ)⁻¹ * ∑ y : F × F, ψ (x.1 * y.1 + x.2 * y.2) *
          ((Fintype.card F : ℂ)⁻¹ * ∑ z : F × F, Φ z * ψ ((y.1 - z.1) * (y.2 - z.2)))
        = (Fintype.card F : ℂ)⁻¹ * ((Fintype.card F : ℂ)⁻¹ * ∑ z : F × F, Φ z *
          ∑ y : F × F, ψ (x.1 * y.1 + x.2 * y.2) * ψ ((y.1 - z.1) * (y.2 - z.2))) := by
          congr 1
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => by ring
      _ = (Fintype.card F : ℂ)⁻¹ * ((Fintype.card F : ℂ)⁻¹ * ∑ z : F × F, Φ z *
          (ψ (x.1 * z.1 + x.2 * z.2) * ((Fintype.card F : ℂ) * ψ (-(x.1 * x.2))))) := by
          congr 2
          refine Finset.sum_congr rfl fun z _ => ?_
          congr 1
          rw [← sum_norm_shift ψ hψ x, Finset.mul_sum, ← Equiv.sum_comp (Equiv.addRight z)]
          refine Finset.sum_congr rfl fun w _ => ?_
          simp only [Equiv.coe_addRight, Prod.fst_add, Prod.snd_add, add_sub_cancel_right]
          rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
          congr 1
          ring
      _ = 1 * ψ (-(x.1 * x.2)) * ((Fintype.card F : ℂ)⁻¹ *
          ∑ y : F × F, ψ (x.1 * y.1 + x.2 * y.2) * Φ y) := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          field_simp

end WeilSplit

/-- `λ(K/𝔽₃, ψ) = 1` for the split algebra `K = 𝔽₃ × 𝔽₃`, the standard character
`ψ(j) = exp(2πij/3)` and the self-dual measure `⅓ · count` (JL Lemma 1.2(i)). -/
theorem isWeilConstant_zmod_three :
    AddChar.IsWeilConstant (K := ZMod 3 × ZMod 3) (ZMod.toCircle (N := 3))
      (splitMeasure (ZMod 3)) 1 :=
  isWeilConstant_split _ (ZMod.isPrimitive_stdAddChar 3)

/-- `⅓ · count` is a finite measure on `𝔽₃ × 𝔽₃`. -/
theorem isFiniteMeasure_splitMeasure : IsFiniteMeasure (splitMeasure (ZMod 3)) :=
  ⟨by simp [splitMeasure, Measure.count_univ, ENNReal.mul_lt_top]⟩

/-- `⅓ · count` is a Haar measure on `𝔽₃ × 𝔽₃`. -/
theorem isAddHaarMeasure_splitMeasure : (splitMeasure (ZMod 3)).IsAddHaarMeasure := by
  have hs : ∀ y : ZMod 3 × ZMod 3, splitMeasure (ZMod 3) {y} = 3⁻¹ := fun y => by
    simp [splitMeasure]
  have := isFiniteMeasure_splitMeasure
  exact
    { lt_top_of_isCompact := fun _ _ => measure_lt_top _ _
      map_add_left_eq_self := fun a => by
        rw [Measure.ext_iff_singleton]
        intro y
        rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton y),
          Set.preimage_add_left_singleton, hs, hs]
      open_pos := fun U _ hU => by
        obtain ⟨y, hy⟩ := hU
        refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono (Set.singleton_subset_iff.2 hy)))
        rw [hs]
        simp }

/-- `λ(K/𝔽₃, ψ) = 1` for the split algebra `K = 𝔽₃ × 𝔽₃` and the standard character: every Haar
measure is a multiple of `⅓ · count`, self-duality forces the multiple to be `1`, and the
functional equation then forces `γ = 1` (JL Lemma 1.2(i)).
Catalogue: nt-not-weil-index. -/
theorem weilIndex_zmod_three :
    AddChar.weilIndex (ZMod 3 × ZMod 3) (ZMod.toCircle (N := 3)) = 1 := by
  classical
  refine weilIndex_eq ⟨_, isAddHaarMeasure_splitMeasure, isWeilConstant_zmod_three⟩
    fun μ γ' hμ h => ?_
  have := hμ
  have := isFiniteMeasure_splitMeasure
  have hs : ∀ y : ZMod 3 × ZMod 3, splitMeasure (ZMod 3) {y} = 3⁻¹ := fun y => by
    simp [splitMeasure]
  have hμa : μ = (3 * μ {0}) • splitMeasure (ZMod 3) := by
    rw [Measure.ext_iff_singleton]
    intro y
    have h0 : μ {0} = μ {y} := by
      have := measure_preimage_add μ y {y}
      rwa [Set.preimage_add_left_singleton, neg_add_cancel] at this
    rw [Measure.smul_apply, hs, smul_eq_mul, ← h0, mul_comm (3 : ℝ≥0∞), mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
  set a := 3 * μ {0} with ha_def
  have ha : a ≠ ⊤ := ENNReal.mul_ne_top (by simp) (measure_ne_top μ _)
  let Φ : ZMod 3 × ZMod 3 → ℂ := fun y => if y = 0 then 1 else 0
  have hF : ∀ (G : ZMod 3 × ZMod 3 → ℂ) x, AddChar.traceFourier (ZMod.toCircle (N := 3)) μ G x =
      a.toReal • AddChar.traceFourier (ZMod.toCircle (N := 3)) (splitMeasure (ZMod 3)) G x := by
    intro G x
    rw [hμa]
    simp [VectorFourier.fourierIntegral, integral_smul_measure]
  have hL : ∀ (G : ZMod 3 × ZMod 3 → ℂ) x, AddChar.traceFourier (ZMod.toCircle (N := 3))
      (splitMeasure (ZMod 3)) (fun y => a.toReal • G y) x =
      a.toReal • AddChar.traceFourier (ZMod.toCircle (N := 3)) (splitMeasure (ZMod 3)) G x := by
    intro G x
    simp only [AddChar.traceFourier, VectorFourier.fourierIntegral, smul_comm _ a.toReal]
    exact integral_smul _ _
  have e := h.selfDual Φ continuous_of_discreteTopology (HasCompactSupport.of_compactSpace _)
    Integrable.of_finite 0
  rw [show AddChar.traceFourier (ZMod.toCircle (N := 3)) μ Φ = fun y => a.toReal •
      AddChar.traceFourier (ZMod.toCircle (N := 3)) (splitMeasure (ZMod 3)) Φ y from funext (hF Φ),
    hF, hL, isWeilConstant_zmod_three.selfDual Φ continuous_of_discreteTopology
      (HasCompactSupport.of_compactSpace _) Integrable.of_finite 0] at e
  have e' : a.toReal * a.toReal = 1 := by
    simp only [Φ, neg_zero, if_pos rfl, Complex.real_smul, mul_one] at e
    exact_mod_cast e
  have h1 : a.toReal = 1 := by nlinarith [ENNReal.toReal_nonneg (a := a)]
  have ha1 : a = 1 := by rwa [ENNReal.toReal_eq_one_iff] at h1
  rw [ha1, one_smul] at hμa
  subst hμa
  refine (isWeilConstant_unique isWeilConstant_zmod_three h Φ continuous_of_discreteTopology
    (HasCompactSupport.of_compactSpace _) Integrable.of_finite ?_).symm
  rw [traceFourier_split]
  simp [Φ]

section RootPairGL2

/-- A faithfully flat, finitely presented map: an fppf covering. -/
def IsCover {R S : CommAlgCat.{0} ℤ} (f : R ⟶ S) : Prop :=
  f.hom.toRingHom.FaithfullyFlat ∧ f.hom.toRingHom.FinitePresentation

theorem isCover_id (R : CommAlgCat.{0} ℤ) : IsCover (𝟙 R) :=
  ⟨RingHom.FaithfullyFlat.of_bijective Function.bijective_id, RingHom.FinitePresentation.id _⟩

theorem IsCover.comp {R S T : CommAlgCat.{0} ℤ} {f : R ⟶ S} {g : S ⟶ T} (hf : IsCover f)
    (hg : IsCover g) : IsCover (f ≫ g) :=
  ⟨RingHom.FaithfullyFlat.stableUnderComposition _ _ hf.1 hg.1, hg.2.comp hf.2⟩

/-- A ring map as a `ℤ`-algebra map. -/
def toZAlgHom {A B : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] (f : A →+* B) :
    A →ₐ[ℤ] B :=
  { f with commutes' := fun n => by simp }

/-- Covers are stable under pushout: `S₁ → S₁ ⊗_R S₂` is a cover when `R → S₂` is. -/
theorem exists_pushout {R S₁ S₂ : CommAlgCat.{0} ℤ} (f₁ : R ⟶ S₁) (f₂ : R ⟶ S₂)
    (h : IsCover f₂) : ∃ (T : CommAlgCat.{0} ℤ) (g₁ : S₁ ⟶ T) (g₂ : S₂ ⟶ T),
      f₁ ≫ g₁ = f₂ ≫ g₂ ∧ IsCover g₁ := by
  let := f₁.hom.toRingHom.toAlgebra
  let := f₂.hom.toRingHom.toAlgebra
  refine ⟨CommAlgCat.of ℤ (S₁ ⊗[R] S₂),
    CommAlgCat.ofHom (toZAlgHom Algebra.TensorProduct.includeLeftRingHom),
    CommAlgCat.ofHom (toZAlgHom (Algebra.TensorProduct.includeRight (R := R) (A := S₁)
      (B := S₂)).toRingHom), ?_, ?_⟩
  · ext r
    exact Algebra.TensorProduct.tmul_one_eq_one_tmul (R := R) (A := S₁) (B := S₂) r
  · exact ⟨RingHom.FaithfullyFlat.isStableUnderBaseChange.tensorProduct S₁ h.1,
      RingHom.finitePresentation_isStableUnderBaseChange.tensorProduct S₁ h.2⟩

/-- `ℤ → ℤ` is an fppf covering. -/
theorem coverZ : (algebraMap ℤ (CommAlgCat.of ℤ ℤ)).FaithfullyFlat ∧
    (algebraMap ℤ (CommAlgCat.of ℤ ℤ)).FinitePresentation := by
  have e : algebraMap ℤ (CommAlgCat.of ℤ ℤ) = RingHom.id ℤ := RingHom.ext fun _ => rfl
  rw [e]
  exact ⟨RingHom.FaithfullyFlat.of_bijective Function.bijective_id,
    RingHom.FinitePresentation.id _⟩

/-- The general linear group `GL₂` over `ℤ`. -/
def GL2 : CommAlgCat.{0} ℤ ⥤ GrpCat.{0} where
  obj R := GrpCat.of (GL (Fin 2) R)
  map f := GrpCat.ofHom (Matrix.GeneralLinearGroup.map f.hom.toRingHom)
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- The diagonal torus `T = 𝔾_m × 𝔾_m` over `ℤ`. -/
def Tor : CommAlgCat.{0} ℤ ⥤ CommGrpCat.{0} where
  obj R := CommGrpCat.of ((R : Type)ˣ × (R : Type)ˣ)
  map f := CommGrpCat.ofHom ((Units.map f.hom.toRingHom.toMonoidHom).prodMap
    (Units.map f.hom.toRingHom.toMonoidHom))
  map_id _ := by ext <;> rfl
  map_comp _ _ := by ext <;> rfl

/-- The multiplicative group `𝔾_m` over `ℤ`. -/
def Gm : CommAlgCat.{0} ℤ ⥤ CommGrpCat.{0} where
  obj R := CommGrpCat.of (R : Type)ˣ
  map f := CommGrpCat.ofHom (Units.map f.hom.toRingHom.toMonoidHom)
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- The unit `t` of `ℤ[t, t⁻¹] = ℤ[ℤ]`. -/
def unitT : (MonoidAlgebra ℤ (Multiplicative ℤ))ˣ :=
  Units.map (MonoidAlgebra.of ℤ (Multiplicative ℤ)) (toUnits (Multiplicative.ofAdd 1))

/-- `𝔾_m` is corepresented by `ℤ[t, t⁻¹] = ℤ[ℤ]`: a point is the image of `t`. -/
def gmCorep : (Gm ⋙ forget CommGrpCat).CorepresentableBy
    (CommAlgCat.of ℤ (MonoidAlgebra ℤ (Multiplicative ℤ))) where
  homEquiv {R} :=
    { toFun f := Units.map (f.hom : MonoidAlgebra ℤ (Multiplicative ℤ) →* R) unitT
      invFun := fun (u : (R : Type)ˣ) => CommAlgCat.ofHom (MonoidAlgebra.lift ℤ R
        (Multiplicative ℤ) ((Units.coeHom R).comp (zpowersHom (R : Type)ˣ u)))
      left_inv f := by
        refine CommAlgCat.hom_ext (MonoidAlgebra.algHom_ext (fun x => ?_) (AlgHom.ext fun n =>
          ((AlgHom.comp _ _).commutes n).trans ((AlgHom.comp _ _).commutes n).symm))
        have hx : MonoidAlgebra.single x (1 : ℤ) = ((unitT ^ x.toAdd : _ˣ) : _) := by
          rw [unitT, ← map_zpow, ← map_zpow]
          change _ = MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd 1 ^ x.toAdd)
          rw [MonoidAlgebra.of_apply, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
        change MonoidAlgebra.lift ℤ R (Multiplicative ℤ) ((Units.coeHom R).comp
          (zpowersHom (R : Type)ˣ (Units.map (f.hom : _ →* R) unitT))) (MonoidAlgebra.single x 1) =
            f.hom (MonoidAlgebra.single x 1)
        rw [MonoidAlgebra.lift_single]
        simp only [MonoidHom.comp_apply, zpowersHom_apply]
        rw [hx, ← map_zpow, Units.coeHom_apply, Units.coe_map]
        rw [Algebra.smul_def, map_one, one_mul]
        rfl
      right_inv u := Units.ext (by
        change MonoidAlgebra.lift ℤ R (Multiplicative ℤ) ((Units.coeHom R).comp
          (zpowersHom (R : Type)ˣ (show (R : Type)ˣ from u)))
            (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd 1)) = ((show (R : Type)ˣ from u) : R)
        rw [MonoidAlgebra.lift_of, MonoidHom.comp_apply, zpowersHom_apply, toAdd_ofAdd, zpow_one,
          Units.coeHom_apply]) }
  homEquiv_comp _ _ := rfl

/-- The matrix of a point of `GL₂`. -/
def mat {R : CommAlgCat.{0} ℤ} (g : GL2.obj R) : Matrix (Fin 2) (Fin 2) R :=
  Units.val (α := Matrix (Fin 2) (Fin 2) R) g

theorem mat_ext {R : CommAlgCat.{0} ℤ} {g h : GL2.obj R} (e : ∀ i j, mat g i j = mat h i j) :
    g = h :=
  Units.ext (Matrix.ext e)

theorem mat_mul {R : CommAlgCat.{0} ℤ} (g h : GL2.obj R) : mat (g * h) = mat g * mat h := rfl

theorem mat_map {R S : CommAlgCat.{0} ℤ} (f : R ⟶ S) (g : GL2.obj R) (i j : Fin 2) :
    mat ((GL2.map f).hom g) i j = f.hom (mat g i j) := rfl

theorem GL2_map_comp_apply {R S T : CommAlgCat.{0} ℤ} (f : R ⟶ S) (g : S ⟶ T) (x : GL2.obj R) :
    (GL2.map (f ≫ g)).hom x = (GL2.map g).hom ((GL2.map f).hom x) := by
  rw [CategoryTheory.Functor.map_comp]; rfl

theorem GL2_map_id_apply (R : CommAlgCat.{0} ℤ) (x : GL2.obj R) : (GL2.map (𝟙 R)).hom x = x := by
  rw [CategoryTheory.Functor.map_id]; rfl

theorem Gm_map_id_apply (R : CommAlgCat.{0} ℤ) (x : Gm.obj R) : (Gm.map (𝟙 R)).hom x = x := by
  rw [CategoryTheory.Functor.map_id]; rfl

variable (R : CommAlgCat.{0} ℤ)

/-- `(t₁, t₂) ↦ diag(t₁, t₂)`, into `GL₂` of the underlying ring. -/
def diag₀ : (R : Type)ˣ × (R : Type)ˣ →* GL (Fin 2) R where
  toFun t := ⟨!![(t.1 : R), 0; 0, (t.2 : R)], !![((t.1⁻¹ : Rˣ) : R), 0; 0, ((t.2⁻¹ : Rˣ) : R)],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' _ _ := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- The root groups of the underlying ring: `u_α(x) = [[1, x], [0, 1]]`,
`u_{-α}(x) = [[1, 0], [x, 1]]`. -/
def rootGL₀ (b : Bool) : Multiplicative (R : Type) →* GL (Fin 2) R where
  toFun x := ⟨if b then !![1, x.toAdd; 0, 1] else !![1, 0; x.toAdd, 1],
    if b then !![1, -x.toAdd; 0, 1] else !![1, 0; -x.toAdd, 1],
    by cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply],
    by cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩
  map_one' := by cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp
  map_mul' x y := by
    cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, add_comm]

/-- `(t₁, t₂) ↦ diag(t₁, t₂)`. -/
def diag : Tor.obj R →* GL2.obj R := diag₀ R

/-- The root groups `u_{±α} : 𝔾_a → GL₂`. -/
def rootGL (b : Bool) : Multiplicative R →* GL2.obj R := rootGL₀ R b

/-- The root `α(t₁, t₂) = t₁ t₂⁻¹`. -/
def ratio : Tor.obj R →* Gm.obj R :=
  (MonoidHom.fst (R : Type)ˣ (R : Type)ˣ) / (MonoidHom.snd (R : Type)ˣ (R : Type)ˣ)

variable {R}

theorem mat_diag (t : Tor.obj R) : mat (diag R t) = !![(t.1 : R), 0; 0, (t.2 : R)] := rfl

theorem mat_diag_inv (t : Tor.obj R) :
    mat (diag R t)⁻¹ = !![((t.1⁻¹ : Rˣ) : R), 0; 0, ((t.2⁻¹ : Rˣ) : R)] := rfl

theorem mat_rootGL (b : Bool) (x : Multiplicative R) :
    mat (rootGL R b x) = if b then !![1, x.toAdd; 0, 1] else !![1, 0; x.toAdd, 1] := rfl

theorem ratio_val (t : Tor.obj R) : Units.val (α := (R : Type)) (ratio R t) = t.1 * ↑t.2⁻¹ := by
  change ((t.1 / t.2 : (R : Type)ˣ) : R) = _
  rw [div_eq_mul_inv, Units.val_mul]

theorem ratio_inv_val (t : Tor.obj R) :
    Units.val (α := (R : Type)) (ratio R t)⁻¹ = t.2 * ↑t.1⁻¹ := by
  change (((t.1 / t.2)⁻¹ : (R : Type)ˣ) : R) = _
  rw [inv_div, div_eq_mul_inv, Units.val_mul]

theorem Tor_map_apply {S : CommAlgCat.{0} ℤ} (f : R ⟶ S) (t : Tor.obj R) :
    (Tor.map f).hom t = (Units.map f.hom.toRingHom.toMonoidHom t.1,
      Units.map f.hom.toRingHom.toMonoidHom t.2) := rfl

theorem GL2_map_diag {S : CommAlgCat.{0} ℤ} (f : R ⟶ S) (t : Tor.obj R) :
    (GL2.map f).hom (diag R t) = diag S ((Tor.map f).hom t) := by
  refine mat_ext fun i j => ?_
  rw [mat_map, mat_diag, mat_diag, Tor_map_apply]
  fin_cases i <;> fin_cases j <;> simp

theorem GL2_map_rootGL {S : CommAlgCat.{0} ℤ} (f : R ⟶ S) (b : Bool) (x : Multiplicative R) :
    (GL2.map f).hom (rootGL R b x) = rootGL S b (.ofAdd (f.hom x.toAdd)) := by
  refine mat_ext fun i j => ?_
  rw [mat_map, mat_rootGL, mat_rootGL]
  cases b <;> fin_cases i <;> fin_cases j <;> simp

theorem ratio_map {S : CommAlgCat.{0} ℤ} (f : R ⟶ S) (t : Tor.obj R) :
    ratio S ((Tor.map f).hom t) = Units.map f.hom.toRingHom.toMonoidHom (ratio R t) := by
  refine Units.ext ?_
  change Units.val (α := (S : Type)) (ratio S ((Tor.map f).hom t)) =
    f.hom (Units.val (α := (R : Type)) (ratio R t))
  rw [ratio_val, ratio_val, Tor_map_apply]
  simp

variable (R) in
/-- The diagonal torus `ι : T → GL₂`. -/
def torusι : Tor ⋙ forget₂ CommGrpCat GrpCat ⟶ GL2 where
  app R := GrpCat.ofHom (diag R)
  naturality _ _ f := GrpCat.hom_ext (MonoidHom.ext fun t => (GL2_map_diag f t).symm)

/-- The generators of `G_{±α}(S)`: the torus and the two root groups. -/
def gens (S : CommAlgCat.{0} ℤ) : Set (GL2.obj S) :=
  Set.range (torusι.app S).hom ∪ ⋃ b, Set.range (rootGL S b)

theorem closure_map_le {S S' : CommAlgCat.{0} ℤ} (f : S ⟶ S') :
    (Subgroup.closure (gens S)).map (GL2.map f).hom ≤ Subgroup.closure (gens S') := by
  rw [MonoidHom.map_closure]
  refine Subgroup.closure_mono ?_
  rintro _ ⟨g, hg, rfl⟩
  rcases hg with ⟨t, rfl⟩ | hg
  · exact Or.inl ⟨(Tor.map f).hom t, (GL2_map_diag f t).symm⟩
  · obtain ⟨b, x, rfl⟩ := Set.mem_iUnion.1 hg
    exact Or.inr (Set.mem_iUnion.2 ⟨b, .ofAdd (f.hom x.toAdd), (GL2_map_rootGL f b x).symm⟩)

/-- `G_{±α}(R) ⊆ GL₂(R)`: the elements that, after some fppf covering `R → S`, lie in the
subgroup generated by the diagonal torus and the two root groups. -/
def carrierGL (R : CommAlgCat.{0} ℤ) : Subgroup (GL2.obj R) where
  carrier := {g | ∃ (S : CommAlgCat.{0} ℤ) (f : R ⟶ S), f.hom.toRingHom.FaithfullyFlat ∧
    f.hom.toRingHom.FinitePresentation ∧ (GL2.map f).hom g ∈ Subgroup.closure (gens S)}
  one_mem' := ⟨R, 𝟙 R, (isCover_id R).1, (isCover_id R).2, by rw [map_one]; exact one_mem _⟩
  mul_mem' := by
    rintro a b ⟨S₁, f₁, h₁, h₁', ha⟩ ⟨S₂, f₂, h₂, h₂', hb⟩
    obtain ⟨T, g₁, g₂, hc, hg⟩ := exists_pushout f₁ f₂ ⟨h₂, h₂'⟩
    have hT := IsCover.comp ⟨h₁, h₁'⟩ hg
    refine ⟨T, f₁ ≫ g₁, hT.1, hT.2, ?_⟩
    rw [map_mul]
    refine mul_mem ?_ ?_
    · rw [GL2_map_comp_apply]
      exact closure_map_le g₁ ⟨_, ha, rfl⟩
    · rw [hc, GL2_map_comp_apply]
      exact closure_map_le g₂ ⟨_, hb, rfl⟩
  inv_mem' := by
    rintro a ⟨S, f, h, h', ha⟩
    exact ⟨S, f, h, h', by rw [map_inv]; exact inv_mem ha⟩

theorem carrierGL_map_le {R S : CommAlgCat.{0} ℤ} (h : R ⟶ S) :
    (carrierGL R).map (GL2.map h).hom ≤ carrierGL S := by
  rintro _ ⟨g, ⟨S', f, hf, hf', hg⟩, rfl⟩
  obtain ⟨T, g₁, g₂, hc, hT⟩ := exists_pushout h f ⟨hf, hf'⟩
  refine ⟨T, g₁, hT.1, hT.2, ?_⟩
  rw [← GL2_map_comp_apply, hc, GL2_map_comp_apply]
  exact closure_map_le g₂ ⟨_, hg, rfl⟩

theorem mem_carrierGL_of_mem_gens {g : GL2.obj R} (hg : g ∈ gens R) : g ∈ carrierGL R :=
  ⟨R, 𝟙 R, (isCover_id R).1, (isCover_id R).2, by
    rw [GL2_map_id_apply]; exact Subgroup.subset_closure hg⟩

/-- `G_{±α} ⊆ GL₂` for the diagonal torus of `GL₂` over `ℤ` and the root `α = e₁ - e₂`,
`α(t₁, t₂) = t₁/t₂`, with root groups the upper and lower unipotent matrices (`O' = O = ℤ`). -/
def rootPairGL2 : AlgebraicGroup.RootPairSubgroup torusι (CommAlgCat.of ℤ ℤ) where
  carrier := carrierGL
  map_le := carrierGL_map_le
  cover := coverZ
  mem_iff_baseChange R g := ⟨fun hg => carrierGL_map_le _ ⟨g, hg, rfl⟩, fun ⟨S, f, hf, hf', hg⟩ =>
    have hc := IsCover.comp (f := CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft (R := ℤ)
      (S := ℤ) (A := R) (B := CommAlgCat.of ℤ ℤ))) (includeLeft_isCover coverZ R) ⟨hf, hf'⟩
    ⟨S, _ ≫ f, hc.1, hc.2, by rw [GL2_map_comp_apply]; exact hg⟩⟩
  α R _ := ratio R
  root R _ b := rootGL R b
  root_injective R _ b x y h := by
    have := congrArg (fun g => mat g (if b then 0 else 1) (if b then 1 else 0)) h
    apply Multiplicative.toAdd.injective
    cases b <;> simpa [mat_rootGL] using this
  conj_root R _ t b x := by
    refine mat_ext fun i j => ?_
    change mat (diag R t * rootGL R b (.ofAdd x) * (diag R t)⁻¹) i j = _
    simp only [mat_mul, mat_diag, mat_diag_inv, mat_rootGL]
    cases b <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first
        | linear_combination (-x) * ratio_inv_val t
        | linear_combination (-x) * ratio_val t
  α_natural _ _ _ f t := ratio_map f t
  root_natural _ _ _ f b x := GL2_map_rootGL f b (.ofAdd x)
  mem_iff _ _ _ := Iff.rfl

/-- `A_{±α} = T/Z_{±α} = 𝔾_m` for `GL₂` over `ℤ`: the quotient map is `α(t₁, t₂) = t₁/t₂`, whose
kernel is the scalar torus, the centre of `GL₂`. -/
def rankOneGL2 : rootPairGL2.RankOneQuotient where
  A := Gm
  corepresentable := gmCorep.isCorepresentable
  q := { app R := CommGrpCat.ofHom (ratio R)
         naturality R S f := by
           refine CommGrpCat.hom_ext (MonoidHom.ext fun t => Units.ext ?_)
           change Units.val (α := (S : Type)) (ratio S ((Tor.map f).hom t)) =
             f.hom (Units.val (α := (R : Type)) (ratio R t))
           rw [ratio_val, ratio_val, Tor_map_apply]
           simp }
  ker_eq R t := by
    change ratio R t = 1 ↔ diag R t ∈ AlgebraicGroup.centerOf GL2 carrierGL R
    constructor
    · intro h
      have h' : (t.1 : R) = t.2 := by
        have := congrArg Units.val h
        exact Units.mul_inv_eq_one.1 ((ratio_val t).symm.trans this)
      refine ⟨mem_carrierGL_of_mem_gens (Or.inl ⟨t, rfl⟩), fun S f g _ => ?_⟩
      rw [GL2_map_diag]
      have h'' : (((Tor.map f).hom t).1 : S) = ((Tor.map f).hom t).2 := by
        rw [Tor_map_apply]; simp [h']
      generalize (Tor.map f).hom t = s at h'' ⊢
      show diag S s * g = g * diag S s
      refine mat_ext fun i j => ?_
      simp only [mat_mul, mat_diag]
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm, h'']
    · intro h
      have hc := h.2 R (𝟙 R) (rootGL R true (.ofAdd 1))
        (mem_carrierGL_of_mem_gens (Or.inr (Set.mem_iUnion.2 ⟨true, _, rfl⟩)))
      rw [GL2_map_id_apply] at hc
      have e := congrArg (fun g => mat g 0 1) hc.eq
      simp [mat_mul, mat_diag, mat_rootGL, Matrix.mul_apply, Fin.sum_univ_two] at e
      exact Units.ext ((ratio_val t).trans (Units.mul_inv_eq_one.2 e))
  locally_surjective R a := ⟨R, 𝟙 R, (isCover_id R).1, (isCover_id R).2, (a, 1), by
    rw [Gm_map_id_apply]; exact div_one a⟩
  split := ⟨fun _ _ => MulEquiv.refl _, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

end RootPairGL2

end ShimuraDatum.AxiomsSanity
