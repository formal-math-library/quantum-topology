import Canon.DefectTQFT.Orbifold.SpecialDatum
import Canon.Lemmas.DefectTQFT.Orbifold.GroupDatum
import Canon.Lemmas.DefectTQFT.Orbifold.PointedDatum
import Canon.Lemmas.FurtherTheory.Orbifold.FibonacciDatum
import Canon.Lemmas.FurtherTheory.Orbifold.GradedDatum
import Canon.Lemmas.FurtherTheory.Orbifold.MatrixDatum
import Canon.Lemmas.FurtherTheory.Orbifold.Rescaling
import Canon.Lemmas.FurtherNotions.CommutativeDatum
import Canon.Lemmas.FurtherNotions.OrbifoldMoves
import Canon.Lemmas.FurtherNotions.SpecialDatum.PushForward
import Canon.TensorCat.Basic

/-!
# Tests for special orbifold data

The scalars are the endomorphisms of `𝟙`, as in every fusion category, and `φ` is any automorphism
of `𝟙`.  Ribbon functors carry data to data.  Every commutative Δ-separable symmetric Frobenius
algebra `A` of a ribbon category is a datum with `T = A`.  In the pointed category of a bicharacter
with the twist `q(x) = b(x, x)` an object `g` is a special orbifold datum with trivial algebra, for
every surface weight `c`: then `α = 1 / (q c²)`, `ᾱ = q / c²` and `φ = 1 / c`.  The functions on
`ℤ/2` with the pairs of elements as `T` are a datum with an algebra of rank two and two sheets that
act differently; with an odd line of dimension `-1` the sheets have different weights, too.  The
Fibonacci category gives a datum by its morphisms `i ⊗ j ⟶ k` and its tetrahedra, with lines that
have no inverse.  The matrices over two lines of different degrees are a datum whose algebra neither
commutes nor braids symmetrically.  In every datum a bubble on a strand of `A` is `φ⁻² ψ²` times the
strand, a closed line has the same value whichever two of its sheets are free, and `α`, also with
bent legs, is an isomorphism of tensor products over `A`, which determines `ᾱ`.
-/

namespace DefectTQFT.SpecialDatumSanity

universe w v' u' v u

open CategoryTheory MonoidalCategory MonObj ComonObj TensorCat TensorCat.Pointed BraidedCategory

section Scalars

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

attribute [local instance] SpecialOrbifoldDatum.frobenius

/-- A closed line that ends a sheet of `A` and whose two free sheets have the weight `ψ²`. -/
def endingBubble {k : Type w} [Monoid k] [SMul k (End (𝟙_ C))] (D : SpecialOrbifoldDatum k θ) :
    D.A ⟶ 𝟙_ C :=
  let p₀ := actLeftBy D.bimodule.actLeft D.psi.hom
  let p₁ := actRightBy (actFactorFst D.bimodule.actRight) D.psi.hom
  (λ_ D.A).inv ≫ coevaluationTwisted θ D.T ▷ D.A ≫ (α_ (D.Tᘁ : C) D.T D.A).hom ≫
    (D.Tᘁ : C) ◁ ((p₁ ≫ p₁ ≫ p₀ ≫ p₀) ▷ D.A ≫ actFactorSnd D.bimodule.actRight) ≫
      ε_ D.T (D.Tᘁ : C)

/-- Over the endomorphisms of `𝟙` the weight `φ` is any automorphism of `𝟙`, and a bubble is
followed by `φ⁻²`. -/
theorem bubble_unitEnd (D : SpecialOrbifoldDatum (End (𝟙_ C)) θ) :
    endingBubble D = D.psi.hom ≫ D.psi.hom ≫ ε[D.A] ≫
      (Aut.unitsEndEquivAut (𝟙_ C) D.phi).inv ≫ (Aut.unitsEndEquivAut (𝟙_ C) D.phi).inv := by
  have h : D.phi ^ (-2 : ℤ) = D.phi⁻¹ * D.phi⁻¹ := by group
  refine D.loop_zero_fst.trans ?_
  rw [h, smul_eq_mul, _root_.mul_one]
  rfl

variable {k : Type w} [Monoid k] [SMul k (End (𝟙_ C))]

omit [BraidedCategory C] [RightRigidCategory C] in
/-- The factor of a bubble over any scalars is the one over the endomorphisms of `𝟙`. -/
theorem smul_map_zpow (e : k ≃* End (𝟙_ C)) (he : ∀ c, e c = c • 1) (φ : kˣ) :
    ((Units.mapEquiv e φ ^ (-2 : ℤ) : (End (𝟙_ C))ˣ) : End (𝟙_ C)) • (1 : End (𝟙_ C)) =
      ((φ ^ (-2 : ℤ) : kˣ) : k) • (1 : End (𝟙_ C)) := by
  rw [← map_zpow, smul_eq_mul, _root_.mul_one, ← he]
  rfl

/-- **The weight `φ` is any automorphism of `𝟙`**: the data over scalars `k` are the data over the
endomorphisms of `𝟙`, and only `φ` is written otherwise. -/
theorem exists_equiv_unitEnd (h : ∃ e : k ≃* End (𝟙_ C), ∀ c, e c = c • 1) :
    ∃ f : SpecialOrbifoldDatum k θ ≃ SpecialOrbifoldDatum (End (𝟙_ C)) θ, ∀ D,
      (f D).A = D.A ∧ HEq (f D).frobenius D.frobenius ∧ (f D).T = D.T ∧
        HEq (f D).bimodule D.bimodule ∧ HEq (f D).alpha D.alpha ∧ HEq (f D).alphaBar D.alphaBar ∧
          HEq (f D).psi D.psi ∧ (f D).phi.val = (D.phi : k) • 1 := by
  obtain ⟨e, he⟩ := h
  refine ⟨{
    toFun D := { D with
      exists_mulEquiv_end := ⟨MulEquiv.refl _, fun c => (_root_.mul_one c).symm⟩
      phi := Units.mapEquiv e D.phi
      loop_fst_snd := by rw [smul_map_zpow e he]; exact D.loop_fst_snd
      loop_zero_fst := by rw [smul_map_zpow e he]; exact D.loop_zero_fst
      loop_zero_snd := by rw [smul_map_zpow e he]; exact D.loop_zero_snd }
    invFun D := { D with
      exists_mulEquiv_end := ⟨e, he⟩
      phi := (Units.mapEquiv e).symm D.phi
      loop_fst_snd := by
        rw [← smul_map_zpow e he, MulEquiv.apply_symm_apply]; exact D.loop_fst_snd
      loop_zero_fst := by
        rw [← smul_map_zpow e he, MulEquiv.apply_symm_apply]; exact D.loop_zero_fst
      loop_zero_snd := by
        rw [← smul_map_zpow e he, MulEquiv.apply_symm_apply]; exact D.loop_zero_snd }
    left_inv D := by
      cases D
      simp only [MulEquiv.symm_apply_apply]
    right_inv D := by
      cases D
      simp only [MulEquiv.apply_symm_apply] },
    fun D => ⟨rfl, HEq.rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, he _⟩⟩

/-- **Fusion categories.**  Their scalars are the endomorphisms of `𝟙`. -/
theorem exists_mulEquiv_fusion {C : Type u} [Category.{v} C] [MonoidalCategory C] {k : Type w}
    [Field k] [Preadditive C] [Linear k C] [IsFusion k C] :
    ∃ e : k ≃* End (𝟙_ C), ∀ c, e c = c • 1 :=
  ⟨(RingEquiv.ofBijective _ (IsFusion.unit_end (k := k) (C := C))).toMulEquiv,
    Algebra.algebraMap_eq_smul_one⟩

open Functor in
/-- **Ribbon functors.**  The image of a datum under a ribbon functor is a datum. -/
theorem exists_datum_map {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D]
    [RightRigidCategory D] {θ' : 𝟭 D ≅ 𝟭 D} (F : C ⥤ D) [F.Braided] (hF : IsRibbonFunctor F θ θ')
    (E : SpecialOrbifoldDatum (End (𝟙_ C)) θ) :
    ∃ E' : SpecialOrbifoldDatum (End (𝟙_ D)) θ', E'.A = F.obj E.A ∧ E'.T = F.obj E.T ∧
      HEq E'.frobenius.mul (LaxMonoidal.μ F E.A E.A ≫ F.map μ[E.A]) ∧
      HEq E'.frobenius.comul (F.map Δ[E.A] ≫ OplaxMonoidal.δ F E.A E.A) ∧
      HEq E'.bimodule.actLeft (LaxMonoidal.μ F E.A E.T ≫ F.map E.bimodule.actLeft) ∧
      HEq E'.bimodule.actRight (F.obj E.T ◁ LaxMonoidal.μ F E.A E.A ≫
        LaxMonoidal.μ F E.T (E.A ⊗ E.A) ≫ F.map E.bimodule.actRight) ∧
      HEq E'.alpha (LaxMonoidal.μ F E.T E.T ≫ F.map E.alpha ≫ OplaxMonoidal.δ F E.T E.T) ∧
      HEq E'.alphaBar (LaxMonoidal.μ F E.T E.T ≫ F.map E.alphaBar ≫ OplaxMonoidal.δ F E.T E.T) ∧
      HEq E'.psi (F.mapIso E.psi) ∧
      E'.phi.val = LaxMonoidal.ε F ≫ F.map E.phi.val ≫ OplaxMonoidal.η F :=
  ⟨FurtherNotions.PushForward.datum F hF E, rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl,
    HEq.rfl, HEq.rfl, rfl⟩

/-- **Commutative algebras.**  In every ribbon category a commutative Δ-separable symmetric
Frobenius algebra `A` with `T = A`, `α = ᾱ = μ ≫ Δ` and trivial weights is a special orbifold
datum. -/
theorem exists_datum_commutative (A : C) [i : FrobeniusObj A] [IsCommMonObj A] (hθ : IsRibbon θ)
    (hs : IsSymmetricAlgebra A θ ε[A]) (hA : Δ[A] ≫ μ[A] = 𝟙 A) :
    ∃ D : SpecialOrbifoldDatum (End (𝟙_ C)) θ, D.A = A ∧ D.T = A ∧ HEq D.frobenius i ∧
      HEq D.bimodule.actLeft μ[A] ∧ HEq D.alpha (μ[A] ≫ Δ[A]) ∧ HEq D.alphaBar (μ[A] ≫ Δ[A]) ∧
        HEq D.psi (Iso.refl A) ∧ D.phi = 1 :=
  ⟨FurtherNotions.CommutativeDatum.datum A ⟨MulEquiv.refl _, fun c => (_root_.mul_one c).symm⟩ hθ hs hA,
    rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, rfl⟩

end Scalars

attribute [local instance] FrobeniusObj.instTensorUnit Pointed.fact_prime_seven
  RelationModel.braided RelationModel.rightRigid

variable {G : Type u} [AddCommGroup G] {k : Type v} [Field k] (b : Bicharacter G k)

/-- Every line of the pointed category of a bicharacter is a special orbifold datum with any
surface weight and trivial algebra. -/
theorem exists_datum_line (g : G) (c : kˣ) :
    ∃ D : SpecialOrbifoldDatum k (Pointed.quadraticTwist b), D.T.deg = g ∧ D.phi = c⁻¹ :=
  ⟨pointedDatum b g c, rfl, rfl⟩

/-- The line `1` over `ℤ/7`, with `q = 2`, is a special orbifold datum. -/
theorem exists_datum_line_one :
    ∃ D : SpecialOrbifoldDatum (ZMod 7) (Pointed.quadraticTwist bicharThree), D.T.deg = 1 :=
  ⟨pointedDatum bicharThree 1 1, rfl⟩

/-- In every datum on lines, `α` carries the inverse of the self-braiding of `T` and of the
square of the weight of a surface. -/
theorem scalar_alpha_mul (D : SpecialOrbifoldDatum k (Pointed.quadraticTwist b))
    (ha : scalar D.alpha ≠ 0) :
    scalar D.alpha * scalar (actLeftBy D.bimodule.actLeft D.psi.hom) ^ 2 *
      b.toFun D.T.deg D.T.deg = 1 := by
  have h := congrArg scalar D.pentagon
  simp only [scalar_comp, scalar_whiskerLeft, scalar_whiskerRight, scalar_tensorHom,
    scalar_associator_hom, scalar_associator_inv, scalar_braiding_inv, _root_.one_mul,
    _root_.mul_one, Units.val_inv_eq_inv_val] at h
  have hq := (b.toFun D.T.deg D.T.deg).ne_zero
  field_simp at h
  linear_combination -h

/-- The crossing in the pentagon is the inverse braiding: on the line `1` over `ℤ/7`, with
`q = 2` and trivial weight, `α` is `4`, and no datum has `α = 2`. -/
theorem not_alpha_eq_two
    (D : SpecialOrbifoldDatum (ZMod 7) (Pointed.quadraticTwist bicharThree))
    (hT : D.T.deg = 1) (hψ : scalar (actLeftBy D.bimodule.actLeft D.psi.hom) = 1) :
    scalar D.alpha ≠ 2 := by
  intro h
  have h' := scalar_alpha_mul bicharThree D (by rw [h]; decide)
  rw [h, hψ, hT] at h'
  revert h'
  decide

/-- For the datum on the line `g` the product `α q c²` is `1`. -/
theorem scalar_alpha_pointedDatum (g : G) (c : kˣ) :
    scalar (pointedDatum b g c).alpha * b.toFun g g * c ^ 2 = 1 := by
  show ((b.toFun g g * c ^ 2)⁻¹ : kˣ) * (b.toFun g g : k) * (c : k) ^ 2 = 1
  rw [_root_.mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul, Units.inv_mul]

/-- In every datum on lines the weight of a 3-stratum is, up to a sign, the inverse of that of a
surface. -/
theorem phi_mul_weight_sq (D : SpecialOrbifoldDatum k (Pointed.quadraticTwist b)) :
    ((D.phi : k) * scalar D.psi.hom) ^ 2 = 1 := by
  have h := congrArg scalar D.bubble_zero_fst
  have h1 := congrArg scalar (MonObj.one_mul D.A)
  have h2 := congrArg scalar (ComonObj.counit_comul D.A)
  have h3 := congrArg scalar D.comul_mul
  have h4 := congrArg scalar D.bimodule.one_actLeft
  have h5 := congrArg scalar D.bimodule.actRight_one
  simp only [scalar_comp, scalar_id, scalar_whiskerLeft, scalar_whiskerRight, scalar_tensorHom,
    scalar_associator_hom, scalar_leftUnitor_hom, scalar_leftUnitor_inv,
    scalar_rightUnitor_hom, scalar_rightUnitor_inv, scalar_braiding_hom, scalar_coevaluation,
    scalar_evaluation, scalar_smul, scalar_autOfUnits_hom_app,
    deg_rightDual, MonObj.tensorObj.one_def, _root_.one_mul, _root_.mul_one, coevaluationTwisted,
    actRightBy, actLeftBy, actFactorFst, actFactorSnd, Pointed.quadraticTwist,
      Bicharacter.quadratic,
    b.neg_right] at h h1 h2 h3 h4 h5
  have hp : scalar D.psi.hom * scalar D.psi.inv = 1 := by
    rw [← scalar_comp, Iso.hom_inv_id, scalar_id]
  have he : scalar η[D.A] * scalar ε[D.A] = 1 := by
    linear_combination (scalar η[D.A] * scalar μ[D.A]) * h2 - (scalar η[D.A] * scalar ε[D.A]) * h3 +
      h1
  have hq : ((b.toFun D.T.deg D.T.deg)⁻¹ : kˣ) * (b.toFun D.T.deg D.T.deg : k) = 1 :=
    Units.inv_mul _
  set f : k := ((D.phi ^ (-2 : ℤ) : kˣ) : k) with hf
  have hff : f * (D.phi : k) ^ 2 = 1 := by
    rw [hf, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    simp [zpow_neg]
  rw [hq, smul_eq_mul] at h
  have hf' : scalar D.psi.hom ^ 4 = f * scalar D.psi.hom ^ 2 := by
    linear_combination scalar η[D.A] * h + (f * scalar D.psi.hom ^ 2) * he -
      (scalar D.psi.hom ^ 4 * (scalar η[D.A] * scalar D.bimodule.actLeft) ^ 2 *
        ((scalar η[D.A] * scalar η[D.A] * scalar D.bimodule.actRight) ^ 2 +
          scalar η[D.A] * scalar η[D.A] * scalar D.bimodule.actRight + 1)) * h5 -
      (scalar D.psi.hom ^ 4 * (scalar η[D.A] * scalar D.bimodule.actLeft + 1)) * h4
  have hpf : scalar D.psi.hom ^ 2 = f := by
    calc scalar D.psi.hom ^ 2
        = scalar D.psi.hom ^ 4 * scalar D.psi.inv ^ 2 := by
          linear_combination -(scalar D.psi.hom ^ 2) *
            (scalar D.psi.hom * scalar D.psi.inv + 1) * hp
      _ = f * (scalar D.psi.hom * scalar D.psi.inv) ^ 2 := by rw [hf']; ring
      _ = f := by rw [hp]; ring
  linear_combination ((D.phi : k) ^ 2) * hpf + hff

/-- The bubble carries `φ⁻²`: with surfaces of weight `2` over `ℤ/7` the square of `φ` is `2`. -/
theorem phi_sq_eq_two
    (D : SpecialOrbifoldDatum (ZMod 7) (Pointed.quadraticTwist bicharThree))
    (hψ : scalar D.psi.hom = 2) : (D.phi : ZMod 7) ^ 2 = 2 := by
  have h := phi_mul_weight_sq bicharThree D
  rw [hψ, mul_pow] at h
  generalize (D.phi : ZMod 7) ^ 2 = x at h ⊢
  revert x
  decide

open RelationModel in
/-- The functions on `ℤ/2`, the pairs `(a, b)` with `a + b` on the left and `a`, `b` on the two
sheets, reassociation and weight `1` are a special orbifold datum. -/
theorem exists_datum_two :
    ∃ D : SpecialOrbifoldDatum ℂ (Iso.refl (𝟭 HMat)),
      D.A = twoAlg ∧ D.T = twoLine ∧ HEq D.frobenius twoFrobenius ∧
        HEq D.bimodule twoBimodule ∧ HEq D.alpha twoAlpha ∧ HEq D.alphaBar twoAlphaBar ∧
        HEq D.psi (Iso.refl twoAlg) :=
  ⟨twoDatum, rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

open RelationModel FurtherTheory.SignedModel in
/-- The lines graded by `ℤ/2` with an odd line of dimension `-1`, where an odd sheet has the weight
`i`, are a special orbifold datum. -/
theorem exists_datum_odd :
    ∃ D : SpecialOrbifoldDatum ℂ (Iso.refl (𝟭 HMat)),
      D.A = twoAlg ∧ D.T = twoLine ∧ HEq D.frobenius twoFrobenius ∧
        HEq D.bimodule twoBimodule ∧ HEq D.alpha oddAlpha ∧ HEq D.alphaBar oddAlphaBar ∧
        HEq D.psi oddPsi :=
  ⟨oddDatum, rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

open FurtherTheory.FibonacciModel in
/-- The Fibonacci category over `ℤ/19`: the functions on its simple objects, the morphisms
`i ⊗ j ⟶ k` as lines, its tetrahedra and the square roots of the dimensions as weights are a special
orbifold datum, and `φ⁻²` is the sum of the squares of the dimensions. -/
theorem exists_datum_fibonacci :
    ∃ D : SpecialOrbifoldDatum (ZMod 19) (FurtherTheory.DegreeMat.twist bicharUnit),
      D.A = fibAlg ∧ D.T = fibLine ∧ HEq D.frobenius fibFrobenius ∧
        HEq D.bimodule fibBimodule ∧ HEq D.alpha fibAlpha ∧ HEq D.alphaBar fibAlphaBar ∧
        HEq D.psi fibPsi ∧ (D.phi : ZMod 19) ^ 2 * (1 ^ 2 + 5 ^ 2) = 1 :=
  ⟨fibDatum, rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, by
    show (12 : ZMod 19) ^ 2 * (1 ^ 2 + 5 ^ 2) = 1
    decide⟩

open FurtherTheory.MatrixModel in
/-- The matrices over two lines `X` of degrees `0` and `1`, over `ℤ/7` with `q = 2`, the bimodule
`X ⊗ X* ⊗ X*` and weight `1` are a special orbifold datum. -/
theorem exists_datum_matrices :
    ∃ D : SpecialOrbifoldDatum (ZMod 7) (FurtherTheory.DegreeMat.twist bicharThree),
      D.A = matAlg ∧ D.T = matLine ∧ HEq D.frobenius matFrobenius ∧
        HEq D.bimodule matBimodule ∧ HEq D.alpha matAlpha ∧ HEq D.alphaBar matAlphaBar ∧
        HEq D.psi (Iso.refl matAlg) :=
  ⟨matDatum, rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

/-- The algebra of a datum need not be commutative, nor braid with itself in a symmetric way. -/
theorem exists_datum_noncommutative :
    ∃ D : SpecialOrbifoldDatum (ZMod 7) (FurtherTheory.DegreeMat.twist bicharThree),
      (β_ D.A D.A).hom ≫ μ[D.A] ≠ μ[D.A] ∧ (β_ D.A D.A).hom ≠ (β_ D.A D.A).inv :=
  ⟨FurtherTheory.MatrixModel.matDatum, FurtherTheory.MatrixModel.braiding_mul_ne,
    FurtherTheory.MatrixModel.braiding_ne_inv⟩

/-- The trivial twist of the braided category of `bicharThree` is no ribbon structure, so it has no
special orbifold datum. -/
theorem not_trivialTwist
    (D : SpecialOrbifoldDatum (ZMod 7) (Pointed.autOfUnits (b := bicharThree) fun _ => 1)) :
    False := by
  have h := (isTwist_autOfUnits_iff _).1 ((isRibbon_autOfUnits_iff _).1 D.isRibbon).1 1 1
  revert h
  decide

/-- The scalars are the endomorphisms of `𝟙` and no others: over `ℤ/7` no datum has the integers as
scalars. -/
theorem not_scalars_int (D : SpecialOrbifoldDatum ℤ (Pointed.quadraticTwist bicharThree)) :
    False := by
  obtain ⟨e, he⟩ := D.exists_mulEquiv_end
  have h : e 7 = e 0 := by
    rw [he, he]
    exact hom_ext (by decide)
  exact absurd (e.injective h) (by decide)

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A right module endomorphism of a Frobenius algebra passes the comultiplication. -/
theorem comul_whiskerRight {A : C} [FrobeniusObj A] {f : A ⟶ A} (h : μ[A] ≫ f = f ▷ A ≫ μ[A]) :
    Δ[A] ≫ f ▷ A = f ≫ Δ[A] := by
  have e : Δ[A] = (ρ_ A).inv ≫ A ◁ η[A] ≫ A ◁ Δ[A] ≫ (α_ A A A).inv ≫ μ[A] ▷ A := by
    rw [← FrobeniusObj.mul_comul', mul_one_assoc, Iso.inv_hom_id_assoc]
  calc
    _ = (ρ_ A).inv ≫ A ◁ η[A] ≫ A ◁ Δ[A] ≫ (α_ A A A).inv ≫ (μ[A] ≫ f) ▷ A := by
      nth_rw 1 [e]; simp
    _ = _ := by
      rw [h, comp_whiskerRight, ← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
        whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc, ← e]

variable [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C]
  {θ : 𝟭 C ≅ 𝟭 C}

attribute [local instance] SpecialOrbifoldDatum.frobenius

/-- A strand of `A` with a closed line that its third sheet joins to the strand and whose two free
sheets have the weight `ψ²`. -/
def strandWithBubble {k : Type w} [CommRing k] [Linear k C] [MonoidalLinear k C]
    (D : SpecialOrbifoldDatum k θ) : D.A ⟶ D.A :=
  let p₁ := actRightBy (actFactorFst D.bimodule.actRight) D.psi.hom
  let p₂ := actRightBy (actFactorSnd D.bimodule.actRight) D.psi.hom
  Δ[D.A] ≫ ((ρ_ D.A).inv ≫ D.A ◁ (η_ D.T (D.Tᘁ : C) ≫ (p₂ ≫ p₂ ≫ p₁ ≫ p₁) ▷ (D.Tᘁ : C)) ≫
      (α_ D.A D.T (D.Tᘁ : C)).inv ≫ D.bimodule.actLeft ▷ (D.Tᘁ : C) ≫
        evaluationTwisted θ D.T) ▷ D.A ≫ (λ_ D.A).hom

/-- **The bubble on a sheet.**  A closed line, weighted on its two free sides and joined to a strand
of `A`, is `φ⁻² ψ²` times that strand. -/
theorem bubble_on_strand {k : Type w} [CommRing k] [Linear k C] [MonoidalLinear k C]
    (D : SpecialOrbifoldDatum k θ) :
    strandWithBubble D = ((D.phi ^ (-2 : ℤ) : kˣ) : k) • (D.psi.hom ≫ D.psi.hom) := by
  dsimp only [strandWithBubble]
  have h := comul_whiskerRight (A := D.A) D.psi_mul_right
  rw [show _ = _ from D.bubble_fst_snd]
  simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
    comp_whiskerRight, Category.assoc]
  rw [reassoc_of% h, reassoc_of% h, counit_comul_assoc, Iso.inv_hom_id, Category.comp_id]

/-- The weights of a datum are free up to a scalar `c`: with `c ψ` and `c⁻¹ φ` the maps `c⁻² α` and
`c⁻² ᾱ` satisfy the moves. -/
theorem exists_datum_rescaled {k : Type w} [Field k] [Linear k C] [MonoidalLinear k C]
    (D : SpecialOrbifoldDatum k θ) (c : kˣ) :
    ∃ E : SpecialOrbifoldDatum k θ, E.phi = c⁻¹ * D.phi ∧
      HEq E.alpha (((c ^ (-2 : ℤ) : kˣ) : k) • D.alpha) ∧
        HEq E.alphaBar (((c ^ (-2 : ℤ) : kˣ) : k) • D.alphaBar) ∧
          HEq E.psi.hom ((c : k) • D.psi.hom) ∧ HEq E.bimodule D.bimodule :=
  ⟨FurtherTheory.rescaledDatum D c, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

end General

section Moves

open SpecialOrbifoldDatum FurtherNotions

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C] {k : Type w} [Field k]
  [Linear k C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The dimension of the algebra is the counit of its unit. -/
theorem ribbonDim_algebra : ribbonDim θ D.A = η[D.A] ≫ ε[D.A] :=
  (ribbonTrace_centralEnd D.isRibbon D.symmetric D.comul_mul (g := 𝟙 D.A)
    ⟨by simp, by simp⟩).trans (by rw [Category.id_comp])

/-- The weight on one of the three sheets at `T`: that on the left, then the two on the right. -/
def weight : Fin 3 → (D.T ⟶ D.T) :=
  ![actLeftBy D.bimodule.actLeft D.psi.hom, actRightBy D.actFst D.psi.hom,
    actRightBy D.actSnd D.psi.hom]

/-- A closed line with the squares of the weights on two of its sheets has the value
`φ⁻² ε(ψ² 1)`, whichever two sheets they are. -/
theorem ribbonTrace_weight {i j : Fin 3} (h : i ≠ j) :
    ribbonTrace θ (weight D i ≫ weight D i ≫ weight D j ≫ weight D j) =
      ((D.phi ^ (-2 : ℤ) : kˣ) : k) • (η[D.A] ≫ D.psi.hom ≫ D.psi.hom ≫ ε[D.A]) := by
  have hc (f g : D.T ⟶ D.T) : ribbonTrace θ (f ≫ f ≫ g ≫ g) = ribbonTrace θ (g ≫ g ≫ f ≫ f) := by
    simpa using ribbonTrace_comm θ (f ≫ f) (g ≫ g)
  have h₁₂ := OrbifoldMoves.ribbonTrace_fst_snd D
  have h₀₁ := OrbifoldMoves.ribbonTrace_left D 0
  have h₀₂ := OrbifoldMoves.ribbonTrace_left D 1
  fin_cases i <;> fin_cases j
  exacts [absurd rfl h, (hc _ _).trans h₀₁, (hc _ _).trans h₀₂, h₀₁, absurd rfl h,
    (hc _ _).trans h₁₂, h₀₂, h₁₂, absurd rfl h]

/-- Each of the three sheets on the right of `α` has the same weight before and behind it. -/
theorem weight_alpha : weight D 1 ▷ D.T ≫ D.alpha = D.alpha ≫ D.T ◁ weight D 1 ∧
    D.T ◁ weight D 1 ≫ D.alpha = D.alpha ≫ D.T ◁ weight D 2 ∧
      D.T ◁ weight D 2 ≫ D.alpha = D.alpha ≫ weight D 2 ▷ D.T :=
  ⟨D.alpha_sheetWeight_first, D.alpha_sheetWeight_second, D.alpha_sheetWeight_third⟩

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Where idempotents split, as in a fusion category, the tensor product over the algebra is the
image of the contraction. -/
theorem exists_isTensorOver [IsIdempotentComplete C] {M N : C} (P : BimoduleStructure D.A D.A M)
    (Q : BimoduleStructure D.A D.A N) :
    ∃ (X : C) (R : BimoduleStructure D.A D.A X) (p : M ⊗ N ⟶ X) (s : X ⟶ M ⊗ N),
      P.IsTensorOver Q R p ∧ s ≫ p = 𝟙 X ∧ p ≫ s = contraction P.actRight Q.actLeft :=
  OrbifoldMoves.exists_isTensorOver D.comul_mul P Q

/-- `T` with its left action and the right action of one of its two sheets. -/
def sheet (i : Fin 2) : BimoduleStructure D.A D.A D.T where
  actLeft := D.bimodule.actLeft
  actRight := D.actAt i
  one_actLeft := D.bimodule.one_actLeft
  mul_actLeft := D.bimodule.mul_actLeft
  actRight_one := D.actAt_one i
  actRight_mul := D.actAt_mul i
  actLeft_actRight := D.actLeft_actAt i

/-- The dual of `T` with the two dual actions. -/
def dualSheet (i : Fin 2) : BimoduleStructure D.A D.A (D.Tᘁ : C) where
  actLeft := dualActRight θ (D.actAt i)
  actRight := dualActLeft D.bimodule.actLeft
  one_actLeft := dualActRight_one D.isRibbon (D.actAt_one i)
  mul_actLeft := dualActRight_mul D.isRibbon (D.actAt_mul i)
  actRight_one := dualActLeft_one D.bimodule.one_actLeft
  actRight_mul := dualActLeft_mul D.bimodule.mul_actLeft
  actLeft_actRight := dualActRight_dualActLeft D.isRibbon (D.actLeft_actAt i)

variable {D} {X Y : C} {P : BimoduleStructure D.A D.A X} {Q : BimoduleStructure D.A D.A Y}

/-- A map of bimodules over the algebra. -/
def IsLinear (P : BimoduleStructure D.A D.A X) (Q : BimoduleStructure D.A D.A Y) (f : X ⟶ Y) :
    Prop :=
  D.A ◁ f ≫ Q.actLeft = P.actLeft ≫ f ∧ f ▷ D.A ≫ Q.actRight = P.actRight ≫ f

/-- **`α` is an isomorphism `T ⊗₂ T ≅ T ⊗₁ T` of bimodules.** -/
theorem exists_iso_alpha {p : D.T ⊗ D.T ⟶ X} {q : D.T ⊗ D.T ⟶ Y} {t : Y ⟶ D.T ⊗ D.T}
    (hp : (sheet D 1).IsTensorOver (sheet D 0) P p)
    (hq : (sheet D 0).IsTensorOver (sheet D 1) Q q)
    (ht : q ≫ t = contraction D.actFst D.bimodule.actLeft) :
    ∃ e : X ≅ Y, D.alpha = p ≫ e.hom ≫ t ∧ IsLinear P Q e.hom := by
  let W := whiskerLeftIso D.T (D.leftWeight ≪≫ D.leftWeight)
  have hW (i : Fin 2) : W.hom ≫ contraction (D.actAt i) D.bimodule.actLeft =
      contraction (D.actAt i) D.bimodule.actLeft ≫ W.hom :=
    whiskerLeft_comp_contraction D (by
      have h := D.actLeft_leftWeight
      simp [h, reassoc_of% h])
  have hW' (i : Fin 2) : contraction (D.actAt i) D.bimodule.actLeft ≫ W.inv =
      W.inv ≫ contraction (D.actAt i) D.bimodule.actLeft := by
    rw [Iso.comp_inv_eq, Category.assoc, ← hW, Iso.inv_hom_id_assoc]
  obtain ⟨e, he⟩ := OrbifoldMoves.exists_iso hp hq D.comul_mul W W (hW 1)
    (D.alpha_alphaBar.trans (hW' 1)) (D.alphaBar_alpha.trans (hW' 0))
  refine ⟨e, ?_, OrbifoldMoves.comp_actLeft hp hq D.comul_mul D.alpha_left he,
    OrbifoldMoves.comp_actRight hp hq D.comul_mul D.alpha_right_second he⟩
  rw [reassoc_of% he, ht]
  exact D.alpha_contraction.symm

/-- **`ᾱ` is determined by `α`**: it is the only map out of `T ⊗₁ T` that is inverse to `α` with the
square of the weight on the sheet on the left. -/
theorem eq_alphaBar_iff (D : SpecialOrbifoldDatum k θ) {f : D.T ⊗ D.T ⟶ D.T ⊗ D.T} :
    f = D.alphaBar ↔
    contraction D.actFst D.bimodule.actLeft ≫ f = f ∧
      D.alpha ≫ D.T ◁ (weight D 0 ≫ weight D 0) ≫ f ≫ D.T ◁ (weight D 0 ≫ weight D 0) =
        contraction D.actSnd D.bimodule.actLeft := by
  let W := whiskerLeftIso D.T (D.leftWeight ≪≫ D.leftWeight)
  have h₁ : D.alphaBar ≫ W.hom ≫ D.alpha = contraction D.actFst D.bimodule.actLeft ≫ W.inv :=
    D.alphaBar_alpha
  have h₂ : D.alpha ≫ W.hom ≫ D.alphaBar ≫ W.hom =
      contraction D.actSnd D.bimodule.actLeft := by
    have h : D.alpha ≫ W.hom ≫ D.alphaBar = contraction D.actSnd D.bimodule.actLeft ≫ W.inv :=
      D.alpha_alphaBar
    rw [reassoc_of% h, W.inv_hom_id, Category.comp_id]
  refine ⟨fun h => h ▸ ⟨D.contraction_alphaBar, h₂⟩, fun ⟨h, hf⟩ => ?_⟩
  have key {g : D.T ⊗ D.T ⟶ D.T ⊗ D.T} (hg : contraction D.actFst D.bimodule.actLeft ≫ g = g) :
      D.alphaBar ≫ W.hom ≫ D.alpha ≫ W.hom ≫ g = g := by
    rw [reassoc_of% h₁, W.inv_hom_id_assoc, hg]
  have hf' : D.alpha ≫ W.hom ≫ f = D.alpha ≫ W.hom ≫ D.alphaBar :=
    (cancel_mono W.hom).1 (by
      rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc]
      exact hf.trans h₂.symm)
  exact (key h).symm.trans ((congrArg (D.alphaBar ≫ W.hom ≫ ·) hf').trans
    (key D.contraction_alphaBar))

/-- **`α` with its second legs bent and crossed is an isomorphism**, too, from the product over the
first sheet to that over the second. -/
theorem exists_iso_crossedCap {p : D.T ⊗ (D.Tᘁ : C) ⟶ X} {q : D.T ⊗ (D.Tᘁ : C) ⟶ Y}
    (hp : (sheet D 0).IsTensorOver (dualSheet D 0) P p)
    (hq : (sheet D 1).IsTensorOver (dualSheet D 1) Q q) :
    ∃ e : X ≅ Y, p ≫ e.hom = crossedCap θ D.alpha ≫ q :=
  OrbifoldMoves.exists_iso hp hq D.comul_mul
    (whiskerRightIso (D.sheetWeight 0 ≪≫ D.sheetWeight 0) _)
    (whiskerRightIso (D.sheetWeight 1 ≪≫ D.sheetWeight 1) _)
    (whiskerRight_comp_contraction D (by
      have h := D.actAt_sheetWeight 0 0
      simp [sheet, h, reassoc_of% h]))
    D.crossed_alpha_alphaBar D.crossed_alphaBar_alpha

/-- **`α` with its first output and its second input bent is an isomorphism**, too. -/
theorem exists_iso_bentLeftTop {p : (D.Tᘁ : C) ⊗ D.T ⟶ X} {q : D.T ⊗ (D.Tᘁ : C) ⟶ Y}
    {i j : Fin 2} (hp : (dualSheet D i).IsTensorOver (sheet D j) P p)
    (hq : (sheet D 1).IsTensorOver (dualSheet D 0) Q q) :
    ∃ e : X ≅ Y, p ≫ e.hom = bentLeftTop D.alpha ≫ q :=
  OrbifoldMoves.exists_iso hp hq D.comul_mul (whiskerLeftIso _ (D.leftWeight ≪≫ D.leftWeight))
    (whiskerRightIso (D.sheetWeight 1 ≪≫ D.sheetWeight 1) _)
    (whiskerLeft_comp_contraction D (by
      have h := D.actLeft_leftWeight
      simp [sheet, h, reassoc_of% h]))
    D.bent_alpha_alphaBar D.bent_alphaBar_alpha

end Moves

end DefectTQFT.SpecialDatumSanity
