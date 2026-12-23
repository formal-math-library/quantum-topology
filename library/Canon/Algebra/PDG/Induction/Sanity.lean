/-
Tests for the induction of p-DG modules.
-/
import Canon.Algebra.PDG.Induction
import Canon.Algebra.PDG.Restrict.Sanity
import Canon.Lemmas.PDG.InductionAdjunction
import Canon.Lemmas.PDG.Morita.RegularAdjunction
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Tests for induction

The tensor product over `B` obeys its relations, has the differential and the degrees of the source
and is left adjoint to restriction. It takes the free module to the free module along a unital
morphism and to the column `A φ(1)` along the corner of the matrices.
The induction is unique, is the identity along the identity and over the ground field is the left
adjoint of restriction. Along the augmentation of `𝔽₃[x]` it is not the tensor product itself:
the free module twisted by `x` is zero in the derived category and its tensor product is not.
-/

noncomputable section

open CategoryTheory MvPolynomial Module TensorProduct

namespace PDG

namespace InductionSanity

open Fixture RestrictSanity
open ModuleSanity (threeAlg threeGrading mem_threeGrading)

universe u

section Laws

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : Alg k p δ}
  (φ : AlgHom B A)

/-- Law. The class of `a φ(b) ⊗ n` is that of `a ⊗ b n`, and `A` acts on the left. -/
theorem inductionTensor_relation (N : Mod B) (a c : A.carrier) (b : B.carrier) (n : N.carrier) :
    N.inductionMk φ ((a * φ.toNonUnitalAlgHom b) ⊗ₜ[k] n) = N.inductionMk φ (a ⊗ₜ[k] (b • n)) ∧
      c • (show ((inductionTensor φ).obj N).carrier from N.inductionMk φ (a ⊗ₜ[k] n)) =
        (show ((inductionTensor φ).obj N).carrier from N.inductionMk φ ((c * a) ⊗ₜ[k] n)) :=
  ⟨AlgHom.mk_mul_tmul φ N a b n, AlgHom.smul_indTmul φ N c a n⟩

/-- Value. The differential is `∂ (a ⊗ n) = ∂ a ⊗ n + a ⊗ ∂ n`. -/
theorem inductionTensor_d (N : Mod B) (a : A.carrier) (n : N.carrier) :
    ((inductionTensor φ).obj N).d (N.inductionMk φ (a ⊗ₜ[k] n)) =
      (show ((inductionTensor φ).obj N).carrier from
        N.inductionMk φ (A.d a ⊗ₜ[k] n + a ⊗ₜ[k] N.d n)) :=
  rfl

/-- Value. The degree of `a ⊗ n` is the sum of those of `a` and `n`. -/
theorem inductionTensor_degree (N : Mod B) {i j : ℤ} {a : A.carrier} {n : N.carrier}
    (ha : a ∈ A.grading i) (hn : n ∈ N.grading j) :
    (show ((inductionTensor φ).obj N).carrier from N.inductionMk φ (a ⊗ₜ[k] n)) ∈
      ((inductionTensor φ).obj N).grading (i + j) :=
  ⟨_, Submodule.tmul_mem_tensorGrading ha hn, rfl⟩

/-- Value. A morphism `f` goes to `a ⊗ n ↦ a ⊗ f n`. -/
theorem inductionTensor_map {N N' : Mod B} (f : N ⟶ N') (a : A.carrier) (n : N.carrier) :
    ((inductionTensor φ).map f).toLinearMap (N.inductionMk φ (a ⊗ₜ[k] n)) =
      (show ((inductionTensor φ).obj N').carrier from
        N'.inductionMk φ (a ⊗ₜ[k] f.toLinearMap n)) :=
  rfl

/-- Give-back. The tensor product over `B` is left adjoint to restriction, on modules and on
homotopy categories. -/
theorem inductionTensor_adjunction :
    Nonempty (inductionTensor φ ⊣ restrictMod φ) ∧
      Nonempty (inductionTensorHomotopy φ ⊣ restrictHomotopy φ) :=
  ⟨⟨AlgHom.inductionAdjunction φ⟩, ⟨AlgHom.inductionHomotopyAdjunction φ⟩⟩

/-- Give-back. Along a unital morphism `A ⊗_B B` is `A`. -/
theorem inductionTensor_regular [h1 : Fact (φ.toNonUnitalAlgHom 1 = 1)] :
    Nonempty ((inductionTensor φ).obj (Mod.regular B) ≅ Mod.regular A) := by
  let u : Mod.regular B ⟶ (Mod.regular A).restrict φ :=
    { toLinearMap :=
        { toFun := fun b => ⟨φ.toNonUnitalAlgHom b, φ.map_one_mul b⟩
          map_add' := fun a b => Subtype.ext (map_add φ.toNonUnitalAlgHom a b)
          map_smul' := fun a b => Subtype.ext (map_mul φ.toNonUnitalAlgHom a b) }
      map_mem := φ.map_mem
      map_d := fun b => Subtype.ext (φ.map_d b) }
  let v : Mod.regular A ⟶ (Mod.regular B).induce φ :=
    { toLinearMap :=
        { toFun := fun a => AlgHom.indTmul φ (Mod.regular B) a (1 : B.carrier)
          map_add' := fun a b => (congrArg ((Mod.regular B).inductionMk φ)
            (add_tmul (show A.carrier from a) b (1 : B.carrier))).trans (map_add _ _ _)
          map_smul' := fun a b => (AlgHom.smul_indTmul φ (Mod.regular B) a b (1 : B.carrier)).symm }
      map_mem := fun i a ha => ⟨_, (add_zero i ▸ Submodule.tmul_mem_tensorGrading
        (ha : (a : A.carrier) ∈ A.grading i) B.isPDGAlgebra.graded.one_mem :), rfl⟩
      map_d := fun a => by
        refine Eq.trans ?_ ((Mod.regular B).induceD_mk φ _).symm
        have h : B.d 1 = 0 := by simpa using B.isPDGAlgebra.leibniz 1 1
        show _ = (Mod.regular B).inductionMk φ
          (A.d a ⊗ₜ[k] (1 : B.carrier) + (show A.carrier from a) ⊗ₜ[k] B.d 1)
        rw [h, tmul_zero, add_zero]
        rfl }
  refine ⟨⟨AlgHom.indUncurry φ u, v, ?_, ?_⟩⟩
  · refine Mod.Hom.ext (LinearMap.ext fun m => ?_)
    obtain ⟨x, rfl⟩ := ((Mod.regular B).inductionRel φ).mkQ_surjective m
    induction x using TensorProduct.induction_on with
    | zero =>
      rw [map_zero]
      exact (map_zero _).trans (map_zero _).symm
    | tmul a b =>
      show (Mod.regular B).inductionMk φ ((a * φ.toNonUnitalAlgHom b) ⊗ₜ[k] (1 : B.carrier)) =
        (Mod.regular B).inductionMk φ (a ⊗ₜ[k] b)
      exact (AlgHom.mk_mul_tmul φ (Mod.regular B) a b (1 : B.carrier)).trans
        (congrArg (fun y => (Mod.regular B).inductionMk φ (a ⊗ₜ[k] y))
          (mul_one (show B.carrier from b)))
    | add x y hx hy =>
      rw [map_add]
      exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm)
  · refine Mod.Hom.ext (LinearMap.ext fun a => ?_)
    show (show A.carrier from a) * φ.toNonUnitalAlgHom 1 = a
    rw [h1.out, mul_one]

/-- Law. The induction is determined up to isomorphism. -/
theorem isInduction_unique {F G : DerivedCategory B ⥤ DerivedCategory A} (hF : IsInduction φ F)
    (hG : IsInduction φ G) : Nonempty (F ≅ G) := by
  obtain ⟨θ, hθ⟩ := hF
  obtain ⟨θ', hθ'⟩ := hG
  let F' : (quasiIso B).Localization ⥤ DerivedCategory A := F
  let G' : (quasiIso B).Localization ⥤ DerivedCategory A := G
  let α : (quasiIso B).Q ⋙ F' ⟶ inductionTensorHomotopy φ ⋙ (quasiIso A).Q := θ
  let β : (quasiIso B).Q ⋙ G' ⟶ inductionTensorHomotopy φ ⋙ (quasiIso A).Q := θ'
  have : F'.IsLeftDerivedFunctor α (quasiIso B) := hθ
  have : G'.IsLeftDerivedFunctor β (quasiIso B) := hθ'
  exact ⟨G'.leftDerivedUnique F' α β (quasiIso B)⟩

/-- Example. The induction along the identity is the identity. -/
theorem isInduction_id (A : Alg k p δ) : IsInduction (idHom A) (𝟭 (DerivedCategory A)) := by
  obtain ⟨i⟩ := restrictHomotopy_idHom A
  let e : 𝟭 (HomotopyCategory A) ≅ inductionTensorHomotopy (idHom A) :=
    (Adjunction.id.ofNatIsoRight i.symm).leftAdjointUniq
      (AlgHom.inductionHomotopyAdjunction (idHom A))
  let θ : (quasiIso A).Q ⋙ 𝟭 (DerivedCategory A) ≅
      inductionTensorHomotopy (idHom A) ⋙ (quasiIso A).Q :=
    Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight e _
  exact ⟨θ.hom, Functor.isLeftDerivedFunctor_of_isIso_app _ (quasiIso A)
    (𝟙 (𝟭 (HomotopyCategory A))) (fun X => MorphismProperty.id_mem (quasiIso A) X) _ θ.hom
    fun X => inferInstanceAs (IsIso (θ.app X).hom)⟩

end Laws

section Field

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : Alg k p δ}
  {φ : AlgHom B A}

/-- Give-back. Out of the ground field the induction is the left adjoint of restriction, as on the
page. -/
theorem nonempty_adjunction_of_isInduction (hB : Function.Bijective (algebraMap k B.carrier))
    {F G : DerivedCategory B ⥤ DerivedCategory A} (adj : G ⊣ restrictDerived φ) :
    IsInduction φ F ↔ Nonempty (F ⊣ restrictDerived φ) := by
  refine ⟨fun hF => ?_, fun ⟨h⟩ => isInduction_of_adjunction_of_bijective hB h⟩
  obtain ⟨e⟩ := isInduction_unique φ (isInduction_of_adjunction_of_bijective hB adj) hF
  exact ⟨adj.ofNatIsoLeft e⟩

end Field

/-- Example. The induction along the scalars `𝔽₃ → 𝔽₃[x]`, a quasi-isomorphism, is an equivalence
that takes the free module to the free module. -/
theorem exists_isInduction_constHom :
    ∃ F : DerivedCategory threeAlg ⥤ DerivedCategory poly3, IsInduction constHom F ∧
      F.IsEquivalence ∧
      Nonempty (F.obj (toDerived (Mod.regular threeAlg)) ≅ toDerived (Mod.regular poly3)) := by
  have : Fact (constHom.toNonUnitalAlgHom 1 = 1) := ⟨(isTwist_constHom 0).map_one⟩
  let P := constGenerator.P
  let E := P.derivedTensor (B := threeAlg)
  have := constGenerator.isEquivalence_derivedTensor bijective_threeAlg (by simp)
    isUnital_constGenerator
  let Q := P.twistedRestrict constHom 0 (IsTwist.zero constHom)
  let u : Mod.regular threeAlg ⟶ Q :=
    ⟨linearMapOf (M := Mod.regular threeAlg) (N := Q)
      (fun b => constHom.toNonUnitalAlgHom b)
      (fun a b => map_add constHom.toNonUnitalAlgHom a b)
      (fun a b => map_mul constHom.toNonUnitalAlgHom a b),
      constHom.map_mem, fun b => (constHom.map_d b).trans
        (restrict_d constHom P (constHom.toNonUnitalAlgHom b)).symm⟩
  have hu : IsQuasiIso u := by
    refine ⟨Mod.Hom.base (A := poly3) toTrivial, toTrivial.map_mem,
      fun (f : MvPolynomial (Fin 1) (ZMod 3)) => ?_,
      IsNullHomotopic.zero.congr fun (b : ZMod 3) => ?_, ?_⟩
    · exact (congrArg (fun y => constantCoeff y) (restrict_d constHom P f)).trans
        (polyDif_constantCoeff f)
    · exact (sub_eq_zero.2 (constantCoeff_C (Fin 1) b)).symm
    · refine ⟨dropTwo 0,
        fun i (f : MvPolynomial (Fin 1) (ZMod 3)) (hf : f ∈ polyGrading (ZMod 3) i) => ?_,
        fun (f : MvPolynomial (Fin 1) (ZMod 3)) => ?_⟩
      · change dropTwo 0 f ∈ polyGrading (ZMod 3) (i - (((3 : ℕ) : ℤ) - 1) * 2)
        rw [show i - (((3 : ℕ) : ℤ) - 1) * 2 = i - 4 by norm_num]
        exact dropTwo_mem 0 hf
      · rw [show Q.d = P.d from Mod.twistD_zero P]
        have h := sum_dropTwo_zero f
        rw [twistDif_zero] at h
        exact h.symm
  obtain ⟨l'⟩ := Ground.nonempty_derivedTensor_regular_iso bijective_threeAlg
  let j : E ⋙ restrictDerived constHom ≅ 𝟭 (DerivedCategory threeAlg) :=
    P.derivedTensorRestrictIso constHom ≪≫ (Mod.derivedTensorMapIso (B := threeAlg) hu).symm ≪≫ l'
  let a : E.inv ≅ restrictDerived constHom :=
    (Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft E.inv j.symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight E.asEquivalence.counitIso _ ≪≫ Functor.leftUnitor _
  obtain ⟨r⟩ := P.nonempty_tensorMod_regular_iso bijective_threeAlg
  exact ⟨E, isInduction_of_adjunction_of_bijective bijective_threeAlg
      (E.asEquivalence.toAdjunction.ofNatIsoRight a), inferInstanceAs E.IsEquivalence,
    ⟨P.derivedTensorIso (Mod.regular threeAlg) ≪≫ toDerivedIso r⟩⟩

/-- Non-example. The zero functor is not the induction along the identity of the field. -/
theorem not_isInduction_zero :
    ¬ IsInduction (idHom baseAlg) ((Functor.const (DerivedCategory baseAlg)).obj
      (toDerived (zeroMod baseAlg))) := fun h => by
  obtain ⟨e⟩ := isInduction_unique _ (isInduction_id baseAlg) h
  exact ModuleSanity.not_iso_zero_point ⟨e.app (toDerived pointMod)⟩

/-- The inclusion of `𝔽₂` in the dual numbers, `ε` having degree `1`. -/
def dualHom : AlgHom baseAlg dualAlg where
  toNonUnitalAlgHom := (Algebra.ofId K D).toNonUnitalAlgHom
  map_mem i b hb := by
    change (b : K) ∈ pieces ⊤ ⊥ i at hb
    change algebraMap K D (b : K) ∈ dualGrading i
    rcases eq_or_ne i 0 with rfl | hi
    · simp [mem_dualGrading, TrivSqZeroExt.algebraMap_eq_inl]
    · have : (b : K) = 0 := by simpa [pieces, hi] using hb
      rw [this, map_zero]
      exact zero_mem _
  map_d b := by simp

instance fact_dualHom : Fact (dualHom.toNonUnitalAlgHom 1 = 1) :=
  ⟨map_one (Algebra.ofId K D)⟩

/-- Give-back. Along `𝔽₂ → 𝔽₂[ε]` the induction is `𝔽₂[ε] ⊗ -`, the functor of the source. As
`ε` has degree `1` that functor is left but not right adjoint to the restriction. -/
theorem isInduction_dualHom :
    IsInduction dualHom (Mod.regular dualAlg).derivedTensor :=
  isInduction_of_adjunction_of_bijective Function.bijective_id
    (AlgHom.regularAdjunction dualHom Function.bijective_id)

/-- Value. Along the corner, which is not unital, the class of `a ⊗ 1` vanishes exactly when
`a E₀₀ = 0`: the tensor product with the point is the column `A E₀₀`, not all matrices. -/
theorem inductionTensor_corner (a : M₂) :
    (show ((inductionTensor cornerHom).obj pointMod).carrier from
        pointMod.inductionMk cornerHom (a ⊗ₜ[K] (1 : K))) = 0 ↔
      a * Matrix.single 0 0 1 = 0 := by
  constructor
  · intro h
    let r : pointMod ⟶ (Mod.regular matAlg).restrict cornerHom :=
      ⟨linearMapOf (M := pointMod) (N := (Mod.regular matAlg).restrict cornerHom)
        (fun b : K => ⟨cornerHom.toNonUnitalAlgHom b, cornerHom.map_one_mul b⟩)
        (fun a b => Subtype.ext (map_add cornerHom.toNonUnitalAlgHom a b))
        (fun a b => Subtype.ext (map_mul cornerHom.toNonUnitalAlgHom a b)),
        cornerHom.map_mem, fun b => Subtype.ext (cornerHom.map_d b)⟩
    have h' := congrArg (AlgHom.indUncurry cornerHom r).toLinearMap h
    change a * Matrix.single 0 0 1 = _ at h'
    exact h'.trans (map_zero (AlgHom.indUncurry cornerHom r).toLinearMap)
  · intro ha
    have h := AlgHom.mk_mul_tmul cornerHom pointMod a (1 : K) (1 : K)
    rw [show a * cornerHom.toNonUnitalAlgHom (1 : K) = 0 from ha] at h
    refine Eq.trans ?_ (h.symm.trans ?_)
    · exact congrArg (fun y => pointMod.inductionMk cornerHom (a ⊗ₜ[K] y))
        (one_smul baseAlg.carrier (show pointMod.carrier from (1 : K))).symm
    · exact (congrArg (pointMod.inductionMk cornerHom) (zero_tmul _ _)).trans (map_zero _)

/-- The augmentation `x ↦ 0` of the polynomials. -/
def evalHom : AlgHom poly3 threeAlg where
  toNonUnitalAlgHom :=
    { toFun := fun f : MvPolynomial (Fin 1) (ZMod 3) => constantCoeff f
      map_smul' := fun r (f : MvPolynomial (Fin 1) (ZMod 3)) => by
        show constantCoeff (r • f) = r * constantCoeff f
        rw [smul_eq_C_mul, map_mul, constantCoeff_C]
      map_zero' := map_zero (constantCoeff : MvPolynomial (Fin 1) (ZMod 3) →+* ZMod 3)
      map_add' := map_add (constantCoeff : MvPolynomial (Fin 1) (ZMod 3) →+* ZMod 3)
      map_mul' := map_mul (constantCoeff : MvPolynomial (Fin 1) (ZMod 3) →+* ZMod 3) }
  map_mem := toTrivial.map_mem
  map_d f := polyDif_constantCoeff f

instance fact_evalHom : Fact (evalHom.toNonUnitalAlgHom 1 = 1) :=
  ⟨map_one (constantCoeff : MvPolynomial (Fin 1) (ZMod 3) →+* ZMod 3)⟩

/-- The action on a module, for algebras given by their fields. -/
def scaleOf {k : Type} [CommRing k] {p : ℕ} {δ : ℤ} {A : Alg k p δ} (M : Mod A) (a : A.carrier)
    (m : M.carrier) : M.carrier :=
  a • m

/-- `x` twists the identity of the polynomials. -/
theorem isTwist_id_one :
    IsTwist (idHom poly3)
      (monomial (Finsupp.single 0 1) ((1 : ℕ) : ZMod 3) : MvPolynomial (Fin 1) (ZMod 3)) :=
  .of_pow_apply_one rfl (isTwist_constHom 1).mem (fun b => mul_comm _ (b : MvPolynomial _ _))
    (isTwist_constHom 1).pow_apply_one

/-- The free module of the polynomials twisted by `x`. -/
abbrev twistedFree : Mod poly3 :=
  (Mod.regular poly3).twistedRestrict (idHom poly3) _ isTwist_id_one

/-- The zero map of the twisted free module is a quasi-isomorphism. -/
theorem isQuasiIso_zero_twistedFree : IsQuasiIso (0 : twistedFree ⟶ twistedFree) := by
  obtain ⟨h, hdeg, hh⟩ := isNullHomotopic_twist_one
  have key : IsNullHomotopic (ZMod 3) (M := twistedFree) (N := twistedFree) fun x => 0 - x := by
    refine ⟨(-h : (Mod.regular poly3).carrier →ₗ[ZMod 3] (Mod.regular poly3).carrier),
      fun i x hx => neg_mem (hdeg i x hx), fun x => ?_⟩
    refine (zero_sub x).trans ((congrArg Neg.neg (hh x)).trans ?_)
    exact (Finset.sum_neg_distrib _).symm.trans
      (Finset.sum_congr rfl fun i _ => (map_neg _ _).symm)
  exact ⟨0, fun i x _ => zero_mem _, fun x => (map_zero _).symm, key, key⟩

/-- Value. The twisted free module is zero in the derived category, its tensor product along the
augmentation is not. -/
theorem twistedFree_spec :
    Limits.IsZero (toDerived twistedFree) ∧
      ¬ Limits.IsZero (toDerived ((inductionTensor evalHom).obj twistedFree)) := by
  refine ⟨?_, fun h0 => ?_⟩
  · have : IsIso ((derivedQ poly3).map ((toHomotopy poly3).map (0 : twistedFree ⟶ twistedFree))) :=
      Localization.inverts (derivedQ poly3) (quasiIso poly3) _
        ⟨0, isQuasiIso_zero_twistedFree, rfl⟩
    rw [Functor.map_zero, Functor.map_zero] at this
    refine (Limits.IsZero.iff_id_eq_zero _).2 ?_
    exact (@IsIso.hom_inv_id _ _ _ _ _ this).symm.trans Limits.zero_comp
  let T := (inductionTensor evalHom).obj twistedFree
  let r : twistedFree ⟶ (Mod.regular threeAlg).restrict evalHom :=
    { toLinearMap := linearMapOf (M := twistedFree) (N := (Mod.regular threeAlg).restrict evalHom)
        (fun f : MvPolynomial (Fin 1) (ZMod 3) =>
          ⟨evalHom.toNonUnitalAlgHom f, evalHom.map_one_mul f⟩)
        (fun a b => Subtype.ext (map_add evalHom.toNonUnitalAlgHom a b))
        (fun a b => Subtype.ext (map_mul evalHom.toNonUnitalAlgHom a b))
      map_mem := evalHom.map_mem
      map_d := fun (f : MvPolynomial (Fin 1) (ZMod 3)) => Subtype.ext (by
        show constantCoeff (polyDif (ZMod 3) f +
          monomial (Finsupp.single (0 : Fin 1) 1) ((1 : ℕ) : ZMod 3) * f) = (0 : ZMod 3)
        rw [map_add, map_mul, polyDif_constantCoeff, constantCoeff_monomial,
          if_neg (Finsupp.single_ne_zero.2 one_ne_zero), zero_mul, add_zero]) }
  let one : twistedFree.carrier := (1 : MvPolynomial (Fin 1) (ZMod 3))
  let v : Mod.regular threeAlg ⟶ T :=
    { toLinearMap := linearMapOf (M := Mod.regular threeAlg) (N := T)
        (fun a => AlgHom.indTmul evalHom twistedFree a one)
        (fun a b => (congrArg (twistedFree.inductionMk evalHom)
          (add_tmul (show threeAlg.carrier from a) b one)).trans (map_add _ _ _))
        (fun a b => (AlgHom.smul_indTmul evalHom twistedFree a b one).symm)
      map_mem := fun i a ha => ⟨_, (add_zero i ▸ Submodule.tmul_mem_tensorGrading
        (ha : (show threeAlg.carrier from a) ∈ threeAlg.grading i)
        (show one ∈ twistedFree.grading 0 from poly3.isPDGAlgebra.graded.one_mem) :), rfl⟩
      map_d := fun a => by
        refine Eq.trans ?_ (twistedFree.induceD_mk evalHom _).symm
        let x : poly3.carrier :=
          (monomial (Finsupp.single 0 1) ((1 : ℕ) : ZMod 3) : MvPolynomial (Fin 1) (ZMod 3))
        have h1 : poly3.d 1 = 0 := by simpa using poly3.isPDGAlgebra.leibniz 1 1
        have hd : twistedFree.d one = scaleOf twistedFree x one :=
          (congrArg (fun y : poly3.carrier => y + x * 1) h1).trans (zero_add _)
        have h0 : evalHom.toNonUnitalAlgHom x = 0 :=
          (constantCoeff_monomial _ _).trans (if_neg (Finsupp.single_ne_zero.2 one_ne_zero))
        show twistedFree.inductionMk evalHom ((0 : threeAlg.carrier) ⊗ₜ[ZMod 3] one) =
          twistedFree.inductionMk evalHom ((0 : threeAlg.carrier) ⊗ₜ[ZMod 3] one +
            (show threeAlg.carrier from a) ⊗ₜ[ZMod 3] twistedFree.d one)
        rw [map_add, hd, scaleOf, ← AlgHom.mk_mul_tmul, h0, mul_zero, zero_tmul, map_zero,
          add_zero] }
  have hvr : v ≫ AlgHom.indUncurry evalHom r = 𝟙 _ := Mod.hom_ext fun (a : ZMod 3) => by
    show a * constantCoeff (1 : MvPolynomial (Fin 1) (ZMod 3)) = a
    rw [map_one, mul_one]
  have := Ground.isEquivalence_derivedQ bijective_threeAlg
  have hT : (toHomotopy threeAlg).map (𝟙 T) = (toHomotopy threeAlg).map 0 := by
    refine (derivedQ threeAlg).map_injective ?_
    exact h0.eq_of_src _ _
  refine not_contractible (M := Mod.regular threeAlg) (show threeAlg.carrier from (1 : ZMod 3))
    (mem_threeGrading.2 fun h => absurd rfl h) (one_ne_zero (α := ZMod 3)) (map_zero _)
    (fun x hx => mem_threeGrading.1 hx (by norm_num))
    (fun x hx => mem_threeGrading.1 hx (by norm_num)) ?_
  let u : T ⟶ Mod.regular threeAlg := AlgHom.indUncurry evalHom r
  have hu : (toHomotopy threeAlg).map u = (toHomotopy threeAlg).map 0 := by
    rw [← Category.id_comp u, Functor.map_comp, hT]
    simp [Functor.map_zero]
  rw [show 𝟙 (Mod.regular threeAlg) = v ≫ u from hvr.symm, Functor.map_comp, hu]
  simp [Functor.map_zero]

/-- Non-example. Along the augmentation the tensor product itself, not derived, is no functor on
derived categories. -/
theorem not_exists_iso_inductionTensor :
    ¬ ∃ F : (quasiIso poly3).Localization ⥤ DerivedCategory threeAlg,
      Nonempty ((quasiIso poly3).Q ⋙ F ≅
        inductionTensorHomotopy evalHom ⋙ (quasiIso threeAlg).Q) := by
  rintro ⟨F, ⟨i⟩⟩
  obtain ⟨hX, hT⟩ := twistedFree_spec
  refine hT ((Limits.IsZero.iff_id_eq_zero _).2 ?_)
  let X := (toHomotopy poly3).obj twistedFree
  let z : twistedFree ⟶ twistedFree := 0
  have hz : (inductionTensorHomotopy evalHom).map ((toHomotopy poly3).map z) =
      (toHomotopy threeAlg).map 0 :=
    congrArg (toHomotopy threeAlg).map (Mod.hom_ext fun m => by
      obtain ⟨x, rfl⟩ := (twistedFree.inductionRel evalHom).mkQ_surjective m
      induction x using TensorProduct.induction_on with
      | zero => exact (congrArg _ (map_zero _)).trans (map_zero _)
      | tmul a n =>
        exact (congrArg (twistedFree.inductionMk evalHom) (tmul_zero _ a)).trans (map_zero _)
      | add x y hx hy =>
        exact (congrArg _ (map_add _ _ _)).trans ((map_add _ _ _).trans
          ((congrArg₂ (· + ·) hx hy).trans (add_zero _))))
  have hn := i.hom.naturality ((toHomotopy poly3).map z)
  have h1 : ((quasiIso poly3).Q ⋙ F).map ((toHomotopy poly3).map z) = 𝟙 _ :=
    (congrArg F.map (hX.eq_of_src _ (𝟙 (toDerived twistedFree)))).trans (F.map_id _)
  rw [h1, Category.id_comp] at hn
  replace hn := hn.trans ((congrArg (i.hom.app X ≫ ·) ((congrArg (derivedQ threeAlg).map hz).trans
    ((congrArg (derivedQ threeAlg).map ((toHomotopy threeAlg).map_zero _ _)).trans
      ((derivedQ threeAlg).map_zero _ _)))).trans Limits.comp_zero)
  have h2 := congrArg (i.inv.app X ≫ ·) hn
  exact (i.inv_hom_id_app X).symm.trans (h2.trans Limits.comp_zero)

/-- Example. The induction along the augmentation exists and takes the free module to the free
module, though the tensor product does not pass to derived categories. -/
theorem exists_isInduction_evalHom :
    ∃ F : DerivedCategory poly3 ⥤ DerivedCategory threeAlg, IsInduction evalHom F ∧
      Nonempty (F.obj (toDerived (Mod.regular poly3)) ≅ toDerived (Mod.regular threeAlg)) := by
  obtain ⟨F, hF, hval⟩ := constGenerator.exists_isInduction bijective_threeAlg
    isUnital_constGenerator (by simp) evalHom
  obtain ⟨r⟩ := constGenerator.P.nonempty_tensorMod_regular_iso bijective_threeAlg
  obtain ⟨i⟩ := hval _ (constGenerator.leftOrthogonal_tensor bijective_threeAlg (by simp)
    ((toHomotopy threeAlg).obj (Mod.regular threeAlg)))
  obtain ⟨t⟩ := inductionTensor_regular evalHom
  exact ⟨F, hF, ⟨F.mapIso (toDerivedIso r.symm) ≪≫ i ≪≫
    toDerivedIso ((inductionTensor evalHom).mapIso r ≪≫ t)⟩⟩

end InductionSanity

end PDG

end
