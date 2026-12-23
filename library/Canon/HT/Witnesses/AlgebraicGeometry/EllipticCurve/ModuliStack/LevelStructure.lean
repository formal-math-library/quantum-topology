import Canon.AlgebraicGeometry.EllipticCurve.ModuliStack.LevelStructure
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.Finite.Basic

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Polynomial
open AlgebraicGeometry

open scoped MonObj

noncomputable section

namespace HT.Witnesses.AlgebraicGeometry.EllipticCurve.ModuliStack.LevelStructure

variable (R : CommRingCat.{0})

/-- The additive group `𝔾_a = 𝔸¹` over `Spec R`. -/
abbrev Ga : Over (Spec R) := Over.mk (𝔸(Unit; Spec R) ↘ Spec R)
/-- The coordinate function of `𝔾_a`. -/
abbrev gaCoord : Γ(𝔸(Unit; Spec R), ⊤) := AffineSpace.coord (Spec R) ()
/-- The presheaf of groups `T ↦ (Γ(T, 𝒪_T), +)` on `Spec R`-schemes. -/
def gaFunctor : (Over (Spec R))ᵒᵖ ⥤ GrpCat.{0} where
  obj T := GrpCat.of (Multiplicative Γ(T.unop.left, ⊤))
  map f := GrpCat.ofHom (AddMonoidHom.toMultiplicative f.unop.left.appTop.hom.toAddMonoidHom)
  map_id T := by ext x; simp
  map_comp f g := GrpCat.hom_ext <| MonoidHom.ext fun x => by
    rw [unop_comp, Over.comp_left, Scheme.Hom.comp_appTop]; rfl

/-- `T`-points of `𝔸¹` over `Spec R` are global functions on `T`. -/
def gaEquiv (T : Over (Spec R)) : (T ⟶ Ga R) ≃ Multiplicative Γ(T.left, ⊤) where
  toFun f := Multiplicative.ofAdd (f.left.appTop (gaCoord R))
  invFun v := Over.homMk (AffineSpace.homOfVector T.hom fun _ => v.toAdd)
    (AffineSpace.homOfVector_over _ _)
  left_inv f := by
    apply Over.OverMorphism.ext
    apply AffineSpace.hom_ext
    · exact (AffineSpace.homOfVector_over _ _).trans (Over.w f).symm
    · rintro ⟨⟩
      exact AffineSpace.homOfVector_appTop_coord _ _ _
  right_inv v := congrArg Multiplicative.ofAdd (AffineSpace.homOfVector_appTop_coord _ _ _)

/-- `𝔾_a` represents `T ↦ Γ(T, 𝒪_T)`. -/
def gaRep : (gaFunctor R ⋙ forget _).RepresentableBy (Ga R) where
  homEquiv {T} := gaEquiv R T
  homEquiv_comp f g := by
    change Multiplicative.ofAdd ((f ≫ g).left.appTop (gaCoord R)) =
      Multiplicative.ofAdd (f.left.appTop (g.left.appTop (gaCoord R)))
    rw [Over.comp_left, Scheme.Hom.comp_appTop]; rfl

instance : GrpObj (Ga R) := GrpObj.ofRepresentableBy _ (gaFunctor R) (gaRep R)

/-- The `T`-points of `𝔾_a` are the additive group of global functions on `T`. -/
def gaPoints (T : Over (Spec R)) : (T ⟶ Ga R) ≃* Multiplicative Γ(T.left, ⊤) :=
  ((yonedaGrpObjIsoOfRepresentableBy (Ga R) (gaFunctor R) (gaRep R)).app (op T)).groupIsoToMulEquiv

theorem gaPoints_apply {T : Over (Spec R)} (x : T ⟶ Ga R) :
    gaPoints R T x = Multiplicative.ofAdd (x.left.appTop (gaCoord R)) := rfl

theorem gaPoints_comp {T T' : Over (Spec R)} (f : T' ⟶ T) (x : T ⟶ Ga R) :
    gaPoints R T' (f ≫ x) = Multiplicative.ofAdd (f.left.appTop (gaPoints R T x).toAdd) := by
  rw [gaPoints_apply, gaPoints_apply, Over.comp_left, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply, toAdd_ofAdd]

/-- The structure map `R → Γ(T, 𝒪_T)` of a `Spec R`-scheme. -/
def structMap (T : Over (Spec R)) : R →+* Γ(T.left, ⊤) :=
  ((Scheme.ΓSpecIso R).inv ≫ T.hom.appTop).hom

theorem structMap_naturality {T T' : Over (Spec R)} (f : T' ⟶ T) (r : R) :
    f.left.appTop (structMap R T r) = structMap R T' r := by
  change f.left.appTop (((Scheme.ΓSpecIso R).inv ≫ T.hom.appTop) r) =
    ((Scheme.ΓSpecIso R).inv ≫ T'.hom.appTop) r
  rw [← Over.w f, Scheme.Hom.comp_appTop]
  rfl

theorem hom_eq_toSpecΓ (T : Over (Spec R)) :
    T.hom = T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (structMap R T)) := by
  rw [structMap, CommRingCat.ofHom_hom, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

instance (K : Type) [Field K] : Nontrivial Γ(Spec (.of K), ⊤) :=
  (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.symm.injective.nontrivial

instance (K : Type) [Field K] : IsDomain Γ(Spec (.of K), ⊤) :=
  MulEquiv.isDomain K (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.toMulEquiv

variable (p : ℕ) [hp : Fact p.Prime]

/-- The prime field `𝔽_p`. -/
abbrev Fp : CommRingCat.{0} := .of (ZMod p)

theorem charP_of_nontrivial (T : Over (Spec (Fp p))) [Nontrivial Γ(T.left, ⊤)] :
    CharP Γ(T.left, ⊤) p :=
  charP_of_injective_ringHom (structMap (Fp p) T).injective p

/-- The `Γ₁(p)`-structure on `𝔾_a` over `𝔽_p`: `a ↦ a`, the point `1` of exact order `p`. -/
def gaLevelHom : LevelHom (ZMod p) (Ga (Fp p)) where
  toHom := (gaPoints (Fp p) (𝟙_ _)).symm.toMonoidHom.comp
    (AddMonoidHom.toMultiplicative (structMap (Fp p) (𝟙_ _)).toAddMonoidHom)
  injective K _ s := by
    intro a b h
    have : Nontrivial Γ((Over.mk s).left, ⊤) := inferInstanceAs (Nontrivial Γ(Spec (.of K), ⊤))
    have key : ∀ c : Multiplicative (ZMod p), gaPoints (Fp p) (Over.mk s)
        (toUnit (Over.mk s) ≫ (gaPoints (Fp p) (𝟙_ _)).symm
          (Multiplicative.ofAdd (structMap (Fp p) (𝟙_ _) c.toAdd))) =
        Multiplicative.ofAdd (structMap (Fp p) (Over.mk s) c.toAdd) := fun c => by
      rw [gaPoints_comp, MulEquiv.apply_symm_apply, toAdd_ofAdd, structMap_naturality]
    have h' := congrArg (gaPoints (Fp p) (Over.mk s)) h
    change gaPoints _ _ (toUnit _ ≫ (gaPoints (Fp p) (𝟙_ _)).symm
        (Multiplicative.ofAdd (structMap (Fp p) (𝟙_ _) a.toAdd))) =
      gaPoints _ _ (toUnit _ ≫ (gaPoints (Fp p) (𝟙_ _)).symm
        (Multiplicative.ofAdd (structMap (Fp p) (𝟙_ _) b.toAdd))) at h'
    rw [key, key] at h'
    exact Multiplicative.toAdd.injective
      ((structMap (Fp p) (Over.mk s)).injective (Multiplicative.ofAdd.injective h'))

/-- `X^p - X` over `𝔽_p`. -/
abbrev artinSchreier : (ZMod p)[X] := X ^ p - X

theorem artinSchreier_monic : (artinSchreier p).Monic :=
  monic_X_pow_sub (degree_X_le.trans_lt (by exact_mod_cast hp.out.one_lt))

/-- `𝔽_p[X]/(X^p - X)`, the ring of functions on the constant group `ℤ/p`. -/
abbrev ConstRing : Type := AdjoinRoot (artinSchreier p)

/-- `X^p - X` is a standard étale pair over `𝔽_p`: its derivative is `-1`. -/
def artinSchreierPair : StandardEtalePair (ZMod p) where
  f := artinSchreier p
  monic_f := artinSchreier_monic p
  g := 1
  cond := ⟨-1, 0, 0, by
    simp only [derivative_sub, derivative_X_pow, derivative_X, ZMod.natCast_self, map_zero,
      zero_mul, zero_sub, mul_neg, mul_one, neg_neg, mul_zero, add_zero, pow_zero]⟩

theorem aeval_root : aeval (AdjoinRoot.root (artinSchreier p)) (artinSchreier p) = 0 :=
  by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]

/-- `𝔽_p[X]/(X^p - X) → R[X][Y]/⟨X^p - X, Y - 1⟩`, `X ↦ X`. -/
def toPairRing : ConstRing p →ₐ[ZMod p] (artinSchreierPair p).Ring :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) (artinSchreierPair p).X
    (StandardEtalePair.hasMap_X (P := artinSchreierPair p)).1

/-- `R[X][Y]/⟨X^p - X, Y - 1⟩ → 𝔽_p[X]/(X^p - X)`, `X ↦ X`. -/
def fromPairRing : (artinSchreierPair p).Ring →ₐ[ZMod p] ConstRing p :=
  (artinSchreierPair p).lift (AdjoinRoot.root _) ⟨aeval_root p, by simp [artinSchreierPair]⟩

theorem toPairRing_root : toPairRing p (AdjoinRoot.root _) = (artinSchreierPair p).X := by
  unfold toPairRing; exact AdjoinRoot.liftAlgHom_root _ _ _ _

theorem fromPairRing_X : fromPairRing p (artinSchreierPair p).X = AdjoinRoot.root _ := by
  unfold fromPairRing; exact StandardEtalePair.lift_X _ _ _

/-- `𝔽_p[X]/(X^p - X)` is the standard étale algebra of `artinSchreierPair`. -/
def constRingEquiv : (artinSchreierPair p).Ring ≃ₐ[ZMod p] ConstRing p :=
  AlgEquiv.ofAlgHom (fromPairRing p) (toPairRing p)
    (AdjoinRoot.algHom_ext (by
      rw [AlgHom.comp_apply, toPairRing_root, fromPairRing_X, AlgHom.id_apply]))
    (StandardEtalePair.hom_ext (by
      rw [AlgHom.comp_apply, fromPairRing_X, toPairRing_root, AlgHom.id_apply]))

instance : Algebra.Etale (ZMod p) (ConstRing p) :=
  haveI := Algebra.IsStandardEtale.of_equiv (constRingEquiv p)
  inferInstance

instance : Module.Finite (ZMod p) (ConstRing p) :=
  (AdjoinRoot.powerBasis' (artinSchreier_monic p)).finite

/-- `𝔽_p[X] → 𝔽_p[X]/(X^p - X)`, with `𝔽_p[X]` as the coordinate ring of `𝔸¹`. -/
def constQuot : MvPolynomial Unit (ZMod p) →+* ConstRing p :=
  (AdjoinRoot.mk _).comp (MvPolynomial.uniqueAlgEquiv (ZMod p) Unit).toRingEquiv.toRingHom

theorem constQuot_surjective : Function.Surjective (constQuot p) :=
  (AdjoinRoot.mk_surjective).comp (MvPolynomial.uniqueAlgEquiv (ZMod p) Unit).surjective

/-- The constant subgroup scheme `ℤ/p ↪ 𝔾_a` over `𝔽_p`. -/
def constIncl : Spec (.of (ConstRing p)) ⟶ (Ga (Fp p)).left :=
  Spec.map (CommRingCat.ofHom (constQuot p)) ≫ (AffineSpace.SpecIso Unit (Fp p)).inv

theorem constIncl_over : constIncl p ≫ (Ga (Fp p)).hom =
    Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (ConstRing p))) := by
  simp only [constIncl, Ga, Over.mk_hom, Category.assoc, AffineSpace.SpecIso_inv_over,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext r
  simp [constQuot]

theorem constIncl_coord : (constIncl p).appTop (gaCoord (Fp p)) =
    (Scheme.ΓSpecIso (.of (ConstRing p))).inv (AdjoinRoot.root _) := by
  rw [constIncl, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    AffineSpace.SpecIso_inv_appTop_coord, ← CommRingCat.comp_apply,
    ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
  congr 1
  simp [constQuot]

theorem constIncl_factor (T : Over (Spec (Fp p))) (x : T ⟶ Ga (Fp p)) :
    (∃ y, y ≫ constIncl p = x.left) ↔
      (x.left.appTop (gaCoord (Fp p))) ^ p = x.left.appTop (gaCoord (Fp p)) := by
  constructor
  · rintro ⟨y, hy⟩
    rw [← hy, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, constIncl_coord, ← map_pow,
      ← map_pow]
    congr 2
    simpa [sub_eq_zero] using aeval_root p
  · intro ht
    let ψ : ConstRing p →+* Γ(T.left, ⊤) :=
      AdjoinRoot.lift (structMap (Fp p) T) (x.left.appTop (gaCoord (Fp p)))
        (by simp [ht])
    refine ⟨T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ), ?_⟩
    apply AffineSpace.hom_ext
    · have hx := Over.w x
      simp only [Ga, Over.mk_hom] at hx
      rw [Category.assoc, Category.assoc, hx]
      change _ ≫ _ ≫ constIncl p ≫ (Ga (Fp p)).hom = _
      rw [constIncl_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hom_eq_toSpecΓ]
      congr 3
      ext r
      simp [ψ]
    · intro i
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, constIncl_coord, Scheme.Hom.comp_appTop,
        CommRingCat.comp_apply, ← CommRingCat.comp_apply (Scheme.ΓSpecIso _).inv,
        ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply, Scheme.toSpecΓ_appTop,
        ← CommRingCat.comp_apply, Iso.inv_hom_id]
      simp [ψ]

/-- In a domain of characteristic `p`, the roots of `X^p - X` are the elements of `𝔽_p`. -/
theorem exists_intCast_of_pow_eq {L : Type} [CommRing L] [IsDomain L] [CharP L p] {t : L}
    (ht : t ^ p = t) : ∃ n : ℤ, (n : L) = t := by
  classical
  by_contra hne
  push Not at hne
  have hdeg : (X ^ p - X : L[X]).natDegree = p := by
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hp.out.one_lt]
  have hne0 : (X ^ p - X : L[X]) ≠ 0 := fun h => by
    rw [h, natDegree_zero] at hdeg
    exact hp.out.ne_zero hdeg.symm
  let φ := ZMod.castHom (dvd_refl p) L
  have hφ : Function.Injective φ := φ.injective
  let Z : Finset L := insert t (Finset.univ.image φ)
  have hroot : ∀ z ∈ Z, z ^ p = z := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact ht
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hz
      rw [← map_pow, ZMod.pow_card]
  have hcard : Z.card = p + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ hφ, Finset.card_univ,
      ZMod.card]
    intro hmem
    obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hmem
    exact hne a.val (by rw [← ha]; simp [φ])
  have hle := Polynomial.card_le_degree_of_subset_roots (p := (X ^ p - X : L[X])) (Z := Z)
    (by
      intro z hz
      rw [mem_roots hne0]
      simp [hroot z hz])
  rw [hdeg, hcard] at hle
  omega

/-- The constant subgroup scheme `ℤ/p ⊂ 𝔾_a` over `𝔽_p`: a `Γ₀(p)`-structure on `𝔾_a`. -/
def gaCyclic : CyclicSubgroupScheme p (Ga (Fp p)) where
  sub := Spec (.of (ConstRing p))
  incl := constIncl p
  isClosedImmersion := by
    have := IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (constQuot p))
      (constQuot_surjective p)
    unfold constIncl
    infer_instance
  isFinite := by
    rw [constIncl_over, IsFinite.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finite_algebraMap]
    infer_instance
  etale := by
    rw [constIncl_over, HasRingHomProperty.Spec_iff (P := @Etale), CommRingCat.hom_ofHom,
      RingHom.etale_algebraMap]
    infer_instance
  isSubgroup T := by
    rcases subsingleton_or_nontrivial Γ(T.left, ⊤) with hs | hs
    · refine ⟨⊤, fun x => ?_⟩
      simp only [Subgroup.mem_top, true_iff, constIncl_factor]
      exact Subsingleton.elim _ _
    · have := charP_of_nontrivial p T
      let A : AddSubgroup Γ(T.left, ⊤) :=
        (RingHom.eqLocus (frobenius Γ(T.left, ⊤) p) (RingHom.id _)).toAddSubgroup
      refine ⟨(AddSubgroup.toSubgroup A).comap (gaPoints (Fp p) T).toMonoidHom, fun x => ?_⟩
      rw [constIncl_factor]
      exact Iff.rfl
  cyclic K _ _ s := by
    have : Nontrivial Γ((Over.mk s).left, ⊤) := inferInstanceAs (Nontrivial Γ(Spec (.of K), ⊤))
    have : IsDomain Γ((Over.mk s).left, ⊤) := inferInstanceAs (IsDomain Γ(Spec (.of K), ⊤))
    have := charP_of_nontrivial p (Over.mk s)
    have : ExpChar Γ((Over.mk s).left, ⊤) p := ExpChar.prime hp.out
    refine ⟨(gaPoints (Fp p) _).symm (Multiplicative.ofAdd 1), ?_, fun x => ?_⟩
    · rw [MulEquiv.orderOf_eq, orderOf_ofAdd_eq_addOrderOf]
      exact addOrderOf_eq_prime
        (by simpa using CharP.cast_eq_zero Γ((Over.mk s).left, ⊤) p) one_ne_zero
    · rw [constIncl_factor, Subgroup.mem_zpowers_iff]
      constructor
      · intro ht
        obtain ⟨n, hn⟩ := exists_intCast_of_pow_eq p ht
        refine ⟨n, (gaPoints (Fp p) _).injective ?_⟩
        rw [map_zpow, MulEquiv.apply_symm_apply, ← ofAdd_zsmul, zsmul_one, hn, gaPoints_apply]
      · rintro ⟨n, rfl⟩
        have h1 :
            ((gaPoints (Fp p) _) ((gaPoints (Fp p) _).symm (Multiplicative.ofAdd 1) ^ n)).toAdd
              = (n : Γ((Over.mk s).left, ⊤)) := by
          rw [map_zpow, MulEquiv.apply_symm_apply, ← ofAdd_zsmul, toAdd_ofAdd, zsmul_one]
        rw [gaPoints_apply, toAdd_ofAdd] at h1
        rw [h1, ← frobenius_def, map_intCast]

/-- `5` is prime. -/
instance fact_prime_five : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- MODEL of `LevelHom`: the `Γ₁(5)`-structure `ℤ/5 → 𝔾_a(𝔽_5)`, `a ↦ a`, on the additive group
over `𝔽_5`; its point `1` has exact order `5` at every field point. -/
def gaFiveLevelHom : LevelHom (ZMod 5) (Ga (Fp 5)) := gaLevelHom 5

/-- MODEL of `CyclicSubgroupScheme`: the constant subgroup scheme
`ℤ/5 = Spec 𝔽_5[X]/(X^5 - X) ↪ 𝔾_a` over `𝔽_5`, closed, finite étale, cyclic of order `5` at
every geometric point (a `Γ₀(5)`-structure on `𝔾_a`). -/
def gaFiveCyclic : CyclicSubgroupScheme 5 (Ga (Fp 5)) := gaCyclic 5

/-- The level type `Γ₁(5)`: level data `ℤ/5 → G(R)` injective at field points, compatible
along maps of points. -/
def gammaOneFive : LevelType.{0} := LevelType.gamma1 5

end HT.Witnesses.AlgebraicGeometry.EllipticCurve.ModuliStack.LevelStructure
