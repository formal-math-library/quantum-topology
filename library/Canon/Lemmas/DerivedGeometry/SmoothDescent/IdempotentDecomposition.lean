import Canon.Lemmas.DerivedGeometry.AnimatedDG.Conservative
import Canon.Lemmas.DerivedGeometry.MappingPrestack.CoverModels
import Canon.Lemmas.DerivedGeometry.FlatDescent.LocalisationFlat
import Canon.Lemmas.DerivedGeometry.SmoothDescent.CoveredDescent
import Canon.Lemmas.DerivedGeometry.SmoothDescent.ProductModulesHomology
import Canon.Lemmas.InfinityCat.AltSliceArrows
import Canon.Lemmas.InfinityCat.SectionConservative
import Mathlib.RingTheory.Idempotents

/-!
# Decomposition of a dg algebra by idempotents

Finitely many maps out of a semifree algebra `R` that are together bijective on homology define
idempotents of `H₀ R`, and each map is initial among the arrows on which its idempotent becomes
one: it factors through the localisation at the idempotent by a map bijective on homology.
Conversely a complete family of orthogonal idempotents gives such maps, the localisations.

## Main results

* `DerivedGeometry.isStronglyInitial_idempotentLocus`: initiality in the loci.
* `DerivedGeometry.exists_idempotentDecomposition`: the decomposition of a family of idempotents.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.LeftLocalization
open CommDGAlgCat (zeroCycles zeroCycleClass zeroCyclesMap zeroHomologyMap
  homologyZeroMap homologyModuleMap toHomologyModule zeroClassEquiv)

set_option synthInstance.maxHeartbeats 100000

noncomputable section

namespace LinearMap

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Type*} [CommRing A] {B : ι → Type*}
  [∀ i, CommRing (B i)] {φ : ∀ i, A →+* B i} {M : Type*} [AddCommGroup M] [Module A M]
  {N : ι → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module (B i) (N i)]
  (f : ∀ i, M →ₛₗ[φ i] N i)

omit [Fintype ι] in
/-- If the maps `f j` are together bijective and a scalar is zero on all but the `i`th, then the
`i`th factors through a map inverting the scalar by a bijection. -/
theorem bijective_of_factor_inverting (hf : Function.Bijective fun c j => f j c) {i : ι} {e : A}
    (he : ∀ j, j ≠ i → φ j e = 0) {E : Type*} [CommRing E] {ψ : A →+* E} {χ : E →+* B i}
    {L : Type*} [AddCommGroup L] [Module E L] (l : M →ₛₗ[ψ] L) (g : L →ₛₗ[χ] N i)
    (hcomp : ∀ x, g (l x) = f i x) (hu : IsUnit (ψ e))
    (hl : ∀ y, ∃ (m : ℕ) (x : M), ψ e ^ m • y = l x) : Function.Bijective g := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_, fun y => ?_⟩
  · obtain ⟨m, x, hx⟩ := hl y
    have hx₀ : e • x = 0 := hf.1 (funext fun j => by
      show f j (e • x) = f j 0
      rw [map_smulₛₗ, map_zero]
      by_cases hj : j = i
      · subst hj
        rw [← hcomp, ← hx, map_smulₛₗ, hy, smul_zero, smul_zero]
      · rw [he j hj, zero_smul])
    have h : ψ e ^ (m + 1) • y = 0 := by
      rw [pow_succ', mul_smul, hx, ← map_smulₛₗ, hx₀, map_zero]
    exact (hu.pow (m + 1)).smul_eq_zero.1 h
  · obtain ⟨x, hx⟩ := hf.2 (Pi.single i y)
    exact ⟨l x, (hcomp x).trans ((congrFun hx i).trans (Pi.single_eq_same _ _))⟩

omit [DecidableEq ι] in
/-- Maps inverting the members of a complete family of orthogonal idempotents are together
bijective when each is surjective, and injective, up to powers of its idempotent. -/
theorem bijective_pi_of_idempotents {s : ι → A} (hs : CompleteOrthogonalIdempotents s)
    (hu : ∀ i, IsUnit (φ i (s i)))
    (hsurj : ∀ i y, ∃ (m : ℕ) (x : M), φ i (s i) ^ m • y = f i x)
    (hker : ∀ i x, f i x = 0 → ∃ m : ℕ, s i ^ m • x = 0) :
    Function.Bijective fun c i => f i c := by
  have hone : ∀ i, φ i (s i) = 1 := fun i =>
    (IsIdempotentElem.iff_eq_one_of_isUnit (hu i)).1 ((hs.idem i).map _)
  have hzero : ∀ i j, j ≠ i → φ i (s j) = 0 := fun i j hij => by
    rw [← one_mul (φ i (s j)), ← hone i, ← map_mul, hs.ortho hij.symm, map_zero]
  refine ⟨fun x y h => sub_eq_zero.1 ?_, fun y => ?_⟩
  · have hz : ∀ i, s i • (x - y) = 0 := fun i => by
      obtain ⟨m, hm⟩ := hker i (x - y) (by rw [map_sub, sub_eq_zero]; exact congrFun h i)
      rw [← (hs.idem i).pow_succ_eq m, pow_succ', mul_smul, hm, smul_zero]
    rw [← one_smul A (x - y), ← hs.complete, Finset.sum_smul]
    exact Finset.sum_eq_zero fun i _ => hz i
  · have h : ∀ i, ∃ x, f i x = y i := fun i => by
      obtain ⟨m, x, hx⟩ := hsurj i (y i)
      exact ⟨x, hx.symm.trans (by rw [hone, one_pow, one_smul])⟩
    choose x hx using h
    refine ⟨∑ j, s j • x j, funext fun i => ?_⟩
    simp only [map_sum, map_smulₛₗ]
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hzero i j hj, zero_smul]) (by simp), hone,
      one_smul, hx]

end LinearMap

namespace CommDGAlgCat

open DerivedGeometry

variable {k : Type u} [CommRing k]

local instance (A : CommDGAlgCat.{u} k) (n : ℤ) : AddCommGroup (A.homologyModule n) :=
  (A.homologyModule n).addCommGroup

local instance (A : CommDGAlgCat.{u} k) (n : ℤ) : AddCommMonoid (A.homologyModule n) :=
  (A.homologyModule n).addCommGroup.toAddCommMonoid

local instance (A : CommDGAlgCat.{u} k) (n : ℤ) : Module A.homologyZero (A.homologyModule n) :=
  (A.homologyModule n).module

variable {A : CommDGAlgCat.{u} k} {n : ℕ} {T : Fin n → CommDGAlgCat.{u} k}
  {η : ∀ i, A ⟶ T i}
  (hη : ∀ m : ℤ, Function.Bijective fun c i => homologyModuleMap (η i) m c)

include hη in
/-- Maps together bijective on homology split `H₀` by idempotents. -/
theorem exists_completeOrthogonalIdempotents :
    ∃ s : Fin n → A.homologyZero, CompleteOrthogonalIdempotents s ∧
      (∀ i, homologyZeroMap (η i) (s i) = 1) ∧
        ∀ i j, j ≠ i → homologyZeroMap (η j) (s i) = 0 := by
  classical
  let e := RingEquiv.ofBijective (RingHom.pi fun i => homologyZeroMap (η i))
    (bijective_pi_homologyZeroMap hη)
  let w (i : Fin n) : ∀ j, (T j).homologyZero := Pi.single i 1
  have h : ∀ i j, homologyZeroMap (η j) (e.symm (w i)) = w i j := fun i j =>
    congrFun (e.apply_symm_apply (w i)) j
  exact ⟨fun i => e.symm (w i), (CompleteOrthogonalIdempotents.single _).map e.symm.toRingHom,
    fun i => (h i i).trans (Pi.single_eq_same _ _),
    fun i j hij => (h i j).trans (Pi.single_eq_of_ne hij _)⟩

variable [Algebra ℚ k]

include hη in
/-- A map through which the `i`th map factors over the localisation at its idempotent is bijective
on homology. -/
theorem bijective_homologyModuleMap_of_localization {i : Fin n} {a : zeroCycles A}
    (h₀ : ∀ j, j ≠ i → homologyZeroMap (η j) (zeroCycleClass A a) = 0)
    {g : Localisation.algebra a ⟶ T i} (hg : Localisation.incl a ≫ g = η i) (q : ℤ) :
    Function.Bijective (homologyModuleMap g q) := by
  classical
  exact LinearMap.bijective_of_factor_inverting (fun j => homologyModuleMap (η j) q) (hη q) h₀
    (homologyModuleMap (Localisation.incl a) q) (homologyModuleMap g q)
    (fun x => (homologyModuleMap_comp_apply _ g x).trans
      (congrArg (fun F : A ⟶ T i => homologyModuleMap F q x) hg))
    (IsUnit.of_mul_eq_one _ (Localisation.homologyZeroMap_mul_inverse a)) fun y =>
      (Localisation.exists_pow_smul_eq a y).imp fun m ⟨x, hx⟩ => ⟨x, by rwa [← map_pow]⟩

omit n T η in
/-- Localisations at a complete family of orthogonal idempotents are together bijective on
homology. -/
theorem bijective_pi_of_localizations {n : ℕ} {a : Fin n → zeroCycles A}
    (ha : CompleteOrthogonalIdempotents fun i => zeroCycleClass A (a i)) (q : ℤ) :
    Function.Bijective fun c i => homologyModuleMap (Localisation.incl (a i)) q c :=
  LinearMap.bijective_pi_of_idempotents (fun i => homologyModuleMap (Localisation.incl (a i)) q) ha
    (fun i => IsUnit.of_mul_eq_one _ (Localisation.homologyZeroMap_mul_inverse (a i)))
    (fun i y => (Localisation.exists_pow_smul_eq (a i) y).imp fun m ⟨x, hx⟩ =>
      ⟨x, by rwa [← map_pow]⟩)
    fun i => Localisation.exists_pow_smul_eq_zero (a i)

end CommDGAlgCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R S : (semifreeAlgebras k).Obj}

/-- The ring of the point of a semifree algebra is `H₀` of it. -/
def pointRingEquiv (R : (semifreeAlgebras k).Obj) :
    R.1.homologyZero ≃+* pointRing (dgAlgebraPiZero k) (𝟙 _) (algebraVertex R) :=
  have : IsIso (constantsClass R ≫ eqToHom (pointRing_dgVertex R).symm) :=
    @IsIso.comp_isIso _ _ _ _ _ _ _ (isIso_constantsClass R) inferInstance
  (zeroClassEquiv R.1).symm.trans (CommAlgCat.algEquivOfIso
    (asIso (constantsClass R ≫ eqToHom (pointRing_dgVertex R).symm))).toRingEquiv

/-- The comparison of the rings on the class of a cycle. -/
theorem pointRingEquiv_zeroCycleClass (a : R.1.zeroCycles) :
    pointRingEquiv R (zeroCycleClass R.1 a) = cycleClassAt R a := by
  rw [← CommDGAlgCat.zeroClassEquiv_toZeroHomology]
  exact congrArg (constantsClass R ≫ eqToHom (pointRing_dgVertex R).symm).hom
    ((zeroClassEquiv R.1).symm_apply_apply _)

/-- The comparison of the rings is natural. -/
theorem pointMap_algebraEdge_pointRingEquiv (f : R.1 ⟶ S.1) (x : R.1.homologyZero) :
    (pointMap (dgAlgebraPiZero k) (𝟙 _) (algebraEdge f)).hom (pointRingEquiv R x) =
      pointRingEquiv S (homologyZeroMap f x) := by
  obtain ⟨a, rfl⟩ := CommDGAlgCat.zeroCycleClass_surjective x
  rw [CommDGAlgCat.homologyZeroMap_zeroCycleClass, pointRingEquiv_zeroCycleClass,
    pointRingEquiv_zeroCycleClass]
  exact edgeMap_cycleClassAt f a

/-- An arrow of algebras lies in a locus exactly when it sends the idempotent to one. -/
theorem edgeVertex_mem_idempotentLocus_iff (f : R.1 ⟶ S.1) (x : R.1.homologyZero) :
    altSlice.edgeVertex (algebraVertex R) (algebraEdge f) ∈
      idempotentLocus R (pointRingEquiv R x) ↔ homologyZeroMap f x = 1 := by
  have h := slicePointEdge_edgeVertex (algebraEdge f)
  refine Iff.trans (hom_apply_eq_one_congr (congrArg (pointRing (dgAlgebraPiZero k) (𝟙 _))
    ((slicePointEdge _).tgt_eq.symm.trans ((congrArg ((DGAlgebra k).δ 0) h).trans
      (algebraEdge f).tgt_eq))) (pointMap_heq _ _ (algebraEdge f) h) _) ?_
  rw [pointMap_algebraEdge_pointRingEquiv]
  exact map_eq_one_iff _ (pointRingEquiv S).injective

/-- For an idempotent, becoming one is becoming invertible along the edge of an object. -/
theorem mem_idempotentLocus_iff_isUnit
    {r : pointRing (dgAlgebraPiZero k) (𝟙 _) (algebraVertex R)} (hr : IsIdempotentElem r)
    {y : (DGAlgebra k) _⦋0⦌} (e : SSet.Edge (algebraVertex R) y)
    {z : (altSlice (SSet.const (algebraVertex R) : Δ[0] ⟶ DGAlgebra k)) _⦋0⦌}
    (h : e.edge = (slicePointEdge z).edge) :
    z ∈ idempotentLocus R r ↔ IsUnit ((edgeMap (dgAlgebraPiZero k) e).hom r) := by
  rw [isUnit_edgeMap_congr _ _ _ h]
  exact ⟨fun h₁ => h₁ ▸ isUnit_one,
    fun hu => (IsIdempotentElem.iff_eq_one_of_isUnit hu).1 (hr.map _)⟩

/-- For an idempotent, the locus consists of the arrows that invert it. -/
theorem altSliceOfSlice_mem_idempotentLocus_iff
    {r : pointRing (dgAlgebraPiZero k) (𝟙 _) (algebraVertex R)} (hr : IsIdempotentElem r)
    (a : (slice (algebraVertex R)) _⦋0⦌) :
    (altSliceOfSlice (algebraVertex R)).app _ a ∈ idempotentLocus R r ↔
      a ∈ unitArrows (dgAlgebraPiZero k) ![r] :=
  (mem_idempotentLocus_iff_isUnit hr (sliceEdge a)
    ((slicePointEdge_edgeVertex (sliceEdge a)).symm.trans
      (congrArg (fun w => (slicePointEdge w).edge) (altSliceOfSlice_app a).symm))).trans
    ⟨fun h => ⟨0, h⟩, fun ⟨i, h⟩ => by fin_cases i; exact h⟩

/-- A map that is a localisation followed by a map bijective on homology is coCartesian over
`H₀`. -/
theorem isCoCartesianEdge_dgEdge_of_localisation {a : R.1.zeroCycles} {f : R.1 ⟶ S.1}
    (g : (Localisation.obj R a).1 ⟶ S.1) (hg : Localisation.incl a ≫ g = f)
    (hgH : ∀ q, Function.Bijective (homologyModuleMap g q)) :
    IsCoCartesianEdge (dgAlgebraPiZero k) (dgEdge f).edge := by
  have := quasicategory_dgAlgebra (k := k)
  subst hg
  refine isCoCartesianEdge_dgEdge_comp (Y := Localisation.obj R a) _ g
    (Localisation.isCoCartesianEdge_incl R a) ?_
  refine isCoCartesianEdge_of_isInvertibleEdge innerFibration_dgAlgebraPiZero _ ?_
  exact (InfinityCat.isInvertibleEdge_iff_edge _).1
    (isHomologyBijective_of_bijective_homologyModuleMap g hgH).isInvertibleEdge

/-- A map that sends a cycle to one up to a boundary factors through the localisation. -/
theorem Localisation.exists_desc_of_eq_one {A B : CommDGAlgCat.{u} k} (f : A ⟶ B)
    {a : A.zeroCycles} (h : homologyZeroMap f (zeroCycleClass A a) = 1) :
    ∃ g : Localisation.algebra a ⟶ B, Localisation.incl a ≫ g = f := by
  obtain ⟨P⟩ := Localisation.nonempty_squareExtension a
  obtain ⟨b, hb, hdb⟩ := (CommDGAlgCat.zeroCycleClass_eq_zero_iff_mem
    (zeroCyclesMap f a - 1)).1 (by
      rw [map_sub, map_one, sub_eq_zero]
      exact h)
  obtain ⟨g, hg, -⟩ := P.exists_desc f (fun _ => 1) (fun _ => ⟨b, hb⟩) fun l => by
    refine hdb.trans (congrArg Subtype.val ?_)
    simp only [← MvPolynomial.coe_eval₂Hom, map_sub, map_mul, map_one,
      MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', mul_one]
    rfl
  exact ⟨g, hg⟩

/-- **Maps together bijective on homology are initial in the loci of their idempotents.** -/
theorem isStronglyInitial_idempotentLocus {n : ℕ}
    (T : Fin n → (semifreeAlgebras k).Obj) (η : ∀ i, R.1 ⟶ (T i).1)
    (hη : ∀ m : ℤ, Function.Bijective fun c i => CommDGAlgCat.homologyModuleMap (η i) m c) :
    ∃ r : Fin n → pointRing (dgAlgebraPiZero k) (𝟙 _) (algebraVertex R),
      CompleteOrthogonalIdempotents r ∧
      ∀ i, ∃ h : altSlice.edgeVertex (algebraVertex R) (algebraEdge (η i)) ∈
          idempotentLocus R (r i),
        IsStronglyInitial (X := (InfinityCat.fullSubcomplex _ (idempotentLocus R (r i)) :
          SSet.{u + 1})) ⟨_, (vertex_mem_fullSubcomplex_iff _).2 h⟩ := by
  obtain ⟨s, hs, hs₁, hs₀⟩ :=
    CommDGAlgCat.exists_completeOrthogonalIdempotents (T := fun i => (T i).1) hη
  refine ⟨fun i => pointRingEquiv R (s i), hs.map (pointRingEquiv R).toRingHom, fun i => ?_⟩
  obtain ⟨a, ha⟩ := CommDGAlgCat.zeroCycleClass_surjective (s i)
  have h₁ : homologyZeroMap (η i) (zeroCycleClass R.1 a) = 1 :=
    (congrArg _ ha).trans (hs₁ i)
  have h₀ : ∀ j, j ≠ i → homologyZeroMap (η j) (zeroCycleClass R.1 a) = 0 := fun j hj =>
    (congrArg _ ha).trans (hs₀ i j hj)
  obtain ⟨g, hg⟩ := Localisation.exists_desc_of_eq_one (η i) h₁
  have hgH : ∀ q, Function.Bijective (homologyModuleMap g q) := fun q =>
    CommDGAlgCat.bijective_homologyModuleMap_of_localization hη h₀ hg q
  -- the map is a localisation on `H₀`
  have hloc : letI := (zeroHomologyMap (η i)).toRingHom.toAlgebra
      IsLocalization.Away (CommDGAlgCat.toZeroHomology R.1 a) (T i).1.zeroHomology := by
    let := (zeroHomologyMap (η i)).toRingHom.toAlgebra
    have key : ∀ j x, zeroClassEquiv (T j).1 (zeroHomologyMap (η j) x) =
        homologyZeroMap (η j) (zeroClassEquiv R.1 x) :=
      fun j x => CommDGAlgCat.zeroClassEquiv_zeroHomologyMap (η j) x
    have hbij := CommDGAlgCat.bijective_pi_homologyZeroMap (T := fun j => (T j).1) hη
    refine IsLocalization.Away.mk (CommDGAlgCat.toZeroHomology R.1 a) ?_
      (fun y => ?_) fun x y hxy => ?_
    · rw [← isUnit_map_iff (zeroClassEquiv (T i).1)]
      exact ((key i (CommDGAlgCat.toZeroHomology R.1 a)).trans h₁).symm ▸ isUnit_one
    · classical
      obtain ⟨x, hx⟩ := hbij.2 (Pi.single i (zeroClassEquiv (T i).1 y))
      refine ⟨0, (zeroClassEquiv R.1).symm x, (zeroClassEquiv (T i).1).injective ?_⟩
      rw [pow_zero, mul_one]
      refine Eq.trans ?_ (key i _).symm
      rw [RingEquiv.apply_symm_apply]
      exact ((congrFun hx i).trans (Pi.single_eq_same _ _)).symm
    · refine ⟨1, (zeroClassEquiv R.1).injective (hbij.1 (funext fun j => ?_))⟩
      show homologyZeroMap (η j) _ = homologyZeroMap (η j) _
      rw [← key, ← key, pow_one]
      by_cases hj : j = i
      · subst hj
        have hxy' : zeroHomologyMap (η j) x = zeroHomologyMap (η j) y := hxy
        simp only [map_mul, hxy']
      · have h0 : zeroClassEquiv (T j).1 (zeroHomologyMap (η j)
        (CommDGAlgCat.toZeroHomology R.1 a)) = 0 :=
          (key j _).trans (h₀ j hj)
        simp only [map_mul, h0, zero_mul]
  obtain ⟨hunit, huniv⟩ := Localisation.existsUnique_of_isUnit R a (η i) hloc
  have := innerFibration_dgAlgebraPiZero (k := k)
  obtain ⟨c, hc, hce, hinit⟩ := exists_isStronglyInitial_unitArrows (dgAlgebraPiZero k)
    (dgEdge (η i)) (isCoCartesianEdge_dgEdge_of_localisation g hg hgH)
    _ hunit huniv
  have hr : pointRingEquiv R (s i) =
      (constantsClass R ≫ eqToHom (pointRing_dgVertex R).symm).hom
        (CommDGAlgCat.toZeroHomology R.1 a) :=
    ha ▸ pointRingEquiv_zeroCycleClass a
  exact isStronglyInitial_edgeVertex (fun b => hr ▸ altSliceOfSlice_mem_idempotentLocus_iff
    ((hs.idem i).map (pointRingEquiv R)) b) hc hinit (algebraEdge (η i)) hce

/-- **A complete family of orthogonal idempotents decomposes an algebra**: the localisations at
them are together bijective on homology and lie in the loci. -/
theorem exists_idempotentDecomposition {n : ℕ}
    (r : Fin n → pointRing (dgAlgebraPiZero k) (𝟙 _) (algebraVertex R))
    (hr : CompleteOrthogonalIdempotents r) :
    ∃ (T : Fin n → (semifreeAlgebras k).Obj) (η : ∀ i, R.1 ⟶ (T i).1),
      (∀ m : ℤ, Function.Bijective fun c i => CommDGAlgCat.homologyModuleMap (η i) m c) ∧
      ∀ i, altSlice.edgeVertex (algebraVertex R) (algebraEdge (η i)) ∈
        idempotentLocus R (r i) := by
  choose a ha using fun i =>
    CommDGAlgCat.zeroCycleClass_surjective ((pointRingEquiv R).symm (r i))
  have hs : CompleteOrthogonalIdempotents fun i => zeroCycleClass R.1 (a i) :=
    (show (fun i => zeroCycleClass R.1 (a i)) = (pointRingEquiv R).symm.toRingHom ∘ r from
      funext ha) ▸ hr.map (pointRingEquiv R).symm.toRingHom
  refine ⟨fun i => Localisation.obj R (a i), fun i => Localisation.incl (a i), fun m =>
    CommDGAlgCat.bijective_pi_of_localizations hs m, fun i => ?_⟩
  have hx : pointRingEquiv R (zeroCycleClass R.1 (a i)) = r i :=
    (congrArg (pointRingEquiv R) (ha i)).trans ((pointRingEquiv R).apply_symm_apply _)
  rw [← hx, edgeVertex_mem_idempotentLocus_iff]
  exact (IsIdempotentElem.iff_eq_one_of_isUnit
    (IsUnit.of_mul_eq_one _ (Localisation.homologyZeroMap_mul_inverse (a i)))).1
    ((hs.idem i).map (homologyZeroMap (Localisation.incl (a i))))

end DerivedGeometry

end
