import Canon.Lemmas.Algebra.Homology.DerivedCategory.LinearHomology
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Eigenvectors

/-!
# Natural maps to inverse images of modules over differential operators

Along a free extension of algebras a module over the differential operators embeds into its inverse
image.  A natural map from the cohomology of complexes of modules to inverse images that is linear
over the functions is a multiple of this unit.  So on a product with the multiplicative group the
translations multiply the vectors of a weight by a power and a common function.

## Main results

* `DerivedCategory.exists_free_class`: a class that goes to every class of every object.
* `DerivedGeometry.SmoothCrystals.exists_forall_eq_smul_inverseImageUnit`: natural maps.
* `DerivedGeometry.SmoothCrystals.exists_units`,
  `DerivedGeometry.SmoothCrystals.exists_translation_eq_smul`: translations.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct DerivedCategory

/-- **A free generator of cohomology**: after an equivalence with the derived category of modules,
an object has a class that generates its cohomology freely and goes to every class of every
object. -/
theorem DerivedCategory.exists_free_class {D : Type u} [Ring D]
    [HasDerivedCategory.{u} (ModuleCat.{u} D)] {C : Type*} [Category* C]
    (O : C ⥤ DerivedCategory (ModuleCat.{u} D)) [O.IsEquivalence] (i : ℤ) :
    ∃ (P : C) (y : (O ⋙ homologyFunctor _ i).obj P), (Function.Bijective fun d : D => d • y) ∧
      ∀ (M : C) (x : (O ⋙ homologyFunctor _ i).obj M),
        ∃ f : P ⟶ M, (O ⋙ homologyFunctor _ i).map f y = x := by
  let F := singleFunctor (ModuleCat.{u} D) i
  let H := homologyFunctor (ModuleCat.{u} D) i
  let A := ModuleCat.of D D
  let p : O.obj (O.objPreimage (F.obj A)) ≅ F.obj A := O.objObjPreimageIso _
  let α : F ⋙ H ≅ 𝟭 _ := singleFunctorCompHomologyFunctorIso (ModuleCat.{u} D) i
  let φ : (O ⋙ H).obj (O.objPreimage (F.obj A)) ≅ A := H.mapIso p ≪≫ α.app A
  refine ⟨O.objPreimage (F.obj A), φ.inv.hom (1 : D), ?_, fun M x => ?_⟩
  · have h : (fun d : D => d • φ.inv.hom (1 : D)) = φ.inv.hom := funext fun d =>
      (φ.inv.hom.map_smul d (1 : D)).symm.trans (congrArg φ.inv.hom (mul_one d))
    rw [h]
    exact ConcreteCategory.bijective_of_isIso φ.inv
  · obtain ⟨f, z, rfl⟩ := exists_homologyFunctor_map_eq x
    let q : A ⟶ A := ModuleCat.ofHom (LinearMap.toSpanSingleton D D ((α.hom.app A).hom z))
    obtain ⟨g, hg⟩ := O.map_surjective (p.hom ≫ F.map q ≫ f)
    have h1 : φ.inv ≫ (O ⋙ H).map g = q ≫ α.inv.app A ≫ H.map f := by
      have h2 : q ≫ α.inv.app A = α.inv.app A ≫ H.map (F.map q) := α.inv.naturality q
      rw [← Category.assoc q, h2]
      simp [φ, hg]
    have h2 : q.hom (1 : D) = (α.hom.app A).hom z := one_smul D _
    refine ⟨g, Eq.trans (b := (H.map f).hom ((α.inv.app A).hom (q.hom (1 : D)))) ?_ ?_⟩
    · have h3 := congrArg (fun t => t.hom (1 : D)) h1
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h3
      exact h3
    · rw [h2]
      exact congrArg (H.map f).hom (ConcreteCategory.congr_hom (α.hom_inv_id_app A) z)

namespace DerivedGeometry.SmoothCrystals

attribute [local instance] functionsModule

variable {k R S : Type u} [Field k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  [Algebra R S] [IsScalarTower k R S] [Algebra.Smooth k R]

/-- **The elements of an inverse image** along a free extension are combinations of units. -/
theorem bijective_sum_smul_inverseImageUnit {M : ModuleCat.{u} (differentialOperators k R)}
    {M' : ModuleCat.{u} (differentialOperators k S)} (e : (inverseImage k R S).obj M ≅ M')
    {ι : Type*} (b : Module.Basis ι R S) : Function.Bijective fun f : ι →₀ M =>
      f.sum fun i x => b i • e.hom.hom (inverseImageUnit S M x) := by
  classical
  let e₁ : (inverseImage k R S).obj M ≃ₗ[S] M' :=
    { e.toLinearEquiv with map_smul' := fun s y => e.hom.hom.map_smul (mulOperator s) y }
  let e' : S ⊗[R] M ≃ₗ[S] M' := (inverseImageFunctions M).symm.trans e₁
  have h := (e'.bijective.comp (equivFinsuppOfBasisLeft (N := M) b).symm.bijective)
  convert h using 2 with f
  rw [Function.comp_apply, equivFinsuppOfBasisLeft_symm_apply, map_finsuppSum]
  refine Finsupp.sum_congr fun i _ => ?_
  have h1 : b i ⊗ₜ[R] f i = b i • (1 : S) ⊗ₜ[R] f i := by
    rw [smul_tmul', smul_eq_mul, mul_one]
  rw [h1, map_smul]
  rfl

/-- The unit of an inverse image along a free extension is injective. -/
theorem injective_inverseImageUnit {M : ModuleCat.{u} (differentialOperators k R)}
    {M' : ModuleCat.{u} (differentialOperators k S)} (e : (inverseImage k R S).obj M ≅ M')
    {ι : Type*} [Nonempty ι] (b : Module.Basis ι R S) :
    Function.Injective fun x => e.hom.hom (inverseImageUnit S M x) := fun x y h =>
  Finsupp.single_injective (Classical.arbitrary ι) ((bijective_sum_smul_inverseImageUnit e b).1 (by
    beta_reduce at h ⊢
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), h]))

/-- The unit of an inverse image is linear over the functions. -/
theorem inverseImageUnit_smul (M : ModuleCat.{u} (differentialOperators k R)) (r : R) (x : M) :
    inverseImageUnit S M (r • x) = algebraMap R S r • inverseImageUnit S M x :=
  (smul_inverseImageUnit M (P := mulOperator (algebraMap R S r)) (D := mulOperator r)
    (fun r' => (map_mul (algebraMap R S) r r').symm) x).symm

/-- Units along a free extension keep elements without annihilators. -/
theorem eq_zero_of_smul_inverseImageUnit {M : ModuleCat.{u} (differentialOperators k R)}
    {M' : ModuleCat.{u} (differentialOperators k S)} (e : (inverseImage k R S).obj M ≅ M')
    {ι : Type*} (b : Module.Basis ι R S) {x : M} (hx : ∀ r : R, r • x = 0 → r = 0) {s : S}
    (hs : s • e.hom.hom (inverseImageUnit S M x) = 0) : s = 0 := by
  have h : (b.repr s).mapRange (· • x) (zero_smul R x) = 0 := by
    refine (bijective_sum_smul_inverseImageUnit e b).1 ?_
    beta_reduce
    rw [Finsupp.sum_mapRange_index (by simp), Finsupp.sum_zero_index, ← hs]
    conv_rhs => rw [← b.linearCombination_repr s, Finsupp.linearCombination_apply, Finsupp.sum,
      Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := (congrArg e.hom.hom (inverseImageUnit_smul M (b.repr s i) x)).trans
      (e.hom.hom.map_smul (mulOperator (algebraMap R S (b.repr s i))) _)
    rw [Algebra.smul_def, mul_comm, mul_smul]
    exact congrArg (b i • ·) h1
  refine b.repr.map_eq_zero_iff.1 (Finsupp.ext fun i => hx _ ?_)
  exact DFunLike.congr_fun h i

/-- **Natural maps to inverse images** of the cohomology of complexes are multiples of the unit, if
they are linear over the functions. -/
theorem exists_forall_eq_smul_inverseImageUnit
    [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] {C : Type*} [Category* C]
    {O : C ⥤ DerivedCategory (ModuleCat.{u} (differentialOperators k R))} [O.IsEquivalence] {i : ℤ}
    {K : C ⥤ ModuleCat.{u} (differentialOperators k S)}
    (e : (O ⋙ homologyFunctor _ i) ⋙ inverseImage k R S ≅ K) {ι : Type*} (b : Module.Basis ι R S)
    {w : ∀ M : C, (O ⋙ homologyFunctor _ i).obj M →+ K.obj M}
    (hw : ∀ {M N : C} (f : M ⟶ N) (x : (O ⋙ homologyFunctor _ i).obj M),
      w N ((O ⋙ homologyFunctor _ i).map f x) = K.map f (w M x))
    (hwR : ∀ (M : C) (r : R) (x : (O ⋙ homologyFunctor _ i).obj M),
      w M (r • x) = algebraMap R S r • w M x) :
    ∃ s : S, ∀ (M : C) (x : (O ⋙ homologyFunctor _ i).obj M),
      w M x = s • (e.hom.app M).hom (inverseImageUnit S _ x) := by
  let H : C ⥤ ModuleCat.{u} (differentialOperators k R) := O ⋙ homologyFunctor _ i
  let a (M : C) : H.obj M →+ K.obj M :=
    (e.hom.app M).hom.toAddMonoidHom.comp (inverseImageUnit S (H.obj M))
  have ha {M N : C} (f : M ⟶ N) (x : H.obj M) : K.map f (a M x) = a N (H.map f x) :=
    (ConcreteCategory.congr_hom (e.hom.naturality f) (inverseImageUnit S (H.obj M) x)).symm
  have haR (M : C) (r : R) (x : H.obj M) : a M (r • x) = algebraMap R S r • a M x :=
    (congrArg (e.hom.app M).hom (inverseImageUnit_smul _ r x)).trans
      ((e.hom.app M).hom.map_smul (mulOperator (algebraMap R S r)) _)
  obtain ⟨P, y, hy, hP⟩ := exists_free_class O i
  have hb := bijective_sum_smul_inverseImageUnit (e.app P) b
  obtain ⟨f, hf⟩ := hb.2 (w P y)
  have hf' : f.sum (fun j x => b j • a P x) = w P y := hf
  have hK {M N : C} (g : M ⟶ N) (s : S) (z : K.obj M) : K.map g (s • z) = s • K.map g z :=
    (K.map g).hom.map_smul (mulOperator s) z
  have h1 (j : ι) : ∃ c : R, f j = c • y := by
    obtain ⟨Q, hQ : Q • y = f j⟩ := hy.2 (f j)
    have h2 (r : R) : Q * mulOperator r = mulOperator r * Q := by
      obtain ⟨ρ, hρ⟩ := hP P (r • y)
      have h3 : f.mapRange (H.map ρ) (map_zero _) = f.mapRange (r • ·) (smul_zero r) := by
        refine hb.1 ?_
        beta_reduce
        rw [Finsupp.sum_mapRange_index (by simp), Finsupp.sum_mapRange_index (by simp)]
        refine Eq.trans (b := w P (r • y)) ?_ ?_
        · rw [← hρ, hw, ← hf', map_finsuppSum]
          exact Finsupp.sum_congr fun l _ => ((hK ρ _ _).trans (congrArg _ (ha ρ _))).symm
        · rw [hwR, ← hf', Finsupp.smul_sum]
          exact Finsupp.sum_congr fun l _ => ((smul_comm _ _ _).trans
            (congrArg (b l • ·) (haR P r _).symm))
      have h4 := DFunLike.congr_fun h3 j
      rw [Finsupp.mapRange_apply, Finsupp.mapRange_apply, ← hQ] at h4
      refine hy.1 ?_
      beta_reduce
      rw [mul_smul, mul_smul]
      exact (congrArg (Q • ·) hρ).symm.trans (((H.map ρ).hom.map_smul Q y).symm.trans h4)
    have h3 : Q = mulOperator (Q.1 1) := Subtype.ext (LinearMap.ext fun r => by
      have h4 := congrArg (fun T : differentialOperators k R => T.1 1) (h2 r)
      change Q.1 (r * 1) = r * Q.1 1 at h4
      change Q.1 r = Q.1 1 * r
      rw [mul_comm, ← h4, mul_one])
    exact ⟨Q.1 1, hQ.symm.trans (congrArg (· • y) h3)⟩
  choose c hc using h1
  refine ⟨∑ j ∈ f.support, b j * algebraMap R S (c j), fun M x => ?_⟩
  obtain ⟨g, rfl⟩ := hP M x
  have h2 : w P y = (∑ j ∈ f.support, b j * algebraMap R S (c j)) • a P y := by
    rw [← hf', Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    beta_reduce
    rw [hc j, haR, mul_smul]
  rw [hw, h2, hK]
  exact congrArg (_ • ·) (ha g y)

/-- **The units of an inverse image** along a projection of a product with the multiplicative group
are the elements that are killed by the derivation along the fibres. -/
theorem exists_inverseImageUnit_eq [CharZero k] {M : ModuleCat.{u} (differentialOperators k R)}
    {M' : ModuleCat.{u} (differentialOperators k S)} (e : (inverseImage k R S).obj M ≅ M')
    (b : Module.Basis ℤ R S) (hb : b 0 = 1) {θ : differentialOperators k S}
    (hθ : ∀ r, θ.1 (algebraMap R S r) = 0)
    (hθb : ∀ (n : ℤ) (s : S), θ.1 (b n * s) = b n * (n • s + θ.1 s)) {y : M'} (hy : θ • y = 0) :
    ∃ x : M, e.hom.hom (inverseImageUnit S M x) = y := by
  have he := bijective_sum_smul_inverseImageUnit e b
  obtain ⟨f, rfl⟩ := he.2 y
  have h1 (x : M) : θ • e.hom.hom (inverseImageUnit S M x) = 0 := by
    have h2 := smul_inverseImageUnit M (P := θ) (D := 0) (fun r => (hθ r).trans (map_zero _).symm) x
    rw [← map_smul, h2, zero_smul, map_zero, map_zero]
  have h2 (n : ℤ) (hn : n ∉ f.support) : n • f n = 0 := by
    rw [Finsupp.notMem_support_iff.1 hn, smul_zero]
  have h3 : Finsupp.onFinset f.support (fun n => n • f n) (fun n => not_imp_comm.1 (h2 n)) = 0 := by
    refine he.1 ?_
    beta_reduce
    rw [Finsupp.onFinset_sum _ (fun n => by simp), Finsupp.sum_zero_index, ← hy, Finsupp.smul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    beta_reduce
    rw [smul_smul_of_forall (hθb n), h1, add_zero, map_zsmul, map_zsmul]
  have h4 (n : ℤ) (hn : n ≠ 0) : f n = 0 := by
    have h5 : n • f n = 0 := DFunLike.congr_fun h3 n
    have h6 : algebraMap k R (n : k)⁻¹ * n = 1 := by
      rw [← map_intCast (algebraMap k R), ← map_mul, inv_mul_cancel₀ (Int.cast_ne_zero.2 hn),
        map_one]
    rw [← one_smul R (f n), ← h6, mul_smul, Int.cast_smul_eq_zsmul, h5, smul_zero]
  refine ⟨f 0, ?_⟩
  beta_reduce
  rw [Finsupp.sum_eq_single 0 (fun n _ hn => by rw [h4 n hn]; simp) (by simp), hb, one_smul]

variable [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] {C C' : Type*}
  [Category* C] [Category* C']
  {O : C ⥤ DerivedCategory (ModuleCat.{u} (differentialOperators k R))}
  [O.IsEquivalence] {i : ℤ} {H : C' ⥤ ModuleCat.{u} (differentialOperators k S)} {G : C ⥤ C'}
  {T : C' ⥤ C'} {B : C ⥤ C}

/-- **Translations of inverse images**: a translation of the larger algebra over an automorphism of
the smaller one multiplies units by a common function. -/
theorem exists_translation (e : (O ⋙ homologyFunctor _ i) ⋙ inverseImage k R S ≅ G ⋙ H)
    {ι : Type*} (b : Module.Basis ι R S) (h : B ⋙ G = G ⋙ T) (ν : 𝟭 C ≅ B)
    {t : ∀ N : C', H.obj N →+ H.obj (T.obj N)}
    (ht : ∀ {N N' : C'} (f : N ⟶ N') (x : H.obj N), t N' (H.map f x) = H.map (T.map f) (t N x))
    (htR : ∀ (N : C') (r : R) (x : H.obj N),
      t N (algebraMap R S r • x) = algebraMap R S r • t N x) :
    ∃ s : S, ∀ {M : C} {N : C'} (hN : G.obj M = N) (hT : T.obj N = N) (hB : M = B.obj M)
      {φ : M ⟶ M}, ν.hom.app M = φ ≫ eqToHom hB → ∀ x : (O ⋙ homologyFunctor _ i).obj M,
        H.map (eqToHom hT) (t N ((e.app M ≪≫ H.mapIso (eqToIso hN)).hom.hom
          (inverseImageUnit S _ x))) = s • (e.app M ≪≫ H.mapIso (eqToIso hN)).hom.hom
            (inverseImageUnit S _ ((O ⋙ homologyFunctor _ i).map φ x)) := by
  let q : G ≅ G ⋙ T := Functor.isoWhiskerRight ν G ≪≫ eqToIso h
  let e' : (O ⋙ homologyFunctor _ i) ⋙ inverseImage k R S ≅ (G ⋙ T) ⋙ H :=
    e ≪≫ Functor.isoWhiskerRight q H
  let w (M : C) : (O ⋙ homologyFunctor _ i).obj M →+ H.obj (T.obj (G.obj M)) :=
    (t (G.obj M)).comp ((e.hom.app M).hom.toAddMonoidHom.comp (inverseImageUnit S _))
  have hw {M N : C} (f : M ⟶ N) (x : (O ⋙ homologyFunctor _ i).obj M) :
      w N ((O ⋙ homologyFunctor _ i).map f x) = ((G ⋙ T) ⋙ H).map f (w M x) :=
    (congrArg (t (G.obj N)) (ConcreteCategory.congr_hom (e.hom.naturality f)
      (inverseImageUnit S ((O ⋙ homologyFunctor _ i).obj M) x))).trans (ht (G.map f) _)
  have hwR (M : C) (r : R) (x : (O ⋙ homologyFunctor _ i).obj M) :
      w M (r • x) = algebraMap R S r • w M x :=
    (congrArg (t (G.obj M)) ((congrArg (e.hom.app M).hom (inverseImageUnit_smul _ r x)).trans
      ((e.hom.app M).hom.map_smul (mulOperator (algebraMap R S r)) _))).trans (htR _ r _)
  obtain ⟨s, hs⟩ := exists_forall_eq_smul_inverseImageUnit e' b hw hwR
  refine ⟨s, fun {M N} hN hT hB φ hφ x => ?_⟩
  subst hN
  have h1 := hs M x
  have h2 : q.hom.app M ≫ eqToHom hT = G.map φ := by
    have h3 : q.hom.app M = G.map (ν.hom.app M) ≫ eqToHom (Functor.congr_obj h M) :=
      congrArg (G.map (ν.hom.app M) ≫ ·) (eqToHom_app h M)
    rw [h3, hφ, Functor.map_comp, eqToHom_map, Category.assoc, Category.assoc, eqToHom_trans,
      eqToHom_trans, eqToHom_refl, Category.comp_id]
  have h3 : (e.app M ≪≫ H.mapIso (eqToIso rfl)).hom = e.hom.app M := by simp
  rw [h3]
  have h4 (z : H.obj (T.obj (G.obj M))) :
      H.map (eqToHom hT) (s • z) = s • H.map (eqToHom hT) z :=
    (H.map (eqToHom hT)).hom.map_smul (mulOperator s) z
  refine ((congrArg (H.map (eqToHom hT)) h1).trans (h4 _)).trans (congrArg (s • ·) ?_)
  exact (ConcreteCategory.congr_hom ((H.map_comp (q.hom.app M) (eqToHom hT)).symm.trans
    (congrArg H.map h2)) ((e.hom.app M).hom (inverseImageUnit S _ x))).trans
      (ConcreteCategory.congr_hom (e.hom.naturality φ)
        (inverseImageUnit S ((O ⋙ homologyFunctor _ i).obj M) x)).symm

/-- **Translations of a product with the multiplicative group** multiply the vectors of a weight by
a power and a common function. -/
theorem exists_translation_eq_smul [CharZero k]
    (e : (O ⋙ homologyFunctor _ i) ⋙ inverseImage k R S ≅ G ⋙ H) (b : Module.Basis ℤ R S)
    (hb : ∀ m n, b (m + n) = b m * b n) (hb0 : b 0 = 1) (h : G = G ⋙ T)
    {t : ∀ N : C', H.obj N →+ H.obj (T.obj N)}
    (ht : ∀ {N N' : C'} (f : N ⟶ N') (x : H.obj N), t N' (H.map f x) = H.map (T.map f) (t N x))
    (htR : ∀ (N : C') (r : R) (x : H.obj N), t N (algebraMap R S r • x) = algebraMap R S r • t N x)
    {ζ : kˣ} (htb : ∀ (N : C') (n : ℤ) (x : H.obj N),
      t N (b n • x) = algebraMap k S ↑(ζ ^ n) • b n • t N x)
    {θ : differentialOperators k S} (hθ : ∀ r, θ.1 (algebraMap R S r) = 0)
    (hθb : ∀ (n : ℤ) (s : S), θ.1 (b n * s) = b n * (n • s + θ.1 s)) :
    ∃ s : S, ∀ {M : C} {N : C'} (_ : G.obj M = N) (hT : T.obj N = N) {n : ℤ} {z : H.obj N},
      θ • z = n • z → H.map (eqToHom hT) (t N z) = algebraMap k S ↑(ζ ^ n) • s • z := by
  obtain ⟨s, hs⟩ := exists_translation e b (B := 𝟭 C) (h : 𝟭 C ⋙ G = G ⋙ T) (Iso.refl _) ht htR
  refine ⟨s, fun {M N} hN hT n z hz => ?_⟩
  have h1 : θ • b (-n) • z = 0 := by
    rw [smul_smul_of_forall (hθb _), hz, ← add_smul, neg_add_cancel, zero_smul, smul_zero]
  obtain ⟨x, hx⟩ := exists_inverseImageUnit_eq (e.app M ≪≫ H.mapIso (eqToIso hN)) b hb0 hθ hθb h1
  have h2 := hs hN hT rfl (φ := 𝟙 M) (Category.comp_id _).symm x
  rw [CategoryTheory.Functor.map_id, ModuleCat.id_apply, hx, htb] at h2
  have h3 (a : S) (z : H.obj (T.obj N)) : H.map (eqToHom hT) (a • z) = a • H.map (eqToHom hT) z :=
    (H.map (eqToHom hT)).hom.map_smul (mulOperator a) z
  have h4 := congrArg (fun z => algebraMap k S ↑(ζ ^ n) • b n • z) h2
  beta_reduce at h4
  have h5 : algebraMap k S ↑(ζ ^ n) * b n * algebraMap k S ↑(ζ ^ (-n)) * b (-n) = 1 := by
    rw [mul_assoc, mul_mul_mul_comm, ← hb, add_neg_cancel, hb0, mul_one, ← map_mul,
      ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, map_one]
  have h6 : b n • s • b (-n) • z = s • z := by
    rw [← mul_smul, ← mul_smul, mul_right_comm, ← hb, add_neg_cancel, hb0, one_mul]
  rw [h3, h3, ← mul_smul, ← mul_smul, ← mul_smul, h5, one_smul, h6] at h4
  exact h4

/-- **The units of inverse images** along a free extension, and translations of the larger
algebra. -/
theorem exists_units (e : (O ⋙ homologyFunctor _ i) ⋙ inverseImage k R S ≅ G ⋙ H) {ι : Type*}
    [Nonempty ι] (b : Module.Basis ι R S) (h : B ⋙ G = G ⋙ T) (ν : 𝟭 C ≅ B)
    {t : ∀ N : C', H.obj N →+ H.obj (T.obj N)}
    (ht : ∀ {N N' : C'} (f : N ⟶ N') (x : H.obj N), t N' (H.map f x) = H.map (T.map f) (t N x))
    (htR : ∀ (N : C') (r : R) (x : H.obj N),
      t N (algebraMap R S r • x) = algebraMap R S r • t N x) :
    ∃ (u : ∀ (M : C) (N : C'), G.obj M = N → (O ⋙ homologyFunctor _ i).obj M →+ H.obj N) (s : S),
      ∀ (M : C) (N : C') (hN : G.obj M = N),
        (∀ (P : differentialOperators k S) (D : differentialOperators k R),
          (∀ r, P.1 (algebraMap R S r) = algebraMap R S (D.1 r)) →
            ∀ x, P • u M N hN x = u M N hN (D • x)) ∧
        Function.Injective (u M N hN) ∧
        (∀ x, (∀ r : R, r • x = 0 → r = 0) → ∀ s : S, s • u M N hN x = 0 → s = 0) ∧
        ∀ (hT : T.obj N = N) (hB : M = B.obj M) (φ : M ⟶ M), ν.hom.app M = φ ≫ eqToHom hB →
          ∀ x, H.map (eqToHom hT) (t N (u M N hN x)) =
            s • u M N hN ((O ⋙ homologyFunctor _ i).map φ x) := by
  obtain ⟨s, hs⟩ := exists_translation e b h ν ht htR
  let e' (M : C) (N : C') (hN : G.obj M = N) := e.app M ≪≫ H.mapIso (eqToIso hN)
  refine ⟨fun M N hN => (e' M N hN).hom.hom.toAddMonoidHom.comp (inverseImageUnit S _), s,
    fun M N hN => ⟨fun P D hPD x => ?_, injective_inverseImageUnit (e' M N hN) b, fun x hx s =>
      eq_zero_of_smul_inverseImageUnit (e' M N hN) b hx, fun hT hB φ hφ => hs hN hT hB hφ⟩⟩
  exact ((e' M N hN).hom.hom.map_smul P _).symm.trans
    (congrArg (e' M N hN).hom.hom (smul_inverseImageUnit _ hPD x))

end DerivedGeometry.SmoothCrystals

end
