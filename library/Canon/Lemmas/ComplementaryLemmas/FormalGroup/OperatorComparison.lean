import Canon.Lemmas.ComplementaryLemmas.FormalGroup.FrobeniusComparison
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.MvBaseChange

/-!
# The two definitions of the Frobenius operator and of the `q`-typification

Let `A` be a discrete valuation ring with finite residue field of `q` elements and field of
fractions `K`. For a formal `A`-module of finite dimension over `R` that is the image of one with a
logarithm, the operators `f_π` and `e^q` defined by such a logarithm agree with those defined by the
universal formal `A`-module.
-/

noncomputable section

open MvPowerSeries IsLocalRing

universe u

namespace ComplementaryLemmas.FunctionalEquation

open FormalAModule

attribute [local instance] MvPolynomial.algebraMvPolynomial

section Transform

variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Finite (ResidueField A)] {K : Type*} [Field K] [Algebra A K] [FaithfulSMul A K]
  {m q : ℕ} {π : A} {B L : Type*} [CommRing B] [Algebra A B] [CommRing L] [Algebra A L]
  [Algebra B L] [Algebra K L] [IsScalarTower A B L] [IsScalarTower A K L]
  {G : InfiniteDimFormalAModule A B (Fin m)} {g : Fin m → MvPowerSeries (Fin m) L}

/-- A formal `A`-module with index set `Fin m` as one of dimension `m`. -/
def ofIndexed {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (G : InfiniteDimFormalAModule A B (Fin m)) : MvFormalAModule A B m where
  law := ⟨G.law, fun i ↦ by
    ext e
    rw [coeff_truncTotal_eq_ite, coeff_truncTotal_eq_ite]
    split_ifs with he
    exacts [G.coeff_law i e he, rfl], G.assoc⟩
  comm := ⟨G.comm⟩
  smul := G.smul
  constantCoeff_smul := G.constantCoeff_smul
  smul_map_add := G.smul_map_add
  smul_add := G.smul_add
  smul_mul := G.smul_mul
  smul_one := G.smul_one
  coeff_smul a i j := by
    rw [G.coeff_smul a i _ (by rw [Finsupp.degree_single]; omega), coeff_C_mul, coeff_X]
    simp only [Finsupp.single_left_inj one_ne_zero, eq_comm (a := j), mul_ite, mul_one, mul_zero]

/-- `Σ x_n tⁿ ↦ Σ c_n x_{s(n)} tⁿ`, applied to the logarithm, carries the universal curve to one
over `A[S; C]`. -/
def IsIntegralTransform {A : Type*} [CommRing A] (K : Type*) [Field K] [Algebra A K] (π : A) {q : ℕ}
    (hq : 2 ≤ q) (m : ℕ) (c : ℕ → A) (s : ℕ → ℕ) : Prop :=
  s 0 = 0 ∧ ∀ i, ∃ w : PowerSeries (MvPolynomial (SCIdx m) A),
    PowerSeries.map (MvPolynomial.map (algebraMap A K)) w = transformOfLog (logSC K π hq m)
      (fun n ↦ algebraMap A _ (c n)) s (universalCurve K m) i

/-- An operator that carries the universal curve to one over `A[S; C]` is defined on the curves of
a formal `A`-module with a logarithm. -/
theorem exists_logTransform (hπ : Irreducible π) (hcard : Nat.card (ResidueField A) = q)
    (hq : 2 ≤ q) (hinj : Function.Injective (algebraMap B L)) (hg : G.IsLogarithm g) {c : ℕ → A}
    {s : ℕ → ℕ} (hT : IsIntegralTransform K π hq m c s)
    {γ : Fin m → PowerSeries B} (h0 : ∀ i, PowerSeries.constantCoeff (γ i) = 0) :
    ∃ δ : Fin m → PowerSeries B, (∀ i, PowerSeries.constantCoeff (δ i) = 0) ∧
      ∀ i, (g i).subst (fun j ↦ PowerSeries.map (algebraMap B L) (δ j)) =
        logTransform g (fun n ↦ algebraMap A L (c n)) s
          (fun j ↦ PowerSeries.map (algebraMap B L) (γ j)) i := by
  obtain ⟨hs, hT⟩ := hT
  choose w hw using hT
  obtain ⟨v, -, hvg, hvγ⟩ := exists_isClassifying (K := K) (M := ofIndexed G) (γ := ⟨γ, h0⟩) hπ
    hcard hq hinj hg (AlgHom.id A B) (fun _ ↦ rfl) (fun _ _ ↦ rfl) h0 fun _ ↦ rfl
  have hf := modEqDegree_two_logSC K π hq m
  have ha (a : A) : specialise K (algebraMap B L) v (algebraMap A _ a) = algebraMap A L a := by
    rw [IsScalarTower.algebraMap_apply A K L]
    exact specialise_C _ _ _
  have h1 := map_transformOfLog (specialise K (algebraMap B L) v) hf
    (c := fun n ↦ algebraMap A _ (c n)) (constantCoeff_universalCurve _ m) hs
  simp only [hvg, hvγ, ha] at h1
  have hγ (i : Fin m) :
      PowerSeries.constantCoeff (PowerSeries.map (algebraMap B L) (γ i)) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, map_zero]
  have hg2 (i : Fin m) : ModEqDegree 2 (g i) (X i) := fun n hn ↦ hg.2.1 i n hn
  have hδ (i : Fin m) : PowerSeries.map (algebraMap B L)
      (PowerSeries.map (MvPolynomial.aeval v : MvPolynomial (SCIdx m) A →ₐ[A] B).toRingHom (w i)) =
        transformOfLog g (fun n ↦ algebraMap A L (c n)) s
          (fun j ↦ PowerSeries.map (algebraMap B L) (γ j)) i := by
    rw [← h1, ← hw]
    refine PowerSeries.ext fun n ↦ ?_
    simp only [PowerSeries.coeff_map]
    exact (specialise_map (K := K) v _).symm
  refine ⟨fun i ↦ PowerSeries.map
    (MvPolynomial.aeval v : MvPolynomial (SCIdx m) A →ₐ[A] B).toRingHom (w i), fun i ↦ hinj ?_,
    fun i ↦ ?_⟩
  · have := congrArg PowerSeries.constantCoeff (hδ i)
    rw [constantCoeff_transformOfLog hg2 hγ hs] at this
    rw [map_zero, ← this]
    rfl
  · simp only [hδ]
    exact subst_compInv_subst hg2 (constantCoeff_logTransform hg2 hγ hs) i

end Transform

section Presentation

variable {A : Type*} [CommRing A] {K : Type*} [Field K] [Algebra A K] {R : Type u} [CommRing R]
  [Algebra A R] {m : ℕ}

/-- `M` is the image of a formal `A`-module with a logarithm, along a surjective map of rings. -/
def HasPresentation (K : Type*) [Field K] [Algebra A K] (M : MvFormalAModule A R m) : Prop :=
  ∃ (B L : Type u) (_ : CommRing B) (_ : Algebra A B) (_ : CommRing L) (_ : Algebra A L)
    (_ : Algebra B L) (_ : Algebra K L) (G : InfiniteDimFormalAModule A B (Fin m))
    (g : Fin m → MvPowerSeries (Fin m) L) (φ : B →+* R),
    M.toInfiniteDimFormalAModule.IsLogPresentation K (B := R) G g φ ∧ Function.Surjective φ

/-- Base change of a logarithm. -/
theorem isLogarithm_map {B L B' L' : Type*} [CommRing B] [Algebra A B] [CommRing L] [Algebra A L]
    [Algebra B L] [CommRing B'] [Algebra A B'] [CommRing L'] [Algebra A L'] [Algebra B' L']
    {G : InfiniteDimFormalAModule A B (Fin m)} {g : Fin m → MvPowerSeries (Fin m) L}
    (hg : G.IsLogarithm g) {G' : InfiniteDimFormalAModule A B' (Fin m)} {ψ : B →+* B'}
    {ρ : L →ₐ[A] L'} (hρ : ∀ b, ρ (algebraMap B L b) = algebraMap B' L' (ψ b))
    (hlaw : ∀ i, G'.law i = MvPowerSeries.map ψ (G.law i))
    (hsmul : ∀ a i, G'.smul a i = MvPowerSeries.map ψ (G.smul a i)) :
    G'.IsLogarithm fun i ↦ MvPowerSeries.map (ρ : L →+* L') (g i) := by
  have hg2 (i : Fin m) : ModEqDegree 2 (g i) (X i) := fun n hn ↦ hg.2.1 i n hn
  have hmap {σ : Type} (f : MvPowerSeries σ B) :
      MvPowerSeries.map (algebraMap B' L') (MvPowerSeries.map ψ f) =
        MvPowerSeries.map (ρ : L →+* L') (MvPowerSeries.map (algebraMap B L) f) :=
    MvPowerSeries.ext fun n ↦ by
      simp only [coeff_map]
      exact (hρ _).symm
  have hX (c : Fin 2) : HasSubst fun j : Fin m ↦ (X (c, j) : MvPowerSeries (Fin 2 × Fin m) L) :=
    hasSubst_X_comp c
  obtain ⟨-, -, h3, h4⟩ := hg
  refine ⟨hasSubst_of_constantCoeff_zero fun i ↦ ?_, fun i e he ↦ modEqDegree_map_X _ (hg2 i) e he,
    fun i ↦ ?_, fun a i ↦ ?_⟩
  · rw [constantCoeff_map, constantCoeff_of_modEqDegree hg2, map_zero]
  · have h := congrArg (MvPowerSeries.map (ρ : L →+* L')) (h3 i)
    rw [map_add, map_subst (G.hasSubst_law.map _), map_subst (hX 0), map_subst (hX 1)] at h
    simp only [← hmap, ← hlaw, map_X] at h
    exact h
  · have h := congrArg (MvPowerSeries.map (ρ : L →+* L')) (h4 a i)
    rw [map_subst ((G.hasSubst_smul a).map _), smul_eq_C_mul, map_mul, map_C] at h
    simp only [← hmap, ← hsmul] at h
    rw [h, smul_eq_C_mul]
    exact congrArg (C · * _) (ρ.commutes a)

/-- A formal `A`-module that is the image of one with a logarithm is so along a surjective map. -/
theorem hasPresentation {B L : Type u} [CommRing B] [Algebra A B] [CommRing L] [Algebra A L]
    [Algebra B L] [Algebra K L] {M : MvFormalAModule A R m}
    {G : InfiniteDimFormalAModule A B (Fin m)} {g : Fin m → MvPowerSeries (Fin m) L}
    {φ : B →+* R} (h : M.toInfiniteDimFormalAModule.IsLogPresentation K (B := R) G g φ) :
    HasPresentation K M := by
  obtain ⟨hinj, hK, hB, hg, hlaw, hsmul⟩ := h
  let ψ : MvPolynomial R B →+* R := MvPolynomial.eval₂Hom φ id
  have hψ {σ : Type} (f : MvPowerSeries σ B) :
      MvPowerSeries.map ψ (MvPowerSeries.map MvPolynomial.C f) = MvPowerSeries.map φ f :=
    MvPowerSeries.ext fun n ↦ by
      simp only [coeff_map]
      exact MvPolynomial.eval₂Hom_C _ _ _
  refine ⟨MvPolynomial R B, MvPolynomial R L, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, (mapModule (ofIndexed G)
      (IsScalarTower.toAlgHom A B (MvPolynomial R B))).toInfiniteDimFormalAModule,
    fun i ↦ MvPowerSeries.map ((IsScalarTower.toAlgHom A L (MvPolynomial R L) :
      L →ₐ[A] MvPolynomial R L) : L →+* MvPolynomial R L) (g i), ψ,
    ⟨MvPolynomial.map_injective _ hinj, fun a ↦ ?_, fun a ↦ ?_, ?_, fun i ↦ ?_, fun a i ↦ ?_⟩,
    fun r ↦ ⟨MvPolynomial.X r, MvPolynomial.eval₂Hom_X' _ _ _⟩⟩
  · exact congrArg MvPolynomial.C (hK a)
  · rw [MvPolynomial.algebraMap_apply, algebraMap_mvPolynomial, MvPolynomial.map_C, hB]
    rfl
  · exact isLogarithm_map hg (ψ := MvPolynomial.C) (fun b ↦ (MvPolynomial.map_C _ _).symm)
      (fun _ ↦ rfl) fun _ _ ↦ rfl
  · exact (hψ _).trans (hlaw i)
  · exact (hψ _).trans (hsmul a i)

/-- In positive dimension, the map of a presentation is a map of `A`-algebras. -/
theorem map_algebraMap_of_isLogPresentation [NeZero m] {B L : Type*} [CommRing B] [Algebra A B]
    [CommRing L] [Algebra A L] [Algebra B L] [Algebra K L] {M : MvFormalAModule A R m}
    {G : InfiniteDimFormalAModule A B (Fin m)} {g : Fin m → MvPowerSeries (Fin m) L}
    {φ : B →+* R} (h : M.toInfiniteDimFormalAModule.IsLogPresentation K (B := R) G g φ) (a : A) :
    φ (algebraMap A B a) = algebraMap A R a := by
  have h1 := congrArg (coeff (Finsupp.single 0 1)) (h.2.2.2.2.2 a 0)
  have h2 := (ofIndexed G).coeff_smul a 0 0
  have h3 := M.coeff_smul a 0 0
  rw [if_pos rfl] at h2 h3
  rw [coeff_map, coeff_map] at h1
  exact (congrArg φ h2.symm).trans (h1.trans h3)

/-- `g(a γ + δ) = a g(γ) + g(δ)` for the logarithm `g`. -/
theorem subst_smul_add {B L : Type*} [CommRing B] [Algebra A B] [CommRing L] [Algebra A L]
    [Algebra B L] {G : InfiniteDimFormalAModule A B (Fin m)} {g : Fin m → MvPowerSeries (Fin m) L}
    (hg : G.IsLogarithm g) (a : A) (γ δ : G.Curve B) (i : Fin m) :
    (g i).subst (fun j ↦ PowerSeries.map (algebraMap B L) ((a • γ + δ).toFun j)) =
      algebraMap A L a • (g i).subst (fun j ↦ PowerSeries.map (algebraMap B L) (γ.toFun j)) +
        (g i).subst fun j ↦ PowerSeries.map (algebraMap B L) (δ.toFun j) := by
  have hg2 (i : Fin m) : ModEqDegree 2 (g i) (X i) := fun n hn ↦ hg.2.1 i n hn
  obtain ⟨h1, h2⟩ := lawOfLog_of_isLogarithm hg
  have h0 (γ : G.Curve B) (j : Fin m) :
      MvPowerSeries.constantCoeff (MvPowerSeries.map (algebraMap B L) (γ.toFun j)) = 0 := by
    rw [constantCoeff_map]
    exact (congrArg _ (γ.constantCoeff_toFun j)).trans (map_zero _)
  have hsmul (j : Fin m) : MvPowerSeries.map (algebraMap B L) ((a • γ).toFun j) =
      (smulOfLog g (algebraMap A L a) j).subst fun k ↦
        MvPowerSeries.map (algebraMap B L) (γ.toFun k) := by
    rw [h2]
    exact map_subst γ.hasSubst (G.smul a j)
  have hadd (j : Fin m) : MvPowerSeries.map (algebraMap B L) ((a • γ + δ).toFun j) =
      MvFormalGroup.subst₂ (lawOfLog g)
        (fun k ↦ MvPowerSeries.map (algebraMap B L) ((a • γ).toFun k))
        (fun k ↦ MvPowerSeries.map (algebraMap B L) (δ.toFun k)) j := by
    rw [funext h1]
    exact map_subst₂ (algebraMap B L) G.law (a • γ).constantCoeff_toFun δ.constantCoeff_toFun j
  refine (congrArg (fun u ↦ (g i).subst u) (funext hadd)).trans ?_
  rw [subst_subst₂_lawOfLog hg2 (h0 _) (h0 _), funext hsmul, subst_smulOfLog_subst hg2 _ (h0 γ)]
  rfl

/-- The image of `a γ + δ` under the map of a presentation. -/
theorem map_smul_add {B L : Type*} [CommRing B] [Algebra A B] [CommRing L] [Algebra A L]
    [Algebra B L] [Algebra K L] {M : MvFormalAModule A R m}
    {G : InfiniteDimFormalAModule A B (Fin m)} {g : Fin m → MvPowerSeries (Fin m) L}
    {φ : B →+* R} (h : M.toInfiniteDimFormalAModule.IsLogPresentation K (B := R) G g φ)
    {γ' δ' : G.Curve B} {γ δ : M.toInfiniteDimFormalAModule.Curve R}
    (hγ : ∀ i, PowerSeries.map φ (γ'.toFun i) = γ.toFun i)
    (hδ : ∀ i, PowerSeries.map φ (δ'.toFun i) = δ.toFun i) (a : A) (i : Fin m) :
    PowerSeries.map φ ((a • γ' + δ').toFun i) = (a • γ + δ).toFun i := by
  obtain ⟨-, -, -, -, hlaw, hsmul⟩ := h
  have h1 (j : Fin m) : MvPowerSeries.map φ ((a • γ').toFun j) = (a • γ).toFun j :=
    (map_subst γ'.hasSubst (G.smul a j)).trans (by
      rw [hsmul]
      exact congrArg (fun u ↦ MvPowerSeries.subst u _) (funext hγ))
  refine (map_subst₂ φ G.law (a • γ').constantCoeff_toFun δ'.constantCoeff_toFun i).trans ?_
  rw [funext hlaw, funext h1]
  exact congrArg (fun u ↦ MvFormalGroup.subst₂ _ _ u i) (funext hδ)

/-- Curves lift along the map of a presentation if this is surjective. -/
theorem exists_lift {B : Type*} [CommRing B] [Algebra A B] {M : MvFormalAModule A R m}
    (G : InfiniteDimFormalAModule A B (Fin m)) {φ : B →+* R} (hφ : Function.Surjective φ)
    (γ : M.toInfiniteDimFormalAModule.Curve R) :
    ∃ γ' : G.Curve B, ∀ i, PowerSeries.map φ (γ'.toFun i) = γ.toFun i := by
  choose r hr using hφ
  have h0 (i : Fin m) : PowerSeries.constantCoeff
      (PowerSeries.mk fun n ↦ if n = 0 then 0 else r (PowerSeries.coeff n (γ.toFun i))) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, if_pos rfl]
  refine ⟨⟨_, h0, hasSubst_of_constantCoeff_zero h0⟩, fun i ↦ PowerSeries.ext fun n ↦ ?_⟩
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, apply_ite φ, hr, map_zero]
  split_ifs with hn
  · rw [hn, PowerSeries.coeff_zero_eq_constantCoeff_apply, γ.constantCoeff_toFun]
  · rfl

end Presentation

section Operators

variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Finite (ResidueField A)] {K : Type*} [Field K] [Algebra A K] [FaithfulSMul A K] {m q : ℕ}
  {π : A} (hπ : Irreducible π) (hcard : Nat.card (ResidueField A) = q) (hq : 2 ≤ q) {c : ℕ → A}
  {s : ℕ → ℕ} (hT : IsIntegralTransform K π hq m c s) {R : Type u} [CommRing R] [Algebra A R]
  {M : MvFormalAModule A R m}

include hπ hcard hT in
/-- The value of an operator on curves that is given by a logarithm. -/
theorem toFun_of_isLogTransform {γ δ : M.toInfiniteDimFormalAModule.Curve R}
    (h : M.toInfiniteDimFormalAModule.IsLogTransform K c s γ δ) :
    (@Classical.epsilon M.law.Curve ⟨0⟩ fun δ ↦
      ∃ φ, M.IsClassifying K π hq φ ⟨γ.toFun, γ.constantCoeff_toFun⟩ ∧
        ∀ i, IsPushforward φ (transformOfLog (logSC K π hq m) (fun n ↦ algebraMap A _ (c n)) s
          (universalCurve K m) i) (δ.toFun i)).toFun = δ.toFun := by
  rcases m with - | m
  · exact funext fun i ↦ i.elim0
  obtain ⟨B, L, _, _, _, _, _, _, G, g, φ, γ', δ', hG, hγ, hδ, hlog⟩ := h
  have hφ := map_algebraMap_of_isLogPresentation hG
  obtain ⟨hinj, hK, hB, hg, hlaw, hsmul⟩ := hG
  have : IsScalarTower A B L := .of_algebraMap_eq fun a ↦ (hB a).symm
  have : IsScalarTower A K L := .of_algebraMap_eq hK
  funext i
  rw [toFun_epsilon_of_isLogarithm (K := K) (M := M) (γ := ⟨γ.toFun, γ.constantCoeff_toFun⟩) hπ
    hcard hq hinj hg ⟨φ, hφ⟩ hlaw hsmul γ'.constantCoeff_toFun hγ δ'.constantCoeff_toFun hT.1 hlog
    hT.2 i]
  exact hδ i

include hπ hcard hT in
/-- An operator on curves that is given by a logarithm is determined by any logarithm. -/
theorem epsilon_eq {γ δ : M.toInfiniteDimFormalAModule.Curve R}
    (h : M.toInfiniteDimFormalAModule.IsLogTransform K c s γ δ) :
    @Classical.epsilon _ ⟨0⟩ (M.toInfiniteDimFormalAModule.IsLogTransform K c s γ) = δ :=
  InfiniteDimFormalAModule.Curve.ext ((toFun_of_isLogTransform hπ hcard hq hT
    (Classical.epsilon_spec ⟨δ, h⟩)).symm.trans (toFun_of_isLogTransform hπ hcard hq hT h))

include hπ hcard hT in
/-- An operator on curves that is given by a logarithm, on a curve and on one that lifts it. -/
theorem exists_lift_logTransform {B L : Type*} [CommRing B] [Algebra A B] [CommRing L]
    [Algebra A L] [Algebra B L] [Algebra K L] {G : InfiniteDimFormalAModule A B (Fin m)}
    {g : Fin m → MvPowerSeries (Fin m) L} {φ : B →+* R}
    (hG : M.toInfiniteDimFormalAModule.IsLogPresentation K (B := R) G g φ)
    (hφ : Function.Surjective φ) (γ : M.toInfiniteDimFormalAModule.Curve R) :
    ∃ (γ' δ' : G.Curve B) (δ : M.toInfiniteDimFormalAModule.Curve R),
      (∀ i, PowerSeries.map φ (γ'.toFun i) = γ.toFun i) ∧
      (∀ i, PowerSeries.map φ (δ'.toFun i) = δ.toFun i) ∧
      ∀ i, (g i).subst (fun j ↦ PowerSeries.map (algebraMap B L) (δ'.toFun j)) =
        logTransform g (fun n ↦ algebraMap A L (c n)) s
          (fun j ↦ PowerSeries.map (algebraMap B L) (γ'.toFun j)) i := by
  obtain ⟨hinj, hK, hB, hg, -, -⟩ := hG
  have : IsScalarTower A B L := .of_algebraMap_eq fun a ↦ (hB a).symm
  have : IsScalarTower A K L := .of_algebraMap_eq hK
  obtain ⟨γ', hγ⟩ := exists_lift G hφ γ
  obtain ⟨δ', hδ0, hδ⟩ :=
    exists_logTransform (K := K) hπ hcard hq hinj hg hT γ'.constantCoeff_toFun
  have hδ1 (i : Fin m) : PowerSeries.constantCoeff (PowerSeries.map φ (δ' i)) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hδ0, map_zero]
  exact ⟨γ', ⟨δ', hδ0, hasSubst_of_constantCoeff_zero hδ0⟩, ⟨fun i ↦ PowerSeries.map φ (δ' i), hδ1,
    hasSubst_of_constantCoeff_zero hδ1⟩, hγ, fun _ ↦ rfl, hδ⟩

variable (hM : HasPresentation K M)

include hπ hcard hT hM

/-- An operator on curves that is given by a logarithm is defined on all curves. -/
theorem exists_isLogTransform (γ : M.toInfiniteDimFormalAModule.Curve R) :
    ∃ δ, M.toInfiniteDimFormalAModule.IsLogTransform K c s γ δ := by
  obtain ⟨B, L, _, _, _, _, _, _, G, g, φ, hG, hφ⟩ := hM
  obtain ⟨γ', δ', δ, h1, h2, h3⟩ := exists_lift_logTransform hπ hcard hq hT hG hφ γ
  exact ⟨δ, B, L, _, _, _, _, _, _, G, g, φ, γ', δ', hG, h1, h2, h3⟩

/-- An operator on curves that is given by a logarithm is `A`-linear. -/
theorem isLinearMap_epsilon : IsLinearMap A fun γ : M.toInfiniteDimFormalAModule.Curve R ↦
    @Classical.epsilon _ ⟨0⟩ (M.toInfiniteDimFormalAModule.IsLogTransform K c s γ) := by
  set T := fun γ : M.toInfiniteDimFormalAModule.Curve R ↦
    @Classical.epsilon _ ⟨0⟩ (M.toInfiniteDimFormalAModule.IsLogTransform K c s γ)
  have key (a : A) (γ δ : M.toInfiniteDimFormalAModule.Curve R) :
      T (a • γ + δ) = a • T γ + T δ := by
    obtain ⟨B, L, _, _, _, _, _, _, G, g, φ, hG, hφ⟩ := hM
    obtain ⟨γ₁, γ₂, γ₃, h1, h2, h3⟩ := exists_lift_logTransform hπ hcard hq hT hG hφ γ
    obtain ⟨δ₁, δ₂, δ₃, h4, h5, h6⟩ := exists_lift_logTransform hπ hcard hq hT hG hφ δ
    have e1 : T γ = γ₃ :=
      epsilon_eq hπ hcard hq hT ⟨B, L, _, _, _, _, _, _, G, g, φ, γ₁, γ₂, hG, h1, h2, h3⟩
    have e2 : T δ = δ₃ :=
      epsilon_eq hπ hcard hq hT ⟨B, L, _, _, _, _, _, _, G, g, φ, δ₁, δ₂, hG, h4, h5, h6⟩
    rw [e1, e2]
    refine epsilon_eq hπ hcard hq hT ⟨B, L, _, _, _, _, _, _, G, g, φ, a • γ₁ + δ₁, a • γ₂ + δ₂, hG,
      map_smul_add hG h1 h4 a, map_smul_add hG h2 h5 a, fun i ↦ ?_⟩
    rw [subst_smul_add hG.2.2.2.1, subst_smul_add hG.2.2.2.1, h3, h6]
    refine PowerSeries.ext fun n ↦ ?_
    simp only [logTransform, map_add, map_smul, PowerSeries.coeff_mk, smul_eq_mul]
    ring
  have h0 : T 0 = 0 := by
    have h := key 1 0 0
    rw [smul_zero, add_zero, one_smul] at h
    exact left_eq_add.1 h
  refine ⟨fun γ δ ↦ ?_, fun a γ ↦ ?_⟩
  · have h := key 1 γ δ
    rwa [one_smul, one_smul] at h
  · have h := key a γ 0
    rwa [add_zero, h0, add_zero] at h

omit hT hM

/-- The Frobenius operator carries the universal curve to one over `A[S; C]`. -/
theorem isIntegralTransform_frobenius : IsIntegralTransform K π hq m (fun _ ↦ π) (q * ·) :=
  ⟨mul_zero q, fun i ↦ by
    rw [← frobeniusOfLog_eq]
    exact exists_map_eq_frobeniusOfLog K hπ hcard hq m i⟩

/-- The `q`-typification carries the universal curve to one over `A[S; C]`. -/
theorem isIntegralTransform_qTypification :
    IsIntegralTransform K π hq m (fun n ↦ if q ^ Nat.log q n = n then 1 else 0) id :=
  ⟨rfl, fun i ↦ by
    simp only [apply_ite (algebraMap A (MvPolynomial (SCIdx m) K)), map_one, map_zero]
    rw [← typificationOfLog_eq]
    exact exists_map_eq_typificationOfLog K hπ hcard hq m i⟩

include hM

/-- The two definitions of the Frobenius operator `f_π` agree. -/
theorem toFun_frobenius_eq (γ : M.toInfiniteDimFormalAModule.Curve R) :
    (M.toInfiniteDimFormalAModule.frobenius K π q γ).toFun =
      (M.frobenius K π hq ⟨γ.toFun, γ.constantCoeff_toFun⟩).toFun := by
  have hT := isIntegralTransform_frobenius (K := K) (m := m) hπ hcard hq
  have h := toFun_of_isLogTransform hπ hcard hq hT
    (Classical.epsilon_spec (exists_isLogTransform hπ hcard hq hT hM γ))
  simp only [← frobeniusOfLog_eq] at h
  exact h.symm

/-- The two definitions of the `q`-typification `e^q` agree. -/
theorem toFun_qTypification_eq (γ : M.toInfiniteDimFormalAModule.Curve R) :
    (M.toInfiniteDimFormalAModule.qTypification K q γ).toFun =
      (M.qTypification K π hq ⟨γ.toFun, γ.constantCoeff_toFun⟩).toFun := by
  have hT := isIntegralTransform_qTypification (K := K) (m := m) hπ hcard hq
  have h := toFun_of_isLogTransform hπ hcard hq hT
    (Classical.epsilon_spec (exists_isLogTransform hπ hcard hq hT hM γ))
  simp only [apply_ite (algebraMap A (MvPolynomial (SCIdx m) K)), map_one, map_zero,
    ← typificationOfLog_eq] at h
  exact h.symm

include hq in
/-- The `q`-typification is idempotent. -/
theorem qTypification_qTypification (γ : M.toInfiniteDimFormalAModule.Curve R) :
    M.toInfiniteDimFormalAModule.qTypification K q
      (M.toInfiniteDimFormalAModule.qTypification K q γ) =
        M.toInfiniteDimFormalAModule.qTypification K q γ := by
  have hT := isIntegralTransform_qTypification (K := K) (m := m) hπ hcard hq
  obtain ⟨B, L, _, _, _, _, _, _, G, g, φ, hG, hφ⟩ := hM
  obtain ⟨γ₁, γ₂, γ₃, h1, h2, h3⟩ := exists_lift_logTransform hπ hcard hq hT hG hφ γ
  have e1 : M.toInfiniteDimFormalAModule.qTypification K q γ = γ₃ :=
    epsilon_eq hπ hcard hq hT ⟨B, L, _, _, _, _, _, _, G, g, φ, γ₁, γ₂, hG, h1, h2, h3⟩
  rw [e1]
  refine epsilon_eq hπ hcard hq hT
    ⟨B, L, _, _, _, _, _, _, G, g, φ, γ₂, γ₂, hG, h2, h2, fun i ↦ PowerSeries.ext fun n ↦ ?_⟩
  rw [h3, PowerSeries.coeff_mk, logTransform, id, PowerSeries.coeff_mk]
  dsimp only
  split_ifs
  · rw [map_one, one_mul, one_mul]
  · rw [map_zero, zero_mul, zero_mul]

/-- The two definitions of the `q`-typical curves agree. -/
theorem mem_qTypicalCurves_iff (γ : M.toInfiniteDimFormalAModule.Curve R) :
    γ ∈ M.toInfiniteDimFormalAModule.qTypicalCurves K R q ↔
      (⟨γ.toFun, γ.constantCoeff_toFun⟩ : M.law.Curve) ∈ M.qTypicalCurves K π hq := by
  let T := IsLinearMap.mk' _ (isLinearMap_epsilon hπ hcard hq
    (isIntegralTransform_qTypification (K := K) (m := m) hπ hcard hq) hM)
  have hT (γ) : T γ = M.toInfiniteDimFormalAModule.qTypification K q γ := rfl
  have h : M.toInfiniteDimFormalAModule.qTypicalCurves K R q = LinearMap.range T :=
    Submodule.span_eq (LinearMap.range T)
  have h' : γ ∈ LinearMap.range T ↔ M.toInfiniteDimFormalAModule.qTypification K q γ = γ := by
    refine ⟨?_, fun h ↦ ⟨γ, h⟩⟩
    rintro ⟨δ, rfl⟩
    exact qTypification_qTypification hπ hcard hq hM δ
  rw [h, h', InfiniteDimFormalAModule.Curve.ext_iff, toFun_qTypification_eq hπ hcard hq hM]
  exact ⟨fun h ↦ MvFormalGroup.Curve.ext h, fun h ↦ congrArg MvFormalGroup.Curve.toFun h⟩

end Operators

end ComplementaryLemmas.FunctionalEquation
