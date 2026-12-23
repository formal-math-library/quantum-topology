import Canon.Lemmas.ComplementaryLemmas.CotangentVector.Value

/-!
# Cotangent vectors in coordinates

Let `aᵢ` be functions on an affine scheme `Y` over `k` whose differentials generate all
differentials, for example generators of the algebra of functions. Every cotangent vector is of the
form `∑ cᵢ daᵢ(y)`, and the closed sets of cotangent vectors are those given by polynomials in the
`cᵢ` whose coefficients are functions of `y`.

## Main results

* `ComplementaryLemmas.CotangentVector.exists_eq_sum_differentialAt`: cotangent vectors in coordinates.
* `ComplementaryLemmas.CotangentVector.isClosed_iff_exists_polynomials`: the closed sets of cotangent
  vectors in coordinates.
* `ComplementaryLemmas.CotangentVector.span_D_eq_top`: the differentials of generators generate all
  differentials.
-/

universe u

open CategoryTheory IsLocalRing AlgebraicGeometry MonoidalCategory

noncomputable section

namespace ComplementaryLemmas.CotangentVector

variable {k : Type u} [Field k] {X Y : Over (Spec (.of k))}

attribute [local instance] stalkAlgebra sectionAlgebra

/-- The differentials of generators of an algebra generate the module of differentials. -/
theorem span_D_eq_top {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] {ι : Type*}
    {a : ι → A} (ha : Algebra.adjoin k (Set.range a) = ⊤) :
    Submodule.span A (Set.range fun i => KaehlerDifferential.D k A (a i)) = ⊤ := by
  rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨b, rfl⟩
  induction (ha ▸ Algebra.mem_top : b ∈ Algebra.adjoin k (Set.range a)) using
    Algebra.adjoin_induction with
  | mem b hb =>
    obtain ⟨i, rfl⟩ := hb
    exact Submodule.subset_span ⟨i, rfl⟩
  | algebraMap c => simp
  | add b c _ _ hb hc => exact map_add (KaehlerDifferential.D k A) b c ▸ add_mem hb hc
  | mul b c _ _ hb hc =>
    rw [SetLike.mem_coe, Derivation.leibniz]
    exact add_mem (Submodule.smul_mem _ _ hc) (Submodule.smul_mem _ _ hb)

/-- The local rings of a scheme over `k` are algebras over the sections near the point. -/
theorem isScalarTower_stalk {V : Y.left.Opens} {y : Y.left} (hy : y ∈ V) :
    letI := (Y.left.presheaf.germ V y hy).hom.toAlgebra
    IsScalarTower k Γ(Y.left, V) (Y.left.presheaf.stalk y) := by
  let := (Y.left.presheaf.germ V y hy).hom.toAlgebra
  have h : (Scheme.ΓSpecIso (.of k)).inv ≫ Y.hom.appTop ≫ Y.left.presheaf.germ ⊤ y trivial =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ Y.hom.appLE ⊤ V le_top) ≫ Y.left.presheaf.germ V y hy := by
    have e : Y.hom.appLE ⊤ V le_top = Y.hom.appTop ≫ Y.left.presheaf.map (homOfLE le_top).op :=
      rfl
    rw [e, Category.assoc, Category.assoc]
    exact congrArg _ (congrArg _ (Y.left.presheaf.germ_res _ _ _).symm)
  exact .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom h)

/-- The value at a rational point of a differential that is defined near it. -/
def differentialValue {V : Y.left.Opens} (y : RationalPoint Y) (hy : y.image ∈ V) :
    Ω[Γ(Y.left, V)⁄k] →ₗ[k] CotangentSpace y :=
  letI := (Y.left.presheaf.germ V y.image hy).hom.toAlgebra
  haveI := isScalarTower_stalk hy
  letI L : Ω[Γ(Y.left, V)⁄k] →ₗ[k] DifferentialFiber k (Y.left.presheaf.stalk y.image) :=
    (Submodule.mkQ _).restrictScalars k ∘ₗ
      (KaehlerDifferential.map k k Γ(Y.left, V) (Y.left.presheaf.stalk y.image)).restrictScalars k
  L

section Value

variable {V : Y.left.Opens} (y : RationalPoint Y) (hy : y.image ∈ V)

/-- The value of `db` at `y` is the differential of `b` at `y`. -/
theorem differentialValue_D (b : Γ(Y.left, V)) :
    differentialValue y hy (KaehlerDifferential.D k _ b) = differentialAt b y hy :=
  letI := (Y.left.presheaf.germ V y.image hy).hom.toAlgebra
  haveI := isScalarTower_stalk hy
  congrArg Submodule.Quotient.mk (KaehlerDifferential.map_D k k _ _ b)

/-- The value of `f ω` at `y` is `f(y) ω(y)`. -/
theorem differentialValue_smul (f : Γ(Y.left, V)) (m : Ω[Γ(Y.left, V)⁄k]) :
    differentialValue y hy (f • m) =
      y.germValue (Y.left.presheaf.germ V _ hy f) • differentialValue y hy m :=
  letI := (Y.left.presheaf.germ V y.image hy).hom.toAlgebra
  haveI := isScalarTower_stalk hy
  (congrArg Submodule.Quotient.mk (map_smul (KaehlerDifferential.map k k Γ(Y.left, V)
    (Y.left.presheaf.stalk y.image)) f m)).trans (y.mk_smul _ _)

/-- A differential on a formally smooth affine open set vanishes at `y` exactly if all linear forms
do. -/
theorem differentialValue_eq_zero_iff (hV : IsAffineOpen V) [Algebra.FormallySmooth k Γ(Y.left, V)]
    (m : Ω[Γ(Y.left, V)⁄k]) : differentialValue y hy m = 0 ↔
      ∀ φ : Ω[Γ(Y.left, V)⁄k] →ₗ[Γ(Y.left, V)] Γ(Y.left, V),
        y.germValue (Y.left.presheaf.germ V _ hy (φ m)) = 0 := by
  let := (Y.left.presheaf.germ V y.image hy).hom.toAlgebra
  have := isScalarTower_stalk hy
  have : IsLocalization.AtPrime (Y.left.presheaf.stalk y.image)
      (hV.primeIdealOf ⟨y.image, hy⟩).asIdeal := hV.isLocalization_stalk ⟨y.image, hy⟩
  refine (DifferentialFiber.mk_map_eq_zero_iff
    (hV.primeIdealOf ⟨y.image, hy⟩).asIdeal.primeCompl m).trans (forall_congr' fun φ => ?_)
  rw [mem_maximalIdeal, mem_nonunits_iff, ← y.germValue_ne_zero_iff, not_not]
  rfl

/-- The differential at `y` of a function `b` is a combination of those of functions `aᵢ` with the
same coefficients as its differential over a neighbourhood of `y`. -/
theorem differentialAt_eq_sum {ι : Type*} [Fintype ι] {b : Γ(Y.left, V)} {a e : ι → Γ(Y.left, V)}
    (h : KaehlerDifferential.D k _ b = ∑ i, e i • KaehlerDifferential.D k _ (a i)) :
    differentialAt b y hy =
      ∑ i, y.germValue (Y.left.presheaf.germ V _ hy (e i)) • differentialAt (a i) y hy := by
  simp only [← differentialValue_D, h, map_sum, differentialValue_smul]

end Value

/-- A restriction of a function has the same differentials. -/
theorem differentialAt_res {U V : Y.left.Opens} (hV : V ≤ U) (b : Γ(Y.left, U))
    (y : RationalPoint Y) (hy : y.image ∈ V) :
    differentialAt (Y.left.presheaf.map (homOfLE hV).op b) y hy = differentialAt b y (hV hy) :=
  congrArg (fun c => Submodule.Quotient.mk (KaehlerDifferential.D k _ c))
    (Y.left.presheaf.germ_res_apply (homOfLE hV) y.image hy b)

/-- If the differentials of the functions `aᵢ` on an affine open set generate all differentials,
every cotangent vector at a point of this set is a combination of them. -/
theorem exists_eq_sum_differentialAt_of_isAffineOpen {n : ℕ} {V : Y.left.Opens}
    (hV : IsAffineOpen V) {a : Fin n → Γ(Y.left, V)}
    (ha : Submodule.span Γ(Y.left, V) (Set.range fun i => KaehlerDifferential.D k _ (a i)) = ⊤)
    (y : RationalPoint Y) (hy : y.image ∈ V) (ξ : CotangentSpace y) :
    ∃ c : Fin n → k, ξ = ∑ i, c i • differentialAt (a i) y hy := by
  let := (Y.left.presheaf.germ V y.image hy).hom.toAlgebra
  have := isScalarTower_stalk hy
  have : IsLocalization.AtPrime (Y.left.presheaf.stalk y.image)
      (hV.primeIdealOf ⟨y.image, hy⟩).asIdeal := hV.isLocalization_stalk ⟨y.image, hy⟩
  have h1 := span_eq_top_of_isLocalizedModule (Y.left.presheaf.stalk y.image)
    (hV.primeIdealOf ⟨y.image, hy⟩).asIdeal.primeCompl
    (KaehlerDifferential.map k k Γ(Y.left, V) (Y.left.presheaf.stalk y.image)) ha
  rw [← Set.range_comp] at h1
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
  obtain ⟨e, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
    (h1 ▸ Submodule.mem_top : m ∈ _)
  refine ⟨fun i => y.germValue (e i), ?_⟩
  refine (map_sum (Submodule.mkQ _) _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  refine (y.mk_smul (e i) _).trans (congrArg _ (congrArg Submodule.Quotient.mk ?_))
  exact KaehlerDifferential.map_D k k _ _ _

section Affine

variable [IsAffine Y.left] {n : ℕ} {a : Fin n → Γ(Y.left, ⊤)}

/-- If the differentials of the functions `aᵢ` on an affine scheme generate all differentials, every
cotangent vector is a combination of them. -/
theorem exists_eq_sum_differentialAt
    (ha : Submodule.span Γ(Y.left, ⊤) (Set.range fun i => KaehlerDifferential.D k _ (a i)) = ⊤)
    (y : RationalPoint Y) (ξ : CotangentSpace y) :
    ∃ c : Fin n → k, ξ = ∑ i, c i • differentialAt (a i) y trivial :=
  exists_eq_sum_differentialAt_of_isAffineOpen (isAffineOpen_top _) ha y trivial ξ

/-- On a principal open subset the differentials are generated by the restrictions of generators. -/
theorem exists_D_eq_sum
    (ha : Submodule.span Γ(Y.left, ⊤) (Set.range fun i => KaehlerDifferential.D k _ (a i)) = ⊤)
    (h : Γ(Y.left, ⊤)) (b : Γ(Y.left, Y.left.basicOpen h)) :
    ∃ e : Fin n → Γ(Y.left, Y.left.basicOpen h), KaehlerDifferential.D k _ b =
      ∑ i, e i • KaehlerDifferential.D k _
        (Y.left.presheaf.map (homOfLE le_top : Y.left.basicOpen h ⟶ ⊤).op (a i)) := by
  let := (Y.left.presheaf.map (homOfLE le_top : Y.left.basicOpen h ⟶ ⊤).op).hom.toAlgebra
  have : IsLocalization.Away h Γ(Y.left, Y.left.basicOpen h) :=
    isLocalization_away_of_isAffine h
  have : IsScalarTower k Γ(Y.left, ⊤) Γ(Y.left, Y.left.basicOpen h) := by
    have e : (Scheme.ΓSpecIso (.of k)).inv ≫ Y.hom.appLE ⊤ (Y.left.basicOpen h) le_top =
        ((Scheme.ΓSpecIso (.of k)).inv ≫ Y.hom.appLE ⊤ ⊤ le_top) ≫
          Y.left.presheaf.map (homOfLE le_top).op :=
      congrArg _ (Scheme.Hom.appLE_map _ _ _).symm
    exact .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom e)
  have h1 := span_eq_top_of_isLocalizedModule Γ(Y.left, Y.left.basicOpen h) (.powers h)
    (KaehlerDifferential.map k k Γ(Y.left, ⊤) Γ(Y.left, Y.left.basicOpen h)) ha
  rw [← Set.range_comp] at h1
  obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
    (h1 ▸ Submodule.mem_top : KaehlerDifferential.D k _ b ∈ _)
  refine ⟨e, he.symm.trans (Finset.sum_congr rfl fun i _ => congrArg _ ?_)⟩
  exact KaehlerDifferential.map_D k k _ _ _

/-- A family of cotangent vectors is given near every point by the differentials of generators and
functions of the parameters. -/
theorem exists_eval_eq
    (ha : Submodule.span Γ(Y.left, ⊤) (Set.range fun i => KaehlerDifferential.D k _ (a i)) = ⊤)
    {g : X ⟶ Y} (ω : CovectorFamily g) {h : Γ(Y.left, ⊤)} (hω : Y.left.basicOpen h ≤ ω.domain) :
    ∃ r : Fin n → Γ(X.left, g.left ⁻¹ᵁ Y.left.basicOpen h), ∀ (x : RationalPoint X)
      (hx : g.left x.image ∈ Y.left.basicOpen h), ω.eval x =
        ∑ i, x.germValue (X.left.presheaf.germ (g.left ⁻¹ᵁ Y.left.basicOpen h) _ hx (r i)) •
          differentialAt (a i) (x ≫ g) trivial := by
  choose e he using fun j => exists_D_eq_sum ha h
    (Y.left.presheaf.map (homOfLE hω).op (ω.function j))
  refine ⟨fun i => ∑ j, X.left.presheaf.map (homOfLE le_top).op (ω.coefficient j) *
    g.left.app (Y.left.basicOpen h) (e j i), fun x hx => ?_⟩
  have h1 (j : Fin ω.length) : differentialAt (ω.function j) (x ≫ g) (ω.mem_domain x.image) =
      ∑ i, x.germValue (X.left.presheaf.germ (g.left ⁻¹ᵁ Y.left.basicOpen h) _ hx
        (g.left.app (Y.left.basicOpen h) (e j i))) • differentialAt (a i) (x ≫ g) trivial := by
    refine (differentialAt_res hω (ω.function j) (x ≫ g) hx).symm.trans
      ((differentialAt_eq_sum (x ≫ g) hx (he j)).trans (Finset.sum_congr rfl fun i _ => ?_))
    refine congrArg₂ (· • ·) ?_ (differentialAt_res le_top (a i) (x ≫ g) hx)
    exact (RationalPoint.germValue_comp g x _).trans (congrArg x.germValue
      (Scheme.Hom.germ_stalkMap_apply g.left _ x.image hx _))
  have h2 (j : Fin ω.length) : x.germValue (X.left.presheaf.germ
      (g.left ⁻¹ᵁ Y.left.basicOpen h) _ hx (X.left.presheaf.map (homOfLE le_top).op
        (ω.coefficient j))) = x.value (ω.coefficient j) :=
    (congrArg x.germValue (X.left.presheaf.germ_res_apply (homOfLE le_top) x.image hx _)).trans
      (x.germValue_germ _)
  rw [CovectorFamily.eval]
  simp only [h1, map_sum, map_mul, h2, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

variable (Y n) in
/-- The product of an affine scheme with the affine space of dimension `n`. -/
def affineSpaceOver : Over (Spec (.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (MvPolynomial.C (σ := Fin n) (R := Γ(Y.left, ⊤)))) ≫
    Y.left.isoSpec.inv ≫ Y.hom)

variable (Y n) in
/-- The projection of the product with affine space. -/
def affineSpaceOverFst : affineSpaceOver Y n ⟶ Y :=
  Over.homMk (Spec.map (CommRingCat.ofHom (MvPolynomial.C (σ := Fin n) (R := Γ(Y.left, ⊤)))) ≫
    Y.left.isoSpec.inv)

/-- A rational point of an affine scheme is given by the evaluation of functions. -/
theorem map_valueHom_comp (y : RationalPoint Y) :
    Spec.map (CommRingCat.ofHom y.valueHom) ≫ Y.left.isoSpec.inv = y.left := by
  let s : Spec (.of k) ⟶ Y.left := y.left
  change Spec.map (s.appTop ≫ (Scheme.ΓSpecIso (.of k)).hom) ≫ _ = _
  rw [Spec.map_comp, Category.assoc, Scheme.isoSpec_inv_naturality, ← Scheme.isoSpec_Spec_hom,
    Iso.hom_inv_id_assoc]

/-- The point `(y, c)` of the product lies over `y`. -/
theorem map_eval₂Hom_comp (y : RationalPoint Y) (c : Fin n → k) :
    Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom y.valueHom c)) ≫
      (affineSpaceOverFst Y n).left = y.left := by
  have h : CommRingCat.ofHom (MvPolynomial.C (σ := Fin n) (R := Γ(Y.left, ⊤))) ≫
      CommRingCat.ofHom (MvPolynomial.eval₂Hom y.valueHom c) = CommRingCat.ofHom y.valueHom := by
    ext f
    exact MvPolynomial.eval₂_C _ _ f
  refine Eq.trans ?_ (map_valueHom_comp y)
  rw [← h, Spec.map_comp, Category.assoc]
  rfl

/-- The rational points of the product with affine space. -/
def affineSpaceOverPoint (y : RationalPoint Y) (c : Fin n → k) :
    RationalPoint (affineSpaceOver Y n) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom y.valueHom c))) (by
    have h := congrArg (· ≫ Y.hom) (map_eval₂Hom_comp y c)
    exact (Category.assoc _ _ _).symm.trans (h.trans (Over.w y)))

/-- The point `(y, c)` of the product lies over `y`. -/
theorem affineSpaceOverPoint_comp (y : RationalPoint Y) (c : Fin n → k) :
    affineSpaceOverPoint y c ≫ affineSpaceOverFst Y n = y :=
  Over.OverMorphism.ext (map_eval₂Hom_comp y c)

/-- The family `∑ cᵢ daᵢ` of cotangent vectors, whose parameters are the points of `Y` and the
coefficients. -/
def universalFamily (a : Fin n → Γ(Y.left, ⊤)) : CovectorFamily (affineSpaceOverFst Y n) where
  domain := ⊤
  mem_domain _ := trivial
  length := n
  function := a
  coefficient i := (Scheme.ΓSpecIso _).inv (MvPolynomial.X (R := Γ(Y.left, ⊤)) i)

/-- The coefficients of the family at the parameter `(y, c)` are the `cᵢ`. -/
theorem value_coefficient (a : Fin n → Γ(Y.left, ⊤)) (y : RationalPoint Y) (c : Fin n → k)
    (i : Fin n) : (affineSpaceOverPoint y c).value ((universalFamily a).coefficient i) = c i := by
  let φ := CommRingCat.ofHom (MvPolynomial.eval₂Hom y.valueHom c)
  refine (congrArg (fun f => f.hom ((Scheme.ΓSpecIso _).inv
    (MvPolynomial.X (R := Γ(Y.left, ⊤)) i))) (Scheme.ΓSpecIso_naturality φ)).trans ?_
  refine (congrArg φ (congrArg (fun f => f.hom (MvPolynomial.X (R := Γ(Y.left, ⊤)) i))
    (Scheme.ΓSpecIso _).inv_hom_id)).trans ?_
  exact MvPolynomial.eval₂_X _ _ i

/-- The member of the family at the parameter `(y, c)` is `∑ cᵢ daᵢ(y)`. -/
theorem mk_eval_universalFamily (a : Fin n → Γ(Y.left, ⊤)) (y : RationalPoint Y) (c : Fin n → k) :
    mk _ ((universalFamily a).eval (affineSpaceOverPoint y c)) =
      ⟨y, ∑ i, c i • differentialAt (a i) y trivial⟩ := by
  have h (z : RationalPoint Y) (hz : z = y) :
      mk z (∑ i, c i • differentialAt (a i) z trivial) =
        ⟨y, ∑ i, c i • differentialAt (a i) y trivial⟩ := by
    subst hz
    rfl
  refine Eq.trans (congrArg (mk _) (Finset.sum_congr rfl fun i _ => ?_))
    (h _ (affineSpaceOverPoint_comp y c))
  exact congrArg (· • _) (value_coefficient a y c i)

/-- Let the differentials of the functions `aᵢ` on the affine scheme `Y` generate all differentials.
A set of cotangent vectors is closed exactly if the condition that it contains `∑ cᵢ daᵢ(y)` is
given by polynomials in the `cᵢ` whose coefficients are functions of `y`. -/
theorem isClosed_iff_exists_polynomials
    (ha : Submodule.span Γ(Y.left, ⊤) (Set.range fun i => KaehlerDifferential.D k _ (a i)) = ⊤)
    {N : Set (CotangentVector Y)} : IsClosed N ↔
      ∃ S : Set (MvPolynomial (Fin n) Γ(Y.left, ⊤)), ∀ (y : RationalPoint Y) (c : Fin n → k),
        ⟨y, ∑ i, c i • differentialAt (a i) y trivial⟩ ∈ N ↔
          ∀ f ∈ S, f.eval₂ y.valueHom c = 0 := by
  constructor
  · intro hN
    obtain ⟨Z, hZ, hZN⟩ := isClosed_induced_iff.1
      (isClosed_iff.1 hN _ _ (universalFamily a))
    obtain ⟨S, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus Z).1 hZ
    refine ⟨S, fun y c => ?_⟩
    rw [← mk_eval_universalFamily]
    refine (Set.ext_iff.1 hZN (affineSpaceOverPoint y c)).symm.trans (forall₂_congr fun f _ => ?_)
    change MvPolynomial.eval₂Hom y.valueHom c f ∈ maximalIdeal k ↔ _
    rw [IsLocalRing.maximalIdeal_eq_bot]
    rfl
  · rintro ⟨S, hS⟩
    refine isClosed_iff.2 fun X g ω => ?_
    let := RationalPoint.zariskiTopology X
    refine isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun x₀ hx₀ => ?_)
    obtain ⟨_, ⟨_, ⟨h, rfl⟩, rfl⟩, hx, hω⟩ := (isBasis_basicOpen Y.left).exists_subset_of_mem_open
      (ω.mem_domain x₀.image) ω.domain.isOpen
    obtain ⟨r, hr⟩ := exists_eval_eq ha ω hω
    let F (f : MvPolynomial (Fin n) Γ(Y.left, ⊤)) : Γ(X.left, g.left ⁻¹ᵁ Y.left.basicOpen h) :=
      f.eval₂ (Y.left.presheaf.map (homOfLE le_top).op ≫ g.left.app (Y.left.basicOpen h)).hom r
    have hF (x : RationalPoint X) (hx : g.left x.image ∈ Y.left.basicOpen h) :
        mk _ (ω.eval x) ∈ N ↔ ∀ f ∈ S, x.image ∉ X.left.basicOpen (F f) := by
      rw [hr x hx, hS]
      refine forall₂_congr fun f _ => ?_
      rw [Scheme.mem_basicOpen _ _ x.image hx, ← x.germValue_ne_zero_iff, not_not]
      let ev : Γ(X.left, g.left ⁻¹ᵁ Y.left.basicOpen h) →+* k :=
        x.germValue.comp (X.left.presheaf.germ _ x.image hx).hom
      have hev : ev.comp (Y.left.presheaf.map (homOfLE le_top).op ≫
          g.left.app (Y.left.basicOpen h)).hom = RationalPoint.valueHom (x ≫ g) := by
        ext t
        refine (congrArg x.germValue
          (Scheme.Hom.germ_stalkMap_apply g.left _ x.image hx _)).symm.trans ?_
        refine (RationalPoint.germValue_comp g x _).symm.trans ?_
        refine (congrArg (RationalPoint.germValue (x ≫ g))
          (Y.left.presheaf.germ_res_apply (homOfLE le_top) _ hx t)).trans ?_
        exact RationalPoint.germValue_germ (x ≫ g) t
      refine Eq.congr_left ?_
      rw [← hev]
      exact (MvPolynomial.hom_eval₂ f _ ev r).symm
    have hx₁ : ¬ ∀ f ∈ S, x₀.image ∉ X.left.basicOpen (F f) := fun h => hx₀ ((hF x₀ hx).2 h)
    push Not at hx₁
    obtain ⟨f, hf, hf₀⟩ := hx₁
    refine ⟨RationalPoint.image ⁻¹' X.left.basicOpen (F f), fun x hxf hxN => ?_,
      (X.left.basicOpen (F f)).isOpen.preimage continuous_induced_dom, hf₀⟩
    exact (hF x (X.left.basicOpen_le (F f) hxf)).1 hxN f hf hxf

end Affine

end ComplementaryLemmas.CotangentVector
