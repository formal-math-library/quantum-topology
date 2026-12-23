import Canon.AlgebraicGeometry.Perverse.SingularSupport.AllSheaves
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Topology.Algebra.Polynomial

universe w v u u'

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry ZeroObject

namespace SingularSupportAllSheavesSanity

/-- Characterisation: a global regular function `f ∈ Γ(Y, ⊤)` is continuous on `Y(ℂ)` (fails
for the Zariski topology). Catalogue: rt-def-category-all-sheaves-e-vector-spaces. -/
theorem continuous_eval_top {Y : Scheme.{0}} {p : Y ⟶ Spec (.of ℂ)} (f : Γ(Y, ⊤)) :
    Continuous fun x : Scheme.ComplexPoints (R := ℂ) Y p => x.eval f (by simp) := by
  refine continuous_def.2 fun W hW => isOpen_generateFrom_of_mem ⟨⊤, f, W, hW, ?_⟩
  ext x
  exact ⟨fun hx => ⟨_, hx⟩, fun ⟨_, hx⟩ => hx⟩

/-- Characterisation: a Zariski open `U ⊆ Y` gives an open `U(ℂ) ⊆ Y(ℂ)`.
Catalogue: rt-def-category-all-sheaves-e-vector-spaces. -/
theorem isOpen_complexPoints_of_opens {Y : Scheme.{0}} {p : Y ⟶ Spec (.of ℂ)} (U : Y.Opens) :
    IsOpen {x : Scheme.ComplexPoints (R := ℂ) Y p | ⊤ ≤ x.1 ⁻¹ᵁ U} :=
  isOpen_generateFrom_of_mem ⟨U, 0, Set.univ, isOpen_univ, by ext x; simp⟩

/-- Agreement: `Shv^all(Y)` is `Shv^all` of the library's `Y(ℂ)` (`Scheme.ComplexPoints`, the
carrier of the library's constructible complexes) with its analytic topology, not a homeomorphic
copy. Fails if `Y(ℂ)` carries another topology (the discrete one).
Catalogue: rt-def-category-all-sheaves-e-vector-spaces. -/
theorem scheme_allSheaves_eq (e : Type) [Field e] (Y : Scheme.{0}) (p : Y ⟶ Spec (.of ℂ))
    [HasDerivedCategory.{w}
      (TopCat.Sheaf (ModuleCat.{0} e) (TopCat.of (Scheme.ComplexPoints (R := ℂ) Y p)))] :
    Y.AllSheaves e p = TopCat.AllSheaves.{w} e (TopCat.of (Scheme.ComplexPoints (R := ℂ) Y p)) :=
  rfl

/-- Degenerate case: the cohomology sheaves `H^n(K)` of `K ∈ Shv^all(X)` have zero sections over
`∅` (they are sheaves, not presheaves). Catalogue: rt-def-category-all-sheaves-e-vector-spaces. -/
theorem isZero_homology_sections_bot (e : Type u) [Field e] (X : TopCat.{u})
    [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} e) X)] (K : TopCat.AllSheaves.{w} e X)
    (n : ℤ) : IsZero (((DerivedCategory.homologyFunctor _ n).obj K).obj.obj (op ⊥)) :=
  (TopCat.Sheaf.isTerminalOfEmpty _).isZero

section AffineLine

open Polynomial

/-- `𝔸¹ = Spec ℂ[X]`. -/
noncomputable abbrev affineLine : Scheme.{0} := Spec (.of ℂ[X])

/-- The structure map `𝔸¹ → Spec ℂ`. -/
noncomputable abbrev affineLineMap : affineLine ⟶ Spec (.of ℂ) := Spec.map (CommRingCat.ofHom C)

/-- The point `c ∈ 𝔸¹(ℂ)`, `X ↦ c`. -/
noncomputable def affinePt (c : ℂ) : Scheme.ComplexPoints (R := ℂ) affineLine affineLineMap :=
  ⟨Spec.map (CommRingCat.ofHom (evalRingHom c)), by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have : (evalRingHom c).comp C = algebraMap ℂ ℂ := RingHom.ext fun a => eval_C
    rw [this]⟩

/-- `x^*r = φ(r)` for `x = Spec.map φ` and `r ∈ R`. -/
theorem eval_spec_map {R : CommRingCat.{0}} {p : Spec R ⟶ Spec (.of ℂ)} (φ : R ⟶ .of ℂ)
    (h0 : Spec.map φ ≫ p = Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ))) (U : (Spec R).Opens)
    (h : ⊤ ≤ (Spec.map φ) ⁻¹ᵁ U) (r : R) :
    Scheme.ComplexPoints.eval (R := ℂ) (algebraMap R Γ(Spec R, U) r) ⟨Spec.map φ, h0⟩ h =
      φ r := by
  have key : (Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.map (homOfLE le_top).op ≫
      (Spec.map φ).appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of ℂ)).hom = φ := by
    rw [Scheme.Hom.map_appLE_assoc]
    have e1 : (Spec.map φ).appLE ⊤ ⊤ (le_top.trans h |>.trans le_top) = (Spec.map φ).appTop :=
      (Spec.map φ).appLE_eq_app
    rw [e1, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  rw [IsAffineOpen.algebraMap_Spec_obj]
  exact congrArg (fun f : R ⟶ .of ℂ => f r) key

/-- Evaluation commutes with restriction. -/
theorem eval_restrict {Y : Scheme.{0}} {p : Y ⟶ Spec (.of ℂ)}
    (x : Scheme.ComplexPoints (R := ℂ) Y p) {U V : Y.Opens} (hVU : V ≤ U) (h : ⊤ ≤ x.1 ⁻¹ᵁ U)
    (hV : ⊤ ≤ x.1 ⁻¹ᵁ V) (f : Γ(Y, U)) :
    x.eval (Y.presheaf.map (homOfLE hVU).op f) hV = x.eval f h := by
  simp only [Scheme.ComplexPoints.eval]
  rw [← CategoryTheory.comp_apply, ← Category.assoc, Scheme.Hom.map_appLE]

/-- Evaluation is multiplicative. -/
theorem eval_mul {Y : Scheme.{0}} {p : Y ⟶ Spec (.of ℂ)} (x : Scheme.ComplexPoints (R := ℂ) Y p)
    {U : Y.Opens} (h : ⊤ ≤ x.1 ⁻¹ᵁ U) (f g : Γ(Y, U)) :
    x.eval (f * g) h = x.eval f h * x.eval g h :=
  map_mul _ f g

/-- Evaluation commutes with powers. -/
theorem eval_pow {Y : Scheme.{0}} {p : Y ⟶ Spec (.of ℂ)} (x : Scheme.ComplexPoints (R := ℂ) Y p)
    {U : Y.Opens} (h : ⊤ ≤ x.1 ⁻¹ᵁ U) (f : Γ(Y, U)) (n : ℕ) :
    x.eval (f ^ n) h = x.eval f h ^ n :=
  map_pow _ f n

/-- The prime `(X - c) ⊆ ℂ[X]`, the image of `Spec ℂ` under `c`. -/
noncomputable def affinePtPrime (c : ℂ) : PrimeSpectrum ℂ[X] :=
  ⟨RingHom.ker (evalRingHom c), RingHom.ker_isPrime _⟩

/-- `c ∈ U(ℂ)` iff `(X - c) ∈ U`. -/
theorem affinePt_le_iff (c : ℂ) (U : affineLine.Opens) :
    ⊤ ≤ (affinePt c).1 ⁻¹ᵁ U ↔ affinePtPrime c ∈ U := by
  have hz : ∀ z : Spec (.of ℂ), (affinePt c).1.base z = affinePtPrime c := fun z => by
    have : z.asIdeal = ⊥ := @Ideal.eq_bot_of_prime _ _ _ z.isPrime
    refine PrimeSpectrum.ext ?_
    change Ideal.comap (evalRingHom c) z.asIdeal = RingHom.ker (evalRingHom c)
    rw [this, ← RingHom.ker_eq_comap_bot]
  refine ⟨fun h => ?_, fun h z _ => by change (affinePt c).1.base z ∈ U; rw [hz z]; exact h⟩
  have z : Spec (.of ℂ) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℂ)
  exact hz z ▸ h (show z ∈ (⊤ : (Spec (.of ℂ)).Opens) from trivial)

/-- `(X - c) ∈ D(g)` iff `g(c) ≠ 0`. -/
theorem affinePtPrime_mem_basicOpen (c : ℂ) (g : ℂ[X]) :
    affinePtPrime c ∈ PrimeSpectrum.basicOpen g ↔ g.eval c ≠ 0 :=
  (PrimeSpectrum.mem_basicOpen _ _).trans (not_congr RingHom.mem_ker)

set_option backward.isDefEq.respectTransparency.types false in
/-- `Γ(Spec R, D(g)) = R[1/g]`. -/
theorem exists_mul_algebraMap_pow_eq {R : CommRingCat.{0}} (g : R)
    (f : Γ(Spec R, PrimeSpectrum.basicOpen g)) :
    ∃ (n : ℕ) (a : R), f * algebraMap R _ g ^ n = algebraMap R _ a :=
  IsLocalization.Away.surj g f

set_option backward.isDefEq.respectTransparency.types false in
/-- `c ↦ (X ↦ c)` is continuous `ℂ → 𝔸¹(ℂ)`. -/
theorem continuous_affinePt : Continuous affinePt := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨U, f, W, hW, rfl⟩
  refine isOpen_iff_forall_mem_open.2 fun c₀ ⟨h₀, hW₀⟩ => ?_
  obtain ⟨_, ⟨g, rfl⟩, hg₀, hgU⟩ :=
    (Opens.isBasis_iff_nbhd.1 PrimeSpectrum.isBasis_basic_opens) ((affinePt_le_iff c₀ U).1 h₀)
  obtain ⟨n, a, ha⟩ :=
    exists_mul_algebraMap_pow_eq g ((Spec (.of ℂ[X])).presheaf.map (homOfLE hgU).op f)
  have hval : ∀ c, ∀ hc : g.eval c ≠ 0, ∀ h : ⊤ ≤ (affinePt c).1 ⁻¹ᵁ U,
      (affinePt c).eval f h = a.eval c / g.eval c ^ n := fun c hc h => by
    have hc' := (affinePt_le_iff c _).2 ((affinePtPrime_mem_basicOpen c g).2 hc)
    rw [← eval_restrict (affinePt c) hgU h hc']
    refine eq_div_of_mul_eq (pow_ne_zero n hc) ?_
    have := congrArg (fun t => (affinePt c).eval t hc') ha
    have e :=
      eval_spec_map (p := affineLineMap) (CommRingCat.ofHom (evalRingHom c)) (affinePt c).2 _ hc'
    rw [eval_mul, eval_pow] at this
    erw [e, e] at this
    exact this
  have hg₀' := (affinePtPrime_mem_basicOpen c₀ g).1 hg₀
  refine ⟨{c | g.eval c ≠ 0} ∩ (fun c => a.eval c / g.eval c ^ n) ⁻¹' W, ?_, ?_, ?_⟩
  · rintro c ⟨hc, hcW⟩
    have h := (affinePt_le_iff c U).2 (hgU ((affinePtPrime_mem_basicOpen c g).2 hc))
    exact ⟨h, (hval c hc h).symm ▸ hcW⟩
  · exact ContinuousOn.isOpen_inter_preimage
      ((Polynomial.continuous a).continuousOn.div ((Polynomial.continuous g).pow n).continuousOn
        fun c hc => pow_ne_zero n hc) (isOpen_ne_fun (Polynomial.continuous g) continuous_const) hW
  · refine ⟨hg₀', ?_⟩
    show a.eval c₀ / g.eval c₀ ^ n ∈ W
    rw [← hval c₀ hg₀' h₀]
    exact hW₀

/-- `x^*r = φ(r)` for `x = Spec.map φ` and a global `r ∈ R`. -/
theorem eval_spec_map_top {R : CommRingCat.{0}} {p : Spec R ⟶ Spec (.of ℂ)} (φ : R ⟶ .of ℂ)
    (h0 : Spec.map φ ≫ p = Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)))
    (h : ⊤ ≤ (Spec.map φ) ⁻¹ᵁ ⊤) (r : R) :
    Scheme.ComplexPoints.eval (R := ℂ) ((Scheme.ΓSpecIso R).inv r) ⟨Spec.map φ, h0⟩ h = φ r := by
  have key : (Scheme.ΓSpecIso R).inv ≫ (Spec.map φ).appLE ⊤ ⊤ h ≫
      (Scheme.ΓSpecIso (.of ℂ)).hom = φ := by
    have e1 : (Spec.map φ).appLE ⊤ ⊤ h = (Spec.map φ).appTop := (Spec.map φ).appLE_eq_app
    rw [e1, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  exact congrArg (fun f : R ⟶ .of ℂ => f r) key

/-- The global coordinate `X ∈ Γ(𝔸¹, ⊤)`. -/
noncomputable abbrev coordX : Γ(affineLine, ⊤) := (Scheme.ΓSpecIso (.of ℂ[X])).inv X

/-- The coordinate of `c ∈ 𝔸¹(ℂ)` is `c`. -/
theorem eval_affinePt_X (c : ℂ) : (affinePt c).eval coordX (by simp) = c :=
  (eval_spec_map_top (p := affineLineMap) (CommRingCat.ofHom (evalRingHom c)) (affinePt c).2 _
    X).trans eval_X

/-- Every point of `𝔸¹(ℂ)` is some `c`. -/
theorem affinePt_surjective : Function.Surjective affinePt := fun x => by
  have h1 := x.2
  rw [← Spec.map_preimage x.1, ← Spec.map_comp] at h1
  have h2 := Spec.map_injective h1
  refine ⟨Spec.preimage x.1 X, Subtype.ext ?_⟩
  change Spec.map _ = _
  conv_rhs => rw [← Spec.map_preimage x.1]
  congr 1
  ext1
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simpa using (congrArg (fun φ : CommRingCat.of ℂ ⟶ CommRingCat.of ℂ => φ a) h2).symm
  · simp

/-- `𝔸¹(ℂ) ≃ₜ ℂ`, `x ↦ x^*X` with inverse `c ↦ (X ↦ c)`. -/
noncomputable def affineLineHomeo :
    Scheme.ComplexPoints (R := ℂ) affineLine affineLineMap ≃ₜ ℂ where
  toFun x := x.eval coordX (by simp)
  invFun := affinePt
  left_inv x := by
    obtain ⟨c, rfl⟩ := affinePt_surjective x
    exact congrArg affinePt (eval_affinePt_X c)
  right_inv := eval_affinePt_X
  continuous_toFun := continuous_eval_top coordX
  continuous_invFun := continuous_affinePt

/-- Characterisation (n = 1): `𝔸¹(ℂ) ≃ₜ ℂ` for the analytic topology (fails for the discrete
topology, and for the Zariski one, `ℂ` being connected and not cofinite).
Catalogue: rt-def-category-all-sheaves-e-vector-spaces. -/
theorem nonempty_homeomorph_affineLine :
    Nonempty (Scheme.ComplexPoints (R := ℂ) affineLine affineLineMap ≃ₜ ℂ) :=
  ⟨affineLineHomeo⟩

/-- Degenerate case: `(Spec ℂ)(ℂ)` over the identity is one point (fails if `Y(ℂ)` were all
morphisms `Spec ℂ ⟶ Y`, complex conjugation giving a second one).
Catalogue: rt-def-category-all-sheaves-e-vector-spaces. -/
theorem nonempty_unique_complexSections_spec :
    Nonempty (Unique (Scheme.ComplexPoints (R := ℂ) (Spec (.of ℂ)) (𝟙 _))) :=
  ⟨{ default := ⟨𝟙 _, (Category.id_comp _).trans (Spec.map_id _).symm⟩
     uniq := fun x => Subtype.ext ((Category.comp_id _).symm.trans (x.2.trans (Spec.map_id _))) }⟩

end AffineLine

/-- Local constancy is invariant under isomorphism. -/
theorem isLocallyConstant_of_iso {e : Type u} [Field e] {X : TopCat.{u}}
    {F G : TopCat.Sheaf (ModuleCat.{u} e) X} (i : F ≅ G) (hF : F.IsLocallyConstant) :
    G.IsLocallyConstant := fun x => by
  obtain ⟨U, hx, hU⟩ := hF x
  exact ⟨U, hx, Sheaf.isConstant_congr (i := U.sheafRestrict.mapIso i)⟩

/-- Characterisation: `Shv^all_{loc.const.}(X)` is stable under the shifts `[a]`, since
`H^n(K[a]) = H^{a+n}(K)` (fails if only `H^0` is required locally constant).
Catalogue: rt-def-shvall-loc-const-all-sheaves-locally-constant-cohomology. -/
theorem locallyConstant_shift {e : Type u} [Field e] {X : TopCat.{u}}
    [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} e) X)] {K : TopCat.AllSheaves.{w} e X}
    (hK : TopCat.AllSheaves.locallyConstant e X K) (a : ℤ) :
    TopCat.AllSheaves.locallyConstant e X (K⟦a⟧) := fun n =>
  isLocallyConstant_of_iso
    (((DerivedCategory.homologyFunctor _ 0).shiftIso a n (a + n) rfl).app K).symm (hK (a + n))

/-- Degenerate case: on the empty space every object has locally constant cohomology.
Catalogue: rt-def-shvall-loc-const-all-sheaves-locally-constant-cohomology. -/
theorem locallyConstant_of_isEmpty {e : Type u} [Field e] {X : TopCat.{u}} [IsEmpty X]
    [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} e) X)] (K : TopCat.AllSheaves.{w} e X) :
    TopCat.AllSheaves.locallyConstant e X K := fun _ x => isEmptyElim x

section Sierpinski

attribute [local instance] Classical.propDecidable HasDerivedCategory.standard

/-- The functor `Opens ↥⊤ ⥤ Opens X` along which `⊤.sheafRestrict` pushes forward. -/
abbrev topFunctor (X : TopCat.{u}) : Opens (⊤ : Opens X) ⥤ Opens X :=
  (Opens.isOpenEmbedding (⊤ : Opens X)).isOpenMap.functor

/-- `y ∈ V` iff `y ∈ V` seen in `X`. -/
theorem mem_topFunctor_obj {X : TopCat.{u}} {V : Opens (⊤ : Opens X)} {y : (⊤ : Opens X)} :
    y.1 ∈ (topFunctor X).obj V ↔ y ∈ V :=
  ⟨fun ⟨z, hz, h⟩ => (Subtype.ext h : z = y) ▸ hz, fun h => ⟨y, h, rfl⟩⟩

instance {X : TopCat.{u}} : (topFunctor X).Full where
  map_surjective f := ⟨homOfLE fun _ hy =>
    mem_topFunctor_obj.1 (f.le (mem_topFunctor_obj.2 hy)), Subsingleton.elim _ _⟩

instance {X : TopCat.{u}} : (topFunctor X).Faithful where
  map_injective _ := Subsingleton.elim _ _

instance {X : TopCat.{u}} : (topFunctor X).EssSurj where
  mem_essImage W := ⟨(Opens.map (Opens.inclusion' ⊤)).obj W, ⟨eqToIso (Opens.ext (Set.ext fun x =>
    ⟨fun ⟨_, hy, h⟩ => h ▸ hy, fun hx => ⟨⟨x, trivial⟩, hx, rfl⟩⟩))⟩⟩

instance {X : TopCat.{u}} : (topFunctor X).IsEquivalence where

instance {X : TopCat.{u}} : (topFunctor X).IsDenseSubsite (Opens.grothendieckTopology (⊤ : Opens X))
    (Opens.grothendieckTopology X) where
  functorPushforward_mem_iff {V S} := by
    simp only [Opens.mem_grothendieckTopology]
    constructor
    · intro H y hy
      obtain ⟨W, g, ⟨V', f, h, hf, -⟩, hxW⟩ := H y.1 (mem_topFunctor_obj.2 hy)
      exact ⟨V', f, hf, mem_topFunctor_obj.1 (h.le hxW)⟩
    · rintro H _ ⟨y, hy, rfl⟩
      obtain ⟨V', f, hf, hyV'⟩ := H y hy
      exact ⟨_, (topFunctor X).map f, ⟨V', f, 𝟙 _, hf, rfl⟩, mem_topFunctor_obj.2 hyV'⟩

/-- `F|_⊤` is constant iff `F` is (restriction to `⊤` is an equivalence of sites). -/
theorem isConstant_sheafRestrict_top_iff {X : TopCat.{u}} {e : Type u} [Field e]
    (F : TopCat.Sheaf (ModuleCat.{u} e) X) :
    Sheaf.IsConstant _ ((⊤ : Opens X).sheafRestrict.obj F) ↔
      Sheaf.IsConstant (Opens.grothendieckTopology X) F :=
  Sheaf.isConstant_iff_of_equivalence _ _ (topFunctor X)
    (IsTerminal.ofUniqueHom (fun _ => homOfLE le_top) fun _ _ => Subsingleton.elim _ _)
    (IsTerminal.ofUniqueHom (fun _ => homOfLE fun x _ => ⟨⟨x, trivial⟩, trivial, rfl⟩)
      fun _ _ => Subsingleton.elim _ _) F

/-- Characterisation: a constant sheaf is locally constant (fails if the neighbourhood must be
proper, or if ⸢`x ∈ U`⸣ is replaced by a condition no open meets).
Catalogue: rt-def-shvall-loc-const-all-sheaves-locally-constant-cohomology. -/
theorem isLocallyConstantModule_of_isConstant {X : TopCat.{u}} {e : Type u} [Field e]
    (F : TopCat.Sheaf (ModuleCat.{u} e) X) [Sheaf.IsConstant (Opens.grothendieckTopology X) F] :
    F.IsLocallyConstant := fun _ =>
  ⟨⊤, trivial, (isConstant_sheafRestrict_top_iff F).2 inferInstance⟩

/-- The skyscraper at the point `p` of the Sierpiński space, with stalk `e`. -/
noncomputable abbrev sky (e : Type) [Field e] (p : Prop) :
    Sheaf (Opens.grothendieckTopology (TopCat.of Prop)) (ModuleCat.{0} e) :=
  skyscraperSheaf (X := TopCat.of Prop) p (ModuleCat.of e e)

/-- The open point `{True}`. -/
def trueOpen : Opens (TopCat.of Prop) := ⟨{True}, isOpen_singleton_true⟩

/-- A map from the skyscraper at `False` to the one at `True` vanishes on `⊤`. -/
theorem hom_skyFalse_skyTrue_app_top (e : Type) [Field e] (g : sky e False ⟶ sky e True) :
    g.hom.app (op ⊤) = 0 := by
  have h := g.hom.naturality (homOfLE (le_top : trueOpen ≤ ⊤)).op
  have hz : IsZero ((sky e False).obj.obj (op trueOpen)) := by
    change IsZero (if False ∈ trueOpen then _ else _)
    rw [if_neg (show ¬ (False ∈ trueOpen) from fun h => of_eq_true h)]
    exact (isZero_zero _).of_iso HasZeroObject.zeroIsoTerminal.symm
  rw [hz.eq_of_src (g.hom.app _) 0, comp_zero] at h
  have h3 : (sky e True).obj.map (homOfLE (le_top : trueOpen ≤ ⊤)).op =
      eqToHom (by
        change (if True ∈ (⊤ : Opens (TopCat.of Prop)) then _ else _) =
          (if True ∈ trueOpen then _ else _)
        rw [if_pos (show True ∈ (⊤ : Opens (TopCat.of Prop)) from trivial),
          if_pos (show True ∈ trueOpen from rfl)]) := by
    exact dif_pos (show True ∈ trueOpen from rfl)
  rw [h3] at h
  simpa using h.symm

/-- The sections of a skyscraper over `⊤`. -/
noncomputable def skyTopIso (e : Type) [Field e] (p : Prop) :
    (sky e p).obj.obj (op ⊤) ≅ ModuleCat.of e e :=
  eqToIso (if_pos (show p ∈ (⊤ : Opens (TopCat.of Prop)) from trivial))

/-- The skyscraper at the closed point `False` is not constant (`Hom(C_M, -)` is
`Hom(M, Γ(⊤, -))`, and no nonzero map goes to the skyscraper at `True`). -/
theorem not_isConstant_skyFalse (e : Type) [Field e] :
    ¬ Sheaf.IsConstant (Opens.grothendieckTopology (TopCat.of Prop)) (sky e False) := by
  intro hc
  obtain ⟨M, ⟨i⟩⟩ := Sheaf.mem_essImage_of_isConstant _ (sky e False)
  have hT : IsTerminal (⊤ : Opens (TopCat.of Prop)) :=
    IsTerminal.ofUniqueHom (fun _ => homOfLE le_top) fun _ _ => Subsingleton.elim _ _
  let adj := constantSheafAdj (Opens.grothendieckTopology (TopCat.of Prop)) (ModuleCat.{0} e) hT
  let σ := skyTopIso e False ≪≫ (skyTopIso e True).symm
  let ψ := adj.homEquiv M _ i.hom
  let g : sky e False ⟶ sky e True := i.inv ≫ (adj.homEquiv M _).symm (ψ ≫ σ.hom)
  have h1 : adj.homEquiv M _ (i.hom ≫ g) = ψ ≫ σ.hom := by
    rw [Iso.hom_inv_id_assoc, Equiv.apply_symm_apply]
  rw [Adjunction.homEquiv_naturality_right] at h1
  have h2 : ψ = 0 := by
    have h0 : ((sheafSections _ _).obj (op (⊤ : Opens (TopCat.of Prop)))).map g = 0 :=
      hom_skyFalse_skyTrue_app_top e g
    rw [h0, comp_zero] at h1
    simpa using h1.symm
  have h3 : i.hom = 0 := by
    have : adj.homEquiv M (sky e False) 0 = 0 := by
      rw [Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]
    exact (adj.homEquiv M _).injective (by rw [this]; exact h2)
  have h4 : IsZero (sky e False) := by
    rw [IsZero.iff_id_eq_zero, ← i.inv_hom_id, h3, comp_zero]
  have h5 : IsZero (ModuleCat.of e e) :=
    (((sheafSections _ _).obj (op (⊤ : Opens (TopCat.of Prop)))).map_isZero h4).of_iso
      (skyTopIso e False).symm
  have := congrArg (fun f : ModuleCat.of e e ⟶ ModuleCat.of e e => f.hom (1 : e))
    (h5.eq_of_src (𝟙 _) 0)
  simp at this

/-- Non-instance: the skyscraper at the closed point of the Sierpiński space is not locally
constant (its only neighbourhood is `⊤`). Fails for the everything-property.
Catalogue: rt-def-shvall-loc-const-all-sheaves-locally-constant-cohomology. -/
theorem not_isLocallyConstantModule_skyFalse (e : Type) [Field e] :
    ¬ TopCat.Sheaf.IsLocallyConstant (sky e False) := by
  intro h
  obtain ⟨U, hU, hc⟩ := h False
  have hU' : U = ⊤ := by
    have : (U : Set Prop) ∈ nhds False := U.isOpen.mem_nhds hU
    rw [nhds_false, Filter.mem_top] at this
    exact Opens.ext this
  subst hU'
  exact not_isConstant_skyFalse e ((isConstant_sheafRestrict_top_iff _).1 hc)

/-- Non-instance: that skyscraper in degree `0` is not in `Shv^all_{loc.const.}` (its `H^0` is
not locally constant). Fails if every object is admitted.
Catalogue: rt-def-shvall-loc-const-all-sheaves-locally-constant-cohomology. -/
theorem not_locallyConstant_single_skyFalse (e : Type) [Field e] :
    ¬ TopCat.AllSheaves.locallyConstant e (TopCat.of Prop)
      ((DerivedCategory.singleFunctor _ 0).obj (sky e False)) := fun h =>
  not_isLocallyConstantModule_skyFalse e <| isLocallyConstant_of_iso
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app (sky e False)) (h 0)

end Sierpinski

end SingularSupportAllSheavesSanity
