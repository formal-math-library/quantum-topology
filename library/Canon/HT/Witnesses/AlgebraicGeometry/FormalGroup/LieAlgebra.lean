import Canon.AlgebraicGeometry.FormalGroup.LieAlgebra.Sanity
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.RingTheory.Coalgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.MvPolynomial.Ideal

open CategoryTheory Limits Opposite AlgebraicGeometry

noncomputable section

namespace HT.Witnesses.AlgebraicGeometry.FormalGroup.LieAlgebra

open Scheme

/-- Generating sections with invertible `π`, pushed along an isomorphism, have invertible `π`. -/
theorem isIso_ofEpi_π' {C : Type*} [Category* C] {J : GrothendieckTopology C}
    [HasWeakSheafify J AddCommGrpCat.{0}] [J.WEqualsLocallyBijective AddCommGrpCat.{0}]
    {R : Sheaf J RingCat.{0}} {M N : SheafOfModules.{0} R} (σ : M.GeneratingSections) [IsIso σ.π]
    (p : M ⟶ N) [IsIso p] : IsIso (σ.ofEpi p).π := by
  rw [SheafOfModules.GeneratingSections.ofEpi_π]
  exact IsIso.comp_isIso' ‹_› ‹_›

/-- Finitely many generating sections stay finitely many along an epimorphism. -/
theorem isFiniteType_ofEpi' {C : Type*} [Category* C] {J : GrothendieckTopology C}
    [HasWeakSheafify J AddCommGrpCat.{0}] [J.WEqualsLocallyBijective AddCommGrpCat.{0}]
    {R : Sheaf J RingCat.{0}} {M N : SheafOfModules.{0} R} (σ : M.GeneratingSections)
    [Finite σ.I] (p : M ⟶ N) [Epi p] : (σ.ofEpi p).IsFiniteType :=
  ⟨‹Finite σ.I›⟩

/-- A sheaf of modules isomorphic to a free module of finite rank is locally free of finite
type. -/
theorem isLocallyFree_and_isFiniteType_of_iso_free' {T : TopCat.{0}}
    {R : Sheaf (Opens.grothendieckTopology T) RingCat.{0}}
    {M : SheafOfModules.{0} R} (I : Type) [Finite I] (e : SheafOfModules.free (R := R) I ≅ M) :
    SheafOfModules.IsLocallyFree M ∧ SheafOfModules.IsFiniteType M := by
  let q0 := (SheafOfModules.free.generatingSections (R := R) I).localGeneratorsData
  let q : M.LocalGeneratorsData :=
    { I := q0.I
      X := q0.X
      coversTop := q0.coversTop
      generators := fun x => (q0.generators x).ofEpi (e.hom.over (q0.X x)) }
  have h1 : q.IsLocallyFreeData := by
    constructor
    intro x
    have := SheafOfModules.LocalGeneratorsData.IsLocallyFreeData.isIso (q := q0) x
    have := Functor.map_isIso (SheafOfModules.overFunctor R (q0.X x)) e.hom
    exact isIso_ofEpi_π' (q0.generators x) (e.hom.over (q0.X x))
  have h2 : q.IsFiniteType := by
    constructor
    intro x
    have : Finite (q0.generators x).I := (inferInstance : Finite I)
    exact isFiniteType_ofEpi' (q0.generators x) (e.hom.over (q0.X x))
  refine ⟨q.isLocallyFree, ?_⟩
  constructor
  refine ⟨q.shrink.{0}, ?_⟩
  constructor
  intro x
  exact h2.isFiniteType _

variable (k : Type) [Field k]

/-- The base `S = Spec k`. -/
abbrev base : Scheme.{0} := Spec (CommRingCat.of k)

/-- The formal line over `Spec k`: `U ↦ {f ∈ Γ(U, O_U) | f nilpotent}`. -/
def formalLine : (Over (base k))ᵒᵖ ⥤ Type where
  obj U := {f : Γ(U.unop.left, ⊤) // IsNilpotent f}
  map g := TypeCat.ofHom fun f => ⟨g.unop.left.appTop.hom f.1, f.2.map _⟩
  map_id U := by
    ext f
    simp
  map_comp f g := by
    ext a
    simp
    rfl

/-- The zero section `e = 0` of the formal line. -/
def zeroSection : yoneda.obj (Over.mk (𝟙 (base k))) ⟶ formalLine k where
  app _ := TypeCat.ofHom fun _ => ⟨0, IsNilpotent.zero⟩
  naturality _ _ _ := by
    ext
    simp [formalLine]

/-- A section of an ideal sheaf's subscheme vanishes iff it lies in the ideal on every affine. -/
theorem subschemeι_app_eq_zero_iff {Y : Scheme.{0}} (A : Y.IdealSheafData) (U : Y.Opens)
    (x : Γ(Y, U)) : A.subschemeι.app U x = 0 ↔ ∀ (V : Y.affineOpens) (h : (V : Y.Opens) ≤ U),
      Y.presheaf.map (homOfLE h).op x ∈ A.ideal V := by
  have e : ∀ {V : Y.Opens} (h : V ≤ U), A.subschemeι.app V (Y.presheaf.map (homOfLE h).op x) =
      A.subscheme.presheaf.map (homOfLE (A.subschemeι.preimage_mono h)).op
        (A.subschemeι.app U x) := fun h => by
    rw [← CommRingCat.comp_apply, Scheme.Hom.naturality, CommRingCat.comp_apply]; rfl
  refine ⟨fun hx V h => by rw [← A.ker_subschemeι_app V, RingHom.mem_ker, e, hx, map_zero],
    fun hx => TopCat.Presheaf.section_ext A.subscheme.sheaf _ _ _ fun z hz => ?_⟩
  obtain ⟨_, ⟨V, hV, rfl⟩, hzV, hVU⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open hz U.2
  replace hVU : V ≤ U := hVU
  have h0 : A.subschemeι.app V (Y.presheaf.map (homOfLE hVU).op x) = 0 := by
    rw [← RingHom.mem_ker, A.ker_subschemeι_app ⟨V, hV⟩]; exact hx ⟨V, hV⟩ hVU
  rw [e] at h0
  change A.subscheme.presheaf.germ _ z hz _ = A.subscheme.presheaf.germ _ z hz 0
  rw [← TopCat.Presheaf.germ_res_apply _ (homOfLE (A.subschemeι.preimage_mono hVU)) z hzV, h0]
  simp only [map_zero]

/-- A global function vanishing on every affine open vanishes. -/
theorem eq_zero_of_forall_affine {X : Scheme.{0}} (x : Γ(X, ⊤))
    (h : ∀ V : X.affineOpens, X.presheaf.map (homOfLE le_top : (V : X.Opens) ⟶ ⊤).op x = 0) :
    x = 0 := by
  refine TopCat.Presheaf.section_ext X.sheaf _ _ _ fun z hz => ?_
  obtain ⟨_, ⟨V, hV, rfl⟩, hzV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
  change X.presheaf.germ _ z hz _ = X.presheaf.germ _ z hz 0
  rw [← TopCat.Presheaf.germ_res_apply _ (homOfLE le_top) z hzV, h ⟨V, hV⟩]
  simp only [map_zero]

/-- The structure presheaf `U ↦ Γ(U, O_U)` is separated for the fpqc topology over `X`. -/
theorem eq_zero_of_mem_fpqc {X : Scheme.{0}} {U : Over X} {R : Sieve U}
    (hR : R ∈ (Scheme.fpqcTopology.over X) U) (c : Γ(U.left, ⊤))
    (h : ∀ ⦃V : Over X⦄ (f : V ⟶ U), R f → f.left.appTop.hom c = 0) : c = 0 := by
  rw [GrothendieckTopology.mem_over_iff] at hR
  let B := CommRingCat.of (Polynomial ℤ)
  let φ : Γ(U.left, ⊤) → (B ⟶ Γ(U.left, ⊤)) := fun x =>
    CommRingCat.ofHom (Polynomial.eval₂RingHom (Int.castRingHom _) x)
  let t : Γ(U.left, ⊤) → (U.left ⟶ Spec B) := fun x =>
    ΓSpec.adjunction.homEquiv U.left (op B) (φ x).op
  have ht : ∀ x, (Scheme.ΓSpecIso B).inv ≫ (t x).appTop = φ x := fun x =>
    ΓSpecIso_inv_ΓSpec_adjunction_homEquiv (φ x)
  have key : t c = t 0 := by
    refine ((GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
      (yoneda.obj (Spec B))) _ hR).isSeparatedFor.ext ?_
    intro Z g hg
    rw [Sieve.overEquiv_iff] at hg
    have hc : g.appTop.hom c = 0 := h _ hg
    change g ≫ t c = g ≫ t 0
    apply ext_to_Spec
    change (Scheme.ΓSpecIso B).inv ≫ (g ≫ t c).appTop = (Scheme.ΓSpecIso B).inv ≫ (g ≫ t 0).appTop
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, ← Category.assoc, ← Category.assoc, ht, ht]
    ext1
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp [φ]
    · simp [φ, hc]
  have := congrArg (fun s => ((Scheme.ΓSpecIso B).inv ≫ s.appTop).hom Polynomial.X) key
  simp only [ht, φ, CommRingCat.hom_ofHom] at this
  exact (Polynomial.eval₂_X _ c).symm.trans (this.trans (Polynomial.eval₂_X _ 0))

variable {k}

theorem mem_range_zeroSection {U : (Over (base k))ᵒᵖ} (a : (formalLine k).obj U) :
    a ∈ (Subfunctor.range (zeroSection k)).obj U ↔ a.1 = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    rfl
  · intro ha
    exact ⟨Over.homMk U.unop.hom (by simp), Subtype.ext ha.symm⟩

theorem formalLine_map_coe {U V : (Over (base k))ᵒᵖ} (g : U ⟶ V) (a : (formalLine k).obj U) :
    ((formalLine k).map g a).1 = g.unop.left.appTop.hom a.1 := rfl

/-- `Xₙ = Inf^n_S(X)` of the formal line is `{f | f^{n+1} = 0}`. -/
theorem mem_infinitesimalNeighborhood_iff (n : ℕ) {U : (Over (base k))ᵒᵖ}
    (a : (formalLine k).obj U) :
    a ∈ ((Subfunctor.range (zeroSection k)).infinitesimalNeighborhood n).obj U ↔
      a.1 ^ (n + 1) = 0 := by
  constructor
  · intro ha
    simp only [Subfunctor.infinitesimalNeighborhood, Subfunctor.iSup_obj, Set.mem_iUnion] at ha
    obtain ⟨U', a', hcov, g, rfl⟩ := ha
    suffices h : a'.1 ^ (n + 1) = 0 by
      rw [formalLine_map_coe, ← map_pow, h, map_zero]
    refine eq_zero_of_mem_fpqc hcov _ ?_
    rintro V f ⟨W, h, f', ⟨J, hJ, hmem⟩, rfl⟩
    rw [mem_range_zeroSection, formalLine_map_coe] at hmem
    have hb : (f'.left.appTop.hom a'.1) ^ (n + 1) = 0 := by
      refine eq_zero_of_forall_affine _ fun V' => ?_
      have hV' := (subschemeι_app_eq_zero_iff J ⊤ _).mp hmem V' le_top
      have hm : W.left.presheaf.map (homOfLE le_top : (V' : W.left.Opens) ⟶ ⊤).op
          ((f'.left.appTop.hom a'.1) ^ (n + 1)) ∈ (J ^ (n + 1)).ideal V' := by
        rw [map_pow, IdealSheafData.ideal_pow, Pi.pow_apply]
        exact Ideal.pow_mem_pow hV' _
      rw [hJ] at hm
      exact hm
    simp only [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    change h.left.appTop.hom (f'.left.appTop.hom (a'.1 ^ (n + 1))) = 0
    rw [map_pow f'.left.appTop.hom, hb, map_zero]
  · intro ha
    let J : U.unop.left.IdealSheafData := IdealSheafData.ofIdealTop (Ideal.span {a.1})
    have hJ : J ^ (n + 1) = ⊥ := by
      ext V : 2
      rw [IdealSheafData.ideal_pow, Pi.pow_apply, IdealSheafData.ofIdealTop_ideal, ← Ideal.map_pow,
        Ideal.span_singleton_pow, ha, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.map_bot]
      rfl
    refine (le_iSup₂_of_le U a (le_iSup_of_le (f := fun _ => Subfunctor.ofSection a) ?_
      le_rfl) : Subfunctor.ofSection a ≤ _) U (Subfunctor.mem_ofSection_obj a)
    refine GrothendieckTopology.superset_covering _ ?_ (GrothendieckTopology.top_mem _ U.unop)
    rw [top_le_iff, ← Sieve.id_mem_iff_eq_top]
    refine ⟨_, 𝟙 _, 𝟙 _, ⟨J, hJ, ?_⟩, Category.id_comp _⟩
    rw [mem_range_zeroSection, formalLine_map_coe]
    change J.subschemeι.app ⊤ ((𝟙 U.unop.left : U.unop.left ⟶ _).appTop.hom a.1) = 0
    rw [Scheme.Hom.id_appTop, CommRingCat.id_apply, subschemeι_app_eq_zero_iff]
    intro V _
    exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)

/-- In one variable, `(x₁, …, x_t) = (x)`. -/
theorem span_range_X_eq (R : Type) [CommRing R] :
    Ideal.span (Set.range (MvPolynomial.X (R := R) (σ := Fin 1))) =
      Ideal.span {MvPolynomial.X 0} := by
  rw [Set.range_unique]
  rfl

variable (k)

/-- `k[x]/(x)^{n+1}`, the coordinate ring of `Xₙ`. -/
abbrev truncRing (n : ℕ) : Type :=
  MvPolynomial (Fin 1) k ⧸ Ideal.span (Set.range (MvPolynomial.X (R := k) (σ := Fin 1))) ^ (n + 1)

/-- `k → k[x]/(x)^{n+1}`. -/
def truncAlg (n : ℕ) : CommRingCat.of k ⟶ CommRingCat.of (truncRing k n) :=
  CommRingCat.ofHom (algebraMap k _)

/-- `Xₙ = Spec k[x]/(x)^{n+1}` over `Spec k`. -/
abbrev truncScheme (n : ℕ) : Over (base k) := Over.mk (Spec.map (truncAlg k n))

/-- The coordinate `x ∈ k[x]/(x)^{n+1}`. -/
def xbar (n : ℕ) : truncRing k n := Ideal.Quotient.mk _ (MvPolynomial.X 0)

theorem span_X_le_ker :
    Ideal.span (Set.range (MvPolynomial.X (R := k) (σ := Fin 1))) ≤
      RingHom.ker (MvPolynomial.constantCoeff (R := k) (σ := Fin 1)) := by
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  simp

/-- The augmentation `x ↦ 0`. -/
def aug (n : ℕ) : truncRing k n →+* k :=
  Ideal.Quotient.lift _ MvPolynomial.constantCoeff fun _ ha =>
    RingHom.mem_ker.mp (span_X_le_ker k (Ideal.pow_le_self n.succ_ne_zero ha))

theorem xbar_pow (n : ℕ) : xbar k n ^ (n + 1) = 0 := by
  rw [xbar, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self 0)) _

theorem aug_algebraMap (n : ℕ) (c : k) : aug k n (algebraMap k _ c) = c := by
  change aug k n (Ideal.Quotient.mk _ (MvPolynomial.C c)) = c
  rw [aug, Ideal.Quotient.lift_mk, MvPolynomial.constantCoeff_C]

theorem aug_xbar (n : ℕ) : aug k n (xbar k n) = 0 := by
  rw [aug, xbar, Ideal.Quotient.lift_mk, MvPolynomial.constantCoeff_X]

/-- The zero section `S → Xₙ`, `x ↦ 0`. -/
def zeroPt (n : ℕ) : Over.mk (𝟙 (base k)) ⟶ truncScheme k n :=
  Over.homMk (Spec.map (CommRingCat.ofHom (aug k n))) (by
    change Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext c
    exact aug_algebraMap k n c)

variable {k}

/-- The point of `Xₙ` given by `g : U → Xₙ`: the pullback of `x`. -/
def ptOf {n : ℕ} {U : Over (base k)} (g : U ⟶ truncScheme k n) : Γ(U.left, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of (truncRing k n))).inv ≫ g.left.appTop).hom (xbar k n)

theorem ptOf_pow {n : ℕ} {U : Over (base k)} (g : U ⟶ truncScheme k n) :
    ptOf g ^ (n + 1) = 0 := by
  rw [ptOf, ← map_pow, xbar_pow, map_zero]

/-- `k → Γ(U, O_U)` for `U` over `Spec k`. -/
def structHom (U : Over (base k)) : k →+* Γ(U.left, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ U.hom.appTop).hom

/-- `k[x]/(x)^{n+1} → Γ(U, O_U)`, `x ↦ b`, for `b^{n+1} = 0`. -/
def evalHom {n : ℕ} (U : Over (base k)) (b : Γ(U.left, ⊤)) (hb : b ^ (n + 1) = 0) :
    truncRing k n →+* Γ(U.left, ⊤) :=
  Ideal.Quotient.lift _ (MvPolynomial.eval₂Hom (structHom U) fun _ => b) fun p hp => by
    rw [span_range_X_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hp
    obtain ⟨q, rfl⟩ := hp
    simp [hb]

theorem truncAlg_comp_appTop {n : ℕ} {U : Over (base k)} (g : U ⟶ truncScheme k n) :
    truncAlg k n ≫ (Scheme.ΓSpecIso _).inv ≫ g.left.appTop =
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ U.hom.appTop := by
  rw [Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop]
  congr 2
  exact Over.w g

/-- The morphism `U → Xₙ` with `x ↦ b`. -/
def homOfPt {n : ℕ} (U : Over (base k)) (b : Γ(U.left, ⊤)) (hb : b ^ (n + 1) = 0) :
    U ⟶ truncScheme k n :=
  Over.homMk (ΓSpec.adjunction.homEquiv U.left (op (CommRingCat.of (truncRing k n)))
    (CommRingCat.ofHom (evalHom U b hb)).op) (by
    apply ext_to_Spec
    change (Scheme.ΓSpecIso _).inv ≫ (_ ≫ Spec.map (truncAlg k n)).appTop =
      (Scheme.ΓSpecIso _).inv ≫ U.hom.appTop
    rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
      Category.assoc, ΓSpecIso_inv_ΓSpec_adjunction_homEquiv]
    ext c
    change evalHom U b hb (Ideal.Quotient.mk _ (MvPolynomial.C c)) = structHom U c
    simp [evalHom])

theorem appTop_homOfPt {n : ℕ} (U : Over (base k)) (b : Γ(U.left, ⊤)) (hb : b ^ (n + 1) = 0) :
    (Scheme.ΓSpecIso _).inv ≫ (homOfPt U b hb).left.appTop = CommRingCat.ofHom (evalHom U b hb) :=
  ΓSpecIso_inv_ΓSpec_adjunction_homEquiv _

theorem ptOf_homOfPt {n : ℕ} (U : Over (base k)) (b : Γ(U.left, ⊤)) (hb : b ^ (n + 1) = 0) :
    ptOf (homOfPt U b hb) = b := by
  rw [ptOf, appTop_homOfPt]
  simp [evalHom, xbar]

theorem homOfPt_ptOf {n : ℕ} {U : Over (base k)} (g : U ⟶ truncScheme k n) :
    homOfPt U (ptOf g) (ptOf_pow g) = g := by
  ext1
  apply ext_to_Spec
  change (Scheme.ΓSpecIso _).inv ≫ (homOfPt U (ptOf g) (ptOf_pow g)).left.appTop =
    (Scheme.ΓSpecIso _).inv ≫ g.left.appTop
  rw [appTop_homOfPt]
  ext1
  refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_))
  · have := congrArg (fun φ => φ.hom c) (truncAlg_comp_appTop g)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
    simp only [RingHom.comp_apply, CommRingCat.hom_ofHom, evalHom, Ideal.Quotient.lift_mk,
      MvPolynomial.eval₂Hom_C, structHom, CommRingCat.hom_comp]
    rw [← this]
    rfl
  · fin_cases i
    simp [evalHom, ptOf, xbar]

variable (k) in
/-- `Xₙ = Inf^n_S(X)` of the formal line is represented by `Spec k[x]/(x)^{n+1}`. -/
def truncRepresentableBy (n : ℕ) :
    ((Subfunctor.range (zeroSection k)).infinitesimalNeighborhood n).toFunctor.RepresentableBy
      (truncScheme k n) where
  homEquiv {U} :=
    { toFun g := ⟨⟨ptOf g, ⟨n + 1, ptOf_pow g⟩⟩,
        (mem_infinitesimalNeighborhood_iff n _).mpr (ptOf_pow g)⟩
      invFun a := homOfPt U a.1.1 ((mem_infinitesimalNeighborhood_iff n _).mp a.2)
      left_inv g := homOfPt_ptOf g
      right_inv a := Subtype.ext (Subtype.ext (ptOf_homOfPt _ _ _)) }
  homEquiv_comp f g := by
    apply Subtype.ext
    apply Subtype.ext
    change ptOf (f ≫ g) = f.left.appTop.hom (ptOf g)
    simp [ptOf]
    rfl

theorem ptOf_zeroPt (n : ℕ) : ptOf (zeroPt k n) = 0 := by
  rw [ptOf]
  change ((Scheme.ΓSpecIso _).inv ≫ (Spec.map (CommRingCat.ofHom (aug k n))).appTop).hom _ = 0
  rw [← Scheme.ΓSpecIso_inv_naturality, CommRingCat.hom_comp, RingHom.comp_apply,
    CommRingCat.hom_ofHom, aug_xbar, map_zero]

theorem homEquiv_zeroPt (n : ℕ) :
    ((truncRepresentableBy k n).homEquiv (zeroPt k n)).1 = (zeroSection k).app _ (𝟙 _) :=
  Subtype.ext (ptOf_zeroPt n)

theorem isIndInfinitesimal_formalLine : IsIndInfinitesimal (zeroSection k) := by
  intro U a
  obtain ⟨m, hm⟩ := a.2
  have h1 : (⨆ n, (Subfunctor.range (zeroSection k)).infinitesimalNeighborhood n).sieveOfSection
      a (𝟙 U.unop) := by
    change (formalLine k).map (𝟙 U.unop).op a ∈ _
    rw [op_id, CategoryTheory.Functor.map_id, Subfunctor.iSup_obj, Set.mem_iUnion]
    exact ⟨m, (mem_infinitesimalNeighborhood_iff m a).mpr (by rw [pow_succ, hm, zero_mul])⟩
  rw [Sieve.id_mem_iff_eq_top.mp h1]
  exact (Scheme.fpqcTopology.over (base k)).top_mem _

variable (k) in
/-- `Γ(S, ⊤)[x]/(x)^{n+1} ≃ k[x]/(x)^{n+1}`, through `Γ(Spec k, ⊤) ≅ k`. -/
def coeffEquiv (n : ℕ) :
    (MvPolynomial (Fin 1) Γ(base k, ⊤) ⧸ Ideal.span (Set.range (MvPolynomial.X
      (R := Γ(base k, ⊤)) (σ := Fin 1))) ^ (n + 1)) ≃+* truncRing k n :=
  Ideal.quotientEquiv _ _ (MvPolynomial.mapEquiv (Fin 1)
    (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv) (by
    rw [span_range_X_eq, span_range_X_eq, Ideal.map_pow, Ideal.map_span, Set.image_singleton]
    simp)

theorem hasLocalCoordinates_truncScheme (n : ℕ) :
    (zeroPt k n).left.HasLocalCoordinates (truncScheme k n).hom n := by
  intro x
  refine ⟨⟨⊤, isAffineOpen_top (base k)⟩, trivial, 1,
    (coeffEquiv k n).toCommRingCatIso ≪≫ (Scheme.ΓSpecIso _).symm, fun _ _ => trivial, ?_, ?_⟩
  · ext c
    have h1 : ∀ c : Γ(base k, ⊤), coeffEquiv k n (algebraMap Γ(base k, ⊤) _ c) =
        algebraMap k _ ((Scheme.ΓSpecIso (CommRingCat.of k)).hom c) := fun c => by
      change coeffEquiv k n (Ideal.Quotient.mk _ (MvPolynomial.C c)) =
        Ideal.Quotient.mk _ (MvPolynomial.C _)
      rw [coeffEquiv, Ideal.quotientEquiv_mk, MvPolynomial.mapEquiv_apply, MvPolynomial.map_C]
      rfl
    have := congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).hom c))
      (Scheme.ΓSpecIso_inv_naturality (truncAlg k n))
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, Iso.hom_inv_id_apply] at this
    change (Scheme.ΓSpecIso (CommRingCat.of (truncRing k n))).inv.hom
      (coeffEquiv k n (algebraMap Γ(base k, ⊤) _ c)) = _
    rw [h1]
    exact this
  · refine CommRingCat.hom_ext (RingHom.ext fun p => ?_)
    erw [Scheme.Hom.appLE_eq_app]
    have h2 : aug k n (coeffEquiv k n (Ideal.Quotient.mk _ p)) =
        (Scheme.ΓSpecIso (CommRingCat.of k)).hom (MvPolynomial.constantCoeff p) := by
      rw [coeffEquiv, Ideal.quotientEquiv_mk, MvPolynomial.mapEquiv_apply, aug,
        Ideal.Quotient.lift_mk, MvPolynomial.constantCoeff_map]
      rfl
    have := congrArg (fun φ => φ.hom (coeffEquiv k n (Ideal.Quotient.mk _ p)))
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (aug k n)))
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom, h2,
      Iso.hom_inv_id_apply] at this
    exact this.symm

section Conormal

variable {X : Scheme.{0}}

variable (X) in
/-- `O_X` as an object of `X.Modules`. -/
abbrev unitMod : X.Modules := SheafOfModules.unit X.ringCatSheaf

/-- Multiplication by a global function `r`, an endomorphism of `O_X`. -/
def mulSection (r : Γ(X, ⊤)) : unitMod X ⟶ unitMod X :=
  (SheafOfModules.unitHomEquiv _).symm
    ⟨fun U => (X.presheaf.map (homOfLE le_top : U.unop ⟶ ⊤).op r : Γ(X, U.unop)), fun {U V} f => by
      change X.presheaf.map f (X.presheaf.map _ r) = _
      rw [← CommRingCat.comp_apply, ← Functor.map_comp]
      rfl⟩

theorem mulSection_app (r : Γ(X, ⊤)) (U : X.Opensᵒᵖ) (y : Γ(X, U.unop)) :
    (mulSection r).val.app U y = y * X.presheaf.map (homOfLE le_top : U.unop ⟶ ⊤).op r := by
  have h1 := SheafOfModules.unitHomEquiv_apply_coe _ (mulSection r) U
  erw [mulSection, Equiv.apply_symm_apply] at h1
  have h2 := ((mulSection r).val.app U).hom.map_smul y (1 : Γ(X, U.unop))
  refine (congrArg _ (mul_one y).symm).trans (h2.trans ?_)
  erw [← h1]
  rfl

theorem res_top_top (r : Γ(X, ⊤)) :
    X.presheaf.map (homOfLE le_top : (⊤ : X.Opens) ⟶ ⊤).op r = r := by
  rw [show (homOfLE le_top : (⊤ : X.Opens) ⟶ ⊤) = 𝟙 _ from Subsingleton.elim _ _, op_id,
    CategoryTheory.Functor.map_id, CommRingCat.id_apply]

/-- Maps out of `O_X` agree when they agree on `1 ∈ Γ(X, O_X)`. -/
theorem unit_hom_ext {M : X.Modules} {f g : unitMod X ⟶ M}
    (h : f.val.app (op ⊤) (1 : X.ringCatSheaf.obj.obj (op ⊤)) =
      g.val.app (op ⊤) (1 : X.ringCatSheaf.obj.obj (op ⊤))) : f = g := by
  apply M.unitHomEquiv.injective
  ext U
  rw [← (M.unitHomEquiv f).property (homOfLE le_top).op,
    ← (M.unitHomEquiv g).property (homOfLE le_top).op]
  exact congrArg _ h

/-- `r` acts by `0` on `f_* M` when `f^♯ r = 0`. -/
theorem mulSection_comp_eq_zero {Y : Scheme.{0}} (f : Y ⟶ X) (r : Γ(X, ⊤))
    (hr : f.appTop r = 0) {M : Y.Modules}
    (g : unitMod X ⟶ (Scheme.Modules.pushforward f).obj M) :
    mulSection r ≫ g = 0 := by
  apply unit_hom_ext
  change g.val.app (op ⊤) ((mulSection r).val.app (op ⊤) (1 : Γ(X, ⊤))) = 0
  rw [mulSection_app, one_mul, res_top_top]
  have h2 := (g.val.app (op ⊤)).hom.map_smul r (1 : Γ(X, ⊤))
  refine (congrArg _ (mul_one r).symm).trans (h2.trans ?_)
  have hr' : f.app ⊤ r = 0 := hr
  change f.app ⊤ r • _ = (0 : Γ(M, f ⁻¹ᵁ ⊤))
  rw [hr']
  exact zero_smul _ _

theorem mulSection_comp_mulSection (r s : Γ(X, ⊤)) (h : s * r = 0) :
    mulSection r ≫ mulSection s = 0 := by
  apply unit_hom_ext
  change (mulSection s).val.app (op ⊤) ((mulSection r).val.app (op ⊤) (1 : Γ(X, ⊤))) = 0
  rw [mulSection_app, mulSection_app, res_top_top, res_top_top, one_mul, mul_comm, h]
  rfl

end Conormal

variable (k)

/-- `T = X₁ = Spec k[x]/(x²)`. -/
abbrev T1 : Scheme.{0} := (truncScheme k 1).left

/-- The zero section `i : S → X₁`. -/
abbrev i1 : base k ⟶ T1 k := (zeroPt k 1).left

/-- `ε = x ∈ Γ(X₁, O)`. -/
def eps : Γ(T1 k, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of (truncRing k 1))).inv (xbar k 1)

theorem i1_appTop_eps : (i1 k).appTop (eps k) = 0 := ptOf_zeroPt 1

theorem eps_mul_eps : eps k * eps k = 0 := by
  rw [eps, ← map_mul, ← pow_two, xbar_pow, map_zero]

instance : QuasiCompact (i1 k) :=
  inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom (aug k 1))))

theorem subschemeι_appTop_eps : (i1 k).ker.subschemeι.app ⊤ (eps k) = 0 := by
  refine (subschemeι_app_eq_zero_iff _ ⊤ _).mpr fun V _ => ?_
  rw [Scheme.Hom.ker_apply, RingHom.mem_ker, ← CommRingCat.comp_apply, Scheme.Hom.naturality,
    CommRingCat.comp_apply]
  erw [i1_appTop_eps k]
  exact map_zero _

/-- `O_{X₁} → ℐ`, `1 ↦ ε`. -/
def idealπ : unitMod (T1 k) ⟶ (i1 k).ker.idealModule :=
  kernel.lift _ (mulSection (eps k)) (mulSection_comp_eq_zero (i1 k).ker.subschemeι _
    (subschemeι_appTop_eps k) _)

/-- `ℐ ⊆ O_{X₁}`. -/
abbrev idealι : (i1 k).ker.idealModule ⟶ unitMod (T1 k) := kernel.ι _

instance mono_idealι : Mono (idealι k) := inferInstanceAs (Mono (kernel.ι
  (SheafOfModules.unitToPushforwardObjUnit (i1 k).ker.subschemeι.toRingCatSheafHom)))

theorem idealπ_ι : idealπ k ≫ idealι k = mulSection (eps k) := kernel.lift_ι _ _ _

theorem mulSection_comp_idealπ : mulSection (eps k) ≫ idealπ k = 0 := by
  rw [← cancel_mono (idealι k), Category.assoc, idealπ_ι, zero_comp]
  exact mulSection_comp_mulSection _ _ (eps_mul_eps k)

theorem exists_eq_xbar_mul {n : ℕ} (a : truncRing k n) (ha : aug k n a = 0) :
    ∃ c, a = xbar k n * c := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [aug, Ideal.Quotient.lift_mk] at ha
  have hq : q ∈ Ideal.span {MvPolynomial.X (R := k) (0 : Fin 1)} := by
    rw [← span_range_X_eq, ← Set.image_univ, MvPolynomial.mem_ideal_span_X_image]
    intro m hm
    by_contra h
    push Not at h
    have hm0 : m = 0 := Finsupp.ext fun i => h i (Set.mem_univ i)
    rw [hm0, MvPolynomial.mem_support_iff, ← MvPolynomial.constantCoeff_eq] at hm
    exact hm ha
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hq
  exact ⟨Ideal.Quotient.mk _ c, by rw [xbar, ← map_mul, mul_comm]⟩

theorem aug_eq_zero_of_xbar_mul (a : truncRing k 1) (h : xbar k 1 * a = 0) : aug k 1 a = 0 := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [xbar, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, span_range_X_eq, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, pow_two] at h
  obtain ⟨c, rfl⟩ := (mul_dvd_mul_iff_left (MvPolynomial.X_ne_zero (R := k) (0 : Fin 1))).mp h
  rw [aug, Ideal.Quotient.lift_mk, map_mul, MvPolynomial.constantCoeff_X, zero_mul]

instance : Subsingleton (PrimeSpectrum (truncRing k 1)) := by
  have key : ∀ P : PrimeSpectrum (truncRing k 1), P.asIdeal = RingHom.ker (aug k 1) := by
    intro P
    have hmax : (RingHom.ker (aug k 1)).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective _ fun c => ⟨_, aug_algebraMap k 1 c⟩
    have hx : xbar k 1 ∈ P.asIdeal :=
      P.isPrime.mem_of_pow_mem 2 (by rw [xbar_pow]; exact P.asIdeal.zero_mem)
    refine (hmax.eq_of_le P.isPrime.ne_top fun a ha => ?_).symm
    obtain ⟨c, rfl⟩ := exists_eq_xbar_mul k a ha
    exact P.asIdeal.mul_mem_right _ hx
  exact ⟨fun P Q => PrimeSpectrum.ext ((key P).trans (key Q).symm)⟩

instance : Subsingleton (T1 k) := inferInstanceAs (Subsingleton (PrimeSpectrum (truncRing k 1)))

theorem opens_cases (W : (T1 k).Opens) : W = ⊥ ∨ W = ⊤ := by
  rcases (W : Set (T1 k)).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · exact Or.inl (TopologicalSpace.Opens.ext (by rw [h, TopologicalSpace.Opens.coe_bot]))
  · refine Or.inr (TopologicalSpace.Opens.ext ?_)
    rw [TopologicalSpace.Opens.coe_top]
    exact Set.eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx

theorem app_top_eq_zero_of_subschemeι (x : Γ(T1 k, ⊤))
    (h : (i1 k).ker.subschemeι.app ⊤ x = 0) : (i1 k).app ⊤ x = 0 := by
  have := (subschemeι_app_eq_zero_iff _ ⊤ x).mp h ⟨⊤, isAffineOpen_top _⟩ le_rfl
  rw [Scheme.Hom.ker_apply, RingHom.mem_ker] at this
  convert this using 2
  exact (res_top_top x).symm

theorem aug_hom_eq (x : Γ(T1 k, ⊤)) :
    aug k 1 ((Scheme.ΓSpecIso (CommRingCat.of (truncRing k 1))).hom x) =
      (Scheme.ΓSpecIso (CommRingCat.of k)).hom ((i1 k).appTop x) := by
  have := congrArg (fun φ => φ.hom x) (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (aug k 1)))
  exact this.symm

theorem epi_idealπ : Epi (idealπ k) := by
  have hsurj : ∀ W : (T1 k).Opensᵒᵖ, Function.Surjective
      (((SheafOfModules.forget _).map (idealπ k)).app W) := by
    intro W y
    have : Mono ((SheafOfModules.forget (T1 k).ringCatSheaf).map (kernel.ι
        (SheafOfModules.unitToPushforwardObjUnit (i1 k).ker.subschemeι.toRingCatSheafHom))) :=
      inferInstance
    have hinj := PresheafOfModules.injective_of_mono ((SheafOfModules.forget _).map (kernel.ι
      (SheafOfModules.unitToPushforwardObjUnit (i1 k).ker.subschemeι.toRingCatSheafHom))) W
    induction W using Opposite.rec with | op W => ?_
    rcases opens_cases k W with rfl | rfl
    · exact ⟨0, hinj (Subsingleton.elim (α := Γ(T1 k, ⊥)) _ _)⟩
    · let x : Γ(T1 k, ⊤) := (idealι k).val.app (op ⊤) y
      have hx0 : (i1 k).ker.subschemeι.app ⊤ x = 0 := congrArg (fun g => g.val.app (op ⊤) y)
        (kernel.condition (SheafOfModules.unitToPushforwardObjUnit
          (i1 k).ker.subschemeι.toRingCatSheafHom))
      have ha : aug k 1 ((Scheme.ΓSpecIso (CommRingCat.of (truncRing k 1))).hom x) = 0 := by
        rw [aug_hom_eq]
        erw [app_top_eq_zero_of_subschemeι k x hx0]
        exact map_zero _
      obtain ⟨c, hc⟩ := exists_eq_xbar_mul k _ ha
      refine ⟨(Scheme.ΓSpecIso (CommRingCat.of (truncRing k 1))).inv c, hinj ?_⟩
      change (idealπ k ≫ idealι k).val.app (op ⊤) _ = x
      rw [idealπ_ι, mulSection_app]
      erw [res_top_top]
      rw [eps, ← map_mul, mul_comm, ← hc]
      exact (Scheme.ΓSpecIso (CommRingCat.of (truncRing k 1))).hom_inv_id_apply x
  have : Epi ((SheafOfModules.forget _).map (idealπ k)) :=
    PresheafOfModules.epi_of_surjective hsurj
  exact (SheafOfModules.forget _).epi_of_epi_map this

theorem kernel_comp_eq_zero {Z : (T1 k).Modules} (g : unitMod (T1 k) ⟶ Z)
    (hg : mulSection (eps k) ≫ g = 0) : kernel.ι (idealπ k) ≫ g = 0 := by
  apply SheafOfModules.hom_ext
  ext W z
  let c := (kernel.ι (idealπ k)).val.app W z
  have hc0 : (idealπ k).val.app W c = 0 := congrArg (fun h => h.val.app W z)
    (kernel.condition (idealπ k))
  have hc1 : (show Γ(T1 k, W.unop) from c) *
      (T1 k).presheaf.map (homOfLE le_top : W.unop ⟶ ⊤).op (eps k) = 0 := by
    refine (mulSection_app (eps k) W c).symm.trans ?_
    refine (congrArg (fun h => h.val.app W c) (idealπ_ι k)).symm.trans ?_
    change (idealι k).val.app W ((idealπ k).val.app W c) = 0
    erw [hc0]
    exact map_zero _
  change g.val.app W c = 0
  induction W using Opposite.rec with | op W => ?_
  rcases opens_cases k W with rfl | rfl
  · rw [Subsingleton.elim (α := Γ(T1 k, ⊥)) c 0]
    exact map_zero _
  · erw [res_top_top] at hc1
    let c' : Γ(T1 k, ⊤) := c
    change g.val.app (op ⊤) c' = 0
    change c' * eps k = 0 at hc1
    let e := Scheme.ΓSpecIso (CommRingCat.of (truncRing k 1))
    have ha : aug k 1 (e.hom c') = 0 := by
      refine aug_eq_zero_of_xbar_mul k _ ?_
      have : e.hom (c' * eps k) = 0 := by rw [hc1, map_zero]
      rw [map_mul, eps, e.inv_hom_id_apply, mul_comm] at this
      exact this
    obtain ⟨d, hd⟩ := exists_eq_xbar_mul k _ ha
    have hcd : c' = (mulSection (eps k)).val.app (op ⊤) (e.inv d) := by
      rw [mulSection_app]
      erw [res_top_top]
      rw [eps, ← map_mul, mul_comm, ← hd]
      exact (e.hom_inv_id_apply c').symm
    rw [hcd]
    change (mulSection (eps k) ≫ g).val.app (op ⊤) _ = 0
    rw [hg]
    rfl

/-- `ℐ = coker(ε : O_{X₁} → O_{X₁})`. -/
def idealIsColimit : IsColimit (CokernelCofork.ofπ (idealπ k) (mulSection_comp_idealπ k)) :=
  haveI := epi_idealπ k
  CokernelCofork.IsColimit.ofπ _ _
    (fun g hg => Abelian.epiDesc (idealπ k) g (kernel_comp_eq_zero k g hg))
    (fun g hg => Abelian.comp_epiDesc _ _ _)
    (fun g hg m hm => by rw [← cancel_epi (idealπ k), hm, Abelian.comp_epiDesc])

theorem pullback_map_mulSection :
    (Scheme.Modules.pullback (i1 k)).map (mulSection (eps k)) = 0 := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (i1 k)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Adjunction.unit_naturality,
    Functor.map_zero, comp_zero]
  exact mulSection_comp_eq_zero (i1 k) _ (i1_appTop_eps k) _

/-- `i^* O_{X₁} ≅ ω_e = i^* ℐ`: the pullback of the cokernel presentation, whose first map
`i^* ε` vanishes. -/
def conormalIso : (Scheme.Modules.pullback (i1 k)).obj (unitMod (T1 k)) ≅ (i1 k).conormalSheaf :=
  @asIso _ _ _ _ ((Scheme.Modules.pullback (i1 k)).map (idealπ k))
    (CokernelCofork.IsColimit.isIso_π _
      (CokernelCofork.mapIsColimit _ (idealIsColimit k) (Scheme.Modules.pullback (i1 k)))
      (pullback_map_mulSection k))

instance : (TopologicalSpace.Opens.map (i1 k).base).Final := by
  have ho : IsOpenMap (i1 k).base := fun U _ => by
    rcases ((i1 k).base '' U).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · rw [h]
      exact isOpen_empty
    · convert isOpen_univ
      exact Set.eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx
  exact Functor.final_of_adjunction ho.adjunction

/-- `i^* O_{X₁} → O_S`, adjoint to `O_{X₁} → i_* O_S`. -/
def pullbackUnitToUnit : (Scheme.Modules.pullback (i1 k)).obj (unitMod (T1 k)) ⟶ unitMod (base k) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction (i1 k)).homEquiv _ _).symm
    (SheafOfModules.unitToPushforwardObjUnit (i1 k).toRingCatSheafHom)

theorem isIso_pullbackUnitToUnit : IsIso (pullbackUnitToUnit k) := by
  rw [isIso_iff_coyoneda_map_bijective]
  intro M
  rw [← ((Scheme.Modules.pullbackPushforwardAdjunction (i1 k)).homEquiv _ _).bijective.of_comp_iff']
  refine ((SheafOfModules.unitHomEquiv
    ((Scheme.Modules.pushforward (i1 k)).obj M)).bijective.of_comp_iff' _).mp ?_
  have key : (SheafOfModules.unitHomEquiv ((Scheme.Modules.pushforward (i1 k)).obj M)) ∘
      ((Scheme.Modules.pullbackPushforwardAdjunction (i1 k)).homEquiv _ _) ∘
        (fun x => pullbackUnitToUnit k ≫ x) =
      (SheafOfModules.pushforwardSections (i1 k).toRingCatSheafHom) ∘
        (SheafOfModules.unitHomEquiv M) := by
    funext f
    refine Eq.trans ?_
      (SheafOfModules.pushforwardSections_unitHomEquiv (i1 k).toRingCatSheafHom f).symm
    refine congrArg (SheafOfModules.unitHomEquiv _) (((Scheme.Modules.pullbackPushforwardAdjunction
      (i1 k)).homEquiv_naturality_right _ _).trans ?_)
    exact congrArg (fun g => g ≫ (Scheme.Modules.pushforward (i1 k)).map f)
      (Equiv.apply_symm_apply _ _)
  have hb := (SheafOfModules.bijective_pushforwardSections (i1 k).toRingCatSheafHom M).comp
    (SheafOfModules.unitHomEquiv M).bijective
  rw [← key] at hb
  exact hb

theorem conormal_locallyFree : SheafOfModules.IsLocallyFree (i1 k).conormalSheaf ∧
    SheafOfModules.IsFiniteType (i1 k).conormalSheaf :=
  isLocallyFree_and_isFiniteType_of_iso_free' (R := (base k).ringCatSheaf) PUnit
    (coproductUniqueIso _ ≪≫
      (@asIso _ _ _ _ (pullbackUnitToUnit k) (isIso_pullbackUnitToUnit k)).symm ≪≫
        conormalIso k)

/-- The augmentation `k[x]/(x)^{n+1} → k` is surjective. -/
theorem aug_surjective (n : ℕ) : Function.Surjective (aug k n) :=
  fun c => ⟨algebraMap k _ c, aug_algebraMap k n c⟩

/-- `e : Spec k → Spec k[x]/(x)²` is a closed immersion. -/
instance isClosedImmersion_i1 : IsClosedImmersion (i1 k) :=
  IsClosedImmersion.spec_of_surjective _ (aug_surjective k 1)

/-- `ker(e)² = 0` on `X₁ = Spec k[x]/(x)²`. -/
theorem ker_i1_sq : (i1 k).ker ^ (1 + 1) = ⊥ := by
  ext V : 2
  rw [IdealSheafData.ideal_pow, Pi.pow_apply]
  change _ = (⊥ : Ideal Γ(T1 k, V))
  obtain ⟨V, hV⟩ := V
  rcases opens_cases k V with rfl | rfl
  · exact Subsingleton.elim _ _
  · rw [pow_two, eq_bot_iff]
    have key : ∀ a ∈ (i1 k).ker.ideal ⟨⊤, hV⟩, ∃ c,
        (Scheme.ΓSpecIso (CommRingCat.of (truncRing k 1))).hom a = xbar k 1 * c := by
      intro a ha
      rw [Scheme.Hom.ker_apply, RingHom.mem_ker] at ha
      refine exists_eq_xbar_mul k _ ?_
      rw [aug_hom_eq]
      erw [ha]
      exact map_zero _
    refine Ideal.mul_le.2 fun a ha b hb => ?_
    obtain ⟨c, hc⟩ := key a ha
    obtain ⟨d, hd⟩ := key b hb
    rw [Ideal.mem_bot]
    apply (Scheme.ΓSpecIso (CommRingCat.of (truncRing k 1))).commRingCatIsoToRingEquiv.injective
    change (Scheme.ΓSpecIso _).hom (a * b) = (Scheme.ΓSpecIso _).hom 0
    rw [map_mul, map_zero, hc, hd, mul_mul_mul_comm, ← pow_two, xbar_pow, zero_mul]

/-- The `1`-germ of the formal line over a field `k` (Goerss, Remark 3.24, `n = 1`, `t = 1`):
`π : Spec k[x]/(x)² → Spec k` with the zero section `e : x ↦ 0` is a `1`-germ of a formal Lie
variety: `π` affine, `e` a closed immersion, `ker(e)² = 0`, `ω_e ≅ O_S` free of rank one, and
`x` a local coordinate of order `1`. -/
theorem isFormalLieGerm_dualNumbers :
    (truncScheme k 1).hom.IsFormalLieGerm (zeroPt k 1).left 1 where
  section_comp := Over.w (zeroPt k 1)
  isAffineHom := inferInstanceAs (IsAffineHom (Spec.map (truncAlg k 1)))
  isClosedImmersion := isClosedImmersion_i1 k
  ker_pow_eq_bot := ker_i1_sq k
  isLocallyFree := (conormal_locallyFree k).1
  isFiniteType := (conormal_locallyFree k).2
  hasLocalCoordinates := hasLocalCoordinates_truncScheme 1

/-- The `1`-germ of the formal line over `ℚ`: `Spec ℚ[x]/(x)² → Spec ℚ` with its zero section
(Goerss, Remark 3.24, `A = ℚ`, `n = 1`, `t = 1`). -/
theorem isFormalLieGerm_dualNumbersRat :
    (truncScheme ℚ 1).hom.IsFormalLieGerm (zeroPt ℚ 1).left 1 :=
  isFormalLieGerm_dualNumbers ℚ

/-- A sheaf of modules isomorphic to the free module on `I ≃ Fin r` has local generators, free
on `I ≃ Fin r`. -/
theorem exists_localGenerators_of_iso_free {T : TopCat.{0}}
    {R : Sheaf (Opens.grothendieckTopology T) RingCat.{0}}
    {M : SheafOfModules.{0} R} (I : Type) (r : ℕ) (hI : Nonempty (I ≃ Fin r))
    (e : SheafOfModules.free (R := R) I ≅ M) :
    ∃ q : SheafOfModules.LocalGeneratorsData.{0} M, q.IsLocallyFreeData ∧
      ∀ i, Nonempty ((q.generators i).I ≃ Fin r) := by
  let q0 := (SheafOfModules.free.generatingSections (R := R) I).localGeneratorsData
  let q : M.LocalGeneratorsData :=
    { I := q0.I
      X := q0.X
      coversTop := q0.coversTop
      generators := fun x => (q0.generators x).ofEpi (e.hom.over (q0.X x)) }
  have h1 : q.IsLocallyFreeData := by
    constructor
    intro x
    have := SheafOfModules.LocalGeneratorsData.IsLocallyFreeData.isIso (q := q0) x
    have := Functor.map_isIso (SheafOfModules.overFunctor R (q0.X x)) e.hom
    exact isIso_ofEpi_π' (q0.generators x) (e.hom.over (q0.X x))
  exact ⟨q, h1, fun _ => hI⟩

/-- `ω_e ≅ O_S` for the zero section of `Spec k[x]/(x)²`: locally free of rank one. -/
theorem conormal_rankOne : (i1 k).conormalSheaf.IsLocallyFreeOfRank 1 :=
  exists_localGenerators_of_iso_free (R := (base k).ringCatSheaf) PUnit 1 ⟨Equiv.ofUnique _ _⟩
    (coproductUniqueIso _ ≪≫
      (@asIso _ _ _ _ (pullbackUnitToUnit k) (isIso_pullbackUnitToUnit k)).symm ≪≫
        conormalIso k)

section FormalGroupGa

/-- `ℤ[t]`, the coordinate ring of the affine line `A¹_ℤ`. -/
abbrev lineRing : CommRingCat.{0} := CommRingCat.of (Polynomial ℤ)

/-- `ℤ[t] → Γ(X, O_X)`, `t ↦ x`. -/
def lineHom {X : Scheme.{0}} (x : Γ(X, ⊤)) : lineRing ⟶ Γ(X, ⊤) :=
  CommRingCat.ofHom (Polynomial.eval₂RingHom (Int.castRingHom _) x)

/-- The morphism `X → A¹_ℤ` given by a global function. -/
def toLine {X : Scheme.{0}} (x : Γ(X, ⊤)) : X ⟶ Spec lineRing :=
  ΓSpec.adjunction.homEquiv X (op lineRing) (lineHom x).op

theorem appTop_toLine {X : Scheme.{0}} (x : Γ(X, ⊤)) :
    (Scheme.ΓSpecIso lineRing).inv ≫ (toLine x).appTop = lineHom x :=
  ΓSpecIso_inv_ΓSpec_adjunction_homEquiv _

/-- The global function given by a morphism `X → A¹_ℤ`. -/
def ofLine {X : Scheme.{0}} (t : X ⟶ Spec lineRing) : Γ(X, ⊤) :=
  ((Scheme.ΓSpecIso lineRing).inv ≫ t.appTop).hom Polynomial.X

theorem ofLine_toLine {X : Scheme.{0}} (x : Γ(X, ⊤)) : ofLine (toLine x) = x := by
  rw [ofLine, appTop_toLine]
  simp [lineHom]

theorem toLine_ofLine {X : Scheme.{0}} (t : X ⟶ Spec lineRing) : toLine (ofLine t) = t := by
  apply ext_to_Spec
  change (Scheme.ΓSpecIso lineRing).inv ≫ (toLine _).appTop =
    (Scheme.ΓSpecIso lineRing).inv ≫ t.appTop
  rw [appTop_toLine]
  ext1
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · rw [show (Polynomial.C a : Polynomial ℤ) = (a : Polynomial ℤ) from eq_intCast Polynomial.C a,
      map_intCast, map_intCast]
  · simp [ofLine, lineHom]

theorem ofLine_comp {X Y : Scheme.{0}} (g : Y ⟶ X) (t : X ⟶ Spec lineRing) :
    ofLine (g ≫ t) = g.appTop (ofLine t) := by
  rw [ofLine, ofLine, Scheme.Hom.comp_appTop]
  rfl

variable (S : Scheme.{0})

/-- The structure presheaf `U ↦ Γ(U, O_U)` on schemes over `S`. -/
def structPresheaf : (Over S)ᵒᵖ ⥤ Type where
  obj U := Γ(U.unop.left, ⊤)
  map g := TypeCat.ofHom fun f => g.unop.left.appTop f
  map_id U := by
    ext f
    simp
  map_comp f g := by
    ext a
    simp
    rfl

/-- `Γ(U, O_U) ≅ Hom(U, A¹_ℤ)`, naturally in `U` over `S`. -/
def structPresheafIso : structPresheaf S ≅ (Over.forget S).op ⋙ yoneda.obj (Spec lineRing) :=
  NatIso.ofComponents (fun U => Equiv.toIso
    { toFun := toLine
      invFun := ofLine
      left_inv := ofLine_toLine
      right_inv := toLine_ofLine }) (fun {U V} g => by
    ext x
    change toLine (g.unop.left.appTop x) = g.unop.left ≫ toLine x
    rw [← ofLine_toLine x, ← ofLine_comp, toLine_ofLine, toLine_ofLine])

theorem structPresheaf_isSheaf :
    Presieve.IsSheaf (Scheme.fpqcTopology.over S) (structPresheaf S) := by
  refine Presieve.isSheaf_iso _ (structPresheafIso S).symm ?_
  have h : Presheaf.IsSheaf Scheme.fpqcTopology (yoneda.obj (Spec lineRing)) :=
    (isSheaf_iff_isSheaf_of_type _ _).2
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)
  exact (isSheaf_iff_isSheaf_of_type _ _).1 (Sheaf.over ⟨_, h⟩ S).property

/-- The arrows of an fpqc covering sieve are jointly surjective. -/
theorem exists_of_mem_fpqc {X : Scheme.{0}} {R : Sieve X} (hR : R ∈ Scheme.fpqcTopology X)
    (x : X) : ∃ (Y : Scheme.{0}) (u : Y ⟶ X), R u ∧ x ∈ Set.range u := by
  have hR' : R ∈ Scheme.grothendieckTopology @Flat X :=
    Precoverage.toGrothendieck_mono propQCPrecoverage_le_precoverage _ hR
  obtain ⟨𝒰, h𝒰⟩ := exists_cover_of_mem_grothendieckTopology hR'
  obtain ⟨i, hi⟩ := ((Scheme.ofArrows_mem_precoverage_iff (P := @Flat)).1 𝒰.mem₀).1 x
  exact ⟨_, _, h𝒰 _ _ (Presieve.ofArrows.mk i), hi⟩

theorem structPresheaf_map_apply {U V : (Over S)ᵒᵖ} (g : U ⟶ V) (f : Γ(U.unop.left, ⊤)) :
    (structPresheaf S).map g f = g.unop.left.appTop f := rfl

/-- The locally nilpotent global functions on `X`: `f` with `D(f) = ∅`, i.e. vanishing at every
point (nilpotent on every affine open). -/
def locNil (X : Scheme.{0}) : AddSubgroup Γ(X, ⊤) where
  carrier := {f | X.basicOpen f = ⊥}
  add_mem' {a b} ha hb := by
    refine eq_bot_iff.mpr ((X.basicOpen_add_le a b).trans ?_)
    rw [Set.mem_ofPred_eq.mp ha, Set.mem_ofPred_eq.mp hb, sup_bot_eq]
  zero_mem' := X.basicOpen_zero ⊤
  neg_mem' {a} ha := by
    change X.basicOpen (-a) = ⊥
    rw [← neg_one_mul, Scheme.basicOpen_mul]
    exact eq_bot_iff.mpr (inf_le_right.trans (Set.mem_ofPred_eq.mp ha).le)

theorem mem_locNil {X : Scheme.{0}} (f : Γ(X, ⊤)) : f ∈ locNil X ↔ X.basicOpen f = ⊥ := Iff.rfl

theorem appTop_mem_locNil {X Y : Scheme.{0}} (g : Y ⟶ X) {f : Γ(X, ⊤)} (hf : f ∈ locNil X) :
    g.appTop f ∈ locNil Y := by
  rw [mem_locNil, ← Scheme.preimage_basicOpen_top, (mem_locNil f).mp hf]
  rfl

theorem mem_locNil_of_pow_eq_zero {X : Scheme.{0}} {f : Γ(X, ⊤)} {n : ℕ} (h : f ^ (n + 1) = 0) :
    f ∈ locNil X := by
  rw [mem_locNil, ← X.basicOpen_pow f n.succ_pos, h, Scheme.basicOpen_zero]

/-- The locally nilpotent functions as a subpresheaf of `U ↦ Γ(U, O_U)`. -/
def locNilSub : Subfunctor (structPresheaf S) where
  obj V := {f : Γ(V.unop.left, ⊤) | f ∈ locNil V.unop.left}
  map {_ V} g x h := show g.unop.left.appTop x ∈ locNil V.unop.left from appTop_mem_locNil _ h

variable {S}

theorem mem_locNil_of_mem_fpqc {U : Over S} (f : Γ(U.left, ⊤))
    (hf : (locNilSub S).sieveOfSection (U := op U) f ∈ (Scheme.fpqcTopology.over S) U) :
    f ∈ locNil U.left := by
  rw [GrothendieckTopology.mem_over_iff] at hf
  rw [mem_locNil, eq_bot_iff]
  intro x hx
  obtain ⟨Y, u, hu, y, rfl⟩ := exists_of_mem_fpqc hf x
  rw [Sieve.overEquiv_iff] at hu
  have h0 : u.appTop f ∈ locNil Y := hu
  have : y ∈ u ⁻¹ᵁ U.left.basicOpen f := hx
  rw [Scheme.preimage_basicOpen_top, (mem_locNil _).mp h0] at this
  exact this

variable (S)

/-- The additive map `g^* : Ĝ_a(U) → Ĝ_a(V)`. -/
def locNilMap {X Y : Scheme.{0}} (g : Y ⟶ X) : locNil X →+ locNil Y where
  toFun f := ⟨g.appTop f.1, appTop_mem_locNil g f.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a.1 b.1)

/-- The formal additive group `Ĝ_a` over `S`: `U ↦ {f ∈ Γ(U, O_U) | f locally nilpotent}`,
the colimit of `Spec O_S[x]/(x)^{n+1}` as an fpqc sheaf, with its additive group law. -/
def gaPresheaf : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{0} where
  obj U := AddCommGrpCat.of (locNil U.unop.left)
  map g := AddCommGrpCat.ofHom (locNilMap g.unop.left)
  map_id U := by
    ext f
    change (𝟙 U.unop.left : U.unop.left ⟶ _).appTop f.1 = f.1
    simp
  map_comp {U V W} f g := by
    ext a
    change (g.unop.left ≫ f.unop.left).appTop a.1 = g.unop.left.appTop (f.unop.left.appTop a.1)
    rw [Scheme.Hom.comp_appTop]
    rfl

theorem gaPresheaf_isSheaf : Presheaf.IsSheaf (Scheme.fpqcTopology.over S) (gaPresheaf S) := by
  refine Presheaf.isSheaf_of_isSheaf_comp _ _ (CategoryTheory.forget AddCommGrpCat.{0}) ?_
  rw [isSheaf_iff_isSheaf_of_type]
  have h := ((locNilSub S).isSheaf_iff (structPresheaf_isSheaf S)).mpr
    fun U f hf => mem_locNil_of_mem_fpqc (U := U.unop) f hf
  exact Presieve.isSheaf_iso _ (NatIso.ofComponents (fun U => Equiv.toIso
    { toFun := fun x => (⟨x.1, x.2⟩ : locNil U.unop.left)
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } : ∀ U, (locNilSub S).toFunctor.obj U ≅
        (gaPresheaf S ⋙ CategoryTheory.forget AddCommGrpCat.{0}).obj U) (fun _ => rfl)) h

/-- `Ĝ_a` over `S` as an fpqc sheaf of abelian groups. -/
def gaSheaf : Sheaf (Scheme.fpqcTopology.over S) AddCommGrpCat.{0} :=
  ⟨gaPresheaf S, gaPresheaf_isSheaf S⟩

/-- The underlying function of a section of `Ĝ_a`. -/
def gaVal {U : (Over S)ᵒᵖ} (a : (gaSheaf S).obj.obj U) : Γ(U.unop.left, ⊤) :=
  Subtype.val (p := fun f => f ∈ locNil U.unop.left) a

theorem gaVal_mem {U : (Over S)ᵒᵖ} (a : (gaSheaf S).obj.obj U) : gaVal S a ∈ locNil U.unop.left :=
  Subtype.property (p := fun f => f ∈ locNil U.unop.left) a

theorem gaVal_injective {U : (Over S)ᵒᵖ} {a b : (gaSheaf S).obj.obj U}
    (h : gaVal S a = gaVal S b) : a = b :=
  Subtype.ext (p := fun f => f ∈ locNil U.unop.left) h

/-- A section of `Ĝ_a` from a locally nilpotent function. -/
def gaMk {U : (Over S)ᵒᵖ} (f : Γ(U.unop.left, ⊤)) (hf : f ∈ locNil U.unop.left) :
    (gaSheaf S).obj.obj U :=
  (⟨f, hf⟩ : locNil U.unop.left)

theorem gaVal_mk {U : (Over S)ᵒᵖ} (f : Γ(U.unop.left, ⊤)) (hf : f ∈ locNil U.unop.left) :
    gaVal S (gaMk S f hf) = f := rfl

theorem gaVal_map {U V : (Over S)ᵒᵖ} (g : U ⟶ V) (a : (gaSheaf S).obj.obj U) :
    gaVal S (((gaSheaf S).obj ⋙ CategoryTheory.forget _).map g a) =
      g.unop.left.appTop (gaVal S a) := rfl

/-- The zero section `e = 0 : S → Ĝ_a`. -/
abbrev gaZero := AlgebraicGeometry.Scheme.zeroSection (gaSheaf S).obj

theorem gaVal_zero {U : (Over S)ᵒᵖ} (x) : gaVal S ((gaZero S).app U x) = 0 := rfl

variable {k}

theorem mem_range_gaZero {U : (Over (base k))ᵒᵖ} (a : (gaSheaf (base k)).obj.obj U) :
    a ∈ (Subfunctor.range (gaZero (base k))).obj U ↔ gaVal _ a = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    rfl
  · intro ha
    exact ⟨Over.homMk U.unop.hom (by simp), gaVal_injective _ ha.symm⟩

/-- `Xₙ = Inf^n_S(Ĝ_a)` is `{f | f^{n+1} = 0}`. -/
theorem ga_mem_infinitesimalNeighborhood_iff (n : ℕ) {U : (Over (base k))ᵒᵖ}
    (a : ((gaSheaf (base k)).obj ⋙ CategoryTheory.forget _).obj U) :
    a ∈ ((Subfunctor.range (gaZero (base k))).infinitesimalNeighborhood n).obj U ↔
      gaVal _ a ^ (n + 1) = 0 := by
  constructor
  · intro ha
    simp only [Subfunctor.infinitesimalNeighborhood, Subfunctor.iSup_obj, Set.mem_iUnion] at ha
    obtain ⟨U', a', hcov, g, rfl⟩ := ha
    suffices h : gaVal _ a' ^ (n + 1) = 0 by
      rw [gaVal_map, ← map_pow, h, map_zero]
    refine eq_zero_of_mem_fpqc hcov _ ?_
    rintro V f ⟨W, h, f', ⟨J, hJ, hmem⟩, rfl⟩
    rw [mem_range_gaZero, gaVal_map] at hmem
    have hb : (f'.left.appTop.hom (gaVal _ a')) ^ (n + 1) = 0 := by
      refine eq_zero_of_forall_affine _ fun V' => ?_
      have hV' := (subschemeι_app_eq_zero_iff J ⊤ _).mp hmem V' le_top
      have hm : W.left.presheaf.map (homOfLE le_top : (V' : W.left.Opens) ⟶ ⊤).op
          ((f'.left.appTop.hom (gaVal _ a')) ^ (n + 1)) ∈ (J ^ (n + 1)).ideal V' := by
        rw [map_pow, IdealSheafData.ideal_pow, Pi.pow_apply]
        exact Ideal.pow_mem_pow hV' _
      rw [hJ] at hm
      exact hm
    simp only [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    change h.left.appTop.hom (f'.left.appTop.hom (gaVal _ a' ^ (n + 1))) = 0
    rw [map_pow f'.left.appTop.hom, hb, map_zero]
  · intro ha
    let J : U.unop.left.IdealSheafData := IdealSheafData.ofIdealTop (Ideal.span {gaVal _ a})
    have hJ : J ^ (n + 1) = ⊥ := by
      ext V : 2
      rw [IdealSheafData.ideal_pow, Pi.pow_apply, IdealSheafData.ofIdealTop_ideal, ← Ideal.map_pow,
        Ideal.span_singleton_pow, ha, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.map_bot]
      rfl
    refine (le_iSup₂_of_le U a (le_iSup_of_le (f := fun _ => Subfunctor.ofSection a) ?_
      le_rfl) : Subfunctor.ofSection a ≤ _) U (Subfunctor.mem_ofSection_obj a)
    refine GrothendieckTopology.superset_covering _ ?_ (GrothendieckTopology.top_mem _ U.unop)
    rw [top_le_iff, ← Sieve.id_mem_iff_eq_top]
    refine ⟨_, 𝟙 _, 𝟙 _, ⟨J, hJ, ?_⟩, Category.id_comp _⟩
    rw [mem_range_gaZero, gaVal_map]
    change J.subschemeι.app ⊤ ((𝟙 U.unop.left : U.unop.left ⟶ _).appTop.hom (gaVal _ a)) = 0
    rw [Scheme.Hom.id_appTop, CommRingCat.id_apply, subschemeι_app_eq_zero_iff]
    intro V _
    exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)

variable (k) in
/-- `Xₙ = Inf^n_S(Ĝ_a)` is represented by `Spec k[x]/(x)^{n+1}`. -/
def gaTruncRepresentableBy (n : ℕ) :
    ((Subfunctor.range (gaZero (base k))).infinitesimalNeighborhood n).toFunctor.RepresentableBy
      (truncScheme k n) where
  homEquiv {U} :=
    { toFun g := ⟨gaMk _ (ptOf g) (mem_locNil_of_pow_eq_zero (ptOf_pow g)),
        (ga_mem_infinitesimalNeighborhood_iff n _).mpr (ptOf_pow g)⟩
      invFun a := homOfPt U (gaVal _ a.1) ((ga_mem_infinitesimalNeighborhood_iff n _).mp a.2)
      left_inv g := homOfPt_ptOf g
      right_inv a := Subtype.ext (gaVal_injective _ (ptOf_homOfPt _ _ _)) }
  homEquiv_comp f g := by
    apply Subtype.ext
    apply gaVal_injective
    change ptOf (f ≫ g) = f.left.appTop.hom (ptOf g)
    simp [ptOf]
    rfl

theorem ga_homEquiv_zeroPt (n : ℕ) :
    ((gaTruncRepresentableBy k n).homEquiv (zeroPt k n)).1 = (gaZero (base k)).app _ (𝟙 _) :=
  gaVal_injective _ (ptOf_zeroPt n)

theorem isIndInfinitesimal_ga : IsIndInfinitesimal (gaZero (base k)) := by
  intro U a
  rw [GrothendieckTopology.mem_over_iff]
  refine GrothendieckTopology.superset_covering _ ?_
    (zariskiTopology_le_fpqcTopology _ (U.unop.left.affineCover.mem_grothendieckTopology))
  rw [Sieve.ofArrows, Sieve.generate_le_iff]
  rintro _ _ ⟨i⟩
  rw [Sieve.overEquiv_iff]
  have hn : IsNilpotent ((U.unop.left.affineCover.f i).appTop (gaVal _ a)) :=
    (Scheme.isNilpotent_iff_basicOpen_eq_bot _).mpr (appTop_mem_locNil _ (gaVal_mem _ a))
  obtain ⟨m, hm⟩ := hn
  change ((gaSheaf (base k)).obj ⋙ CategoryTheory.forget _).map _ a ∈ _
  rw [Subfunctor.iSup_obj, Set.mem_iUnion]
  exact ⟨m, (ga_mem_infinitesimalNeighborhood_iff m _).mpr (by
    rw [gaVal_map, pow_succ]
    change (U.unop.left.affineCover.f i).appTop (gaVal _ a) ^ m * _ = 0
    rw [hm, zero_mul])⟩

section GenConormal

variable {T : Scheme.{0}} (i : base k ⟶ T) (ε : Γ(T, ⊤))

/-- What the conormal computation of a section `i : Spec k → T` uses: `ε` generates `ker i^♯`
and `ε² = 0`, with annihilator `ker i^♯` (`T ≅ Spec k[x]/(x)²`, `ε ↔ x`). -/
structure DualData : Prop where
  app_eps : i.appTop ε = 0
  eps_mul_eps : ε * ε = 0
  exists_eq_mul : ∀ x, i.appTop x = 0 → ∃ c, x = ε * c
  app_eq_zero : ∀ c, c * ε = 0 → i.appTop c = 0

variable {i ε} [QuasiCompact i]

theorem DualData.subschemeι_appTop (hD : DualData i ε) : i.ker.subschemeι.app ⊤ ε = 0 := by
  refine (subschemeι_app_eq_zero_iff _ ⊤ _).mpr fun V _ => ?_
  rw [Scheme.Hom.ker_apply, RingHom.mem_ker, ← CommRingCat.comp_apply, Scheme.Hom.naturality,
    CommRingCat.comp_apply]
  erw [hD.app_eps]
  exact map_zero _

/-- `O_T → ℐ`, `1 ↦ ε`. -/
def DualData.idealπ (hD : DualData i ε) : unitMod T ⟶ i.ker.idealModule :=
  kernel.lift _ (mulSection ε) (mulSection_comp_eq_zero i.ker.subschemeι _ hD.subschemeι_appTop _)

variable (i) in
/-- `ℐ ⊆ O_T`. -/
abbrev idealι' : i.ker.idealModule ⟶ unitMod T := kernel.ι _

instance mono_idealι' : Mono (idealι' i) := inferInstanceAs (Mono (kernel.ι
  (SheafOfModules.unitToPushforwardObjUnit i.ker.subschemeι.toRingCatSheafHom)))

theorem DualData.idealπ_ι (hD : DualData i ε) : hD.idealπ ≫ idealι' i = mulSection ε :=
  kernel.lift_ι _ _ _

theorem DualData.mulSection_comp_idealπ (hD : DualData i ε) : mulSection ε ≫ hD.idealπ = 0 := by
  rw [← cancel_mono (idealι' i), Category.assoc, hD.idealπ_ι, zero_comp]
  exact mulSection_comp_mulSection _ _ hD.eps_mul_eps

theorem opens_cases_of_subsingleton [Subsingleton T] (W : T.Opens) : W = ⊥ ∨ W = ⊤ := by
  rcases (W : Set T).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · exact Or.inl (TopologicalSpace.Opens.ext (by rw [h, TopologicalSpace.Opens.coe_bot]))
  · refine Or.inr (TopologicalSpace.Opens.ext ?_)
    rw [TopologicalSpace.Opens.coe_top]
    exact Set.eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx

theorem app_top_eq_zero_of_subschemeι' [IsAffine T] (x : Γ(T, ⊤))
    (h : i.ker.subschemeι.app ⊤ x = 0) : i.app ⊤ x = 0 := by
  have := (subschemeι_app_eq_zero_iff _ ⊤ x).mp h ⟨⊤, isAffineOpen_top _⟩ le_rfl
  rw [Scheme.Hom.ker_apply, RingHom.mem_ker] at this
  convert this using 2
  exact (res_top_top x).symm

variable [Subsingleton T] [IsAffine T]

theorem DualData.epi_idealπ (hD : DualData i ε) : Epi hD.idealπ := by
  have hsurj : ∀ W : T.Opensᵒᵖ, Function.Surjective
      (((SheafOfModules.forget _).map hD.idealπ).app W) := by
    intro W y
    have : Mono ((SheafOfModules.forget T.ringCatSheaf).map (idealι' i)) :=
      inferInstanceAs (Mono ((SheafOfModules.forget _).map (kernel.ι
        (SheafOfModules.unitToPushforwardObjUnit i.ker.subschemeι.toRingCatSheafHom))))
    have hinj := PresheafOfModules.injective_of_mono ((SheafOfModules.forget _).map
      (idealι' i)) W
    induction W using Opposite.rec with | op W => ?_
    rcases opens_cases_of_subsingleton W with rfl | rfl
    · exact ⟨0, hinj (Subsingleton.elim (α := Γ(T, ⊥)) _ _)⟩
    · let x : Γ(T, ⊤) := (idealι' i).val.app (op ⊤) y
      have hx0 : i.ker.subschemeι.app ⊤ x = 0 := congrArg (fun g => g.val.app (op ⊤) y)
        (kernel.condition (SheafOfModules.unitToPushforwardObjUnit
          i.ker.subschemeι.toRingCatSheafHom))
      obtain ⟨c, hc⟩ := hD.exists_eq_mul x (app_top_eq_zero_of_subschemeι' x hx0)
      refine ⟨c, hinj ?_⟩
      change (hD.idealπ ≫ idealι' i).val.app (op ⊤) _ = x
      rw [hD.idealπ_ι, mulSection_app]
      erw [res_top_top]
      rw [mul_comm, ← hc]
  have : Epi ((SheafOfModules.forget _).map hD.idealπ) :=
    PresheafOfModules.epi_of_surjective hsurj
  exact (SheafOfModules.forget _).epi_of_epi_map this

omit [IsAffine T] in
theorem DualData.kernel_comp_eq_zero (hD : DualData i ε) {Z : T.Modules} (g : unitMod T ⟶ Z)
    (hg : mulSection ε ≫ g = 0) : kernel.ι hD.idealπ ≫ g = 0 := by
  apply SheafOfModules.hom_ext
  ext W z
  let c := (kernel.ι hD.idealπ).val.app W z
  have hc0 : hD.idealπ.val.app W c = 0 := congrArg (fun h => h.val.app W z)
    (kernel.condition hD.idealπ)
  have hc1 : (show Γ(T, W.unop) from c) *
      T.presheaf.map (homOfLE le_top : W.unop ⟶ ⊤).op ε = 0 := by
    refine (mulSection_app ε W c).symm.trans ?_
    refine (congrArg (fun h => h.val.app W c) hD.idealπ_ι).symm.trans ?_
    change (idealι' i).val.app W (hD.idealπ.val.app W c) = 0
    erw [hc0]
    exact map_zero _
  change g.val.app W c = 0
  induction W using Opposite.rec with | op W => ?_
  rcases opens_cases_of_subsingleton W with rfl | rfl
  · rw [Subsingleton.elim (α := Γ(T, ⊥)) c 0]
    exact map_zero _
  · erw [res_top_top] at hc1
    let c' : Γ(T, ⊤) := c
    change g.val.app (op ⊤) c' = 0
    change c' * ε = 0 at hc1
    obtain ⟨d, hd⟩ := hD.exists_eq_mul c' (hD.app_eq_zero c' hc1)
    have hcd : c' = (mulSection ε).val.app (op ⊤) d := by
      rw [mulSection_app]
      erw [res_top_top]
      rw [mul_comm, ← hd]
    rw [hcd]
    change (mulSection ε ≫ g).val.app (op ⊤) _ = 0
    rw [hg]
    rfl

/-- `ℐ = coker(ε : O_T → O_T)`. -/
def DualData.idealIsColimit (hD : DualData i ε) :
    IsColimit (CokernelCofork.ofπ hD.idealπ hD.mulSection_comp_idealπ) :=
  haveI := hD.epi_idealπ
  CokernelCofork.IsColimit.ofπ _ _
    (fun g hg => Abelian.epiDesc hD.idealπ g (hD.kernel_comp_eq_zero g hg))
    (fun g hg => Abelian.comp_epiDesc _ _ _)
    (fun g hg m hm => by rw [← cancel_epi hD.idealπ, hm, Abelian.comp_epiDesc])

omit [QuasiCompact i] [Subsingleton T] [IsAffine T] in
theorem DualData.pullback_map_mulSection (hD : DualData i ε) :
    (Scheme.Modules.pullback i).map (mulSection ε) = 0 := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Adjunction.unit_naturality,
    Functor.map_zero, comp_zero]
  exact mulSection_comp_eq_zero i _ hD.app_eps _

/-- `i^* O_T ≅ ω_i = i^* ℐ`. -/
def DualData.conormalIso (hD : DualData i ε) :
    (Scheme.Modules.pullback i).obj (unitMod T) ≅ i.conormalSheaf :=
  @asIso _ _ _ _ ((Scheme.Modules.pullback i).map hD.idealπ)
    (CokernelCofork.IsColimit.isIso_π _
      (CokernelCofork.mapIsColimit _ hD.idealIsColimit (Scheme.Modules.pullback i))
      hD.pullback_map_mulSection)

omit [QuasiCompact i] [IsAffine T] in
theorem final_opensMap_of_subsingleton : (TopologicalSpace.Opens.map i.base).Final := by
  have ho : IsOpenMap i.base := fun U _ => by
    rcases (i.base '' U).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · rw [h]
      exact isOpen_empty
    · convert isOpen_univ
      exact Set.eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx
  exact Functor.final_of_adjunction ho.adjunction

variable (i) in
/-- `i^* O_T → O_S`, adjoint to `O_T → i_* O_S`. -/
def pullbackUnitToUnit' : (Scheme.Modules.pullback i).obj (unitMod T) ⟶ unitMod (base k) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _).symm
    (SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom)

omit [QuasiCompact i] [IsAffine T] in
theorem isIso_pullbackUnitToUnit' : IsIso (pullbackUnitToUnit' i) := by
  have := final_opensMap_of_subsingleton (i := i)
  rw [isIso_iff_coyoneda_map_bijective]
  intro M
  rw [← ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _).bijective.of_comp_iff']
  refine ((SheafOfModules.unitHomEquiv
    ((Scheme.Modules.pushforward i).obj M)).bijective.of_comp_iff' _).mp ?_
  have key : (SheafOfModules.unitHomEquiv ((Scheme.Modules.pushforward i).obj M)) ∘
      ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _) ∘
        (fun x => pullbackUnitToUnit' i ≫ x) =
      (SheafOfModules.pushforwardSections i.toRingCatSheafHom) ∘
        (SheafOfModules.unitHomEquiv M) := by
    funext f
    refine Eq.trans ?_
      (SheafOfModules.pushforwardSections_unitHomEquiv i.toRingCatSheafHom f).symm
    refine congrArg (SheafOfModules.unitHomEquiv _) (((Scheme.Modules.pullbackPushforwardAdjunction
      i).homEquiv_naturality_right _ _).trans ?_)
    exact congrArg (fun g => g ≫ (Scheme.Modules.pushforward i).map f)
      (Equiv.apply_symm_apply _ _)
  have hb := (SheafOfModules.bijective_pushforwardSections i.toRingCatSheafHom M).comp
    (SheafOfModules.unitHomEquiv M).bijective
  rw [← key] at hb
  exact hb

/-- `ω_i ≅ O_S`: locally free of rank one. -/
theorem DualData.conormal_rankOne (hD : DualData i ε) : i.conormalSheaf.IsLocallyFreeOfRank 1 :=
  exists_localGenerators_of_iso_free (R := (base k).ringCatSheaf) PUnit 1 ⟨Equiv.ofUnique _ _⟩
    (coproductUniqueIso _ ≪≫
      (@asIso _ _ _ _ (pullbackUnitToUnit' i) isIso_pullbackUnitToUnit').symm ≪≫
        hD.conormalIso)

end GenConormal

variable (k) in
/-- A section `i : Spec k → T` with `i ≫ q = e` for an isomorphism `q : T ≅ Spec k[x]/(x)²` has
the data of the conormal computation, with `ε = q^♯ x`. -/
theorem dualData_of_iso {T : Scheme.{0}} (i : base k ⟶ T) (q : T ⟶ T1 k) [IsIso q]
    (h : i ≫ q = i1 k) : DualData i (q.appTop (eps k)) := by
  have hcomp : ∀ y, i.appTop (q.appTop y) = (i1 k).appTop y := fun y => by
    rw [← h, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  have hl : ∀ y, (inv q).appTop (q.appTop y) = y := fun y => by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, IsIso.inv_hom_id, Scheme.Hom.id_appTop,
      CommRingCat.id_apply]
  have hr : ∀ x, q.appTop ((inv q).appTop x) = x := fun x => by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, IsIso.hom_inv_id, Scheme.Hom.id_appTop,
      CommRingCat.id_apply]
  let e := Scheme.ΓSpecIso (CommRingCat.of (truncRing k 1))
  have hy : ∀ y, (i1 k).appTop y = 0 → ∃ c, y = eps k * c := fun y hy => by
    have ha : aug k 1 (e.hom y) = 0 := by
      rw [aug_hom_eq]
      erw [hy]
      exact map_zero _
    obtain ⟨c, hc⟩ := exists_eq_xbar_mul k _ ha
    refine ⟨e.inv c, ?_⟩
    rw [eps, ← map_mul, ← hc]
    exact (e.hom_inv_id_apply y).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hcomp]
    exact i1_appTop_eps k
  · rw [← map_mul, eps_mul_eps, map_zero]
  · intro x hx
    obtain ⟨y, rfl⟩ : ∃ y, q.appTop y = x := ⟨_, hr x⟩
    obtain ⟨c, rfl⟩ := hy y ((hcomp y).symm.trans hx)
    exact ⟨q.appTop c, map_mul _ _ _⟩
  · intro x hx
    obtain ⟨y, rfl⟩ : ∃ y, q.appTop y = x := ⟨_, hr x⟩
    rw [← map_mul] at hx
    have hy0 : y * eps k = 0 := by rw [← hl (y * eps k), hx, map_zero]
    rw [hcomp]
    have ha : aug k 1 (e.hom y) = 0 := by
      refine aug_eq_zero_of_xbar_mul k _ ?_
      have : e.hom (y * eps k) = 0 := by rw [hy0, map_zero]
      rw [map_mul, eps, e.inv_hom_id_apply, mul_comm] at this
      exact this
    rw [aug_hom_eq] at ha
    exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).hom).1
      (ha.trans (map_zero _).symm)

variable (k) in
/-- `ω_G` of `Ĝ_a` is locally free of rank one for every representation of `G₁`: any
`(T, s)` representing `Inf¹_S(Ĝ_a)` is isomorphic to `(Spec k[x]/(x)², 0)`. -/
theorem ga_conormal_rank_one {T : Over (base k)}
    (r : Functor.RepresentableBy
      ((Subfunctor.range (gaZero (base k))).infinitesimalNeighborhood 1).toFunctor T)
    (s : Over.mk (𝟙 (base k)) ⟶ T)
    (hs : (r.homEquiv s).1 = (gaZero (base k)).app _ (𝟙 _)) :
    (conormalSheafOfSection _ r s hs).IsLocallyFreeOfRank 1 := by
  let r0 := gaTruncRepresentableBy k 1
  let f : T ⟶ truncScheme k 1 := r0.homEquiv.symm (r.homEquiv (𝟙 T))
  let g : truncScheme k 1 ⟶ T := r.homEquiv.symm (r0.homEquiv (𝟙 _))
  have kf : ∀ {Z} (u : Z ⟶ T), r0.homEquiv (u ≫ f) = r.homEquiv u := fun u => by
    rw [Functor.RepresentableBy.homEquiv_comp, Equiv.apply_symm_apply,
      ← Functor.RepresentableBy.homEquiv_comp, Category.comp_id]
  have kg : ∀ {Z} (u : Z ⟶ truncScheme k 1), r.homEquiv (u ≫ g) = r0.homEquiv u := fun u => by
    rw [Functor.RepresentableBy.homEquiv_comp, Equiv.apply_symm_apply,
      ← Functor.RepresentableBy.homEquiv_comp, Category.comp_id]
  let φ : T ≅ truncScheme k 1 :=
    { hom := f
      inv := g
      hom_inv_id := r.homEquiv.injective (by rw [kg, ← Category.id_comp f, kf])
      inv_hom_id := r0.homEquiv.injective (by rw [kf, ← Category.id_comp g, kg]) }
  have hφ : s ≫ φ.hom = zeroPt k 1 := r0.homEquiv.injective
    ((kf s).trans (Subtype.ext (hs.trans (ga_homEquiv_zeroPt 1).symm)))
  obtain ⟨ψ, hq⟩ : ∃ ψ : T.left ≅ T1 k, s.left ≫ ψ.hom = i1 k :=
    ⟨(Over.forget _).mapIso φ, congrArg CommaMorphism.left hφ⟩
  have hs' : s.left = i1 k ≫ ψ.inv := (Iso.eq_comp_inv ψ).mpr hq
  have : QuasiCompact s.left := by
    rw [hs']
    infer_instance
  have : IsAffine T.left := IsAffine.of_isIso ψ.hom
  have : Subsingleton T.left := by
    have hinj := (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso ψ)).injective
    exact ⟨fun a b => hinj (Subsingleton.elim (α := T1 k) _ _)⟩
  exact (dualData_of_iso k s.left ψ.hom hq).conormal_rankOne

variable (k) in
/-- The formal additive group `Ĝ_a = Spf k[[x]]` over `Spec k` (Goerss, *Quasi-coherent sheaves on
the moduli stack of formal groups*, Def. 2.2 and Rem. 1.31): the fpqc sheaf of locally nilpotent
functions `U ↦ {f ∈ Γ(U, O_U) | D(f) = ∅}` under addition, pointed at `0`. It is a formal Lie
variety with `Xₙ = Spec k[x]/(x)^{n+1}` and `ω ≅ O_S` free of rank one. -/
def formalGroup_ga : (base k).FormalGroup where
  sheaf := gaSheaf (base k)
  isFormalLieVariety :=
    { isIndInfinitesimal := isIndInfinitesimal_ga
      exists_rep := ⟨truncScheme k, gaTruncRepresentableBy k, zeroPt k, ga_homEquiv_zeroPt,
        fun n => (inferInstance : IsAffineHom (Spec.map (truncAlg k n))),
        (conormal_locallyFree k).1, (conormal_locallyFree k).2, hasLocalCoordinates_truncScheme⟩ }
  conormal_rank_one r s hs := ga_conormal_rank_one k r s hs

/-- The formal additive group `Ĝ_a = Spf ℚ[[x]]` over `Spec ℚ` (Goerss, Def. 2.2; the formal
group of the additive formal group law `F(x, y) = x + y`): the fpqc sheaf of locally nilpotent
functions under addition. -/
def formalGroup_gaRat : (base ℚ).FormalGroup :=
  formalGroup_ga ℚ

end FormalGroupGa

/-- `ℤ[ε]`, with `ℤ` lifted to universe `0`. -/
abbrev dualRing : CommRingCat.{0} := CommRingCat.of (DualNumber (ULift.{0} ℤ))

/-- The function `ε` on `Spec ℤ[ε]`. -/
def epsΓ : Γ(Spec dualRing, ⊤) := (Scheme.ΓSpecIso dualRing).inv DualNumber.eps

theorem ulift_ringHom_ext {R : Type*} [Ring R] (f g : ULift.{0} ℤ →+* R) : f = g := by
  have h := RingHom.ext_int (f.comp ULift.ringEquiv.symm.toRingHom)
    (g.comp ULift.ringEquiv.symm.toRingHom)
  ext x
  exact congrArg (fun φ : ℤ →+* R => φ x.down) h

/-- Ring maps out of `ℤ[ε]` agree once they agree on `ε`. -/
theorem dualRing_hom_ext {B : CommRingCat.{0}} {f g : dualRing ⟶ B}
    (h : f.hom DualNumber.eps = g.hom DualNumber.eps) : f = g := by
  ext1
  exact DualNumber.ringHom_ext (ulift_ringHom_ext _ _) h

/-- Ring maps out of `Γ(Spec ℤ, ⊤)` agree. -/
theorem specZ_hom_ext {B : CommRingCat.{0}} (f g : Γ(Spec (CommRingCat.of ℤ), ⊤) ⟶ B) :
    f = g := by
  rw [← cancel_epi (Scheme.ΓSpecIso (CommRingCat.of ℤ)).inv]
  ext1
  exact RingHom.ext_int _ _

/-- Ring maps out of `Γ(Spec ℤ[ε], ⊤)` agree once they agree on `ε`. -/
theorem specDual_hom_ext {B : CommRingCat.{0}} {f g : Γ(Spec dualRing, ⊤) ⟶ B}
    (h : f.hom epsΓ = g.hom epsΓ) : f = g := by
  rw [← cancel_epi (Scheme.ΓSpecIso dualRing).inv]
  exact dualRing_hom_ext h

/-- The ring map `ℤ[ε] → A[ε]`. -/
def dualMap (A : Type) [CommRing A] : DualNumber (ULift.{0} ℤ) →+* DualNumber A :=
  letI : Algebra (ULift.{0} ℤ) (DualNumber A) :=
    RingHom.toAlgebra' ((Int.castRingHom _).comp ULift.ringEquiv.toRingHom) fun _ _ =>
      Commute.all _ _
  (DualNumber.lift ⟨(Algebra.ofId _ _, DualNumber.eps), DualNumber.eps_mul_eps,
    fun _ => Commute.all _ _⟩).toRingHom

theorem dualMap_eps (A : Type) [CommRing A] : dualMap A DualNumber.eps = DualNumber.eps := by
  simp [dualMap]

/-- The ring map `A[ε] → B`, `a + bε ↦ f a + f b · e`, for `e² = 0`. -/
def dualLift {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (e : B) (he : e * e = 0) :
    DualNumber A →+* B :=
  letI : Algebra A B := f.toAlgebra
  (DualNumber.lift ⟨(Algebra.ofId _ _, e), he, fun _ => Commute.all _ _⟩).toRingHom

theorem dualLift_apply {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (e : B)
    (he : e * e = 0) (x : DualNumber A) :
    dualLift f e he x = f x.fst + f x.snd * e := by
  simp [dualLift, DualNumber.lift_apply_apply, Algebra.ofId_apply, RingHom.algebraMap_toAlgebra]

/-- Over an affine `V`, `Γ(V ×_ℤ Spec ℤ[ε]) = Γ(V)[ε]`: every section is `a + bε`, uniquely. -/
theorem bijective_of_isPullback {W V : Scheme.{0}} [IsAffine V] (fst : W ⟶ V)
    (snd : W ⟶ Spec dualRing)
    (h : IsPullback fst snd (specZIsTerminal.from V) (specZIsTerminal.from _)) :
    Function.Bijective (fun ab : Γ(V, ⊤) × Γ(V, ⊤) =>
      fst.appTop ab.1 + fst.appTop ab.2 * snd.appTop epsΓ) := by
  have hpo := isPushout_appTop_of_isPullback h
  have he : snd.appTop epsΓ * snd.appTop epsΓ = 0 := by
    rw [← map_mul, epsΓ, ← map_mul, DualNumber.eps_mul_eps, map_zero, map_zero]
  let inl' : Γ(V, ⊤) ⟶ CommRingCat.of (DualNumber Γ(V, ⊤)) :=
    CommRingCat.ofHom (TrivSqZeroExt.inlHom _ _)
  let inr' : Γ(Spec dualRing, ⊤) ⟶ CommRingCat.of (DualNumber Γ(V, ⊤)) :=
    (Scheme.ΓSpecIso dualRing).hom ≫ CommRingCat.ofHom (dualMap _)
  let ψ := hpo.desc inl' inr' (specZ_hom_ext _ _)
  have hψl : ∀ a, ψ.hom (fst.appTop a) = TrivSqZeroExt.inl a := fun a =>
    congrArg (fun φ => φ.hom a) (hpo.inl_desc inl' inr' (specZ_hom_ext _ _))
  have hψe : ψ.hom (snd.appTop epsΓ) = DualNumber.eps := by
    have := congrArg (fun φ => φ.hom epsΓ) (hpo.inr_desc inl' inr' (specZ_hom_ext _ _))
    refine this.trans ?_
    simp [inr', epsΓ, dualMap_eps]
  let θ : CommRingCat.of (DualNumber Γ(V, ⊤)) ⟶ Γ(W, ⊤) :=
    CommRingCat.ofHom (dualLift fst.appTop.hom _ he)
  have hθψ : ψ ≫ θ = 𝟙 _ := by
    refine hpo.hom_ext ?_ ?_
    · ext a
      simp [θ, hψl, dualLift_apply]
    · refine specDual_hom_ext ?_
      simp [θ, hψe, dualLift_apply]
  constructor
  · intro ab cd hab
    have h1 := congrArg ψ.hom hab
    simp only [map_add, map_mul, hψl, hψe] at h1
    have h2 := congrArg TrivSqZeroExt.fst h1
    have h3 := congrArg TrivSqZeroExt.snd h1
    simp at h2 h3
    exact Prod.ext h2 h3
  · intro x
    refine ⟨((ψ.hom x).fst, (ψ.hom x).snd), ?_⟩
    have := congrArg (fun φ => φ.hom x) hθψ
    simpa [θ, dualLift_apply] using this

section Glue

/-- Restricting twice is restricting once. -/
theorem res_res {Y : Scheme.{0}} {A B C : Y.Opens} (i : op A ⟶ op B) (j : op B ⟶ op C)
    (k : op A ⟶ op C) (x : Γ(Y, A)) :
    Y.presheaf.map j (Y.presheaf.map i x) = Y.presheaf.map k x := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

variable {X P : Scheme.{0}} (p : P ⟶ X) (r : P ⟶ Spec dualRing)

/-- Sections on `X` are determined by their restrictions to affine opens. -/
theorem eq_of_affine {W : X.Opens} {s t : Γ(X, W)}
    (h : ∀ V : X.affineOpens, ∀ hV : (V : X.Opens) ≤ W,
      X.presheaf.map (homOfLE hV).op s = X.presheaf.map (homOfLE hV).op t) : s = t := by
  refine TopCat.Presheaf.section_ext X.sheaf W s t fun x hx => ?_
  obtain ⟨V, hV, hxV, hVW⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp (isBasis_affineOpens X)) hx
  have h1 := X.presheaf.germ_res_apply (homOfLE hVW) x hxV s
  have h2 := X.presheaf.germ_res_apply (homOfLE hVW) x hxV t
  change X.presheaf.germ W x hx s = X.presheaf.germ W x hx t
  rw [← h1, ← h2, h ⟨V, hV⟩ hVW]

/-- Sections on `p⁻¹X` are determined by their restrictions to `p⁻¹V`, `V` affine. -/
theorem eq_of_preimage_affine {s t : Γ(P, p ⁻¹ᵁ ⊤)}
    (h : ∀ V : X.affineOpens, P.presheaf.map ((TopologicalSpace.Opens.map p.base).map
      (homOfLE (le_top : (V : X.Opens) ≤ ⊤))).op s =
      P.presheaf.map ((TopologicalSpace.Opens.map p.base).map
        (homOfLE (le_top : (V : X.Opens) ≤ ⊤))).op t) :
    s = t := by
  refine TopCat.Presheaf.section_ext P.sheaf _ s t fun y hy => ?_
  obtain ⟨V, hV, hxV, -⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp (isBasis_affineOpens X))
      (show p y ∈ (⊤ : X.Opens) from trivial)
  have h1 := P.presheaf.germ_res_apply ((TopologicalSpace.Opens.map p.base).map
    (homOfLE (le_top : V ≤ ⊤))) y hxV s
  have h2 := P.presheaf.germ_res_apply ((TopologicalSpace.Opens.map p.base).map
    (homOfLE (le_top : V ≤ ⊤))) y hxV t
  change P.presheaf.germ _ y hy s = P.presheaf.germ _ y hy t
  rw [← h1, ← h2, h ⟨V, hV⟩]

/-- `(a, b) ↦ p^*a + p^*b · ε` over an open `W` of `X`, `ε = r^*ε`. -/
def dualSum (W : X.Opens) (ab : Γ(X, W) × Γ(X, W)) : Γ(P, p ⁻¹ᵁ W) :=
  p.app W ab.1 + p.app W ab.2 * P.presheaf.map (homOfLE le_top).op (r.appTop epsΓ)

theorem dualSum_res {W W' : X.Opens} (h : W' ≤ W) (ab : Γ(X, W) × Γ(X, W)) :
    dualSum p r W' (X.presheaf.map (homOfLE h).op ab.1, X.presheaf.map (homOfLE h).op ab.2) =
      P.presheaf.map ((TopologicalSpace.Opens.map p.base).map (homOfLE h)).op
        (dualSum p r W ab) := by
  have hn : ∀ c : Γ(X, W), p.app W' (X.presheaf.map (homOfLE h).op c) =
      P.presheaf.map ((TopologicalSpace.Opens.map p.base).map (homOfLE h)).op (p.app W c) :=
    fun c => congrArg (fun φ => φ.hom c) (p.naturality (homOfLE h).op)
  simp only [dualSum, map_add, map_mul, hn]
  congr 2
  exact (res_res _ _ _ _).symm

theorem dualSum_top (ab : Γ(X, ⊤) × Γ(X, ⊤)) :
    dualSum p r ⊤ ab = p.appTop ab.1 + p.appTop ab.2 * r.appTop epsΓ := by
  simp only [dualSum]
  congr 2
  exact congrArg (fun φ => φ.hom (r.appTop epsΓ)) (P.presheaf.map_id (op ⊤))

variable {p r}
variable (hpb : IsPullback p r (specZIsTerminal.from X) (specZIsTerminal.from _))
include hpb

theorem dualSum_bijective (V : X.affineOpens) : Function.Bijective (dualSum p r V) := by
  have hV : IsPullback (p ∣_ V) ((p ⁻¹ᵁ V).ι ≫ r) (specZIsTerminal.from (V : X.Opens))
      (specZIsTerminal.from _) := by
    have := ((isPullback_morphismRestrict p V).flip.paste_horiz hpb.flip).flip
    rwa [show (V : X.Opens).ι ≫ specZIsTerminal.from X = specZIsTerminal.from _ from
      specZIsTerminal.hom_ext _ _] at this
  have : IsAffine (V : X.Opens) := V.2
  have hb := bijective_of_isPullback _ _ hV
  let g := P.presheaf.map (eqToHom (image_morphismRestrict_preimage p V ⊤)).op
  have e1 : ∀ c : Γ(X, (V : X.Opens).ι ''ᵁ ⊤), (p ∣_ V).appTop c = g (p.app _ c) := fun c =>
    congrArg (fun φ => φ.hom c) (morphismRestrict_appTop p V)
  have e2 : ((p ⁻¹ᵁ V).ι ≫ r).appTop epsΓ =
      g (P.presheaf.map (homOfLE le_top).op (r.appTop epsΓ)) := by
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Scheme.Opens.ι_appTop]
    simp only [g]
    exact (res_res _ _ _ _).symm
  have hfun : (g ∘ dualSum p r ((V : X.Opens).ι ''ᵁ ⊤)) = fun ab =>
      (p ∣_ V).appTop ab.1 + (p ∣_ V).appTop ab.2 * ((p ⁻¹ᵁ V).ι ≫ r).appTop epsΓ := by
    funext ab
    simp only [Function.comp_apply, dualSum, map_add, map_mul, e1, e2]
    rfl
  have hb' : Function.Bijective (g ∘ dualSum p r ((V : X.Opens).ι ''ᵁ ⊤)) := by
    rw [hfun]
    exact hb
  have hb'' : Function.Bijective (dualSum p r ((V : X.Opens).ι ''ᵁ ⊤)) :=
    (Function.Bijective.of_comp_iff' (ConcreteCategory.bijective_of_isIso g) _).1 hb'
  rwa [Scheme.Opens.ι_image_top] at hb''

theorem dualSum_injective (W : X.Opens) : Function.Injective (dualSum p r W) := by
  intro x y hxy
  have key : ∀ V : X.affineOpens, ∀ h : (V : X.Opens) ≤ W,
      (X.presheaf.map (homOfLE h).op x.1, X.presheaf.map (homOfLE h).op x.2) =
        (X.presheaf.map (homOfLE h).op y.1, X.presheaf.map (homOfLE h).op y.2) := fun V h =>
    (dualSum_bijective hpb V).1 (by rw [dualSum_res, dualSum_res, hxy])
  exact Prod.ext (eq_of_affine fun V h => congrArg Prod.fst (key V h))
    (eq_of_affine fun V h => congrArg Prod.snd (key V h))

theorem dualSum_surjective_top : Function.Surjective (dualSum p r ⊤) := by
  intro f
  have loc : ∀ V : X.affineOpens, ∃ ab, dualSum p r V ab =
      P.presheaf.map ((TopologicalSpace.Opens.map p.base).map
        (homOfLE (le_top : (V : X.Opens) ≤ ⊤))).op f :=
    fun V => (dualSum_bijective hpb V).2 _
  choose ab hab using loc
  have compat : ∀ V V' : X.affineOpens,
      (X.presheaf.map (homOfLE (inf_le_left : (V : X.Opens) ⊓ V' ≤ V)).op (ab V).1,
        X.presheaf.map (homOfLE (inf_le_left : (V : X.Opens) ⊓ V' ≤ V)).op (ab V).2) =
      (X.presheaf.map (homOfLE (inf_le_right : (V : X.Opens) ⊓ V' ≤ V')).op (ab V').1,
        X.presheaf.map (homOfLE (inf_le_right : (V : X.Opens) ⊓ V' ≤ V')).op (ab V').2) := by
    intro V V'
    apply dualSum_injective hpb
    rw [dualSum_res, dualSum_res, hab, hab, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  obtain ⟨a, ha, -⟩ := X.sheaf.existsUnique_gluing' (U := fun V : X.affineOpens => (V : X.Opens))
    ⊤ (fun V => homOfLE le_top) (iSup_affineOpens_eq_top X).ge (fun V => (ab V).1)
    (fun V V' => congrArg Prod.fst (compat V V'))
  obtain ⟨b, hb, -⟩ := X.sheaf.existsUnique_gluing' (U := fun V : X.affineOpens => (V : X.Opens))
    ⊤ (fun V => homOfLE le_top) (iSup_affineOpens_eq_top X).ge (fun V => (ab V).2)
    (fun V V' => congrArg Prod.snd (compat V V'))
  refine ⟨(a, b), eq_of_preimage_affine p fun V => ?_⟩
  rw [← dualSum_res, ← hab V]
  exact congrArg (dualSum p r V) (Prod.ext (ha V) (hb V))

end Glue

section Over

open MonoidalCategory CartesianMonoidalCategory

variable {S : Scheme.{0}} (U : Over S)

theorem isPullback_dualNumbers :
    IsPullback (fst U (dualNumbers S)).left ((snd U (dualNumbers S)).left ≫ prod.snd)
      (specZIsTerminal.from U.left) (specZIsTerminal.from (Spec dualRing)) := by
  have h1 : IsPullback (pullback.snd U.hom (dualNumbers S).hom)
      (pullback.fst U.hom (dualNumbers S).hom) (prod.fst : S ⨯ Spec dualRing ⟶ S) U.hom :=
    (IsPullback.of_hasPullback U.hom (dualNumbers S).hom).flip
  have h2 : IsPullback (prod.snd : S ⨯ Spec dualRing ⟶ _) prod.fst
      (specZIsTerminal.from (Spec dualRing)) (specZIsTerminal.from S) :=
    (IsPullback.of_is_product' (prodIsProd _ _) specZIsTerminal).flip
  have := (h1.paste_horiz h2).flip
  rwa [show U.hom ≫ specZIsTerminal.from S = specZIsTerminal.from U.left from
    specZIsTerminal.hom_ext _ _] at this

/-- Every function on `U[ε]` is `a + bε` with `a, b` functions on `U`. -/
theorem exists_eq_add_mul_eps (f : Γ((U ⊗ dualNumbers S).left, ⊤)) :
    ∃ a b : Γ(U.left, ⊤), f = (fst U (dualNumbers S)).left.appTop a +
      (fst U (dualNumbers S)).left.appTop b * dualNumbersEps U := by
  obtain ⟨ab, h⟩ := dualSum_surjective_top (isPullback_dualNumbers U) f
  rw [dualSum_top] at h
  exact ⟨ab.1, ab.2, h.symm⟩

/-- The decomposition `a + bε` of a function on `U[ε]` is unique. -/
theorem eq_of_add_mul_eps {a b a' b' : Γ(U.left, ⊤)}
    (h : (fst U (dualNumbers S)).left.appTop a +
        (fst U (dualNumbers S)).left.appTop b * dualNumbersEps U =
      (fst U (dualNumbers S)).left.appTop a' +
        (fst U (dualNumbers S)).left.appTop b' * dualNumbersEps U) : a = a' ∧ b = b' := by
  have := dualSum_injective (isPullback_dualNumbers U) ⊤ (a₁ := (a, b)) (a₂ := (a', b'))
    (by rw [dualSum_top, dualSum_top]; exact h)
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

end Over

namespace Coord

/-- The standard coordinate `x` of `Ĝ_a` over `U`: `(f, v) ↦ f`. -/
def gaCoord (U : Over (base k)) : (formalGroup_ga k).FunctionOver U where
  app _ := TypeCat.ofHom fun q => gaVal (base k) q.1.1
  naturality _ _ _ := rfl

variable {k} {V : Over (base k)}

/-- `Γ(V)[ε]`, the ring of `G₁ ×_S V` for affine `V`. -/
abbrev dualRing (V : Over (base k)) : CommRingCat.{0} := CommRingCat.of (DualNumber Γ(V.left, ⊤))

/-- `Γ(V) → Γ(V)[ε]`. -/
def dualInl (V : Over (base k)) : Γ(V.left, ⊤) ⟶ dualRing V :=
  CommRingCat.ofHom (algebraMap _ _)

variable (V) in
/-- `G₁ ×_S V = Spec Γ(V)[ε]` over `S`. -/
abbrev dualOver [IsAffine V.left] : Over (base k) :=
  Over.mk (Spec.map (dualInl V) ≫ V.left.isoSpec.inv ≫ V.hom)

variable (V) in
/-- The projection `Spec Γ(V)[ε] → V`. -/
def dualPr [IsAffine V.left] : dualOver V ⟶ V :=
  Over.homMk (Spec.map (dualInl V) ≫ V.left.isoSpec.inv) (Category.assoc _ _ _)

variable (V) in
/-- `ε ∈ Γ(Spec Γ(V)[ε])`. -/
def dualEps [IsAffine V.left] : Γ((dualOver V).left, ⊤) :=
  (Scheme.ΓSpecIso (dualRing V)).inv DualNumber.eps

/-- `ε² = 0`. -/
theorem dualEps_sq [IsAffine V.left] : dualEps V ^ (1 + 1) = 0 := by
  rw [dualEps, ← map_pow]
  simp

/-- `p₀ = ε`, the universal point of `G₁` over `Spec Γ(V)[ε]`. -/
def dualPt (V : Over (base k)) [IsAffine V.left] :
    ((formalGroup_ga k).nbhd 1).toFunctor.obj (op (dualOver V)) :=
  ⟨gaMk _ (dualEps V) (mem_locNil_of_pow_eq_zero dualEps_sq),
    (ga_mem_infinitesimalNeighborhood_iff 1 _).mpr dualEps_sq⟩

/-- `φ : Γ(V)[ε] → Γ(T)`, `b + c ε ↦ v^* b + v^* c · f`, for `f² = 0`. -/
def dualLift {T : Over (base k)} (v : T ⟶ V) (f : Γ(T.left, ⊤)) (hf : f * f = 0) :
    dualRing V ⟶ Γ(T.left, ⊤) :=
  CommRingCat.ofHom (DualNumber.lift (R := ℤ)
    ⟨(v.left.appTop.hom.toIntAlgHom, f), hf, fun _ => Commute.all _ _⟩).toRingHom

/-- `φ` restricts to `v^*` on `Γ(V)`. -/
theorem inl_dualLift {T : Over (base k)} (v : T ⟶ V) (f : Γ(T.left, ⊤)) (hf : f * f = 0) :
    dualInl V ≫ dualLift v f hf = v.left.appTop := by
  ext a
  change v.left.appTop (algebraMap _ (DualNumber Γ(V.left, ⊤)) a).fst +
    v.left.appTop (algebraMap _ (DualNumber Γ(V.left, ⊤)) a).snd * f = _
  rw [TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, map_zero,
    zero_mul, add_zero]

/-- The formula for `φ`. -/
theorem dualLift_apply {T : Over (base k)} (v : T ⟶ V) (f : Γ(T.left, ⊤)) (hf : f * f = 0)
    (d : DualNumber Γ(V.left, ⊤)) :
    dualLift v f hf d = v.left.appTop d.fst + v.left.appTop d.snd * f := rfl

/-- The map `T → Spec Γ(V)[ε]` classifying `(f, v)`. -/
def dualHom [IsAffine V.left] {T : Over (base k)} (v : T ⟶ V) (f : Γ(T.left, ⊤))
    (hf : f * f = 0) :
    T ⟶ dualOver V :=
  Over.homMk (T.left.toSpecΓ ≫ Spec.map (dualLift v f hf)) (by
    simp only [Over.mk_hom, Category.assoc]
    rw [← Spec.map_comp_assoc, inl_dualLift, ← Scheme.toSpecΓ_naturality_assoc,
      Scheme.toSpecΓ_isoSpec_inv_assoc, Over.w v])

/-- The classifying map pulls `b + c ε` back to `φ(b + c ε)`. -/
theorem dualHom_appTop [IsAffine V.left] {T : Over (base k)} (v : T ⟶ V) (f : Γ(T.left, ⊤))
    (hf : f * f = 0) (d : DualNumber Γ(V.left, ⊤)) :
    (dualHom v f hf).left.appTop ((Scheme.ΓSpecIso (dualRing V)).inv d) = dualLift v f hf d := by
  change T.left.toSpecΓ.appTop ((Spec.map (dualLift v f hf)).appTop
    ((Scheme.ΓSpecIso (dualRing V)).inv d)) = _
  rw [← CommRingCat.comp_apply (ΓSpecIso _).inv, ← Scheme.ΓSpecIso_inv_naturality,
    CommRingCat.comp_apply, Scheme.toSpecΓ_appTop, ← CommRingCat.comp_apply, Iso.inv_hom_id,
    CommRingCat.id_apply]

/-- The classifying map lies over `v`. -/
theorem dualHom_pr [IsAffine V.left] {T : Over (base k)} (v : T ⟶ V) (f : Γ(T.left, ⊤))
    (hf : f * f = 0) :
    dualHom v f hf ≫ dualPr V = v := by
  ext1
  simp only [dualHom, dualPr, Over.comp_left, Over.homMk_left, Category.assoc]
  rw [← Spec.map_comp_assoc, inl_dualLift, ← Scheme.toSpecΓ_naturality_assoc,
    Scheme.toSpecΓ_isoSpec_inv, Category.comp_id]

/-- The standard coordinate `x` of `Ĝ_a` is a coordinate over any `U` (Goerss, Def. 2.13). -/
theorem isCoordinate_gaCoord (U : Over (base k)) :
    (formalGroup_ga k).IsCoordinate (gaCoord k U) where
  map_zero T p v hp := by
    change gaVal _ p.1 = 0
    rw [hp]
    rfl
  generates V hV w g hg := by
    let q₀ : (FunctorToTypes.prod ((formalGroup_ga k).nbhd 1).toFunctor (yoneda.obj V)).obj
      (op (dualOver V)) := (dualPt V, dualPr V)
    let c := (ΓSpecIso (dualRing V)).hom (g.app (op (dualOver V)) q₀)
    have key : ∀ (T : (Over (base k))ᵒᵖ) (p : ((formalGroup_ga k).nbhd 1).toFunctor.obj T)
        (v : T.unop ⟶ V), g.app T (p, v) =
          v.left.appTop c.fst + v.left.appTop c.snd * gaVal _ p.1 := by
      intro T p v
      have hf : gaVal _ p.1 * gaVal _ p.1 = 0 := by
        rw [← sq]
        exact (ga_mem_infinitesimalNeighborhood_iff 1 _).mp p.2
      have hq : (FunctorToTypes.prod ((formalGroup_ga k).nbhd 1).toFunctor (yoneda.obj V)).map
          (dualHom v _ hf).op q₀ = (p, v) :=
        Prod.ext (Subtype.ext (gaVal_injective _ (dualHom_appTop v _ hf DualNumber.eps |>.trans
          (by rw [dualLift_apply]; simp)))) (dualHom_pr v _ hf)
      have hn := NatTrans.naturality_apply g (dualHom v _ hf).op q₀
      rw [hq] at hn
      rw [hn]
      have hc : g.app _ q₀ = (ΓSpecIso (dualRing V)).inv c :=
        (Iso.hom_inv_id_apply (ΓSpecIso (dualRing V)) _).symm
      change (dualHom v _ hf).left.appTop (g.app _ q₀) = _
      rw [hc, dualHom_appTop, dualLift_apply]
    have hb : c.fst = 0 := by
      let p0 : ((formalGroup_ga k).nbhd 1).toFunctor.obj (op V) :=
        ⟨0, (ga_mem_infinitesimalNeighborhood_iff 1 _).mpr
          (by change (0 : Γ(V.left, ⊤)) ^ (1 + 1) = 0; simp)⟩
      have h0 := (key (op V) p0 (𝟙 V)).symm.trans (hg (op V) p0 (𝟙 V) rfl)
      change (𝟙 V.left : V.left ⟶ V.left).appTop c.fst +
        (𝟙 V.left : V.left ⟶ V.left).appTop c.snd * 0 = 0 at h0
      rw [mul_zero, add_zero, Scheme.Hom.id_appTop, CommRingCat.id_apply] at h0
      exact h0
    refine ⟨c.snd, fun T p v => ?_⟩
    rw [key, hb, map_zero, zero_add]
    rfl

end Coord

section LieIso

open MonoidalCategory CartesianMonoidalCategory

variable {S : Scheme.{0}}

theorem dualNumbersEps_mul_self (U : Over S) : dualNumbersEps U * dualNumbersEps U = 0 := by
  rw [dualNumbersEps, ← map_mul, ← map_mul, DualNumber.eps_mul_eps, map_zero, map_zero]

theorem dualNumbersι_fst (U : Over S) :
    (dualNumbersι U).left ≫ (fst U (dualNumbers S)).left = 𝟙 U.left := by
  rw [← Over.comp_left, dualNumbersι, Category.assoc, whiskerLeft_fst, rightUnitor_inv_fst]
  rfl

theorem appTop_appTop {A B C : Scheme.{0}} (f : A ⟶ B) (g : B ⟶ C) (x : Γ(C, ⊤)) :
    f.appTop (g.appTop x) = (f ≫ g).appTop x := by
  rw [Scheme.Hom.comp_appTop]
  rfl

/-- The function `ε` on `S[ε] = S × Spec ℤ[ε]`. -/
def epsD (S : Scheme.{0}) : Γ((dualNumbers S).left, ⊤) :=
  (prod.snd : S ⨯ Spec dualRing ⟶ Spec dualRing).appTop epsΓ

theorem dualNumbersEps_eq (U : Over S) :
    dualNumbersEps U = (snd U (dualNumbers S)).left.appTop (epsD S) :=
  congrArg (fun φ => φ.hom epsΓ)
    (Scheme.Hom.comp_appTop (snd U (dualNumbers S)).left (prod.snd : S ⨯ Spec dualRing ⟶ _))

/-- The zero section `ε ↦ 0` kills `ε`. -/
theorem dualNumbersι_eps (U : Over S) : (dualNumbersι U).left.appTop (dualNumbersEps U) = 0 := by
  let φ := CommRingCat.ofHom
    (TrivSqZeroExt.fstHom (ULift.{0} ℤ) (ULift.{0} ℤ) (ULift.{0} ℤ)).toRingHom
  let G : 𝟙_ (Over S) ⟶ dualNumbers S := Over.homMk (U := Over.mk (𝟙 S)) (V := dualNumbers S)
    (prod.lift (𝟙 S) (specULiftZIsTerminal.from S ≫ Spec.map φ)) (prod.lift_fst _ _)
  have h1 : dualNumbersι U ≫ snd U (dualNumbers S) = toUnit U ≫ G := by
    rw [dualNumbersι, Category.assoc, whiskerLeft_snd, rightUnitor_inv_snd_assoc]
  have hG : (prod.lift (𝟙 S) (specULiftZIsTerminal.from S ≫ Spec.map φ) :
      S ⟶ S ⨯ Spec dualRing) ≫ prod.snd = specULiftZIsTerminal.from S ≫ Spec.map φ :=
    prod.lift_snd _ _
  have h2 : G.left.appTop (epsD S) =
      (specULiftZIsTerminal.from S ≫ Spec.map φ).appTop epsΓ := by
    rw [← hG]
    exact (congrArg (fun ψ => ψ.hom epsΓ) (Scheme.Hom.comp_appTop
      (prod.lift (𝟙 S) (specULiftZIsTerminal.from S ≫ Spec.map φ) : S ⟶ S ⨯ Spec dualRing)
      prod.snd)).symm
  have hn : (Spec.map φ).appTop epsΓ = (Scheme.ΓSpecIso _).inv (φ DualNumber.eps) := by
    rw [epsΓ, ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]
    rfl
  rw [dualNumbersEps_eq, appTop_appTop, ← Over.comp_left, h1, Over.comp_left, ← appTop_appTop,
    h2, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hn]
  simp [φ]

theorem dualNumbersEps_naturality {U V : Over S} (g : V ⟶ U) :
    (g ▷ dualNumbers S).left.appTop (dualNumbersEps U) = dualNumbersEps V := by
  rw [dualNumbersEps_eq, dualNumbersEps_eq, appTop_appTop, ← Over.comp_left, whiskerRight_snd]

theorem appTop_fst_naturality {U V : Over S} (g : V ⟶ U) (a : Γ(U.left, ⊤)) :
    (g ▷ dualNumbers S).left.appTop ((fst U (dualNumbers S)).left.appTop a) =
      (fst V (dualNumbers S)).left.appTop (g.left.appTop a) := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← Over.comp_left, whiskerRight_fst,
    Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

variable {k}

/-- `aε ∈ Ĝ_a(U[ε])`. -/
def lieElt (U : Over (base k)) (a : Γ(U.left, ⊤)) :
    (gaSheaf (base k)).obj.obj (op (U ⊗ dualNumbers (base k))) :=
  gaMk _ ((fst U (dualNumbers (base k))).left.appTop a * dualNumbersEps U)
    (mem_locNil_of_pow_eq_zero (n := 1) (by
      rw [pow_two, mul_mul_mul_comm, dualNumbersEps_mul_self, mul_zero]))

theorem lieElt_mem (U : Over (base k)) (a : Γ(U.left, ⊤)) :
    lieElt U a ∈ (formalGroup_ga k).lieAlgebra.obj (op U) := by
  refine (FormalGroup.mem_lieAlgebra_iff (formalGroup_ga k) (lieElt U a)).2 ?_
  refine gaVal_injective _ ?_
  change (dualNumbersι U).left.appTop ((fst U (dualNumbers (base k))).left.appTop a *
    dualNumbersEps U) = 0
  rw [map_mul, dualNumbersι_eps, mul_zero]

variable (k) in
/-- `λ_y : a ↦ aε`, `Ga → Lie_{Ĝ_a}`. -/
def lieHom : additiveGroupOver (base k) ⋙ CategoryTheory.forget AddCommGrpCat ⟶
    (formalGroup_ga k).lieAlgebra.toFunctor where
  app U := TypeCat.ofHom fun a => ⟨lieElt U.unop a, lieElt_mem U.unop a⟩
  naturality U V g := by
    ext a
    refine Subtype.ext (gaVal_injective _ ?_)
    change (fst V.unop (dualNumbers (base k))).left.appTop (g.unop.left.appTop a) *
      dualNumbersEps V.unop = (g.unop ▷ dualNumbers (base k)).left.appTop
        ((fst U.unop (dualNumbers (base k))).left.appTop a * dualNumbersEps U.unop)
    rw [map_mul, dualNumbersEps_naturality]
    exact congrArg (· * dualNumbersEps V.unop) (appTop_fst_naturality g.unop a).symm

theorem lieHom_bijective (U : (Over (base k))ᵒᵖ) : Function.Bijective ((lieHom k).app U) := by
  constructor
  · intro a b hab
    have h := congrArg (fun t => gaVal _ (Subtype.val t)) hab
    change (fst U.unop (dualNumbers (base k))).left.appTop a * dualNumbersEps U.unop =
      (fst U.unop (dualNumbers (base k))).left.appTop b * dualNumbersEps U.unop at h
    have h' := eq_of_add_mul_eps U.unop (a := 0) (a' := 0) (b := a) (b' := b)
      (by rw [map_zero, zero_add, zero_add]; exact h)
    exact h'.2
  · rintro ⟨t, ht⟩
    replace ht := (FormalGroup.mem_lieAlgebra_iff (formalGroup_ga k) (U := U.unop) t).1 ht
    obtain ⟨a, b, hab⟩ := exists_eq_add_mul_eps U.unop (gaVal _ t)
    have h0 : (dualNumbersι U.unop).left.appTop (gaVal _ t) = 0 := congrArg (gaVal _) ht
    rw [hab, map_add, map_mul, dualNumbersι_eps, mul_zero, add_zero, ← CommRingCat.comp_apply,
      ← Scheme.Hom.comp_appTop, dualNumbersι_fst, Scheme.Hom.id_appTop,
      CommRingCat.id_apply] at h0
    refine ⟨b, Subtype.ext (gaVal_injective _ ?_)⟩
    change (fst U.unop (dualNumbers (base k))).left.appTop b * dualNumbersEps U.unop = gaVal _ t
    rw [hab, h0, map_zero, zero_add]

instance (U : (Over (base k))ᵒᵖ) : IsIso ((lieHom k).app U) :=
  (isIso_iff_bijective _).2 (lieHom_bijective U)

instance : IsIso (lieHom k) := NatIso.isIso_of_isIso_app _

variable (k) in
/-- `λ_x : Ga ≅ Lie_{Ĝ_a}` for the formal additive group over a field with its coordinate `x`:
`a ↦ aε`. -/
def lieIsoOfCoordinate_ga : (formalGroup_ga k).LieIsoOfCoordinate
    (Coord.gaCoord k (Over.mk (𝟙 (base k)))) (Coord.isCoordinate_gaCoord (Over.mk (𝟙 _))) where
  iso := asIso (lieHom k)
  map_add a b := by
    refine gaVal_injective _ ?_
    change (fst _ (dualNumbers (base k))).left.appTop (a + b) * dualNumbersEps _ =
      (fst _ (dualNumbers (base k))).left.appTop a * dualNumbersEps _ +
        (fst _ (dualNumbers (base k))).left.appTop b * dualNumbersEps _
    exact (congrArg (· * dualNumbersEps _)
      (map_add (fst _ (dualNumbers (base k))).left.appTop.hom a b)).trans (add_mul _ _ _)
  coord _ p hp := by
    change gaVal _ p.1 = _
    rw [hp]
    rfl

end LieIso

/-- `λ_x : Ga ≅ Lie_{Ĝ_a}` for the formal additive group `Ĝ_a = Spf ℚ[[x]]` over `Spec ℚ` with its
coordinate `x` (Goerss, Remark 4.4; `x` is a coordinate by Def. 2.13): `a ↦ aε`, using
`Γ(U[ε]) = Γ(U) ⊕ Γ(U)ε`. -/
def lieIsoOfCoordinate_gaRat : (formalGroup_gaRat).LieIsoOfCoordinate
    (Coord.gaCoord ℚ (Over.mk (𝟙 (base ℚ)))) (Coord.isCoordinate_gaCoord (Over.mk (𝟙 _))) :=
  lieIsoOfCoordinate_ga ℚ

section Bracket

open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped commutatorElement

/-- The Lie bracket of a commutative group scheme: `[x, y] = 0`, since `⁅x(ε₁), y(ε₂)⁆ = 1`. -/
def lieBracketOfComm {S : Scheme.{0}} (G : Over S) [GrpObj G] [IsCommMonObj G] :
    LieBracket G where
  bracket {U} _ _ := ⟨toUnit _ ≫ η[G], toUnit_comp_one_mem_groupLieAlgebra G U⟩
  bracket_spec x y := by
    change _ ≫ toUnit _ ≫ η[G] = _
    rw [comp_toUnit_assoc, ← Hom.one_def]
    exact (commutatorElement_eq_one_iff_mul_comm.2 (mul_comm _ _)).symm

/-- The multiplicative group `𝔾ₘ = Spec ℤ[T, T⁻¹]` over `Spec ℤ`, the group scheme of the Hopf
algebra of Laurent polynomials (`Δ T = T ⊗ T`). -/
abbrev gm : Over (Spec (CommRingCat.of ℤ)) :=
  (Spec (CommRingCat.of (LaurentPolynomial ℤ))).asOver (Spec (CommRingCat.of ℤ))

/-- The Lie bracket of `𝔾ₘ` over `Spec ℤ` (Goerss, Remark 4.2, part 3): `𝔾ₘ` is commutative, so
`[x, y](ε₁ε₂) = ⁅x(ε₁), y(ε₂)⁆ = 1` and the bracket is zero. -/
def lieBracket_gm : LieBracket gm :=
  lieBracketOfComm gm

end Bracket

section Heisenberg

open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped commutatorElement

/-- A point `(a, b, c)` of the Heisenberg group over a ring. -/
@[ext]
structure Heis (R : Type) where
  /-- The first coordinate. -/
  a : R
  /-- The second coordinate. -/
  b : R
  /-- The third coordinate. -/
  c : R

variable {R R' : Type} [CommRing R] [CommRing R']

/-- The Heisenberg group law `(a, b, c)(a', b', c') = (a + a', b + b', c + c' + ab')` (the upper
unitriangular `3 × 3` matrices). -/
instance : Mul (Heis R) := ⟨fun p q => ⟨p.a + q.a, p.b + q.b, p.c + q.c + p.a * q.b⟩⟩

instance : One (Heis R) := ⟨⟨0, 0, 0⟩⟩

instance : Inv (Heis R) := ⟨fun p => ⟨-p.a, -p.b, -p.c + p.a * p.b⟩⟩

theorem Heis.mul_def (p q : Heis R) : p * q = ⟨p.a + q.a, p.b + q.b, p.c + q.c + p.a * q.b⟩ :=
  rfl

theorem Heis.inv_def (p : Heis R) : p⁻¹ = ⟨-p.a, -p.b, -p.c + p.a * p.b⟩ := rfl

theorem Heis.one_def : (1 : Heis R) = ⟨0, 0, 0⟩ := rfl

instance : Group (Heis R) where
  mul_assoc p q r := by
    simp only [Heis.mul_def, Heis.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩
  one_mul p := by
    simp only [Heis.mul_def, Heis.one_def]
    ext <;> dsimp only <;> ring
  mul_one p := by
    simp only [Heis.mul_def, Heis.one_def]
    ext <;> dsimp only <;> ring
  inv_mul_cancel p := by
    simp only [Heis.mul_def, Heis.inv_def, Heis.one_def, Heis.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩

/-- `⁅(a, b, c), (a', b', c')⁆ = (0, 0, ab' - a'b)`. -/
theorem Heis.commutator (p q : Heis R) : ⁅p, q⁆ = ⟨0, 0, p.a * q.b - q.a * p.b⟩ := by
  rw [commutatorElement_def, Heis.mul_def, Heis.inv_def, Heis.mul_def, Heis.inv_def,
    Heis.mul_def]
  ext <;> dsimp only <;> ring

/-- A ring map induces a homomorphism of Heisenberg groups. -/
def Heis.map (f : R →+* R') : Heis R →* Heis R' where
  toFun p := ⟨f p.a, f p.b, f p.c⟩
  map_one' := by
    rw [Heis.one_def, Heis.one_def]
    ext <;> exact map_zero f
  map_mul' p q := by
    rw [Heis.mul_def, Heis.mul_def]
    ext <;> simp only [map_add, map_mul]

variable (S : Scheme.{0})

/-- The affine line `A¹_S = S × Spec ℤ[t]` over `S`. -/
abbrev lineOver : Over S := Over.mk (prod.fst : S ⨯ Spec lineRing ⟶ S)

/-- The Heisenberg group scheme `H = A¹_S ×_S A¹_S ×_S A¹_S` over `S`. -/
abbrev heis : Over S := lineOver S ⊗ (lineOver S ⊗ lineOver S)

variable {S}

/-- `Hom_S(U, A¹_S) = Γ(U, O_U)`. -/
def lineEquiv (U : Over S) : (U ⟶ lineOver S) ≃ Γ(U.left, ⊤) where
  toFun f := ofLine (f.left ≫ prod.snd)
  invFun x := Over.homMk (prod.lift U.hom (toLine x)) (prod.lift_fst _ _)
  left_inv f := by
    ext1
    refine prod.hom_ext ?_ ?_
    · simp only [Over.homMk_left, prod.lift_fst]
      exact (Over.w f).symm
    · simp only [Over.homMk_left, prod.lift_snd, toLine_ofLine]
  right_inv x := by
    simp only [Over.homMk_left, prod.lift_snd, ofLine_toLine]

theorem lineEquiv_comp {U V : Over S} (g : V ⟶ U) (f : U ⟶ lineOver S) :
    lineEquiv V (g ≫ f) = g.left.appTop (lineEquiv U f) := by
  change ofLine ((g ≫ f).left ≫ prod.snd) = _
  rw [Over.comp_left, Category.assoc, ofLine_comp]
  rfl

variable (S) in
/-- The presheaf of Heisenberg groups `U ↦ H(Γ(U, O_U))` on schemes over `S`. -/
def heisFunctor : (Over S)ᵒᵖ ⥤ GrpCat.{0} where
  obj U := GrpCat.of (Heis Γ(U.unop.left, ⊤))
  map g := GrpCat.ofHom (Heis.map g.unop.left.appTop.hom)
  map_id U := by
    ext p <;> simp only [Heis.map, unop_id, Over.id_left, Hom.id_app, CommRingCat.hom_id,
      RingHom.id_apply, ConcreteCategory.hom_ofHom, MonoidHom.coe_mk, OneHom.coe_mk,
      GrpCat.hom_id, MonoidHom.id_apply]
  map_comp f g := by
    ext p <;> simp only [Heis.map, unop_comp, Over.comp_left, Hom.comp_app,
      TopologicalSpace.Opens.map_top, ConcreteCategory.hom_ofHom, MonoidHom.coe_mk,
      OneHom.coe_mk, GrpCat.hom_comp, MonoidHom.coe_comp, Function.comp_apply] <;> rfl

/-- `Hom_S(U, H) = H(Γ(U, O_U))`. -/
def heisEquiv (U : Over S) : (U ⟶ heis S) ≃ Heis Γ(U.left, ⊤) where
  toFun f := ⟨lineEquiv U (f ≫ fst _ _), lineEquiv U (f ≫ snd _ _ ≫ fst _ _),
    lineEquiv U (f ≫ snd _ _ ≫ snd _ _)⟩
  invFun p := lift ((lineEquiv U).symm p.a)
    (lift ((lineEquiv U).symm p.b) ((lineEquiv U).symm p.c))
  left_inv f := by
    dsimp only
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    refine hom_ext _ _ ?_ ?_
    · exact lift_fst _ _
    · rw [lift_snd]
      exact hom_ext _ _ (by rw [lift_fst, Category.assoc]) (by rw [lift_snd, Category.assoc])
  right_inv p := by
    dsimp only
    rw [lift_fst, lift_snd_assoc, lift_fst, lift_snd_assoc, lift_snd, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]

variable (S) in
/-- `H` represents the presheaf of Heisenberg groups. -/
def heisRepresentableBy :
    (heisFunctor S ⋙ CategoryTheory.forget GrpCat).RepresentableBy (heis S) where
  homEquiv {U} := heisEquiv U
  homEquiv_comp g f := by
    change Heis.mk _ _ _ = Heis.mk _ _ _
    simp only [Category.assoc]
    rw [lineEquiv_comp g, lineEquiv_comp g, lineEquiv_comp g]
    rfl

instance : GrpObj (heis S) :=
  GrpObj.ofRepresentableBy (heis S) (heisFunctor S) (heisRepresentableBy S)

/-- `Hom_S(U, H) ≅ H(Γ(U, O_U))` as groups. -/
def heisMulEquiv (U : Over S) : (U ⟶ heis S) ≃* Heis Γ(U.left, ⊤) :=
  ((yonedaGrpObjIsoOfRepresentableBy (heis S) (heisFunctor S) (heisRepresentableBy S)).app
    (op U)).groupIsoToMulEquiv

theorem heisMulEquiv_apply {U : Over S} (f : U ⟶ heis S) : heisMulEquiv U f = heisEquiv U f := rfl

theorem heisEquiv_comp {U V : Over S} (g : V ⟶ U) (f : U ⟶ heis S) :
    heisEquiv V (g ≫ f) = Heis.map g.left.appTop.hom (heisEquiv U f) :=
  (heisRepresentableBy S).homEquiv_comp g f

/-- The `ε`-coefficient `b` of a function `a + bε` on `U[ε]`. -/
def epsCoeff {U : Over S} (f : Γ((U ⊗ dualNumbers S).left, ⊤)) : Γ(U.left, ⊤) :=
  (exists_eq_add_mul_eps U f).choose_spec.choose

/-- A function on `U[ε]` vanishing at `ε = 0` is `bε`, `b` its `ε`-coefficient. -/
theorem eq_epsCoeff {U : Over S} (f : Γ((U ⊗ dualNumbers S).left, ⊤))
    (hf : (dualNumbersι U).left.appTop f = 0) :
    f = (fst U (dualNumbers S)).left.appTop (epsCoeff f) * dualNumbersEps U := by
  obtain ⟨a, ha⟩ : ∃ a, f = (fst U (dualNumbers S)).left.appTop a +
      (fst U (dualNumbers S)).left.appTop (epsCoeff f) * dualNumbersEps U :=
    ⟨_, (exists_eq_add_mul_eps U f).choose_spec.choose_spec⟩
  have h0 := hf
  rw [ha, map_add, map_mul, dualNumbersι_eps, mul_zero, add_zero, appTop_appTop,
    dualNumbersι_fst, Scheme.Hom.id_appTop, CommRingCat.id_apply] at h0
  rw [h0, map_zero, zero_add] at ha
  exact ha

/-- The points of `Lie_H(U)`: `(b₁ε, b₂ε, b₃ε)`. -/
theorem heisEquiv_of_mem {U : Over S} {t : U ⊗ dualNumbers S ⟶ heis S}
    (ht : t ∈ (groupLieAlgebra (heis S)).obj (op U)) :
    heisEquiv _ t = ⟨(fst U (dualNumbers S)).left.appTop (epsCoeff (heisEquiv _ t).a) *
      dualNumbersEps U, (fst U (dualNumbers S)).left.appTop (epsCoeff (heisEquiv _ t).b) *
      dualNumbersEps U, (fst U (dualNumbers S)).left.appTop (epsCoeff (heisEquiv _ t).c) *
      dualNumbersEps U⟩ := by
  have h := congrArg (heisEquiv U) ((mem_groupLieAlgebra_iff (heis S) t).1 ht)
  rw [heisEquiv_comp, show heisEquiv U (toUnit U ≫ η[heis S]) = 1 from
    (congrArg (heisMulEquiv U) (Hom.one_def (X := U) (M := heis S)).symm).trans
      (map_one (heisMulEquiv U))] at h
  have ha := congrArg Heis.a h
  have hb := congrArg Heis.b h
  have hc := congrArg Heis.c h
  exact Heis.ext (eq_epsCoeff _ ha) (eq_epsCoeff _ hb) (eq_epsCoeff _ hc)

/-- The function `e` on `U[ε₁, ε₂] = U × Spec ℤ[ε₁, ε₂]`. -/
def epsT (U : Over S) (e : DualNumber (DualNumber (ULift.{0} ℤ))) :
    Γ((U ⊗ dualNumbersTensor S).left, ⊤) :=
  ((snd U (dualNumbersTensor S)).left ≫ prod.snd).appTop
    ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber (DualNumber (ULift.{0} ℤ))))).inv e)

theorem epsT_mul (U : Over S) (e e' : DualNumber (DualNumber (ULift.{0} ℤ))) :
    epsT U (e * e') = epsT U e * epsT U e' := by
  simp only [epsT, map_mul]

/-- `ε ↦ e` pulls `ε` back to `e`. -/
theorem whisker_eps (U : Over S) (e : DualNumber (DualNumber (ULift.{0} ℤ))) (he : e * e = 0) :
    (U ◁ dualNumbersTensorMap e he).left.appTop (dualNumbersEps U) = epsT U e := by
  obtain ⟨ψ, hψ, hψe⟩ : ∃ ψ : dualRing ⟶ CommRingCat.of (DualNumber (DualNumber (ULift.{0} ℤ))),
      (dualNumbersTensorMap e he).left = prod.map (𝟙 S) (Spec.map ψ) ∧
        ψ.hom DualNumber.eps = e :=
    ⟨_, rfl, by simp only [CommRingCat.hom_ofHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      DualNumber.lift_apply_eps]⟩
  have key : (U ◁ dualNumbersTensorMap e he).left ≫ (snd U (dualNumbers S)).left ≫
      (prod.snd : S ⨯ Spec dualRing ⟶ _) =
        ((snd U (dualNumbersTensor S)).left ≫ prod.snd) ≫ Spec.map ψ := by
    have h1 : (U ◁ dualNumbersTensorMap e he).left ≫ (snd U (dualNumbers S)).left =
        (snd U (dualNumbersTensor S)).left ≫ (dualNumbersTensorMap e he).left :=
      by rw [← Over.comp_left, whiskerLeft_snd, Over.comp_left]
    have h2 : (dualNumbersTensorMap e he).left ≫ (prod.snd : S ⨯ Spec dualRing ⟶ _) =
        prod.snd ≫ Spec.map ψ := by
      rw [hψ]
      exact prod.map_snd _ _
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (prod.snd : S ⨯ Spec dualRing ⟶ _)) h1).trans
        ((Category.assoc _ _ _).trans
          ((congrArg ((snd U (dualNumbersTensor S)).left ≫ ·) h2).trans
            (Category.assoc _ _ _).symm)))
  have hn : (Spec.map ψ).appTop ((Scheme.ΓSpecIso dualRing).inv DualNumber.eps) =
      (Scheme.ΓSpecIso _).inv (ψ.hom DualNumber.eps) := by
    rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]
    rfl
  rw [dualNumbersEps, appTop_appTop, key, ← appTop_appTop, hn, hψe]
  rfl

/-- `ε ↦ e` pulls `b ∈ Γ(U)` back to `b`. -/
theorem whisker_fst (U : Over S) (φ : dualNumbersTensor S ⟶ dualNumbers S) (b : Γ(U.left, ⊤)) :
    (U ◁ φ).left.appTop ((fst U (dualNumbers S)).left.appTop b) =
      (fst U (dualNumbersTensor S)).left.appTop b := by
  rw [appTop_appTop, ← Over.comp_left, whiskerLeft_fst]

/-- The bracket point `(0, 0, (b₁b₂' - b₁'b₂)ε)` of `t = (b₁ε, b₂ε, b₃ε)`, `t' = (b₁'ε, …)`. -/
def heisBracketPt {U : Over S} (t t' : U ⊗ dualNumbers S ⟶ heis S) :
    U ⊗ dualNumbers S ⟶ heis S :=
  (heisEquiv _).symm ⟨0, 0, (fst U (dualNumbers S)).left.appTop
    (epsCoeff (heisEquiv _ t).a * epsCoeff (heisEquiv _ t').b -
      epsCoeff (heisEquiv _ t').a * epsCoeff (heisEquiv _ t).b) * dualNumbersEps U⟩

theorem heisBracketPt_mem {U : Over S} (t t' : U ⊗ dualNumbers S ⟶ heis S) :
    heisBracketPt t t' ∈ (groupLieAlgebra (heis S)).obj (op U) := by
  refine (mem_groupLieAlgebra_iff (heis S) _).2 ((heisEquiv U).injective ?_)
  rw [heisEquiv_comp, show heisEquiv U (toUnit U ≫ η[heis S]) = 1 from
    (congrArg (heisMulEquiv U) (Hom.one_def (X := U) (M := heis S)).symm).trans
      (map_one (heisMulEquiv U)), heisBracketPt, Equiv.apply_symm_apply]
  refine Heis.ext (map_zero _) (map_zero _) ?_
  change (dualNumbersι U).left.appTop (_ * dualNumbersEps U) = 0
  rw [map_mul, dualNumbersι_eps, mul_zero]

theorem heisBracketPt_spec {U : Over S} (t t' : U ⊗ dualNumbers S ⟶ heis S)
    (ht : t ∈ (groupLieAlgebra (heis S)).obj (op U))
    (ht' : t' ∈ (groupLieAlgebra (heis S)).obj (op U)) :
    U ◁ dualNumbersTensorMul S ≫ heisBracketPt t t' =
      ⁅U ◁ dualNumbersTensorFst S ≫ t, U ◁ dualNumbersTensorSnd S ≫ t'⁆ := by
    refine (heisMulEquiv _).injective ?_
    have hx := heisEquiv_of_mem ht
    have hy := heisEquiv_of_mem ht'
    rw [map_commutatorElement, heisMulEquiv_apply, heisMulEquiv_apply, heisMulEquiv_apply,
      heisEquiv_comp, heisEquiv_comp, heisEquiv_comp, heisBracketPt, Equiv.apply_symm_apply]
    generalize epsCoeff (heisEquiv _ t).a = b₁ at hx ⊢
    generalize epsCoeff (heisEquiv _ t).b = b₂ at hx ⊢
    generalize epsCoeff (heisEquiv _ t').a = b₁' at hy ⊢
    generalize epsCoeff (heisEquiv _ t').b = b₂' at hy ⊢
    rw [hx, hy, Heis.commutator]
    refine Heis.ext (map_zero _) (map_zero _) ?_
    change (U ◁ dualNumbersTensorMul S).left.appTop (_ * dualNumbersEps U) =
      (U ◁ dualNumbersTensorFst S).left.appTop (_ * dualNumbersEps U) *
        (U ◁ dualNumbersTensorSnd S).left.appTop (_ * dualNumbersEps U) -
      (U ◁ dualNumbersTensorSnd S).left.appTop (_ * dualNumbersEps U) *
        (U ◁ dualNumbersTensorFst S).left.appTop (_ * dualNumbersEps U)
    simp only [map_mul, map_sub, dualNumbersTensorMul, dualNumbersTensorFst,
      dualNumbersTensorSnd, whisker_eps, whisker_fst]
    have hm : epsT U (TrivSqZeroExt.inr DualNumber.eps) =
        epsT U (TrivSqZeroExt.inl DualNumber.eps) * epsT U DualNumber.eps := by
      rw [← epsT_mul]
      congr 1
    rw [hm]
    ring

variable (S) in
/-- The Lie bracket of the Heisenberg group scheme `H` over `S` (Goerss, Remark 4.2, part 3):
`[(b₁ε, b₂ε, b₃ε), (b₁'ε, b₂'ε, b₃'ε)] = (0, 0, (b₁b₂' - b₁'b₂)ε)`, since
`⁅(ε₁b₁, ε₁b₂, ε₁b₃), (ε₂b₁', ε₂b₂', ε₂b₃')⁆ = (0, 0, ε₁ε₂(b₁b₂' - b₁'b₂))`. -/
def lieBracket_heis : LieBracket (heis S) where
  bracket x y := ⟨heisBracketPt x.1 y.1, heisBracketPt_mem x.1 y.1⟩
  bracket_spec x y := heisBracketPt_spec x.1 y.1 x.2 y.2

/-- `bε = b'ε` forces `b = b'`. -/
theorem eq_of_mul_eps {U : Over S} {b b' : Γ(U.left, ⊤)}
    (h : (fst U (dualNumbers S)).left.appTop b * dualNumbersEps U =
      (fst U (dualNumbers S)).left.appTop b' * dualNumbersEps U) : b = b' :=
  (eq_of_add_mul_eps U (a := 0) (a' := 0) (by rw [map_zero, zero_add, zero_add]; exact h)).2

/-- The point `(b₁ε, b₂ε, 0)` of `H(U[ε])`. -/
def heisLieHom (U : Over S) (b₁ b₂ : Γ(U.left, ⊤)) : U ⊗ dualNumbers S ⟶ heis S :=
  (heisEquiv _).symm ⟨(fst U (dualNumbers S)).left.appTop b₁ * dualNumbersEps U,
    (fst U (dualNumbers S)).left.appTop b₂ * dualNumbersEps U, 0⟩

theorem heisLieHom_mem (U : Over S) (b₁ b₂ : Γ(U.left, ⊤)) :
    heisLieHom U b₁ b₂ ∈ (groupLieAlgebra (heis S)).obj (op U) := by
  refine (mem_groupLieAlgebra_iff (heis S) _).2 ((heisEquiv U).injective ?_)
  rw [heisEquiv_comp, show heisEquiv U (toUnit U ≫ η[heis S]) = 1 from
    (congrArg (heisMulEquiv U) (Hom.one_def (X := U) (M := heis S)).symm).trans
      (map_one (heisMulEquiv U)), heisLieHom, Equiv.apply_symm_apply]
  refine Heis.ext ?_ ?_ (map_zero _) <;>
  · change (dualNumbersι U).left.appTop (_ * dualNumbersEps U) = 0
    rw [map_mul, dualNumbersι_eps, mul_zero]

/-- The point `(b₁ε, b₂ε, 0)` of `Lie_H(U)`. -/
def heisLiePt (U : Over S) (b₁ b₂ : Γ(U.left, ⊤)) : (groupLieAlgebra (heis S)).obj (op U) :=
  ⟨heisLieHom U b₁ b₂, heisLieHom_mem U b₁ b₂⟩

theorem heisEquiv_heisLieHom (U : Over S) (b₁ b₂ : Γ(U.left, ⊤)) :
    heisEquiv _ (heisLieHom U b₁ b₂) = ⟨(fst U (dualNumbers S)).left.appTop b₁ * dualNumbersEps U,
      (fst U (dualNumbers S)).left.appTop b₂ * dualNumbersEps U, 0⟩ :=
  Equiv.apply_symm_apply _ _

theorem heisEquiv_heisBracketPt {U : Over S} (t t' : U ⊗ dualNumbers S ⟶ heis S) :
    heisEquiv _ (heisBracketPt t t') = ⟨0, 0, (fst U (dualNumbers S)).left.appTop
      (epsCoeff (heisEquiv _ t).a * epsCoeff (heisEquiv _ t').b -
        epsCoeff (heisEquiv _ t').a * epsCoeff (heisEquiv _ t).b) * dualNumbersEps U⟩ :=
  Equiv.apply_symm_apply _ _

theorem epsCoeff_mul_eps {U : Over S} (b : Γ(U.left, ⊤)) :
    epsCoeff ((fst U (dualNumbers S)).left.appTop b * dualNumbersEps U) = b := by
  refine (eq_of_mul_eps (eq_epsCoeff _ ?_).symm)
  rw [map_mul, dualNumbersι_eps, mul_zero]

/-- The bracket of `H` is non-zero: `[(ε, 0, 0), (0, ε, 0)] = (0, 0, ε) ≠ 0` (over any `S` with
`Γ(S, O_S) ≠ 0`). -/
theorem lieBracket_heis_ne_one [Nontrivial Γ(S, ⊤)] :
    (lieBracket_heis S).bracket (heisLiePt (Over.mk (𝟙 S)) 1 0)
        (heisLiePt (Over.mk (𝟙 S)) 0 1) ≠
      ⟨_, toUnit_comp_one_mem_groupLieAlgebra (heis S) (Over.mk (𝟙 S))⟩ := by
  intro h
  have h0 : heisBracketPt (heisLieHom (Over.mk (𝟙 S)) 1 0) (heisLieHom (Over.mk (𝟙 S)) 0 1) =
      toUnit _ ≫ η[heis S] := congrArg Subtype.val h
  have h1 := congrArg (fun t => (heisEquiv _ t).c) h0
  simp only [heisEquiv_heisBracketPt, heisEquiv_heisLieHom, epsCoeff_mul_eps] at h1
  rw [show heisEquiv _ (toUnit (Over.mk (𝟙 S) ⊗ dualNumbers S) ≫ η[heis S]) = 1 from
    (congrArg (heisMulEquiv _) (Hom.one_def (M := heis S)).symm).trans
      (map_one (heisMulEquiv _)), Heis.one_def] at h1
  have h2 : (1 : Γ((Over.mk (𝟙 S)).left, ⊤)) * 1 - 0 * 0 = 0 :=
    eq_of_mul_eps (h1.trans (by rw [map_zero, zero_mul]))
  simp only [_root_.mul_one, mul_zero, sub_zero] at h2
  exact one_ne_zero (α := Γ(S, ⊤)) h2

/-- The Lie bracket of the Heisenberg group scheme over `Spec ℤ` (Goerss, Remark 4.2, part 3). -/
def lieBracket_heisZ : LieBracket (heis (Spec (CommRingCat.of ℤ))) :=
  lieBracket_heis _

end Heisenberg

end HT.Witnesses.AlgebraicGeometry.FormalGroup.LieAlgebra
