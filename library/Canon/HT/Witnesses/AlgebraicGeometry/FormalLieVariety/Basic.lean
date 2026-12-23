import Canon.AlgebraicGeometry.FormalLieVariety.Basic
import Canon.AlgebraicGeometry.FormalLieVariety.Basic.Sanity
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.MvPolynomial.Ideal

open CategoryTheory Limits Opposite AlgebraicGeometry

noncomputable section

namespace HT.Witnesses.AlgebraicGeometry.FormalLieVariety.Basic

open Scheme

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
  isLocallyFree_and_isFiniteType_of_iso_free (R := (base k).ringCatSheaf) PUnit
    (coproductUniqueIso _ ≪≫
      (@asIso _ _ _ _ (pullbackUnitToUnit k) (isIso_pullbackUnitToUnit k)).symm ≪≫
        conormalIso k)

/-- The formal line `Spf k[[x]]` over `Spec k`, pointed at `0`, is a formal Lie variety:
`Xₙ = Spec k[x]/(x)^{n+1}`, `ω_e ≅ O_S` free of rank one, local coordinate `x`
(Goerss, Remark 1.31). -/
theorem isFormalLieVariety_formalLine : IsFormalLieVariety (zeroSection k) where
  isIndInfinitesimal := isIndInfinitesimal_formalLine
  exists_rep := ⟨truncScheme k, truncRepresentableBy k, zeroPt k, homEquiv_zeroPt,
    fun n => (inferInstance : IsAffineHom (Spec.map (truncAlg k n))),
    (conormal_locallyFree k).1, (conormal_locallyFree k).2, hasLocalCoordinates_truncScheme⟩

/-- The formal line `Spf ℚ[[x]]` over `Spec ℚ` with its zero section (Goerss, Remark 1.31,
`A = ℚ`, `t = 1`): a formal Lie variety with `ω_e` free of rank one. -/
theorem isFormalLieVariety_formalLineRat : IsFormalLieVariety (zeroSection ℚ) :=
  isFormalLieVariety_formalLine ℚ

end HT.Witnesses.AlgebraicGeometry.FormalLieVariety.Basic
