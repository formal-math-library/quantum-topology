/-
Tests of smooth dilation actions and their trivialising homotopies.
-/
import Canon.FieldTheory.BV.LocalConstancy.DilationAction
import Canon.FieldTheory.TranslationAction.Sanity
import Canon.Lemmas.FieldTheory.LocalConstancy.DilatedModule
import Canon.Lemmas.FieldTheory.LocalConstancy.Dilations
import Canon.Lemmas.FieldTheory.SmoothDilates
import Canon.Lemmas.FurtherNotions.IsolatedValues
import Canon.Models.FurtherNotions.TestFunctions.Dilate
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sanity checks for dilation actions

On the algebra of compactly supported functions in two degrees the dilations act smoothly. With the
derivative as differential they are trivial up to homotopy, by the product with the coordinate; with
zero differential no action is. On the constant algebra of a commutative Banach algebra every
bounded derivation `D` gives an action, by `t^D`. There are algebras on which the dilations act but
not the translations, and the other way round.

Dilations are isomorphisms that commute with extension maps and determine the infinitesimal
dilation, their derivative at `t = 1`. Products of dilates are smooth in all factors together. When
the dilations are trivial up to homotopy, they act trivially on the cohomology of balls. Coordinates
of infinite bases are refused, and so are dilations, products, differentials or homotopies that are
not bounded, dilations that are not smooth up to the boundary, and homotopies that do not have
square zero.
-/

namespace PrefactorizationAlgebra.DilationSanity

open CategoryTheory TopologicalSpace Set Filter CompactFunctions FurtherNotions
open FurtherNotions.TestFunctions hiding eval
open TranslationSanity
open scoped ContDiff Topology

noncomputable section

/-- The dilation of the ambient module: functions are moved, and densities are also divided by the
factor. -/
def dilateAmbient (t : ℝ) : Ambient →ₗ[ℝ] Ambient where
  toFun a := (a.1, TestFunctions.dilate t a.2.1, t⁻¹ • TestFunctions.dilate t a.2.2)
  map_add' a b := by simp
  map_smul' c a := by simp [smul_comm c]

theorem isSupportedIn_dilate {t : ℝ} {U V : Opens Line} {f : smooth} (hf : IsSupportedIn U f)
    (h : t ∈ dilationDomain U V) : IsSupportedIn V (TestFunctions.dilate t f) := by
  have hs := tsupport_dilate_subset h.1.ne' f
  refine ⟨(hf.1.isCompact.image (continuous_const_smul t)).of_isClosed_subset
    (isClosed_tsupport _) hs, hs.trans ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact h.2 y (hf.2 hy)

theorem dilateAmbient_mem {t : ℝ} {U V : Opens Line} (h : t ∈ dilationDomain U V) {p : ℤ}
    {a : Ambient} (ha : a ∈ values U p) : dilateAmbient t a ∈ values V p :=
  ⟨fun hp => ⟨(ha.1 hp).1, by simp [dilateAmbient, (ha.1 hp).2]⟩,
    fun hp => by simp [dilateAmbient, ha.2.1 hp], isSupportedIn_dilate ha.2.2.1 h,
    (isSupportedIn_dilate ha.2.2.2 h).smul t⁻¹⟩

/-- The dilation from an open to one that contains its dilate. -/
def dilation (ε : ℝ) {t : ℝ} {U V : Opens Line} (h : t ∈ dilationDomain U V) :
    (data ε).algebra.obj U ⟶ (data ε).algebra.obj V where
  f p := ModuleCat.ofHom ((dilateAmbient t).restrict fun _ ha => dilateAmbient_mem h ha)
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    ext a
    refine Subtype.ext (((data ε).complex_d V i _).trans ?_)
    refine Eq.trans ?_ (congrArg (dilateAmbient t) ((data ε).complex_d U i a).symm)
    change differential ε (dilateAmbient t a.1) = dilateAmbient t (differential ε a.1)
    simp [differential, dilateAmbient, slope_dilate, smul_comm ε]

/-- The infinitesimal dilation of the ambient module. -/
def infinitesimalDilation : Ambient →ₗ[ℝ] Ambient where
  toFun a := (0, radial a.2.1, radial a.2.2 - a.2.2)
  map_add' a b := by simp [add_sub_add_comm]
  map_smul' c a := by simp [smul_sub]

theorem isSupportedIn_radial {U : Opens Line} {f : smooth} (hf : IsSupportedIn U f) :
    IsSupportedIn U (radial f) :=
  ⟨hf.1.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_radial_subset f),
    (tsupport_radial_subset f).trans hf.2⟩

theorem infinitesimalDilation_mem {U : Opens Line} {p : ℤ} {a : Ambient} (ha : a ∈ values U p) :
    infinitesimalDilation a ∈ values U p :=
  ⟨fun hp => ⟨rfl, by simp [infinitesimalDilation, (ha.1 hp).2]⟩,
    fun hp => by simp [infinitesimalDilation, ha.2.1 hp], isSupportedIn_radial ha.2.2.1, by
      have h := (isSupportedIn_radial ha.2.2.2).add ha.2.2.2.neg
      rwa [← sub_eq_add_neg] at h⟩

/-- The infinitesimal dilation as a derivation. -/
def infinitesimalDilationDerivation (ε : ℝ) : (data ε).algebra.Derivation 0 where
  app U {p q} h := infinitesimalDilation.restrict fun a ha => by
    obtain rfl : p = q := by omega
    exact infinitesimalDilation_mem ha
  app_extend := by intros; rfl
  app_mul := by
    intro U V W hU hV hd p q r s hr hs a b
    refine Subtype.ext ?_
    change infinitesimalDilation (product a.1 b.1) =
      product (infinitesimalDilation a.1) b.1 +
        (0 * p).negOnePow • product a.1 (infinitesimalDilation b.1)
    have key : ∀ A B : Ambient, infinitesimalDilation (product A B) =
        product (infinitesimalDilation A) B + product A (infinitesimalDilation B) := fun A B => by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp [infinitesimalDilation, product_apply]
      · simp [infinitesimalDilation, product_apply, add_comm]
      · simp [infinitesimalDilation, product_apply, smul_sub, add_sub_add_comm, add_comm]
    rw [zero_mul, Int.negOnePow_zero, one_smul]
    exact key _ _

/-- A map is bounded when it multiplies the coefficient by a constant and distributions of its
values are distributions of the two functions. -/
theorem isScalarlyBoundedMap_components {ε : ℝ} {U V : Opens Line} {p q : ℤ}
    {f : values U p → values V q} (c : ℝ) (h0 : ∀ a, (f a).1.1 = c * a.1.1)
    (h : ∀ L ∈ distributions V, ∃ M ∈ distributions U, ∃ N ∈ distributions U, ∀ a,
      L (f a).1.2.1 = M a.1.2.1 ∧ L (f a).1.2.2 = N a.1.2.2) :
    IsScalarlyBoundedMap (fun φ : probes ε U p => φ.1) (fun φ : probes ε V q => φ.1) univ f := by
  intro B _ hB
  obtain ⟨⟨C₀, h₀⟩, hL⟩ := isScalarlyBounded_probes_iff.1 hB
  refine isScalarlyBounded_probes_iff.2 ⟨⟨|c| * C₀, ?_⟩, fun L hLV => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact ((congrArg abs (h0 a)).trans (abs_mul _ _)).le.trans
      (mul_le_mul_of_nonneg_left (h₀ a ha) (abs_nonneg c))
  · obtain ⟨M, hM, N, hN, hLMN⟩ := h L hLV
    obtain ⟨C, hC⟩ := hL M hM
    obtain ⟨C', hC'⟩ := hL N hN
    refine ⟨max C C', ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    rw [(hLMN a).1, (hLMN a).2]
    exact ⟨(hC a ha).1.trans (le_max_left _ _), (hC' a ha).2.trans (le_max_right _ _)⟩

theorem smul_mem_distributions {U : Opens Line} {L : smooth →ₗ[ℝ] ℝ} (hL : L ∈ distributions U)
    (c : ℝ) : c • L ∈ distributions U := fun B hB => by
  obtain ⟨C, hC⟩ := hL B hB
  exact ⟨|c| * C, fun f hf => (abs_mul _ _).trans_le
    (mul_le_mul_of_nonneg_left (hC f hf) (abs_nonneg c))⟩

/-- The dilations act smoothly on the algebra of compactly supported functions. -/
def dilations (ε : ℝ) : (data ε).algebra.DilationAction (probes ε) where
  isConvenientOn := isConvenientOn_probes ε
  isScalarlyBoundedMap_d := (action ε).isScalarlyBoundedMap_d
  isScalarlyBounded_mul := (action ε).isScalarlyBounded_mul
  dilate h := dilation ε h
  isScalarlyBoundedMap_dilate {t U V} h p := isScalarlyBoundedMap_components 1
    (fun a => (_root_.one_mul _).symm) fun L hL => by
      have hM := comp_dilate_mem_distributions hL h.1.ne' h.2
      exact ⟨_, hM, _, smul_mem_distributions hM t⁻¹, fun a => ⟨rfl, L.map_smul _ _⟩⟩
  dilate_one h hUV := by
    ext p a : 3
    refine Subtype.ext ?_
    change dilateAmbient 1 a.1 = a.1
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> ext y <;> simp [dilateAmbient, TestFunctions.dilate]
  dilate_comp {s t U V W} h h' h'' := by
    ext p a : 3
    refine Subtype.ext ?_
    change dilateAmbient t (dilateAmbient s a.1) = dilateAmbient (t * s) a.1
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> ext z
    · simp [dilateAmbient, TestFunctions.dilate, smul_smul, _root_.mul_comm]
    · simp [dilateAmbient, TestFunctions.dilate, smul_smul, _root_.mul_comm, _root_.mul_assoc,
        mul_left_comm]
  dilate_mul := by
    intro t U V W U' V' W' hx hy hz hU hV hd hU' hV' hd' p q r hr a b
    refine Subtype.ext ?_
    change dilateAmbient t (product a.1 b.1) = product (dilateAmbient t a.1) (dilateAmbient t b.1)
    have key : ∀ A B : Ambient, dilateAmbient t (product A B) =
        product (dilateAmbient t A) (dilateAmbient t B) := fun A B => by
      simp [dilateAmbient, product_apply, smul_comm t⁻¹]
    exact key _ _
  dilate_unit {t} h := by
    refine Subtype.ext ?_
    change dilateAmbient t (1, 0, 0) = (1, 0, 0)
    simp [dilateAmbient]
  deriv := infinitesimalDilationDerivation ε
  isScalarlyBoundedMap_deriv U p := isScalarlyBoundedMap_components 0 (fun a => (zero_mul _).symm)
    fun L hL => ⟨_, comp_radial_mem_distributions hL, _, smul_mem_distributions
      (comp_weight_mem_distributions (comp_slope_mem_distributions hL)) (-1), fun a => ⟨rfl, by
        change L (radial a.1.2.2 - a.1.2.2) = -1 * L (slope (weight a.1.2.2))
        rw [slope_weight, neg_one_mul, ← map_neg, neg_add, ← sub_eq_add_neg]
        rfl⟩⟩
  deriv_d U p a := by
    refine Subtype.ext ?_
    refine (congrArg infinitesimalDilation ((data ε).complex_d U p a)).trans ?_
    refine Eq.trans ?_ ((data ε).complex_d U p _).symm
    change infinitesimalDilation (differential ε a.1) = differential ε (infinitesimalDilation a.1)
    simp [infinitesimalDilation, differential, slope_radial, smul_sub]
  smooth U V p a φ hφ := by
    have hsub : ∀ {f : smooth}, IsSupportedIn U f → dilationDomain U V ⊆
        {t : ℝ | 0 < t ∧ ∀ y ∈ tsupport (f : Line → ℝ), t • y ∈ V} := fun hf t ht =>
      ⟨ht.1, fun y hy => ht.2 y (hf.2 hy)⟩
    rcases hφ with rfl | ⟨L, hL, rfl⟩ | ⟨L, hL, rfl⟩
    · exact ⟨fun _ => a.1.1, contDiffOn_const, fun t ht => ⟨rfl,
        (hasDerivWithinAt_const t _ a.1.1).congr_deriv (mul_zero _).symm⟩⟩
    · refine ⟨fun t => L (TestFunctions.dilate t a.1.2.1), ?_, fun t ht => ⟨rfl, ?_⟩⟩
      · simpa using (contDiffOn_dilate hL a.2.2.2.1.1.isCompact subset_rfl 0).mono
          (hsub a.2.2.2.1)
      · have h := (hasDerivAt_dilate hL a.2.2.2.1.1 ht.1 (hsub a.2.2.2.1 ht).2 0).hasDerivWithinAt
          (s := dilationDomain U V)
        simp only [pow_zero, _root_.one_mul, zero_add, pow_one, Nat.cast_zero, zero_smul,
          sub_zero] at h
        exact h
    · refine ⟨fun t => L (t⁻¹ • TestFunctions.dilate t a.1.2.2), ?_, fun t ht => ⟨rfl, ?_⟩⟩
      · simpa using (contDiffOn_dilate hL a.2.2.2.2.1.isCompact subset_rfl 1).mono
          (hsub a.2.2.2.2)
      · have h := (hasDerivAt_dilate hL a.2.2.2.2.1 ht.1 (hsub a.2.2.2.2 ht).2 1).hasDerivWithinAt
          (s := dilationDomain U V)
        refine (h.congr_deriv ?_).congr_of_mem (fun s _ => ?_) ht
        · change _ = t⁻¹ * L (t⁻¹ • TestFunctions.dilate t (radial a.1.2.2 - a.1.2.2))
          rw [map_smul L t⁻¹, smul_eq_mul, ← _root_.mul_assoc, ← pow_two, Nat.cast_one, one_smul]
        · rw [map_smul, smul_eq_mul, pow_one]

/-- Minus the product of the coordinate with the function of degree `1`, put in degree `0`: the
contraction with the radial vector field. -/
def contraction : Ambient →ₗ[ℝ] Ambient where
  toFun a := (0, -weight a.2.2, 0)
  map_add' a b := by simp [add_comm]
  map_smul' c a := by simp

theorem contraction_mem {U : Opens Line} {p q : ℤ} (h : p + -1 = q) {a : Ambient}
    (ha : a ∈ values U p) : contraction a ∈ values U q := by
  have hs : IsSupportedIn U (weight a.2.2) :=
    ⟨ha.2.2.2.1.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_weight_subset _),
      (tsupport_weight_subset _).trans ha.2.2.2.2⟩
  exact ⟨fun hq => ⟨rfl, by simp [contraction, ha.2.1 (show p ≠ 1 by omega)]⟩, fun _ => rfl,
    hs.neg, IsSupportedIn.zero U⟩

/-- The contraction as a derivation of degree `-1`. -/
def contractionDerivation : (data 1).algebra.Derivation (-1) where
  app U {p q} h := contraction.restrict fun a ha => contraction_mem h ha
  app_extend := by intros; rfl
  app_mul := by
    intro U V W hU hV hd p q r s hr hs a b
    refine Subtype.ext ?_
    have key : ∀ A B : Ambient, (p ≠ 0 → A.1 = 0 ∧ A.2.1 = 0) → contraction (product A B) =
        product (contraction A) B + ((-1) * p).negOnePow • product A (contraction B) := by
      intro A B hA
      by_cases hp : p = 0
      · subst hp
        simp [contraction, product_apply, add_comm]
      · obtain ⟨h, h'⟩ := hA hp
        simp [contraction, product_apply, h, h']
    exact key _ _ a.2.1

/-- The dilations of topological mechanics are trivial up to homotopy. -/
def dilationHomotopy : (dilations 1).TrivialisingHomotopy where
  η := contractionDerivation
  isScalarlyBoundedMap_η U {p q} h := isScalarlyBoundedMap_probes 0 1
    (fun a => (zero_mul _).symm) fun L hL => ⟨_, comp_weight_mem_distributions hL, fun a => by
      change |L (-weight a.1.2.2)| ≤ _ ∧ |L 0| ≤ _
      rw [map_neg, abs_neg, map_zero, abs_zero, _root_.one_mul]
      exact ⟨le_add_of_nonneg_left (abs_nonneg _), by positivity⟩⟩
  η_η U {p q r} h h' a := Subtype.ext (by
    change contraction (contraction a.1) = 0
    simp [contraction])
  η_dilate {t U V} ht {p q} h a := Subtype.ext (by
    change contraction (dilateAmbient t a.1) = dilateAmbient t (contraction a.1)
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · ext y
      simp [contraction, dilateAmbient, weight, TestFunctions.dilate]
      ring
    · simp [contraction, dilateAmbient])
  η_d U {p q r} h h' a := by
    refine Subtype.ext ?_
    have key : ∀ A : Ambient, differential 1 (contraction A) + contraction (differential 1 A) =
        infinitesimalDilation A := fun A => by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp [differential, contraction, infinitesimalDilation]
      · simp [differential, contraction, infinitesimalDilation, radial]
      · simp [differential, contraction, infinitesimalDilation, radial, slope_weight]
        abel
    exact (congrArg₂ (· + ·) (complex_d_apply 1 U (show q + 1 = p by omega) _)
      (congrArg contraction (complex_d_apply 1 U (show p + 1 = r by omega) a))).trans (key _)

/-- The infinitesimal dilation does not vanish on the bump. -/
theorem exists_radial_ne_zero : ∃ y : Line, (radial bumpFunction : Line → ℝ) y ≠ 0 := by
  obtain ⟨y, hy⟩ := exists_deriv_ne_zero
  have hs : (slope bumpFunction : Line → ℝ) y ≠ 0 := fun h => hy (neg_eq_zero.2 h)
  refine ⟨y, neg_ne_zero.2 (mul_ne_zero (fun h0 => hs ?_) hs)⟩
  obtain rfl : y = 0 := by rw [eq_coordinate_smul y, h0, zero_smul]
  change fderiv ℝ (bump : Line → ℝ) 0 direction = 0
  rw [bump.eventuallyEq_one.fderiv_eq]
  simp

/-- With zero differential the dilations are not trivial up to homotopy. -/
theorem isEmpty_dilationHomotopy : IsEmpty (dilations 0).TrivialisingHomotopy := by
  refine ⟨fun H => ?_⟩
  let a : values (ball 0 3) 0 := ⟨_, bumpFunction_mem 3 (by norm_num)⟩
  have h := H.η_d (ball 0 3) (q := -1) (r := 1) (by norm_num) (by norm_num) a
  have hη : ∀ z : values (ball 0 3) (-1), z = 0 := fun z =>
    Subtype.ext (Prod.ext (z.2.1 (by norm_num)).1
      (Prod.ext (z.2.1 (by norm_num)).2 (z.2.2.1 (by norm_num))))
  have hd : ((data 0).algebra.obj (ball 0 3)).d 0 1 a = 0 :=
    Subtype.ext (((data 0).complex_d (ball 0 3) 0 a).trans (by
      change differential 0 a.1 = 0
      simp [differential]))
  rw [hd, map_zero, add_zero, hη (H.η.app _ _ a)] at h
  replace h := ((map_zero (((data 0).algebra.obj (ball 0 3)).d (-1) 0).hom).symm.trans h)
  obtain ⟨y, hy⟩ := exists_radial_ne_zero
  exact hy (congrArg (fun z : values (ball 0 3) 0 => (z.1.2.1 : Line → ℝ) y) h.symm)

/-- A compactly supported function with zero derivative is zero. -/
theorem eq_zero_of_slope_eq_zero {f : smooth} (hf : HasCompactSupport (f : Line → ℝ))
    (h : slope f = 0) : f = 0 := by
  obtain ⟨y₀, hy₀⟩ := (ne_univ_iff_exists_notMem _).1 hf.isCompact.ne_univ
  ext y
  refine (is_const_of_fderiv_eq_zero (𝕜 := ℝ) (differentiable_coe f) (fun z => ?_) y y₀).trans
    (image_eq_zero_of_notMem_tsupport hy₀)
  rw [(hasFDerivAt_slope f z).fderiv, h]
  exact zero_smul ℝ coordinate

/-- In topological mechanics the infinitesimal dilation of an exact element of the whole space can
be non-zero; a homotopy formula with another sign or a missing term would make it vanish. -/
theorem exists_homotopy_and_deriv_d_ne_zero :
    ∃ (F : PrefactorizationAlgebra.{0} ℝ Line)
      (P : ∀ (U : Opens Line) (p : ℤ), Set ((F.obj U).X p → ℝ)) (δ : F.DilationAction P),
      Nonempty δ.TrivialisingHomotopy ∧ ∃ (p : ℤ) (a : (F.obj ⊤).X p),
        δ.deriv.app ⊤ (add_zero (p + 1)) ((F.obj ⊤).d p (p + 1) a) ≠ 0 := by
  let a : values ⊤ 0 := ⟨_, (data 1).mono le_top 0 (bumpFunction_mem 3 (by norm_num))⟩
  refine ⟨_, _, dilations 1, ⟨dilationHomotopy⟩, 0, a, fun h => ?_⟩
  rw [(dilations 1).deriv_d ⊤ 0 a] at h
  have h0 : differential 1 (infinitesimalDilation a.1) = 0 :=
    ((data 1).complex_d ⊤ 0 _).symm.trans
      (congrArg (fun z : values (⊤ : Opens Line) (0 + 1) => z.1) h)
  have h' : slope (radial bumpFunction) = 0 := by
    simpa [differential, infinitesimalDilation, a] using congrArg (fun z : Ambient => z.2.2) h0
  obtain ⟨y, hy⟩ := exists_radial_ne_zero
  refine hy (congrArg (fun f : smooth => (f : Line → ℝ) y) (eq_zero_of_slope_eq_zero ?_ h'))
  exact (isSupportedIn_radial (bumpFunction_mem 3 (by norm_num)).2.2.1).1

section General

variable {n : ℕ} {R : Type} [CommRing R] [Algebra ℝ R]
  {F : PrefactorizationAlgebra.{0} R (EuclideanSpace ℝ (Fin n))}
  {P : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ), Set ((F.obj U).X p → ℝ)}

/-- Dilations by equal factors are equal. -/
theorem dilate_congr (δ : F.DilationAction P) {s t : ℝ} (e : s = t)
    {U V : Opens (EuclideanSpace ℝ (Fin n))} (h : s ∈ dilationDomain U V)
    (h' : t ∈ dilationDomain U V) : δ.dilate h = δ.dilate h' := by
  subst e
  rfl

/-- Dilations commute with extension maps. -/
theorem dilate_extend (δ : F.DilationAction P) {t : ℝ}
    {U U' V V' : Opens (EuclideanSpace ℝ (Fin n))} (h : t ∈ dilationDomain U V)
    (h' : t ∈ dilationDomain U' V') (hU : U ≤ U') (hV : V ≤ V') :
    δ.dilate h ≫ F.extend hV = F.extend hU ≫ δ.dilate h' := by
  have hV1 : (1 : ℝ) ∈ dilationDomain V V' := ⟨one_pos, fun y hy => by simpa using hV hy⟩
  have hU1 : (1 : ℝ) ∈ dilationDomain U U' := ⟨one_pos, fun y hy => by simpa using hU hy⟩
  have ht : t ∈ dilationDomain U V' := ⟨h.1, fun y hy => hV (h.2 y hy)⟩
  rw [← δ.dilate_one hV1, ← δ.dilate_one hU1, δ.dilate_comp h hV1 (by simpa using ht),
    δ.dilate_comp hU1 h' (by simpa using ht)]
  exact dilate_congr δ (by simp) _ _

/-- **Dilations are isomorphisms**: dilating there and back is the identity. -/
theorem dilate_comp_dilate_inv (δ : F.DilationAction P) {t : ℝ}
    {U V : Opens (EuclideanSpace ℝ (Fin n))} (h : t ∈ dilationDomain U V)
    (h' : t⁻¹ ∈ dilationDomain V U) :
    δ.dilate h ≫ δ.dilate h' = 𝟙 (F.obj U) := by
  have h1 : (1 : ℝ) ∈ dilationDomain U U := ⟨one_pos, fun y hy => by simpa using hy⟩
  have e : t⁻¹ * t = 1 := inv_mul_cancel₀ h.1.ne'
  rw [δ.dilate_comp h h' (e ▸ h1), dilate_congr δ e _ h1, δ.dilate_one h1 le_rfl, F.extend_refl]

/-- The linear forms of the values are linear over the real numbers. -/
theorem probe_add (δ : F.DilationAction P) (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ)
    (φ : (F.obj U).X p → ℝ) (hφ : φ ∈ P U p) (c : ℝ) (a b : (F.obj U).X p) :
    φ (algebraMap ℝ R c • a + b) = c * φ a + φ b := by
  let _ := Module.compHom ((F.obj U).X p) (algebraMap ℝ R)
  have hc := δ.isConvenientOn U p
  have e := hc.map_add ⟨φ, hφ⟩ (c • a) trivial b trivial
  rw [hc.map_smul ⟨φ, hφ⟩ c a trivial] at e
  exact e

/-- The linear forms of the values separate points. -/
theorem separating (δ : F.DilationAction P) (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ)
    (a b : (F.obj U).X p) (h : ∀ φ ∈ P U p, φ a = φ b) : a = b := by
  let _ := Module.compHom ((F.obj U).X p) (algebraMap ℝ R)
  have hc := δ.isConvenientOn U p
  refine sub_eq_zero.1 (hc.eq_zero _ trivial fun φ => ?_)
  have e := hc.map_add φ (a - b) trivial b trivial
  rw [sub_add_cancel, h φ φ.2] at e
  exact right_eq_add.1 e

/-- Everything can be dilated inside the whole space. -/
theorem exp_mem_dilationDomain (s : ℝ) (U : Opens (EuclideanSpace ℝ (Fin n))) :
    Real.exp s ∈ dilationDomain U ⊤ :=
  ⟨Real.exp_pos s, fun _ _ => trivial⟩

/-- **The infinitesimal dilation is the derivative of the dilations**: in the value of the whole
space the dilates of an element by `e^s` have the dilates of its infinitesimal dilation for
derivative in `s`. -/
theorem hasDerivAt_dilate_exp (δ : F.DilationAction P) (U : Opens (EuclideanSpace ℝ (Fin n)))
    (p : ℤ) (a : (F.obj U).X p) (φ : (F.obj ⊤).X p → ℝ) (hφ : φ ∈ P ⊤ p) (s : ℝ) :
    HasDerivAt (fun s => φ ((δ.dilate (exp_mem_dilationDomain s U)).f p a))
      (φ ((δ.dilate (exp_mem_dilationDomain s U)).f p (δ.deriv.app U (add_zero p) a))) s := by
  obtain ⟨g, -, hg⟩ := δ.smooth U ⊤ p a φ hφ
  have hD : dilationDomain U ⊤ ∈ 𝓝 (Real.exp s) :=
    Filter.mem_of_superset (Ioi_mem_nhds (Real.exp_pos s)) fun t ht => ⟨ht, fun _ _ => trivial⟩
  have h := ((hg _ (exp_mem_dilationDomain s U)).2.hasDerivAt hD).comp s (Real.hasDerivAt_exp s)
  rw [mul_right_comm, inv_mul_cancel₀ (Real.exp_ne_zero s), _root_.one_mul] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun u =>
    (hg _ (exp_mem_dilationDomain u U)).1.symm)

/-- The infinitesimal dilation is determined by the dilations, after extension to an open that
contains the dilates by all factors slightly larger than one. -/
theorem extend_deriv_unique (δ δ' : F.DilationAction P) {U V : Opens (EuclideanSpace ℝ (Fin n))}
    (h : ∀ t (ht : t ∈ dilationDomain U V), δ.dilate ht = δ'.dilate ht) (hUV : U ≤ V) {ε : ℝ}
    (hε : 1 < ε) (hV : Ico 1 ε ⊆ dilationDomain U V) {p : ℤ} (a : (F.obj U).X p) :
    (F.extend hUV).f p (δ.deriv.app U (add_zero p) a) =
      (F.extend hUV).f p (δ'.deriv.app U (add_zero p) a) := by
  have h1 : 1 ∈ dilationDomain U V := hV ⟨le_rfl, hε⟩
  refine separating δ V p _ _ fun φ hφ => ?_
  obtain ⟨g, -, hg⟩ := δ.smooth U V p a φ hφ
  obtain ⟨g', -, hg'⟩ := δ'.smooth U V p a φ hφ
  have e := ((uniqueDiffOn_Ico 1 ε 1 ⟨le_rfl, hε⟩).mono hV).eq_deriv _ (hg 1 h1).2
    ((hg' 1 h1).2.congr_of_mem (fun t ht => by rw [(hg t ht).1, (hg' t ht).1, h t ht]) h1)
  rwa [inv_one, _root_.one_mul, _root_.one_mul, δ.dilate_one h1 hUV, δ'.dilate_one h1 hUV] at e

/-- Where the value of an open embeds in that of the whole space, as for observables, its
infinitesimal dilation is determined by the dilations. -/
theorem deriv_unique (δ δ' : F.DilationAction P)
    (h : ∀ {t} {U V : Opens (EuclideanSpace ℝ (Fin n))} (e : t ∈ dilationDomain U V),
      δ.dilate e = δ'.dilate e) (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ)
    (inj : Function.Injective ((F.extend (le_top : U ≤ ⊤)).f p)) (a : (F.obj U).X p) :
    δ.deriv.app U (add_zero p) a = δ'.deriv.app U (add_zero p) a :=
  inj (extend_deriv_unique δ δ' (fun _ ht => h ht) le_top one_lt_two
    (fun _ ht => ⟨one_pos.trans_le ht.1, fun _ _ => trivial⟩) a)

/-- **Products of dilates are smooth in all factors together**, though an action asks this of single
dilates only. -/
theorem exists_contDiffOn_prod (δ : F.DilationAction P) {k : ℕ}
    (U : Fin k → Opens (EuclideanSpace ℝ (Fin n))) (W : Opens (EuclideanSpace ℝ (Fin n)))
    {p : Fin k → ℤ} {r : ℤ} (hr : ∑ j, p j = r) (a : ∀ j, (F.obj (U j)).X (p j))
    (φ : (F.obj W).X r → ℝ) (hφ : φ ∈ P W r) : ∃ g : (Fin k → ℝ) → ℝ,
      ContDiffOn ℝ ∞ g (interior {s | ∃ V : Fin k → Opens (EuclideanSpace ℝ (Fin n)),
        (∀ j, V j ≤ W) ∧ (Pairwise fun i j => Disjoint (V i) (V j)) ∧
          ∀ j, Real.exp (s j) ∈ dilationDomain (U j) (V j)}) ∧
      ∀ (s : Fin k → ℝ) (V : Fin k → Opens (EuclideanSpace ℝ (Fin n))) (hV : ∀ j, V j ≤ W)
        (hd : Pairwise fun i j => Disjoint (V i) (V j))
        (h : ∀ j, Real.exp (s j) ∈ dilationDomain (U j) (V j)),
        g s = φ (F.prod V hV hd hr fun j => (δ.dilate (h j)).f (p j) (a j)) :=
  (δ.exists_contDiffOn_dilates U W hr a hφ).imp fun _ hg =>
    ⟨hg.1, fun s V hV hd h => (hg.2 s V hV hd h).1⟩

/-- A homotopy commutes with the infinitesimal dilation. -/
theorem deriv_η {δ : F.DilationAction P} (H : δ.TrivialisingHomotopy)
    (U : Opens (EuclideanSpace ℝ (Fin n))) {p q : ℤ} (h : p + -1 = q) (a : (F.obj U).X p) :
    δ.deriv.app U (add_zero q) (H.η.app U h a) = H.η.app U h (δ.deriv.app U (add_zero p) a) := by
  subst h
  rw [← H.η_d U (q := p + -1 + -1) rfl (r := p) rfl, ← H.η_d U rfl (r := p + 1) (by omega) a,
    H.η_η, map_zero, zero_add, map_add, H.η_η, add_zero]

/-- A closed element has an exact infinitesimal dilation when the dilations are trivial up to
homotopy. -/
theorem deriv_exact_of_closed {δ : F.DilationAction P} (H : δ.TrivialisingHomotopy)
    (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ) (a : (F.obj U).X p)
    (ha : (F.obj U).d p (p + 1) a = 0) :
    ∃ b : (F.obj U).X (p + -1), (F.obj U).d (p + -1) p b = δ.deriv.app U (add_zero p) a := by
  refine ⟨H.η.app U rfl a, ?_⟩
  have := H.η_d U (q := p + -1) (r := p + 1) rfl (by omega) a
  rwa [ha, map_zero, add_zero] at this

end General

/-- For balls about the origin the factors run over a half-open interval, so that smoothness is
asked at one of its ends as well. -/
theorem dilationDomain_ball {n : ℕ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    dilationDomain (n := n + 1) ⟨Metric.ball 0 r, Metric.isOpen_ball⟩
      ⟨Metric.ball 0 s, Metric.isOpen_ball⟩ = Ioc 0 (s / r) := by
  ext t
  refine and_congr_right fun ht => ⟨fun h => ?_, fun h y hy => ?_⟩
  · by_contra! hlt
    have ht' : s < t * r := (div_lt_iff₀ hr).1 hlt
    have h1 := h (EuclideanSpace.single 0 (s / t)) (by
      change _ ∈ Metric.ball _ _
      rw [mem_ball_zero_iff, PiLp.norm_single, Real.norm_of_nonneg (by positivity),
        div_lt_iff₀' ht]
      exact ht')
    change _ ∈ Metric.ball _ _ at h1
    rw [mem_ball_zero_iff, norm_smul, PiLp.norm_single, Real.norm_of_nonneg ht.le,
      Real.norm_of_nonneg (by positivity), mul_div_cancel₀ _ ht.ne'] at h1
    exact lt_irrefl s h1
  · change _ ∈ Metric.ball _ _ at hy ⊢
    rw [mem_ball_zero_iff] at hy ⊢
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    exact (mul_lt_mul_of_pos_left hy ht).trans_le ((le_div_iff₀ hr).1 h)

/-- **Dilations act trivially on the cohomology of balls** about the origin when they are trivial up
to homotopy: a closed element and its dilates into the ball differ by a boundary. -/
theorem exists_d_eq_dilate_sub_ball {n : ℕ} {R : Type} [CommRing R] [Algebra ℝ R]
    {F : PrefactorizationAlgebra.{0} R (EuclideanSpace ℝ (Fin (n + 1)))}
    {P : ∀ (U : Opens (EuclideanSpace ℝ (Fin (n + 1)))) (p : ℤ), Set ((F.obj U).X p → ℝ)}
    {δ : F.DilationAction P} (H : δ.TrivialisingHomotopy) {r : ℝ} (hr : 0 < r) {t : ℝ}
    (ht : t ∈ dilationDomain (n := n + 1) ⟨Metric.ball 0 r, Metric.isOpen_ball⟩
      ⟨Metric.ball 0 r, Metric.isOpen_ball⟩) {p q s : ℤ} (hq : p + -1 = q) (hs : s + -1 = p)
    (a : (F.obj ⟨Metric.ball 0 r, Metric.isOpen_ball⟩).X p)
    (ha : (F.obj ⟨Metric.ball 0 r, Metric.isOpen_ball⟩).d p s a = 0) :
    ∃ b, (F.obj ⟨Metric.ball 0 r, Metric.isOpen_ball⟩).d q p b = (δ.dilate ht).f p a - a := by
  have h := dilationDomain_ball (n := n) hr hr
  rw [div_self hr.ne'] at h
  exact δ.exists_d_eq_dilate_sub H h.ge (h ▸ ht) hq hs a ha

/-- On compactly supported functions with zero differential no action of the dilations at all is
trivial up to homotopy. -/
theorem isEmpty_trivialisingHomotopy (δ : (data 0).algebra.DilationAction (probes 0)) :
    IsEmpty δ.TrivialisingHomotopy :=
  ⟨fun H => not_isLocallyConstantOnBalls (δ.isLocallyConstantOnBalls H (action 0))⟩

/-- Smoothness is tested by linear functions: on the constant algebra no action has the square of
the value among its forms. -/
theorem isEmpty_dilationAction_squareProbes :
    IsEmpty ((constant 1 ℝ).DilationAction squareProbes) := by
  refine ⟨fun δ => ?_⟩
  have h := probe_add δ ⊥ 0 _ (Or.inr rfl) 1 (constant 1 ℝ).one (constant 1 ℝ).one
  change ((1 : ℝ) * 1 + 1) * (1 * 1 + 1) = 1 * (1 * 1) + 1 * 1 at h
  norm_num at h

/-- **Coordinates of bases are no differentiable structure**: on an algebra with a value of infinite
dimension no action has the coordinates of bases of the values for its linear forms. -/
theorem isEmpty_dilationAction_basis {n : ℕ}
    (F : PrefactorizationAlgebra.{0} ℝ (EuclideanSpace ℝ (Fin n)))
    {ι : Opens (EuclideanSpace ℝ (Fin n)) → ℤ → Type}
    (b : ∀ U p, Module.Basis (ι U p) ℝ ((F.obj U).X p))
    (h : ∃ U p, Infinite (ι U p)) :
    IsEmpty (F.DilationAction fun U p => range fun i => ⇑((b U p).coord i)) := by
  obtain ⟨U, p, _⟩ := h
  refine ⟨fun δ => ConvenientBasis.not_isConvenientOn (b U p) ?_⟩
  convert δ.isConvenientOn U p

/-- **Products are bounded**: an algebra of sequences with an unbounded product has no action. -/
theorem isEmpty_dilationAction_unbounded_mul :
    IsEmpty ((SequenceAlgebra.algebra Line 0 1).DilationAction
      fun _ => SequenceAlgebra.coordinates) := by
  refine ⟨fun δ => ?_⟩
  have hB := δ.isScalarlyBounded_mul (U := ⊥) (V := ⊥) (W := ⊥) le_rfl le_rfl disjoint_bot_left
    (add_zero 0) _ _ SequenceAlgebra.isScalarlyBounded_peak SequenceAlgebra.isScalarlyBounded_peak
  refine SequenceAlgebra.not_isScalarlyBounded (p := 0) ?_ hB
  refine fun n => ⟨_, ⟨_, ⟨n, rfl⟩, _, ⟨1, rfl⟩, rfl⟩, ?_⟩
  change (SequenceAlgebra.product 1 (SequenceAlgebra.peak n).1 (SequenceAlgebra.peak 1).1).2.1 0 +
    (SequenceAlgebra.product 1 (SequenceAlgebra.peak n).1 (SequenceAlgebra.peak 1).1).2.2 0 = n
  rw [SequenceAlgebra.product_apply, SequenceAlgebra.total_peak, SequenceAlgebra.total_peak]
  simp [SequenceAlgebra.step_zero, SequenceAlgebra.peak_fst]

/-- **Differentials are bounded**: a complex of sequences with an unbounded differential has no
action. -/
theorem isEmpty_dilationAction_unbounded_d :
    IsEmpty ((SequenceAlgebra.algebra Line 1 0).DilationAction
      fun _ => SequenceAlgebra.coordinates) := by
  refine ⟨fun δ => ?_⟩
  have hB := δ.isScalarlyBoundedMap_d ⊥ 0 1 _ (subset_univ _) SequenceAlgebra.isScalarlyBounded_peak
  refine SequenceAlgebra.not_isScalarlyBounded (p := 1) ?_ hB
  refine fun n => ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, (congrArg
    (fun z : SequenceAlgebra.Ambient => z.2.1 0 + z.2.2 0)
      (SequenceAlgebra.complex_d 1 0 (SequenceAlgebra.peak n))).trans ?_⟩
  change (0 : ℝ) + (1 : ℝ) * (SequenceAlgebra.total (SequenceAlgebra.peak n).1.2.1 *
    SequenceAlgebra.step 0) = n
  rw [SequenceAlgebra.total_peak, SequenceAlgebra.step_zero]
  simp

/-- **Dilations are bounded**: sequences moved along a linear map that is not bounded, each of
them smoothly, form no action. -/
theorem not_exists_dilate_eq_slide :
    ¬∃ δ : (SequenceAlgebra.algebra Line 0 0).DilationAction
        fun _ => SequenceAlgebra.coordinates,
      ∀ (t : ℝ) (U V : Opens Line) (h : t ∈ dilationDomain U V)
        (a : SequenceAlgebra.values 0), Subtype.val (show SequenceAlgebra.values 0 from
          (δ.dilate h).f 0 a) = SequenceAlgebra.slide (Real.log t) a.1 := by
  rintro ⟨δ, h⟩
  have he : Real.exp 1 ∈ dilationDomain (⊥ : Opens Line) ⊥ := ⟨Real.exp_pos 1, fun y hy => hy.elim⟩
  have hB := δ.isScalarlyBoundedMap_dilate he 0 _ (subset_univ _)
    SequenceAlgebra.isScalarlyBounded_peak
  refine SequenceAlgebra.not_isScalarlyBounded (p := 0) ?_ hB
  refine fun n => ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, (congrArg
    (fun z : SequenceAlgebra.Ambient => z.2.1 0 + z.2.2 0) (h _ _ _ he _)).trans ?_⟩
  simp [SequenceAlgebra.slide_apply, SequenceAlgebra.drift, SequenceAlgebra.wild_apply,
    SequenceAlgebra.total_peak, SequenceAlgebra.peak_zero, SequenceAlgebra.peak_snd,
    SequenceAlgebra.step_zero]

/-- **Homotopies are bounded**: on sequences in two degrees an unbounded linear map of degree `-1`
is part of no homotopy. -/
theorem not_exists_η_eq_wild (δ : (SequenceAlgebra.algebra Line 0 0).DilationAction
      fun _ => SequenceAlgebra.coordinates) :
    ¬∃ H : δ.TrivialisingHomotopy, ∀ a : SequenceAlgebra.values 1,
      Subtype.val (show SequenceAlgebra.values 0 from
        H.η.app ⊥ (by norm_num : (1 : ℤ) + -1 = 0) a) =
          (0, SequenceAlgebra.wild a.1.2.2, 0) := by
  rintro ⟨H, h⟩
  have hB := H.isScalarlyBoundedMap_η ⊥ (by norm_num : (1 : ℤ) + -1 = 0)
    {a : SequenceAlgebra.values 1 | ∃ n, a.1.2.2 = (SequenceAlgebra.peak n).1.2.1} (subset_univ _)
    (SequenceAlgebra.isScalarlyBounded_iff.2 ⟨⟨0, fun a _ => by simp [(a.2.1 one_ne_zero).1]⟩,
      fun i => ((SequenceAlgebra.isScalarlyBounded_iff.1
        SequenceAlgebra.isScalarlyBounded_peak).2 i).imp fun C hC a ⟨n, hn⟩ => by
          have := hC _ ⟨n, rfl⟩
          rw [(a.2.1 one_ne_zero).2, hn]
          exact ⟨by simpa using (abs_nonneg _).trans this.1, this.1⟩⟩)
  refine SequenceAlgebra.not_isScalarlyBounded (p := 0) (fun n => ?_) hB
  let a : SequenceAlgebra.values 1 := ⟨(0, 0, (SequenceAlgebra.peak n).1.2.1),
    fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h⟩
  refine ⟨_, ⟨a, ⟨n, rfl⟩, rfl⟩,
    (congrArg (fun z : SequenceAlgebra.Ambient => z.2.1 0 + z.2.2 0) (h a)).trans ?_⟩
  simp [a, SequenceAlgebra.wild_apply, SequenceAlgebra.total_peak, SequenceAlgebra.step_zero]

section Banach

variable {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- A bounded derivation `D` of a commutative Banach algebra is the infinitesimal dilation of an
action on the constant algebra, by the automorphisms `t^D = exp (log t • D)`. -/
def powerAction (D : A →L[ℝ] A) (hD : ∀ a b, D (a * b) = D a * b + a * D b) :
    (constant 1 A).DilationAction (constantForms A) where
  isConvenientOn := (expAction D hD).isConvenientOn
  isScalarlyBoundedMap_d := (expAction D hD).isScalarlyBoundedMap_d
  isScalarlyBounded_mul := (expAction D hD).isScalarlyBounded_mul
  dilate {t U V} _ := translateValue (DerivationFlow.flow D (Real.log t)) U V
  isScalarlyBoundedMap_dilate _ p := isScalarlyBoundedMap_mapValue _ _ _ p
  dilate_one _ _ := by
    ext p a : 3
    refine Subtype.ext ((congrArg (fun s => DerivationFlow.flow D s _) Real.log_one).trans ?_)
    exact congrArg (fun f : A →L[ℝ] A => f _) (DerivationFlow.flow_zero D)
  dilate_comp {s t} _ _ _ h h' _ := by
    ext p a : 3
    refine Subtype.ext ((DerivationFlow.flow_add D (Real.log s) (Real.log t) _).symm.trans ?_)
    exact congrArg (fun u => DerivationFlow.flow D u _)
      ((_root_.add_comm _ _).trans (Real.log_mul h'.1.ne' h.1.ne').symm)
  dilate_mul := by
    intros
    exact Subtype.ext (DerivationFlow.flow_mul hD _ _ _)
  dilate_unit _ := Subtype.ext (DerivationFlow.flow_one hD _)
  deriv := mapDerivation D hD
  isScalarlyBoundedMap_deriv U p := isScalarlyBoundedMap_mapValue D U U p
  deriv_d := (expAction D hD).deriv_d 0
  smooth U V p a φ hφ := by
    obtain ⟨f, rfl⟩ := hφ
    refine ⟨fun t => f (DerivationFlow.flow D (Real.log t) (element a)), ?_, fun t h => ⟨rfl, ?_⟩⟩
    · exact (f.contDiff.comp (DerivationFlow.contDiff_flow D _)).comp_contDiffOn
        (Real.contDiffOn_log.mono fun t ht => ht.1.ne')
    · have h' := (f.hasFDerivAt.comp_hasDerivAt _
        (DerivationFlow.hasDerivAt_flow D (element a) (Real.log t))).comp t
          (Real.hasDerivAt_log h.1.ne')
      rw [_root_.mul_comm] at h'
      exact h'.hasDerivWithinAt

/-- On the dual numbers dilations can scale `ε` by any power of the factor. -/
theorem exists_dilate_epsilon (c : ℝ) :
    ∃ δ : (constant 1 (DualNumber ℝ)).DilationAction (constantForms (DualNumber ℝ)),
      ∀ (t : ℝ) (U V : Opens Line) (h : t ∈ dilationDomain U V),
        (δ.dilate h).f 0 (epsilon U) = t ^ c • epsilon V := by
  let D := c • (TrivSqZeroExt.inrCLM ℝ ℝ).comp (TrivSqZeroExt.sndCLM ℝ ℝ)
  have hD : D DualNumber.eps = c • DualNumber.eps := by ext <;> simp [D]
  refine ⟨powerAction D fun a b => ?_, fun t U V h => Subtype.ext ?_⟩
  · ext <;> simp [D]
    ring
  · refine (DerivationFlow.flow_eigenvector D hD (Real.log t)).trans ?_
    exact congrArg (fun r : ℝ => r • DualNumber.eps)
      ((congrArg Real.exp (_root_.mul_comm _ _)).trans (Real.rpow_def_of_pos h.1 c).symm)

/-- Dilations by automorphisms that depend discontinuously on the factor are no smooth action: on
the dual numbers, scaling `ε` by the exponential of an additive discontinuous function of the
logarithm of the factor obeys every law of an action and is not one. -/
theorem exists_automorphisms_not_smooth :
    ∃ f : ℝ →+ ℝ,
      (∀ s t : ℝ, 0 < s → 0 < t → Real.exp (f (Real.log (s * t))) =
        Real.exp (f (Real.log s)) * Real.exp (f (Real.log t))) ∧
      ∀ δ : (constant 1 (DualNumber ℝ)).DilationAction (constantForms (DualNumber ℝ)),
        ¬ ∀ (t : ℝ) (U V : Opens Line) (h : t ∈ dilationDomain U V),
          (δ.dilate h).f 0 (epsilon U) = Real.exp (f (Real.log t)) • epsilon V := by
  obtain ⟨f, -, hf⟩ := TranslationSanity.exists_automorphisms_not_smooth
  refine ⟨f, fun s t hs ht => by rw [Real.log_mul hs.ne' ht.ne', map_add, Real.exp_add],
    fun δ hδ => ?_⟩
  obtain ⟨g, hg, hg'⟩ := δ.smooth ⊤ ⊤ 0 (epsilon ⊤) _ ⟨TrivSqZeroExt.sndCLM ℝ ℝ, rfl⟩
  have hval : ∀ s : ℝ, g (Real.exp s) = Real.exp (f s) := fun s => by
    rw [(hg' _ (exp_mem_dilationDomain s ⊤)).1, hδ, Real.log_exp]
    exact mul_one (Real.exp (f s))
  have hc : Continuous fun s : ℝ => g (Real.exp s) :=
    hg.continuousOn.comp_continuous Real.continuous_exp fun s => exp_mem_dilationDomain s ⊤
  have hfc : Continuous f := by
    have : Continuous fun s => Real.log (g (Real.exp s)) :=
      hc.log fun s => by rw [hval]; exact Real.exp_ne_zero _
    simpa [hval] using this
  obtain ⟨τ, hτ⟩ := exists_translate_epsilon (f 1)
  refine hf τ fun x U V h => (hτ x U V h).trans ?_
  have h1 := map_real_smul f hfc (x 0) 1
  rw [smul_eq_mul, smul_eq_mul, mul_one] at h1
  rw [h1, _root_.mul_comm]

end Banach

/-- **Smoothness is asked up to the boundary**: when proper inclusions forget the elements of a
module, these vanish under all smaller dilations of a ball into itself, but not under the dilation
by one; so there is no action, whatever the linear forms. -/
theorem isEmpty_dilationAction_isolatedValues
    (P : ∀ (U : Opens Line) (p : ℤ), Set (((IsolatedValues.algebra Line ℝ).obj U).X p → ℝ)) :
    IsEmpty ((IsolatedValues.algebra Line ℝ).DilationAction P) := by
  refine ⟨fun δ => ?_⟩
  let F := IsolatedValues.algebra Line ℝ
  let B (r : ℝ) : Opens Line := ⟨Metric.ball 0 r, Metric.isOpen_ball⟩
  have hmem : ∀ (r : ℝ) (y : Line), y ∈ B r ↔ ‖y‖ < r := fun r y => mem_ball_zero_iff
  have hdir : ∀ r : ℝ, 0 < r → ‖r • direction‖ = r := fun r hr => by
    simp [direction, norm_smul, abs_of_pos hr]
  have hdom : ∀ r s t : ℝ, 0 < t → t * r ≤ s → t ∈ dilationDomain (B r) (B s) :=
    fun r s t ht h => ⟨ht, fun y hy => by
      rw [hmem] at hy ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      exact (mul_lt_mul_of_pos_left hy ht).trans_le h⟩
  have hB : ¬ (B 1 = ⊥ ∨ B 1 = ⊤) := by
    rintro (h | h)
    · have h0 : (0 : Line) ∈ B 1 := (hmem 1 0).2 (by simp)
      rw [h] at h0
      exact h0
    · have h2 : (2 : ℝ) • direction ∈ B 1 := h ▸ trivial
      rw [hmem, hdir 2 two_pos] at h2
      norm_num at h2
  let a : (F.obj (B 1)).X 0 := (⟨(0, 1, 0), fun h => absurd rfl h, fun _ => rfl,
    fun h => absurd h hB⟩ : IsolatedValues.values ℝ (B 1) 0)
  -- a linear form that does not vanish on the element
  obtain ⟨φ, hφ, hφa⟩ : ∃ φ ∈ P (B 1) 0, φ a ≠ φ 0 := by
    by_contra! h
    exact one_ne_zero (congrArg (fun b : IsolatedValues.values ℝ (B 1) 0 => b.1.2.1)
      (separating δ (B 1) 0 a 0 h))
  obtain ⟨g, hg, hg'⟩ := δ.smooth (B 1) (B 1) 0 a φ hφ
  have h1 := hdom 1 1 1 one_pos (mul_one 1).le
  -- smaller dilations of the ball into itself factor through a smaller ball
  have hlt : ∀ t ∈ Ioo (0 : ℝ) 1, g t = φ 0 := fun t ht => by
    have hW := hdom 1 t t ht.1 (mul_one t).le
    have hWB : B t ≤ B 1 := Metric.ball_subset_ball ht.2.le
    have hW1 := hdom t 1 1 one_pos ((_root_.one_mul t).trans_le ht.2.le)
    have ht1 := hdom 1 1 t ht.1 ((mul_one t).trans_le ht.2.le)
    have htop : t ∈ dilationDomain (⊤ : Opens Line) ⊤ := ⟨ht.1, fun _ _ => trivial⟩
    have hne : IsolatedValues.keep (B t) (B 1) = 0 := if_neg fun e => by
      have h2 : t • direction ∈ B 1 := (hmem _ _).2 ((hdir t ht.1).trans_lt ht.2)
      rw [← e, hmem, hdir t ht.1] at h2
      exact lt_irrefl t h2
    have h0 : (F.extend (le_top : B 1 ≤ ⊤)).f 0 a = 0 := Subtype.ext (Prod.ext rfl (by
      change IsolatedValues.keep (B 1) ⊤ • ((1 : ℝ), (0 : ℝ)) = 0
      rw [IsolatedValues.keep, if_neg fun e => hB (Or.inr e), zero_smul]))
    have hb : (F.extend (le_top : B t ≤ ⊤)).f 0 ((δ.dilate hW).f 0 a) = 0 :=
      (congrArg (fun f : F.obj (B 1) ⟶ F.obj ⊤ => f.f 0 a)
        (dilate_extend δ hW htop le_top le_top)).trans
          ((congrArg ((δ.dilate htop).f 0) h0).trans (map_zero ((δ.dilate htop).f 0).hom))
    have hz : (F.extend hWB).f 0 ((δ.dilate hW).f 0 a) = 0 := Subtype.ext (Prod.ext
      (congrArg (fun c : IsolatedValues.values ℝ (⊤ : Opens Line) 0 => c.1.1) hb) (by
        change IsolatedValues.keep (B t) (B 1) • (Subtype.val
          (show IsolatedValues.values ℝ (B t) 0 from (δ.dilate hW).f 0 a)).2 = 0
        rw [hne, zero_smul]))
    rw [(hg' t ht1).1, ← hz, ← δ.dilate_one hW1 hWB]
    change φ ((δ.dilate ht1).f 0 a) = φ ((δ.dilate hW ≫ δ.dilate hW1).f 0 a)
    rw [δ.dilate_comp hW hW1 ((_root_.one_mul t).symm ▸ ht1),
      dilate_congr δ (_root_.one_mul t) _ ht1]
  have hg1 : g 1 = φ a := by
    rw [(hg' 1 h1).1, δ.dilate_one h1 le_rfl, F.extend_refl]
    rfl
  have hsub : Ioo (0 : ℝ) 1 ⊆ dilationDomain (B 1) (B 1) := fun t ht =>
    hdom 1 1 t ht.1 ((mul_one t).trans_le ht.2.le)
  have : (𝓝[Ioo (0 : ℝ) 1] 1).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]
    exact ⟨zero_le_one, le_rfl⟩
  exact hφa (hg1.symm.trans (tendsto_nhds_unique
    ((hg.continuousOn 1 h1).mono_left (nhdsWithin_mono _ hsub)) (tendsto_const_nhds.congr'
      (eventually_mem_nhdsWithin.mono fun t ht => (hlt t ht).symm))))

/-- The product of the real numbers with a module of square zero. -/
def times : ℝ × (ℤ → ℝ) →ₗ[ℝ] ℝ × (ℤ → ℝ) →ₗ[ℝ] ℝ × (ℤ → ℝ) :=
  LinearMap.mk₂ ℝ (fun a b => (a.1 * b.1, a.1 • b.2 + b.1 • a.2))
    (fun a a' b => Prod.ext (add_mul _ _ _) (by simp only [Prod.fst_add, Prod.snd_add]; module))
    (fun c a b => Prod.ext (_root_.mul_assoc _ _ _) (by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; module))
    (fun a b b' => Prod.ext (mul_add _ _ _) (by simp only [Prod.fst_add, Prod.snd_add]; module))
    (fun c a b => Prod.ext (mul_left_comm _ _ _) (by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; module))

theorem times_apply (a b : ℝ × (ℤ → ℝ)) : times a b = (a.1 * b.1, a.1 • b.2 + b.1 • a.2) :=
  rfl

/-- The real numbers, with a module of square zero that has one basis vector in each degree. -/
def ladder : SubmoduleData ℝ Line where
  E := ℝ × (ℤ → ℝ)
  S _ p :=
    { carrier := {a | (p ≠ 0 → a.1 = 0) ∧ ∀ q ≠ p, a.2 q = 0}
      add_mem' := fun ha hb => ⟨fun h => by simp [ha.1 h, hb.1 h],
        fun q h => by simp [ha.2 q h, hb.2 q h]⟩
      zero_mem' := ⟨fun _ => rfl, fun _ _ => rfl⟩
      smul_mem' := fun c a ha => ⟨fun h => by simp [ha.1 h], fun q h => by simp [ha.2 q h]⟩ }
  δ := 0
  m := times
  one := (1, 0)
  mono _ _ := le_rfl
  δ_mem _ _ _ := ⟨fun _ => rfl, fun _ _ => rfl⟩
  δ_δ _ := rfl
  m_mem {U V W} _ _ _ p q r h a b ha hb := by
    refine ⟨fun hr => ?_, fun s hs => ?_⟩
    · rcases eq_or_ne p 0 with rfl | hp
      · simp [times_apply, hb.1 (by omega)]
      · simp [times_apply, ha.1 hp]
    · have h1 : a.1 * b.2 s = 0 := by
        rcases eq_or_ne p 0 with rfl | hp
        · rw [hb.2 s (by omega), mul_zero]
        · rw [ha.1 hp, zero_mul]
      have h2 : b.1 * a.2 s = 0 := by
        rcases eq_or_ne q 0 with rfl | hq
        · rw [ha.2 s (by omega), mul_zero]
        · rw [hb.1 hq, zero_mul]
      simp [times_apply, h1, h2]
  one_mem := ⟨fun h => absurd rfl h, fun _ _ => rfl⟩
  leibniz _ _ _ _ _ _ _ := by simp
  comm {U V} _ {p q} a b ha hb := by
    have key : times a b = times b a :=
      Prod.ext (_root_.mul_comm _ _) (_root_.add_comm _ _)
    rcases eq_or_ne p 0 with rfl | hp
    · rw [zero_mul, Int.negOnePow_zero, one_smul, key]
    rcases eq_or_ne q 0 with rfl | hq
    · rw [mul_zero, Int.negOnePow_zero, one_smul, key]
    · simp [times_apply, ha.1 hp, hb.1 hq]
  assoc _ _ _ _ _ _ a b c _ _ _ := Prod.ext (_root_.mul_assoc _ _ _) (by
    simp only [times_apply]
    module)
  one_m {U p a} _ := by simp [times_apply]

/-- The map of degree `-1` that sends each basis vector to the next lower one. -/
def lower : ℝ × (ℤ → ℝ) →ₗ[ℝ] ℝ × (ℤ → ℝ) where
  toFun a := (0, fun q => a.2 (q + 1))
  map_add' _ _ := Prod.ext (add_zero _).symm rfl
  map_smul' _ _ := Prod.ext (mul_zero _).symm rfl

/-- It is a derivation. -/
def lowerDerivation : ladder.algebra.Derivation (-1) where
  app U {p q} h := LinearMap.restrict (p := ladder.S U p) (q := ladder.S U q) lower fun a ha =>
    ⟨fun _ => rfl, fun s hs => ha.2 (s + 1) (by omega)⟩
  app_extend := by intros; rfl
  app_mul {U V W} hU hV hd p q r s hr hs a b := by
    have key : ∀ A B : ℝ × (ℤ → ℝ), (p ≠ 0 → A.1 = 0) → lower (times A B) =
        times (lower A) B + ((-1) * p).negOnePow • times A (lower B) := fun A B hA => by
      rcases eq_or_ne p 0 with rfl | hp
      · rw [mul_zero, Int.negOnePow_zero, one_smul]
        ext t <;> simp [times_apply, lower, _root_.add_comm]
      · ext t <;> simp [times_apply, lower, hA hp]
    exact Subtype.ext (key _ _ a.2.1)

/-- **Homotopies have square zero**: the derivation that lowers the degree of each basis vector is
no homotopy of an action, though it commutes with the trivial dilations and the zero
differential. -/
theorem not_exists_η_eq_lowerDerivation
    {P : ∀ (U : Opens Line) (p : ℤ), Set ((ladder.algebra.obj U).X p → ℝ)}
    (δ : ladder.algebra.DilationAction P) :
    ¬∃ H : δ.TrivialisingHomotopy, H.η = lowerDerivation := by
  rintro ⟨H, h⟩
  let a : ladder.S ⊥ 2 := ⟨(0, Pi.single 2 1), fun _ => rfl, fun q hq => Pi.single_eq_of_ne hq _⟩
  have e := H.η_η ⊥ (by norm_num : (2 : ℤ) + -1 = 1) (by norm_num : (1 : ℤ) + -1 = 0) a
  rw [h] at e
  have e' := congrArg (fun b : ladder.S (⊥ : Opens Line) 0 => b.1.2 0) e
  change (Pi.single 2 1 : ℤ → ℝ) (0 + 1 + 1) = 0 at e'
  norm_num at e'

/-- The derivation that vanishes on all elements. -/
def zeroDerivation (F : PrefactorizationAlgebra.{0} ℝ Line) (k : ℤ) : F.Derivation k where
  app _ _ _ _ := 0
  app_extend := by intros; exact (map_zero _).symm
  app_mul := by intros; simp

section Defect

/-- The opens with the property `Q` have the value `ℝ × ℝ` and the others its diagonal. -/
def defectData (Q : Opens Line → Prop) (hQ : ∀ {U V : Opens Line}, U ≤ V → Q U → Q V) :
    SubmoduleData ℝ Line where
  E := ℝ × ℝ
  S := fun U p =>
    { carrier := {v | (p ≠ 0 → v = 0) ∧ (¬Q U → v.1 = v.2)}
      add_mem' := by
        rintro v w ⟨a, b⟩ ⟨a', b'⟩
        exact ⟨fun h => by simp [a h, a' h], fun h => by simp [b h, b' h]⟩
      zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
      smul_mem' := by
        rintro t v ⟨a, b⟩
        exact ⟨fun h => by simp [a h], fun h => by simp [b h]⟩ }
  δ := 0
  m := LinearMap.mul ℝ (ℝ × ℝ)
  one := (1, 1)
  mono := fun {U V} h p v hv => ⟨hv.1, fun hV => hv.2 fun hU => hV (hQ h hU)⟩
  δ_mem := by intros; simp
  δ_δ := fun _ => rfl
  m_mem := by
    intro U V W hU hV _ p q r h v w hv hw
    refine ⟨fun hr => ?_, fun hW => ?_⟩
    · by_cases hp : p = 0
      · simp [hw.1 (by omega)]
      · simp [hv.1 hp]
    · simp [hv.2 fun h => hW (hQ hU h), hw.2 fun h => hW (hQ hV h)]
  one_mem := ⟨fun h => absurd rfl h, fun _ => rfl⟩
  leibniz := fun _ {_ _ _ _} _ _ => by simp
  comm := by
    intro U V _ p q v w hv hw
    by_cases hp : p = 0
    · simp [hp, _root_.mul_comm]
    · simp [hv.1 hp]
  assoc := by intros; exact _root_.mul_assoc _ _ _
  one_m := fun _ => Prod.ext (_root_.one_mul _) (_root_.one_mul _)

variable {Q : Opens Line → Prop} {hQ : ∀ {U V : Opens Line}, U ≤ V → Q U → Q V}

/-- The two coordinates of an element. -/
def value {U : Opens Line} {p : ℤ} (a : ((defectData Q hQ).algebra.obj U).X p) : ℝ × ℝ :=
  Subtype.val (show (defectData Q hQ).S U p from a)

/-- The two coordinates, as linear forms. -/
def coordinates (Q : Opens Line → Prop) (hQ : ∀ {U V : Opens Line}, U ≤ V → Q U → Q V)
    (U : Opens Line) (p : ℤ) : Set (((defectData Q hQ).algebra.obj U).X p → ℝ) :=
  {fun a => (value a).1, fun a => (value a).2}

theorem isScalarlyBounded_coordinates {U : Opens Line} {p : ℤ}
    {B : Set (((defectData Q hQ).algebra.obj U).X p)} :
    IsScalarlyBounded (fun φ : coordinates Q hQ U p => φ.1) B ↔
      ∃ C, ∀ b ∈ B, |(value b).1| ≤ C ∧ |(value b).2| ≤ C := by
  constructor
  · intro h
    obtain ⟨C, hC⟩ := h ⟨_, Or.inl rfl⟩
    obtain ⟨C', hC'⟩ := h ⟨_, Or.inr rfl⟩
    exact ⟨max C C', fun b hb => ⟨(hC b hb).trans (le_max_left _ _),
      (hC' b hb).trans (le_max_right _ _)⟩⟩
  · rintro ⟨C, hC⟩ ⟨_, rfl | rfl⟩
    · exact ⟨C, fun b hb => (hC b hb).1⟩
    · exact ⟨C, fun b hb => (hC b hb).2⟩

theorem isConvenientOn_coordinates (U : Opens Line) (p : ℤ) :
    IsConvenientOn (fun φ : coordinates Q hQ U p => φ.1)
      (univ : Set (((defectData Q hQ).algebra.obj U).X p)) where
  zero_mem := trivial
  add_mem _ _ _ _ := trivial
  smul_mem _ _ _ := trivial
  map_add := by rintro ⟨_, rfl | rfl⟩ a - b - <;> rfl
  map_smul := by rintro ⟨_, rfl | rfl⟩ c a - <;> rfl
  eq_zero a _ h := Subtype.ext (Prod.ext (h ⟨_, Or.inl rfl⟩) (h ⟨_, Or.inr rfl⟩))
  exists_tendsto x t B _ _ hB ht hx := by
    obtain ⟨C, hC⟩ := isScalarlyBounded_coordinates.1 hB
    obtain ⟨u, hu⟩ := ConvenientSpaceTests.exists_limit (x := fun j => (value (x j)).1) (C := C) ht
      fun j k => by
        obtain ⟨b, hb, e⟩ := hx j k
        have e' : (value (x j)).1 - (value (x k)).1 = t j k * (value b).1 :=
          congrArg (fun a => (value a).1) e
        rw [e', abs_mul]
        exact mul_le_mul_of_nonneg_left (hC b hb).1 (abs_nonneg _)
    obtain ⟨v, hv⟩ := ConvenientSpaceTests.exists_limit (x := fun j => (value (x j)).2) (C := C) ht
      fun j k => by
        obtain ⟨b, hb, e⟩ := hx j k
        have e' : (value (x j)).2 - (value (x k)).2 = t j k * (value b).2 :=
          congrArg (fun a => (value a).2) e
        rw [e', abs_mul]
        exact mul_le_mul_of_nonneg_left (hC b hb).2 (abs_nonneg _)
    refine ⟨⟨(u, v), fun hp => ?_, fun hU => ?_⟩, trivial, ?_⟩
    · have h0 : ∀ j, value (x j) = 0 := fun j => (x j).2.1 hp
      exact Prod.ext (tendsto_nhds_unique hu (tendsto_const_nhds.congr fun j => by rw [h0 j]))
        (tendsto_nhds_unique hv (tendsto_const_nhds.congr fun j => by rw [h0 j]))
    · exact tendsto_nhds_unique hu (hv.congr fun j => ((x j).2.2 hU).symm)
    · rintro ⟨_, rfl | rfl⟩
      · exact hu
      · exact hv

/-- The map of values that does not change the coordinates, if one open has the property with the
other. -/
def sameValue {U V : Opens Line} (h : Q U → Q V) :
    (defectData Q hQ).algebra.obj U ⟶ (defectData Q hQ).algebra.obj V where
  f p := ModuleCat.ofHom (LinearMap.restrict (p := (defectData Q hQ).S U p)
    (q := (defectData Q hQ).S V p) LinearMap.id fun _ ha =>
      ⟨ha.1, fun hV => ha.2 fun hU => hV (h hU)⟩)
  comm' p q hpq := by
    obtain rfl : p + 1 = q := hpq
    ext a
    exact Subtype.ext (((defectData Q hQ).complex_d V p _).trans
      ((defectData Q hQ).complex_d U p a).symm)

theorem isScalarlyBoundedMap_sameValue {U V : Opens Line} (h : Q U → Q V) (p : ℤ) :
    IsScalarlyBoundedMap (fun φ : coordinates Q hQ U p => φ.1)
      (fun φ : coordinates Q hQ V p => φ.1) univ ((sameValue (hQ := hQ) h).f p) := fun B _ hB => by
  obtain ⟨C, hC⟩ := isScalarlyBounded_coordinates.1 hB
  refine isScalarlyBounded_coordinates.2 ⟨C, ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  exact hC b hb

theorem defectData_d (U : Opens Line) (p q : ℤ) : ((defectData Q hQ).algebra.obj U).d p q = 0 := by
  by_cases hpq : p + 1 = q
  · subst hpq
    ext a
    exact Subtype.ext ((defectData Q hQ).complex_d U p a)
  · exact HomologicalComplex.shape _ _ _ hpq

theorem isScalarlyBoundedMap_defectData_d (U : Opens Line) (p q : ℤ) :
    IsScalarlyBoundedMap (fun φ : coordinates Q hQ U p => φ.1)
      (fun φ : coordinates Q hQ U q => φ.1) univ (((defectData Q hQ).algebra.obj U).d p q) :=
  fun B _ _ => by
    refine isScalarlyBounded_coordinates.2 ⟨0, ?_⟩
    rintro _ ⟨b, -, rfl⟩
    rw [defectData_d]
    exact ⟨abs_zero.le, abs_zero.le⟩

theorem isScalarlyBoundedMap_zero (U : Opens Line) (p : ℤ) :
    IsScalarlyBoundedMap (fun φ : coordinates Q hQ U p => φ.1)
      (fun φ : coordinates Q hQ U p => φ.1) univ
      ((zeroDerivation (defectData Q hQ).algebra 0).app U (add_zero p)) := fun B _ _ => by
  refine isScalarlyBounded_coordinates.2 ⟨0, ?_⟩
  rintro _ ⟨b, -, rfl⟩
  exact ⟨abs_zero.le, abs_zero.le⟩

theorem isScalarlyBounded_defectData_mul {U V W : Opens Line} (hU : U ≤ W) (hV : V ≤ W)
    (hd : Disjoint U V) {p q r : ℤ} (hr : p + q = r)
    (A : Set (((defectData Q hQ).algebra.obj U).X p))
    (B : Set (((defectData Q hQ).algebra.obj V).X q))
    (hA : IsScalarlyBounded (fun φ : coordinates Q hQ U p => φ.1) A)
    (hB : IsScalarlyBounded (fun φ : coordinates Q hQ V q => φ.1) B) :
    IsScalarlyBounded (fun φ : coordinates Q hQ W r => φ.1)
      (image2 (fun a b => (defectData Q hQ).algebra.mul hU hV hd hr a b) A B) := by
  obtain ⟨C, hC⟩ := isScalarlyBounded_coordinates.1 hA
  obtain ⟨C', hC'⟩ := isScalarlyBounded_coordinates.1 hB
  refine isScalarlyBounded_coordinates.2 ⟨C * C', ?_⟩
  rintro _ ⟨a, ha, b, hb, rfl⟩
  have h0 : 0 ≤ C := (abs_nonneg _).trans (hC a ha).1
  exact ⟨(abs_mul (value a).1 (value b).1).trans_le
      (mul_le_mul (hC a ha).1 (hC' b hb).1 (abs_nonneg _) h0),
    (abs_mul (value a).2 (value b).2).trans_le
      (mul_le_mul (hC a ha).2 (hC' b hb).2 (abs_nonneg _) h0)⟩

/-- If dilates inherit the property, then the dilations act, without changing the coordinates. -/
def defectDilations (h : ∀ {t : ℝ} {U V : Opens Line}, t ∈ dilationDomain U V → Q U → Q V) :
    (defectData Q hQ).algebra.DilationAction (coordinates Q hQ) where
  isConvenientOn U p := by convert isConvenientOn_coordinates (hQ := hQ) U p
  isScalarlyBoundedMap_d := isScalarlyBoundedMap_defectData_d
  isScalarlyBounded_mul := isScalarlyBounded_defectData_mul
  dilate ht := sameValue (h ht)
  isScalarlyBoundedMap_dilate ht p := isScalarlyBoundedMap_sameValue (h ht) p
  dilate_one _ _ := rfl
  dilate_comp _ _ _ := rfl
  dilate_mul := by intros; rfl
  dilate_unit _ := rfl
  deriv := zeroDerivation _ 0
  isScalarlyBoundedMap_deriv U p := isScalarlyBoundedMap_zero U p
  deriv_d _ _ _ := (map_zero _).symm
  smooth U V p a φ hφ := by
    rcases hφ with rfl | rfl
    · exact ⟨fun _ => (value a).1, contDiffOn_const, fun t ht =>
        ⟨rfl, (hasDerivWithinAt_const t _ _).congr_deriv (mul_zero _).symm⟩⟩
    · exact ⟨fun _ => (value a).2, contDiffOn_const, fun t ht =>
        ⟨rfl, (hasDerivWithinAt_const t _ _).congr_deriv (mul_zero _).symm⟩⟩

theorem iteratedProduct_defectData : ∀ {k : ℕ} (a : Fin k → ℝ × ℝ),
    (defectData Q hQ).iteratedProduct a = ∏ j, a j
  | 0, _ => rfl
  | _ + 1, a => (congrArg (a 0 * ·) (iteratedProduct_defectData fun i => a i.succ)).trans
      (Fin.prod_univ_succ a).symm

/-- If translates have the property together, then the translations act, without changing the
coordinates. -/
def defectTranslations (h : ∀ {x : Line} {U V : Opens Line}, translateOpens x U = V → Q U → Q V) :
    (defectData Q hQ).algebra.TranslationAction (coordinates Q hQ) where
  isConvenientOn U p := by convert isConvenientOn_coordinates (hQ := hQ) U p
  isScalarlyBoundedMap_d := isScalarlyBoundedMap_defectData_d
  isScalarlyBounded_mul := isScalarlyBounded_defectData_mul
  translate hx := sameValue (h hx)
  isScalarlyBoundedMap_translate hx p := isScalarlyBoundedMap_sameValue (h hx) p
  translate_zero _ := rfl
  translate_add _ _ _ := rfl
  translate_extend _ _ _ _ := rfl
  translate_mul := by intros; rfl
  translate_one _ := rfl
  deriv _ := zeroDerivation _ 0
  isScalarlyBoundedMap_deriv _ U p := isScalarlyBoundedMap_zero U p
  deriv_d _ _ _ _ := (map_zero _).symm
  deriv_comm _ _ _ _ _ := rfl
  smooth {k} U W {p r} hr a φ hφ := by
    have e : ∀ (b : ∀ j, ((defectData Q hQ).algebra.obj (U j)).X (p j)) (x)
        (hx : x ∈ translationDomain U W), value ((defectData Q hQ).algebra.prod _ hx.1 hx.2
          hr fun j => (sameValue (hQ := hQ) (h rfl)).f (p j) (b j)) = ∏ j, value (b j) :=
      fun b x hx => ((defectData Q hQ).algebra_prod_val _ _ _ hr _).trans
        (iteratedProduct_defectData _)
    have e0 : ∀ (x) (hx : x ∈ translationDomain U W) (j : Fin k),
        value ((defectData Q hQ).algebra.prod _ hx.1 hx.2 hr fun l =>
          (sameValue (hQ := hQ) (h rfl)).f (p l) (Function.update a j
            ((zeroDerivation _ 0).app (U j) (add_zero (p j)) (a j)) l)) = 0 := fun x hx j => by
      rw [e _ x hx]
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rw [Function.update_self]
      rfl
    rcases hφ with rfl | rfl
    · refine ⟨fun _ => (∏ j, value (a j)).1, fun x hx => (congrArg Prod.fst (e a x hx)).symm,
        contDiffOn_const, fun x hx j i => ?_⟩
      rw [fderiv_fun_const]
      exact (congrArg Prod.fst (e0 x (interior_subset hx) j)).symm
    · refine ⟨fun _ => (∏ j, value (a j)).2, fun x hx => (congrArg Prod.snd (e a x hx)).symm,
        contDiffOn_const, fun x hx j i => ?_⟩
      rw [fderiv_fun_const]
      exact (congrArg Prod.snd (e0 x (interior_subset hx) j)).symm

end Defect

/-- The opens that contain an interval of length two. -/
def IsLong (U : Opens Line) : Prop := ∃ c, ball c 1 ≤ U

theorem not_isLong_ball : ¬IsLong (ball 0 (1 / 2)) := by
  rintro ⟨c, hc⟩
  have hd : ‖direction‖ = 1 := by simp [direction]
  have h1 := hc (show c + (3 / 4 : ℝ) • direction ∈ Metric.ball c 1 by
    simp [norm_smul, hd]; norm_num)
  have h2 := hc (show c - (3 / 4 : ℝ) • direction ∈ Metric.ball c 1 by
    simp [norm_smul, hd]; norm_num)
  have h3 := dist_triangle_right (c + (3 / 4 : ℝ) • direction) (c - (3 / 4 : ℝ) • direction) 0
  have h4 : dist (c + (3 / 4 : ℝ) • direction) (c - (3 / 4 : ℝ) • direction) = 3 / 2 := by
    rw [dist_eq_norm, add_sub_sub_cancel, ← add_smul, norm_smul, hd]
    norm_num
  have h1' : dist (c + (3 / 4 : ℝ) • direction) 0 < 1 / 2 := h1
  have h2' : dist (c - (3 / 4 : ℝ) • direction) 0 < 1 / 2 := h2
  linarith

/-- **Translations without dilations**: on the algebra with value `ℝ × ℝ` on the opens that contain
an interval of length two, and `ℝ` on the others, the translations act smoothly but the dilations do
not, whatever the linear forms. -/
theorem exists_translationAction_isEmpty_dilationAction :
    ∃ (F : PrefactorizationAlgebra.{0} ℝ Line)
      (P : ∀ (U : Opens Line) (p : ℤ), Set ((F.obj U).X p → ℝ)),
      Nonempty (F.TranslationAction P) ∧ ∀ P', IsEmpty (F.DilationAction P') := by
  have hQ : ∀ {U V : Opens Line}, U ≤ V → IsLong U → IsLong V := fun h ⟨c, hc⟩ => ⟨c, hc.trans h⟩
  refine ⟨(defectData IsLong hQ).algebra, coordinates IsLong hQ,
    ⟨defectTranslations fun {x U V} h ⟨c, hc⟩ => ⟨c + x, ?_⟩⟩, fun P' => ⟨fun δ => ?_⟩⟩
  · rw [← h]
    refine fun y hy => hc (show y - x ∈ Metric.ball c 1 from ?_)
    rw [Metric.mem_ball, dist_eq_norm, sub_sub, add_comm x, ← dist_eq_norm]
    exact hy
  · have h : (1 / 2 : ℝ) ∈ dilationDomain (ball 0 1) (ball 0 (1 / 2)) :=
      ⟨by norm_num, fun y hy => by
        have hy' : dist y 0 < 1 := hy
        change dist ((1 / 2 : ℝ) • y) 0 < 1 / 2
        rw [dist_zero_right, norm_smul] at *
        norm_num
        linarith⟩
    have h' : (1 / 2 : ℝ)⁻¹ ∈ dilationDomain (ball 0 (1 / 2)) (ball 0 1) :=
      ⟨by norm_num, fun y hy => by
        have hy' : dist y 0 < 1 / 2 := hy
        change dist ((1 / 2 : ℝ)⁻¹ • y) 0 < 1
        rw [dist_zero_right, norm_smul] at *
        norm_num
        linarith⟩
    -- the value of the longer interval has two dimensions and that of the shorter has one
    have hl : ∀ a, (δ.dilate h').f 0 ((δ.dilate h).f 0 a) = a := fun a =>
      ConcreteCategory.congr_hom (congrArg (fun g => HomologicalComplex.Hom.f g 0)
        (dilate_comp_dilate_inv δ h h')) a
    let e : ℝ × ℝ → ((defectData IsLong hQ).algebra.obj (ball 0 1)).X 0 := fun v =>
      ⟨v, fun hp => absurd rfl hp, fun hU => absurd ⟨0, le_rfl⟩ hU⟩
    let f : ℝ × ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun v => (value ((δ.dilate h).f 0 (e v))).1
        map_add' := fun v w => congrArg (fun b => (value b).1)
          (map_add ((δ.dilate h).f 0).hom (e v) (e w))
        map_smul' := fun c v => congrArg (fun b => (value b).1)
          (map_smul ((δ.dilate h).f 0).hom c (e v)) }
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1
      (LinearMap.ker_ne_bot_of_finrank_lt (f := f) (by simp))
    have hv' : (value ((δ.dilate h).f 0 (e v))).1 = 0 := hv
    have hz : (δ.dilate h).f 0 (e v) = 0 := Subtype.ext (Prod.ext hv'
      ((((δ.dilate h).f 0 (e v)).2.2 not_isLong_ball).symm.trans hv'))
    have h0 : e v = 0 := (hl (e v)).symm.trans (by rw [hz, map_zero])
    exact hv0 (congrArg value h0)

/-- **Dilations without translations**: on the algebra with a defect at the origin the dilations act
smoothly but the translations do not, whatever the linear forms. -/
theorem exists_dilationAction_isEmpty_translationAction :
    ∃ (F : PrefactorizationAlgebra.{0} ℝ Line)
      (P : ∀ (U : Opens Line) (p : ℤ), Set ((F.obj U).X p → ℝ)),
      Nonempty (F.DilationAction P) ∧ ∀ P', IsEmpty (F.TranslationAction P') :=
  ⟨pointDefect, coordinates (fun U => 0 ∈ U) fun h h0 => h h0,
    ⟨defectDilations fun h h0 => by simpa using h.2 0 h0⟩,
    isEmpty_translationAction_pointDefect⟩

/-- Bounded linear maps are continuous, for sequences that converge in the sense of Mackey. -/
theorem tendsto_of_isScalarlyBoundedMap {n : ℕ} {R : Type} [CommRing R] [Algebra ℝ R]
    {F : PrefactorizationAlgebra.{0} R (EuclideanSpace ℝ (Fin n))}
    {P : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ), Set ((F.obj U).X p → ℝ)}
    (δ : F.DilationAction P) {U V : Opens (EuclideanSpace ℝ (Fin n))} {p q : ℤ}
    {f : (F.obj U).X p →ₗ[R] (F.obj V).X q}
    (hf : IsScalarlyBoundedMap (fun φ : P U p => φ.1) (fun φ : P V q => φ.1) univ f)
    (a : (F.obj U).X p) (b : ℕ → (F.obj U).X p) (t : ℕ → ℝ)
    (hb : IsScalarlyBounded (fun φ : P U p => φ.1) (range b)) (ht : Tendsto t atTop (𝓝 0))
    (φ : (F.obj V).X q → ℝ) (hφ : φ ∈ P V q) :
    Tendsto (fun j => φ (f (algebraMap ℝ R (t j) • b j + a))) atTop (𝓝 (φ (f a))) := by
  obtain ⟨C, hC⟩ := hf _ (subset_univ _) hb ⟨φ, hφ⟩
  simp only [map_add, map_smul, probe_add δ V q φ hφ]
  have h := ht.zero_mul_isBoundedUnder_le (g := fun j => φ (f (b j)))
    (isBoundedUnder_of ⟨C, fun j => hC _ ⟨b j, ⟨j, rfl⟩, rfl⟩⟩)
  simpa using h.add_const (φ (f a))

/-- Each dilation is continuous, for sequences that converge in the sense of Mackey. -/
theorem tendsto_dilate {n : ℕ} {R : Type} [CommRing R] [Algebra ℝ R]
    {F : PrefactorizationAlgebra.{0} R (EuclideanSpace ℝ (Fin n))}
    {P : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ), Set ((F.obj U).X p → ℝ)}
    (δ : F.DilationAction P) {s : ℝ} {U V : Opens (EuclideanSpace ℝ (Fin n))}
    (h : s ∈ dilationDomain U V) (p : ℤ) (a : (F.obj U).X p) (b : ℕ → (F.obj U).X p) (t : ℕ → ℝ)
    (hb : IsScalarlyBounded (fun φ : P U p => φ.1) (range b)) (ht : Tendsto t atTop (𝓝 0))
    (φ : (F.obj V).X p → ℝ) (hφ : φ ∈ P V p) :
    Tendsto (fun j => φ ((δ.dilate h).f p (algebraMap ℝ R (t j) • b j + a))) atTop
      (𝓝 (φ ((δ.dilate h).f p a))) :=
  tendsto_of_isScalarlyBoundedMap δ (f := ((δ.dilate h).f p).hom)
    (δ.isScalarlyBoundedMap_dilate h p) a b t hb ht φ hφ

/-- The infinitesimal dilation is continuous, for sequences that converge in the sense of Mackey. -/
theorem tendsto_deriv {n : ℕ} {R : Type} [CommRing R] [Algebra ℝ R]
    {F : PrefactorizationAlgebra.{0} R (EuclideanSpace ℝ (Fin n))}
    {P : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ), Set ((F.obj U).X p → ℝ)}
    (δ : F.DilationAction P) (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ)
    (a : (F.obj U).X p) (b : ℕ → (F.obj U).X p) (t : ℕ → ℝ)
    (hb : IsScalarlyBounded (fun φ : P U p => φ.1) (range b)) (ht : Tendsto t atTop (𝓝 0))
    (φ : (F.obj U).X p → ℝ) (hφ : φ ∈ P U p) :
    Tendsto (fun j => φ (δ.deriv.app U (add_zero p) (algebraMap ℝ R (t j) • b j + a))) atTop
      (𝓝 (φ (δ.deriv.app U (add_zero p) a))) :=
  tendsto_of_isScalarlyBoundedMap δ (δ.isScalarlyBoundedMap_deriv U p) a b t hb ht φ hφ

/-- The dilate of a product of finitely many elements is the product of their dilates. -/
theorem dilate_prod {n k : ℕ} {R : Type} [CommRing R] [Algebra ℝ R]
    {F : PrefactorizationAlgebra.{0} R (EuclideanSpace ℝ (Fin n))}
    {P : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ), Set ((F.obj U).X p → ℝ)}
    (δ : F.DilationAction P) {t : ℝ} (U U' : Fin k → Opens (EuclideanSpace ℝ (Fin n)))
    {W W' : Opens (EuclideanSpace ℝ (Fin n))} (h : ∀ j, t ∈ dilationDomain (U j) (U' j))
    (hW : t ∈ dilationDomain W W') (hU : ∀ j, U j ≤ W)
    (hd : Pairwise fun i j => Disjoint (U i) (U j)) (hU' : ∀ j, U' j ≤ W')
    (hd' : Pairwise fun i j => Disjoint (U' i) (U' j)) {p : Fin k → ℤ} {r : ℤ}
    (hr : ∑ j, p j = r) (a : ∀ j, (F.obj (U j)).X (p j)) :
    (δ.dilate hW).f r (F.prod U hU hd hr a) =
      F.prod U' hU' hd' hr fun j => (δ.dilate (h j)).f (p j) (a j) := by
  induction k generalizing W W' r with
  | zero =>
    obtain rfl : (0 : ℤ) = r := by simpa using hr
    have h0 : t ∈ dilationDomain (⊥ : Opens (EuclideanSpace ℝ (Fin n))) ⊥ :=
      ⟨hW.1, fun _ hy => hy.elim⟩
    have h1 : t ∈ dilationDomain (⊥ : Opens (EuclideanSpace ℝ (Fin n))) W' :=
      ⟨hW.1, fun _ hy => hy.elim⟩
    have hW0 : (1 : ℝ) ∈ dilationDomain ⊥ W := ⟨one_pos, fun _ hy => hy.elim⟩
    have hW1 : (1 : ℝ) ∈ dilationDomain ⊥ W' := ⟨one_pos, fun _ hy => hy.elim⟩
    have e : F.extend bot_le ≫ δ.dilate hW = δ.dilate h0 ≫ F.extend bot_le := by
      rw [← δ.dilate_one hW0 bot_le, ← δ.dilate_one hW1 bot_le,
        δ.dilate_comp hW0 hW (by rwa [mul_one]), δ.dilate_comp h0 hW1 (by rwa [_root_.one_mul])]
      congr 1
      rw [mul_one, _root_.one_mul]
    simp only [prod]
    refine (ConcreteCategory.congr_hom (congrArg (fun g => g.f 0) e) F.one).trans ?_
    exact congrArg ((F.extend bot_le).f 0) (δ.dilate_unit h0)
  | succ k ih =>
    have hS : t ∈ dilationDomain (⨆ i : Fin k, U i.succ) (⨆ i : Fin k, U' i.succ) :=
      ⟨hW.1, fun y hy => by
        obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hy
        exact Opens.mem_iSup.2 ⟨i, (h i.succ).2 y hi⟩⟩
    simp only [prod]
    rw [δ.dilate_mul (h 0) hS hW]
    exact congrArg _ (ih _ _ (fun i => h i.succ) hS _ _ _ _ rfl fun i => a i.succ)

/-- Dilations by factors that tend to one tend to the extension map, also at the ends of the set of
factors, as for a ball inside itself. -/
theorem tendsto_dilate_one {n : ℕ} {R : Type} [CommRing R] [Algebra ℝ R]
    {F : PrefactorizationAlgebra.{0} R (EuclideanSpace ℝ (Fin n))}
    {P : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ), Set ((F.obj U).X p → ℝ)}
    (δ : F.DilationAction P) {U V : Opens (EuclideanSpace ℝ (Fin n))} (hUV : U ≤ V) (p : ℤ)
    (a : (F.obj U).X p) (φ : (F.obj V).X p → ℝ) (hφ : φ ∈ P V p) (t : ℕ → ℝ)
    (h : ∀ j, t j ∈ dilationDomain U V) (ht : Tendsto t atTop (𝓝 1)) :
    Tendsto (fun j => φ ((δ.dilate (h j)).f p a)) atTop (𝓝 (φ ((F.extend hUV).f p a))) := by
  obtain ⟨g, hg, hg'⟩ := δ.smooth U V p a φ hφ
  have h1 : (1 : ℝ) ∈ dilationDomain U V := ⟨one_pos, fun y hy => by rw [one_smul]; exact hUV hy⟩
  have := (hg.continuousOn 1 h1).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨ht, Eventually.of_forall h⟩)
  rw [(hg' 1 h1).1, δ.dilate_one h1 hUV] at this
  exact this.congr fun j => (hg' _ (h j)).1

/-- The infinitesimal dilation is an endomorphism of the complex of each open subset. -/
theorem exists_hom_eq_deriv {n : ℕ} {R : Type} [CommRing R] [Algebra ℝ R]
    {F : PrefactorizationAlgebra.{0} R (EuclideanSpace ℝ (Fin n))}
    {P : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ), Set ((F.obj U).X p → ℝ)}
    (δ : F.DilationAction P) (U : Opens (EuclideanSpace ℝ (Fin n))) :
    ∃ D : F.obj U ⟶ F.obj U, ∀ p a, D.f p a = δ.deriv.app U (add_zero p) a :=
  ⟨{ f := fun p => ModuleCat.ofHom (δ.deriv.app U (add_zero p))
     comm' := fun p q hpq => by
      obtain rfl : p + 1 = q := hpq
      exact ModuleCat.hom_ext (LinearMap.ext fun a => (δ.deriv_d U p a).symm) }, fun _ _ => rfl⟩

/-- Elements that a homotopy sends to zero stay such when they are dilated. -/
theorem η_dilate_eq_zero {n : ℕ} {R : Type} [CommRing R] [Algebra ℝ R]
    {F : PrefactorizationAlgebra.{0} R (EuclideanSpace ℝ (Fin n))}
    {P : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ), Set ((F.obj U).X p → ℝ)}
    {δ : F.DilationAction P} (H : δ.TrivialisingHomotopy) {t : ℝ}
    {U V : Opens (EuclideanSpace ℝ (Fin n))} (ht : t ∈ dilationDomain U V) {p q : ℤ}
    (h : p + -1 = q) (a : (F.obj U).X p) (ha : H.η.app U h a = 0) :
    H.η.app V h ((δ.dilate ht).f p a) = 0 := by
  rw [H.η_dilate ht h, ha, map_zero]

section Powers

variable {n : ℕ} {κ ι : Type} (M : DilatedModule n κ ι) (hM : ∀ t U V, M.keep t U V = 1)
  (hδ : DilatedModule.IsBounded M.δ)

/-- The dilation by `t` can act on a module by the power `t ^ c`. -/
def powers (c : ℝ) : M.algebra.DilationAction M.coordinates where
  isConvenientOn := M.isConvenientOn_coordinates
  isScalarlyBoundedMap_d := M.isScalarlyBoundedMap_d hδ
  isScalarlyBounded_mul := M.isScalarlyBounded_mul
  dilate {t} {_ _} h := M.dilation _ (M.scale_δ (t ^ c)) h.1 h.2
  isScalarlyBoundedMap_dilate h := M.isScalarlyBoundedMap_dilation _
    (DilatedModule.isBounded_scale _) h.1 h.2
  dilate_one {U V} _ hUV := HomologicalComplex.hom_ext _ _ fun p => ModuleCat.hom_ext
    (LinearMap.ext fun a => Subtype.ext (Prod.ext rfl (by
      change M.keep 1 U V • (1 : ℝ) ^ c • (a : M.values U p).1.2 = M.keep 1 U V • a.1.2
      rw [Real.one_rpow, one_smul])))
  dilate_comp {s t} {_ _ _} h h' h'' := by
    refine M.dilation_comp _ _ _ (fun m => ?_) h.1 h'.1 h''.1 h.2 h'.2 h''.2
    change t ^ c • s ^ c • m = (t * s) ^ c • m
    rw [smul_smul, Real.mul_rpow h'.1.le h.1.le]
  dilate_mul hx hy hz := M.dilation_mul _ (M.scale_mul _) hx.1 hx.2 hy.2 hz.2
  dilate_unit {t} h := Subtype.ext (Prod.ext rfl (by
    change M.keep t ⊥ ⊥ • t ^ c • (0 : ι → ℝ) = 0
    rw [smul_zero, smul_zero]))
  deriv := M.derivation 0 _ (M.scale_mul c)
  isScalarlyBoundedMap_deriv U p := M.isScalarlyBoundedMap_derivation _
    (DilatedModule.isBounded_scale c) U (add_zero p)
  deriv_d := M.derivation_d _ (M.scale_δ c)
  smooth U V := M.exists_contDiffOn_rpow c (fun _ h => h) fun t => hM t U V

end Powers

/-- For every real number `c` some algebra has an element on which the dilation by `t` acts as the
multiplication by `t ^ c`. -/
theorem exists_dilate_eq_rpow (c : ℝ) :
    ∃ (F : PrefactorizationAlgebra.{0} ℝ (EuclideanSpace ℝ (Fin 1)))
      (P : ∀ (U : Opens (EuclideanSpace ℝ (Fin 1))) (p : ℤ), Set ((F.obj U).X p → ℝ))
      (δ : F.DilationAction P) (e : ∀ U : Opens (EuclideanSpace ℝ (Fin 1)), (F.obj U).X 0),
      (∀ U, e U ≠ 0) ∧ ∀ {t : ℝ} {U V : Opens (EuclideanSpace ℝ (Fin 1))}
        (h : t ∈ dilationDomain U V), (δ.dilate h).f 0 (e U) = t ^ c • e V := by
  let M : DilatedModule 1 Unit Unit := .constant 1 0 fun _ => rfl
  refine ⟨M.algebra, M.coordinates, powers M (fun _ _ _ => rfl)
    (DilatedModule.isBounded_of_finite _) c,
    fun U => ⟨(0, 1), fun h => absurd rfl h, one_smul ℝ _⟩, fun U h => ?_, fun {t U V} h => ?_⟩
  · exact one_ne_zero (congrArg (fun z : M.values U 0 => z.1.2 ()) h)
  · refine Subtype.ext (Prod.ext (smul_zero (t ^ c)).symm ?_)
    exact one_smul ℝ (t ^ c • (1 : Unit → ℝ))

end

end PrefactorizationAlgebra.DilationSanity
