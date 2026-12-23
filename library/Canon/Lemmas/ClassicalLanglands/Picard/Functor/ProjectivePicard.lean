import Canon.ClassicalLanglands.IndScheme
import Canon.ClassicalLanglands.Picard.Degree
import Canon.Lemmas.ClassicalLanglands.Picard.Functor.AffineCharts
import Canon.Lemmas.ClassicalLanglands.Picard.Functor.ChartIndex
import Canon.Lemmas.ClassicalLanglands.Picard.Functor.ClassAt
import Canon.Lemmas.ClassicalLanglands.Picard.Projectivity.BundleFamily

/-!
# A Picard scheme of large degree is projective

Let a proper scheme over an algebraically closed field represent the Picard functor of degree `d`
of a pointed curve, covered by the charts with their classes. If `d` is at least three times the
genus, the classes on the charts are a family of bundles without first cohomology, equal locally on
the overlaps and each at one rational point only, so the scheme is projective.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.Bundle.surjective_cech_of_le_euler`.
* `ClassicalLanglands.Picard.TwoChartCover.exists_iso_baseChange_near`.
* `ClassicalLanglands.Picard.TwoChartCover.isProjectiveOver_of_charts`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace ClassicalLanglands.Picard

variable {k : Type u} [Field k]

namespace TwoChartCurve.Bundle

variable {C : TwoChartCurve k} [IsAlgClosed k] {R : Type u} [CommRing R] [Algebra k R]

/-- A bundle whose fibres all have degree at least twice the genus has no first cohomology. -/
theorem surjective_cech_of_le_euler (L : C.Bundle R)
    (h : ∀ (K : Type u) [Field K] [Algebra k K] [Algebra R K] [IsScalarTower k R K],
      (trivial C K).euler + 2 * (trivial C K).h1 ≤ (L.baseChange K).euler) :
    Function.Surjective L.cech := by
  have := L.finite_coker
  refine LinearMap.range_eq_top.1 (Submodule.eq_top_iff'.2 fun y ↦ ?_)
  suffices htop : (LinearMap.range L.cech).colon Set.univ = ⊤ by
    simpa using Submodule.mem_colon.1 ((Ideal.eq_top_iff_one _).1 htop) y (Set.mem_univ y)
  by_contra hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  let : Field (R ⧸ m) := Ideal.Quotient.field m
  obtain ⟨r, hr, hrange⟩ := exists_ne_zero_smul_mem_range (R ⧸ m) L.cech
    ((L.surjective_cech_baseChange_iff _).1 (h1_eq_zero_iff.1 (h1_eq_zero_of_le_euler (h _))))
  exact hr (Ideal.Quotient.eq_zero_iff_mem.2 (hle (Submodule.mem_colon.2 fun z _ ↦ hrange z)))

end TwoChartCurve.Bundle

section AffineOpen

variable (P : Over (Spec (CommRingCat.of k))) {V : P.left.Opens} (hV : IsAffineOpen V)

/-- An affine open of a scheme over `k`, as a point with values in the algebra of its functions. -/
def affineOpenPoint :
    letI := baseAlgebra P.hom V
    specOver k Γ(P.left, V) ⟶ P :=
  letI := baseAlgebra P.hom V
  Over.homMk hV.fromSpec (by
    refine (IsAffineOpen.SpecMap_appLE_fromSpec P.hom (isAffineOpen_top _) hV
      (le_top.trans_eq P.hom.preimage_top.symm)).symm.trans ?_
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
    rfl)

/-- The point of a smaller affine open is the restriction of that of a larger one. -/
theorem specOverMap_comp_affineOpenPoint {U : P.left.Opens} (hU : IsAffineOpen U) (h : V ≤ U) :
    letI := baseAlgebra P.hom U
    letI := baseAlgebra P.hom V
    letI := restrictAlgebra h
    haveI := isScalarTower_baseAlgebra P.hom h
    specOverMap (IsScalarTower.toAlgHom k Γ(P.left, U) Γ(P.left, V)) ≫ affineOpenPoint P hU =
      affineOpenPoint P hV :=
  Over.OverMorphism.ext (hU.map_fromSpec hV (homOfLE h).op)

end AffineOpen

namespace TwoChartCover

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (C : TwoChartCover X.hom) (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X)

section Point

variable {d : ℤ} {P : Over (Spec (CommRingCat.of k))}
  (r : (picardDegreeFunctor x d).RepresentableBy P) {U : P.left.Opens} (hU : IsAffineOpen U)
  (L : letI := baseAlgebra P.hom U; C.toTwoChartCurve.Bundle Γ(P.left, U))
  (hL : letI := baseAlgebra P.hom U
    C.classAt x (TwoChartCurve.BundleClass.mk L) = (r.homEquiv (affineOpenPoint P hU)).1)

include hL

/-- The bundle of an affine open gives, restricted, the point of a smaller affine open. -/
theorem classAt_baseChange_restrict {V : P.left.Opens} (hV : IsAffineOpen V) (h : V ≤ U) :
    letI := baseAlgebra P.hom U
    letI := baseAlgebra P.hom V
    letI := restrictAlgebra h
    haveI := isScalarTower_baseAlgebra P.hom h
    C.classAt x (TwoChartCurve.BundleClass.baseChange Γ(P.left, V)
      (TwoChartCurve.BundleClass.mk L)) = (r.homEquiv (affineOpenPoint P hV)).1 := by
  let := baseAlgebra P.hom U
  let := baseAlgebra P.hom V
  let := restrictAlgebra h
  have := isScalarTower_baseAlgebra P.hom h
  rw [← specOverMap_comp_affineOpenPoint P hV hU h, r.homEquiv_comp, ← C.map_classAt, hL]
  rfl

/-- The fibre at a rational point of the bundle of an affine open gives the point. -/
theorem classAt_baseChange_point {a : Spec (.of k) ⟶ P.left} (ha : a ≫ P.hom = 𝟙 _)
    (h : ⊤ ≤ a ⁻¹ᵁ U) {m : specOver k k ⟶ P} (hm : m.left = a) :
    letI := baseAlgebra P.hom U
    letI := pointAlgebra a h
    haveI := isScalarTower_baseAlgebra_point P.hom ha h
    C.classAt x (TwoChartCurve.BundleClass.mk (L.baseChange k)) = (r.homEquiv m).1 := by
  let := baseAlgebra P.hom U
  let := pointAlgebra a h
  have := isScalarTower_baseAlgebra_point P.hom ha h
  have hfac : specOverMap (IsScalarTower.toAlgHom k Γ(P.left, U) k) ≫ affineOpenPoint P hU = m := by
    refine Over.OverMorphism.ext ?_
    rw [hm]
    change Spec.map (a.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of k)).hom) ≫ hU.fromSpec = a
    rw [Spec.map_comp, Category.assoc, IsAffineOpen.SpecMap_appLE_fromSpec a hU
      (isAffineOpen_top _), IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv,
      ← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.id_comp]
  rw [← hfac, r.homEquiv_comp, ← TwoChartCurve.BundleClass.baseChange_mk, ← C.map_classAt, hL]
  rfl

/-- The bundles of two affine opens are isomorphic near a common point. -/
theorem exists_iso_baseChange_near {U' : P.left.Opens} (hU' : IsAffineOpen U')
    (L' : letI := baseAlgebra P.hom U'; C.toTwoChartCurve.Bundle Γ(P.left, U'))
    (hL' : letI := baseAlgebra P.hom U'
      C.classAt x (TwoChartCurve.BundleClass.mk L') = (r.homEquiv (affineOpenPoint P hU')).1)
    {y : P.left} (hy : y ∈ U) (hy' : y ∈ U') :
    ∃ V : P.left.Opens, y ∈ V ∧ ∀ (W : P.left.Opens) (hi : W ≤ U) (hi' : W ≤ U'), W ≤ V →
      letI := baseAlgebra P.hom U
      letI := baseAlgebra P.hom U'
      letI := baseAlgebra P.hom W
      letI := restrictAlgebra hi
      letI := restrictAlgebra hi'
      haveI := isScalarTower_baseAlgebra P.hom hi
      haveI := isScalarTower_baseAlgebra P.hom hi'
      Nonempty (TwoChartCurve.Bundle.Iso (L.baseChange Γ(P.left, W))
        (L'.baseChange Γ(P.left, W))) := by
  obtain ⟨_, ⟨V₀, hV₀, rfl⟩, hyV₀, hle⟩ := P.left.isBasis_affineOpens.exists_subset_of_mem_open
    (show y ∈ (U ⊓ U' : P.left.Opens) from ⟨hy, hy'⟩) (U ⊓ U').2
  have hle₁ : V₀ ≤ U := fun z hz ↦ (hle hz).1
  have hle₂ : V₀ ≤ U' := fun z hz ↦ (hle hz).2
  let := baseAlgebra P.hom V₀
  have heq := (C.classAt_baseChange_restrict x r hU L hL hV₀ hle₁).trans
    (C.classAt_baseChange_restrict x r hU' L' hL' hV₀ hle₂).symm
  obtain ⟨f, hf, hf'⟩ := (C.classAt_eq_iff x _ _).1 heq (hV₀.primeIdealOf ⟨y, hyV₀⟩)
  have hyf : y ∈ P.left.basicOpen f := by
    change (⟨y, hyV₀⟩ : V₀).1 ∈ P.left.basicOpen f
    rw [← hV₀.fromSpec_primeIdealOf ⟨y, hyV₀⟩]
    show hV₀.primeIdealOf ⟨y, hyV₀⟩ ∈ hV₀.fromSpec ⁻¹ᵁ P.left.basicOpen f
    rw [hV₀.fromSpec_preimage_basicOpen]
    exact hf
  refine ⟨P.left.basicOpen f, hyf, fun W hi hi' hW ↦ ?_⟩
  let := baseAlgebra P.hom U
  let := baseAlgebra P.hom U'
  let := baseAlgebra P.hom W
  let := restrictAlgebra hi
  let := restrictAlgebra hi'
  have := isScalarTower_baseAlgebra P.hom hi
  have := isScalarTower_baseAlgebra P.hom hi'
  let := restrictAlgebra hle₁
  let := restrictAlgebra hle₂
  have := isScalarTower_baseAlgebra P.hom hle₁
  have := isScalarTower_baseAlgebra P.hom hle₂
  have hW₀ : W ≤ V₀ := hW.trans (P.left.basicOpen_le f)
  let := restrictAlgebra hW₀
  have := isScalarTower_baseAlgebra P.hom hW₀
  have := isScalarTower_restrict hle₁ hW₀
  have := isScalarTower_restrict hle₂ hW₀
  have hu : IsUnit (algebraMap Γ(P.left, V₀) Γ(P.left, W) f) := by
    rw [RingHom.algebraMap_toAlgebra,
      show (homOfLE hW₀).op = (homOfLE (P.left.basicOpen_le f)).op ≫ (homOfLE hW).op from rfl,
      Functor.map_comp]
    exact (RingedSpace.isUnit_res_basicOpen P.left.toRingedSpace f).map
      (P.left.presheaf.map (homOfLE hW).op).hom
  let : Algebra (Localization.Away f) Γ(P.left, W) :=
    (IsLocalization.Away.lift f hu : Localization.Away f →+* Γ(P.left, W)).toAlgebra
  have : IsScalarTower Γ(P.left, V₀) (Localization.Away f) Γ(P.left, W) :=
    .of_algebraMap_eq fun z ↦ (IsLocalization.Away.lift_eq f _ z).symm
  have : IsScalarTower k (Localization.Away f) Γ(P.left, W) := .of_algebraMap_eq fun z ↦ by
    rw [IsScalarTower.algebraMap_apply k Γ(P.left, V₀) (Localization.Away f),
      ← IsScalarTower.algebraMap_apply Γ(P.left, V₀) (Localization.Away f) Γ(P.left, W),
      ← IsScalarTower.algebraMap_apply k Γ(P.left, V₀) Γ(P.left, W)]
  have h := congrArg (TwoChartCurve.BundleClass.baseChange Γ(P.left, W)) hf'
  rw [TwoChartCurve.BundleClass.baseChange_baseChange,
    TwoChartCurve.BundleClass.baseChange_baseChange,
    TwoChartCurve.BundleClass.baseChange_baseChange,
    TwoChartCurve.BundleClass.baseChange_baseChange] at h
  exact TwoChartCurve.BundleClass.mk_eq_mk_iff.1 h

end Point

/-- **Projectivity**: a proper scheme representing the Picard functor of a degree at least three
times the genus, covered by the charts of that degree, is projective. -/
theorem isProjectiveOver_of_charts {d : ℤ}
    (hd : 3 * ((TwoChartCurve.Bundle.trivial C.toTwoChartCurve k).h1 : ℤ) ≤ d)
    {P : Over (Spec (CommRingCat.of k))} [IsProper P.hom]
    (r : (picardDegreeFunctor x d).RepresentableBy P)
    (j : ∀ i : C.toTwoChartCurve.ChartIndex d, specOver k i.ring ⟶ P)
    (hopen : ∀ i, IsOpenImmersion (j i).left)
    (hcover : ∀ p : P.left, ∃ i, p ∈ Set.range (j i).left)
    (hj : ∀ i, (r.homEquiv (j i)).1 = C.classAt x i.cls) :
    IsProjectiveOver (toUnit P) := by
  let U : C.toTwoChartCurve.ChartIndex d → P.left.Opens := fun i ↦ (j i).left.opensRange
  have hU : ∀ i, IsAffineOpen (U i) := fun i ↦
    have : IsAffine (specOver k i.ring).left := inferInstanceAs (IsAffine (Spec _))
    isAffineOpen_opensRange _
  have hφ : ∀ i, letI := baseAlgebra P.hom (U i)
      ∃ φ : i.ring →ₐ[k] Γ(P.left, U i), specOverMap φ ≫ j i = affineOpenPoint P (hU i) :=
    fun i ↦ by
    let := baseAlgebra P.hom (U i)
    have hrange : Set.range (affineOpenPoint P (hU i)).left ⊆ Set.range (j i).left :=
      ((hU i).range_fromSpec).le
    obtain ⟨φ, hφ⟩ := exists_specOverMap_eq
      (Over.homMk (V := specOver k i.ring) (IsOpenImmersion.lift (j i).left _ hrange) (by
        rw [← Over.w (j i), IsOpenImmersion.lift_fac_assoc]
        exact Over.w _) : specOver k Γ(P.left, U i) ⟶ specOver k i.ring)
    exact ⟨φ, hφ ▸ Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ hrange)⟩
  choose φ hφ using hφ
  have hL : ∀ i, letI := baseAlgebra P.hom (U i)
      letI := (φ i).toRingHom.toAlgebra
      haveI : IsScalarTower k i.ring Γ(P.left, U i) :=
        .of_algebraMap_eq fun c ↦ ((φ i).commutes c).symm
      ∃ L : C.toTwoChartCurve.Bundle Γ(P.left, U i),
        TwoChartCurve.BundleClass.mk L =
          TwoChartCurve.BundleClass.baseChange Γ(P.left, U i) i.cls :=
    fun i ↦ by
    let := baseAlgebra P.hom (U i)
    let := (φ i).toRingHom.toAlgebra
    exact TwoChartCurve.BundleClass.mk_surjective _
  choose L hL using hL
  -- the point given by the class of the bundle on a chart
  have hclassAt : ∀ i, letI := baseAlgebra P.hom (U i)
      C.classAt x (TwoChartCurve.BundleClass.mk (L i)) =
        (r.homEquiv (affineOpenPoint P (hU i))).1 := fun i ↦ by
    let := baseAlgebra P.hom (U i)
    let := (φ i).toRingHom.toAlgebra
    have : IsScalarTower k i.ring Γ(P.left, U i) :=
      .of_algebraMap_eq fun c ↦ ((φ i).commutes c).symm
    rw [← hφ i, r.homEquiv_comp, hL i, ← C.map_classAt, ← hj i]
    rfl
  have heuler : ∀ i (K : Type u) [Field K] [Algebra k K],
      letI := baseAlgebra P.hom (U i)
      ∀ [Algebra Γ(P.left, U i) K] [IsScalarTower k Γ(P.left, U i) K],
        ((L i).baseChange K).euler =
          (TwoChartCurve.Bundle.trivial C.toTwoChartCurve K).euler + d := by
    intro i K _ _
    let := baseAlgebra P.hom (U i)
    intro _ _
    let := (φ i).toRingHom.toAlgebra
    have : IsScalarTower k i.ring Γ(P.left, U i) :=
      .of_algebraMap_eq fun c ↦ ((φ i).commutes c).symm
    let : Algebra i.ring K := ((algebraMap Γ(P.left, U i) K).comp (φ i).toRingHom).toAlgebra
    have : IsScalarTower i.ring Γ(P.left, U i) K := .of_algebraMap_eq fun _ ↦ rfl
    have : IsScalarTower k i.ring K := .of_algebraMap_eq fun c ↦
      ((congrArg (algebraMap Γ(P.left, U i) K) ((φ i).commutes c)).trans
        (IsScalarTower.algebraMap_apply k Γ(P.left, U i) K c).symm).symm
    rw [← TwoChartCurve.BundleClass.euler_mk, ← TwoChartCurve.BundleClass.baseChange_mk, hL i,
      TwoChartCurve.BundleClass.baseChange_baseChange, i.euler_baseChange_cls]
    rfl
  have hsurj : ∀ i, letI := baseAlgebra P.hom (U i); Function.Surjective (L i).cech := fun i ↦ by
    let := baseAlgebra P.hom (U i)
    refine TwoChartCurve.Bundle.surjective_cech_of_le_euler _ fun K _ _ _ _ ↦ ?_
    rw [heuler i K, TwoChartCurve.Bundle.h1_trivial]
    omega
  let n : ℕ := ((TwoChartCurve.Bundle.trivial C.toTwoChartCurve k).euler + d).toNat
  have htriv := TwoChartCurve.Bundle.euler_trivial C.toTwoChartCurve k
  have hUtop : ⨆ i, U i = ⊤ := top_le_iff.1 fun p _ ↦ Opens.mem_iSup.2 (hcover p)
  -- at most one point has a given class
  have hclass : ∀ G : C.toTwoChartCurve.Bundle k, {a : Spec (.of k) ⟶ P.left |
      ∃ (ha : a ≫ P.hom = 𝟙 _) (i : C.toTwoChartCurve.ChartIndex d) (h : ⊤ ≤ a ⁻¹ᵁ U i),
        letI := baseAlgebra P.hom (U i)
        letI := pointAlgebra a h
        haveI := isScalarTower_baseAlgebra_point P.hom ha h
        Nonempty (TwoChartCurve.Bundle.Iso ((L i).baseChange k) G)}.Finite := fun G ↦ by
    refine Set.Subsingleton.finite ?_
    rintro a ⟨ha, i, h, ⟨e⟩⟩ b ⟨hb, i', h', ⟨e'⟩⟩
    let := baseAlgebra P.hom (U i)
    let := baseAlgebra P.hom (U i')
    let m : ∀ a : Spec (.of k) ⟶ P.left, a ≫ P.hom = 𝟙 _ → (specOver k k ⟶ P) := fun a ha ↦
      Over.homMk a (ha.trans (Spec.map_id (CommRingCat.of k)).symm)
    have hm : m a ha = m b hb := r.homEquiv.injective (Subtype.ext (by
      rw [← C.classAt_baseChange_point x r (hU i) (L i) (hclassAt i) ha h rfl,
        ← C.classAt_baseChange_point x r (hU i') (L i') (hclassAt i') hb h' rfl,
        TwoChartCurve.BundleClass.mk_eq_mk_iff.2 ⟨e⟩,
        TwoChartCurve.BundleClass.mk_eq_mk_iff.2 ⟨e'⟩]))
    exact congrArg (·.left) hm
  obtain ⟨M, f, hf, hfs⟩ := exists_isClosedImmersion_of_bundleFamily P.hom C.toTwoChartCurve L
    hsurj (fun i i' _ hy hy' ↦ C.exists_iso_baseChange_near x r (hU i) (L i) (hclassAt i) (hU i')
      (L i') (hclassAt i') hy hy') (n := n) (by omega) hUtop (fun a ha i h ↦ by
      let := baseAlgebra P.hom (U i)
      let := pointAlgebra a h
      have := isScalarTower_baseAlgebra_point P.hom ha h
      rw [heuler i k]
      omega) hclass
  have w : P.hom ≫ (𝟙_ (Over (Spec (CommRingCat.of k)))).hom = f ≫ projectiveSpaceToBase M k :=
    (Category.comp_id _).trans hfs.symm
  have hlift := pullback.lift_snd P.hom f w
  refine ⟨M, pullback.lift P.hom f w, ?_, ?_⟩
  · have : IsClosedImmersion (pullback.lift P.hom f w ≫
        pullback.snd (𝟙_ (Over (Spec (CommRingCat.of k)))).hom (projectiveSpaceToBase M k)) :=
      by rw [hlift]; exact hf
    have : IsIso (𝟙_ (Over (Spec (CommRingCat.of k)))).hom := inferInstanceAs (IsIso (𝟙 _))
    exact IsClosedImmersion.of_comp _
      (pullback.snd (𝟙_ (Over (Spec (CommRingCat.of k)))).hom (projectiveSpaceToBase M k))
  · rw [pullback.lift_fst]
    exact ((Category.comp_id _).symm.trans (Over.w (toUnit P))).symm

end TwoChartCover

end ClassicalLanglands.Picard
