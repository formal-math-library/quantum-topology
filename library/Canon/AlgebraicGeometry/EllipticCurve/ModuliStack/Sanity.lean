import Canon.AlgebraicGeometry.EllipticCurve.ModuliStack
import Canon.Lemmas.AlgebraicGeometry.SmallGroupSchemes
import Canon.Lemmas.FurtherTheory.StolzTeichner.EtaleSite
import Canon.Lemmas.GroupScheme.ConstantGroup
import Canon.Lemmas.FurtherNotions.EllipticCurve.Double
import Canon.Lemmas.FurtherNotions.EllipticCurve.ProjectiveLine
import Canon.Lemmas.FurtherNotions.EllipticCurve.Singular
import Canon.Lemmas.FurtherNotions.EllipticCurve.Weierstrass
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Unramified.Basic

/-!
# Tests for elliptic curves over rings and their moduli stack

Weierstrass curves with invertible discriminant are elliptic curves, and over a field their points
are Mathlib's.  Points, singular cubics, the projective line, the multiplicative group and curves
with several components are not.  A morphism of elliptic curves over different rings is an
isomorphism exactly if its ring homomorphism is one.  Base change and inversion are morphisms;
multiplication by two and translations are not.
-/

namespace AlgebraicGeometry.EllipticCurve

universe u

open CategoryTheory hiding Projective
open Limits Opposite MonoidalCategory

/-! ### Weierstrass curves -/

section Weierstrass

open CartesianMonoidalCategory FurtherNotions.WeierstrassScheme
open WeierstrassCurve (Projective)
open scoped WeierstrassCurve.Projective

/-- **Weierstrass curves:** a cubic curve in Weierstrass form with invertible discriminant is an
elliptic curve over its ring, whose zero section is the point at infinity. -/
theorem exists_total_weierstrass {R : Type u} [CommRing R] (W : Projective R) [W.IsElliptic] :
    ∃ X : Total.{u}, ∃ h, X = ⟨.of R, Under.mk (zeroSection W), h⟩ :=
  ⟨total W, _, rfl⟩

/-- Base change along a ring homomorphism is a morphism to the given curve from the curve with the
same equation over the other ring. -/
theorem exists_hom_weierstrass {R : Type u} [CommRing R] (W : Projective R) [W.IsElliptic]
    (A : Type u) [CommRing A] [Algebra R A] :
    ∃ f : total (W⁄A) ⟶ total W, f.ring = CommRingCat.ofHom (algebraMap R A) :=
  ⟨totalBaseChange W A, rfl⟩

variable {K : Type u} [Field K] (W : Projective K)

/-- The points of a Weierstrass curve over a field are Mathlib's. -/
theorem bijective_toPoint [W.IsElliptic] : Function.Bijective
    (toPoint : (specOver K K ⟶ (total W).E.obj.right) → (W⁄K).Point) :=
  ⟨toPoint_injective, toPoint_surjective⟩

open GroupScheme in
/-- **Curves with several components are no elliptic curves**, such as the product of an elliptic
curve and a finite group with more than one element. -/
theorem not_exists_total_prod (Γ : Type) [DecidableEq Γ] [Fintype Γ] [Group Γ] [Nontrivial Γ]
    (e : 𝟙_ (Over (Spec (.of K))) ⟶ curve W ⊗ (constantGroup K Γ).X) :
    ¬ ∃ X : Total.{u}, ∃ h, X = ⟨.of K, Under.mk e, h⟩ := by
  rintro ⟨-, ⟨-, -, h, -⟩, -⟩
  have h : GeometricallyConnected (curve W ⊗ (constantGroup K Γ).X).hom := h
  have : Subsingleton (Spec (.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  have : ConnectedSpace ↥(pullback (structureMap W) (constantGroup K Γ).X.hom) :=
    h.connectedSpace_of_subsingleton
  have hs : Surjective (pullback.snd (structureMap W) (constantGroup K Γ).X.hom) := inferInstance
  have : ConnectedSpace (PrimeSpectrum (FiniteGroupFunctions K Γ)) :=
    hs.1.connectedSpace (pullback.snd (structureMap W) (constantGroup K Γ).X.hom).continuous
  -- the functions on the group have an idempotent
  let d : {a : FiniteGroupFunctions K Γ // IsIdempotentElem a} :=
    ⟨.delta 1, (FiniteGroupFunctions.delta_mul_delta 1 1).trans (if_pos rfl)⟩
  obtain ⟨γ, hγ⟩ := exists_ne (1 : Γ)
  have hd (α : Γ) : d.1 α = if α = 1 then 1 else 0 := FiniteGroupFunctions.delta_apply 1 α
  rcases isClopen_iff.1 (PrimeSpectrum.isIdempotentElemEquivClopens d).isClopen with h0 | h0
  · have := congrArg Subtype.val ((map_eq_bot_iff PrimeSpectrum.isIdempotentElemEquivClopens).1
      (TopologicalSpace.Clopens.ext h0) : d = ⊥)
    have := (hd 1).symm.trans (congrFun this 1)
    rw [if_pos rfl] at this
    exact one_ne_zero this
  · have := congrArg Subtype.val ((map_eq_top_iff PrimeSpectrum.isIdempotentElemEquivClopens).1
      (TopologicalSpace.Clopens.ext h0) : d = ⊤)
    have := (hd γ).symm.trans (congrFun this γ)
    rw [if_neg hγ] at this
    exact zero_ne_one this

/-- **The multiplicative group is no elliptic curve:** it is not proper. -/
theorem not_exists_total_multiplicativeGroup (K : Type u) [Field K]
    (e : 𝟙_ (Over (Spec (.of K))) ⟶ (GroupScheme.multiplicativeGroupOver K).X) :
    ¬ ∃ X : Total.{u}, ∃ h, X = ⟨.of K, Under.mk e, h⟩ := fun ⟨_, h, _⟩ =>
  SmallGroupSchemes.not_isProper_multiplicativeGroupOver K h.1

/-- **Singular cubics are no elliptic curves**, such as `y² = x³` over any nonzero ring. -/
theorem not_exists_total_singular {R : Type u} [CommRing R] [Nontrivial R] (W : Projective R)
    {x y : R} (h : W.toAffine.Equation x y) (hs : ¬ W.toAffine.Nonsingular x y) :
    ¬ ∃ X : Total.{u}, ∃ h, X = ⟨.of R, Under.mk (zeroSection W), h⟩ := fun ⟨_, ⟨_, h1, _⟩, _⟩ =>
  have : SmoothOfRelativeDimension 1 (structureMap W) := h1
  not_smooth_structureMap W h hs (SmoothOfRelativeDimension.smooth 1 _)

/-- **The projective line is no elliptic curve:** over a finite field, the number of its points
excludes a group law. -/
theorem not_exists_total_projectiveLine (F : Type u) [Field F] [Finite F]
    (e : 𝟙_ (Over (Spec (.of F))) ⟶ projectiveLine F) :
    ¬ ∃ X : Total.{u}, ∃ h, X = ⟨.of F, Under.mk e, h⟩ := fun ⟨_, ⟨_, _, _, g, _⟩, _⟩ =>
  (FurtherNotions.ProjectiveLine.isEmpty_grpObj F).false g

end Weierstrass

/-! ### Morphisms -/

section Hom

variable {X Y Z : Total.{u}}

/-- The composite of two pullback squares is one. -/
theorem isPullback_comp (f : X ⟶ Y) (g : Y ⟶ Z) : IsPullback (f.map ≫ g.map) X.E.obj.right.hom
    Z.E.obj.right.hom (Spec.map (g.ring ≫ f.ring)) :=
  (f ≫ g).isPullback

/-- **Morphisms are cartesian:** a morphism is an isomorphism if its ring homomorphism is one. -/
theorem isIso_of_isIso_ring (f : X ⟶ Y) [IsIso f.ring] : IsIso f := by
  obtain ⟨g, ⟨hg, hgf⟩, -⟩ := Total.existsUnique_hom f (𝟙 Y) (inv f.ring) (IsIso.hom_inv_id _)
  refine ⟨g, (Total.existsUnique_hom f f (𝟙 _) (Category.comp_id _)).unique ⟨?_, ?_⟩
    ⟨rfl, Category.id_comp f⟩, hgf⟩
  · change g.ring ≫ f.ring = _
    rw [hg, IsIso.inv_hom_id]
  · rw [Category.assoc, hgf, Category.comp_id]

/-- If the map of curves lies over the identity, then the ring homomorphism is the identity. -/
theorem ring_eq_id (f : X ⟶ X) (h : f.map ≫ X.E.obj.right.hom = X.E.obj.right.hom) :
    f.ring = 𝟙 _ := by
  have h0 : X.E.obj.hom.left ≫ X.E.obj.right.hom = 𝟙 _ := Over.w X.E.obj.hom
  have h1 := congrArg (X.E.obj.hom.left ≫ ·) (f.isPullback.w.symm.trans h)
  simp only [reassoc_of% h0] at h1
  exact Spec.map_injective ((h1.trans h0).trans (Spec.map_id _).symm)

open CartesianMonoidalCategory FurtherNotions.WeierstrassScheme
open WeierstrassCurve (Projective)

/-- **Multiplication by two is no morphism:** on the curve `y² = x³ - x` it keeps the zero section,
but the curve is not its own pullback along it. -/
theorem not_exists_hom_double : ¬ ∃ f : total cubic ⟶ total cubic, f.map = (double cubic).left := by
  rintro ⟨f, hf⟩
  have hr : f.ring = 𝟙 _ := ring_eq_id f (by rw [hf]; exact Over.w (double cubic))
  have := f.isPullback
  rw [hf, hr, Spec.map_id] at this
  exact not_isPullback_double_cubic this

variable {K : Type u} [Field K] (W : Projective K) [W.IsElliptic]

/-- Translation by a point of a Weierstrass curve. -/
noncomputable def translation (P : 𝟙_ (Over (Spec (.of K))) ⟶ curve W) : curve W ≅ curve W :=
  let := FurtherNotions.WeierstrassScheme.grpObj W
  GrpObj.mulRight P

/-- **Translations are no morphisms**, except by the zero section. -/
theorem eq_zeroSection_of_translation {P : 𝟙_ (Over (Spec (.of K))) ⟶ curve W}
    (h : ∃ f : total W ⟶ total W, f.map = (translation W P).hom.left) : P = zeroSection W := by
  obtain ⟨f, hf⟩ := h
  have hr : f.ring = 𝟙 _ := ring_eq_id f (by rw [hf]; exact Over.w (translation W P).hom)
  have h1 : zeroSection W ≫ (translation W P).hom = P := by
    let := FurtherNotions.WeierstrassScheme.grpObj W
    have h := MonObj.lift_comp_one_left (B := curve W) (𝟙 _) P
    rw [Category.id_comp] at h
    rw [translation, GrpObj.mulRight_hom, ← Category.assoc, comp_lift, Category.comp_id,
      ← Category.assoc, Subsingleton.elim (zeroSection W ≫ toUnit _) (𝟙 _), Category.id_comp]
    exact h
  have h2 := f.zero_comp
  rw [hf, hr, Spec.map_id] at h2
  rw [← h1]
  ext1
  exact h2.trans (Category.id_comp _)

/-- **Inversion is an automorphism** of order at most two. -/
theorem exists_hom_neg : ∃ f : total W ⟶ total W, f.map = (neg W).left ∧ f ≫ f = 𝟙 _ := by
  have hz : zeroSection W ≫ neg W = zeroSection W := by
    have : IsReduced (𝟙_ (Over (Spec (.of K)))).left := inferInstanceAs (IsReduced (Spec (.of K)))
    refine hom_ext_of_toPoint W fun L _ _ t => ?_
    rw [← Category.assoc, toPoint_neg, toPoint_zeroSection, neg_zero]
  have hn : neg W ≫ neg W = 𝟙 _ := hom_ext_of_toPoint W fun L _ _ t => by
    rw [← Category.assoc, toPoint_neg, toPoint_neg, neg_neg, Category.comp_id]
  have hl : (neg W).left ≫ (neg W).left = 𝟙 _ := congrArg (fun f => f.left) hn
  have : IsIso (neg W).left := ⟨_, hl, hl⟩
  have hp : IsPullback (neg W).left (structureMap W) (structureMap W) (𝟙 _) :=
    .of_horiz_isIso ⟨(Over.w (neg W)).trans (Category.comp_id _).symm⟩
  exact ⟨⟨𝟙 _, (neg W).left, by rw [Spec.map_id]; exact hp, by
    rw [Spec.map_id]
    exact (congrArg (fun f => f.left) hz).trans (Category.id_comp _).symm⟩, rfl,
    Total.Hom.ext (Category.comp_id _) hl⟩

end Hom

/-! ### Points, formal groups and the étale site -/

attribute [local instance] EllipticCurve.grpObj

open scoped MonObj

/-- Over the zero ring, the base `Spec 0 = ∅`, pointed by the identity, is an elliptic curve. -/
theorem isEllipticCurve_zeroRing :
    IsEllipticCurve (CommRingCat.of PUnit.{u + 1})
      (Under.mk (𝟙 (𝟙_ (Over (Spec (CommRingCat.of PUnit.{u + 1})))))) := by
  refine ⟨by change IsProper (𝟙 (Spec (CommRingCat.of PUnit.{u + 1}))); infer_instance,
    ⟨fun x => spec_punit_isEmpty.elim x⟩,
    ⟨by
      intro K _ y _ _ _ _
      exact spec_punit_isEmpty.elim (y (show Spec (.of K) from IsLocalRing.closedPoint K))⟩,
    ⟨GrpObj.instTensorUnit, rfl⟩⟩

/-- Over a field `K`, the base `Spec K`, pointed by the identity, is not an elliptic curve: it is
smooth of relative dimension `0`, not `1`. -/
theorem not_exists_total_base (K : Type u) [Field K] :
    ¬ ∃ X : Total.{u}, ∃ h, X = ⟨.of K, Under.mk (𝟙 (𝟙_ (Over (Spec (.of K))))), h⟩ := by
  rintro ⟨-, ⟨-, h, -⟩, -⟩
  have h' : SmoothOfRelativeDimension 1 (Spec.map (𝟙 (CommRingCat.of K))) := by
    rw [Spec.map_id]; exact h
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)] at h'
  obtain ⟨s, hs, H⟩ := h'
  obtain ⟨t, ht, ht0⟩ : ∃ t ∈ s, t ≠ 0 := by
    by_contra! hc
    rw [Ideal.span_eq_bot.2 hc] at hs
    exact bot_ne_top hs
  have H1 := H t ht
  simp only [CommRingCat.hom_id, RingHom.comp_id] at H1
  rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap] at H1
  have : Nontrivial (Localization.Away t) :=
    (IsLocalization.injective (Localization.Away t)
      (powers_le_nonZeroDivisors_of_noZeroDivisors ht0)).nontrivial
  have hr : Module.rank (Localization.Away t) Ω[Localization.Away t⁄K] = (1 : ℕ) :=
    Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential 1
  rw [rank_subsingleton'] at hr
  simp at hr

/-- The group law of an elliptic curve has the zero section as its unit. -/
theorem grpObj_one {R : CommRingCat.{u}} (E : EllipticCurve R) :
    E.grpObj.one = E.obj.hom :=
  Classical.choose_spec E.property.2.2.2

/-- Over a field-valued point `Spec K → Spec R`, the formal group has only the identity point. -/
theorem formalPoints_field_eq_one {R : CommRingCat.{u}} (E : EllipticCurve R) (K : Type u)
    [Field K] (s : Spec (.of K) ⟶ Spec R) (x : E.formalPoints (Over.mk s)) :
    (x : Over.mk s ⟶ E.obj.right) = 1 := by
  have hx := x.2 K s (𝟙 _)
  rwa [Category.id_comp] at hx

/-- If `e` is a section of `π`, the residue field map of `π` at a point of the section is onto. -/
theorem surjective_residueFieldMap_of_section {X S : Scheme.{u}} (π : X ⟶ S) (e : S ⟶ X)
    (he : e ≫ π = 𝟙 S) (q : S) : Function.Surjective (π.residueFieldMap (e q)) := by
  have hb : ∀ h : S ⟶ S, h = 𝟙 S → Function.Bijective (h.residueFieldMap q) := by
    rintro h rfl
    rw [Scheme.residueFieldMap_id]
    exact Function.bijective_id
  have h := (hb _ he).2
  rw [Scheme.residueFieldMap_comp] at h
  intro y
  obtain ⟨x, hx⟩ := h (e.residueFieldMap q y)
  exact ⟨x, (e.residueFieldMap q).hom.injective hx⟩

/-- Two field-valued points of `X` with the same image in `S` and the same underlying point, lying
on a section `e` of `π : X → S`, are equal. -/
theorem eq_of_comp_eq_of_mem_range {X S : Scheme.{u}} (π : X ⟶ S) (e : S ⟶ X)
    (he : e ≫ π = 𝟙 S) {K : Type u} [Field K] (f₁ f₂ : Spec (.of K) ⟶ X)
    (hπ : f₁ ≫ π = f₂ ≫ π) (p : Spec (.of K)) (hpt : f₁ p = f₂ p) (hr : f₁ p ∈ Set.range e) :
    f₁ = f₂ := by
  obtain ⟨⟨z₁, α₁⟩, rfl⟩ := (Scheme.SpecToEquivOfField K X).symm.surjective f₁
  obtain ⟨⟨z₂, α₂⟩, rfl⟩ := (Scheme.SpecToEquivOfField K X).symm.surjective f₂
  simp only [Scheme.SpecToEquivOfField_symm_apply] at hpt hr hπ ⊢
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply,
    Scheme.fromSpecResidueField_apply] at hpt
  rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] at hr
  subst hpt
  obtain ⟨q, rfl⟩ := hr
  rw [Category.assoc, Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
    ← Spec.map_comp_assoc, ← Spec.map_comp_assoc] at hπ
  have h : (⟨_, π.residueFieldMap (e q) ≫ α₁⟩ : Σ x, S.residueField x ⟶ .of K) =
      ⟨_, π.residueFieldMap (e q) ≫ α₂⟩ :=
    (Scheme.SpecToEquivOfField K S).symm.injective hπ
  have hα := eq_of_heq (Sigma.mk.inj h).2
  have : α₁ = α₂ := by
    ext y
    obtain ⟨x, rfl⟩ := surjective_residueFieldMap_of_section π e he q y
    exact congrArg (fun φ => φ.hom x) hα
  rw [this]

/-- The identity of `E(T)` is the composite `T → Spec R → E` through the zero section. -/
theorem one_left_eq {R : CommRingCat.{u}} (E : EllipticCurve R) (T : Over (Spec R)) :
    (1 : T ⟶ E.obj.right).left = T.hom ≫ E.obj.hom.left := by
  have h : (1 : T ⟶ E.obj.right) = CartesianMonoidalCategory.toUnit T ≫ E.obj.hom := by
    rw [← grpObj_one]; rfl
  rw [h, Over.comp_left]
  rfl

/-- `Ê` is the formal completion along the zero section: a point `x : T → E` lies in `Ê(T)` iff it
maps every point of `T` into the image of the zero section `e : Spec R → E`. -/
theorem mem_formalPoints_iff {R : CommRingCat.{u}} (E : EllipticCurve R) (T : Over (Spec R))
    (x : T ⟶ E.obj.right) :
    x ∈ E.formalPoints T ↔ ∀ t : T.left, x.left t ∈ Set.range E.obj.hom.left := by
  have he : E.obj.hom.left ≫ E.obj.right.hom = 𝟙 _ := Over.w E.obj.hom
  constructor
  · intro hx t
    have h := congrArg (fun f => Over.Hom.left f) (hx (T.left.residueField t)
      (T.left.fromSpecResidueField t ≫ T.hom) (Over.homMk (T.left.fromSpecResidueField t)))
    simp only [Over.comp_left, one_left_eq] at h
    let p : Spec (T.left.residueField t) := IsLocalRing.closedPoint _
    refine ⟨(T.left.fromSpecResidueField t ≫ T.hom) p, ?_⟩
    have h' := congrArg (fun f => f p) h
    simp only [Over.homMk_left, Over.mk_hom, Scheme.Hom.comp_apply] at h'
    rw [Scheme.fromSpecResidueField_apply] at h'
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
    exact h'.symm
  · intro hx K _ s k
    apply Over.OverMorphism.ext
    rw [Over.comp_left, one_left_eq]
    let p : Spec (.of K) := IsLocalRing.closedPoint K
    obtain ⟨q, hq⟩ := hx (k.left p)
    have hq' : q = s p := by
      have h1 := congrArg (fun f => f q) he
      have h2 : (k.left ≫ x.left ≫ E.obj.right.hom) p = s p := by rw [Over.w x, Over.w k]; rfl
      simp only [Scheme.Hom.comp_apply] at h1 h2
      rw [← hq] at h2
      exact h1.symm.trans h2
    refine eq_of_comp_eq_of_mem_range E.obj.right.hom E.obj.hom.left he _ _ ?_ p ?_ ?_
    · rw [Category.assoc, Over.w x, Over.w k, Category.assoc, he]
      exact (Category.comp_id _).symm
    · rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, ← hq, hq']; rfl
    · rw [Scheme.Hom.comp_apply]; exact hx _

/-- The ring of every object of `U` is finitely presented over `ℤ`. -/
theorem finitePresentation_of_etaleSite (X : EtaleSite.{u}) :
    Algebra.FinitePresentation ℤ X.obj.R :=
  X.property.1

/-- Lifts along a square-zero thickening into an object of `U` are unique. -/
theorem etaleSite_lift_unique (X : EtaleSite.{u}) {A B : Total.{u}} (q : B ⟶ A)
    (hs : Function.Surjective q.ring.hom) (hk : RingHom.ker q.ring.hom ^ 2 = ⊥)
    (h h' : A ⟶ X.obj) (e : q ≫ h = q ≫ h') : h = h' :=
  (X.property.2 q hs hk (q ≫ h)).unique rfl e.symm

/-- Lifts along a square-zero thickening into an object of `U` exist. -/
theorem etaleSite_lift_exists (X : EtaleSite.{u}) {A B : Total.{u}} (q : B ⟶ A)
    (hs : Function.Surjective q.ring.hom) (hk : RingHom.ker q.ring.hom ^ 2 = ⊥)
    (g : B ⟶ X.obj) : ∃ h : A ⟶ X.obj, q ≫ h = g :=
  (X.property.2 q hs hk g).exists

/-- A family in `U` that is jointly surjective on spectra generates a covering sieve. -/
theorem generate_mem_etaleTopology (X : EtaleSite.{u}) (P : Presieve X)
    (hP : ∀ p : Spec X.obj.R, ∃ (Y : EtaleSite.{u}) (f : Y ⟶ X),
      P f ∧ p ∈ Set.range (Spec.map f.hom.ring)) :
    Sieve.generate P ∈ etaleTopology X :=
  Precoverage.generate_mem_toGrothendieck hP

/-- Over the zero ring, the empty curve is an object of `U`: `ℤ → 0` is finitely presented, and a
square-zero thickening mapping to `(0, ∅)` has zero rings and empty curves, so lifts are unique. -/
theorem isEtaleClassified_zeroRing :
    IsEtaleClassified
      (⟨CommRingCat.of PUnit.{u + 1}, ⟨_, isEllipticCurve_zeroRing⟩⟩ : Total.{u}) := by
  have hE : ∀ Y : Total.{u}, Subsingleton Y.R → IsEmpty Y.E.obj.right.left := fun Y hY =>
    ⟨fun y => (PrimeSpectrum.isEmpty_iff_subsingleton.2 hY).false (Y.E.obj.right.hom y)⟩
  refine ⟨?_, fun A B q _ hk g => ?_⟩
  · exact Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have hB : Subsingleton B.R := by
    exact subsingleton_of_zero_eq_one ((map_zero g.ring.hom).symm.trans
      ((congrArg g.ring.hom (Subsingleton.elim 0 1)).trans (map_one g.ring.hom)))
  have hA : Subsingleton A.R := by
    have htop : RingHom.ker q.ring.hom = ⊤ := by
      ext a
      simp only [RingHom.mem_ker, Submodule.mem_top, iff_true]
      exact Subsingleton.elim _ _
    rw [htop, Ideal.top_pow] at hk
    have h1 : (1 : A.R) ∈ (⊥ : Ideal A.R) := hk ▸ Submodule.mem_top
    exact subsingleton_of_zero_eq_one (Ideal.mem_bot.1 h1).symm
  have := hE A hA
  have := hE B hB
  have : IsEmpty (Spec A.R) := PrimeSpectrum.isEmpty_iff_subsingleton.2 hA
  have : IsEmpty (𝟙_ (Over (Spec A.R))).left := PrimeSpectrum.isEmpty_iff_subsingleton.2 hA
  let r : CommRingCat.of PUnit.{u + 1} ⟶ A.R := CommRingCat.ofHom
    { toFun _ := 0
      map_one' := Subsingleton.elim _ _
      map_mul' _ _ := Subsingleton.elim _ _
      map_zero' := rfl
      map_add' _ _ := Subsingleton.elim _ _ }
  let h : A ⟶ (⟨CommRingCat.of PUnit.{u + 1}, ⟨_, isEllipticCurve_zeroRing⟩⟩ : Total.{u}) :=
    ⟨r, IsInitial.to isInitialOfIsEmpty _,
      IsPullback.of_vert_isIso ⟨IsInitial.hom_ext isInitialOfIsEmpty _ _⟩,
      IsInitial.hom_ext isInitialOfIsEmpty _ _⟩
  refine ⟨h, Total.Hom.ext ?_ ?_, fun h' _ => Total.Hom.ext ?_ ?_⟩
  · ext; exact Subsingleton.elim _ _
  · exact IsInitial.hom_ext isInitialOfIsEmpty _ _
  · ext; exact Subsingleton.elim _ _
  · exact IsInitial.hom_ext isInitialOfIsEmpty _ _

/-- The identity family is an étale covering. -/
theorem singleton_id_mem_etalePrecoverage (X : EtaleSite.{u}) :
    Presieve.singleton (𝟙 X) ∈ etalePrecoverage X := by
  intro p
  refine ⟨X, 𝟙 X, Presieve.singleton_self _, p, ?_⟩
  change Spec.map (𝟙 X.obj.R) p = p
  rw [Spec.map_id]
  rfl

/-- The empty family does not cover an object over a nonzero ring. -/
theorem bot_not_mem_etalePrecoverage (X : EtaleSite.{u}) [Nontrivial X.obj.R] :
    (⊥ : Presieve X) ∉ etalePrecoverage X := fun h =>
  (h (Nonempty.some inferInstance : PrimeSpectrum X.obj.R)).choose_spec.choose_spec.1

/-- `O(R, E) = R`: the structure sheaf evaluates to the base ring, and a morphism acts by its ring
map. -/
theorem structurePresheaf_map {X Y : EtaleSite.{u}} (f : X ⟶ Y) :
    structurePresheaf.map f.op = f.hom.ring :=
  rfl

/-- If the curve of an object of `U` is nonempty, then `O(R, E)` is a nonzero ring. -/
theorem nontrivial_structurePresheaf_obj (X : EtaleSite.{u})
    (h : Nonempty X.obj.E.obj.right.left) : Nontrivial (structurePresheaf.obj (op X)) := by
  obtain ⟨x⟩ := h
  by_contra hR
  rw [not_nontrivial_iff_subsingleton] at hR
  exact (PrimeSpectrum.isEmpty_iff_subsingleton.2 hR).false (X.obj.E.obj.right.hom x)

/-- At the zero-ring object `(0, ∅)` of `U`, the structure sheaf is the zero ring. -/
theorem subsingleton_structurePresheaf_zeroRing :
    Subsingleton (structurePresheaf.obj (op (⟨⟨CommRingCat.of PUnit.{u + 1},
      ⟨_, isEllipticCurve_zeroRing⟩⟩, isEtaleClassified_zeroRing⟩ : EtaleSite.{u}))) :=
  inferInstanceAs (Subsingleton PUnit)

end AlgebraicGeometry.EllipticCurve
