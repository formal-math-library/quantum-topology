/-
Tests of the oriented bordism bicategory.
-/
import Canon.Bordism.CobBicat
import Canon.Bordism.Category
import Canon.Bordism.Witnesses.Interval
import Canon.Bordism.Witnesses.SignedCountInvariant
import Canon.Bordism.Witnesses.SwapCylinder
import Canon.Bordism.Witnesses.ThreePoints
import Canon.Bordism.Witnesses.TwoIntervals
import Canon.Lemmas.Bordism.Category
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Bordism.GluingCongr
import Canon.Lemmas.Bordism.Oriented.CylinderTwist
import Canon.Lemmas.Bordism.Oriented.EndEmpty
import Canon.Lemmas.Bordism.Oriented.ThreeSpheres
import Canon.Lemmas.Bordism.TwoClosed
import Canon.Lemmas.Bordism.TwoAddClosed
import Canon.Lemmas.Manifold.CircleTimesSphere

/-!
# Tests of the oriented bordism bicategory

The 1-morphisms.  The bordisms equivalent to a composite are exactly the gluings of the two
factors, and on classes the composition and the identities are those of the bordism category.
Two intervals compose to an interval; the identity followed by the crossed pair of intervals is
not the straight pair.  Orientations count: there is no 1-morphism from the positive to the
negative point, and none from the positive point to the empty object.  A 1-morphism is a bordism
and not a class: the interval and its squeezed copy are different and isomorphic.

The 2-morphisms.  Vertical composites and horizontal composites, the latter formed by the two
whiskerings, are the classes of all gluings of representatives.  Some 2-morphism from a
1-morphism to itself is not the identity, some has no inverse, also after whiskering, and a
sphere is a 1-morphism without an inverse up to 2-isomorphism.  Isomorphisms of bordisms give the
same 2-morphism exactly when they are pseudo-isotopic, and the twist of the cylinder over the
circle is not trivial.  In `η ≫ θ` the bordism of `η` comes first, and for automorphisms of three
spheres the order matters.  The endomorphisms of the empty object are the closed manifolds, and the
2-morphisms between them their bordisms up to diffeomorphisms fixed near the two ends: an
equivalence of categories takes the bordism category one dimension up to these endomorphisms.

The constraints.  The associator is the class of the mapping cylinder of every isomorphism which
respects the three pieces, and the unitors those of every isomorphism which pushes the cylinder
into the collar and fixes the rest.  Over an empty object such an isomorphism is the inverse of
the inclusion.
-/

namespace Oriented.CobBicat.Sanity

open CategoryTheory Bicategory
open BordismB BordismB.TwoBordism EndEmpty
open scoped Manifold ContDiff

variable {m : ℕ}

/-- A closed oriented manifold, as an object of the bordism bicategory. -/
abbrev obj (M : ClosedOrientedManifold m) : CobBicat m :=
  M

/-- The 2-morphism which a bordism between bordisms represents. -/
abbrev mk₂ {X Y : CobBicat m} {f g : X ⟶ Y} (W : TwoBordism (M := X.as) (N := Y.as) f g) :
    f ⟶ g :=
  Class.mk W

/-! ### The 1-morphisms -/

/-- A bordism is equivalent to the composite `f ≫ g` exactly when it is a gluing of `f` and `g`
along the middle object, `f` first. -/
theorem equiv_comp_iff {X Y Z : CobBicat m} (f : X ⟶ Y) (g : Y ⟶ Z) (W : BordismB X Z) :
    W.Equiv (f ≫ g) ↔
      ∃ (j₁ : BordismB.carrier f → W.carrier) (j₂ : BordismB.carrier g → W.carrier),
        IsGluing f g W j₁ j₂ := by
  have key : ∀ {M N P : ClosedOrientedManifold m} (f : BordismB M N) (g : BordismB N P)
      (W : BordismB M P), W.Equiv (glue f g) ↔
        ∃ (j₁ : f.carrier → W.carrier) (j₂ : g.carrier → W.carrier), IsGluing f g W j₁ j₂ := by
    intro M N P f g W
    rw [← Hom.mk_comp_mk_eq_mk_iff, Hom.mk_comp_mk, Hom.mk_eq_mk_iff]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  exact key f g W

/-- The classes of the 1-morphisms compose as in the bordism category, with its identities. -/
theorem mk_comp_and_mk_id {X Y Z : CobBicat m} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.mk (f ≫ g) = (Hom.mk f).comp (Hom.mk g) ∧ Hom.mk (𝟙 X ≫ f) = Hom.mk f ∧
      Hom.mk (f ≫ 𝟙 Y) = Hom.mk f :=
  ⟨(Hom.mk_comp_mk f g).symm,
    Hom.mk_eq_mk_iff.2 (isGluing_glue (cylinder X.as) f).equiv_of_cylinder_left,
    Hom.mk_eq_mk_iff.2 (isGluing_glue f (cylinder Y.as)).equiv_of_cylinder_right⟩

/-- Two intervals compose to an interval. -/
theorem comp_interval_interval (f : obj point ⟶ obj point) (hf : f = interval) :
    BordismB.Equiv (f ≫ f) interval := by
  subst hf
  have hsub : Subsingleton point.carrier :=
    inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
  have hcyl : interval.Equiv (cylinder point) := by
    refine equiv_cylinder_of_diffeomorph interval
      { toFun := fun z => (z, (0 : EuclideanSpace ℝ (Fin 0)))
        invFun := fun p => p.1
        left_inv := fun _ => rfl
        right_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
        contMDiff_toFun := contMDiff_id.prodMk contMDiff_const
        contMDiff_invFun := contMDiff_fst } (fun p => ?_) (fun p => ?_)
    · exact Prod.ext rfl (Subsingleton.elim _ _)
    · exact Prod.ext rfl (Subsingleton.elim _ _)
  exact ((isGluing_glue interval interval).equiv_of_equiv
    (isGluing_glue interval (cylinder point)) (BordismB.Equiv.refl interval) hcyl).trans
      (isGluing_glue interval (cylinder point)).equiv_of_cylinder_right

/-- Along the empty object nothing is glued: the composite of two endomorphisms of the empty
object, closed manifolds, is their disjoint union. -/
theorem nonempty_homeomorph_comp_empty
    (f g : obj (ClosedOrientedManifold.empty m) ⟶ obj (ClosedOrientedManifold.empty m)) :
    Nonempty (BordismB.carrier f ⊕ BordismB.carrier g ≃ₜ BordismB.carrier (f ≫ g)) := by
  have hE : IsEmpty (ClosedOrientedManifold.empty m).carrier := inferInstanceAs (IsEmpty Empty)
  have h := isGluing_glue f g
  have hbij : Function.Bijective (Sum.elim (glueInl f g) (glueInr f g)) := by
    refine ⟨?_, fun x => ?_⟩
    · rintro (a | a) (b | b) hab
      · exact congrArg Sum.inl (h.injective_left hab)
      · obtain ⟨y, -⟩ := (h.eq_iff a b).1 hab
        exact hE.elim y
      · obtain ⟨y, -⟩ := (h.eq_iff b a).1 hab.symm
        exact hE.elim y
      · exact congrArg Sum.inr (h.injective_right hab)
    · rcases h.exists_eq x with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact ⟨Sum.inl w, rfl⟩
      · exact ⟨Sum.inr w, rfl⟩
  exact ⟨((continuous_sum_dom.2 ⟨h.continuous_left, h.continuous_right⟩ :
      Continuous (Sum.elim (glueInl f g) (glueInr f g)))).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ hbij)⟩

/-- Failure: the identity of two points followed by the crossed pair of intervals is equivalent
to the crossed pair and not to the straight one. -/
theorem comp_crossedIntervals (f : obj twoPoints ⟶ obj twoPoints) (hf : f = crossedIntervals) :
    BordismB.Equiv (𝟙 (obj twoPoints) ≫ f) crossedIntervals ∧
      ¬ BordismB.Equiv (𝟙 (obj twoPoints) ≫ f) twoIntervals := by
  subst hf
  exact ⟨(isGluing_glue (cylinder twoPoints) crossedIntervals).equiv_of_cylinder_left, fun h =>
    not_equiv_twoIntervals_crossedIntervals
      (h.symm.trans (isGluing_glue (cylinder twoPoints) crossedIntervals).equiv_of_cylinder_left)⟩

/-- Composition follows the arrow of time: the cylinders of the exchange of the first two of three
points and of the exchange of the last two compose to the cylinder of the first followed by the
second, and not to that of the other order. -/
theorem comp_swapFirst_swapLast :
    ∀ f g : obj threePoints ⟶ obj threePoints,
      f = BordismB.ofDiffeo swapFirst preserves_swapFirst →
      g = BordismB.ofDiffeo swapLast preserves_swapLast →
      BordismB.Equiv (f ≫ g)
          (BordismB.ofDiffeo (swapFirst.trans swapLast) preserves_swapFirst_trans_swapLast) ∧
        ¬ BordismB.Equiv (f ≫ g)
          (BordismB.ofDiffeo (swapLast.trans swapFirst) preserves_swapLast_trans_swapFirst) := by
  rintro f g rfl rfl
  have e := Hom.mk_eq_mk_iff.1 ((Hom.mk_comp_mk (BordismB.ofDiffeo swapFirst preserves_swapFirst)
      (BordismB.ofDiffeo swapLast preserves_swapLast)).symm.trans
    (Hom.mk_ofDiffeo_comp_mk_ofDiffeo_eq swapFirst preserves_swapFirst swapLast preserves_swapLast
      preserves_swapFirst_trans_swapLast))
  refine ⟨e, fun h => ?_⟩
  have : DiscreteTopology threePoints.carrier :=
    inferInstanceAs (DiscreteTopology ((EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) ⊕
      EuclideanSpace ℝ (Fin 0)))
  have hx := apply_mem_connectedComponent_of_ofDiffeo_equiv (e.symm.trans h)
    (Sum.inl (Sum.inl (0 : EuclideanSpace ℝ (Fin 0))))
  rw [connectedComponent_eq_singleton] at hx
  exact Sum.inr_ne_inl hx

/-- Orientations count: no 1-morphism leads from the positive to the negative point, and none
from the positive point to the empty object. -/
theorem isEmpty_hom_point :
    IsEmpty (obj point ⟶ obj negPoint) ∧
      IsEmpty (obj point ⟶ obj (ClosedOrientedManifold.empty 0)) := by
  refine ⟨⟨fun f => ?_⟩, ⟨fun f => ?_⟩⟩
  · have h := signedCount_eq_of_bordism (M := point) (N := negPoint) f
    rw [signedCount_point, signedCount_negPoint] at h
    omega
  · have h := signedCount_eq_of_bordism (M := point) (N := ClosedOrientedManifold.empty 0) f
    have : IsEmpty (ClosedOrientedManifold.empty 0).carrier := inferInstanceAs (IsEmpty Empty)
    rw [signedCount_point, signedCount_of_isEmpty] at h
    omega

/-- The identity of an object is a product with a segment. -/
theorem nonempty_homeomorph_id (M : ClosedOrientedManifold m) :
    Nonempty (BordismB.carrier (M := M) (N := M) (𝟙 (obj M)) ≃ₜ Set.Icc (0 : ℝ) 1 × M.carrier) :=
  ⟨(cylinderDiffeomorph M).toHomeomorph⟩

/-- Equivalent bordisms are isomorphic 1-morphisms. -/
theorem nonempty_iso_of_equiv {X Y : CobBicat m} {f g : X ⟶ Y} (h : BordismB.Equiv f g) :
    Nonempty (f ≅ g) :=
  (CollarDiffeo.nonempty_iff_equiv.2 h).map mapCyl

/-- A 1-morphism is a bordism and not a class: the interval and the interval with a squeezed
collar are different 1-morphisms, and isomorphic. -/
theorem exists_ne_and_iso :
    ∃ f g : obj point ⟶ obj point, f ≠ g ∧ Nonempty (f ≅ g) := by
  refine ⟨interval, squeezedInterval, fun h => ?_, nonempty_iso_of_equiv
    interval_equiv_squeezedInterval⟩
  have key : ∀ W : BordismB point point, interval = W →
      ∃ χ : interval.carrier → W.carrier, Continuous χ ∧
        (∀ p, χ (interval.inCollar p) = W.inCollar p) ∧
        ∀ q, χ (interval.outCollar q) = W.outCollar q := by
    rintro W rfl
    exact ⟨id, continuous_id, fun _ => rfl, fun _ => rfl⟩
  exact not_exists_continuous_interval_squeezedInterval (key _ h)

/-! ### The 2-morphisms -/

/-- Every 2-morphism is the class of a bordism between bordisms. -/
theorem forall_hom₂_iff {X Y : CobBicat m} {f g : X ⟶ Y} (P : (f ⟶ g) → Prop) :
    (∀ η, P η) ↔ ∀ W : TwoBordism (M := X.as) (N := Y.as) f g, P (mk₂ W) :=
  ⟨fun h W => h _, fun h η => by
    obtain ⟨W, rfl⟩ := Class.exists_rep (S := f) (T := g) η
    exact h W⟩

/-- The class of a bordism is the identity 2-morphism exactly when the bordism is equivalent to
the cylinder. -/
theorem mk_eq_id_iff {X Y : CobBicat m} {f : X ⟶ Y} (W : TwoBordism (M := X.as) (N := Y.as) f f) :
    mk₂ W = 𝟙 f ↔ W.Equiv (TwoBordism.cylinder f) :=
  Class.mk_eq_mk_iff

/-- The vertical composite of two classes is the class of every vertical gluing of the two
bordisms, the first one below. -/
theorem mk_comp_mk_eq_of_isVerticalGluing {X Y : CobBicat m} {f g h : X ⟶ Y}
    {W₁ : TwoBordism (M := X.as) (N := Y.as) f g} {W₂ : TwoBordism (M := X.as) (N := Y.as) g h}
    {V : TwoBordism (M := X.as) (N := Y.as) f h} {j₁ : W₁.carrier → V.carrier}
    {j₂ : W₂.carrier → V.carrier} (hV : IsVerticalGluing W₁ W₂ V j₁ j₂) :
    mk₂ W₁ ≫ mk₂ W₂ = mk₂ V :=
  (Class.IsVComp.eq_vcomp ⟨W₁, W₂, V, j₁, j₂, rfl, rfl, rfl, hV⟩).symm

/-- The vertical composition of the bicategory is that of the gluings: some vertical gluing of
representatives gives the composite, and every vertical composite of two classes is equal to it. -/
theorem isVComp_iff {X Y : CobBicat m} {f g h : X ⟶ Y} (η : f ⟶ g) (θ : g ⟶ h) (c : f ⟶ h) :
    Class.IsVComp η θ c ↔
      c = @CategoryStruct.comp (X ⟶ Y) (Bicategory.homCategory X Y).toCategoryStruct f g h η θ :=
  ⟨fun H => H.eq_vcomp, fun e => e ▸ Class.isVComp_vcomp η θ⟩

/-- The horizontal composite of the two whiskerings is the only horizontal composite, for the
presentations of the composites as gluings. -/
theorem isHComp_iff {X Y Z : CobBicat m} {f f' : X ⟶ Y} {g g' : Y ⟶ Z} (η : f ⟶ f')
    (θ : g ⟶ g') (c : f ≫ g ⟶ f' ≫ g') :
    Class.IsHComp (glueL f g) (glueR f g) (glueL f' g') (glueR f' g') η θ c ↔
      c = (η ▷ g) ≫ (f' ◁ θ) := by
  rw [whiskerRight_comp_whiskerLeft_eq]
  exact ⟨fun H => H.eq_hcomp _ _, fun e => e ▸ Class.isHComp_hglue η θ⟩

/-- The horizontal composite of two classes is the class of every horizontal gluing of the two
bordisms along the cylinder over the common object. -/
theorem mk_whisker_eq_of_isHorizontalGluing {X Y Z : CobBicat m} {f f' : X ⟶ Y}
    {g g' : Y ⟶ Z} {W : TwoBordism (M := X.as) (N := Y.as) f f'}
    {W' : TwoBordism (M := Y.as) (N := Z.as) g g'}
    {V : TwoBordism (M := X.as) (N := Z.as) (f ≫ g) (f' ≫ g')} {j : W.carrier → V.carrier}
    {j' : W'.carrier → V.carrier}
    (hV : IsHorizontalGluing W W' V (glueL f g) (glueR f g) (glueL f' g') (glueR f' g') j j') :
    (mk₂ W ▷ g) ≫ (f' ◁ mk₂ W') = mk₂ V :=
  ((isHComp_iff _ _ _).1 ⟨W, W', V, j, j', rfl, rfl, rfl, hV⟩).symm

/-- A whiskering on either side is the horizontal composite with an identity. -/
theorem isHComp_whisker {X Y Z : CobBicat m} {f f' : X ⟶ Y} {g g' : Y ⟶ Z} (η : f ⟶ f')
    (θ : g ⟶ g') :
    Class.IsHComp (glueL f g) (glueR f g) (glueL f' g) (glueR f' g) η (𝟙 g) (η ▷ g) ∧
      Class.IsHComp (glueL f g) (glueR f g) (glueL f g') (glueR f g') (𝟙 f) θ (f ◁ θ) :=
  ⟨(isHComp_iff η (𝟙 g) _).2 (by rw [whiskerLeft_id, Category.comp_id]),
    (isHComp_iff (𝟙 f) θ _).2 (by rw [id_whiskerRight, Category.id_comp])⟩

/-- The 2-isomorphism of an isomorphism of bordisms is the class of its mapping cylinder, and
its inverse that of the inverse isomorphism. -/
theorem mapCyl_eq {X Y : CobBicat m} {f g : X ⟶ Y}
    (p : CollarDiffeo (M := X.as) (N := Y.as) f g) :
    (mapCyl p).hom = mk₂ (mappingCylinder p.toDiffeomorph p.preserves p.inCollar p.outCollar) ∧
      (mapCyl p).inv = mk₂ (mappingCylinder p.symm.toDiffeomorph p.symm.preserves
        p.symm.inCollar p.symm.outCollar) :=
  ⟨rfl, rfl⟩

/-- The 2-morphisms of isomorphisms of bordisms compose as the isomorphisms do, and the identity
gives the identity. -/
theorem mapCyl_trans {X Y : CobBicat m} {f g h : X ⟶ Y}
    (p : CollarDiffeo (M := X.as) (N := Y.as) f g) (q : CollarDiffeo (M := X.as) (N := Y.as) g h) :
    (mapCyl p).hom ≫ (mapCyl q).hom = (mapCyl (p.trans q)).hom ∧
      (mapCyl (CollarDiffeo.refl f)).hom = 𝟙 f :=
  ⟨Class.vcomp_ofDiffeo p q, Class.ofDiffeo_refl f⟩

/-- The classes of the mapping cylinders of two automorphisms compose in the order in which they
are written: the first below, the second above. -/
theorem ofDiffeo_comp_ofDiffeo {X Y : CobBicat m} {f : X ⟶ Y}
    (p q : CollarDiffeo (M := X.as) (N := Y.as) f f) (η θ : f ⟶ f) (hη : η = Class.ofDiffeo p)
    (hθ : θ = Class.ofDiffeo q) : η ≫ θ = Class.ofDiffeo (p.trans q) := by
  subst hη hθ
  exact Class.vcomp_ofDiffeo p q

/-- The order matters: for two automorphisms of three spheres, the 2-morphism of the first followed
by the second is the composite of their 2-morphisms in this order, and not in the other. -/
theorem exists_mapCyl_trans_ne (m : ℕ) :
    ∃ (X Y : CobBicat m) (f : X ⟶ Y) (p q : CollarDiffeo (M := X.as) (N := Y.as) f f),
      (mapCyl (p.trans q)).hom = (mapCyl p).hom ≫ (mapCyl q).hom ∧
        (mapCyl (p.trans q)).hom ≠ (mapCyl q).hom ≫ (mapCyl p).hom := by
  obtain ⟨M, N, S, p, q, h⟩ := exists_ofDiffeo_trans_ne m
  exact ⟨obj M, obj N, S, p, q, (Class.vcomp_ofDiffeo p q).symm, fun e =>
    h (e.trans (Class.vcomp_ofDiffeo q p))⟩

/-- **Pseudo-isotopy.**  Two isomorphisms `p` and `q` from `f` onto `g` give the same 2-morphism
exactly when they are pseudo-isotopic relative to the boundary: some orientation-preserving
diffeomorphism of `[0, 1] × f` onto `[0, 1] × g` is `q` near the time `0`, is `p` near the time
`1`, and near the boundary of `f` keeps the time and carries the collars of `f` to those of `g`. -/
theorem mapCyl_hom_eq_iff_pseudoIsotopic {X Y : CobBicat m} {f g : X ⟶ Y}
    (p q : CollarDiffeo (M := X.as) (N := Y.as) f g) :
    (mapCyl p).hom = (mapCyl q).hom ↔
      ∃ F : (Set.Icc (0 : ℝ) 1 × BordismB.carrier f) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)),
          (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ (Set.Icc (0 : ℝ) 1 × BordismB.carrier g),
        ((Manifold.Orientation.icc 0 1).prod (BordismB.orientation f)).Preserves
          ((Manifold.Orientation.icc 0 1).prod (BordismB.orientation g)) F ∧
        ∃ ε : ℝ, 0 < ε ∧
          (∀ t w, t.1 0 < ε → F (cylinderInCollar _ (t, w)) = cylinderInCollar _ (t, q w)) ∧
          (∀ t w, t.1 0 < ε → F (cylinderOutCollar _ (t, w)) = cylinderOutCollar _ (t, p w)) ∧
          (∀ (t : EuclideanHalfSpace 1) u x, t.1 0 < ε →
            F (u, BordismB.inCollar f (t, x)) = (u, BordismB.inCollar g (t, x))) ∧
          ∀ (t : EuclideanHalfSpace 1) u y, t.1 0 < ε →
            F (u, BordismB.outCollar f (t, y)) = (u, BordismB.outCollar g (t, y)) := by
  refine Class.mk_eq_mk_iff.trans ⟨?_, ?_⟩
  · rintro ⟨ψ, hψ, ε, hε, hs, ht, hi, ho⟩
    obtain ⟨ε₁, hε₁, hi'⟩ := q.inCollar
    obtain ⟨ε₂, hε₂, ho'⟩ := q.outCollar
    have hP := Manifold.Orientation.Preserves.prodMap
      (Manifold.Orientation.preserves_diffeomorph_refl (Manifold.Orientation.icc 0 1)) q.preserves
      ((Diffeomorph.refl (𝓡∂ 1) (Set.Icc (0 : ℝ) 1) ∞).mdifferentiable (by simp))
      (q.toDiffeomorph.mdifferentiable (by simp))
    refine ⟨ψ.trans ((Diffeomorph.refl (𝓡∂ 1) (Set.Icc (0 : ℝ) 1) ∞).prodCongr q.toDiffeomorph),
      Manifold.Orientation.Preserves.diffeomorph_trans hψ hP,
      min ε (min ε₁ ε₂), lt_min hε (lt_min hε₁ hε₂), fun t w ht' => ?_, fun t w ht' => ?_,
      fun t u x ht' => ?_, fun t u y ht' => ?_⟩ <;>
    simp only [lt_min_iff] at ht'
    · exact congrArg (Prod.map id q.toDiffeomorph) (hs (t, w) ht'.1)
    · have h := congrArg (Prod.map id q.toDiffeomorph) (ht (t, p w) ht'.1)
      exact (congrArg (fun z => Prod.map id q.toDiffeomorph (ψ (cylinderOutCollar _ (t, z))))
        (p.toDiffeomorph.symm_apply_apply w)).symm.trans (h.trans (Prod.ext rfl
          (q.toDiffeomorph.apply_symm_apply (p w))))
    · exact (congrArg (Prod.map id q.toDiffeomorph)
        (hi (t, (cylinderDiffeomorph X.as).symm (u, x)) ht'.1)).trans
          (Prod.ext rfl (hi' (t, x) ht'.2.1))
    · exact (congrArg (Prod.map id q.toDiffeomorph)
        (ho (t, (cylinderDiffeomorph Y.as).symm (u, y)) ht'.1)).trans
          (Prod.ext rfl (ho' (t, y) ht'.2.2))
  · rintro ⟨F, hF, ε, hε, hs, ht, hi, ho⟩
    obtain ⟨ε₁, hε₁, hi'⟩ := q.symm.inCollar
    obtain ⟨ε₂, hε₂, ho'⟩ := q.symm.outCollar
    have hP := Manifold.Orientation.Preserves.prodMap
      (Manifold.Orientation.preserves_diffeomorph_refl (Manifold.Orientation.icc 0 1))
      q.symm.preserves
      ((Diffeomorph.refl (𝓡∂ 1) (Set.Icc (0 : ℝ) 1) ∞).mdifferentiable (by simp))
      (q.symm.toDiffeomorph.mdifferentiable (by simp))
    refine ⟨F.trans
        ((Diffeomorph.refl (𝓡∂ 1) (Set.Icc (0 : ℝ) 1) ∞).prodCongr q.symm.toDiffeomorph),
      Manifold.Orientation.Preserves.diffeomorph_trans hF hP,
      min ε (min ε₁ ε₂), lt_min hε (lt_min hε₁ hε₂), ?_, ?_, ?_, ?_⟩
    all_goals rintro ⟨t, w⟩ ht'
    all_goals simp only [lt_min_iff] at ht'
    · exact (congrArg (Prod.map id q.toDiffeomorph.symm) (hs t w ht'.1)).trans
        (Prod.ext rfl (q.toDiffeomorph.symm_apply_apply w))
    · refine (congrArg (Prod.map id q.toDiffeomorph.symm)
        (ht t (p.toDiffeomorph.symm w) ht'.1)).trans ?_
      exact Prod.ext rfl (congrArg q.toDiffeomorph.symm (p.toDiffeomorph.apply_symm_apply w))
    · exact (congrArg (Prod.map id q.toDiffeomorph.symm)
        (hi t (cylinderDiffeomorph X.as w).1 (cylinderDiffeomorph X.as w).2 ht'.1)).trans
          (Prod.ext rfl (hi' (t, (cylinderDiffeomorph X.as w).2) ht'.2.1))
    · exact (congrArg (Prod.map id q.toDiffeomorph.symm)
        (ho t (cylinderDiffeomorph Y.as w).1 (cylinderDiffeomorph Y.as w).2 ht'.1)).trans
          (Prod.ext rfl (ho' (t, (cylinderDiffeomorph Y.as w).2) ht'.2.2))

/-- The twist of the cylinder over the circle gives a 2-morphism of the identity of the circle
other than that of the identity: isomorphisms between the same bordisms are told apart. -/
theorem exists_mapCyl_cylinder_ne :
    ∃ p : CollarDiffeo (BordismB.cylinder circle) (BordismB.cylinder circle),
      (mapCyl (X := obj circle) (Y := obj circle) p).hom ≠
        (mapCyl (X := obj circle) (Y := obj circle)
          (CollarDiffeo.refl (BordismB.cylinder circle))).hom := by
  obtain ⟨p, hp⟩ := exists_collarDiffeo_circle_ne_id.1
  exact ⟨p, fun h => hp (h.trans (Class.ofDiffeo_refl _))⟩

/-! ### The endomorphisms of the empty object -/

/-- Every closed oriented manifold of dimension `m + 1` is a 1-endomorphism of the empty object,
with its own points and orientation. -/
theorem exists_end_empty_of_closed (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]
    [BoundarylessManifold (𝓡∂ (m + 1)) X] (o : Manifold.Orientation (𝓡∂ (m + 1)) X) :
    ∃ (f : obj (ClosedOrientedManifold.empty m) ⟶ obj (ClosedOrientedManifold.empty m))
      (e : X ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ BordismB.carrier f),
      o.Preserves (BordismB.orientation f) e :=
  haveI : IsEmpty (ClosedOrientedManifold.empty m).carrier := inferInstanceAs (IsEmpty Empty)
  ⟨BordismB.ofClosed X o, Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id _⟩

/-- A 1-endomorphism of the empty object has empty boundary: it is a closed manifold. -/
theorem boundary_end_empty
    (f : obj (ClosedOrientedManifold.empty m) ⟶ obj (ClosedOrientedManifold.empty m)) :
    (𝓡∂ (m + 1)).boundary (BordismB.carrier f) = ∅ := by
  have hE : IsEmpty (ClosedOrientedManifold.empty m).carrier := inferInstanceAs (IsEmpty Empty)
  rw [BordismB.boundary_eq f]
  refine Set.eq_empty_of_forall_notMem ?_
  rintro _ (⟨p, -⟩ | ⟨p, -⟩) <;> exact hE.elim p.2

/-- Between two endomorphisms `f` and `g` of the empty object a 2-morphism is a bordism from the
closed manifold `f` to the closed manifold `g`: its boundary is the two of them. -/
theorem boundary_hom₂_empty
    {f g : obj (ClosedOrientedManifold.empty m) ⟶ obj (ClosedOrientedManifold.empty m)}
    (W : TwoBordism (M := ClosedOrientedManifold.empty m) (N := ClosedOrientedManifold.empty m)
      f g) :
    ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W.carrier =
      W.sourceCollar '' {p | p.1.1 0 = 0} ∪ W.targetCollar '' {p | p.1.1 0 = 0} := by
  have hE : IsEmpty (ClosedOrientedManifold.empty m).carrier := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty (BordismB.cylinder (ClosedOrientedManifold.empty m)).carrier :=
    isEmpty_cylinder_carrier _
  rw [W.boundary_eq, Set.union_eq_left]
  rintro _ (⟨p, -⟩ | ⟨p, -⟩) <;> exact isEmptyElim p.2

/-- Two of them give the same 2-morphism exactly when an orientation-preserving diffeomorphism
fixes their two ends: the endomorphisms of the empty object and their 2-morphisms are the objects
and the morphisms of the bordism category of dimensions `m + 1` and `m + 2`. -/
theorem mk₂_eq_iff_empty
    {f g : obj (ClosedOrientedManifold.empty m) ⟶ obj (ClosedOrientedManifold.empty m)}
    (W W' : TwoBordism (M := ClosedOrientedManifold.empty m)
      (N := ClosedOrientedManifold.empty m) f g) :
    mk₂ W = mk₂ W' ↔
      ∃ ψ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier,
        W.orientation.Preserves W'.orientation ψ ∧ ∃ ε : ℝ, 0 < ε ∧
          (∀ p, p.1.1 0 < ε → ψ (W.sourceCollar p) = W'.sourceCollar p) ∧
          ∀ p, p.1.1 0 < ε → ψ (W.targetCollar p) = W'.targetCollar p := by
  have hE : IsEmpty (ClosedOrientedManifold.empty m).carrier := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty (BordismB.cylinder (ClosedOrientedManifold.empty m)).carrier :=
    isEmpty_cylinder_carrier _
  refine Class.mk_eq_mk_iff.trans ⟨?_, ?_⟩
  · rintro ⟨ψ, hψ, ε, hε, hs, ht, -, -⟩
    exact ⟨ψ, hψ, ε, hε, hs, ht⟩
  · rintro ⟨ψ, hψ, ε, hε, hs, ht⟩
    exact ⟨ψ, hψ, ε, hε, hs, ht, fun p => isEmptyElim p.2, fun p => isEmptyElim p.2⟩

/-- The functor from the bordism category to the endomorphisms of the empty object: a closed
manifold goes to itself, as a bordism without boundary, and the class of a bordism to the class of
its copy between these. -/
noncomputable def toEnd (A : ClosedOrientedManifold m) [IsEmpty A.carrier] :
    ClosedOrientedManifold (m + 1) ⥤ (obj A ⟶ obj A) where
  obj M := closedEnd A M
  map {M N} := Quotient.lift (s := BordismB.setoid M N) (fun W => Class.mk (closedBordism A W))
    fun W W' h => Class.mk_eq_mk_iff.2
      (((isCopy_closedBordism W).equiv_iff (isCopy_closedBordism W')).1 h)
  map_id M := Class.mk_eq_mk_iff.2 (((isCopy_closedBordism _).equiv_iff
    (isCopy_cylinder (preserves_closedEndDiffeomorph M))).1 (BordismB.Equiv.refl _))
  map_comp a b := by
    obtain ⟨W₁, rfl⟩ := Hom.exists_rep a
    obtain ⟨W₂, rfl⟩ := Hom.exists_rep b
    obtain ⟨k₁, k₂, H⟩ := (isCopy_closedBordism (A := A) W₁).exists_isVerticalGluing
      (isCopy_closedBordism W₂) (isCopy_closedBordism (glue W₁ W₂)) (isGluing_glue W₁ W₂)
    exact (congrArg (Quotient.lift _ _) (Hom.mk_comp_mk W₁ W₂)).trans
      (mk_comp_mk_eq_of_isVerticalGluing H).symm

/-- **The bordism category is the category of endomorphisms of the empty object.**  An equivalence
takes a closed oriented manifold to itself, as a bordism without boundary, and the class of a
bordism to the class of a copy of it, with the same orientation and the same collars. -/
theorem exists_isEquivalence_end_empty (m : ℕ) :
    ∃ (F : ClosedOrientedManifold (m + 1) ⥤
        (obj (ClosedOrientedManifold.empty m) ⟶ obj (ClosedOrientedManifold.empty m)))
      (e : ∀ M : ClosedOrientedManifold (m + 1),
        M.carrier ≃ₘ^∞⟮𝓡 (m + 1), 𝓡∂ (m + 1)⟯ BordismB.carrier (F.obj M)),
      F.IsEquivalence ∧
        (∀ M : ClosedOrientedManifold (m + 1),
          M.orientation.Preserves (BordismB.orientation (F.obj M)) (e M)) ∧
        ∀ {M N : ClosedOrientedManifold (m + 1)} (W : BordismB M N),
          ∃ (V : TwoBordism (F.obj M) (F.obj N))
            (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1 + 1), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ V.carrier),
            F.map (Hom.mk W) = mk₂ V ∧ W.orientation.Preserves V.orientation ψ ∧
              (∀ t x, ψ (W.inCollar (t, x)) = V.sourceCollar (t, e M x)) ∧
              ∀ t y, ψ (W.outCollar (t, y)) = V.targetCollar (t, e N y) := by
  have : IsEmpty (ClosedOrientedManifold.empty m).carrier := inferInstanceAs (IsEmpty Empty)
  refine ⟨toEnd (ClosedOrientedManifold.empty m), closedEndDiffeomorph _, ⟨⟨fun {M N a b} h => ?_⟩,
    ⟨fun {M N} η => ?_⟩, ⟨fun f => ?_⟩⟩, preserves_closedEndDiffeomorph, fun W => ?_⟩
  · obtain ⟨W, rfl⟩ := Hom.exists_rep a
    obtain ⟨W', rfl⟩ := Hom.exists_rep b
    exact Hom.mk_eq_mk (((isCopy_closedBordism W).equiv_iff (isCopy_closedBordism W')).2
      (Class.mk_eq_mk_iff.1 h))
  · obtain ⟨V, rfl⟩ := Class.exists_rep η
    obtain ⟨W, h⟩ := exists_bordism V (preserves_closedEndDiffeomorph M)
      (preserves_closedEndDiffeomorph N)
    exact ⟨Hom.mk W, Class.mk_eq_mk_iff.2
      (((isCopy_closedBordism W).equiv_iff h).1 (BordismB.Equiv.refl W))⟩
  · obtain ⟨M, ⟨p⟩⟩ := exists_collarDiffeo_closedEnd (A := ClosedOrientedManifold.empty m) f
    exact ⟨M, ⟨mapCyl p⟩⟩
  · obtain ⟨ψ, hψ, hi, ho⟩ := isCopy_closedBordism (A := ClosedOrientedManifold.empty m) W
    exact ⟨_, ψ, rfl, hψ, fun t x => hi (t, x), fun t y => ho (t, y)⟩

/-! ### Failures -/

/-- Some 2-morphism from a 1-morphism to itself is not the identity: over two copies of a
sphere, the class of the mapping cylinder of their exchange. -/
theorem exists_hom₂_ne_id (m : ℕ) : ∃ (X : CobBicat m) (f : X ⟶ X) (η : f ⟶ f), η ≠ 𝟙 f := by
  have : IsEmpty (ClosedOrientedManifold.empty m).carrier := inferInstanceAs (IsEmpty Empty)
  exact ⟨_, (sphere m).sum (sphere m), Class.mk (swapCylinder (sphere m)), fun h =>
    not_equiv_cylinder_swapCylinder _ (Class.mk_eq_mk_iff.1 h.symm)⟩

/-- The exchange of two spheres is an isomorphism of their disjoint union with itself whose
2-morphism is not the identity. -/
theorem exists_mapCyl_ne_id (m : ℕ) : ∃ (X : CobBicat m) (f : X ⟶ X)
    (p : CollarDiffeo (M := X.as) (N := X.as) f f), (mapCyl p).hom ≠ 𝟙 f := by
  have : IsEmpty (ClosedOrientedManifold.empty m).carrier := inferInstanceAs (IsEmpty Empty)
  exact ⟨_, (sphere m).sum (sphere m), ⟨Diffeomorph.sumComm (𝓡∂ (m + 1)) (sphere m).carrier ∞
      (sphere m).carrier, Manifold.Orientation.preserves_sumSwap _ _,
      ⟨1, one_pos, fun q _ => by rcases q.2 with x | x <;> exact isEmptyElim x⟩,
      ⟨1, one_pos, fun q _ => by rcases q.2 with x | x <;> exact isEmptyElim x⟩⟩,
    fun h => not_equiv_cylinder_swapCylinder (sphere m) (Class.mk_eq_mk_iff.1 h.symm)⟩

/-- A 2-morphism with a point from the identity of the empty object to itself has no inverse. -/
theorem not_isIso_mk_of_nonempty
    (W : TwoBordism (cylinder (ClosedOrientedManifold.empty m))
      (cylinder (ClosedOrientedManifold.empty m))) [Nonempty W.carrier] :
    ¬ IsIso (mk₂ (X := obj (ClosedOrientedManifold.empty m))
      (Y := obj (ClosedOrientedManifold.empty m)) W) := by
  intro hiso
  have : IsEmpty (ClosedOrientedManifold.empty m).carrier := inferInstanceAs (IsEmpty Empty)
  obtain ⟨θ, hθ, -⟩ := hiso.out
  obtain ⟨W₁, W₂, V, j₁, j₂, h₁, -, h₃, -⟩ := Class.isVComp_vcomp (Class.mk W) θ
  obtain ⟨ψ, -⟩ := Class.mk_eq_mk_iff.1 h₁
  obtain ⟨χ, -⟩ := Class.mk_eq_mk_iff.1 (h₃.trans hθ)
  obtain ⟨w⟩ := ‹Nonempty W.carrier›
  exact isEmptyElim (cylinderDiffeomorph (ClosedOrientedManifold.empty m)
    (χ (j₁ (ψ.symm w))).2).2

/-- Some 2-morphism has no inverse: the cylinder over the identity of the empty object with a
closed manifold beside it. -/
theorem exists_not_isIso (m : ℕ) : ∃ (X : CobBicat m) (f : X ⟶ X) (η : f ⟶ f), ¬ IsIso η :=
  haveI : Nonempty ((TwoBordism.cylinder (cylinder (ClosedOrientedManifold.empty m))).addClosed
      (Manifold.CircleTimesSphere m) (Manifold.CircleTimesSphere.orientation m)).carrier :=
    ⟨Sum.inr (Classical.arbitrary (Manifold.CircleTimesSphere m))⟩
  ⟨_, _, _, not_isIso_mk_of_nonempty ((TwoBordism.cylinder
    (cylinder (ClosedOrientedManifold.empty m))).addClosed (Manifold.CircleTimesSphere m)
      (Manifold.CircleTimesSphere.orientation m))⟩

/-- A 1-morphism with a point is not isomorphic to one without points: the segment over a point
would join, in a vertical gluing along a bordism without points, two disjoint closed pieces. -/
theorem isEmpty_iso_of_isEmpty {X Y : CobBicat m} (f g : X ⟶ Y) [Nonempty (BordismB.carrier f)]
    [IsEmpty (BordismB.carrier g)] : IsEmpty (f ≅ g) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨W₁, W₂, V, j₁, j₂, -, -, h₃, hV⟩ := Class.isVComp_vcomp (S := f) (T := g) (U := f)
    e.hom e.inv
  have hid : Class.mk V = Class.mk (TwoBordism.cylinder f) := h₃.trans e.hom_inv_id
  obtain ⟨ψ, -, δ, hδ, hs, ht, -, -⟩ := Class.mk_eq_mk_iff.1 hid
  obtain ⟨⟨⟨hc₁, hc₂⟩, -, ⟨hr, he⟩, -⟩, ⟨ε₁, hε₁, hsrc⟩, ⟨ε₂, hε₂, htgt⟩, -⟩ := hV
  obtain ⟨p⟩ := ‹Nonempty (BordismB.carrier f)›
  let z : EuclideanHalfSpace 1 := Manifold.halfLineMk 0
  have hz : z.1 0 = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
  let γ : Set.Icc (0 : ℝ) 1 → V.carrier := fun u => ψ.symm (u, p)
  have hγ : Continuous γ :=
    ψ.symm.continuous.comp (Continuous.prodMk continuous_id continuous_const)
  let A : Set (Set.Icc (0 : ℝ) 1) := γ ⁻¹' Set.range j₁
  have hA : IsClopen A := by
    refine ⟨(isCompact_range hc₁).isClosed.preimage hγ, ?_⟩
    have hcompl : Set.range j₁ = (Set.range j₂)ᶜ := by
      ext x
      constructor
      · rintro ⟨a, rfl⟩ ⟨b, hb⟩
        obtain ⟨q, -, -⟩ := (he a b).1 hb.symm
        exact isEmptyElim (α := BordismB.carrier g) q
      · intro hx
        have hx' : x ∈ Set.range j₁ ∪ Set.range j₂ := hr ▸ Set.mem_univ x
        exact hx'.resolve_right hx
    change IsOpen (γ ⁻¹' Set.range j₁)
    rw [hcompl]
    exact ((isCompact_range hc₂).isClosed.isOpen_compl).preimage hγ
  have h0 : (cylinderInCollar (BordismB.carrier f) (z, p)).1 ∈ A := by
    refine ⟨W₁.sourceCollar (z, p), ?_⟩
    rw [hsrc (z, p) (by rw [hz]; exact hε₁)]
    refine (ψ.symm_apply_apply _).symm.trans (congrArg ψ.symm ?_)
    exact hs (z, p) (by rw [hz]; exact hδ)
  have h1 : (cylinderOutCollar (BordismB.carrier f) (z, p)).1 ∉ A := by
    rintro ⟨a, ha⟩
    have hb : j₂ (W₂.targetCollar (z, p)) =
        γ (cylinderOutCollar (BordismB.carrier f) (z, p)).1 := by
      rw [htgt (z, p) (by rw [hz]; exact hε₂)]
      refine (ψ.symm_apply_apply _).symm.trans (congrArg ψ.symm ?_)
      exact ht (z, p) (by rw [hz]; exact hδ)
    obtain ⟨q, -, -⟩ := (he a _).1 (ha.trans hb.symm)
    exact isEmptyElim (α := BordismB.carrier g) q
  rcases isClopen_iff.1 hA with h | h
  · rw [h] at h0
    exact h0
  · rw [h] at h1
    exact h1 (Set.mem_univ _)

/-- Some 1-morphism has no inverse: a sphere followed by any endomorphism of the empty object
has a point. -/
theorem exists_not_invertible (m : ℕ) :
    ∃ (X : CobBicat m) (f : X ⟶ X), ∀ g : X ⟶ X, IsEmpty (f ≫ g ≅ 𝟙 X) := by
  refine ⟨ClosedOrientedManifold.empty m, sphere m, fun g => ?_⟩
  obtain ⟨x⟩ : Nonempty (sphere m).carrier := inferInstance
  have hE : IsEmpty (ClosedOrientedManifold.empty m).carrier := inferInstanceAs (IsEmpty Empty)
  have : Nonempty (BordismB.carrier (glue (sphere m) g)) := ⟨glueL _ _ x⟩
  have : IsEmpty (BordismB.carrier (cylinder (ClosedOrientedManifold.empty m))) :=
    ⟨fun w => hE.false (cylinderDiffeomorph _ w).2⟩
  exact isEmpty_iso_of_isEmpty _ _

/-- Whiskering with an identity on the left keeps what is not invertible. -/
theorem exists_not_isIso_whiskerLeft (m : ℕ) :
    ∃ (X : CobBicat m) (f : X ⟶ X) (η : f ⟶ f), ¬ IsIso (𝟙 X ◁ η) := by
  obtain ⟨X, f, η, hη⟩ := exists_not_isIso m
  refine ⟨X, f, η, fun h => hη ?_⟩
  have e : η = (λ_ f).inv ≫ (𝟙 X ◁ η) ≫ (λ_ f).hom := by
    rw [id_whiskerLeft]
    simp
  rw [e]
  infer_instance

/-- Whiskering with an identity on the right keeps it as well. -/
theorem exists_not_isIso_whiskerRight (m : ℕ) :
    ∃ (X : CobBicat m) (f : X ⟶ X) (η : f ⟶ f), ¬ IsIso (η ▷ 𝟙 X) := by
  obtain ⟨X, f, η, hη⟩ := exists_not_isIso m
  refine ⟨X, f, η, fun h => hη ?_⟩
  have e : η = (ρ_ f).inv ≫ (η ▷ 𝟙 X) ≫ (ρ_ f).hom := by
    rw [whiskerRight_id]
    simp
  rw [e]
  infer_instance

/-! ### The constraints -/

/-- The associator is the class of the mapping cylinder of every isomorphism between the two
bracketings which carries each point of `f`, of `g` and of `h` to the same point. -/
theorem associator_eq {W X Y Z : CobBicat m} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z)
    (a : CollarDiffeo (M := W.as) (N := Z.as) ((f ≫ g) ≫ h) (f ≫ g ≫ h))
    (h₁ : ∀ w, a (glueL (f ≫ g) h (glueL f g w)) = glueL f (g ≫ h) w)
    (h₂ : ∀ w, a (glueL (f ≫ g) h (glueR f g w)) = glueR f (g ≫ h) (glueL g h w))
    (h₃ : ∀ w, a (glueR (f ≫ g) h w) = glueR f (g ≫ h) (glueR g h w)) :
    α_ f g h = mapCyl a := by
  have e : a = assocDiffeo (M := W.as) (N := X.as) (P := Y.as) (Q := Z.as) f g h := by
    refine (isGluing_glueL_glueR (glue f g) h).collarDiffeo_ext (fun u => ?_) fun w => ?_
    · rcases glue_cases f g u with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact (h₁ w).trans (assocDiffeo_left f g h w).symm
      · exact (h₂ w).trans (assocDiffeo_middle f g h w).symm
    · exact (h₃ w).trans (assocDiffeo_right f g h w).symm
  subst e
  rfl

/-- Some isomorphism respects the three pieces, so the previous test is not empty. -/
theorem exists_associator_eq {W X Y Z : CobBicat m} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    ∃ a : CollarDiffeo (M := W.as) (N := Z.as) ((f ≫ g) ≫ h) (f ≫ g ≫ h),
      (∀ w, a (glueL (f ≫ g) h (glueL f g w)) = glueL f (g ≫ h) w) ∧
      (∀ w, a (glueL (f ≫ g) h (glueR f g w)) = glueR f (g ≫ h) (glueL g h w)) ∧
      ∀ w, a (glueR (f ≫ g) h w) = glueR f (g ≫ h) (glueR g h w) :=
  ⟨assocDiffeo (M := W.as) (N := X.as) (P := Y.as) (Q := Z.as) f g h, assocDiffeo_left f g h,
    assocDiffeo_middle f g h, assocDiffeo_right f g h⟩

/-- The left unitor is the class of the mapping cylinder of every isomorphism which moves the
lines of the incoming collar within themselves, fixes the rest of the bordism and carries each
segment of the cylinder into the collar line over its point. -/
theorem leftUnitor_eq {X Y : CobBicat m} (f : X ⟶ Y)
    (p : CollarDiffeo (M := X.as) (N := Y.as) (𝟙 X ≫ f) f)
    (σ : EuclideanHalfSpace 1 → EuclideanHalfSpace 1)
    (β : Set.Icc (0 : ℝ) 1 → EuclideanHalfSpace 1) (T : ℝ)
    (h₁ : ∀ c, p (glueL (cylinder X.as) f c) =
      BordismB.inCollar f (β (cylinderDiffeomorph X.as c).1, (cylinderDiffeomorph X.as c).2))
    (h₂ : ∀ t x, p (glueR (cylinder X.as) f (BordismB.inCollar f (t, x))) =
      BordismB.inCollar f (σ t, x))
    (h₃ : ∀ w, w ∉ BordismB.inCollar f '' {q | q.1.1 0 < T} →
      p (glueR (cylinder X.as) f w) = w) :
    λ_ f = mapCyl p := by
  obtain ⟨σ', β', h₁', h₂', h₃'⟩ := exists_leftUnitDiffeo_form (M := X.as) (N := Y.as) f one_pos
  exact Iso.ext (Class.ofDiffeo_eq_of_squeezeIn
    (isGluing_glueL_glueR (BordismB.cylinder X.as) f).range_union
    (cylinderDiffeomorph X.as).surjective _ _ h₁ h₂ h₃ h₁' h₂' h₃')

/-- The right unitor is the class of the mapping cylinder of every isomorphism which does the
same at the outgoing end. -/
theorem rightUnitor_eq {X Y : CobBicat m} (f : X ⟶ Y)
    (p : CollarDiffeo (M := X.as) (N := Y.as) (f ≫ 𝟙 Y) f)
    (σ : EuclideanHalfSpace 1 → EuclideanHalfSpace 1)
    (β : Set.Icc (0 : ℝ) 1 → EuclideanHalfSpace 1) (T : ℝ)
    (h₁ : ∀ c, p (glueR f (cylinder Y.as) c) =
      BordismB.outCollar f (β (cylinderDiffeomorph Y.as c).1, (cylinderDiffeomorph Y.as c).2))
    (h₂ : ∀ t y, p (glueL f (cylinder Y.as) (BordismB.outCollar f (t, y))) =
      BordismB.outCollar f (σ t, y))
    (h₃ : ∀ w, w ∉ BordismB.outCollar f '' {q | q.1.1 0 < T} →
      p (glueL f (cylinder Y.as) w) = w) :
    ρ_ f = mapCyl p := by
  obtain ⟨σ', β', h₁', h₂', h₃'⟩ := exists_rightUnitDiffeo_form (M := X.as) (N := Y.as) f one_pos
  exact Iso.ext (Class.ofDiffeo_eq_of_squeezeOut
    (isGluing_glueL_glueR f (BordismB.cylinder Y.as)).range_union
    (cylinderDiffeomorph Y.as).surjective _ _ h₁ h₂ h₃ h₁' h₂' h₃')

/-- Over an empty object the left unitor is the class of the mapping cylinder of the inverse of
the inclusion of the bordism into the composite, and of no other choice. -/
theorem leftUnitor_of_isEmpty {M N : ClosedOrientedManifold m} [IsEmpty M.carrier]
    (f : obj M ⟶ obj N) (p : CollarDiffeo (M := M) (N := N) (𝟙 (obj M) ≫ f) f)
    (hp : ∀ w, p (glueR (cylinder M) f w) = w) : λ_ f = mapCyl p :=
  leftUnitor_eq f p id (fun _ => Manifold.halfLineMk 0) 0
    (fun c => isEmptyElim (cylinderDiffeomorph M c).2) (fun _ x => isEmptyElim x) fun w _ => hp w

/-- Whatever the width, the pushing gives the same unitors. -/
theorem unitor_width {X Y : CobBicat m} (f : X ⟶ Y) {δ : ℝ} (hδ : 0 < δ) :
    λ_ f = mapCyl (leftUnitDiffeo (M := X.as) (N := Y.as) f δ hδ) ∧
      ρ_ f = mapCyl (rightUnitDiffeo (M := X.as) (N := Y.as) f δ hδ) :=
  ⟨Iso.ext (Class.ofDiffeo_leftUnitDiffeo f one_pos hδ),
    Iso.ext (Class.ofDiffeo_rightUnitDiffeo f one_pos hδ)⟩

/-! ### Dimension two -/

/-- In dimension two the identity 2-morphism of the identity of the point is the class of a
square. -/
theorem exists_homeomorph_id_id_point :
    ∃ V : TwoBordism (cylinder point) (cylinder point),
      mk₂ (X := obj point) (Y := obj point) V = 𝟙 (𝟙 (obj point)) ∧
        Nonempty (V.carrier ≃ₜ Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :=
  haveI : Unique point.carrier := inferInstanceAs (Unique (EuclideanSpace ℝ (Fin 0)))
  ⟨TwoBordism.cylinder _, rfl, ⟨(Homeomorph.refl _).prodCongr
    ((cylinderDiffeomorph point).toHomeomorph.trans (Homeomorph.prodUnique _ _))⟩⟩

end Oriented.CobBicat.Sanity
