/-
Tests of the category of labelled marked surfaces.
-/
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Core
import Canon.Bordism.LabeledMarkedSurface
import Canon.Lemmas.Bordism.MarkedSphere
import Canon.Lemmas.Bordism.MarkedTorusComp
import Mathlib.CategoryTheory.Iso

/-!
# Tests of the category of labelled marked surfaces

* The values of the definition: composites and identities are those of the morphisms of marked
  surfaces, a morphism is determined by its isotopy class and its integer, every integer occurs,
  and a morphism `(φ, s)` of marked surfaces is a morphism of labelled marked surfaces exactly
  when the one diffeomorphism `φ` carries each marked point to a marked point with the same
  label.
* Properties: the labels which occur are the same on the two sides of a morphism; every
  morphism is an isomorphism, with inverse `(f⁻¹, -s)`; the morphisms `(id, s)` form a central
  copy of the integers among the automorphisms of each object.
* The torus with two marked points: the translation which exchanges them is a morphism exactly
  between labellings which it exchanges, it is not the identity, and there is no morphism between
  a labelling with one label and a labelling with two.
* Wall's correction: on labelled tori with the Lagrangian subgroups of the two winding classes
  and of their sum, the integers of a composite do not add up.
* The sphere with two marked points, the example of the source: the twist about the polar axis
  is a morphism of it for every labelling, the half turn which exchanges the poles exchanges the
  labels, and on the sphere the integers add up.
* Label sets: the labelled sphere with the labels `λ` and `λ̂` of a label set, and of a label
  set with two elements.
-/

noncomputable section

namespace BordismB.LabeledMarkedSurfaceSanity

open CategoryTheory AlgebraicTopology MarkedSurface

open scoped Manifold ContDiff

universe u

variable {Λ : Type u} {X Y Z : Labeled Λ}

section Values

/-- **Composition is inherited from the marked surfaces**: the composite `f ≫ g` of the category
is the composite `g f` of the morphisms of marked surfaces. -/
theorem comp_toMorphism (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toMorphism = g.toMorphism.comp f.toMorphism :=
  rfl

/-- **The identity is `(id, 0)`**: its isotopy class is the class of the identity map and its
integer is zero. -/
theorem id_toMorphism (X : Labeled Λ) :
    (𝟙 X : X ⟶ X).toMorphism.isotopyClass =
        Quot.mk _ ⟨Diffeomorph.refl (𝓡 2) X.toMarkedSurface.surface.carrier ∞,
          Morphism.isMarkedDiffeo_refl X.toMarkedSurface⟩ ∧
      (𝟙 X : X ⟶ X).toMorphism.weight = 0 :=
  ⟨rfl, rfl⟩

/-- **A morphism is determined by its isotopy class and its integer.** -/
theorem hom_eq_iff (f g : X ⟶ Y) :
    f = g ↔ f.toMorphism.isotopyClass = g.toMorphism.isotopyClass ∧
      f.toMorphism.weight = g.toMorphism.weight :=
  ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun h => Labeled.Hom.ext (Morphism.ext h.1 h.2)⟩

/-- **Compatibility with the labels is read off one diffeomorphism.**  The morphism `(φ, s)` of
marked surfaces given by a diffeomorphism `φ` of marked surfaces and an integer `s` is a morphism
of labelled marked surfaces exactly when `λ₂ (φ p) = λ₁ p` for every marked point `p`. -/
theorem exists_hom_mk_iff (φ : Morphism.MarkedDiffeo X.toMarkedSurface Y.toMarkedSurface)
    (s : ℤ) :
    (∃ f : X ⟶ Y, f.toMorphism = ⟨Quot.mk _ φ, s⟩) ↔
      ∀ p : X.toMarkedSurface.points,
        Y.label ⟨φ.1 p, (φ.2.apply_mem_points_iff p).2 p.2⟩ = X.label p := by
  constructor
  · rintro ⟨f, hf⟩ p
    exact f.preservesLabels φ (by rw [hf]) p
  · intro h
    exact ⟨⟨⟨Quot.mk _ φ, s⟩, Morphism.preservesLabels_of_mk φ rfl h⟩, rfl⟩

/-- **Every integer occurs**: a labelled marked surface has the morphisms `(id, s)` to itself,
one for each integer `s`. -/
theorem exists_hom_weight (X : Labeled Λ) (s : ℤ) :
    ∃ f : X ⟶ X, f.toMorphism.isotopyClass = (𝟙 X : X ⟶ X).toMorphism.isotopyClass ∧
      f.toMorphism.weight = s :=
  ⟨⟨⟨_, s⟩, Morphism.preservesLabels_of_mk
    ⟨Diffeomorph.refl (𝓡 2) X.toMarkedSurface.surface.carrier ∞,
      Morphism.isMarkedDiffeo_refl X.toMarkedSurface⟩ rfl fun _ => rfl⟩, rfl, rfl⟩

end Values

section Properties

/-- **The labels which occur are invariants**: if there is a morphism from `(Σ₁, λ₁)` to
`(Σ₂, λ₂)`, the labellings `λ₁` and `λ₂` take the same values. -/
theorem range_label_eq (f : X ⟶ Y) : Set.range Y.label = Set.range X.label := by
  obtain ⟨⟨c, s⟩, hf⟩ := f
  induction c using Quot.ind with | mk φ => ?_
  ext a
  constructor
  · rintro ⟨q, rfl⟩
    have hq : (q : Y.toMarkedSurface.surface.carrier) ∈
        φ.1 '' (X.toMarkedSurface.points : Set X.toMarkedSurface.surface.carrier) := by
      rw [φ.2.2.1]
      exact q.2
    obtain ⟨x, hx, hxq⟩ := hq
    refine ⟨⟨x, hx⟩, ?_⟩
    rw [← hf φ rfl ⟨x, hx⟩]
    exact congrArg Y.label (Subtype.ext hxq)
  · rintro ⟨p, rfl⟩
    exact ⟨_, hf φ rfl p⟩

/-- **Without labels nothing is asked**: when there is at most one label, every morphism of
marked surfaces is a morphism of labelled marked surfaces. -/
theorem exists_hom_of_subsingleton [Subsingleton Λ]
    (m : Morphism X.toMarkedSurface Y.toMarkedSurface) : ∃ f : X ⟶ Y, f.toMorphism = m :=
  ⟨⟨m, fun _ _ _ => Subsingleton.elim _ _⟩, rfl⟩

/-- The inverse `(f⁻¹, -s)` of a morphism of marked surfaces which preserves two labellings
preserves them. -/
theorem preservesLabels_inv {S₁ S₂ : MarkedSurface} {f : Morphism S₁ S₂} {l₁ : S₁.points → Λ}
    {l₂ : S₂.points → Λ} (hf : f.PreservesLabels l₁ l₂) : f.inv.PreservesLabels l₂ l₁ := by
  obtain ⟨c, s⟩ := f
  induction c using Quot.ind with | mk φ => ?_
  refine Morphism.preservesLabels_of_mk ⟨φ.1.symm, φ.2.symm⟩ (Morphism.invClass_mk φ).symm
    fun q => ?_
  exact (hf φ rfl ⟨φ.1.symm q, (φ.2.symm.apply_mem_points_iff q).2 q.2⟩).symm.trans
    (congrArg l₂ (Subtype.ext (φ.1.apply_symm_apply q)))

/-- **Every morphism is an isomorphism**: the category of labelled marked surfaces is a
groupoid, the inverse of `(f, s)` being `(f⁻¹, -s)`. -/
theorem isIso_hom (f : X ⟶ Y) : IsIso f :=
  ⟨⟨⟨f.toMorphism.inv, preservesLabels_inv f.preservesLabels⟩,
    Labeled.Hom.ext (Morphism.inv_comp f.toMorphism),
    Labeled.Hom.ext (Morphism.comp_inv f.toMorphism)⟩⟩

/-- **The inverse of `(f, s)` has the integer `-s`.** -/
theorem inv_weight (f : X ⟶ Y) [IsIso f] :
    (inv f).toMorphism.weight = -f.toMorphism.weight := by
  have h : inv f = ⟨f.toMorphism.inv, preservesLabels_inv f.preservesLabels⟩ :=
    IsIso.inv_eq_of_hom_inv_id (Labeled.Hom.ext (Morphism.inv_comp f.toMorphism))
  rw [h]
  rfl

end Properties

section Integers

/-- The morphism `(id, s)` from a labelled marked surface to itself. -/
def shift (X : Labeled Λ) (s : ℤ) : X ⟶ X :=
  ⟨⟨Morphism.oneClass X.toMarkedSurface, s⟩, Morphism.preservesLabels_of_mk
    ⟨Diffeomorph.refl (𝓡 2) X.toMarkedSurface.surface.carrier ∞,
      Morphism.isMarkedDiffeo_refl X.toMarkedSurface⟩ rfl fun _ => rfl⟩

/-- The morphism `(id, 0)` is the identity. -/
theorem shift_zero (X : Labeled Λ) : shift X 0 = 𝟙 X :=
  rfl

/-- The morphisms `(id, s)` for different integers `s` are different. -/
theorem shift_injective (X : Labeled Λ) : Function.Injective (shift X) := fun _ _ h =>
  congrArg (fun f : X ⟶ X => f.toMorphism.weight) h

/-- Composing with `(id, t)` before a morphism `(f, s)` gives `(f, s + t)`: the identity carries
the Lagrangian subgroup to itself, so Wall's correction vanishes. -/
theorem shift_comp (f : X ⟶ Y) (t : ℤ) :
    (shift X t ≫ f).toMorphism = ⟨f.toMorphism.isotopyClass, f.toMorphism.weight + t⟩ :=
  Morphism.ext (Morphism.compClass_oneClass _)
    (Morphism.comp_weight_of_push_eq_right f.toMorphism (shift X t).toMorphism
      (Morphism.push_oneClass _))

/-- Composing with `(id, t)` after a morphism `(f, s)` gives `(f, t + s)`. -/
theorem comp_shift (f : X ⟶ Y) (t : ℤ) :
    (f ≫ shift Y t).toMorphism = ⟨f.toMorphism.isotopyClass, t + f.toMorphism.weight⟩ :=
  Morphism.ext (Morphism.oneClass_compClass _)
    (Morphism.comp_weight_of_push_eq (shift Y t).toMorphism f.toMorphism
      (Morphism.push_oneClass _))

/-- **The integers are central**: the morphisms `(id, t)` commute with every morphism. -/
theorem shift_comp_eq_comp_shift (f : X ⟶ Y) (t : ℤ) : shift X t ≫ f = f ≫ shift Y t :=
  Labeled.Hom.ext ((shift_comp f t).trans
    ((congrArg (Morphism.mk f.toMorphism.isotopyClass) (add_comm _ _)).trans
      (comp_shift f t).symm))

/-- **The integers add up**: `(id, t) (id, s) = (id, t + s)`, so `s ↦ (id, s)` embeds the group
of the integers into the automorphisms of each labelled marked surface. -/
theorem shift_comp_shift (X : Labeled Λ) (s t : ℤ) : shift X s ≫ shift X t = shift X (t + s) :=
  Labeled.Hom.ext (comp_shift (shift X s) t)

end Integers

section Torus

open Manifold.FlatTorus

/-- The torus `ℝ² / ℤ²` with the two marked points `(1/2, 0)` and `(0, 0)`, the ray of `∂/∂x`
at both, and the Lagrangian subgroup spanned by the first winding class. -/
def twoPointTorus : MarkedSurface :=
  markedTorus halfPoints single_zero_one_ne_zero
    isIntegralLagrangian_flatTorus_span_windingClassOne

open Classical in
/-- The labelling of the torus with two marked points which gives the label `a` to the point
`(0, 0)` and the label `b` to the point `(1/2, 0)`. -/
def pairLabel (a b : Λ) : twoPointTorus.points → Λ := fun p =>
  if p.1 = proj 0 then a else b

/-- The label of the point `(0, 0)`. -/
theorem pairLabel_of_eq (a b : Λ) {p : twoPointTorus.points}
    (h : p.1 = proj 0) : pairLabel a b p = a :=
  if_pos h

/-- The label of the point `(1/2, 0)`. -/
theorem pairLabel_of_ne (a b : Λ) {p : twoPointTorus.points}
    (h : p.1 ≠ proj 0) : pairLabel a b p = b :=
  if_neg h

/-- The marked point `(0, 0)`. -/
def originPoint : twoPointTorus.points :=
  ⟨proj 0, proj_zero_mem_halfPoints⟩

/-- The marked point `(1/2, 0)`. -/
def halfPoint : twoPointTorus.points :=
  ⟨proj (pt (1 / 2) 0),
    show proj (pt (1 / 2) 0) ∈ halfPoints from Finset.mem_cons_self _ _⟩

/-- The marked points are the points `(1/2, 0)` and `(0, 0)`. -/
theorem eq_halfPoint_or_eq_originPoint (p : twoPointTorus.points) :
    p = halfPoint ∨ p = originPoint := by
  have hp : p.1 ∈ halfPoints := p.2
  rcases Finset.mem_cons.1 hp with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext (Finset.mem_singleton.1 h))

/-- The torus with two marked points, labelled `a` at `(0, 0)` and `b` at `(1/2, 0)`. -/
def labeledTorus (a b : Λ) : Labeled Λ :=
  ⟨twoPointTorus, pairLabel a b⟩

/-- The translation by `(1/2, 0)`, which exchanges the two marked points, as a diffeomorphism of
marked surfaces of the torus with two marked points. -/
def halfTranslation : Morphism.MarkedDiffeo twoPointTorus twoPointTorus :=
  ⟨addDiffeo (proj (pt (1 / 2) 0)), (Morphism.isMarkedDiffeo_markedTorus_iff _ _ _ _ _ _ _).2
    ⟨preserves_addDiffeo _, addDiffeo_image_halfPoints, fun p _ => by
      rw [mfderiv_addDiffeo]
      exact SameRay.refl _⟩⟩

/-- The translation carries `(0, 0)` to `(1/2, 0)`. -/
theorem halfTranslation_originPoint :
    halfTranslation.1 originPoint.1 = proj (pt (1 / 2) 0) := by
  change proj (pt (1 / 2) 0) + proj 0 = _
  rw [proj_zero, add_zero]

/-- The translation carries `(1/2, 0)` to `(0, 0)`. -/
theorem halfTranslation_halfPoint :
    halfTranslation.1 halfPoint.1 = proj 0 := by
  change proj (pt (1 / 2) 0) + proj (pt (1 / 2) 0) = _
  exact proj_pt_half_add_self

/-- **The exchange of the two marked points is a morphism exactly between labellings which it
exchanges**: the translation by `(1/2, 0)`, with any integer, is a morphism from the torus
labelled `(a, b)` to the torus labelled `(c, d)` exactly when `a = d` and `b = c`. -/
theorem exists_hom_halfTranslation_iff (a b c d : Λ) (s : ℤ) :
    (∃ f : labeledTorus a b ⟶ labeledTorus c d,
        f.toMorphism = ⟨Quot.mk _ halfTranslation, s⟩) ↔ a = d ∧ b = c := by
  refine (exists_hom_mk_iff (X := labeledTorus a b) (Y := labeledTorus c d) halfTranslation
    s).trans ?_
  constructor
  · intro h
    have h1 : d = a :=
      ((pairLabel_of_ne c d (p := ⟨_, _⟩)
        (halfTranslation_originPoint.trans_ne proj_pt_half_ne)).symm.trans
          (h originPoint)).trans (pairLabel_of_eq a b rfl)
    have h2 : c = b :=
      ((pairLabel_of_eq c d (p := ⟨_, _⟩) halfTranslation_halfPoint).symm.trans
        (h halfPoint)).trans (pairLabel_of_ne a b proj_pt_half_ne)
    exact ⟨h1.symm, h2.symm⟩
  · rintro ⟨rfl, rfl⟩ p
    rcases eq_halfPoint_or_eq_originPoint p with rfl | rfl
    · exact (pairLabel_of_eq b a halfTranslation_halfPoint).trans
        (pairLabel_of_ne a b proj_pt_half_ne).symm
    · exact (pairLabel_of_ne b a (halfTranslation_originPoint.trans_ne proj_pt_half_ne)).trans
        (pairLabel_of_eq a b rfl).symm

/-- **A morphism of marked surfaces which does not preserve the labels is no morphism of the
category**: on the torus labelled with two different labels, the exchange of the two marked
points is not a morphism to itself, though it is a morphism of the marked torus. -/
theorem not_exists_hom_halfTranslation {a b : Λ} (h : a ≠ b) (s : ℤ) :
    ¬ ∃ f : labeledTorus a b ⟶ labeledTorus a b,
      f.toMorphism = ⟨Quot.mk _ halfTranslation, s⟩ :=
  fun hf => h ((exists_hom_halfTranslation_iff a b a b s).1 hf).1

/-- **Labels cannot be changed**: there is no morphism from the torus with both marked points
labelled `a` to the torus labelled with `a` and another label `b`. -/
theorem isEmpty_hom_labeledTorus {a b : Λ} (h : a ≠ b) :
    IsEmpty (labeledTorus a a ⟶ labeledTorus a b) := by
  refine ⟨fun f => h ?_⟩
  have h1 : b ∈ Set.range (labeledTorus a b).label :=
    ⟨halfPoint, pairLabel_of_ne a b proj_pt_half_ne⟩
  rw [range_label_eq f] at h1
  obtain ⟨p, hp⟩ := h1
  rcases eq_halfPoint_or_eq_originPoint p with rfl | rfl
  · exact ((pairLabel_of_ne a a proj_pt_half_ne).symm.trans hp)
  · exact ((pairLabel_of_eq a a rfl).symm.trans hp)

/-- **The exchange is not the identity**: on the torus with both marked points labelled `a`, the
exchange of the two marked points with the integer `0` is a morphism to itself with the integer
of the identity, and it is not the identity: isotopic diffeomorphisms of marked surfaces agree on
the marked points. -/
theorem exists_hom_ne_id (a : Λ) :
    ∃ f : labeledTorus a a ⟶ labeledTorus a a,
      f.toMorphism.weight = (𝟙 (labeledTorus a a) : _ ⟶ _).toMorphism.weight ∧
        f ≠ 𝟙 (labeledTorus a a) := by
  obtain ⟨f, hf⟩ := (exists_hom_halfTranslation_iff a a a a 0).2 ⟨rfl, rfl⟩
  refine ⟨f, by rw [hf]; rfl, fun h => ?_⟩
  have h1 : Quot.mk Morphism.Isotopic halfTranslation =
      Quot.mk _ ⟨Diffeomorph.refl (𝓡 2) twoPointTorus.surface.carrier ∞,
        Morphism.isMarkedDiffeo_refl twoPointTorus⟩ := by
    have h2 : f.toMorphism.isotopyClass =
        (𝟙 (labeledTorus a a) : _ ⟶ _).toMorphism.isotopyClass := by rw [h]
    rw [hf] at h2
    exact h2
  have h3 := (Morphism.mk_eq_mk_iff.1 h1).apply_eq originPoint.2
  exact proj_pt_half_ne (halfTranslation_originPoint.symm.trans h3)

end Torus

section Wall

variable {L L' : Submodule ℤ (singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1)}

/-- The torus `ℝ² / ℤ²` marked at the origin with the ray of `∂/∂x`, with the Lagrangian
subgroup `L`, its marked point labelled `a`. -/
def labeledOriginTorus (hL : flatTorus.IsCupLagrangian L) (a : Λ) : Labeled Λ :=
  ⟨originTorus hL, fun _ => a⟩

/-- The identity map of the torus with the integer `s`, as a morphism between the tori marked
at the origin with the same label and with any two Lagrangian subgroups. -/
def reflHom (hL : flatTorus.IsCupLagrangian L) (hL' : flatTorus.IsCupLagrangian L')
    (a : Λ) (s : ℤ) : labeledOriginTorus hL a ⟶ labeledOriginTorus hL' a :=
  ⟨⟨Quot.mk _ (originTorusRefl hL hL'), s⟩,
    Morphism.preservesLabels_of_mk (originTorusRefl hL hL') rfl fun _ => rfl⟩

/-- **The integers do not simply add up.**  Let `a` and `b` be the two winding classes of the
torus.  The composite of `(id, s₁)` from the labelled torus with the subgroup `ℤ a` to the one
with `ℤ b` and of `(id, s₂)` from there to the one with `ℤ (a + b)` has the integer
`s₂ + s₁ - 1`: Wall's triple index of the lines of `a`, `b` and `a + b` is `1`. -/
theorem reflHom_comp_reflHom (l : Λ) (s₁ s₂ : ℤ) :
    (reflHom isIntegralLagrangian_flatTorus_span_windingClassOne
        isIntegralLagrangian_flatTorus_span_windingClassTwo l s₁ ≫
      reflHom isIntegralLagrangian_flatTorus_span_windingClassTwo
        isIntegralLagrangian_flatTorus_span_windingClassOne_add_windingClassTwo l
        s₂).toMorphism.weight = s₂ + s₁ - 1 :=
  congrArg Morphism.weight (Morphism.comp_originTorusRefl s₁ s₂)

/-- **The order of the three subgroups matters.**  With the subgroups `ℤ a` and `ℤ b` of the
first two tori exchanged, the composite has the integer `s₂ + s₁ + 1`: Wall's triple index of
the lines of `b`, `a` and `a + b` is `-1`. -/
theorem reflHom_comp_reflHom_swap (l : Λ) (s₁ s₂ : ℤ) :
    (reflHom isIntegralLagrangian_flatTorus_span_windingClassTwo
        isIntegralLagrangian_flatTorus_span_windingClassOne l s₁ ≫
      reflHom isIntegralLagrangian_flatTorus_span_windingClassOne
        isIntegralLagrangian_flatTorus_span_windingClassOne_add_windingClassTwo l
        s₂).toMorphism.weight = s₂ + s₁ + 1 :=
  congrArg Morphism.weight (Morphism.comp_originTorusRefl_swap s₁ s₂)

end Wall

section Sphere

variable {v w : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) (hw : w ≠ 0)

open Classical in
/-- The labelling of the sphere marked at its two poles which gives the label `a` to the north
pole and the label `b` to the south pole. -/
def poleLabel (a b : Λ) : (twoPointSphere hv hw).points → Λ := fun p =>
  if p.1 = sphereNorth then a else b

/-- The sphere `S²` marked at its two poles, labelled `a` at the north pole and `b` at the south
pole. -/
def labeledSphere (a b : Λ) : Labeled Λ :=
  ⟨twoPointSphere hv hw, poleLabel hv hw a b⟩

/-- **The labelled sphere with two marked points**: its marked points are the two poles, the
label of the north pole is `a` and the label of the south pole is `b`. -/
theorem labeledSphere_label (a b : Λ) :
    (labeledSphere hv hw a b).toMarkedSurface.points = spherePoles ∧
      (∀ h, (labeledSphere hv hw a b).label ⟨sphereNorth, h⟩ = a) ∧
        ∀ h, (labeledSphere hv hw a b).label ⟨sphereSouth, h⟩ = b :=
  ⟨rfl, fun _ => if_pos rfl, fun _ => if_neg sphereNorth_ne_sphereSouth.symm⟩

/-- **The twist is a morphism of the labelled sphere**: the full twist about the polar axis,
with any integer `s`, is a morphism from the sphere labelled `(a, b)` to itself, for it fixes
the two poles. -/
theorem exists_hom_sphereTwist (a b : Λ) (s : ℤ) :
    ∃ f : labeledSphere hv hw a b ⟶ labeledSphere hv hw a b,
      f.toMorphism = ⟨Quot.mk _ (sphereTwist hv hw), s⟩ := by
  refine (exists_hom_mk_iff (X := labeledSphere hv hw a b) (Y := labeledSphere hv hw a b)
    (sphereTwist hv hw) s).2 fun p => ?_
  refine congrArg (poleLabel hv hw a b) (Subtype.ext ?_)
  rcases mem_spherePoles.1 p.2 with h | h
  · exact (congrArg (sphereTwist hv hw).1 h).trans ((sphereTwist_apply_north hv hw).trans h.symm)
  · exact (congrArg (sphereTwist hv hw).1 h).trans ((sphereTwist_apply_south hv hw).trans h.symm)

/-- **The labels of the two poles cannot be exchanged by the twist**: for two different labels
`a` and `b`, the twist is not a morphism from the sphere labelled `(a, b)` to the sphere
labelled `(b, a)`. -/
theorem not_exists_hom_sphereTwist {a b : Λ} (h : a ≠ b) (s : ℤ) :
    ¬ ∃ f : labeledSphere hv hw a b ⟶ labeledSphere hv hw b a,
      f.toMorphism = ⟨Quot.mk _ (sphereTwist hv hw), s⟩ := by
  intro hf
  have h1 := (exists_hom_mk_iff (X := labeledSphere hv hw a b) (Y := labeledSphere hv hw b a)
    (sphereTwist hv hw) s).1 hf ⟨sphereNorth, mem_spherePoles.2 (Or.inl rfl)⟩
  have h2 : poleLabel hv hw b a ⟨(sphereTwist hv hw).1 sphereNorth,
      ((sphereTwist hv hw).2.apply_mem_points_iff _).2 (mem_spherePoles.2 (Or.inl rfl))⟩ = b :=
    if_pos (sphereTwist_apply_north hv hw)
  exact h ((((labeledSphere_label hv hw a b).2.1 _).symm.trans h1.symm).trans h2)

/-- **The half turn exchanges the labels of the poles**: the half turn of the sphere which
exchanges the two poles, with any integer, is a morphism from the sphere labelled `(a, b)` to
the sphere labelled `(c, d)`, marked with the images of the rays, exactly when `a = d` and
`b = c`. -/
theorem exists_hom_sphereHalfTurn_iff (a b c d : Λ) (s : ℤ) :
    (∃ f : labeledSphere hv hw a b ⟶ labeledSphere (poleSwapDeriv_ne_zero sphereSouth hw)
        (poleSwapDeriv_ne_zero sphereNorth hv) c d,
        f.toMorphism = ⟨Quot.mk _ (sphereHalfTurn hv hw), s⟩) ↔ a = d ∧ b = c := by
  refine (exists_hom_mk_iff (X := labeledSphere hv hw a b)
    (Y := labeledSphere (poleSwapDeriv_ne_zero sphereSouth hw)
      (poleSwapDeriv_ne_zero sphereNorth hv) c d) (sphereHalfTurn hv hw) s).trans ?_
  have hN : ∀ h, poleLabel (poleSwapDeriv_ne_zero sphereSouth hw)
      (poleSwapDeriv_ne_zero sphereNorth hv) c d ⟨(sphereHalfTurn hv hw).1 sphereNorth, h⟩ = d :=
    fun _ => if_neg ((sphereHalfTurn_apply_north hv hw).trans_ne
      sphereNorth_ne_sphereSouth.symm)
  have hS : ∀ h, poleLabel (poleSwapDeriv_ne_zero sphereSouth hw)
      (poleSwapDeriv_ne_zero sphereNorth hv) c d ⟨(sphereHalfTurn hv hw).1 sphereSouth, h⟩ = c :=
    fun _ => if_pos (sphereHalfTurn_apply_south hv hw)
  constructor
  · intro h
    have h1 := h ⟨sphereNorth, mem_spherePoles.2 (Or.inl rfl)⟩
    have h2 := h ⟨sphereSouth, mem_spherePoles.2 (Or.inr rfl)⟩
    exact ⟨((labeledSphere_label hv hw a b).2.1 _).symm.trans (h1.symm.trans (hN _)),
      ((labeledSphere_label hv hw a b).2.2 _).symm.trans (h2.symm.trans (hS _))⟩
  · rintro ⟨rfl, rfl⟩ ⟨p, hp⟩
    rcases mem_spherePoles.1 hp with rfl | rfl
    · exact (hN _).trans ((labeledSphere_label hv hw a b).2.1 _).symm
    · exact (hS _).trans ((labeledSphere_label hv hw a b).2.2 _).symm

/-- **On the sphere the integers add up**: the first cohomology of the sphere vanishes, so
Wall's correction is zero and the composite of `(f₁, s₁)` and `(f₂, s₂)` between labelled
spheres with two marked points has the integer `s₂ + s₁`. -/
theorem comp_weight_labeledSphere {a b c d e k : Λ}
    (f : labeledSphere hv hw a b ⟶ labeledSphere hv hw c d)
    (g : labeledSphere hv hw c d ⟶ labeledSphere hv hw e k) :
    (f ≫ g).toMorphism.weight = g.toMorphism.weight + f.toMorphism.weight := by
  have : Subsingleton (singularCohomologyB ℤ (ClosedOrientedManifold.sphere 2).carrier ℤ 1) :=
    subsingleton_singularCohomology_one_sphere ℤ ℤ le_rfl
  have e : ∀ A B : Submodule ℤ
      (singularCohomologyB ℤ (ClosedOrientedManifold.sphere 2).carrier ℤ 1), A = B :=
    fun A B => Subsingleton.elim A B
  exact Morphism.comp_weight_of_push_eq g.toMorphism f.toMorphism (e _ _)

end Sphere

section LabelSet

variable {v w : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) (hw : w ≠ 0)

/-- **The labels of the source**: for a label set `Λ`, a finite set with an involution
`λ ↦ λ̂` and a trivial label, and a label `λ`, the sphere marked at its poles with the labels
`λ` and `λ̂` is an object of the category, its identity is `(id, 0)` and the twist with any
integer is a morphism from it to itself. -/
theorem exists_hom_sphereTwist_dual (Λ : Type) [ModularFunctor.LabelSet Λ] [Finite Λ] (a : Λ)
    (s : ℤ) :
    (𝟙 (labeledSphere hv hw a (ModularFunctor.LabelSet.dual a)) : _ ⟶ _).toMorphism.weight = 0 ∧
      ∃ f : labeledSphere hv hw a (ModularFunctor.LabelSet.dual a) ⟶
          labeledSphere hv hw a (ModularFunctor.LabelSet.dual a),
        f.toMorphism = ⟨Quot.mk _ (sphereTwist hv hw), s⟩ :=
  ⟨rfl, exists_hom_sphereTwist hv hw a _ s⟩

/-- A label set with two elements: the trivial label `false` and the label `true`, each of them
its own dual. -/
@[reducible] def boolLabelSet : ModularFunctor.LabelSet Bool where
  dual := id
  dual_dual _ := rfl
  one := false
  dual_one := rfl

/-- **The sphere with two marked points labelled `(λ, λ̂)` from a label set with two elements**:
both poles carry the label `λ`, as `λ̂ = λ` there. -/
theorem labeledSphere_boolLabelSet (a : Bool) :
    labeledSphere hv hw a (boolLabelSet.dual a) = labeledSphere hv hw a a :=
  rfl

end LabelSet

end BordismB.LabeledMarkedSurfaceSanity

end
