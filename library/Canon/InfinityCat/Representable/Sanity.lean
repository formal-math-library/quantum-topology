import Canon.InfinityCat.Representable
import Canon.Lemmas.InfinityCat.RepresentableExamples
import Canon.Lemmas.InfinityCat.RepresentableLift
import Canon.Lemmas.InfinityCat.RepresentableTwoPoints

/-!
# Tests for representable presheaves of spaces

Over the point the constant presheaf at the point is representable and the one at two points is
not, although its value has points: a universal element reaches every point of a value up to
homotopy.  Over the empty category nothing is representable, for want of an object.  The
presheaf on the opposite of spaces that sends a space to itself is represented by the point.
Over two objects without morphisms between them the constant presheaf at the point is not
representable, and over a Kan complex with one morphism between any two objects, but with a loop
of endomorphisms, it is not representable either: every object and every morphism count, and so
do the higher homotopies.  Over a group with two elements the constant presheaf at two points has
the values of the represented one up to homotopy equivalence and is not representable: the
equivalence has to come from evaluation at an element.  A presheaf is taken with values in the
lift of spaces to the universe of its source; when nothing is lifted, this is the existence of a
universal element among spaces themselves.
-/

namespace InfinityCat

namespace RepresentableSanity

universe w u

open CategoryTheory SSet Simplicial

/-- Without a change of universe the notion is the existence of a universal element. -/
theorem isRepresentable_liftPresheaf_iff {C : SSet.{w + 1}}
    (F : C.op ⟶ SSet.infinityCategoryOfSpaces.{w}) :
    IsRepresentable.{w, 0} (RepresentableLift.liftPresheaf F) ↔
      ∃ (x : C.op _⦋0⦌) (η : Edge SSet.kanComplexNerve.point.{w} (F.app _ x)),
        IsUniversalArrow F η := by
  constructor
  · rintro ⟨x, η, h⟩
    have h' := h.comp_iso (RepresentableLift.selfIso _).symm
    have key : ∀ G' : C.op ⟶ SSet.infinityCategoryOfSpaces.{w}, G' = F →
        ∀ η' : Edge SSet.kanComplexNerve.point.{w} (G'.app _ x), IsUniversalArrow G' η' →
        ∃ (x : C.op _⦋0⦌) (η : Edge SSet.kanComplexNerve.point.{w} (F.app _ x)),
          IsUniversalArrow F η := by
      rintro G' rfl η' h'
      exact ⟨x, η', h'⟩
    exact key _ (by simp) _ h'
  · rintro ⟨x, η, h⟩
    exact ⟨x, η.map (RepresentableLift.selfIso _).hom, h.comp_iso (RepresentableLift.selfIso _)⟩

/-- Over the point, the constant presheaf at the point is represented by the object. -/
theorem isRepresentable_const_point :
    IsRepresentable.{w, 0} (RepresentableLift.liftPresheaf (SSet.const SSet.kanComplexNerve.point :
      (Δ[0] : SSet.{w + 1}).op ⟶ SSet.infinityCategoryOfSpaces.{w})) :=
  (isRepresentable_liftPresheaf_iff _).2 ⟨_, SpacesPoint.isUniversalArrow_const_point⟩

/-- Over the point, the constant presheaf at two points is not representable. -/
theorem not_isRepresentable_const_twoPoints :
    ¬ IsRepresentable.{w, 0} (RepresentableLift.liftPresheaf (SSet.const SpacesPoint.twoPoints :
      (Δ[0] : SSet.{w + 1}).op ⟶ SSet.infinityCategoryOfSpaces.{w})) := fun hF => by
  obtain ⟨_, η, h⟩ := (isRepresentable_liftPresheaf_iff _).1 hF
  exact SpacesPoint.not_isUniversalArrow_const_twoPoints η h

/-- A presheaf on a category without objects is not representable. -/
theorem not_isRepresentable_of_isEmpty {C : SSet.{max (w + 1) u}} [IsEmpty (C.op _⦋0⦌)]
    (F : C.op ⟶ SSet.uliftFunctor.{u, w + 1}.obj SSet.infinityCategoryOfSpaces.{w}) :
    ¬ IsRepresentable.{w, u} F :=
  fun ⟨x, _⟩ => IsEmpty.false x

/-- The presheaf on the opposite of spaces that sends a space to itself is represented by the
point. -/
theorem isRepresentable_tautological :
    IsRepresentable.{w, 0} (C := SSet.infinityCategoryOfSpaces.{w}.op)
      (RepresentableLift.liftPresheaf
        (opFunctorCompOpFunctorIso.app SSet.infinityCategoryOfSpaces.{w}).hom) :=
  (isRepresentable_liftPresheaf_iff _).2 ⟨(opFunctorCompOpFunctorIso.app SSet.infinityCategoryOfSpaces.{w}).inv.app _
      SSet.kanComplexNerve.point,
    Edge.id _, RepresentableExamples.isUniversalArrow_iso
      (opFunctorCompOpFunctorIso.app SSet.infinityCategoryOfSpaces.{w}) _⟩

/-- In every larger universe the presheaf on the opposite of lifted spaces that sends a space to
itself is represented by the point. -/
theorem isRepresentable_tautological_lift :
    IsRepresentable.{w, u}
      (C := (SSet.uliftFunctor.{u, w + 1}.obj SSet.infinityCategoryOfSpaces.{w}).op)
      (opFunctorCompOpFunctorIso.app
        (SSet.uliftFunctor.{u, w + 1}.obj SSet.infinityCategoryOfSpaces.{w})).hom :=
  ⟨(opFunctorCompOpFunctorIso.app
      (SSet.uliftFunctor.{u, w + 1}.obj SSet.infinityCategoryOfSpaces.{w})).inv.app _
      (ULift.up SSet.kanComplexNerve.point),
    Edge.id _, RepresentableExamples.isUniversalArrow_iso
      (opFunctorCompOpFunctorIso.app
        (SSet.uliftFunctor.{u, w + 1}.obj SSet.infinityCategoryOfSpaces.{w})) _⟩

/-- Over two objects without morphisms between them, the constant presheaf at the point is not
representable: a universal element at one object misses the value at the other. -/
theorem not_isRepresentable_const_point_twoObjects :
    ¬ IsRepresentable.{w, 0} (C := RepresentableExamples.twoObjects.{w})
      (RepresentableLift.liftPresheaf (SSet.const SSet.kanComplexNerve.point :
        RepresentableExamples.twoObjects.{w}.op ⟶ SSet.infinityCategoryOfSpaces.{w})) := by
  intro hF
  obtain ⟨x, η, h⟩ := (isRepresentable_liftPresheaf_iff _).1 hF
  let y : RepresentableExamples.twoObjects.{w}.op _⦋0⦌ :=
    opObjEquiv.symm (ULift.up (!(opObjEquiv x).down))
  obtain ⟨φ, -, ψ, -, -⟩ := h y
  obtain ⟨v, -⟩ := MapSpace.exists_vertexEdge_eq
    ((Edge.id SSet.kanComplexNerve.point.{w}).ofEq rfl (MapSpace.const_app_vertex _ y).symm)
  let e := MapSpace.vertexEdge (ψ.app _ v)
  have hxy : (opObjEquiv x).down = !(opObjEquiv x).down :=
    congrArg ULift.down (e.src_eq.symm.trans e.tgt_eq : x = y)
  revert hxy
  cases (opObjEquiv x).down <;> decide

/-- Over the Kan complex of two-cocycles of `ℤ/2`, whose objects are joined by one morphism each
but have loops of endomorphisms, the constant presheaf at the point is not representable. -/
theorem not_isRepresentable_const_point_loop :
    ¬ IsRepresentable.{w, 0} (C := RepresentableExamples.K.{w}.op)
      (RepresentableLift.liftPresheaf (SSet.const SSet.kanComplexNerve.point :
        RepresentableExamples.K.{w}.op.op ⟶ SSet.infinityCategoryOfSpaces.{w})) := by
  intro hF
  obtain ⟨x, η, h⟩ := (isRepresentable_liftPresheaf_iff _).1 hF
  obtain ⟨φ, -, hφ⟩ := h x
  -- a homotopy inverse through a space of maps into the point contracts the endomorphisms
  revert φ
  rw [show (SSet.const SSet.kanComplexNerve.point :
      RepresentableExamples.K.{w}.op.op ⟶ SSet.infinityCategoryOfSpaces.{w}).app _ x =
    SSet.kanComplexNerve.point.{w} from MapSpace.const_app_vertex _ _]
  rintro φ ⟨ψ, hψ, -⟩
  have : RepresentableExamples.K.{w}.op.Quasicategory :=
    have := cocycleSpace.kanComplex (A := RepresentableExamples.Coeff.{w}) (n := 2)
    JoyalHorn.quasicategory_op
  have : RepresentableExamples.K.{w}.op.op.Quasicategory := JoyalHorn.quasicategory_op
  have := SSet.quasicategory_infinityCategoryOfSpaces.{w}
  obtain ⟨v, -⟩ := MapSpace.exists_vertexEdge_eq (C := SSet.infinityCategoryOfSpaces.{w})
    (Edge.id SSet.kanComplexNerve.point.{w})
  obtain ⟨H⟩ := (MapSpace.nonempty_homotopy_iff (𝟙 _) (SSet.const (ψ.app _ v))).2 <| by
    refine ((MapSpace.nonempty_homotopy_iff _ _).1 hψ).symm.trans ?_
    exact (MapSpace.cls_comp_eq ((MapSpace.nonempty_homotopy_iff _ _).1
      (SpacesPoint.nonempty_homotopy φ (SSet.const v))) ψ).trans
      (congrArg MapSpace.cls (const_comp ..))
  exact (RepresentableExamples.isEmpty_homotopy_id_const x _).false H

/-- Over a group with two elements the constant presheaf at two points is not representable,
though its values are equivalent to the endomorphisms of the object: both endomorphisms send an
element to itself. -/
theorem not_isRepresentable_const_twoPoints_group :
    ¬ IsRepresentable.{w, 0} (C := RepresentableTwoPoints.groupNerve.{w}.op)
      (RepresentableLift.liftPresheaf (SSet.const SpacesPoint.twoPoints :
        RepresentableTwoPoints.groupNerve.{w}.op.op ⟶ SSet.infinityCategoryOfSpaces.{w})) := by
  intro hF
  obtain ⟨x, η, h⟩ := (isRepresentable_liftPresheaf_iff _).1 hF
  let G := RepresentableTwoPoints.groupNerve.{w}
  have : G.op.Quasicategory := JoyalHorn.quasicategory_op
  have : G.op.op.Quasicategory := JoyalHorn.quasicategory_op
  have := SSet.quasicategory_infinityCategoryOfSpaces.{w}
  let e := opFunctorCompOpFunctorIso.app G
  let star : G _⦋0⦌ := nerveEquiv.symm (SingleObj.star RepresentableTwoPoints.Group₂.{w})
  have hs : ∀ z : G _⦋0⦌, z = star := fun z =>
    ComposableArrows.ext₀ (Subsingleton.elim (α := Unit) _ _)
  have hx : e.inv.app _ star = x := by
    rw [← hs (e.hom.app _ x)]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id _) x
  let mk : RepresentableTwoPoints.Group₂.{w} → Edge x x := fun m =>
    (((nerve.edgeMk (show SingleObj.star RepresentableTwoPoints.Group₂.{w} ⟶ SingleObj.star _ from m)).map e.inv)).ofEq hx hx
  have hF : ∀ a b : RepresentableTwoPoints.Group₂.{w},
      (mk a).map (SSet.const SpacesPoint.twoPoints :
          G.op.op ⟶ SSet.infinityCategoryOfSpaces.{w}) = (mk b).map _ := fun a b =>
    Edge.ext ((SSet.const_app_one_eq_σ _ _).trans (SSet.const_app_one_eq_σ _ _).symm)
  let m₀ : RepresentableTwoPoints.Group₂.{w} := ⟨Multiplicative.ofAdd 0⟩
  let m₁ : RepresentableTwoPoints.Group₂.{w} := ⟨Multiplicative.ofAdd 1⟩
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq (E := SSet.infinityCategoryOfSpaces.{w})
    (Truncated.HomotopyCategory.homMk η.toTruncated ≫ Truncated.HomotopyCategory.homMk
      ((mk m₀).map (SSet.const SpacesPoint.twoPoints :
        G.op.op ⟶ SSet.infinityCategoryOfSpaces.{w})).toTruncated)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (mk m₀) (Edge.id x) (mk m₁)).2 (by
    rw [show Truncated.HomotopyCategory.homMk (Edge.id x).toTruncated = 𝟙 _ from
      Truncated.HomotopyCategory.homMk_id _, Category.comp_id]
    refine h.homotopic (f := c) ((TwoCells.nonempty_compStruct_iff _ _ _).2 hc.symm) ?_
    rw [hF m₁ m₀]
    exact (TwoCells.nonempty_compStruct_iff _ _ _).2 hc.symm)
  have h' := nerve.homEquiv_comp (s.map e.hom)
  have hm : ∀ m, ((mk m).map e.hom).edge =
      (nerve.edgeMk (show SingleObj.star RepresentableTwoPoints.Group₂.{w} ⟶ SingleObj.star _ from m)).edge := fun m =>
    ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id _) _
  have hid : nerve.homEquiv ((Edge.id x).map e.hom) = 𝟙 _ := by
    rw [Edge.map_id]
    exact nerve.homEquiv_id _
  rw [hid, Category.comp_id] at h'
  have h'' := congrArg Edge.edge (nerve.homEquiv.injective h')
  rw [hm, hm] at h''
  have h₂ := congrArg nerve.homEquiv (Edge.ext h'' : nerve.edgeMk _ = nerve.edgeMk _)
  rw [nerve.homEquiv_edgeMk, nerve.homEquiv_edgeMk] at h₂
  exact absurd (congrArg (fun m => Multiplicative.toAdd m.down) h₂) (by decide)

/-- For a representable presheaf on an infinity-category every point of every value is the image
of the universal element under a morphism, uniquely up to homotopy. -/
theorem exists_compStruct_of_isRepresentable {C : SSet.{w + 1}} [C.op.Quasicategory]
    {F : C.op ⟶ SSet.infinityCategoryOfSpaces.{w}}
    (hF : IsRepresentable.{w, 0} (RepresentableLift.liftPresheaf F)) :
    ∃ (x : C.op _⦋0⦌) (η : Edge SSet.kanComplexNerve.point.{w} (F.app _ x)),
      ∀ (y : C.op _⦋0⦌) (f : Edge SSet.kanComplexNerve.point.{w} (F.app _ y)),
        (∃ g : Edge x y, Nonempty (Edge.CompStruct η (g.map F) f)) ∧
        ∀ g₁ g₂ : Edge x y, Nonempty (Edge.CompStruct η (g₁.map F) f) →
          Nonempty (Edge.CompStruct η (g₂.map F) f) →
          Truncated.HomotopyCategory.homMk g₁.toTruncated =
            Truncated.HomotopyCategory.homMk g₂.toTruncated := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{w}
  have := SSet.kanComplexNerve_isQuasicategory.{w}
  obtain ⟨x, η, h⟩ := (isRepresentable_liftPresheaf_iff _).1 hF
  exact ⟨x, η, fun y f => ⟨h.exists_compStruct f, fun _ _ => h.homotopic⟩⟩

end RepresentableSanity

end InfinityCat
