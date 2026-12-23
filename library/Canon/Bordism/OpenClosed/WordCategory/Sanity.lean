/-
Tests for the category of sequences of circles and intervals.
-/
import Canon.Bordism.OpenClosed.WordCategory
import Canon.Bordism.OpenClosed.Category.Sanity
import Canon.Bordism.OpenClosed.Curve.Sanity
import Canon.Bordism.OpenClosed.WordGenerators.Sanity

/-!
# Tests for `2Cob^ext` as a category

The letter `0` stands for a circle and `1` for an interval, with one component for each entry, and
morphisms, composition and identities are those of the one-manifolds.  The three pictured morphisms
`(1, 1) → (1)`, `(0) → (0, 0)` and `(0) → (1)` exist and do not factor through the empty sequence;
the reversed half disc is a morphism that is no isomorphism; and composites are computed: a window
appears in the zipper followed by its reverse and a handle in the co-pants followed by the pants, so
neither composite is an identity.
-/

noncomputable section

namespace OpenClosedWord.WordCategorySanity

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

theorem toCurve_circle : circle.toCurve = CompactOrientedCurve.circle.sum .empty :=
  rfl

theorem toCurve_interval : interval.toCurve = CompactOrientedCurve.interval.sum .empty :=
  rfl

theorem ncard_boundary_interval : ((𝓡∂ 1).boundary (forget.obj interval).carrier).ncard = 2 :=
  CompactOrientedCurve.Sanity.ncard_boundary_ofSeq [1]

theorem ncard_boundary_circle : ((𝓡∂ 1).boundary (forget.obj circle).carrier).ncard = 0 :=
  CompactOrientedCurve.Sanity.ncard_boundary_ofSeq [0]

theorem map_comp {u v w : OpenClosedWord} (f : u ⟶ v) (g : v ⟶ w) :
    forget.map (f ≫ g) = forget.map f ≫ forget.map g :=
  rfl

theorem map_id (v : OpenClosedWord) :
    forget.map (𝟙 v) = OpenClosedBordism.Hom.mk (OpenClosedBordism.cylinder v.toCurve) :=
  rfl

theorem exists_hom_eq {v w : OpenClosedWord} (W : OpenClosedBordism v.toCurve w.toCurve) :
    ∃ f : v ⟶ w, forget.map f = OpenClosedBordism.Hom.mk W :=
  forget.map_surjective _

theorem ncard_boundary_toCurve (w : OpenClosedWord) :
    ((𝓡∂ 1).boundary (forget.obj w).carrier).ncard = 2 * w.seq.count 1 :=
  CompactOrientedCurve.Sanity.ncard_boundary_ofSeq w.seq

theorem ncard_boundary_two_intervals :
    ((𝓡∂ 1).boundary (forget.obj ⟨[1, 1]⟩).carrier).ncard = 4 :=
  CompactOrientedCurve.Sanity.ncard_boundary_ofSeq [1, 1]

theorem isEmpty_toCurve_nil : IsEmpty (forget.obj ⟨[]⟩).carrier :=
  inferInstanceAs (IsEmpty CompactOrientedCurve.empty.carrier)

theorem forget_map_zipperHom :
    forget.map zipperHom = circleIso.hom ≫ OpenClosedBordism.Hom.mk OpenClosedBordism.zipper ≫
      intervalIso.inv :=
  fullyFaithfulForget.map_preimage _

theorem exists_pictured_morphisms :
    (∃ f : (⟨[1, 1]⟩ : OpenClosedWord) ⟶ ⟨[1]⟩, ∀ a b, f ≠ a ≫ (b : 𝟙_ OpenClosedWord ⟶ _)) ∧
    (∃ f : (⟨[0]⟩ : OpenClosedWord) ⟶ ⟨[0, 0]⟩, ∀ a b, f ≠ a ≫ (b : 𝟙_ OpenClosedWord ⟶ _)) ∧
    ∃ f : (⟨[0]⟩ : OpenClosedWord) ⟶ ⟨[1]⟩, ∀ a b, f ≠ a ≫ (b : 𝟙_ OpenClosedWord ⟶ _) :=
  ⟨⟨mergeHom, GeneratorsSanity.mergeHom_ne_comp⟩, ⟨copantsHom, GeneratorsSanity.copantsHom_ne_comp⟩,
    ⟨zipperHom, GeneratorsSanity.zipperHom_ne_comp⟩⟩

theorem halfDiscCapHom_comp_halfDiscHom_ne_id : halfDiscCapHom ≫ halfDiscHom ≠ 𝟙 interval := by
  intro h
  have e : (intervalIso.hom ≫ OpenClosedBordism.Hom.mk OpenClosedBordism.halfDiscCap) ≫
      OpenClosedBordism.Hom.mk OpenClosedBordism.halfDisc ≫ intervalIso.inv =
      𝟙 interval.toCurve := congrArg forget.map h
  refine OpenClosedBordism.CategorySanity.halfDiscCap_comp_halfDisc_ne_id ?_
  simpa [Category.assoc] using congrArg (fun t => intervalIso.inv ≫ t ≫ intervalIso.hom) e

theorem id_interval_ne_comp (f : interval ⟶ 𝟙_ OpenClosedWord)
    (g : 𝟙_ OpenClosedWord ⟶ interval) : 𝟙 interval ≠ f ≫ g := by
  have : PreconnectedSpace CompactOrientedCurve.interval.carrier :=
    Subtype.preconnectedSpace isPreconnected_Icc
  have := Subtype.preconnectedSpace (isPreconnected_Icc (a := (0 : ℝ)) (b := 1))
  have : PreconnectedSpace (OpenClosedBordism.cylinder CompactOrientedCurve.interval).carrier :=
    inferInstanceAs (PreconnectedSpace (_ × _))
  exact GeneratorsSanity.ne_comp_of_conj (W := OpenClosedBordism.cylinder CompactOrientedCurve.interval)
    OpenClosedBordism.GeneratorsSanity.exists_interval_point
    OpenClosedBordism.GeneratorsSanity.exists_interval_point
    intervalIso.hom intervalIso.inv intervalIso.inv_hom_id
    intervalIso.inv intervalIso.hom intervalIso.inv_hom_id
    ((forget.map_id interval).trans ((intervalIso.hom_inv_id).symm.trans
      (congrArg (intervalIso.hom ≫ ·) (Category.id_comp intervalIso.inv).symm))) f g

theorem not_isIso_halfDiscCapHom : ¬ IsIso halfDiscCapHom := fun _ =>
  id_interval_ne_comp halfDiscCapHom (inv halfDiscCapHom) (IsIso.hom_inv_id _).symm

theorem copantsHom_comp_pantsHom_ne_id : copantsHom ≫ pantsHom ≠ 𝟙 circle := by
  intro h
  have key : ∀ {A C T : CompactOrientedCurve} (e : A ≅ C) (t : A ⊗ A ≅ T)
      (f : C ⟶ C ⊗ C) (g : C ⊗ C ⟶ C),
      (e.hom ≫ f ≫ (e.inv ⊗ₘ e.inv) ≫ t.hom) ≫ t.inv ≫ (e.hom ⊗ₘ e.hom) ≫ g ≫ e.inv = 𝟙 A →
        f ≫ g = 𝟙 C := fun e t f g he => by
    simp only [Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom_assoc,
      Iso.inv_hom_id, id_tensorHom_id, Category.id_comp] at he
    simpa [Category.assoc] using congrArg (fun k => e.inv ≫ k ≫ e.hom) he
  exact OpenClosedBordism.CategorySanity.copants_comp_pants_ne_id
    (key circleIso (tensorIso circle circle) (OpenClosedBordism.Hom.mk OpenClosedBordism.copants)
      (OpenClosedBordism.Hom.mk OpenClosedBordism.pants) (congrArg forget.map h))

theorem zipperHom_comp_cozipperHom_ne_id : zipperHom ≫ cozipperHom ≠ 𝟙 circle := by
  intro h
  have e : (circleIso.hom ≫ OpenClosedBordism.Hom.mk OpenClosedBordism.zipper ≫ intervalIso.inv) ≫
      intervalIso.hom ≫ OpenClosedBordism.Hom.mk OpenClosedBordism.cozipper ≫ circleIso.inv =
      𝟙 circle.toCurve := congrArg forget.map h
  refine OpenClosedBordism.CategorySanity.zipper_comp_cozipper_ne_id ?_
  simpa [Category.assoc] using congrArg (fun t => circleIso.inv ≫ t ≫ circleIso.hom) e

end OpenClosedWord.WordCategorySanity

end
