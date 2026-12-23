import Canon.CobordismProgram.CobordismCategory.FrameReplacement
import Canon.CobordismProgram.CobordismCategory.Sanity
import Canon.Lemmas.ComparisonTheorems.CobordismCategory.StrictCategory
import Canon.Lemmas.CobordismProgram.ChangeOfBundle
import Mathlib.CategoryTheory.IsoCat

/-!
# Embedded cobordisms as cobordisms with bundle maps

A lift of the Gauss map of a manifold through `θ : B → BO(d)` gives a bundle map to `θ^*γ_d`, which
takes each tangent vector to itself. All bundle maps to `θ^*γ_d` come in this way from lifts through
the frame replacement of `θ`.

## Main results

* `ComparisonTheorems.CobordismCategory.strictFunctor`: embedded cobordisms with lifts that are constant
  near the walls are cobordisms with bundle maps.
* `ComparisonTheorems.CobordismCategory.isIso_frameFunctor`: for the lifts through the frame replacement
  this is an isomorphism onto the cobordism category of `θ^*γ_d`, without parameters.
-/

open Bundle CategoryTheory CobordismProgram HigherBord Set

noncomputable section

namespace ComparisonTheorems.CobordismCategory

variable {d : ℕ} [NeZero d] {B : Type} [TopologicalSpace B]

section Strict

variable {θ : C(B, TopCat.infiniteGrassmannian d)} {x y z : Obj θ}

/-- An object, with the bundle map to `θ^*γ_d` that takes each tangent vector to itself. -/
def strictObject (x : Obj θ) : CobObj (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d 0 :=
  StrictLift.object (isObject_iff.2 ⟨x, rfl, rfl⟩)

/-- A cobordism whose lift is constant near the walls, with this bundle map. -/
def strictBordism (f : Cobordism x y) (hf : f.IsCollared) :
    Bordism (strictObject x) (strictObject y) :=
  StrictLift.bordism _ _ (isMorphism_iff.2 ⟨x, y, f, hf, rfl, rfl, rfl⟩)
    (by rw [GMTW.restrict, Icc_self]; exact f.graph_source)
    (by rw [GMTW.restrict, Icc_self]; exact f.graph_target)

/-- A morphism whose lift is constant near the walls, with this bundle map. -/
def strictHom : ∀ {x y : Obj θ} (f : x ⟶ y), collaredLifts θ f →
    CobHom (strictObject x) (strictObject y)
  | _, _, .id _, _ => .id _
  | _, _, .cobordism f, h => .bordism (strictBordism f (collaredLifts_cobordism_iff.1 h))

/-- The bundle map of a composite is made up of the bundle maps of its two parts. -/
theorem strictHom_comp (f : x ⟶ y) (g : y ⟶ z) (hf : collaredLifts θ f) (hg : collaredLifts θ g)
    (h : collaredLifts θ (f ≫ g)) :
    strictHom (f ≫ g) h = (strictHom f hf).comp (strictHom g hg) := by
  cases f with
  | id => rfl
  | cobordism f =>
    cases g with
    | id => rfl
    | cobordism g => exact congrArg CobHom.bordism (Bordism.ext (StrictLift.liftGraph_union _ _))

variable (θ) in
/-- Embedded cobordisms whose lifts through `θ` are constant near the walls, as cobordisms with
bundle maps to `θ^*γ_d`. -/
def strictFunctor : WideSubcategory (collaredLifts θ) ⥤
    CobObj (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d 0 where
  obj x := strictObject x.obj
  map f := strictHom f.hom f.property
  map_id _ := rfl
  map_comp f g := strictHom_comp _ _ f.property g.property _

/-- A bordism whose bundle map takes each tangent vector to itself is a cobordism. -/
theorem exists_strictBordism_eq (W : Bordism (strictObject x) (strictObject y))
    (hW : StrictLift.IsStrict W.graph) :
    ∃ (f : Cobordism x y) (hf : f.IsCollared), strictBordism f hf = W := by
  let w : ComposableArrows (CobObj (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d 0) 1 :=
    .mk₁ (CobHom.bordism W : strictObject x ⟶ strictObject y)
  obtain ⟨u, hu⟩ : ∃ u : GMTW.Chain θ 1, StrictLift.string u = w := by
    refine StrictLift.exists_string_eq (Fin.strictMono_iff_lt_succ.2 fun i ↦ ?_)
      ⟨fun i ↦ ?_, fun i j f G hG ↦ ?_⟩
    · obtain rfl := Subsingleton.elim i 0
      exact W.time_lt _
    · fin_cases i <;> exact fun z hz ↦ hz.2
    · fin_cases i <;> fin_cases j
      · cases hG
      · cases hG
        exact hW
      · exact absurd (leOfHom f) (by decide)
      · cases hG
  have key (i : Fin 2) (z : Obj θ) (h : w.obj i = strictObject z) :
      u.1.1 i = z.time ∧ GMTW.restrict u.1.2 (u.1.1 i) (u.1.1 i) = z.graph :=
    Prod.ext_iff.1 (StrictLift.object_injective (ho := u.2.2.2.1 i)
      (ho' := isObject_iff.2 ⟨z, rfl, rfl⟩) ((congrArg (fun F ↦ F.obj i) hu).trans h))
  have hle : u.1.1 0 ≤ u.1.1 1 := u.2.1.monotone (Fin.zero_le 1)
  obtain ⟨x', y', f, hf, hx, hy, hG⟩ := isMorphism_iff.1 (u.2.2.2.2 0 1 Fin.zero_lt_one)
  obtain rfl : x' = x := by
    refine Obj.ext (hx.trans (key 0 x rfl).1)
      (f.graph_source.symm.trans (Eq.trans ?_ (key 0 x rfl).2))
    rw [← GMTW.restrict_restrict _ le_rfl hle, ← hG, GMTW.restrict, Icc_self, hx]
    rfl
  obtain rfl : y' = y := by
    refine Obj.ext (hy.trans (key 1 y rfl).1)
      (f.graph_target.symm.trans (Eq.trans ?_ (key 1 y rfl).2))
    rw [← GMTW.restrict_restrict _ hle le_rfl, ← hG, GMTW.restrict, Icc_self, hy]
    rfl
  have h : some (StrictLift.liftGraph θ (GMTW.restrict u.1.2 (u.1.1 0) (u.1.1 1))) = some W.graph :=
    (StrictLift.graph?_string u (homOfLE (Fin.zero_le 1))).symm.trans
      (congrArg (fun F ↦ CobHom.graph? (F.map (homOfLE (Fin.zero_le 1)))) hu)
  exact ⟨f, hf, Bordism.ext ((congrArg (StrictLift.liftGraph θ) hG).trans (Option.some.inj h))⟩

end Strict

/-! ### The frame replacement -/

variable (θ : C(B, TopCat.infiniteGrassmannian d))

/-- Embedded cobordisms whose lifts through the frame replacement of `θ` are constant near the
walls, as cobordisms with bundle maps to `θ^*γ_d`. -/
def frameFunctor : WideSubcategory (collaredLifts (frameReplacement θ)) ⥤
    CobObj (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d 0 :=
  strictFunctor (frameReplacement θ) ⋙
    changeBundleFunctor (StrictLifts.continuous_fromFrames θ) (StrictLifts.exists_fromFrames θ)

/-- Each object with a bundle map to `θ^*γ_d` comes from exactly one embedded object. -/
theorem bijective_obj_frameFunctor : Function.Bijective (frameFunctor θ).obj := by
  refine (Function.bijective_iff_existsUnique _).2 fun A ↦ ?_
  obtain ⟨o, ho, hu⟩ := CobordismCategorySanity.existsUnique_objectSpace θ A
  obtain ⟨x, hx, hG⟩ := isObject_iff.1 o.2
  refine ⟨⟨x⟩, Eq.trans ?_ ho, fun y hy ↦ ?_⟩
  · exact congrArg (CobObj.changeBundle _ _)
      (StrictLift.object_congr (ho := isObject_iff.2 ⟨x, rfl, rfl⟩) (Prod.ext hx hG))
  · have h := Prod.ext_iff.1 (congrArg Subtype.val
      (hu ⟨(y.obj.time, y.obj.graph), isObject_iff.2 ⟨_, rfl, rfl⟩⟩ hy))
    exact WideSubcategory.ext (Obj.ext (h.1.trans hx.symm) (h.2.trans hG.symm))

/-- Each bordism with a bundle map to `θ^*γ_d` is a cobordism with a lift through the frame
replacement of `θ`, in one way. -/
theorem existsUnique_cobordism {x y : Obj (frameReplacement θ)}
    (W : Bordism ((frameFunctor θ).obj ⟨x⟩) ((frameFunctor θ).obj ⟨y⟩)) :
    ∃! f : {f : Cobordism x y // f.IsCollared}, (strictBordism f.1 f.2).changeBundle
      (StrictLifts.continuous_fromFrames θ) (StrictLifts.exists_fromFrames θ) = W := by
  have hl {θ : C(FrameReplacement θ, TopCat.infiniteGrassmannian d)} (G : Set _) :
      CobordismCategorySanity.IsGaussLift (StrictLift.liftGraph θ G) :=
    fun _ hz ↦ ⟨congrFun hz.2 0, fun n ↦ congrFun hz.2 (n + 1)⟩
  obtain ⟨W', ⟨hW, hW'⟩, hu⟩ := CobordismCategorySanity.existsUnique_lift_bordism θ (hl _) (hl _) W
  obtain ⟨f, hf, rfl⟩ := exists_strictBordism_eq W' fun z hz ↦ funext fun n ↦ by
    cases n with
    | zero => exact (hW z hz).1
    | succ n => exact (hW z hz).2 n
  exact ⟨⟨f, hf⟩, hW', fun g hg ↦ Subtype.ext (Cobordism.ext
    (StrictLift.liftGraph_injective (congrArg Bordism.graph (hu _ ⟨hl _, hg⟩))))⟩

omit [NeZero d] in
/-- A morphism is an identity or a bordism. -/
theorem eqToHom_or_bordism {A A' : CobObj (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d 0}
    (g : A ⟶ A') : (∃ e : A = A', g = eqToHom e) ∨ ∃ W : Bordism A A', g = CobHom.bordism W := by
  cases g with
  | id => exact .inl ⟨rfl, rfl⟩
  | bordism W => exact .inr ⟨W, rfl⟩

/-- **The cobordism category of the bundle `θ^*γ_d`, without parameters, is that of the embedded
cobordisms** whose lifts through the frame replacement of `θ` are constant near the walls. -/
theorem isIso_frameFunctor : (frameFunctor θ).IsIso where
  faithful := ⟨fun {x y} f g h ↦ by
    obtain ⟨x⟩ := x
    obtain ⟨y⟩ := y
    obtain ⟨f : x ⟶ y, hf⟩ := f
    obtain ⟨g : x ⟶ y, hg⟩ := g
    refine WideSubcategory.hom_ext _ (?_ : f = g)
    cases f with
    | id =>
      cases g with
      | id => rfl
      | cobordism g => exact absurd g.time_lt (lt_irrefl _)
    | cobordism f =>
      cases g with
      | id => exact absurd f.time_lt (lt_irrefl _)
      | cobordism g =>
        exact congrArg Hom.cobordism (congrArg Subtype.val ((existsUnique_cobordism θ _).unique
          (y₁ := ⟨f, collaredLifts_cobordism_iff.1 hf⟩)
          (y₂ := ⟨g, collaredLifts_cobordism_iff.1 hg⟩) (CobHom.bordism.inj h) rfl))⟩
  full := ⟨fun {x y} g ↦ by
    rcases eqToHom_or_bordism θ g with ⟨e, rfl⟩ | ⟨W, rfl⟩
    · obtain rfl := (bijective_obj_frameFunctor θ).1 e
      exact ⟨𝟙 x, (frameFunctor θ).map_id x⟩
    · obtain ⟨f, hf, -⟩ := existsUnique_cobordism θ W
      exact ⟨⟨Hom.cobordism f.1, .cobordism f.2⟩, congrArg CobHom.bordism hf⟩⟩
  bijective_obj := bijective_obj_frameFunctor θ

end ComparisonTheorems.CobordismCategory
