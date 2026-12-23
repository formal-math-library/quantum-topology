import Canon.FactorizationHomology.Coefficient.Sanity
import Canon.CategoryTheory.Monoidal.Module.MomentMap
import Canon.FactorizationHomology.MarkedPointModule
import Canon.Lemmas.FactorizationHomology.AttachmentGauge
import Canon.Lemmas.FactorizationHomology.ChartIsotopy
import Canon.Lemmas.FactorizationHomology.InteriorMembers
import Canon.Lemmas.FactorizationHomology.MarkedLift
import Canon.Lemmas.FactorizationHomology.MarkedTurn
import Canon.Lemmas.FactorizationHomology.PunctureLoop
import Canon.Lemmas.FactorizationHomology.ZeroAlgebraTriangle
import Canon.Lemmas.FactorizationHomology.ZeroRingDisks
import Canon.Lemmas.InfinityCat.ColimitUnique
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.OperadicNerveColimit
import Canon.Lemmas.InfinityCat.OperadicNerveDegenerate
import Canon.Lemmas.InfinityCat.OperadicNervePaths
import Canon.Lemmas.InfinityCat.VertexExtensionSlice
import Canon.FactorizationHomology.MarkedPointSurface.Sanity
import Canon.FactorizationHomology.MarkedSurface.Sanity
import Canon.Lemmas.PrOperad.Cells
import Canon.Lemmas.PrOperad.Object
import Canon.PrTensor.MonodromyCells.Sanity
import Canon.PrTensor.OperadObject.Sanity
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.FunctorCategory

/-!
# Tests for braided module categories at a marked point

* The standard cells of the action and the loop of a disc around the centre all have lifts with
  the first plane marked, and only one each; so the coefficients of a map on marked surfaces are
  well defined and determine the monodromy.
* The loop starts and ends at the attaching embedding, keeps the centre in place and at the time
  `5/12` has the disc straight below the centre: it runs clockwise, also in the cells of a
  marked point module, where the angle of the disc changes by `-2π`, minus twice that of a
  braiding, as (3.1) asks.
* A chart is an edge from the marked plane to the surface marked at its centre over the chart;
  the identity chart gives the marked plane, the translated one another marked surface.
* An embedding of the plane has a lift exactly when it fixes the origin; an embedding that
  misses the marked point is no edge; families without members have no first plane to mark.
* Forgetting the marks of unmarked surfaces changes nothing and keeps the map to pointed sets.
* The turn is the counterclockwise rotation loop of the twist, a group in the time with period
  `1`.  Its cell in a balanced module is clockwise; run so, it undoes the loop of the twist,
  carries the attached disc round like the loop and, after a disc is attached, is homotopic to
  the turns of both followed by the loop, which is (3.6).
* A value isomorphic to the action on the attaching embedding can be changed into the action by a
  natural equivalence, so asking for the functors themselves is a normalisation.
* The pushforward exists along every chart and is unique and natural; along charts with the same
  centre it is the same functor up to isomorphism.  Along the identity chart it is the identity of
  the module, and along every embedding of the plane that fixes the origin isomorphic to it.
* The two triangles that multiply discs beside the marked plane and forget it exist, are
  determined, have one long edge and cannot be exchanged; a map that sends them to those of a
  tensor product determines this tensor product and sends the forgettings to the projections.
* Two factorization homologies that agree on marked discs have equivalent values at every small
  marked surface, each a single category.
* A constant map gives no marked point module and does not multiply discs beside the marked plane;
  its pushforwards are identities.
* Over the zero ring the zero algebra, marks forgotten, is a marked point module and a
  factorization homology with these coefficients.  A map with given balanced coefficients over
  any ring is part of what `nonempty_end_linearEquiv_reduction` asserts.  Dropping the
  members with a boundary point leaves the discs alone, but gives no factorization homology.
* The nine cells beside the marked plane share exactly the faces that their table of twelve
  nodes allows.  Every module category, with any loop and turn, has values that share these
  faces; a symmetric monoidal map with these values that is an algebra on the discs is a marked
  point module exactly when the loop goes to the monodromy, and it sends the turn to the
  balancing exactly when the turn goes to its cell.  The representations of `ℚˣ` with monodromy
  and balancing `2` are such data over a field, and with the trivial balancing (3.6) fails.
* The zero category is a braided module category over itself.  The zero algebra, marks forgotten,
  sends the cells of the marked plane to this module, multiplies discs beside it by the tensor
  product and pushes it forward along every chart, but
  over a nontrivial ring it gives no marked point module: the empty family has to go to the
  category of modules, which is then not zero.
-/

namespace FactorizationHomology.MarkedPointModuleSanity

universe u w

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite
open InfinityCat InfinityCat.OperadicNerve

noncomputable section

open MarkedPointSurface Mkd2Op Mfld2Op IncreasingMap

section Geometry

/-- The origin of the plane. -/
abbrev origin : Surface.plane.{u} false := ModelDisk.ofPlane 0

theorem not_isBoundaryPoint_origin :
    ¬ (Surface.plane.{u} false).corners.IsBoundaryPoint origin :=
  ModelDisk.not_isBoundaryPoint_orthant_empty _

/-- The origins of one plane. -/
def points₁ : Points (Mfld2Op.single (Surface.plane.{u} false)) :=
  ⟨fun _ => origin, fun _ => not_isBoundaryPoint_origin⟩

/-- The origins of two planes. -/
def origins₂ (i : Fin 2) : (withDisk (Surface.plane.{u} false)).2 i :=
  match i with
  | 0 => origin
  | 1 => origin

/-- The origins of three planes. -/
def origins₃ (i : Fin 3) : (withTwoDisks (Surface.plane.{u} false)).2 i :=
  match i with
  | 0 => origin
  | 1 => origin
  | 2 => origin

/-- The origins of two planes. -/
def points₂ : Points (withDisk (Surface.plane.{u} false)) :=
  ⟨origins₂, fun i => by fin_cases i <;> exact not_isBoundaryPoint_origin⟩

/-- The origins of three planes. -/
def points₃ : Points (withTwoDisks (Surface.plane.{u} false)) :=
  ⟨origins₃, fun i => by fin_cases i <;> exact not_isBoundaryPoint_origin⟩

theorem isFirstMarked₁ : IsFirstMarked (markFam points₁.{u}) := fun i => by
  fin_cases i; rfl

theorem isFirstMarked₂ : IsFirstMarked (markFam points₂.{u}) := fun i => by
  fin_cases i <;> rfl

theorem isFirstMarked₃ : IsFirstMarked (markFam points₃.{u}) := fun i => by
  fin_cases i <;> rfl

theorem planeProd_origin {a b : IncreasingMap} (ha : a 0 = 0) (hb : b 0 = 0) :
    (Surface.forget false).map (Surface.planeProd.{u} a b) origin = origin := by
  refine (ModelDisk.ofPlane_toPlane _).symm.trans (congrArg ModelDisk.ofPlane ?_)
  refine (Surface.toPlane_forget_map_planeProd _ _ _).trans ?_
  rw [ModelDisk.toPlane_ofPlane]
  ext i
  fin_cases i <;> simp [PlaneMap.prod, ha, hb]

theorem push_origin {β : IncreasingMap} (hβ : β.FixesNonpos) :
    (Surface.forget false).map (Surface.push (𝟙 (Surface.plane.{u} false))
      Surface.isProperAtEnd_id β hβ) origin = origin := by
  rw [Surface.push_id_collar β hβ]
  exact planeProd_origin (hβ 0 le_rfl) rfl

theorem id_origin : (Surface.forget false).map (𝟙 (Surface.plane.{u} false)) origin = origin :=
  (Surface.forget false).map_id_apply _ _

theorem fixesFirst_attachHom : FixesFirst points₂.{u} points₁
    (attachHom (𝟙 (Surface.plane.{u} false)) Surface.isProperAtEnd_id) := fun i hi => by
  obtain rfl : i = 0 := Fin.ext hi
  exact ⟨0, _, rfl, rfl, push_origin fixesNonpos_squeeze⟩

theorem fixesFirst_attachMulHom : FixesFirst points₃.{u} points₂
    (attachMulHom (Surface.plane.{u} false)) := fun i hi => by
  obtain rfl : i = 0 := Fin.ext hi
  exact ⟨0, _, rfl, rfl, id_origin⟩

theorem fixesFirst_attachLeftHom : FixesFirst points₃.{u} points₂
    (attachLeftHom (𝟙 (Surface.plane.{u} false)) Surface.isProperAtEnd_id) := fun i hi => by
  obtain rfl : i = 0 := Fin.ext hi
  exact ⟨0, _, rfl, rfl, push_origin fixesNonpos_squeeze⟩

theorem fixesFirst_besideDiskHom : FixesFirst points₁.{u} points₂
    (besideDiskHom (Surface.plane.{u} false)) := fun i hi => by
  obtain rfl : i = 0 := Fin.ext hi
  exact ⟨0, _, rfl, rfl, id_origin⟩

theorem fixesFirst_attachAssocPath (t : unitInterval) : FixesFirst points₃.{u} points₁
    (attachAssocPath (𝟙 (Surface.plane.{u} false)) Surface.isProperAtEnd_id t) := fun i hi => by
  obtain rfl : i = 0 := Fin.ext hi
  exact ⟨0, _, rfl, rfl,
    push_origin (fixesNonpos_squeeze.mix (fixesNonpos_squeeze.comp fixesNonpos_squeeze) t)⟩

theorem fixesFirst_attachUnitPath (t : unitInterval) : FixesFirst points₁.{u} points₁
    (attachUnitPath (𝟙 (Surface.plane.{u} false)) Surface.isProperAtEnd_id t) := fun i hi => by
  obtain rfl : i = 0 := Fin.ext hi
  exact ⟨0, _, rfl, rfl, push_origin (fixesNonpos_id.mix fixesNonpos_squeeze t)⟩

/-- The loop keeps the centre in place. -/
theorem fixesFirst_centreLoop (t : ℝ) : FixesFirst points₂.{u} points₁ (centreLoop t) :=
    fun i hi => by
  obtain rfl : i = 0 := Fin.ext hi
  refine ⟨0, _, rfl, rfl, planeProd_origin ?_ ?_⟩ <;>
    simp [mix_apply, fixesNonpos_squeeze 0 le_rfl, bounded_zero]

/-- At the time `5/12` the disc is straight below the centre: the loop runs clockwise. -/
theorem centreLoop_quarter :
    ∃ f : Surface.plane.{u} false ⟶ Surface.plane.{u} false,
      (centreLoop.{u} (5 / 12)).1 1 = Sum.inr ⟨0, f⟩ ∧
        ModelDisk.toPlane ((Surface.forget false).map f origin) = !₂[0, -4] := by
  refine ⟨_, rfl, ?_⟩
  have hs := LoopTime.shrink_of_mem (t := 5 / 12) (by norm_num) (by norm_num)
  have ha : LoopTime.angle (5 / 12) = Real.pi / 2 := by
    rw [LoopTime.angle_of_mem (by norm_num) (by norm_num)]
    ring
  refine (Surface.toPlane_forget_map_planeProd _ _ _).trans ?_
  rw [ModelDisk.toPlane_ofPlane]
  ext i
  fin_cases i <;> simp [PlaneMap.prod, hs, ha, mix_one, boxAround, bounded_zero]

/-- The loop is not constant. -/
theorem centreLoop_quarter_ne : centreLoop.{u} (5 / 12) ≠ centreLoop 0 := fun h => by
  obtain ⟨f, hf, hf'⟩ := centreLoop_quarter.{u}
  have h₁ := congrArg (fun F => F.1 (1 : Fin 2)) h
  rw [hf] at h₁
  obtain ⟨-, he⟩ := Sigma.mk.inj (Sum.inr.inj h₁)
  rw [eq_of_heq he] at hf'
  have h₂ := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hf'
  erw [Surface.toPlane_forget_map_planeProd] at h₂
  simp [PlaneMap.prod, LoopTime.shrink_of_le le_rfl,
    LoopTime.angle_of_le (show (0 : ℝ) ≤ 1 / 3 by norm_num), mix_zero] at h₂

/-- The cells that define a marked point module have lifts. -/
theorem exists_lifts :
    (∃ x, IsFirstMarkedLift x (OperadicNerve.triangle (attachMulHom (Surface.plane.{u} false))
        (attachHom _ Surface.isProperAtEnd_id) (Path.refl _))) ∧
      (∃ x, IsFirstMarkedLift x (OperadicNerve.triangle
        (attachLeftHom (𝟙 (Surface.plane.{u} false)) Surface.isProperAtEnd_id)
        (attachHom _ Surface.isProperAtEnd_id) (Path.refl _))) ∧
      (∃ x, IsFirstMarkedLift x (OperadicNerve.homotopy
        (attachAssocPath (𝟙 (Surface.plane.{u} false)) Surface.isProperAtEnd_id))) ∧
      (∃ x, IsFirstMarkedLift x (OperadicNerve.triangle (besideDiskHom (Surface.plane.{u} false))
        (attachHom _ Surface.isProperAtEnd_id) (Path.refl _))) ∧
      (∃ x, IsFirstMarkedLift x (OperadicNerve.homotopy
        (attachUnitPath (𝟙 (Surface.plane.{u} false)) Surface.isProperAtEnd_id))) ∧
      ∃ γ : Path (attachHom (𝟙 (Surface.plane.{u} false)) Surface.isProperAtEnd_id)
          (attachHom _ Surface.isProperAtEnd_id),
        (∀ t, γ t = centreLoop t) ∧ ∃ x, IsFirstMarkedLift x (OperadicNerve.homotopy γ) :=
  ⟨exists_isFirstMarkedLift_triangle (by decide) (by decide) isFirstMarked₃ isFirstMarked₂
      isFirstMarked₁ _ fixesFirst_attachMulHom fixesFirst_attachHom
      fun _ => fixesFirst_attachMulHom.comp fixesFirst_attachHom,
    exists_isFirstMarkedLift_triangle (by decide) (by decide) isFirstMarked₃ isFirstMarked₂
      isFirstMarked₁ _ fixesFirst_attachLeftHom fixesFirst_attachHom
      fun _ => fixesFirst_attachLeftHom.comp fixesFirst_attachHom,
    exists_isFirstMarkedLift_homotopy (by decide) (by decide) isFirstMarked₃ isFirstMarked₁ _
      fixesFirst_attachAssocPath,
    exists_isFirstMarkedLift_triangle (by decide) (by decide) isFirstMarked₁ isFirstMarked₂
      isFirstMarked₁ _ fixesFirst_besideDiskHom fixesFirst_attachHom
      fun _ => fixesFirst_besideDiskHom.comp fixesFirst_attachHom,
    exists_isFirstMarkedLift_homotopy (by decide) (by decide) isFirstMarked₁ isFirstMarked₁ _
      fixesFirst_attachUnitPath,
    { toFun := fun t : unitInterval => centreLoop t
      continuous_toFun := continuous_centreLoop
      source' := centreLoop_zero
      target' := centreLoop_one },
    fun _ => rfl,
    exists_isFirstMarkedLift_homotopy (by decide) (by decide) isFirstMarked₂ isFirstMarked₁ _
      fun t => fixesFirst_centreLoop t⟩

/-- The cells of the marked plane exist, and their loop lies over a path of embeddings that has
the disc straight below the centre at the time `5/12`. -/
theorem markedPlaneCells_clockwise :
    (∃ t l a u₂ u' x : (Mkd2Op.{u + 1}).1 _⦋2⦌, AreMarkedPlaneCells t l a u₂ u' x) ∧
      ∀ {t l a u₂ u' x : (Mkd2Op.{u + 1}).1 _⦋2⦌}, AreMarkedPlaneCells t l a u₂ u' x →
        ∀ γ : Path (attachHom (𝟙 (Surface.plane.{u + 1} false)) Surface.isProperAtEnd_id)
            (attachHom _ Surface.isProperAtEnd_id),
          IsFirstMarkedLift x (OperadicNerve.homotopy γ) →
            ∃ f : Surface.plane.{u + 1} false ⟶ Surface.plane.{u + 1} false,
              (γ ⟨5 / 12, by norm_num, by norm_num⟩).1 1 = Sum.inr ⟨0, f⟩ ∧
                ModelDisk.toPlane ((Surface.forget false).map f origin) = !₂[0, -4] := by
  obtain ⟨⟨t, ht⟩, ⟨l, hl⟩, ⟨a, ha⟩, ⟨u₂, hu₂⟩, ⟨u', hu⟩, δ, hδ, x, hx⟩ := exists_lifts.{u + 1}
  refine ⟨⟨t, l, a, u₂, u', x, ht, hl, ha, hu₂, hu, δ, hδ, hx⟩, ?_⟩
  rintro t l a u₂ u' x ⟨-, -, -, -, -, δ, hδ, hx⟩ γ hγ
  obtain rfl := OperadicNerve.homotopy_injective (hγ.1.symm.trans hx.1)
  rw [hδ]
  exact centreLoop_quarter

/-- The family of surfaces with no marked point. -/
abbrev unmarkFam (X : SurfaceFamilies.{u}) : Families.{u} :=
  (famFunctor (U' := forget.{u}) (hC' := MarkedPointSurface.continuous_comp.{u})
    (hC := Surface.continuous_comp.{u} false) unmarkedFunctor).obj X

/-- The morphism from the marked plane and a plane to the plane that forgets the marked one. -/
def forgetMarkedHom :
    markFam points₂.{u} ⟶ unmarkFam (Fam.singleObj _ _ (Surface.plane false)) :=
  ⟨fun (i : Fin 2) => match i with
      | 0 => Sum.inl PUnit.unit
      | 1 => Sum.inr ⟨⟨0, by decide⟩, 𝟙 _, fun _ => iff_of_false (Finset.notMem_empty _)
          (Finset.notMem_empty _)⟩,
    fun _ _ f _ => Surface.injective_forget_false_map f.1,
    fun i i' j f f' hne h h' => by
      fin_cases i <;> fin_cases i' <;> first
        | exact absurd rfl hne
        | exact absurd h Sum.inl_ne_inr
        | exact absurd h' Sum.inl_ne_inr⟩

/-- The morphism from the marked plane and two planes to the planes that forgets the marked
one. -/
def forgetMarkedHom₂ : markFam points₃.{u} ⟶ unmarkFam (Fam.copies _ _ 2 (Surface.plane false)) :=
  ⟨fun (i : Fin 3) => match i with
      | 0 => Sum.inl PUnit.unit
      | 1 => Sum.inr ⟨⟨0, by decide⟩, 𝟙 _, fun _ => iff_of_false (Finset.notMem_empty _)
          (Finset.notMem_empty _)⟩
      | 2 => Sum.inr ⟨⟨1, by decide⟩, 𝟙 _, fun _ => iff_of_false (Finset.notMem_empty _)
          (Finset.notMem_empty _)⟩,
    fun _ _ f _ => Surface.injective_forget_false_map f.1,
    fun i i' j f f' hne h h' => by
      fin_cases i <;> fin_cases i' <;> first
        | exact absurd rfl hne
        | exact absurd h Sum.inl_ne_inr
        | exact absurd h' Sum.inl_ne_inr
        | exact absurd ((congrArg Sigma.fst (Sum.inr.inj h)).trans
            (congrArg Sigma.fst (Sum.inr.inj h')).symm) (show (0 : Fin 2) ≠ 1 by decide)
        | exact absurd ((congrArg Sigma.fst (Sum.inr.inj h)).trans
            (congrArg Sigma.fst (Sum.inr.inj h')).symm) (show (1 : Fin 2) ≠ 0 by decide)⟩

/-- The cells that multiply two discs beside the marked plane have lifts, with the plane marked
until it is forgotten. -/
theorem exists_mulBeside_lifts :
    (∃ x, IsFirstMarkedLiftUpTo 2 x (OperadicNerve.triangle
        (attachMulHom (Surface.plane.{u + 1} false))
        (Fam.memberHom (withDisk (Surface.plane false)) 1)
        (Path.refl _))) ∧
      ∃ x, IsFirstMarkedLiftUpTo 1 x (OperadicNerve.triangle
        (forgetFirstHom (Surface.plane.{u + 1} false))
        (Disk2Op.PlanesEmbedding.toHom Disk2Op.mulMap) (Path.refl _)) := by
  refine ⟨⟨⟨OperadicNerve.triangle (markHom fixesFirst_attachMulHom (by decide)) forgetMarkedHom
      (Path.refl _), triangle_mem _ (coversMarks_markHom _ _)
        (coversMarks_of_marks_eq_empty _ fun _ => rfl)
        (coversMarks_of_marks_eq_empty _ fun _ => rfl)⟩, ?_, fun v i => ?_, fun v hv => ?_⟩,
    ⟨OperadicNerve.triangle forgetMarkedHom₂
      ((famFunctor (U' := forget) (hC' := MarkedPointSurface.continuous_comp)
        (hC := Surface.continuous_comp false) unmarkedFunctor).map
        (Disk2Op.PlanesEmbedding.toHom Disk2Op.mulMap)) (Path.refl _),
      triangle_mem _ (coversMarks_of_marks_eq_empty _ fun _ => rfl)
        (coversMarks_of_marks_eq_empty _ fun _ => rfl)
        (coversMarks_of_marks_eq_empty _ fun _ => rfl)⟩, ?_, fun v i => ?_, fun v hv => ?_⟩
  · have hg : (famFunctor (hC' := Surface.continuous_comp.{u + 1} false) forgetMarksFunctor).map
        forgetMarkedHom = Fam.memberHom (withDisk (Surface.plane false)) 1 :=
      Subtype.ext (funext fun i => by fin_cases i <;> rfl)
    exact (nerveMap_triangle continuous_val _ _ _).trans (OperadicNerve.triangle_congr
      (famFunctor_map_markHom _ _) hg fun _ => ((famFunctor _).map_comp _ _).trans
        (congrArg₂ (fun a b => a ≫ b) (famFunctor_map_markHom _ _) hg))
  · obtain ⟨j, rfl⟩ : ∃ j, v = SimplexCategory.const ⦋0⦌ ⦋2⦌ j :=
      ⟨_, SimplexCategory.eq_const_of_zero v⟩
    fin_cases j <;> fin_cases i <;> rfl
  · obtain ⟨j, rfl⟩ : ∃ j, v = SimplexCategory.const ⦋0⦌ ⦋2⦌ j :=
      ⟨_, SimplexCategory.eq_const_of_zero v⟩
    fin_cases j
    exacts [Nat.succ_pos _, Nat.succ_pos _, absurd hv (lt_irrefl 2)]
  · have hf : (famFunctor (hC' := Surface.continuous_comp.{u + 1} false) forgetMarksFunctor).map
        forgetMarkedHom₂ = forgetFirstHom (Surface.plane false) :=
      Subtype.ext (funext fun i => by fin_cases i <;> rfl)
    have hg : (famFunctor (hC' := Surface.continuous_comp.{u + 1} false) forgetMarksFunctor).map
        ((famFunctor (U' := forget) (hC' := MarkedPointSurface.continuous_comp)
          (hC := Surface.continuous_comp false) unmarkedFunctor).map
          (Disk2Op.PlanesEmbedding.toHom Disk2Op.mulMap)) =
        Disk2Op.PlanesEmbedding.toHom Disk2Op.mulMap :=
      Subtype.ext (funext fun i => by fin_cases i <;> rfl)
    exact (nerveMap_triangle continuous_val _ _ _).trans (OperadicNerve.triangle_congr hf hg
      fun _ => ((famFunctor _).map_comp _ _).trans (congrArg₂ (fun a b => a ≫ b) hf hg))
  · obtain ⟨j, rfl⟩ : ∃ j, v = SimplexCategory.const ⦋0⦌ ⦋2⦌ j :=
      ⟨_, SimplexCategory.eq_const_of_zero v⟩
    fin_cases j <;> fin_cases i <;> rfl
  · obtain ⟨j, rfl⟩ : ∃ j, v = SimplexCategory.const ⦋0⦌ ⦋2⦌ j :=
      ⟨_, SimplexCategory.eq_const_of_zero v⟩
    fin_cases j
    exacts [Nat.succ_pos _, absurd hv (lt_irrefl 1), absurd hv (Nat.not_lt.2 one_le_two)]

/-- `a` is a continuous angle of the nonzero vectors `v`. -/
def IsAngle (v : unitInterval → EuclideanSpace ℝ (Fin 2)) (a : unitInterval → ℝ) : Prop :=
  Continuous a ∧ ∀ t, ∃ r : ℝ, 0 < r ∧ v t = r • !₂[Real.cos (a t), Real.sin (a t)]

/-- Two continuous angles of the same vectors differ by a constant. -/
theorem IsAngle.sub_eq {v : unitInterval → EuclideanSpace ℝ (Fin 2)} {a b : unitInterval → ℝ}
    (ha : IsAngle v a) (hb : IsAngle v b) : a 1 - a 0 = b 1 - b 0 := by
  have hcos : ∀ t, Real.cos (a t - b t) = 1 := fun t => by
    obtain ⟨r, hr, h⟩ := ha.2 t
    obtain ⟨r', hr', h'⟩ := hb.2 t
    have h₀ := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) (h.symm.trans h')
    have h₁ := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) (h.symm.trans h')
    simp at h₀ h₁
    have hsq : r ^ 2 = r' ^ 2 := by
      linear_combination (r * Real.cos (a t) + r' * Real.cos (b t)) * h₀ +
        (r * Real.sin (a t) + r' * Real.sin (b t)) * h₁ -
        r ^ 2 * Real.cos_sq_add_sin_sq (a t) + r' ^ 2 * Real.cos_sq_add_sin_sq (b t)
    obtain rfl : r = r' := by nlinarith [(sq_eq_sq₀ hr.le hr'.le).1 hsq]
    rw [Real.cos_sub, mul_left_cancel₀ hr.ne' h₀, mul_left_cancel₀ hr.ne' h₁, ← sq, ← sq]
    exact Real.cos_sq_add_sin_sq _
  have hc : Continuous fun t => a t - b t := ha.1.sub hb.1
  by_contra hne
  have hd : a 0 - b 0 ≠ a 1 - b 1 := fun e => hne (by linarith)
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).1 (hcos 0)
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 (hcos 1)
  have hπ := Real.pi_pos
  rcases lt_or_gt_of_ne hd with hl | hl
  · have hmn : (m : ℝ) + 1 ≤ n := by
      have hmn' : (m : ℝ) < n := by nlinarith
      exact_mod_cast Int.add_one_le_iff.2 (Int.cast_lt.1 hmn')
    obtain ⟨t, ht⟩ := intermediate_value_univ (0 : unitInterval) 1 hc
      (⟨by linarith, by nlinarith⟩ : a 0 - b 0 + Real.pi ∈ Set.Icc _ _)
    have := hcos t
    rw [show a t - b t = a 0 - b 0 + Real.pi from ht, Real.cos_add_pi, hcos 0] at this
    linarith
  · have hmn : (n : ℝ) + 1 ≤ m := by
      have hmn' : (n : ℝ) < m := by nlinarith
      exact_mod_cast Int.add_one_le_iff.2 (Int.cast_lt.1 hmn')
    obtain ⟨t, ht⟩ := intermediate_value_univ (1 : unitInterval) 0 hc
      (⟨by linarith, by nlinarith⟩ : a 1 - b 1 + Real.pi ∈ Set.Icc _ _)
    have := hcos t
    rw [show a t - b t = a 1 - b 1 + Real.pi from ht, Real.cos_add_pi, hcos 1] at this
    linarith

/-- The vector from the centre of the marked plane to that of the disc in a morphism from the two
to the plane. -/
def IsCentreVector (F : withDisk (Surface.plane.{u} false) ⟶ single (Surface.plane.{u} false))
    (v : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ f g : Surface.plane.{u} false ⟶ Surface.plane.{u} false,
    F.1 0 = Sum.inr ⟨0, f⟩ ∧ F.1 1 = Sum.inr ⟨0, g⟩ ∧
      v = ModelDisk.toPlane ((Surface.forget false).map g origin) -
        ModelDisk.toPlane ((Surface.forget false).map f origin)

/-- While two discs are braided the vector from the first centre to the second turns by `π`. -/
theorem braid_winding :
    ∃ b, IsAngle (fun t => (Disk2Op.braidIsotopy t).map 1 0 - (Disk2Op.braidIsotopy t).map 0 0) b ∧
      b 1 - b 0 = Real.pi := by
  refine ⟨fun t => Real.pi * (t : ℝ), ⟨continuous_const.mul continuous_subtype_val, fun t =>
    ⟨exp 0 - negExp 0, sub_pos.2 ((negExp_neg 0).trans (exp_pos 0)), ?_⟩⟩, by simp⟩
  refine PiLp.ext fun j => ?_
  fin_cases j <;>
    simp [Disk2Op.braidIsotopy, Disk2Op.turn, Disk2Op.mulMap, Disk2Op.strips,
      Disk2Op.PlanesEmbedding.comp, PlaneMap.rot, PlaneMap.prod] <;> ring

/-- **(3.1).**  However the angle is followed, along the loop of the cells of a marked point
module the vector from the centre to the disc turns by `-2π`: minus twice the turn of a braiding,
as (3.1) asks of a monodromy, which for `A` acting on itself is the inverse double braiding
(`TensorCat.BraidedModuleSanity.regular`). -/
theorem loop_winding_eq_neg_two_braid
    {t l a u₂ u' x : (Mkd2Op.{u + 1}).1 _⦋2⦌} (h : AreMarkedPlaneCells t l a u₂ u' x)
    (γ : Path (attachHom (𝟙 (Surface.plane.{u + 1} false)) Surface.isProperAtEnd_id)
      (attachHom _ Surface.isProperAtEnd_id))
    (hγ : IsFirstMarkedLift x (OperadicNerve.homotopy γ)) :
    (∃ v α, (∀ s, IsCentreVector (γ s) (v s)) ∧ IsAngle v α) ∧
      ∀ v α b, (∀ s, IsCentreVector (γ s) (v s)) → IsAngle v α →
        IsAngle (fun s => (Disk2Op.braidIsotopy s).map 1 0 - (Disk2Op.braidIsotopy s).map 0 0) b →
          α 1 - α 0 = -2 * (b 1 - b 0) := by
  obtain ⟨-, -, -, -, -, δ, hδ, hx⟩ := h
  obtain rfl := OperadicNerve.homotopy_injective (hγ.1.symm.trans hx.1)
  let v₀ : unitInterval → EuclideanSpace ℝ (Fin 2) := fun s =>
    !₂[(1 - (LoopTime.shrink s : ℝ)) * beyond 0 + LoopTime.shrink s * 4 +
        (4 * Real.cos (LoopTime.angle s) - 4), -(4 * Real.sin (LoopTime.angle s))]
  have hv₀ : ∀ s, IsCentreVector (γ s) (v₀ s) := fun s => by
    rw [hδ]
    refine ⟨_, _, rfl, rfl, ?_⟩
    erw [Surface.toPlane_forget_map_planeProd, Surface.toPlane_forget_map_planeProd]
    refine PiLp.ext fun j => ?_
    fin_cases j <;>
      simp [v₀, PlaneMap.prod, ModelDisk.toPlane_ofPlane, squeeze_of_nonpos, bounded_zero,
        boxAround]
  have ha₀ : IsAngle v₀ fun s => -LoopTime.angle s := by
    refine ⟨(LoopTime.continuous_angle.comp continuous_subtype_val).neg, fun s =>
      ⟨(1 - (LoopTime.shrink s : ℝ)) * beyond 0 + LoopTime.shrink s * 4, ?_, ?_⟩⟩
    · nlinarith [two_lt_beyond 0, (LoopTime.shrink (s : ℝ)).2.1, (LoopTime.shrink (s : ℝ)).2.2]
    · refine PiLp.ext fun j => ?_
      rcases LoopTime.shrink_eq_one_or (s : ℝ) with hs | ⟨hc, hn⟩
      · fin_cases j <;> simp [v₀, hs]
      · fin_cases j <;> simp [v₀, hc, hn]
  refine ⟨⟨v₀, _, hv₀, ha₀⟩, fun v α b hv hα hb => ?_⟩
  obtain rfl : v = v₀ := funext fun s => by
    obtain ⟨f, g, hf, hg, e⟩ := hv s
    obtain ⟨f', g', hf', hg', e'⟩ := hv₀ s
    obtain rfl := eq_of_heq (Sigma.mk.inj (Sum.inr.inj (hf.symm.trans hf'))).2
    obtain rfl := eq_of_heq (Sigma.mk.inj (Sum.inr.inj (hg.symm.trans hg'))).2
    exact e.trans e'.symm
  obtain ⟨b₀, hb₀, hπ⟩ := braid_winding
  rw [hα.sub_eq ha₀, hb.sub_eq hb₀, hπ]
  simp [LoopTime.angle_of_le, LoopTime.angle_of_ge (show (2 : ℝ) / 3 ≤ 1 by norm_num)]

/-- With the plane marked at all three vertices this is a lift with the first plane marked. -/
theorem isFirstMarkedLiftUpTo_three_iff (x : (Mkd2Op.{u}).1 _⦋2⦌)
    (y : (Mfld2Op.{u} false).1 _⦋2⦌) : IsFirstMarkedLiftUpTo 3 x y ↔ IsFirstMarkedLift x y :=
  ⟨fun h => ⟨h.1, fun v i => (h.2.1 v i).trans (if_congr
      (and_iff_left (v.toOrderHom 0).isLt) rfl rfl), fun v => h.2.2 v (v.toOrderHom 0).isLt⟩,
    fun h => ⟨h.1, fun v i => (h.2.1 v i).trans (if_congr
      (and_iff_left (v.toOrderHom 0).isLt).symm rfl rfl), fun v _ => h.2.2 v⟩⟩

/-- A simplex has at most one lift. -/
theorem isFirstMarkedLift_unique {x x' : (Mkd2Op.{u}).1 _⦋2⦌}
    {y : (Mfld2Op.{u} false).1 _⦋2⦌} (h : IsFirstMarkedLift x y)
    (h' : IsFirstMarkedLift x' y) : x = x' :=
  h.unique h'

/-- A simplex has at most one lift with the plane marked until it is forgotten. -/
theorem isFirstMarkedLiftUpTo_unique {n : ℕ} {x x' : (Mkd2Op.{u}).1 _⦋2⦌}
    {y : (Mfld2Op.{u} false).1 _⦋2⦌} (h : IsFirstMarkedLiftUpTo n x y)
    (h' : IsFirstMarkedLiftUpTo n x' y) : x = x' := by
  refine Subtype.ext (@CoherentNerve.eq_of_comp_eq _ _ _ _ _ _ _ _ _ _
    (fun A B => mono_toSSet_map_famFunctor A B) _ _ (funext fun i => ?_) (h.1.trans h'.1.symm))
  obtain ⟨⟨i⟩⟩ := i
  have e := congrArg (fun z : (OperadicNerve (Surface.forget.{u} false)
    (Surface.continuous_comp.{u} false)) _⦋2⦌ => z.obj ⟨⟨i⟩⟩) (h.1.trans h'.1.symm)
  have key : ∀ {A B : Families.{u}} {G : ℕ → MarkedPointSurface.{u}}, A.1 = B.1 →
      (∀ a, A.2 a = G a.val) → (∀ b, B.2 b = G b.val) → A = B := by
    rintro ⟨k, A⟩ ⟨k', B⟩ G (rfl : k = k') hA hB
    obtain rfl : A = B := funext fun a => (hA a).trans (hB a).symm
    rfl
  exact key (congrArg (fun z : SurfaceFamilies.{u} => z.1) e)
    (G := fun a => if a = 0 ∧ i.val < n then markedPlane else plane)
    (h.2.1 (SimplexCategory.const ⦋0⦌ ⦋2⦌ i)) (h'.2.1 (SimplexCategory.const ⦋0⦌ ⦋2⦌ i))

/-- **Example.**  The square that forgets the marked plane and multiplies the planes beside it
has its two triangles of marked surfaces. -/
theorem exists_isMulBesideLifts : ∃ x y, IsMulBesideLifts.{u} x y :=
  let ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := exists_mulBeside_lifts.{u}
  ⟨x, y, hx, hy⟩

/-- The two triangles are determined. -/
theorem isMulBesideLifts_unique {x y x' y' : (Mkd2Op.{u + 1}).1 _⦋2⦌}
    (h : IsMulBesideLifts x y) (h' : IsMulBesideLifts x' y') : x = x' ∧ y = y' :=
  ⟨isFirstMarkedLiftUpTo_unique h.1 h'.1, isFirstMarkedLiftUpTo_unique h.2 h'.2⟩

/-- **Value.**  The square commutes: forgetting the marked plane after multiplying the planes
beside it is the same morphism of marked surfaces as multiplying after forgetting it. -/
theorem isMulBesideLifts_long_edge {x y : (Mkd2Op.{u + 1}).1 _⦋2⦌} (h : IsMulBesideLifts x y) :
    (Mkd2Op.{u + 1}).1.δ 1 x = (Mkd2Op.{u + 1}).1.δ 1 y := by
  have e : forgetMarks.app _ ((Mkd2Op.{u + 1}).1.δ 1 x) =
      forgetMarks.app _ ((Mkd2Op.{u + 1}).1.δ 1 y) := by
    rw [SSet.δ_naturality_apply, SSet.δ_naturality_apply, h.1.1, h.2.1]
    exact (δ_one_triangle _ _ _).trans ((congrArg OperadicNerve.edge
      (attachMulHom_comp_forget _)).trans (δ_one_triangle _ _ _).symm)
  refine Subtype.ext (@CoherentNerve.eq_of_comp_eq _ _ _ _ _ _ _ _ _ _
    (fun A B => mono_toSSet_map_famFunctor A B) _ _ (funext fun i => ?_) e)
  obtain ⟨⟨i⟩⟩ := i
  have key : ∀ {A B : Families.{u + 1}} {G : ℕ → MarkedPointSurface.{u + 1}}, A.1 = B.1 →
      (∀ a, A.2 a = G a.val) → (∀ b, B.2 b = G b.val) → A = B := by
    rintro ⟨n, A⟩ ⟨n', B⟩ G (rfl : n = n') hA hB
    obtain rfl : A = B := funext fun a => (hA a).trans (hB a).symm
    rfl
  have hn := congrArg (fun z : (OperadicNerve (Surface.forget.{u + 1} false)
    (Surface.continuous_comp.{u + 1} false)) _⦋1⦌ => (z.obj ⟨⟨i⟩⟩).1) e
  fin_cases i
  · exact key hn (G := fun a => if a = 0 then markedPlane else plane)
      (fun a => (h.1.2.1 (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) a).trans
        (if_congr (and_iff_left (show (0 : ℕ) < 2 by decide)) rfl rfl))
      (fun a => (h.2.2.1 (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) a).trans
        (if_congr (and_iff_left (show (0 : ℕ) < 1 by decide)) rfl rfl))
  · exact key hn (G := fun _ => plane)
      (fun a => (h.1.2.1 (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) a).trans
        (if_neg fun c => absurd c.2 (show ¬ (2 : ℕ) < 2 by decide)))
      (fun a => (h.2.2.1 (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) a).trans
        (if_neg fun c => absurd c.2 (show ¬ (2 : ℕ) < 1 by decide)))

/-- The first triangle passes the marked plane and one plane, the second two unmarked planes;
so they cannot be exchanged. -/
theorem isMulBesideLifts_middle {x y : (Mkd2Op.{u + 1}).1 _⦋2⦌} (h : IsMulBesideLifts x y) :
    (∀ i, (family ((OperadicNerve _ _).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op x.1)).2 i =
        if i.val = 0 then markedPlane else plane) ∧
      (∀ i, (family ((OperadicNerve _ _).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op y.1)).2 i =
        plane) ∧ ¬ IsMulBesideLifts y x := by
  have hx : ∀ i, (family ((OperadicNerve _ _).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op x.1)).2 i =
      if i.val = 0 then markedPlane else plane := fun i =>
    (h.1.2.1 (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) i).trans (if_congr
      (and_iff_left (show (1 : ℕ) < 2 by decide)) rfl rfl)
  have hy : ∀ i, (family ((OperadicNerve _ _).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op y.1)).2 i =
      plane := fun i =>
    (h.2.2.1 (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) i).trans
      (if_neg fun e => absurd e.2 (show ¬ (1 : ℕ) < 1 by decide))
  refine ⟨hx, hy, fun h' => ?_⟩
  have e : (family ((OperadicNerve _ _).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op y.1)).1 = 2 :=
    congrArg (fun z => (z.obj ⟨⟨1⟩⟩).1) h'.1.1
  have h₀ := (h'.1.2.1 (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) ⟨0, e.symm ▸ Nat.zero_lt_two⟩).trans
    (if_pos ⟨rfl, show (1 : ℕ) < 2 by decide⟩)
  exact absurd (congrArg (fun X : MarkedPointSurface.{u + 1} => X.marks.card)
    ((hy _).symm.trans h₀)) Nat.zero_ne_one

theorem centreTurn_eq_id {t : ℝ} (hc : Real.cos (2 * Real.pi * t) = 1)
    (hs : Real.sin (2 * Real.pi * t) = 0) :
    centreTurn.{u} t = 𝟙 (Mfld2Op.single (Surface.plane.{u} false)) := by
  unfold centreTurn
  rw [Surface.planeRot_eq_id hc hs]
  exact Subtype.ext (funext fun i => by rw [Subsingleton.elim i 0]; rfl)

/-- A quarter of the full turn brings `(1, 0)` to `(0, 1)`: the turn is in the positive sense of
the plane, in which the angle from the first axis to the second is `+π/2`. -/
theorem centreTurn_quarter :
    ∃ f : Surface.plane.{u} false ⟶ Surface.plane.{u} false,
      (centreTurn.{u} (1 / 4)).1 0 = Sum.inr ⟨0, f⟩ ∧
        ModelDisk.toPlane ((Surface.forget false).map f (ModelDisk.ofPlane !₂[1, 0])) =
          !₂[0, 1] := by
  refine ⟨_, rfl, ?_⟩
  have h : 2 * Real.pi * 4⁻¹ = Real.pi / 2 := by ring
  erw [Surface.forget_map_planeHom]
  rw [ModelDisk.toPlane_planeMap]
  ext i
  fin_cases i <;> simp [PlaneMap.rot, h, ModelDisk.toPlane_ofPlane]

/-- The turn is the loop of the plane whose value on a disc algebra is the twist `θ`. -/
theorem centreTurn_eq_rotationIsotopy (t : unitInterval) :
    centreTurn.{u} t = Disk2Op.PlanesEmbedding.toHom.{u} (Disk2Op.rotationIsotopy t) :=
  Subtype.ext (funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
    rfl)

/-- Turns add up. -/
theorem centreTurn_comp (s t : ℝ) :
    centreTurn.{u} s ≫ centreTurn.{u} t = centreTurn (s + t) := by
  have h : Surface.planeRot.{u} (2 * Real.pi * s) ≫ Surface.planeRot (2 * Real.pi * t) =
      Surface.planeRot (2 * Real.pi * (s + t)) := by
    refine Surface.hom_ext_toPlane fun q => ?_
    exact (PlaneMap.rot_rot _ _ q).trans
      (congrArg (fun a => PlaneMap.rot a q) (by ring))
  refine Subtype.ext (funext fun i => ?_)
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
  exact congrArg (fun g : Surface.plane.{u} false ⟶ Surface.plane.{u} false => (Sum.inr ⟨0, g⟩ :
    PUnit.{u + 1} ⊕ (Σ _ : Fin 1, Surface.plane.{u} false ⟶ Surface.plane.{u} false))) h

/-- After a whole number of turns the plane is back. -/
theorem centreTurn_intCast (n : ℤ) : centreTurn.{u} n = 𝟙 _ :=
  centreTurn_eq_id (by rw [mul_comm]; exact Real.cos_int_mul_two_pi n)
    (by rw [show 2 * Real.pi * (n : ℝ) = ((2 * n : ℤ) : ℝ) * Real.pi by push_cast; ring]
        exact Real.sin_int_mul_pi _)

theorem centreTurn_period (t : ℝ) : centreTurn.{u} (t + 1) = centreTurn t := by
  rw [← centreTurn_comp, show centreTurn.{u} 1 = 𝟙 _ by simpa using centreTurn_intCast.{u} 1,
    Category.comp_id]

/-- The turn keeps the centre in place. -/
theorem fixesFirst_centreTurn (t : ℝ) : FixesFirst points₁.{u} points₁ (centreTurn t) :=
    fun i hi => by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  refine ⟨0, _, rfl, rfl, ?_⟩
  erw [Surface.forget_map_planeHom]
  exact congrArg ModelDisk.ofPlane (by
    ext j
    fin_cases j <;> simp [PlaneMap.rot, points₁, origin, ModelDisk.toPlane_ofPlane])

theorem continuous_centreTurn : Continuous centreTurn.{u} :=
  Fam.Hom.continuous_ofCopies (U := Surface.forget.{u} false) (fun _ => 0)
    (fun (t : ℝ) (_ : Fin 1) => Surface.planeRot.{u} (2 * Real.pi * t))
    (fun _ _ => Surface.injective_forget_false_map _)
    (fun _ i i' h => absurd (Subsingleton.elim i i') h) fun _ =>
    Surface.continuous_planeRot.comp (continuous_const.mul continuous_id)

/-- The clockwise full turn is a loop at the identity with a lift to the marked plane. -/
theorem exists_turn : ∃ x : (Mkd2Op.{u + 1}).1 _⦋2⦌, IsClockwiseTurnCell x := by
  let γ : Path (𝟙 (Mfld2Op.single (Surface.plane.{u + 1} false))) (𝟙 _) :=
    { toFun := fun t : unitInterval => centreTurn.{u + 1} (1 - t)
      continuous_toFun :=
        continuous_centreTurn.comp (continuous_const.sub continuous_subtype_val)
      source' := by simpa using centreTurn_intCast.{u + 1} 1
      target' := by simpa using centreTurn_intCast.{u + 1} 0 }
  obtain ⟨x, hx⟩ := exists_isFirstMarkedLift_homotopy (by decide) (by decide)
    isFirstMarked₁.{u + 1} isFirstMarked₁ γ fun t => fixesFirst_centreTurn _
  exact ⟨x, γ, fun _ => rfl, hx⟩

/-- The marks of a lift: the first plane at its origin, the second nowhere. -/
theorem marks_of_isFirstMarked {A : Families.{u}} (hA : IsFirstMarked A) (i : Fin A.1) :
    (i.val = 0 → (A.2 i).marks.card = 1) ∧ (i.val ≠ 0 → (A.2 i).marks.card = 0) := by
  rw [hA i]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [if_pos h]; exact Finset.card_singleton _
  · rw [if_neg h]; exact Finset.card_empty

/-- The centre is the one marked point of a surface with a chart. -/
theorem marks_ofChart {S : Surface.{u} false} (e : Surface.plane.{u} false ⟶ S) :
    (ofChart e).surface = S ∧
      (ofChart e).marks = {(Surface.forget false).map e origin} :=
  ⟨rfl, rfl⟩

/-- The edge of a chart goes from the marked plane to the surface marked at its centre and lies
over the chart. -/
theorem chartEdge_faces {S : Surface.{u} false} (e : Surface.plane.{u} false ⟶ S) :
    ((Mkd2Op.{u}).1.δ 1 (chartEdge e)).1 = OperadicNerve.pt _ _ markedPlane ∧
      ((Mkd2Op.{u}).1.δ 0 (chartEdge e)).1 = OperadicNerve.pt _ _ (ofChart e) ∧
      forgetMarks.app _ (chartEdge e) = OperadicNerve.edge (Mfld2Op.singleHom e) :=
  ⟨δ_one_edge _, δ_zero_edge _, nerveMap_edge continuous_val _⟩

/-- Forgetting the marks of surfaces without marked point changes nothing. -/
theorem unmarked_comp_forgetMarks : Mkd2Op.unmarked.{u} ≫ forgetMarks = 𝟙 _ := by
  ext Δ x
  refine EnrichedFunctor.ext _ (fun i => rfl) (fun i j => ?_)
  refine (Category.comp_id _).trans ?_
  ext d σ
  have key : ∀ (X Y : Fam (Surface.forget.{u} false) (Surface.continuous_comp.{u} false))
      (a : Fin X.1) (c : Fam.Component X Y a),
      mapComponent (hC := MarkedPointSurface.continuous_comp.{u})
        (hC' := Surface.continuous_comp.{u} false) (U' := Surface.forget.{u} false)
        forgetMarksFunctor (mapComponent (hC := Surface.continuous_comp.{u} false)
          (hC' := MarkedPointSurface.continuous_comp.{u}) (U' := MarkedPointSurface.forget.{u})
          unmarkedFunctor c) = c := fun X Y a c => by rcases c with c | ⟨b, f⟩ <;> rfl
  exact ULift.ext _ _ (TopCat.hom_ext (ContinuousMap.ext fun t =>
    Subtype.ext (funext fun a => key _ _ a _)))

/-! ### The marked surface of a chart -/

/-- The plane with its identity chart is the marked plane. -/
theorem ofChart_id : ofChart (𝟙 (Surface.plane.{u} false)) = markedPlane := by
  rfl

/-- The translation of the plane by `(1, 0)`. -/
def shift : Surface.plane.{u} false ⟶ Surface.plane.{u} false :=
  Surface.planeProd (translate 1) IncreasingMap.id

/-- The translation moves the origin to `(1, 0)`. -/
theorem toPlane_shift_origin :
    ModelDisk.toPlane ((Surface.forget false).map shift.{u} origin) = !₂[1, 0] := by
  refine (Surface.toPlane_forget_map_planeProd _ _ _).trans ?_
  rw [ModelDisk.toPlane_ofPlane]
  ext i
  fin_cases i <;> simp [PlaneMap.prod]

theorem shift_origin_ne : (Surface.forget false).map shift.{u} origin ≠ origin := fun h => by
  have h₁ := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0)
    ((toPlane_shift_origin.symm.trans (congrArg ModelDisk.toPlane h)).trans
      (ModelDisk.toPlane_ofPlane 0))
  simp at h₁

/-- The chart translated by `(1, 0)` marks `(1, 0)`, so the plane with it is not the marked
plane. -/
theorem ofChart_shift :
    (∀ q ∈ (ofChart shift.{u}).marks, ModelDisk.toPlane q = !₂[1, 0]) ∧
      ofChart shift.{u} ≠ markedPlane := by
  refine ⟨fun q hq => ?_, fun h => ?_⟩
  · obtain rfl := Finset.mem_singleton.1 hq
    exact toPlane_shift_origin
  · have key : ∀ {A : Finset (Surface.plane.{u} false)} (h₁ h₂),
        (⟨Surface.plane false, A, h₁⟩ : MarkedPointSurface.{u}) =
          ⟨Surface.plane false, {origin}, h₂⟩ → A = {origin} := fun _ _ e => by
      injection e
    exact shift_origin_ne (Finset.singleton_inj.1 (key _ _ h))

/-- An embedding carries the marked point of a chart to that of the composite chart: it is a
morphism of the marked surfaces, and the one marked point goes to the one marked point. -/
theorem ofChart_comp {S T : Surface.{u} false} (e : Surface.plane.{u} false ⟶ S) (g : S ⟶ T) :
    (ofChart (e ≫ g)).marks.card = 1 ∧
      ∀ p, (Surface.forget false).map g p ∈ (ofChart (e ≫ g)).marks ↔ p ∈ (ofChart e).marks := by
  refine ⟨Finset.card_singleton _, fun p => Finset.mem_singleton.trans
    (Iff.trans ?_ Finset.mem_singleton.symm)⟩
  exact ⟨fun h => (Surface.injective_forget_false_map g)
      (h.trans ((Surface.forget false).map_comp_apply e g origin)),
    fun h => (congrArg _ h).trans ((Surface.forget false).map_comp_apply e g origin).symm⟩

/-! ### Which simplices have lifts -/

/-- The triangle of an embedding of the plane in itself and the identity. -/
def embeddingTriangle (f : Surface.plane.{u} false ⟶ Surface.plane.{u} false) :
    (Mfld2Op.{u} false).1 _⦋2⦌ :=
  OperadicNerve.triangle (Mfld2Op.singleHom f) (𝟙 _) (Path.refl _)

theorem fixesFirst_singleHom {f : Surface.plane.{u} false ⟶ Surface.plane.{u} false}
    (h : (Surface.forget false).map f origin = origin) :
    FixesFirst points₁.{u} points₁ (Mfld2Op.singleHom f) := fun i hi => by
  obtain rfl : i = 0 := Fin.ext hi
  exact ⟨0, f, rfl, rfl, h⟩

/-- **Value.**  An embedding of the plane in itself lifts to the marked plane exactly when it
fixes the origin: the marked point goes to the marked point. -/
theorem exists_isFirstMarkedLift_embedding_iff
    (f : Surface.plane.{u} false ⟶ Surface.plane.{u} false) :
    (∃ x, IsFirstMarkedLift x (embeddingTriangle f)) ↔
      (Surface.forget false).map f origin = origin := by
  refine ⟨?_, fun h => exists_isFirstMarkedLift_triangle (by decide) (by decide) isFirstMarked₁
    isFirstMarked₁ isFirstMarked₁ _ (fixesFirst_singleHom h) fixesFirst_id
    fun _ => (fixesFirst_singleHom h).comp fixesFirst_id⟩
  rintro ⟨x, hx, hv, -⟩
  let p := CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 3)) ⟨1⟩ (by decide)
  have hy : ∀ i : Fin (((forgetMarks.app _ x).obj ⟨⟨0⟩⟩).1),
      ∀ b (g : ((forgetMarks.app _ x).obj ⟨⟨0⟩⟩).2 i ⟶ ((forgetMarks.app _ x).obj ⟨⟨1⟩⟩).2 b),
      ((CoherentNerve.underlying (forgetMarks.app _ x)).map p).1 i = Sum.inr ⟨b, g⟩ → g ≍ f := by
    rw [hx]
    intro i b g hg
    obtain rfl : i = ⟨0, Nat.one_pos⟩ := Subsingleton.elim (α := Fin 1) i _
    have e := (congrFun (congrArg Subtype.val (CoherentNerve.edge₀₁_triangle
      (Mfld2Op.singleHom f) (𝟙 (Mfld2Op.single (Surface.plane.{u} false)))
      (Fam.pathEdge (Path.refl _)) (Fam.δ_zero_pathEdge _))) _).symm.trans hg
    obtain ⟨-, he⟩ := Sigma.mk.inj (Sum.inr.inj e)
    exact he.symm
  have hF : (CoherentNerve.underlying (forgetMarks.app _ x)).map p =
      (famFunctor (hC' := Surface.continuous_comp.{u} false) forgetMarksFunctor).map
        ((CoherentNerve.underlying x.1).map p) :=
    (CoherentNerve.underlying_comp_map _ _ _).trans rfl
  have hc : CoversMarks ((CoherentNerve.underlying x.1).map p) := by
    have h := x.2 (SimplexCategory.δ (n := 1) 2)
    refine (congrArg CoversMarks ?_).mp h
    exact (CoherentNerve.underlying_comp_map _ _ _).trans (congrArg
      (CoherentNerve.underlying x.1).map (CoherentNerve.underlying_functor_map_edgePath _ _ _ _))
  have h1 : (x.1.obj ⟨⟨1⟩⟩).1 = 1 := congrArg (fun z => (z.obj ⟨⟨1⟩⟩).1) hx
  have h0 : (x.1.obj ⟨⟨0⟩⟩).1 = 1 := congrArg (fun z => (z.obj ⟨⟨0⟩⟩).1) hx
  have m1 : (x.1.obj ⟨⟨1⟩⟩).2 ⟨0, h1.symm ▸ Nat.one_pos⟩ = markedPlane :=
    (hv (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) ⟨0, h1.symm ▸ Nat.one_pos⟩).trans (if_pos rfl)
  obtain ⟨q, hq⟩ : ((x.1.obj ⟨⟨1⟩⟩).2 ⟨0, h1.symm ▸ Nat.one_pos⟩).marks.Nonempty := by
    rw [m1]; exact Finset.singleton_nonempty _
  obtain ⟨i, g, hg, r, rfl⟩ := hc _ q hq
  have m0 : (x.1.obj ⟨⟨0⟩⟩).2 i = markedPlane :=
    (hv (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) i).trans (if_pos (Nat.lt_one_iff.1 (i.isLt.trans_eq h0)))
  have hgf : g.1 ≍ f := hy i _ g.1 ((congrFun (congrArg Subtype.val hF) i).trans
    (congrArg (mapComponent (hC := MarkedPointSurface.continuous_comp.{u}) _) hg))
  have key : ∀ (A B : MarkedPointSurface.{u}) (g : A ⟶ B) (a : A.surface),
      A = markedPlane → B = markedPlane → g.1 ≍ f → (Surface.forget false).map g.1 a ∈ B.marks →
        (Surface.forget false).map f origin = origin := by
    rintro _ _ g a rfl rfl hgf ha
    obtain rfl := eq_of_heq hgf
    obtain rfl := Finset.mem_singleton.1 ((g.2 a).1 ha)
    exact Finset.mem_singleton.1 ha
  exact key _ _ g r m0 m1 hgf hq

/-- **Non-example.**  The translation of the plane has no lift. -/
theorem not_exists_isFirstMarkedLift_shift :
    ¬ ∃ x, IsFirstMarkedLift x (embeddingTriangle shift.{u}) := fun h =>
  shift_origin_ne ((exists_isFirstMarkedLift_embedding_iff _).1 h)

/-- **Non-example.**  With no point marked a simplex is no lift of the one under it, though it
lies over it, nor is it one with the plane marked at the first vertex. -/
theorem not_isFirstMarkedLift_unmarked :
    ¬ IsFirstMarkedLift (Mkd2Op.unmarked.app _ (embeddingTriangle (𝟙 (Surface.plane.{u} false))))
        (embeddingTriangle (𝟙 _)) ∧
      ¬ IsFirstMarkedLiftUpTo 1
        (Mkd2Op.unmarked.app _ (embeddingTriangle (𝟙 (Surface.plane.{u} false))))
        (embeddingTriangle (𝟙 _)) := by
  have key : plane.{u} ≠ markedPlane := fun e =>
    absurd (congrArg (fun X : MarkedPointSurface.{u} => X.marks.card) e) Nat.zero_ne_one
  exact ⟨fun h => key ((h.2.1 (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) ⟨0, Nat.one_pos⟩).trans
      (if_pos rfl)),
    fun h => key ((h.2.1 (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) ⟨0, Nat.one_pos⟩).trans
      (if_pos ⟨rfl, Nat.one_pos⟩))⟩

/-- **Non-example.**  Families without members are no lift with the plane marked at a vertex:
there is no first plane to mark. -/
theorem not_isFirstMarkedLiftUpTo_empty {n : ℕ} (x : (Mkd2Op.{u}).1 _⦋2⦌)
    (y : (Mfld2Op.{u} false).1 _⦋2⦌) (hn : 0 < n)
    (h : (family ((OperadicNerve _ _).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op x.1)).1 = 0) :
    ¬ IsFirstMarkedLiftUpTo n x y :=
  fun hx => (hx.2.2 (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) hn).ne' h

/-- **Non-example.**  Nor are they a lift with the first plane marked. -/
theorem not_isFirstMarkedLift_empty (x : (Mkd2Op.{u}).1 _⦋2⦌) (y : (Mfld2Op.{u} false).1 _⦋2⦌)
    (v : ⦋0⦌ ⟶ ⦋2⦌) (h : (family ((OperadicNerve _ _).map v.op x.1)).1 = 0) :
    ¬ IsFirstMarkedLift x y :=
  fun hx => (hx.2.2 v).ne' h

/-- **Non-example.**  An embedding of the plane beside the origin preserves and reflects the
marks, but it is no edge of marked surfaces: the marked point is not hit, and the marks are to
go bijectively to the marks. -/
theorem exists_hom_not_edgeCovers :
    ∃ f : plane.{u} ⟶ markedPlane, ¬ EdgeCovers (OperadicNerve.edge (singleHom f)) := by
  have hne : ∀ p, (Surface.forget false).map (Surface.planeProd.{u} beyond IncreasingMap.id) p ≠
      origin := fun p e => by
    have h₁ := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0)
      (((Surface.toPlane_forget_map_planeProd _ _ p).symm.trans
        (congrArg ModelDisk.toPlane e)).trans (ModelDisk.toPlane_ofPlane 0))
    simp only [PlaneMap.prod, PiLp.zero_apply, Matrix.cons_val_zero] at h₁
    linarith [two_lt_beyond ((ModelDisk.toPlane p).ofLp 0)]
  refine ⟨⟨Surface.planeProd beyond IncreasingMap.id, fun p => iff_of_false
    (fun h => hne p (Finset.mem_singleton.1 h)) (Finset.notMem_empty _)⟩, fun h => ?_⟩
  obtain ⟨i, g, hg, r, hr⟩ := (edgeCovers_edge_iff _).1 h 0 origin (Finset.mem_singleton_self _)
  obtain ⟨-, e⟩ := Sigma.mk.inj (Sum.inr.inj hg)
  obtain rfl := eq_of_heq e
  exact hne r hr

/-! ### Forgetting -/

/-- Forgetting the marks keeps the map to pointed finite sets. -/
theorem forgetMarks_comp_proj :
    forgetMarks.{u} ≫ (Mfld2Op.{u} false).2 = (Mkd2Op.{u}).2 := by
  ext d S
  refine CategoryTheory.Functor.ext (fun i => rfl) fun i j f => ?_
  refine Eq.trans ?_ ((Category.comp_id _).trans (Category.id_comp _)).symm
  funext a
  have key : ∀ (X Y : Families.{u}) (a : Fin X.1) (c : Fam.Component X Y a),
      Sum.elim (fun _ => none) (fun p => some p.1)
          (mapComponent (hC := MarkedPointSurface.continuous_comp.{u})
            (hC' := Surface.continuous_comp.{u} false) (U' := Surface.forget.{u} false)
            forgetMarksFunctor c) =
        (Sum.elim (fun _ => none) (fun p => some p.1) c : Option (Fin Y.1)) := fun X Y a c => by
    rcases c with c | ⟨b, g⟩ <;> rfl
  exact key _ _ a _

/-- The marked plane and the unmarked one both go to the plane. -/
theorem forgetMarks_app_pt :
    forgetMarks.app _ (⟨OperadicNerve.pt _ _ markedPlane.{u}, mem_zero _⟩ :
        (Mkd2Op.{u}).1 _⦋0⦌) = Mfld2Op.pt (Surface.plane false) ∧
      forgetMarks.app _ (⟨OperadicNerve.pt _ _ plane.{u}, mem_zero _⟩ :
        (Mkd2Op.{u}).1 _⦋0⦌) = Mfld2Op.pt (Surface.plane false) := by
  constructor
  · have h := SSet.δ_naturality_apply forgetMarks.{u} (n := 0) 1
      (chartEdge (𝟙 (Surface.plane.{u} false)))
    rw [(chartEdge_faces _).2.2] at h
    exact (congrArg (forgetMarks.app _) (Subtype.ext (chartEdge_faces _).1)).symm.trans
      (h.trans (δ_one_edge _))
  · have h := congrArg (fun F => F.app (op ⦋0⦌) (Mfld2Op.pt (Surface.plane.{u} false)))
      unmarked_comp_forgetMarks.{u}
    exact Eq.trans (congrArg (forgetMarks.app _) (Subtype.ext (EnrichedFunctor.ext _
      (fun _ => rfl) fun i j => (Category.comp_id _).trans rfl))) h

/-! ### The loop, the turn and the twist -/

/-- Outside `[0, 1]` the loop rests at the attaching embedding. -/
theorem centreLoop_of_outside {t : ℝ} (ht : t ≤ 0 ∨ 1 ≤ t) :
    centreLoop.{u} t = attachHom (𝟙 (Surface.plane.{u} false)) Surface.isProperAtEnd_id := by
  rcases ht with ht | ht
  · exact centreLoop_eq_attachHom (LoopTime.shrink_of_le ht)
      (by simp [LoopTime.angle_of_le (by linarith : t ≤ 1 / 3)])
      (by simp [LoopTime.angle_of_le (by linarith : t ≤ 1 / 3)])
  · exact centreLoop_eq_attachHom (LoopTime.shrink_of_ge ht)
      (by simp [LoopTime.angle_of_ge (by linarith : (2 : ℝ) / 3 ≤ t)])
      (by simp [LoopTime.angle_of_ge (by linarith : (2 : ℝ) / 3 ≤ t)])

/-- The turn run backwards undoes at each time the counterclockwise full turn of discs. -/
theorem rotationIsotopy_comp_centreTurn (t : unitInterval) :
    (Disk2Op.PlanesEmbedding.toHom.{u} (Disk2Op.rotationIsotopy t)) ≫ centreTurn.{u} (1 - t) =
      𝟙 _ := by
  rw [← centreTurn_eq_rotationIsotopy, centreTurn_comp, add_sub_cancel]
  simpa using centreTurn_intCast.{u} 1

/-- The counterclockwise full turn of discs undoes the turn run backwards. -/
theorem centreTurn_comp_rotationIsotopy (t : unitInterval) :
    centreTurn.{u} (1 - t) ≫ (Disk2Op.PlanesEmbedding.toHom.{u} (Disk2Op.rotationIsotopy t)) =
      𝟙 _ := by
  rw [← centreTurn_eq_rotationIsotopy, centreTurn_comp, sub_add_cancel]
  simpa using centreTurn_intCast.{u} 1

/-- The turn cell of the marked plane is clockwise: whatever path of embeddings it lies over
brings `(1, 0)` below the centre at a quarter of the time, as the loop does with the disc. -/
theorem turnCell_clockwise :
    (∃ x : (Mkd2Op.{u + 1}).1 _⦋2⦌, IsClockwiseTurnCell x) ∧
      ∀ {x : (Mkd2Op.{u + 1}).1 _⦋2⦌}, IsClockwiseTurnCell x →
        ∀ γ : Path (𝟙 (Mfld2Op.single (Surface.plane.{u + 1} false))) (𝟙 _),
          IsFirstMarkedLift x (OperadicNerve.homotopy γ) →
            ∃ f : Surface.plane.{u + 1} false ⟶ Surface.plane.{u + 1} false,
              (γ ⟨1 / 4, by norm_num, by norm_num⟩).1 0 = Sum.inr ⟨0, f⟩ ∧
                ModelDisk.toPlane ((Surface.forget false).map f (ModelDisk.ofPlane !₂[1, 0])) =
                  !₂[0, -1] := by
  refine ⟨exists_turn, fun {x} h γ hγ => ?_⟩
  obtain ⟨δ, hδ, hx⟩ := h
  obtain rfl := OperadicNerve.homotopy_injective (hγ.1.symm.trans hx.1)
  rw [hδ]
  refine ⟨_, rfl, ?_⟩
  have h : 2 * Real.pi * (1 - 4⁻¹) = Real.pi / 2 + Real.pi := by ring
  erw [Surface.forget_map_planeHom]
  rw [ModelDisk.toPlane_planeMap]
  ext i
  fin_cases i <;> simp [PlaneMap.rot, h, ModelDisk.toPlane_ofPlane]

/-- While the disc goes round, the turn of the marked plane run backwards carries the centre of
the attached disc along the orbit of the loop, in the same sense and at the same angle: the centre
sits at `(4 cos 2πs, -4 sin 2πs)` in the loop at `(1 + s) / 3` and at a positive multiple of this
after the turn at `1 - s`. -/
theorem centreTurn_carries_disc_along_centreLoop (s : unitInterval) :
    ∃ (r : ℝ) (f g h : Surface.plane.{u} false ⟶ Surface.plane.{u} false), 0 < r ∧
      (centreLoop.{u} ((1 + s) / 3)).1 1 = Sum.inr ⟨0, f⟩ ∧
      (attachHom (𝟙 (Surface.plane.{u} false)) Surface.isProperAtEnd_id).1 1 = Sum.inr ⟨0, g⟩ ∧
      (centreTurn.{u} (1 - s)).1 0 = Sum.inr ⟨0, h⟩ ∧
      ModelDisk.toPlane ((Surface.forget false).map f origin) =
        !₂[4 * Real.cos (2 * Real.pi * s), -(4 * Real.sin (2 * Real.pi * s))] ∧
      ModelDisk.toPlane ((Surface.forget false).map (g ≫ h) origin) =
        r • ModelDisk.toPlane ((Surface.forget false).map f origin) := by
  have h0 := s.2.1
  have h1 := s.2.2
  have hs : LoopTime.shrink ((1 + (s : ℝ)) / 3) = 1 :=
    LoopTime.shrink_of_mem (by linarith) (by linarith)
  have ha : LoopTime.angle ((1 + (s : ℝ)) / 3) = 2 * Real.pi * s := by
    rw [LoopTime.angle_of_mem (by linarith) (by linarith)]
    ring
  refine ⟨beyond 0 / 4, _, _, _, by linarith [two_lt_beyond 0], rfl, rfl, rfl, ?_, ?_⟩
  · refine (Surface.toPlane_forget_map_planeProd _ _ _).trans ?_
    rw [ModelDisk.toPlane_ofPlane]
    ext i
    fin_cases i <;> simp [PlaneMap.prod, hs, ha, mix_one, boxAround, bounded_zero]
  · erw [(Surface.forget false).map_comp_apply, Surface.forget_map_planeHom,
      ModelDisk.toPlane_planeMap, (Surface.forget false).map_comp_apply,
      (Surface.forget false).map_id_apply]
    erw [Surface.toPlane_forget_map_planeProd, Surface.toPlane_forget_map_planeProd]
    rw [ModelDisk.toPlane_ofPlane]
    ext i
    fin_cases i <;>
      simp [PlaneMap.rot, PlaneMap.prod, hs, ha, mix_one, boxAround, bounded_zero,
        mul_sub, Real.cos_two_pi_sub, Real.sin_two_pi_sub] <;> ring

/-! ### The balancing relation (3.6) -/

/-- The clockwise turns of the marked plane and of the disc beside it, at the time `t`: the
latter is the inverse of the loop of the twist. -/
def bothTurns (t : ℝ) :
    withDisk (Surface.plane.{u} false) ⟶ withDisk (Surface.plane.{u} false) :=
  Fam.Hom.ofIndexed id (fun i : Fin 2 => match i with
      | 0 => Surface.planeRot (-(2 * Real.pi * t))
      | 1 => Surface.planeRot (-(2 * Real.pi * t)))
    (fun _ => Surface.injective_forget_false_map _) fun _ _ h _ _ e =>
      absurd (congrArg Sigma.fst e) (ne_of_lt h)

theorem extent_or (p : unitInterval × unitInterval) (x : ℝ) :
    let r : unitInterval := Set.projIcc 0 1 zero_le_one (2 * (p.1 : ℝ))
    let u : unitInterval := Set.projIcc 0 1 zero_le_one (2 * (p.1 : ℝ) - 1)
    u = 0 ∨ r * LoopTime.shrink x = 1 ∨
      (Real.cos ((1 - (r : ℝ)) * (2 * Real.pi * x) + r * LoopTime.angle x) = 1 ∧
        Real.sin ((1 - (r : ℝ)) * (2 * Real.pi * x) + r * LoopTime.angle x) = 0) := by
  intro r u
  rcases le_total (2 * (p.1 : ℝ)) 1 with h | h
  · exact Or.inl (Set.projIcc_of_le_left _ (by linarith))
  · have hr : r = 1 := Set.projIcc_of_right_le _ h
    rcases LoopTime.shrink_eq_one_or x with hs | hs
    · exact Or.inr (Or.inl (by rw [hr, hs, one_mul]))
    · exact Or.inr (Or.inr (by simpa [hr] using hs))

/-- The time that the turns of the two planes have reached at the stage `p.1`. -/
def turnsTime (p : unitInterval × unitInterval) : unitInterval :=
  Set.projIcc 0 1 zero_le_one ((1 + (p.1 : ℝ)) * p.2)

/-- The time that the loop has reached at the stage `p.1`. -/
def loopTime (p : unitInterval × unitInterval) : unitInterval :=
  Set.projIcc 0 1 zero_le_one ((1 + (p.1 : ℝ)) * p.2 - p.1)

/-- The stages from the turn after attaching to the two turns followed by the loop. -/
def balanceStage (p : unitInterval × unitInterval) :
    withDisk (Surface.plane.{u} false) ⟶ single (Surface.plane.{u} false) :=
  swingHom (-(2 * Real.pi * turnsTime p))
    (Set.projIcc 0 1 zero_le_one (2 * (p.1 : ℝ)) * LoopTime.shrink (loopTime p))
    (Set.projIcc 0 1 zero_le_one (2 * (p.1 : ℝ) - 1))
    ((1 - (Set.projIcc 0 1 zero_le_one (2 * (p.1 : ℝ)) : ℝ)) * (2 * Real.pi * loopTime p) +
      (Set.projIcc 0 1 zero_le_one (2 * (p.1 : ℝ)) : ℝ) * LoopTime.angle (loopTime p))
    (extent_or p _)

theorem continuous_balanceStage : Continuous balanceStage.{u} := by
  have hp : Continuous (Set.projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
  have hs := LoopTime.continuous_shrink
  have ha := LoopTime.continuous_angle
  unfold balanceStage turnsTime loopTime
  refine continuous_swingHom ?_ ?_ ?_ ?_ _ <;> fun_prop

/-- The stages through their four parameters. -/
theorem balanceStage_eq (p : unitInterval × unitInterval) {β α : ℝ} {r v : unitInterval}
    (h : v = 0 ∨ r = 1 ∨ (Real.cos α = 1 ∧ Real.sin α = 0))
    (hβ : -(2 * Real.pi * turnsTime p) = β)
    (hr : Set.projIcc 0 1 zero_le_one (2 * (p.1 : ℝ)) * LoopTime.shrink (loopTime p) = r)
    (hv : Set.projIcc 0 1 zero_le_one (2 * (p.1 : ℝ) - 1) = v)
    (hα : (1 - (Set.projIcc 0 1 zero_le_one (2 * (p.1 : ℝ)) : ℝ)) * (2 * Real.pi * loopTime p) +
      (Set.projIcc 0 1 zero_le_one (2 * (p.1 : ℝ)) : ℝ) * LoopTime.angle (loopTime p) = α) :
    balanceStage.{u} p = swingHom β r v α h := by
  subst hβ hr hv hα
  rfl

theorem projIcc_two : Set.projIcc (0 : ℝ) 1 zero_le_one 2 = 1 :=
  Set.projIcc_of_right_le _ one_le_two

theorem balanceStage_zero (t : unitInterval) :
    balanceStage.{u} (0, t) =
      attachHom (𝟙 (Surface.plane.{u} false)) Surface.isProperAtEnd_id ≫ centreTurn (1 - t) := by
  rw [balanceStage_eq (0, t) (β := -(2 * Real.pi * t)) (r := 0) (v := 0) (α := 2 * Real.pi * t)
    (Or.inl rfl) (by simp [turnsTime, Set.projIcc_of_mem _ t.2]) (by simp) (by simp)
    (by simp [loopTime, Set.projIcc_of_mem _ t.2]), ← centreLoop_zero]
  refine Subtype.ext (funext fun i => ?_)
  fin_cases i <;> refine congrArg (fun g => (Sum.inr ⟨0, g⟩ :
    PUnit.{u + 1} ⊕ (Σ _ : Fin 1, Surface.plane.{u} false ⟶ Surface.plane.{u} false))) ?_
  · refine Surface.hom_ext_toPlane fun q => ?_
    change swingMap _ _ _ _ 0 q = PlaneMap.rot _ (PlaneMap.prod _ _ q)
    simp only [swingMap, Set.Icc.coe_zero, zero_smul, add_zero, PlaneMap.turnedProd_zero,
      PlaneMap.rot_rot, add_neg_cancel, PlaneMap.rot_zero, id_eq]
    refine PiLp.ext fun j => ?_
    fin_cases j <;>
      simp [swingFst, PlaneMap.rot, PlaneMap.prod, LoopTime.shrink_of_le, mix_zero, mul_sub,
        Real.cos_two_pi_sub, Real.sin_two_pi_sub]
  · refine Surface.hom_ext_toPlane fun q => ?_
    change swingMap _ _ _ _ 1 q = PlaneMap.rot _ (PlaneMap.prod _ _ q)
    simp only [swingMap, Set.Icc.coe_zero, zero_smul, add_zero, PlaneMap.turnedProd_zero,
      PlaneMap.rot_rot, add_neg_cancel, PlaneMap.rot_zero, id_eq]
    refine PiLp.ext fun j => ?_
    fin_cases j <;>
      simp [swingFst, PlaneMap.rot, PlaneMap.prod, LoopTime.shrink_of_le, LoopTime.angle_of_le,
        mix_zero, mul_sub, Real.cos_two_pi_sub, Real.sin_two_pi_sub]

/-- At the angle `0` or `2π`, unshrunk, the stage is the two turns and the attaching embedding. -/
theorem swingHom_trig {x α : ℝ} {v : unitInterval} (hc : Real.cos α = 1) (hs : Real.sin α = 0)
    (h) : swingHom.{u} (-(2 * Real.pi * x)) 0 v α h =
      bothTurns x ≫ attachHom (𝟙 (Surface.plane.{u} false)) Surface.isProperAtEnd_id := by
  rw [← centreLoop_zero]
  refine Subtype.ext (funext fun i => ?_)
  fin_cases i <;> refine congrArg (fun g => (Sum.inr ⟨0, g⟩ :
    PUnit.{u + 1} ⊕ (Σ _ : Fin 1, Surface.plane.{u} false ⟶ Surface.plane.{u} false))) ?_
  · refine Surface.hom_ext_toPlane fun q => ?_
    change swingMap _ _ _ _ 0 q = PlaneMap.prod _ _ (PlaneMap.rot _ q)
    refine PiLp.ext fun j => ?_
    fin_cases j <;>
      simp [swingMap, PlaneMap.turnedProd_of_trig hc hs, swingFst, swingShift, PlaneMap.prod,
        LoopTime.shrink_of_le, mix_zero]
  · refine Surface.hom_ext_toPlane fun q => ?_
    change swingMap _ _ _ _ 1 q = PlaneMap.prod _ _ (PlaneMap.rot _ q)
    refine PiLp.ext fun j => ?_
    fin_cases j <;>
      simp [swingMap, PlaneMap.turnedProd_of_trig hc hs, swingFst, swingShift, PlaneMap.prod,
        LoopTime.shrink_of_le, LoopTime.angle_of_le, mix_zero, hc, hs]

theorem balanceStage_one_left {t : unitInterval} (ht : (t : ℝ) ≤ 1 / 2) :
    balanceStage.{u} (1, t) = bothTurns (2 * t) ≫
      attachHom (𝟙 (Surface.plane.{u} false)) Surface.isProperAtEnd_id := by
  have h₀ : loopTime (1, t) = 0 := Set.projIcc_of_le_left _ (by norm_num; linarith)
  rw [balanceStage_eq (1, t) (β := -(2 * Real.pi * (2 * t))) (r := 0) (v := 1) (α := 0)
    (Or.inr (Or.inr ⟨Real.cos_zero, Real.sin_zero⟩))
    (by rw [turnsTime, Set.projIcc_of_mem _ ⟨by norm_num; exact t.2.1, by norm_num; linarith⟩]
        norm_num)
    (by simp [h₀, LoopTime.shrink_of_le]) (by norm_num)
    (by simp [h₀, LoopTime.angle_of_le, projIcc_two]), swingHom_trig Real.cos_zero Real.sin_zero]

theorem balanceStage_one_right {t : unitInterval} (ht : 1 / 2 ≤ (t : ℝ)) :
    balanceStage.{u} (1, t) = centreLoop (2 * t - 1) := by
  have h₁ : (loopTime (1, t) : ℝ) = 2 * t - 1 := by
    rw [loopTime, Set.projIcc_of_mem _ ⟨by norm_num; linarith, by norm_num; linarith [t.2.2]⟩]
    norm_num
  rw [balanceStage_eq (1, t) (β := -(2 * Real.pi)) (r := LoopTime.shrink (2 * t - 1)) (v := 1)
    (α := LoopTime.angle (2 * t - 1)) ((LoopTime.shrink_eq_one_or _).elim
      (fun h => Or.inr (Or.inl h)) fun h => Or.inr (Or.inr h))
    (by rw [turnsTime, Set.projIcc_of_right_le _ (by norm_num; linarith)]; simp)
    (by simp [h₁, projIcc_two]) (by norm_num) (by simp [h₁, projIcc_two])]
  refine Subtype.ext (funext fun i => ?_)
  fin_cases i <;> refine congrArg (fun g => (Sum.inr ⟨0, g⟩ :
    PUnit.{u + 1} ⊕ (Σ _ : Fin 1, Surface.plane.{u} false ⟶ Surface.plane.{u} false))) ?_
  · refine Surface.hom_ext_toPlane fun q => ?_
    change swingMap _ _ _ _ 0 q = PlaneMap.prod _ _ q
    refine PiLp.ext fun j => ?_
    fin_cases j <;>
      simp [swingMap, PlaneMap.turnedProd_one, swingFst, swingShift, PlaneMap.prod, PlaneMap.rot]
  · refine Surface.hom_ext_toPlane fun q => ?_
    change swingMap _ _ _ _ 1 q = PlaneMap.prod _ _ q
    refine PiLp.ext fun j => ?_
    fin_cases j <;>
      simp [swingMap, PlaneMap.turnedProd_one, swingFst, swingShift, PlaneMap.prod,
        PlaneMap.rot]

theorem balanceStage_ends (s : unitInterval) :
    balanceStage.{u} (s, 0) = attachHom (𝟙 (Surface.plane.{u} false)) Surface.isProperAtEnd_id ∧
      balanceStage.{u} (s, 1) =
        attachHom (𝟙 (Surface.plane.{u} false)) Surface.isProperAtEnd_id := by
  have key : ∀ {x : ℝ} (_ : Real.cos (-(2 * Real.pi * x)) = 1)
      (_ : Real.sin (-(2 * Real.pi * x)) = 0),
      bothTurns.{u} x = 𝟙 (withDisk (Surface.plane.{u} false)) := fun hc hs =>
    Subtype.ext (funext fun i => by
      fin_cases i
      · exact congrArg (fun g : Surface.plane.{u} false ⟶ Surface.plane.{u} false =>
            (Sum.inr ⟨(0 : Fin 2), g⟩ : PUnit.{u + 1} ⊕ (Σ j : Fin 2,
              Surface.plane.{u} false ⟶ (withDisk (Surface.plane.{u} false)).2 j)))
          (Surface.hom_ext_toPlane fun q => (PlaneMap.rot_eq_self hc hs q).trans rfl)
      · exact congrArg (fun g : Surface.plane.{u} false ⟶ Surface.plane.{u} false =>
            (Sum.inr ⟨(1 : Fin 2), g⟩ : PUnit.{u + 1} ⊕ (Σ j : Fin 2,
              Surface.plane.{u} false ⟶ (withDisk (Surface.plane.{u} false)).2 j)))
          (Surface.hom_ext_toPlane fun q => (PlaneMap.rot_eq_self hc hs q).trans rfl))
  constructor
  · have h₀ : loopTime (s, 0) = 0 := Set.projIcc_of_le_left _ (by simp [s.2.1])
    rw [balanceStage_eq (s, 0) (β := -(2 * Real.pi * 0)) (r := 0)
      (v := Set.projIcc 0 1 zero_le_one (2 * (s : ℝ) - 1)) (α := 0)
      (Or.inr (Or.inr ⟨Real.cos_zero, Real.sin_zero⟩))
      (by simp [turnsTime]) (by simp [h₀, LoopTime.shrink_of_le]) rfl
      (by simp [h₀, LoopTime.angle_of_le]),
      swingHom_trig Real.cos_zero Real.sin_zero, key (by simp) (by simp), Category.id_comp]
  · have h₁ : loopTime (s, 1) = 1 := Set.projIcc_of_right_le _ (by simp)
    rw [balanceStage_eq (s, 1) (β := -(2 * Real.pi * 1)) (r := 0)
      (v := Set.projIcc 0 1 zero_le_one (2 * (s : ℝ) - 1)) (α := 2 * Real.pi)
      (Or.inr (Or.inr ⟨Real.cos_two_pi, Real.sin_two_pi⟩))
      (by rw [turnsTime, Set.projIcc_of_right_le _ (by simp [s.2.1])])
      (by simp [h₁, LoopTime.shrink_of_ge]) rfl
      (by simp [h₁, LoopTime.angle_of_ge (show (2 : ℝ) / 3 ≤ 1 by norm_num)]
          ring_nf),
      swingHom_trig Real.cos_two_pi Real.sin_two_pi, key (by simp) (by simp),
      Category.id_comp]

/-- **(3.6).**  The clockwise turn of the marked plane after attaching a disc is homotopic, with
ends fixed and through embeddings that keep the marked point, to the clockwise turns of the plane
and of the disc followed by the loop: `φ_{m ⊙ x}` is `E_{m,x}` after `φ_m` and `θ_x⁻¹`. -/
theorem turn_attach_homotopic_loop {x : (Mkd2Op.{u + 1}).1 _⦋2⦌} (h : IsClockwiseTurnCell x)
    (γ : Path (𝟙 (Mfld2Op.single (Surface.plane.{u + 1} false))) (𝟙 _))
    (hγ : IsFirstMarkedLift x (OperadicNerve.homotopy γ)) :
    ∃ H : C(unitInterval × unitInterval,
        withDisk (Surface.plane.{u + 1} false) ⟶ single (Surface.plane.{u + 1} false)),
      (∀ t, H (0, t) = attachHom (𝟙 _) Surface.isProperAtEnd_id ≫ γ t) ∧
      (∀ s, H (s, 0) = attachHom (𝟙 _) Surface.isProperAtEnd_id ∧
        H (s, 1) = attachHom (𝟙 _) Surface.isProperAtEnd_id) ∧
      (∀ t : unitInterval, (t : ℝ) ≤ 1 / 2 →
        H (1, t) = bothTurns (2 * t) ≫ attachHom (𝟙 _) Surface.isProperAtEnd_id) ∧
      (∀ t : unitInterval, 1 / 2 ≤ (t : ℝ) → H (1, t) = centreLoop (2 * t - 1)) ∧
      ∀ p, FixesFirst points₂ points₁ (H p) := by
  obtain ⟨δ, hδ, hx⟩ := h
  obtain rfl := OperadicNerve.homotopy_injective (hγ.1.symm.trans hx.1)
  refine ⟨⟨balanceStage, continuous_balanceStage⟩, fun t => (balanceStage_zero t).trans
    (by rw [hδ]), balanceStage_ends, fun _ => balanceStage_one_left,
    fun _ => balanceStage_one_right, fun p i hi => ?_⟩
  obtain rfl : i = 0 := Fin.ext hi
  exact ⟨0, _, rfl, rfl, congrArg ModelDisk.ofPlane (swingMap_zero _ _ _ _)⟩

end Geometry

section Values

variable {k : Type w} [CommRing k] {A M : CategoryTheory.Pr.{w, w, w+1} k}
  [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
  [MonoidalRightAction A.carrier M.carrier]

/-- A map on marked discs determines the monodromy at the marked plane. -/
theorem isMarkedPointModuleOf_unique {H : (Disk2MkdOp.{w + 1}).toSSet ⟶ PrTensor.PrOp.{w} k}
    {E E' : TensorCat.BraidedModuleCategory A.carrier M.carrier}
    (h : IsMarkedPointModuleOf H A M E) (h' : IsMarkedPointModuleOf H A M E')
    (m : M.carrier) (a : A.carrier) : E.aut m a = E'.aut m a := by
  obtain ⟨⟨_, _, _, _, _, x, ⟨-, -, -, -, -, γ, hγ, hx⟩, -, hE⟩, -⟩ := h
  obtain ⟨⟨_, _, _, _, _, x', ⟨-, -, -, -, -, γ', hγ', hx'⟩, -, hE'⟩, -⟩ := h'
  obtain rfl : γ = γ' := Path.ext (funext fun t => (hγ t).trans (hγ' t).symm)
  obtain rfl : x = x' := Subtype.ext (hx.unique hx')
  exact PrTensor.MonodromyCellsSanity.isMonodromyCell_unique hE hE' m a

open PrTensor PrTensor.PrOp.Fam Bridge in
omit [BraidedCategory A.carrier] in
/-- **The exact value is a normalisation.**  If a map on marked surfaces sends the embedding that
attaches a disc beside the marked plane to a morphism isomorphic to the action, a map naturally
equivalent to it over pointed sets sends it to the action itself. -/
theorem exists_app_attach_eq_action {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k}
    (hM : IsCocontinuousMultilinear k
      (uncurry₂ (MonoidalRightAction.curriedAction A.carrier M.carrier).flip))
    {f : pair M A ⟶ single M} (φ : actionHom A M hM ⟶ f)
    (hf : 𝔾.app _ (⟨OperadicNerve.edge (markHom fixesFirst_attachHom.{w + 1} (by decide)),
        edge_mem _ (coversMarks_markHom _ _)⟩ : (Mkd2Op.{w + 1}).1 _⦋1⦌) = PrOp.edge f) :
    ∃ 𝔾', AreNaturallyEquivalentOver (PrOp.proj.{w} k) 𝔾 𝔾' ∧
      𝔾'.app _ (⟨OperadicNerve.edge (markHom fixesFirst_attachHom.{w + 1} (by decide)),
        edge_mem _ (coversMarks_markHom _ _)⟩ : (Mkd2Op.{w + 1}).1 _⦋1⦌) =
          PrOp.edge (actionHom A M hM) := by
  let E : (Mkd2Op.{w + 1}).1 _⦋1⦌ :=
    ⟨OperadicNerve.edge (markHom fixesFirst_attachHom.{w + 1} (by decide)),
      edge_mem _ (coversMarks_markHom _ _)⟩
  let e : SSet.Edge ((Mkd2Op.{w + 1}).1.δ 1 E) ((Mkd2Op.{w + 1}).1.δ 0 E) := SSet.Edge.mk E rfl rfl
  have hb : 𝔾.app _ ((Mkd2Op.{w + 1}).1.δ 0 E) = PrOp.vertex (single M) :=
    (SSet.δ_naturality_apply 𝔾 0 E).trans ((congrArg _ hf).trans (PrOp.δ_zero_edge f))
  have hid : 𝔾.app _ (SSet.Edge.id ((Mkd2Op.{w + 1}).1.δ 0 E)).edge =
      PrOp.edge (𝟙 (single M)) :=
    (SSet.σ_naturality_apply 𝔾 0 _).trans ((congrArg _ hb).trans (PrOp.σ_zero_vertex _))
  have hne : ∀ a, E ≠ (Mkd2Op.{w + 1}).1.σ 0 a := fun a h => by
    have h₁ := congrArg (fun z : (Mkd2Op.{w + 1}).1 _⦋1⦌ => ((Mkd2Op.{w + 1}).1.δ 1 z).1) h
    have h₀ := congrArg (fun z : (Mkd2Op.{w + 1}).1 _⦋1⦌ => ((Mkd2Op.{w + 1}).1.δ 0 z).1) h
    have c₁ := (δ_one_edge _).symm.trans (h₁.trans
      (congrArg Subtype.val (SSet.Edge.id a).src_eq))
    have c₀ := (δ_zero_edge _).symm.trans (h₀.trans
      (congrArg Subtype.val (SSet.Edge.id a).tgt_eq))
    exact absurd (congrArg Sigma.fst (OperadicNerve.vertex_injective (c₁.trans c₀.symm)))
      (show ¬ (2 : ℕ) = 1 by decide)
  obtain ⟨𝔾', S, hequiv, hin, hout, htri⟩ := CellMap.exists_replaced
    (P := {(E, (⟨_, _, f, actionHom A M hM, φ⟩ : Side.{w} k))})
    ⟨fun x hx => by rw [Set.mem_singleton_iff] at hx; subst hx; exact hf,
      fun x hx y hy _ => hx.trans hy.symm,
      fun x hx => by rw [Set.mem_singleton_iff] at hx; subst hx; exact hne⟩
  obtain ⟨h, α, ht, he⟩ := CellMap.exists_app_triangle 𝔾 (SSet.Edge.CompStruct.compId e) hf hid
  obtain rfl := PrOp.edge_injective (hf.symm.trans he)
  have := htri (SSet.Edge.CompStruct.compId e) φ (𝟙 _) φ α ht (hin e _ rfl)
    (hout _ _ hid fun x hx hxe => hne _ ((congrArg Prod.fst hx).symm.trans hxe))
    (hin e _ rfl)
  refine ⟨𝔾', hequiv, ?_⟩
  have h₂ := congrArg ((PrOp.{w} k).δ 2) this
  rw [← SSet.δ_naturality_apply, PrOp.δ_two_triangle] at h₂
  exact (congrArg (𝔾'.app _) (SSet.Edge.CompStruct.d₂ _).symm).trans h₂

/-- The pushforward is unique. -/
theorem isPointPushforward_unique {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k}
    {S : Surface.{w + 1} false} {e : Surface.plane.{w + 1} false ⟶ S}
    {D : CategoryTheory.Pr.{w, w, w+1} k} {i i' : M.carrier ⥤ D.carrier}
    (h : IsPointPushforward 𝔾 e M D i) (h' : IsPointPushforward 𝔾 e M D i') : i = i' := by
  obtain ⟨hi, h⟩ := h
  obtain ⟨hi', h'⟩ := h'
  exact PrTensor.OperadObjectSanity.edge_ofFunctor_injective hi hi' (h.symm.trans h')

/-- Under a constant map the pushforward is the identity and nothing else. -/
theorem isPointPushforward_const_iff {S : Surface.{w + 1} false}
    (e : Surface.plane.{w + 1} false ⟶ S) (i : M.carrier ⥤ M.carrier) :
    IsPointPushforward (SSet.const (PrTensor.PrOp.pt M)) e M M i ↔ i = 𝟭 M.carrier := by
  have h₀ : IsPointPushforward (SSet.const (PrTensor.PrOp.pt M)) e M M (𝟭 M.carrier) := by
    obtain ⟨hF, hσ⟩ := PrTensor.OperadObjectSanity.σ_pt M
    refine ⟨hF, Eq.trans ?_ hσ⟩
    change (PrTensor.PrOp.{w} k).map _ _ = (PrTensor.PrOp.{w} k).map _ _
    exact congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => (PrTensor.PrOp.{w} k).map f.op (PrTensor.PrOp.pt M))
      (Subsingleton.elim _ _)
  exact ⟨fun h => isPointPushforward_unique h h₀, fun h => h ▸ h₀⟩

/-- A constant map gives the marked plane no module: the action starts at three categories. -/
theorem not_isMarkedPointModuleOf_const
    (E : TensorCat.BraidedModuleCategory A.carrier M.carrier) :
    ¬ IsMarkedPointModuleOf (SSet.const (PrTensor.PrOp.pt M)) A M E := by
  rintro ⟨⟨t, _, _, _, _, _, -, ⟨_, _, ⟨h, a, ht, -⟩, -⟩, -⟩, -⟩
  have h₁ := congrArg (fun z => (PrTensor.PrOp.{w} k).δ 1 ((PrTensor.PrOp.{w} k).δ 2 z)) ht
  simp only [← SSet.δ_naturality_apply, InfinityCat.const_app_vertex] at h₁
  rw [PrTensor.PrOp.δ_two_triangle, PrTensor.PrOp.δ_one_edge] at h₁
  exact absurd (congrArg Sigma.fst (PrTensor.PrOp.vertex_injective h₁))
    (show ¬ (1 : ℕ) = 3 by decide)

omit [BraidedCategory A.carrier] [MonoidalRightAction A.carrier M.carrier] in
/-- A constant map does not multiply discs beside the marked plane: the multiplication starts at
three categories. -/
theorem not_sendsMulBesideMarkedToTensor_const :
    ¬ SendsMulBesideMarkedToTensor (SSet.const (PrTensor.PrOp.pt M)) A M := by
  rintro ⟨x, _, -, _, hx, -⟩
  have h₁ := congrArg (fun z => (PrTensor.PrOp.{w} k).δ 1 ((PrTensor.PrOp.{w} k).δ 2 z)) hx
  simp only [← SSet.δ_naturality_apply, InfinityCat.const_app_vertex] at h₁
  rw [PrTensor.PrOp.δ_two_triangle, PrTensor.PrOp.δ_one_edge] at h₁
  exact absurd (congrArg Sigma.fst (PrTensor.PrOp.vertex_injective h₁))
    (show ¬ (1 : ℕ) = 3 by decide)

omit [BraidedCategory A.carrier] [MonoidalRightAction A.carrier M.carrier] in
/-- Beside the marked plane the forgettings go to the projections, the multiplication to
`(m, a, b) ↦ (m, a ⊗ b)` and the multiplication of unmarked planes to the tensor product. -/
theorem app_edges_of_sendsMulBesideMarkedToTensor
    {H : (Disk2MkdOp.{w + 1}).toSSet ⟶ PrTensor.PrOp.{w} k}
    (h : SendsMulBesideMarkedToTensor H A M) {x y : (Disk2MkdOp.{w + 1}).toSSet _⦋2⦌}
    (hl : IsMulBesideLifts x.1 y.1) :
    ∃ tensor : PrTensor.IsCocontinuousMultilinear k
        (PrTensor.PrOp.Fam.uncurry₂ (curriedTensor A.carrier)),
      H.app _ ((Disk2MkdOp.{w + 1}).toSSet.δ 2 x) =
        PrTensor.PrOp.edge (PrTensor.PrOp.Fam.actionTensorHom A M tensor) ∧
      H.app _ ((Disk2MkdOp.{w + 1}).toSSet.δ 0 x) =
        PrTensor.PrOp.edge (PrTensor.PrOp.Fam.Hom.proj (PrTensor.PrOp.Fam.pair M A) 1) ∧
      H.app _ ((Disk2MkdOp.{w + 1}).toSSet.δ 2 y) =
        PrTensor.PrOp.edge (PrTensor.PrOp.Fam.Hom.tripleSndThd M A A) ∧
      H.app _ ((Disk2MkdOp.{w + 1}).toSSet.δ 0 y) =
        PrTensor.PrOp.edge (PrTensor.PrOp.Fam.tensorHom A tensor) := by
  obtain ⟨x', y', hl', tensor, h₁, h₂⟩ := h
  obtain ⟨hx, hy⟩ := isMulBesideLifts_unique hl' hl
  obtain rfl := Subtype.ext hx
  obtain rfl := Subtype.ext hy
  refine ⟨tensor, ?_, ?_, ?_, ?_⟩
  · exact (SSet.δ_naturality_apply H 2 _).trans
      ((congrArg ((PrTensor.PrOp.{w} k).δ 2) h₁).trans (PrTensor.PrOp.δ_two_triangle _ _ _))
  · exact (SSet.δ_naturality_apply H 0 _).trans
      ((congrArg ((PrTensor.PrOp.{w} k).δ 0) h₁).trans (PrTensor.PrOp.δ_zero_triangle _ _ _))
  · exact (SSet.δ_naturality_apply H 2 _).trans
      ((congrArg ((PrTensor.PrOp.{w} k).δ 2) h₂).trans (PrTensor.PrOp.δ_two_triangle _ _ _))
  · exact (SSet.δ_naturality_apply H 0 _).trans
      ((congrArg ((PrTensor.PrOp.{w} k).δ 0) h₂).trans (PrTensor.PrOp.δ_zero_triangle _ _ _))

omit [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
  [MonoidalRightAction A.carrier M.carrier] in
/-- The map determines the tensor product that discs beside the marked plane multiply by. -/
theorem sendsMulBesideMarkedToTensor_unique
    {H : (Disk2MkdOp.{w + 1}).toSSet ⟶ PrTensor.PrOp.{w} k}
    (T T' : MonoidalCategory A.carrier)
    (h : @SendsMulBesideMarkedToTensor k _ H A M T)
    (h' : @SendsMulBesideMarkedToTensor k _ H A M T') :
    PrTensor.PrOp.Fam.uncurry₂ (@curriedTensor A.carrier _ T) =
      PrTensor.PrOp.Fam.uncurry₂ (@curriedTensor A.carrier _ T') := by
  obtain ⟨x, y, hl⟩ := exists_isMulBesideLifts.{w}
  obtain ⟨_, -, -, -, e⟩ := @app_edges_of_sendsMulBesideMarkedToTensor k _ A M T H h
    ⟨x, hl.1.mem_disk2MkdOp⟩ ⟨y, hl.2.mem_disk2MkdOp⟩ hl
  obtain ⟨_, -, -, -, e'⟩ := @app_edges_of_sendsMulBesideMarkedToTensor k _ A M T' H h'
    ⟨x, hl.1.mem_disk2MkdOp⟩ ⟨y, hl.2.mem_disk2MkdOp⟩ hl
  have := congrArg PrTensor.PrOp.Fam.Hom.multi (PrTensor.PrOp.edge_injective (e.symm.trans e'))
  simpa only [PrTensor.PrOp.Fam.tensorHom, PrTensor.PrOp.Fam.Hom.multi_ofMulti] using this

/-- Factorization homology with given coefficients determines the twist and the monodromy, its
coefficients have a twist for balancing, the balancing of the module is determined, and no
constant map is one. -/
theorem isMarkedFactorizationHomologyOf_coefficients {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k}
    {θ θ' : 𝟭 A.carrier ≅ 𝟭 A.carrier}
    {E E' : TensorCat.BraidedModuleCategory A.carrier M.carrier}
    {φ φ' : 𝟭 M.carrier ≅ 𝟭 M.carrier} (h : IsMarkedFactorizationHomologyOf 𝔾 A θ M E φ)
    (h' : IsMarkedFactorizationHomologyOf 𝔾 A θ' M E' φ') :
    TensorCat.IsTwist θ ∧ θ = θ' ∧ (∀ m a, E.aut m a = E'.aut m a) ∧ φ = φ' ∧
      𝔾 ≠ SSet.const (PrTensor.PrOp.pt M) := by
  refine ⟨?_, ?_, isMarkedPointModuleOf_unique h.2.2.1 h'.2.2.1, ?_,
    fun e => not_isMarkedPointModuleOf_const E
      (SSet.comp_const ((Disk2MkdOp.{w + 1}).ι) (PrTensor.PrOp.pt M) ▸ e ▸ h.2.2.1)⟩
  · exact IsDiskAlgebraOf.isTwist h.2.1
  · exact IsDiskAlgebraOf.twist_unique h.2.1 h'.2.1
  · obtain ⟨x, ⟨γ, hγ, hx⟩, hφ⟩ := h.2.2.2
    obtain ⟨x', ⟨γ', hγ', hx'⟩, hφ'⟩ := h'.2.2.2
    obtain rfl : γ = γ' := Path.ext (funext fun t => (hγ t).trans (hγ' t).symm)
    obtain rfl : x = x' := hx.unique hx'
    ext m
    exact congrArg (fun a => (PrTensor.PrOp.Fam.Hom.multiIso a).hom.app (fun _ => m))
      (PrTensor.PrOp.homotopy_injective (hφ.symm.trans hφ'))

/-- The coefficients are linear categories in the sense of the source: the tensor product of `A`
and its action on `M` are `k`-linear and cocontinuous in each variable. -/
theorem isMarkedFactorizationHomologyOf_cocontinuous {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k}
    {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} {E : TensorCat.BraidedModuleCategory A.carrier M.carrier}
    {φ : 𝟭 M.carrier ≅ 𝟭 M.carrier} (h : IsMarkedFactorizationHomologyOf 𝔾 A θ M E φ) :
    PrTensor.IsCocontinuousMultilinear k (PrTensor.PrOp.Fam.uncurry₂ (curriedTensor A.carrier)) ∧
      PrTensor.IsCocontinuousMultilinear k (PrTensor.PrOp.Fam.uncurry₂
        (MonoidalRightAction.curriedAction A.carrier M.carrier).flip) := by
  obtain ⟨-, -, ⟨⟨_, _, _, _, _, _, -, ⟨ht, ha, -⟩, -⟩, -⟩, -⟩ := h
  exact ⟨ht, ha⟩

/-- **Uniqueness of the extension.**  Two factorization homologies that agree on marked discs have
values at every small marked surface, one category each, that are joined by an invertible edge. -/
theorem isMarkedFactorizationHomologyOf_values_unique
    {𝔾 𝔾' : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k} {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}
    {E : TensorCat.BraidedModuleCategory A.carrier M.carrier} {φ : 𝟭 M.carrier ≅ 𝟭 M.carrier}
    (h : IsMarkedFactorizationHomologyOf 𝔾 A θ M E φ)
    (h' : IsMarkedFactorizationHomologyOf 𝔾' A θ M E φ)
    (hD : (Disk2MkdOp.{w + 1}).ι ≫ 𝔾 = (Disk2MkdOp.{w + 1}).ι ≫ 𝔾')
    (S : MarkedPointSurface.{w + 1}) [hS : Small.{w} S.surface] :
    ∃ (x x' : (InfinityCat.underlying (PrTensor.PrOp.proj.{w} k) : SSet.{w + 2}) _⦋0⦌)
      (e : SSet.Edge x x'), x.1 = 𝔾.app _ (Mkd2Op.vertex S).1 ∧
        x'.1 = 𝔾'.app _ (Mkd2Op.vertex S).1 ∧ InfinityCat.IsInvertibleEdge e := by
  obtain ⟨c, x, hc, hx, hcol⟩ := h.1.2.2.2 S hS
  obtain ⟨c', x', hc', hx', hcol'⟩ := h'.1.2.2.2 S hS
  obtain ⟨e, he⟩ := hcol.exists_isInvertibleEdge hcol' (by
    rw [← cancel_mono (InfinityCat.underlying (PrTensor.PrOp.proj.{w} k)).ι, Category.assoc,
      Category.assoc, hc, hc']
    refine (ι₀_cocone_preimage_comp _ _ _ 𝔾).trans (Eq.trans ?_
      (ι₀_cocone_preimage_comp _ _ _ 𝔾').symm)
    rw [Category.assoc, hD, ← Category.assoc])
  exact ⟨x, x', e, hx, hx', he⟩

/-- **Value.**  The loop of the marked plane that undoes, at each time, the counterclockwise
turn of discs that gives `θ` goes to the balancing `φ` itself, not to its inverse. -/
theorem app_turn_of_inverse_rotation {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k}
    {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} {E : TensorCat.BraidedModuleCategory A.carrier M.carrier}
    {φ : 𝟭 M.carrier ≅ 𝟭 M.carrier} (h : IsMarkedFactorizationHomologyOf 𝔾 A θ M E φ)
    (γ : Path (𝟙 (Mfld2Op.single (Surface.plane.{w + 1} false))) (𝟙 _))
    (hγ : ∀ t : unitInterval,
      (Disk2Op.PlanesEmbedding.toHom.{w + 1} (Disk2Op.rotationIsotopy t)) ≫ γ t = 𝟙 _)
    {x : (Mkd2Op.{w + 1}).1 _⦋2⦌} (hx : IsFirstMarkedLift x (OperadicNerve.homotopy γ)) :
    𝔾.app _ x = PrTensor.PrOp.homotopy (PrTensor.PrOp.Fam.twistCell M φ) := by
  obtain ⟨x', ⟨γ', hγ', hx'⟩, hφ⟩ := h.2.2.2
  obtain rfl : γ = γ' := Path.ext (funext fun t => by
    refine Eq.trans ?_ ((congrArg (fun f => centreTurn (1 - t) ≫ f) (hγ t)).trans
      ((Category.comp_id _).trans (hγ' t).symm))
    exact ((congrArg (· ≫ γ t) (centreTurn_comp_rotationIsotopy t)).trans
      (Category.id_comp _)).symm.trans (Category.assoc _ _ _))
  obtain rfl := hx.unique hx'
  exact hφ

end Values

section Pushforward

variable {k : Type w} [CommRing k] {A M : CategoryTheory.Pr.{w, w, w+1} k}

/-- The vertex of the marked plane. -/
abbrev markedVertex : (Mkd2Op.{u}).1 _⦋0⦌ :=
  ⟨OperadicNerve.pt _ _ markedPlane, mem_zero _⟩

/-- A marked point module is the value at the marked plane. -/
theorem app_markedVertex [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
    [MonoidalRightAction A.carrier M.carrier] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k}
    {E : TensorCat.BraidedModuleCategory A.carrier M.carrier}
    (h : IsMarkedPointModuleOf ((Disk2MkdOp.{w + 1}).ι ≫ 𝔾) A M E) :
    𝔾.app _ markedVertex = PrTensor.PrOp.pt M := by
  obtain ⟨⟨⟨t, _⟩, _, _, _, _, _, ⟨ht, -⟩, ⟨_, _, ⟨_, a, hG, -⟩, -⟩, -⟩, -⟩ := h
  change 𝔾.app _ t = _ at hG
  have hv : (Mkd2Op.{w + 1}).1.δ 0 ((Mkd2Op.{w + 1}).1.δ 0 t) = markedVertex := by
    refine Subtype.ext ?_
    have m := ht.2.1 (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2)
    change ∀ i : Fin (t.1.obj ⟨⟨2⟩⟩).1, (t.1.obj ⟨⟨2⟩⟩).2 i = _ at m
    have hc : (t.1.obj ⟨⟨2⟩⟩).1 = 1 := congrArg (fun z => (z.obj ⟨⟨2⟩⟩).1) ht.1
    have hX : t.1.obj ⟨⟨2⟩⟩ = Fam.singleObj _ _ markedPlane :=
      IsFirstMarked.eq m (fun i => (if_pos (Nat.lt_one_iff.1 i.isLt)).symm) hc
    refine (OperadicNerve.vertex_family _).symm.trans ?_
    exact congrArg OperadicNerve.vertex hX
  rw [← hv, SSet.δ_naturality_apply, SSet.δ_naturality_apply]
  exact (congrArg (fun z => (PrTensor.PrOp.{w} k).δ 0 ((PrTensor.PrOp.{w} k).δ 0 z)) hG).trans
    ((congrArg ((PrTensor.PrOp.{w} k).δ 0) (PrTensor.PrOp.δ_zero_triangle _ _ _)).trans
      (PrTensor.PrOp.δ_zero_edge _))

/-- The identity chart is the degenerate edge at the marked plane. -/
theorem chartEdge_id :
    chartEdge (𝟙 (Surface.plane.{u} false)) = (Mkd2Op.{u}).1.σ 0 markedVertex := by
  refine Subtype.ext (Eq.trans (congrArg OperadicNerve.edge ?_)
    (OperadicNerve.σ_zero_vertex (Fam.singleObj _ _ markedPlane.{u})).symm)
  exact Subtype.ext (funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
    rfl)

/-- **Value.**  Along the identity chart of the plane a marked point module `M` is pushed
forward by the identity of `M` and by nothing else. -/
theorem isPointPushforward_id_iff [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
    [MonoidalRightAction A.carrier M.carrier] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k}
    {E : TensorCat.BraidedModuleCategory A.carrier M.carrier}
    (h : IsMarkedPointModuleOf ((Disk2MkdOp.{w + 1}).ι ≫ 𝔾) A M E) (i : M.carrier ⥤ M.carrier) :
    IsPointPushforward 𝔾 (𝟙 (Surface.plane.{w + 1} false)) M M i ↔ i = 𝟭 M.carrier := by
  have h₀ : IsPointPushforward 𝔾 (𝟙 (Surface.plane.{w + 1} false)) M M (𝟭 M.carrier) := by
    obtain ⟨hF, hσ⟩ := PrTensor.OperadObjectSanity.σ_pt M
    refine ⟨hF, Eq.trans ?_ hσ⟩
    rw [chartEdge_id]
    exact (SSet.σ_naturality_apply 𝔾 0 _).trans
      (congrArg ((PrTensor.PrOp.{w} k).σ 0) (app_markedVertex h))
  exact ⟨fun h' => isPointPushforward_unique h' h₀, fun h' => h' ▸ h₀⟩

/-- An edge between single members over the identity of `⟨1⟩`. -/
theorem proj_app_singleHom {X Y : MarkedPointSurface.{u}} (f : X ⟶ Y)
    (hf : CoversMarks (singleHom f)) :
    (Mkd2Op.{u}).2.app _ (⟨OperadicNerve.edge (singleHom f), edge_mem _ hf⟩ :
        (Mkd2Op.{u}).1 _⦋1⦌) = (InfinityCat.NFin.{u + 1}).σ 0 (InfinityCat.NFin.pt 1) :=
  (OperadicNerve.proj_app_edge _).trans ((congrArg
    (fun α => ComposableArrows.mk₁ (X₀ := InfinityCat.FinPtd.of.{u + 1} 1)
      (X₁ := InfinityCat.FinPtd.of 1) α)
    (funext fun i => congrArg some (Subsingleton.elim (0 : Fin 1) i))).trans
    (nerve.σ_zero_nerveEquiv_symm (InfinityCat.FinPtd.of.{u + 1} 1)).symm)

/-- A map over pointed finite sets sends a morphism of single marked surfaces to a functor
between its values. -/
theorem exists_functor_of_singleHom {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k}
    (hp : 𝔾 ≫ PrTensor.PrOp.proj k = (Mkd2Op.{w + 1}).2) {X Y : MarkedPointSurface.{w + 1}}
    (f : X ⟶ Y) (hf : CoversMarks (singleHom f)) {C : CategoryTheory.Pr.{w, w, w+1} k}
    (hC : 𝔾.app _ (⟨OperadicNerve.pt _ _ X, mem_zero _⟩ : (Mkd2Op.{w + 1}).1 _⦋0⦌) =
      PrTensor.PrOp.pt C) :
    ∃ (D : CategoryTheory.Pr.{w, w, w+1} k) (F : C.carrier ⥤ D.carrier) (hF : _),
      𝔾.app _ (⟨OperadicNerve.pt _ _ Y, mem_zero _⟩ : (Mkd2Op.{w + 1}).1 _⦋0⦌) =
          PrTensor.PrOp.pt D ∧
        𝔾.app _ (⟨OperadicNerve.edge (singleHom f), edge_mem _ hf⟩ : (Mkd2Op.{w + 1}).1 _⦋1⦌) =
          PrTensor.PrOp.edge (PrTensor.PrOp.Fam.Hom.ofFunctor F hF) := by
  let e : (Mkd2Op.{w + 1}).1 _⦋1⦌ := ⟨OperadicNerve.edge (singleHom f), edge_mem _ hf⟩
  have he : (PrTensor.PrOp.proj.{w} k).app _ (𝔾.app _ e) =
      (InfinityCat.NFin.{w + 2}).σ 0 (InfinityCat.NFin.pt 1) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hp (op ⦋1⦌)) e).trans (proj_app_singleHom f hf)
  have hv : (PrTensor.PrOp.proj.{w} k).app _
      (𝔾.app _ (⟨OperadicNerve.pt _ _ Y, mem_zero _⟩ : (Mkd2Op.{w + 1}).1 _⦋0⦌)) =
        InfinityCat.NFin.pt 1 :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hp (op ⦋0⦌)) _).trans
      (OperadicNerve.proj_pt _ _ Y)
  obtain ⟨D, hD⟩ := PrTensor.PrOp.exists_eq_pt_of_proj_app_eq _ hv
  obtain ⟨F, hF, hE⟩ := PrTensor.PrOp.exists_edge_ofFunctor_eq (C := C) (D := D) (𝔾.app _ e)
    ((SSet.δ_naturality_apply 𝔾 1 e).symm.trans
      ((congrArg (𝔾.app _) (Subtype.ext (δ_one_edge _))).trans hC))
    ((SSet.δ_naturality_apply 𝔾 0 e).symm.trans
      ((congrArg (𝔾.app _) (Subtype.ext (δ_zero_edge _))).trans hD)) he
  exact ⟨D, F, hF, hD, hE⟩

/-- Factorization homology pushes its coefficient forward along every chart of every surface,
by a functor that is additive, linear and cocontinuous. -/
theorem exists_isPointPushforward_of_factorizationHomology [MonoidalCategory A.carrier]
    [BraidedCategory A.carrier] [MonoidalRightAction A.carrier M.carrier]
    {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k} {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}
    {E : TensorCat.BraidedModuleCategory A.carrier M.carrier} {φ : 𝟭 M.carrier ≅ 𝟭 M.carrier}
    (h : IsMarkedFactorizationHomologyOf 𝔾 A θ M E φ) {S : Surface.{w + 1} false}
    (e : Surface.plane.{w + 1} false ⟶ S) :
    ∃ (D : CategoryTheory.Pr.{w, w, w+1} k) (i : M.carrier ⥤ D.carrier),
      IsPointPushforward 𝔾 e M D i ∧
        i.Additive ∧ i.Linear k ∧ PreservesColimitsOfSize.{w, w} i := by
  obtain ⟨D, F, hF, -, hE⟩ := exists_functor_of_singleHom h.1.2.2.1.1 (chartHom e)
    (coversMarks_chartHom e) (app_markedVertex h.2.2.1)
  exact ⟨D, F, ⟨hF, hE⟩, hF⟩

/-- The morphism of marked surfaces from a chart to its composite with an embedding. -/
def chartPush {S T : Surface.{u} false} (e : Surface.plane.{u} false ⟶ S) (g : S ⟶ T) :
    ofChart e ⟶ ofChart (e ≫ g) :=
  ⟨g, (ofChart_comp e g).2⟩

theorem coversMarks_chartPush {S T : Surface.{u} false} (e : Surface.plane.{u} false ⟶ S)
    (g : S ⟶ T) : CoversMarks (singleHom (chartPush e g)) := fun j q hq => by
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) j 0
  obtain rfl := Finset.mem_singleton.1 hq
  exact ⟨0, chartPush e g, rfl, (Surface.forget false).map e origin,
    ((Surface.forget false).map_comp_apply e g origin).symm⟩

/-- The pushforward goes to the value at the surface marked at the centre of the chart. -/
theorem app_ofChart {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k} {S : Surface.{w + 1} false}
    {e : Surface.plane.{w + 1} false ⟶ S} {D : CategoryTheory.Pr.{w, w, w+1} k}
    {i : M.carrier ⥤ D.carrier} (h : IsPointPushforward 𝔾 e M D i) :
    𝔾.app _ (Mkd2Op.vertex (ofChart e)) = PrTensor.PrOp.pt D := by
  rw [show Mkd2Op.vertex (ofChart e) = (Mkd2Op.{w + 1}).1.δ 0 (chartEdge e) from
    Subtype.ext (δ_zero_edge _).symm, SSet.δ_naturality_apply, h.2]
  exact PrTensor.PrOp.δ_zero_edge _

/-- The pushforward is natural: along `e ≫ g` it is, up to isomorphism, the pushforward along
`e` followed by the value of the map on `g`. -/
theorem isPointPushforward_comp {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k}
    (hp : 𝔾 ≫ PrTensor.PrOp.proj k = (Mkd2Op.{w + 1}).2) {S T : Surface.{w + 1} false}
    {e : Surface.plane.{w + 1} false ⟶ S} (g : S ⟶ T) {D D' : CategoryTheory.Pr.{w, w, w+1} k}
    {i : M.carrier ⥤ D.carrier} {i' : M.carrier ⥤ D'.carrier}
    (h : IsPointPushforward 𝔾 e M D i) (h' : IsPointPushforward 𝔾 (e ≫ g) M D' i') :
    ∃ (G : D.carrier ⥤ D'.carrier) (hG : _),
      𝔾.app _ (⟨OperadicNerve.edge (singleHom (chartPush e g)),
          edge_mem _ (coversMarks_chartPush e g)⟩ : (Mkd2Op.{w + 1}).1 _⦋1⦌) =
        PrTensor.PrOp.edge (PrTensor.PrOp.Fam.Hom.ofFunctor G hG) ∧ Nonempty (i' ≅ i ⋙ G) := by
  obtain ⟨D'', G, hG, hT, hE⟩ :=
    exists_functor_of_singleHom hp (chartPush e g) (coversMarks_chartPush e g) (app_ofChart h)
  obtain rfl := PrTensor.PrOp.pt_injective ((app_ofChart h').symm.trans hT)
  obtain ⟨hi, h⟩ := h
  obtain ⟨hi', h'⟩ := h'
  refine ⟨G, hG, hE, (PrTensor.OperadObjectSanity.exists_two_simplex_ofFunctor_iff hi hG hi').1 ?_⟩
  have hc : singleHom (chartHom (e ≫ g)) = singleHom (chartHom e) ≫ singleHom (chartPush e g) :=
    Subtype.ext (funext fun j => by
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) j 0
      rfl)
  have hm : OperadicNerve.triangle (singleHom (chartHom e)) (singleHom (chartPush e g))
      ((Path.refl _).cast hc rfl) ∈ coveringSubcomplex.{w + 1}.obj (op ⦋2⦌) :=
    triangle_mem _ (coversMarks_chartHom e) (coversMarks_chartPush e g)
      (coversMarks_chartHom (e ≫ g))
  refine ⟨𝔾.app _ ⟨_, hm⟩, ?_, ?_, ?_⟩
  · exact (SSet.δ_naturality_apply 𝔾 (2 : Fin 3) _).symm.trans
      ((congrArg (𝔾.app _) (Subtype.ext (δ_two_triangle _ _ _))).trans h)
  · exact (SSet.δ_naturality_apply 𝔾 (0 : Fin 3) _).symm.trans
      ((congrArg (𝔾.app _) (Subtype.ext (δ_zero_triangle _ _ _))).trans hE)
  · exact (SSet.δ_naturality_apply 𝔾 (1 : Fin 3) _).symm.trans
      ((congrArg (𝔾.app _) (Subtype.ext (δ_one_triangle _ _ _))).trans h')

/-- An embedding of the marked plane in a surface marked at the centre of a chart is an edge; it is
that of the chart which it is. -/
theorem edge_eq_chartEdge {S : Surface.{u} false} (e : Surface.plane.{u} false ⟶ S)
    {X : MarkedPointSurface.{u}} (hX : X = ofChart e) (f : markedPlane.{u} ⟶ X)
    (hf : HEq f.1 e) (hc : CoversMarks (singleHom f)) :
    (⟨OperadicNerve.edge (singleHom f), edge_mem _ hc⟩ : (Mkd2Op.{u}).1 _⦋1⦌) = chartEdge e := by
  subst hX
  obtain rfl : f = chartHom e := Subtype.ext (eq_of_heq hf)
  rfl

/-- **Choices.**  The pushforward depends on the marked point alone: along two charts with the
same centre it is the same functor up to isomorphism. -/
theorem isPointPushforward_iso_of_centre_eq {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k}
    {S : Surface.{w + 1} false} {e e' : Surface.plane.{w + 1} false ⟶ S}
    (h₀ : Surface.Hom.toContinuousMap e (ModelDisk.ofPlane 0) =
      Surface.Hom.toContinuousMap e' (ModelDisk.ofPlane 0))
    {D : CategoryTheory.Pr.{w, w, w+1} k} {i i' : M.carrier ⥤ D.carrier}
    (h : IsPointPushforward 𝔾 e M D i) (h' : IsPointPushforward 𝔾 e' M D i') :
    Nonempty (i ≅ i') := by
  obtain ⟨γ, hγ⟩ := Surface.joinedIn_of_map_origin_eq h₀
  let f (t : unitInterval) : markedPlane.{w + 1} ⟶ ofChart e := ⟨γ t, fun p =>
    Finset.mem_singleton.trans (Iff.trans ⟨fun hp => Surface.Hom.injective (γ t)
      (hp.trans (hγ t).symm), fun hp => (congrArg _ hp).trans (hγ t)⟩
        (Finset.mem_singleton (a := ModelDisk.ofPlane.{w + 1} 0) (b := p)).symm)⟩
  have hf : Continuous fun t => singleHom (f t) := by
    refine Fam.Hom.continuous_ofIndexed (X := Fam.singleObj MarkedPointSurface.forget _ _)
      (Y := Fam.singleObj _ _ (ofChart e)) (fun _ => 0) (fun t _ => f t) _ _ fun _ => ?_
    exact Continuous.subtype_mk γ.continuous _
  have hc (t : unitInterval) : CoversMarks (singleHom (f t)) := fun j q hq => by
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) j 0
    exact ⟨0, f t, rfl, ModelDisk.ofPlane 0, (hγ t).trans (Finset.mem_singleton.1 hq).symm⟩
  have hX : ofChart e = ofChart e' := by
    unfold ofChart
    simp only [h₀]
  have hD := app_ofChart h
  obtain ⟨hi, h⟩ := h
  obtain ⟨hi', h'⟩ := h'
  obtain ⟨hF, hσ⟩ := PrTensor.OperadObjectSanity.σ_pt D
  let γ' : Path (singleHom (f 0)) (singleHom (f 1)) := ⟨⟨_, hf⟩, rfl, rfl⟩
  have hm : OperadicNerve.homotopy γ' ∈ coveringSubcomplex.{w + 1}.obj (op ⦋2⦌) :=
    triangle_mem _ (hc 1) (coversMarks_id _) (hc 0)
  refine Nonempty.map (fun φ : i ≅ i' ⋙ 𝟭 D.carrier => φ ≪≫ i'.rightUnitor)
    ((PrTensor.OperadObjectSanity.exists_two_simplex_ofFunctor_iff hi' hF hi).1
      ⟨𝔾.app _ ⟨_, hm⟩, ?_, ?_, ?_⟩)
  · refine (SSet.δ_naturality_apply 𝔾 (2 : Fin 3) _).symm.trans ((congrArg (𝔾.app _) ?_).trans h')
    exact (Subtype.ext (δ_two_homotopy γ')).trans
      (edge_eq_chartEdge e' hX (f 1) (heq_of_eq γ.target) (hc 1))
  · refine (SSet.δ_naturality_apply 𝔾 (0 : Fin 3) _).symm.trans ?_
    refine (congrArg (𝔾.app _) (a₂ := (Mkd2Op.{w + 1}).1.σ 0 (Mkd2Op.vertex (ofChart e)))
      (Subtype.ext ((δ_zero_homotopy γ').trans (OperadicNerve.σ_zero_vertex _).symm))).trans ?_
    exact (SSet.σ_naturality_apply 𝔾 0 _).trans ((congrArg _ hD).trans hσ)
  · refine (SSet.δ_naturality_apply 𝔾 (1 : Fin 3) _).symm.trans ((congrArg (𝔾.app _) ?_).trans h)
    exact (Subtype.ext (δ_one_homotopy γ')).trans
      (edge_eq_chartEdge e rfl (f 0) (heq_of_eq γ.source) (hc 0))

/-- **Value.**  Factorization homology with coefficients in `M` pushes `M` forward along every
oriented embedding of the plane in itself that fixes the origin, and the functor is isomorphic to
the identity of `M`. -/
theorem exists_isPointPushforward_iso_id [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
    [MonoidalRightAction A.carrier M.carrier] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k}
    {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} {E : TensorCat.BraidedModuleCategory A.carrier M.carrier}
    {φ : 𝟭 M.carrier ≅ 𝟭 M.carrier} (h : IsMarkedFactorizationHomologyOf 𝔾 A θ M E φ)
    {e : Surface.plane.{w + 1} false ⟶ Surface.plane.{w + 1} false}
    (h₀ : Surface.Hom.toContinuousMap e (ModelDisk.ofPlane 0) = ModelDisk.ofPlane 0) :
    ∃ i : M.carrier ⥤ M.carrier, IsPointPushforward 𝔾 e M M i ∧ Nonempty (i ≅ 𝟭 M.carrier) := by
  have h₁ := (isPointPushforward_id_iff h.2.2.1 _).2 rfl
  obtain ⟨D, i, hi, -⟩ := exists_isPointPushforward_of_factorizationHomology h e
  have hX : ofChart e = ofChart (𝟙 (Surface.plane.{w + 1} false)) := by
    unfold ofChart
    simp only [h₀]
    rfl
  obtain rfl : M = D := PrTensor.PrOp.pt_injective
    ((app_ofChart h₁).symm.trans (hX ▸ app_ofChart hi))
  exact ⟨i, hi, isPointPushforward_iso_of_centre_eq h₀ hi h₁⟩

end Pushforward


section Zero

open PrTensor PrTensor.PrOp PrTensor.PrOp.Fam

variable (k : Type w) [CommRing k]

/-- The zero category as a braided module category over itself. -/
def zeroModule : TensorCat.BraidedModuleCategory (PrCat.zero.{w} k).carrier
    (PrCat.zero.{w} k).carrier where
  aut _ _ := Iso.refl _
  aut_naturality _ _ := Subsingleton.elim _ _
  aut_action _ _ _ := Subsingleton.elim _ _
  aut_tensor _ _ _ := Subsingleton.elim _ _

/-- The zero algebra, marks forgotten, sends the cells of the marked plane to the zero category
as a module over itself with trivial monodromy. -/
theorem cells_zero :
    SendsMarkedCellsTo ((Disk2MkdOp.{w + 1}).ι ≫ Mkd2Op.forgetMarks ≫ zeroAlgebra k false)
      (PrCat.zero.{w} k) (PrCat.zero k) (zeroModule k) := by
  obtain ⟨⟨t, ht⟩, ⟨l, hl⟩, ⟨a, ha⟩, ⟨u₂, hu₂⟩, ⟨u, hu⟩, γ, hγ, x, hx⟩ := exists_lifts.{w + 1}
  have hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor (PrCat.zero.{w} k).carrier)) :=
    isCocontinuousMultilinear_uncurry₂ _
      (fun _ => PrCat.additive_linear_preservesColimits_zero k _)
      (fun _ => PrCat.additive_linear_preservesColimits_zero k _)
  have hM : IsCocontinuousMultilinear k (uncurry₂ (MonoidalRightAction.curriedAction
      (PrCat.zero.{w} k).carrier (PrCat.zero.{w} k).carrier).flip) :=
    isCocontinuousMultilinear_uncurry₂ _
      (fun _ => PrCat.additive_linear_preservesColimits_zero k _)
      (fun _ => PrCat.additive_linear_preservesColimits_zero k _)
  refine ⟨⟨t, ht.mem_disk2MkdOp⟩, ⟨l, hl.mem_disk2MkdOp⟩, ⟨a, ha.mem_disk2MkdOp⟩,
    ⟨u₂, hu₂.mem_disk2MkdOp⟩, ⟨u, hu.mem_disk2MkdOp⟩, ⟨x, hx.mem_disk2MkdOp⟩,
    ⟨ht, hl, ha, hu₂, hu, γ, hγ, hx⟩, ?_, hM, ?_⟩
  · have e : ∀ {z y} (h : Mkd2Op.IsFirstMarkedLift z y),
        ((Disk2MkdOp.{w + 1}).ι ≫ Mkd2Op.forgetMarks ≫ zeroAlgebra k false).app (op ⦋2⦌)
            ⟨z, h.mem_disk2MkdOp⟩ =
          (zeroAlgebra k false).app _ y := fun h => congrArg ((zeroAlgebra k false).app _) h.1
    rw [e ht, e hl, e ha, e hu₂, e hu]
    convert PrTensor.RightActionSanity.carriesRightAction_standard hA hM using 1
    all_goals refine zeroAlgebra_app_triangle _ _ _ ?_ ?_ ?_ _ _ _ ?_ ?_
    all_goals first
      | exact fun i => by fin_cases i <;> rfl
      | exact funext fun i => by fin_cases i <;> rfl
  · refine (congrArg ((zeroAlgebra k false).app _) hx.1).trans
      (zeroAlgebra_app_triangle _ _ _ ?_ ?_ ?_ _ _ _ ?_ ?_)
    all_goals first
      | exact fun i => by fin_cases i <;> rfl
      | exact funext fun i => by fin_cases i <;> rfl

/-- The zero algebra, marks forgotten, multiplies discs beside the marked plane by the tensor
product of the zero category. -/
theorem sendsMulBesideMarkedToTensor_zero :
    SendsMulBesideMarkedToTensor
      ((Disk2MkdOp.{w + 1}).ι ≫ Mkd2Op.forgetMarks ≫ zeroAlgebra k false) (PrCat.zero.{w} k)
      (PrCat.zero k) := by
  obtain ⟨x, y, hx, hy⟩ := exists_isMulBesideLifts.{w}
  have hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor (PrCat.zero.{w} k).carrier)) :=
    isCocontinuousMultilinear_uncurry₂ _
      (fun _ => PrCat.additive_linear_preservesColimits_zero k _)
      (fun _ => PrCat.additive_linear_preservesColimits_zero k _)
  refine ⟨⟨x, hx.mem_disk2MkdOp⟩, ⟨y, hy.mem_disk2MkdOp⟩, ⟨hx, hy⟩, ?_⟩
  convert TensorBesideSanity.isTensorBeside_standard (A := PrCat.zero.{w} k)
    (M := PrCat.zero k) hA using 1
  · refine (congrArg ((zeroAlgebra k false).app _) hx.1).trans
      (zeroAlgebra_app_triangle _ _ _ ?_ ?_ ?_ _ _ _ ?_ ?_)
    all_goals first
      | exact fun i => by fin_cases i <;> rfl
      | exact funext fun i => by
          fin_cases i <;> first | rfl | exact PrOp.Fam.Hom.index_proj _ _ _
  · refine (congrArg ((zeroAlgebra k false).app _) hy.1).trans
      (zeroAlgebra_app_triangle _ _ _ ?_ ?_ ?_ _ _ _ ?_ ?_)
    all_goals first
      | exact fun i => by fin_cases i <;> rfl
      | exact funext fun i => by fin_cases i <;> rfl

/-- Over a nontrivial ring the zero algebra, marks forgotten, gives no marked point module: its
values on the cells are those of the trivial module, but it is no algebra on discs, as a symmetric
monoidal map sends the empty surface to the unit, the category of `k`-modules, which is the zero
category for the zero ring alone. -/
theorem not_isMarkedPointModuleOf_zero [Nontrivial k] :
    ¬ IsMarkedPointModuleOf ((Disk2MkdOp.{w + 1}).ι ≫ Mkd2Op.forgetMarks ≫ zeroAlgebra k false)
      (PrCat.zero.{w} k) (PrCat.zero k) (zeroModule k) := by
  rintro ⟨-, -, ⟨θ, hθ⟩, -⟩
  rw [← Category.assoc unmarkedDiscs, unmarkedDiscs_ι, Category.assoc,
    ← Category.assoc Mkd2Op.unmarked, unmarked_comp_forgetMarks, Category.id_comp] at hθ
  exact not_isDiskAlgebraOf_zero k (PrCat.zero k) θ hθ

/-- The zero algebra, marks forgotten, pushes the zero category forward along every chart by its
identity. -/
theorem isPointPushforward_zero {S : Surface.{w + 1} false}
    (e : Surface.plane.{w + 1} false ⟶ S) :
    IsPointPushforward (Mkd2Op.forgetMarks ≫ zeroAlgebra k false) e (PrCat.zero.{w} k)
      (PrCat.zero k) (𝟭 _) := by
  refine ⟨PrCat.additive_linear_preservesColimits_zero k _, ?_⟩
  refine (congrArg ((zeroAlgebra k false).app _) (chartEdge_faces e).2.2).trans ?_
  change (zeroNerve k).app _ ((Mfld2Op.{w + 1} false).2.app _ _) = _
  refine (congrArg ((zeroNerve k).app _) (OperadicNerve.proj_app_edge _)).trans ?_
  change (CoherentNerve.ofNerve (PrOp.Fam.{w} k)).app (op ⦋1⦌)
    ((ComposableArrows.mk₁ _ : ComposableArrows FinPtd.{w + 2} 1) ⋙ zeroFunctor k) = _
  rw [CoherentNerve.mk₁_comp]
  refine congrArg PrOp.edge (zeroFam_hom_ext k ?_)
  exact funext fun i => congrArg some (Subsingleton.elim _ _)

/-- Over a nontrivial ring the zero algebra, marks forgotten, is no factorization homology with
coefficients in the zero category and the trivial module, twist and balancing. -/
theorem not_isMarkedFactorizationHomologyOf_zero [Nontrivial k] :
    ¬ IsMarkedFactorizationHomologyOf (Mkd2Op.forgetMarks ≫ zeroAlgebra k false) (PrCat.zero.{w} k)
      (Iso.refl _) (PrCat.zero k) (zeroModule k) (Iso.refl _) :=
  fun h => not_isMarkedPointModuleOf_zero k h.2.2.1

/-- The zero algebra, marks forgotten, sends the turn of the marked plane to the trivial
balancing of the zero category. -/
theorem app_turn_zero {γ : Path (𝟙 (Mfld2Op.single (Surface.plane.{w + 1} false))) (𝟙 _)}
    {x : (Mkd2Op.{w + 1}).1 _⦋2⦌} (hx : IsFirstMarkedLift x (OperadicNerve.homotopy γ)) :
    (Mkd2Op.forgetMarks ≫ zeroAlgebra k false).app _ x =
      PrOp.homotopy (twistCell (PrCat.zero.{w} k) (Iso.refl _)) := by
  refine (congrArg ((zeroAlgebra k false).app _) hx.1).trans
    (zeroAlgebra_app_triangle _ _ _ ?_ ?_ ?_ _ _ _ ?_ ?_)
  all_goals first
    | exact fun i => rfl
    | exact funext fun i => (by fin_cases i; rfl)

/-- **Value.**  The zero algebra, marks forgotten, sends the full turn, which has a lift, to the
trivial balancing. -/
theorem sendsTurnTo_zero :
    SendsTurnTo (Mkd2Op.forgetMarks ≫ zeroAlgebra k false) (PrCat.zero.{w} k) (Iso.refl _) := by
  obtain ⟨x, γ, hγ, hx⟩ := exists_turn.{w}
  exact ⟨x, ⟨γ, hγ, hx⟩, app_turn_zero k hx⟩

/-- **Example.**  Over the zero ring, whose modules form the zero category, the zero algebra,
marks forgotten, is the marked point module of the zero category acting on itself. -/
theorem isMarkedPointModuleOf_zero_zeroRing [Subsingleton k] :
    IsMarkedPointModuleOf ((Disk2MkdOp.{w + 1}).ι ≫ Mkd2Op.forgetMarks ≫ zeroAlgebra k false)
      (PrCat.zero.{w} k) (PrCat.zero k) (zeroModule k) := by
  refine ⟨cells_zero k, sendsMulBesideMarkedToTensor_zero k, ⟨Iso.refl _, ?_⟩, ?_,
    fun _ _ => PrOp.isCoCartesianEdge_proj _⟩
  · rw [← Category.assoc unmarkedDiscs, unmarkedDiscs_ι, Category.assoc,
      ← Category.assoc Mkd2Op.unmarked, unmarked_comp_forgetMarks, Category.id_comp]
    exact isDiskAlgebraOf_zeroAlgebra k
  · rw [Category.assoc, Category.assoc, zeroAlgebra_comp_proj, forgetMarks_comp_proj]

/-- **Example.**  Over the zero ring the zero algebra, marks forgotten, is factorization homology
with coefficients in the zero category, its trivial twist, monodromy and balancing: every cocone
in the contractible ∞-category of categories is a colimit. -/
theorem isMarkedFactorizationHomologyOf_zero_zeroRing [Subsingleton k] :
    IsMarkedFactorizationHomologyOf (Mkd2Op.forgetMarks ≫ zeroAlgebra k false) (PrCat.zero.{w} k)
      (Iso.refl _) (PrCat.zero k) (zeroModule k) (Iso.refl _) := by
  have hp : (Mkd2Op.forgetMarks ≫ zeroAlgebra k false) ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2 := by
    rw [Category.assoc, zeroAlgebra_comp_proj, forgetMarks_comp_proj]
  refine ⟨⟨isSymmetricMonoidal_proj_zeroRing,
    ⟨by rw [Category.assoc, hp], fun _ _ => PrOp.isCoCartesianEdge_proj _⟩,
    ⟨hp, fun _ _ => PrOp.isCoCartesianEdge_proj _⟩, fun S _ => ?_⟩, ?_,
    isMarkedPointModuleOf_zero_zeroRing k, sendsTurnTo_zero k⟩
  · let G := Mkd2Op.forgetMarks ≫ zeroAlgebra k false
    let m := Mkd2Op.vertex S
    have hR : (InfinityCat.subcomplexOverCocone (Mkd2Op.{w + 1}).2 Disk2MkdOp.{w + 1} m ≫
        (InfinityCat.underlying (Mkd2Op.{w + 1}).2).ι ≫ G) ≫ PrOp.proj k =
          SSet.const (InfinityCat.NFin.pt 1) := by
      simp only [Category.assoc]
      rw [show G ≫ PrOp.proj k = _ from hp, fibre_ι_comp, SSet.comp_const]
    let c := SSet.Subcomplex.lift _ (range_le_fibre _ _ _ hR)
    have hc : c ≫ (InfinityCat.underlying (PrOp.proj k)).ι = _ := SSet.Subcomplex.lift_ι _ _
    have hm : G.app _ m.1 ∈ (InfinityCat.underlying (PrOp.proj k)).obj (op ⦋0⦌) :=
      (vertex_mem_fibre_iff _ _ _).2 ((congrArg (fun f => f.app (op ⦋0⦌) m.1) hp).trans
        ((vertex_mem_fibre_iff _ _ _).1 m.2))
    refine ⟨c, ⟨_, hm⟩, hc, rfl, (extendsFromVertices_fibre 1).isColimitCocone ?_⟩
    rw [← cancel_mono (InfinityCat.underlying (PrOp.proj k)).ι, Category.assoc, hc]
    refine (ι₁_cocone_preimage_comp (Mkd2Op.{w + 1}).2 Disk2MkdOp.{w + 1} m G).trans ?_
    rfl
  · rw [← Category.assoc Mkd2Op.unmarked, unmarked_comp_forgetMarks, Category.id_comp]
    exact isDiskAlgebraOf_zeroAlgebra k

/-- **Non-example of the extension alone.**  Over the zero ring the map that drops the members
with a boundary point agrees on marked discs with a marked point module with trivial balancing;
but it is no factorization homology: it gives the half-plane no category. -/
theorem interiorMembers_not_factorizationHomology [Subsingleton k] :
    IsMarkedPointModuleOf ((Disk2MkdOp.{w + 1}).ι ≫ Mkd2Op.forgetMarks ≫ zeroAlgebra k false)
        (PrCat.zero.{w} k) (PrCat.zero k) (zeroModule k) ∧
      SendsTurnTo (Mkd2Op.forgetMarks ≫ zeroAlgebra k false) (PrCat.zero.{w} k) (Iso.refl _) ∧
      (Disk2MkdOp.{w + 1}).ι ≫ Mkd2Op.interiorMembers ≫ zeroNerve k =
        (Disk2MkdOp.{w + 1}).ι ≫ Mkd2Op.forgetMarks ≫ zeroAlgebra k false ∧
      ¬ IsMarkedFactorizationHomologyOf (Mkd2Op.interiorMembers ≫ zeroNerve k)
        (PrCat.zero.{w} k) (Iso.refl _) (PrCat.zero k) (zeroModule k) (Iso.refl _) := by
  refine ⟨isMarkedPointModuleOf_zero_zeroRing k, sendsTurnTo_zero k, ?_, fun h => ?_⟩
  · rw [← Category.assoc, Mkd2Op.ι_comp_interiorMembers, Category.assoc, ← forgetMarks_comp_proj]
    rfl
  · let S := MarkedPointSurface.unmarked MarkedPointSurfaceSanity.halfPlane.{w + 1}
    have h₀ : Mkd2Op.interiorMembers.app _ (Mkd2Op.vertex S).1 = InfinityCat.NFin.pt 0 :=
      Mkd2Op.interiorMembers_app_vertex_of_hasBoundary S
        MarkedPointSurfaceSanity.exists_isBoundaryPoint_halfPlane
    have h₁ := congrArg (fun f => f.app (op ⦋0⦌) (Mkd2Op.vertex S).1) h.1.2.2.1.1
    have h₂ := (congrArg (fun z => (PrOp.proj k).app (op ⦋0⦌) ((zeroNerve k).app _ z))
      h₀).symm.trans
      (h₁.trans ((InfinityCat.vertex_mem_fibre_iff _ _ _).1 (Mkd2Op.vertex S).2))
    exact absurd (InfinityCat.NFin.pt_injective
      ((PrOp.proj_app_ofNerve_app _).symm.trans h₂)) zero_ne_one

end Zero

section Nodes

/-- The coordinate along the collar of the image of the origin under an embedding of planes. -/
abbrev collarCoord (f : Surface.plane.{u} false ⟶ Surface.plane.{u} false) : ℝ :=
  ModelDisk.toPlane ((Surface.forget false).map f origin) 0

theorem collarCoord_planeProd (a b : IncreasingMap) :
    collarCoord.{u} (Surface.planeProd a b) = a 0 := by
  unfold collarCoord
  rw [Surface.toPlane_forget_map_planeProd, ModelDisk.toPlane_ofPlane]
  rfl

/-- The edges that occur as faces of the cells beside the marked plane, the marks forgotten. -/
def planeNode : Fin 12 → (Mfld2Op.{w + 1} false).1 _⦋1⦌ :=
  ![OperadicNerve.edge (attachMulHom (Surface.plane false)),
    OperadicNerve.edge (attachLeftHom (𝟙 (Surface.plane false)) Surface.isProperAtEnd_id),
    OperadicNerve.edge (forgetFirstHom (Surface.plane false)),
    OperadicNerve.edge (attachHom (𝟙 (Surface.plane false)) Surface.isProperAtEnd_id),
    OperadicNerve.edge (Fam.memberHom (withDisk (Surface.plane false)) 1),
    OperadicNerve.edge Disk2Op.mulMap.toHom,
    OperadicNerve.edge (attachMulHom _ ≫ attachHom (𝟙 (Surface.plane false))
      Surface.isProperAtEnd_id),
    OperadicNerve.edge (attachTwiceHom (𝟙 (Surface.plane false)) Surface.isProperAtEnd_id),
    OperadicNerve.edge (attachMulHom (Surface.plane false) ≫
      Fam.memberHom (withDisk (Surface.plane false)) 1),
    OperadicNerve.edge (besideDiskHom (Surface.plane false)),
    OperadicNerve.edge (attachEmptyHom (𝟙 (Surface.plane false)) Surface.isProperAtEnd_id),
    OperadicNerve.edge (𝟙 (Mfld2Op.single (Surface.plane false)))]

/-- The nodes of the faces `δ 0`, `δ 1`, `δ 2` of the nine cells beside the marked plane: the
five of the action, the loop, the turn and the two of the multiplication beside it. -/
def planeFace : Fin 9 → Fin 3 → Fin 12 :=
  ![![3, 6, 0], ![3, 7, 1], ![11, 6, 7], ![3, 10, 9], ![11, 11, 10], ![11, 3, 3],
    ![11, 11, 11], ![4, 8, 0], ![5, 8, 2]]

/-- The number of members at the end of an edge of surfaces and the members to which its index
map sends those at its origin. -/
def indexKey (e : (Mfld2Op.{w + 1} false).1 _⦋1⦌) : ℕ × List (Option ℕ) :=
  let F : ComposableArrows FinPtd.{w + 2} 1 := (Mfld2Op.{w + 1} false).2.app _ e
  ((F.obj 1).card, List.ofFn fun i => ((F.map' 0 1) i).map Fin.val)

theorem indexKey_edge {X Y : OperadicNerve.Fam (Surface.forget.{w + 1} false)
    (Surface.continuous_comp.{w + 1} false)} (f : X ⟶ Y) :
    indexKey (OperadicNerve.edge f) =
      (Y.1, List.ofFn fun i => (Fam.Hom.index f i).map Fin.val) := by
  unfold indexKey
  rw [show (Mfld2Op.{w + 1} false).2.app (op ⦋1⦌) (OperadicNerve.edge f) = _ from
    OperadicNerve.proj_app_edge f]
  rfl

/-- Apart from attaching and multiplying, whose origins differ by the mark, the faces are told
apart by their families, index maps and collar coordinates. -/
theorem planeNode_injective {a b : Fin 12} (h : planeNode.{w} a = planeNode b) :
    a = b ∨ (a = 3 ∧ b = 5) ∨ (a = 5 ∧ b = 3) := by
  have hkey : ∀ a, indexKey (planeNode.{w} a) =
      (![(2, [some 0, some 1, some 1]), (2, [some 0, some 0, some 1]),
        (2, [none, some 0, some 1]), (1, [some 0, some 0]), (1, [none, some 0]),
        (1, [some 0, some 0]), (1, [some 0, some 0, some 0]), (1, [some 0, some 0, some 0]),
        (1, [none, some 0, some 0]), (2, [some 0]), (1, [some 0]), (1, [some 0])] :
          Fin 12 → ℕ × List (Option ℕ)) a := fun a => by
    fin_cases a <;> exact (indexKey_edge _).trans (by rfl)
  have h67 : attachMulHom _ ≫ attachHom (𝟙 (Surface.plane.{w + 1} false))
      Surface.isProperAtEnd_id ≠ attachTwiceHom (𝟙 _) Surface.isProperAtEnd_id := fun h => by
    rw [attachTwiceHom, attachMulHom_comp_attachHom, attachLeftHom_comp_attachHom] at h
    have h₁ := congrArg (fun F => F.1 (2 : Fin 3)) h
    obtain ⟨-, he⟩ := Sigma.mk.inj (Sum.inr.inj h₁)
    have he' := eq_of_heq he
    change Surface.planeProd (exp.comp beyond) IncreasingMap.id ≫ 𝟙 _ =
      Surface.planeProd beyond IncreasingMap.id ≫ 𝟙 _ at he'
    rw [Category.comp_id, Category.comp_id] at he'
    have h₂ := congrArg collarCoord.{w + 1} he'
    rw [collarCoord_planeProd, collarCoord_planeProd] at h₂
    simp [beyond] at h₂
  have h1011 : attachEmptyHom (𝟙 (Surface.plane.{w + 1} false)) Surface.isProperAtEnd_id ≠
      𝟙 _ := fun h => by
    rw [attachEmptyHom, besideDiskHom_comp_attachHom,
      id_eq_pushHom₁ (𝟙 (Surface.plane.{w + 1} false)) Surface.isProperAtEnd_id] at h
    have h₁ := congrArg (fun F => F.1 (0 : Fin 1)) h
    obtain ⟨-, he⟩ := Sigma.mk.inj (Sum.inr.inj h₁)
    have he' := eq_of_heq he
    change Surface.push (𝟙 _) Surface.isProperAtEnd_id squeeze fixesNonpos_squeeze =
      Surface.push (𝟙 _) Surface.isProperAtEnd_id IncreasingMap.id fixesNonpos_id at he'
    rw [Surface.push_id_collar, Surface.push_id_collar] at he'
    have h₂ := congrArg (fun f : Surface.plane.{w + 1} false ⟶ Surface.plane false =>
      ModelDisk.toPlane ((Surface.forget false).map f (ModelDisk.ofPlane !₂[(2 : ℝ), 0])) 0) he'
    erw [Surface.toPlane_forget_map_planeProd, Surface.toPlane_forget_map_planeProd,
      ModelDisk.toPlane_ofPlane] at h₂
    exact absurd h₂ (squeeze_lt 2).ne
  have hpair : ∀ a b : Fin 12, (![(2, [some 0, some 1, some 1]), (2, [some 0, some 0, some 1]),
        (2, [none, some 0, some 1]), (1, [some 0, some 0]), (1, [none, some 0]),
        (1, [some 0, some 0]), (1, [some 0, some 0, some 0]), (1, [some 0, some 0, some 0]),
        (1, [none, some 0, some 0]), (2, [some 0]), (1, [some 0]), (1, [some 0])] :
          Fin 12 → ℕ × List (Option ℕ)) a =
      (![(2, [some 0, some 1, some 1]), (2, [some 0, some 0, some 1]),
        (2, [none, some 0, some 1]), (1, [some 0, some 0]), (1, [none, some 0]),
        (1, [some 0, some 0]), (1, [some 0, some 0, some 0]), (1, [some 0, some 0, some 0]),
        (1, [none, some 0, some 0]), (2, [some 0]), (1, [some 0]), (1, [some 0])] :
          Fin 12 → ℕ × List (Option ℕ)) b →
      a = b ∨ (a = 3 ∧ b = 5) ∨ (a = 5 ∧ b = 3) ∨
        (a, b) ∈ [(6, 7), (7, 6), (10, 11), (11, 10)] := by
    decide
  rcases hpair a b ((hkey a).symm.trans ((congrArg indexKey h).trans (hkey b))) with
    e | e | e | e
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr e)
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at e
  rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd (OperadicNerve.edge_injective h) h67
  · exact absurd (OperadicNerve.edge_injective h).symm h67
  · exact absurd (OperadicNerve.edge_injective h) h1011
  · exact absurd (OperadicNerve.edge_injective h).symm h1011

variable {c : Fin 9 → (Mkd2Op.{w + 1}).1 _⦋2⦌}
  (h : AreMarkedPlaneCells (c 0) (c 1) (c 2) (c 3) (c 4) (c 5)) (ht : IsClockwiseTurnCell (c 6))
  (hb : IsMulBesideLifts (c 7) (c 8))

include h ht hb in
/-- The faces of the cells beside the marked plane, the marks forgotten, are the nodes. -/
theorem forget_face_eq_node (a : Fin 9) (i : Fin 3) :
    forgetMarks.app _ ((Mkd2Op.{w + 1}).1.δ i (c a)) = planeNode (planeFace a i) := by
  obtain ⟨h0, h1, h2, h3, h4, γ, -, h5⟩ := h
  obtain ⟨δ', -, h6⟩ := ht
  refine (SSet.δ_naturality_apply forgetMarks i (c a)).trans ?_
  fin_cases a <;> fin_cases i
  · exact (congrArg _ h0.1).trans (OperadicNerve.δ_zero_triangle ..)
  · exact (congrArg _ h0.1).trans (OperadicNerve.δ_one_triangle ..)
  · exact (congrArg _ h0.1).trans (OperadicNerve.δ_two_triangle ..)
  · exact (congrArg _ h1.1).trans (OperadicNerve.δ_zero_triangle ..)
  · exact (congrArg _ h1.1).trans (OperadicNerve.δ_one_triangle ..)
  · exact (congrArg _ h1.1).trans (OperadicNerve.δ_two_triangle ..)
  · exact (congrArg _ h2.1).trans (OperadicNerve.δ_zero_homotopy ..)
  · exact (congrArg _ h2.1).trans (OperadicNerve.δ_one_homotopy ..)
  · exact (congrArg _ h2.1).trans (OperadicNerve.δ_two_homotopy ..)
  · exact (congrArg _ h3.1).trans (OperadicNerve.δ_zero_triangle ..)
  · exact (congrArg _ h3.1).trans (OperadicNerve.δ_one_triangle ..)
  · exact (congrArg _ h3.1).trans (OperadicNerve.δ_two_triangle ..)
  · exact (congrArg _ h4.1).trans (OperadicNerve.δ_zero_homotopy ..)
  · exact (congrArg _ h4.1).trans (OperadicNerve.δ_one_homotopy ..)
  · exact (congrArg _ h4.1).trans (OperadicNerve.δ_two_homotopy ..)
  · exact (congrArg _ h5.1).trans (OperadicNerve.δ_zero_homotopy ..)
  · exact (congrArg _ h5.1).trans (OperadicNerve.δ_one_homotopy ..)
  · exact (congrArg _ h5.1).trans (OperadicNerve.δ_two_homotopy ..)
  · exact (congrArg _ h6.1).trans (OperadicNerve.δ_zero_homotopy ..)
  · exact (congrArg _ h6.1).trans (OperadicNerve.δ_one_homotopy ..)
  · exact (congrArg _ h6.1).trans (OperadicNerve.δ_two_homotopy ..)
  · exact (congrArg _ hb.1.1).trans (OperadicNerve.δ_zero_triangle ..)
  · exact (congrArg _ hb.1.1).trans (OperadicNerve.δ_one_triangle ..)
  · exact (congrArg _ hb.1.1).trans (OperadicNerve.δ_two_triangle ..)
  · exact (congrArg _ hb.2.1).trans (OperadicNerve.δ_zero_triangle ..)
  · exact ((congrArg _ hb.2.1).trans (OperadicNerve.δ_one_triangle ..)).trans
      (congrArg OperadicNerve.edge (attachMulHom_comp_forget _).symm)
  · exact (congrArg _ hb.2.1).trans (OperadicNerve.δ_two_triangle ..)

include h hb in
/-- The embedding that attaches a disc starts at the marked plane, the multiplication of two
discs beside it at none. -/
theorem attach_face_ne_mul_face (a : Fin 9) (i : Fin 3) (ha : planeFace a i = 3) :
    (Mkd2Op.{w + 1}).1.δ i (c a) ≠ (Mkd2Op.{w + 1}).1.δ 0 (c 8) := fun he => by
  have hy := hb.2.2.1 (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)
  have hn : ((c 8).1.obj ⟨⟨1⟩⟩).1 = 2 := congrArg (fun z => (z.obj ⟨⟨1⟩⟩).1) hb.2.1
  have hv := congrArg (fun z => family ((Mkd2Op.{w + 1}).1.δ 1 z).1) he
  have key : ∀ {x : (Mkd2Op.{w + 1}).1 _⦋2⦌} {y : (Mfld2Op.{w + 1} false).1 _⦋2⦌} (v : Fin 3),
      IsFirstMarkedLift x y → (y.obj ⟨⟨v⟩⟩).1 = 2 → x.1.obj ⟨⟨v⟩⟩ ≠ (c 8).1.obj ⟨⟨1⟩⟩ := by
    intro x y v hx hy2 e
    have hm : ∀ j : Fin (x.1.obj ⟨⟨v⟩⟩).1,
        (x.1.obj ⟨⟨v⟩⟩).2 j = if j.val = 0 then markedPlane else plane :=
      hx.2.1 (SimplexCategory.const ⦋0⦌ ⦋2⦌ v)
    have hy : ∀ j : Fin ((c 8).1.obj ⟨⟨1⟩⟩).1, ((c 8).1.obj ⟨⟨1⟩⟩).2 j =
        if j.val = 0 ∧ 1 < 1 then markedPlane else plane := hy
    revert hm
    rw [e]
    intro hm
    exact absurd (congrArg (fun X : MarkedPointSurface.{w + 1} => X.marks.card)
      (((hy ⟨0, hn.symm ▸ Nat.zero_lt_two⟩).trans
        (if_neg fun c => absurd c.2 (show ¬ (1 : ℕ) < 1 by decide))).symm.trans
          ((hm _).trans (if_pos rfl)))) Nat.zero_ne_one
  obtain ⟨h0, h1, -, h3, -, γ, -, h5⟩ := h
  fin_cases a <;> fin_cases i <;> (first | (exact absurd ha (by decide)) | skip)
  · exact key 1 h0 rfl hv
  · exact key 1 h1 rfl hv
  · exact key 1 h3 rfl hv
  · exact key 0 h5 rfl hv
  · exact key 0 h5 rfl hv

include h ht hb in
/-- Equal faces of the cells beside the marked plane are equal nodes. -/
theorem planeFace_eq_of_face_eq (a b : Fin 9) (i j : Fin 3)
    (he : (Mkd2Op.{w + 1}).1.δ i (c a) = (Mkd2Op.{w + 1}).1.δ j (c b)) :
    planeFace a i = planeFace b j := by
  rcases planeNode_injective ((forget_face_eq_node h ht hb a i).symm.trans
    ((congrArg _ he).trans (forget_face_eq_node h ht hb b j))) with e | ⟨e, e'⟩ | ⟨e, e'⟩
  · exact e
  · have : b = 8 ∧ j = 0 :=
      (show ∀ b j, planeFace b j = 5 → b = 8 ∧ j = 0 by decide) b j e'
    obtain ⟨rfl, rfl⟩ := this
    exact absurd he (attach_face_ne_mul_face h hb a i e)
  · have : a = 8 ∧ i = 0 :=
      (show ∀ a i, planeFace a i = 5 → a = 8 ∧ i = 0 by decide) a i e
    obtain ⟨rfl, rfl⟩ := this
    exact absurd he.symm (attach_face_ne_mul_face h hb b j e')

end Nodes

section Values

open PrTensor PrTensor.PrOp PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k] (A M : CategoryTheory.Pr.{w, w, w+1} k)
  [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
  [MonoidalRightAction A.carrier M.carrier]
  (hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier)))
  (hM : IsCocontinuousMultilinear k
    (uncurry₂ (MonoidalRightAction.curriedAction A.carrier M.carrier).flip))

/-- The cells of a module category beside which `A` multiplies by its tensor product, with given
automorphisms for the loop and for the turn. -/
def moduleValues (z : actionHom A M hM ⟶ actionHom A M hM)
    (t : 𝟙 (Fam.single M) ⟶ 𝟙 (Fam.single M)) : Fin 9 → (PrOp.{w} k) _⦋2⦌ :=
  ![PrOp.triangle (actionTensorHom A M hA) (actionHom A M hM) (𝟙 _),
    PrOp.triangle (actionLeftHom A M hM) (actionHom A M hM) (𝟙 _),
    PrOp.homotopy (actionAssocCell A M hA hM),
    PrOp.triangle (actionUnitHom A M) (actionHom A M hM) (𝟙 _),
    PrOp.homotopy (Groupoid.inv (actionUnitCell A M hM)),
    PrOp.homotopy z, PrOp.homotopy t,
    PrOp.triangle (actionTensorHom A M hA) (Fam.Hom.proj (Fam.pair M A) 1) (𝟙 _),
    PrOp.triangle (Fam.Hom.tripleSndThd M A A) (tensorHom A hA) (𝟙 _)]

omit [BraidedCategory A.carrier] in
/-- The faces of the cells of a module category follow the table of the cells beside the marked
plane, the nodes being read as morphisms of families. -/
theorem moduleValues_faces (z : actionHom A M hM ⟶ actionHom A M hM)
    (t : 𝟙 (Fam.single M) ⟶ 𝟙 (Fam.single M)) (a : Fin 9) (i : Fin 3) :
    (PrOp.{w} k).δ i (moduleValues A M hA hM z t a) =
      (![PrOp.edge (actionTensorHom A M hA), PrOp.edge (actionLeftHom A M hM),
        PrOp.edge (Fam.Hom.tripleSndThd M A A), PrOp.edge (actionHom A M hM),
        PrOp.edge (Fam.Hom.proj (Fam.pair M A) 1), PrOp.edge (tensorHom A hA),
        PrOp.edge (actionTensorHom A M hA ≫ actionHom A M hM),
        PrOp.edge (actionLeftHom A M hM ≫ actionHom A M hM),
        PrOp.edge (actionTensorHom A M hA ≫ Fam.Hom.proj (Fam.pair M A) 1),
        PrOp.edge (actionUnitHom A M), PrOp.edge (actionUnitHom A M ≫ actionHom A M hM),
        PrOp.edge (𝟙 (Fam.single M))] : Fin 12 → (PrOp.{w} k) _⦋1⦌) (planeFace a i) := by
  fin_cases a <;> fin_cases i
  · exact PrOp.δ_zero_triangle ..
  · exact PrOp.δ_one_triangle ..
  · exact PrOp.δ_two_triangle ..
  · exact PrOp.δ_zero_triangle ..
  · exact PrOp.δ_one_triangle ..
  · exact PrOp.δ_two_triangle ..
  · exact PrOp.δ_zero_triangle ..
  · exact PrOp.δ_one_triangle ..
  · exact PrOp.δ_two_triangle ..
  · exact PrOp.δ_zero_triangle ..
  · exact PrOp.δ_one_triangle ..
  · exact PrOp.δ_two_triangle ..
  · exact PrOp.δ_zero_triangle ..
  · exact PrOp.δ_one_triangle ..
  · exact PrOp.δ_two_triangle ..
  · exact PrOp.δ_zero_triangle ..
  · exact PrOp.δ_one_triangle ..
  · exact PrOp.δ_two_triangle ..
  · exact PrOp.δ_zero_triangle ..
  · exact PrOp.δ_one_triangle ..
  · exact PrOp.δ_two_triangle ..
  · exact PrOp.δ_zero_triangle ..
  · exact PrOp.δ_one_triangle ..
  · exact PrOp.δ_two_triangle ..
  · exact PrOp.δ_zero_triangle ..
  · exact (PrOp.δ_one_triangle ..).trans
      (congrArg PrOp.edge (PrOp.Fam.actionTensorHom_comp_proj hA).symm)
  · exact PrOp.δ_two_triangle ..

variable {c : Fin 9 → (Disk2MkdOp.{w + 1}).toSSet _⦋2⦌}
  (h : AreMarkedPlaneCells (c 0).1 (c 1).1 (c 2).1 (c 3).1 (c 4).1 (c 5).1)
  (ht : IsClockwiseTurnCell (c 6).1) (hb : IsMulBesideLifts (c 7).1 (c 8).1)

include h ht hb in
omit [BraidedCategory A.carrier] in
/-- **Consistency.**  Wherever the cells beside the marked plane share a face, the cells of a
module category share it, for every loop and turn. -/
theorem moduleValues_consistent (z : actionHom A M hM ⟶ actionHom A M hM)
    (t : 𝟙 (Fam.single M) ⟶ 𝟙 (Fam.single M)) (a b : Fin 9) (i j : Fin 3)
    (he : (Disk2MkdOp.{w + 1}).toSSet.δ i (c a) = (Disk2MkdOp.{w + 1}).toSSet.δ j (c b)) :
    (PrOp.{w} k).δ i (moduleValues A M hA hM z t a) =
      (PrOp.{w} k).δ j (moduleValues A M hA hM z t b) := by
  refine (moduleValues_faces A M hA hM z t a i).trans
    ((congrArg _ ?_).trans (moduleValues_faces A M hA hM z t b j).symm)
  exact planeFace_eq_of_face_eq (c := fun a => (c a).1) h ht hb a b i j (congrArg Subtype.val he)

include h hb in
/-- A map that is an algebra on the discs without mark, is symmetric monoidal, and sends the
cells beside the marked plane to those of a module category is the marked point module exactly
for the monodromy that the loop is sent to. -/
theorem isMarkedPointModuleOf_values_iff
    (E : TensorCat.BraidedModuleCategory A.carrier M.carrier)
    (z : actionHom A M hM ⟶ actionHom A M hM) (t : 𝟙 (Fam.single M) ⟶ 𝟙 (Fam.single M))
    (H : (Disk2MkdOp.{w + 1}).toSSet ⟶ PrTensor.PrOp.{w} k)
    (hv : ∀ a, a ≠ 6 → H.app _ (c a) = moduleValues A M hA hM z t a)
    (hd : ∃ θ, IsDiskAlgebraOf (Mkd2Op.unmarkedDiscs ≫ H) A θ)
    (hs : IsSymMonFunctor ((Disk2MkdOp.{w + 1}).ι ≫ (Mkd2Op.{w + 1}).2) (PrOp.proj k) H) :
    IsMarkedPointModuleOf H A M E ↔ z = monodromyCell A M hM E := by
  constructor
  · rintro ⟨⟨_, _, _, _, _, x, ⟨-, -, -, -, -, γ, hγ, hx⟩, -, hM', hE⟩, -⟩
    obtain ⟨-, -, -, -, -, δ, hδ, hc⟩ := h
    obtain rfl : γ = δ := Path.ext (funext fun s => (hγ s).trans (hδ s).symm)
    obtain rfl : x = c 5 := Subtype.ext (hx.unique hc)
    exact PrOp.homotopy_injective ((hv 5 (by decide)).symm.trans hE)
  · rintro rfl
    refine ⟨⟨c 0, c 1, c 2, c 3, c 4, c 5, h, ?_, hM, hv 5 (by decide)⟩,
      ⟨c 7, c 8, hb, hA, hv 7 (by decide), hv 8 (by decide)⟩, hd, hs⟩
    rw [hv 0 (by decide), hv 1 (by decide), hv 2 (by decide), hv 3 (by decide), hv 4 (by decide)]
    exact PrTensor.RightActionSanity.carriesRightAction_standard hA hM

include ht in
omit [BraidedCategory A.carrier] in
/-- A map with these values on marked surfaces sends the turn to the balancing exactly when the
turn is sent to its cell. -/
theorem sendsTurnTo_values_iff (φ : 𝟭 M.carrier ≅ 𝟭 M.carrier)
    (z : actionHom A M hM ⟶ actionHom A M hM) (t : 𝟙 (Fam.single M) ⟶ 𝟙 (Fam.single M))
    (𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k)
    (hv : 𝔾.app _ (c 6).1 = moduleValues A M hA hM z t 6) :
    SendsTurnTo 𝔾 M φ ↔ t = twistCell M φ := by
  constructor
  · rintro ⟨x, ⟨γ, hγ, hx⟩, hφ⟩
    obtain ⟨δ, hδ, hc⟩ := ht
    obtain rfl : γ = δ := Path.ext (funext fun s => (hγ s).trans (hδ s).symm)
    obtain rfl := hx.unique hc
    exact PrOp.homotopy_injective (hv.symm.trans hφ)
  · rintro rfl
    exact ⟨(c 6).1, ht, hv⟩

end Values

section Example

open PrTensor PrTensor.PrOp PrTensor.PrOp.Fam MonodromyModels TensorProduct

/-- The cells beside the marked plane are cells of the marked discs. -/
theorem exists_planeCells : ∃ c : Fin 9 → (Disk2MkdOp.{w + 1}).toSSet _⦋2⦌,
    AreMarkedPlaneCells (c 0).1 (c 1).1 (c 2).1 (c 3).1 (c 4).1 (c 5).1 ∧
      IsClockwiseTurnCell (c 6).1 ∧ IsMulBesideLifts (c 7).1 (c 8).1 := by
  obtain ⟨⟨t, ht⟩, ⟨l, hl⟩, ⟨a, ha⟩, ⟨u₂, hu₂⟩, ⟨u', hu⟩, γ, hγ, x, hx⟩ := exists_lifts.{w + 1}
  obtain ⟨r, δ, hδ, hr⟩ := exists_turn.{w}
  obtain ⟨p, q, hp, hq⟩ := exists_isMulBesideLifts.{w}
  exact ⟨![⟨t, ht.mem_disk2MkdOp⟩, ⟨l, hl.mem_disk2MkdOp⟩, ⟨a, ha.mem_disk2MkdOp⟩,
      ⟨u₂, hu₂.mem_disk2MkdOp⟩, ⟨u', hu.mem_disk2MkdOp⟩, ⟨x, hx.mem_disk2MkdOp⟩,
      ⟨r, hr.mem_disk2MkdOp⟩, ⟨p, hp.mem_disk2MkdOp⟩, ⟨q, hq.mem_disk2MkdOp⟩],
    ⟨ht, hl, ha, hu₂, hu, γ, hγ, hx⟩, ⟨δ, hδ, hr⟩, hp, hq⟩

/-- **Example over a field.**  The representations of `ℚˣ` acting on themselves, with the
monodromy `2`, the trivial twist and the balancing `2`, have values on all the cells beside the
marked plane: these fit every face that the cells share, satisfy (3.6), and a symmetric monoidal
map with these values that is an algebra on the discs is their marked point module and sends the
turn to the balancing.  The trivial balancing violates (3.6). -/
theorem exists_values_reps : ∃ (c : Fin 9 → (Disk2MkdOp.{1}).toSSet _⦋2⦌)
    (v : Fin 9 → (PrOp.{0} ℚ) _⦋2⦌),
    twisted.IsBalancedBy (Iso.refl _) (scaling (Units.mk0 (2 : ℚ) two_ne_zero)) ∧
      ¬ twisted.IsBalancedBy (Iso.refl _) (Iso.refl _) ∧
      (∀ (a b : Fin 9) (i j : Fin 3),
        (Disk2MkdOp.{1}).toSSet.δ i (c a) = (Disk2MkdOp.{1}).toSSet.δ j (c b) →
          (PrOp.{0} ℚ).δ i (v a) = (PrOp.{0} ℚ).δ j (v b)) ∧
      (∀ H : (Disk2MkdOp.{1}).toSSet ⟶ PrTensor.PrOp.{0} ℚ,
        (∀ a, a ≠ 6 → H.app _ (c a) = v a) →
        (∃ θ, IsDiskAlgebraOf (Mkd2Op.unmarkedDiscs ≫ H) reps θ) →
        IsSymMonFunctor ((Disk2MkdOp.{1}).ι ≫ (Mkd2Op.{1}).2) (PrOp.proj ℚ) H →
          IsMarkedPointModuleOf H reps reps twisted) ∧
      ∀ 𝔾 : (Mkd2Op.{1}).1 ⟶ PrTensor.PrOp.{0} ℚ,
        IsMarkedSurfaceFactorizationHomology.{1, 0} (PrOp.proj ℚ) 𝔾 →
        IsDiskAlgebraOf ((Disk2Op.{1} false false).ι ≫ Mkd2Op.unmarked ≫ 𝔾) reps (Iso.refl _) →
        IsSymMonFunctor ((Disk2MkdOp.{1}).ι ≫ (Mkd2Op.{1}).2) (PrOp.proj ℚ)
          ((Disk2MkdOp.{1}).ι ≫ 𝔾) →
        (∀ a, 𝔾.app _ (c a).1 = v a) →
          IsMarkedFactorizationHomologyOf 𝔾 reps (Iso.refl _) reps twisted
            (scaling (Units.mk0 (2 : ℚ) two_ne_zero)) := by
  obtain ⟨c, h, ht, hb⟩ := exists_planeCells.{0}
  refine ⟨c, moduleValues reps reps act_reps act_reps (monodromyCell reps reps act_reps twisted)
      (twistCell reps (scaling (Units.mk0 (2 : ℚ) two_ne_zero))), ?_, ?_,
    moduleValues_consistent reps reps act_reps act_reps h ht hb _ _,
    fun H hv hd hs => (isMarkedPointModuleOf_values_iff reps reps act_reps act_reps h hb twisted
      _ _ H hv hd hs).2 rfl,
    fun 𝔾 hG hA hs hv => ⟨hG, hA, (isMarkedPointModuleOf_values_iff reps reps act_reps act_reps h
      hb twisted _ _ _ (fun a _ => hv a) ⟨Iso.refl _, ?_⟩ hs).2 rfl,
      (sendsTurnTo_values_iff reps reps act_reps act_reps ht _ _ _ _ (hv 6)).2 rfl⟩⟩
  · refine ⟨fun X Y => by simp, fun m x => ?_⟩
    have hE : (twisted.aut m x).hom =
        m ◁ (scaling (Units.mk0 (2 : ℚ) two_ne_zero)).hom.app x := by
      change ((β_ x m).inv ≫ (β_ m x).inv) ≫ m ◁ _ = _
      rw [← SymmetricCategory.braiding_swap_eq_inv_braiding x m, Iso.hom_inv_id, Category.id_comp]
      rfl
    rw [hE]
    exact (scaling_tensor _ m x).trans ((MonoidalCategory.tensorHom_def _ _).trans (by simp))
  · intro hbal
    have e : (twisted.aut (𝟙_ reps.carrier) tautological).hom = 𝟙 _ := by
      simpa using (hbal.2 (𝟙_ reps.carrier) tautological).symm
    refine twisted_aut_hom_ne_inv (e.trans ?_)
    exact (Iso.inv_eq_inv (f := Iso.refl _) (g := twisted.aut _ _)).2 e.symm
  · rw [← Category.assoc, Mkd2Op.unmarkedDiscs_ι, Category.assoc]
    exact hA

/-- With the inverse of the monodromy `2` at the loop, a map with these values is no marked
point module of it. -/
theorem not_isMarkedPointModuleOf_values_reps {c : Fin 9 → (Disk2MkdOp.{1}).toSSet _⦋2⦌}
    (h : AreMarkedPlaneCells (c 0).1 (c 1).1 (c 2).1 (c 3).1 (c 4).1 (c 5).1)
    (hb : IsMulBesideLifts (c 7).1 (c 8).1) (t : 𝟙 (Fam.single reps) ⟶ 𝟙 (Fam.single reps))
    (H : (Disk2MkdOp.{1}).toSSet ⟶ PrTensor.PrOp.{0} ℚ)
    (hv : ∀ a, a ≠ 6 → H.app _ (c a) = moduleValues reps reps act_reps act_reps
      (Groupoid.inv (monodromyCell reps reps act_reps twisted)) t a) :
    ¬ IsMarkedPointModuleOf H reps reps twisted := fun hH => twisted_aut_hom_ne_inv (by
  have e := (isMarkedPointModuleOf_values_iff reps reps act_reps act_reps h hb twisted _ t H hv
    hH.2.2.1 hH.2.2.2).1 hH
  exact (congrArg (fun z => (Hom.multiIso z).hom.app
    ((pairFunctor reps reps).obj (𝟙_ reps.carrier, tautological))) e).symm.trans rfl)

end Example

end

end FactorizationHomology.MarkedPointModuleSanity
