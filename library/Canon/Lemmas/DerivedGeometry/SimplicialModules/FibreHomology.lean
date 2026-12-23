import Canon.Lemmas.DerivedGeometry.SimplicialModules.Vertical
import Canon.Lemmas.InfinityCat.RelativeLocalization.FibreInvariants
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.FiberedCategory.Fiber
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The homology of the tuples over a fixed base

On the tuples over one simplicial algebra and one pointed finite set, the homology of the total
complex at a position is a functor, and it inverts the total quasi-isomorphisms.

## Main definitions and results

* `DerivedGeometry.SimplicialModuleTuple.fibreHomology`.
* `DerivedGeometry.SimplicialModuleTuple.isInvertedBy_fibreHomology`.
* `DerivedGeometry.SimplicialModuleTuple.nonempty_iso_fibreHomology`: equivalent objects of a fibre
  of the family have isomorphic homology.
* `DerivedGeometry.SimplicialModuleTuple.isIso_map_fibreHomology`: maps of a fibre that become
  invertible in the family are isomorphisms on homology.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat DerivedGeometry.Koszul
  SimplicialDifferential

namespace DerivedGeometry.SimplicialModuleTuple

variable {k : Type u} [CommRing k]

/-- The cycles of the totalization modulo the boundaries among them. -/
abbrev TotalHomology (X : SimplicialModuleTuple k)
    (a : Fin (X.obj.obj (op ⦋0⦌)).index.card) : Type u :=
  (X.totalDifferential a).ker ⧸
    (X.totalDifferential a).range.addSubgroupOf (X.totalDifferential a).ker

variable {X Y : SimplicialModuleTuple k} {a : Fin (X.obj.obj (op ⦋0⦌)).index.card}
  {b : Fin (Y.obj.obj (op ⦋0⦌)).index.card} (h : X ⟶ Y)
  (ha : fibre (h.hom.app (op ⦋0⦌)).indexHom b = {a})

/-- The map of cycles of a map of tuples. -/
noncomputable def cyclesHom : (X.totalDifferential a).ker →+ (Y.totalDifferential b).ker :=
  ((totalHomAt h ha).comp (X.totalDifferential a).ker.subtype).codRestrict _ fun x =>
    AddMonoidHom.mem_ker.2 ((totalHomAt_totalDifferential h ha x.1).symm.trans
      ((congrArg (totalHomAt h ha) x.2).trans (map_zero _)))

theorem cyclesHom_mem :
    (X.totalDifferential a).range.addSubgroupOf (X.totalDifferential a).ker ≤
      ((Y.totalDifferential b).range.addSubgroupOf (Y.totalDifferential b).ker).comap
        (cyclesHom h ha) := fun x hx => by
  obtain ⟨w, hw⟩ := AddSubgroup.mem_addSubgroupOf.1 hx
  exact AddSubgroup.mem_addSubgroupOf.2 (AddMonoidHom.mem_range.2
    ⟨totalHomAt h ha w, (totalHomAt_totalDifferential h ha w).symm.trans (congrArg _ hw)⟩)

/-- The map on homology of a map of tuples. -/
noncomputable def homologyHom : X.TotalHomology a →+ Y.TotalHomology b :=
  QuotientAddGroup.map _ _ (cyclesHom h ha) (cyclesHom_mem h ha)

/-- A map bijective on homology in the sense of chains is bijective on the homology groups. -/
theorem bijective_homologyHom
    (H : IsHomologyEquiv (X.totalDifferential a) (Y.totalDifferential b) (totalHomAt h ha)) :
    Function.Bijective (homologyHom h ha) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun v => ?_, fun v => ?_⟩
  · induction v using QuotientAddGroup.induction_on with
    | H x =>
      intro hx
      obtain ⟨z, hz⟩ := AddMonoidHom.mem_range.1
        (AddSubgroup.mem_addSubgroupOf.1 ((QuotientAddGroup.eq_zero_iff _).1 hx))
      obtain ⟨w, hw⟩ := H.2 x.1 x.2 ⟨z, hz⟩
      exact (QuotientAddGroup.eq_zero_iff _).2
        (AddSubgroup.mem_addSubgroupOf.2 (AddMonoidHom.mem_range.2 ⟨w, hw⟩))
  · induction v using QuotientAddGroup.induction_on with
    | H y =>
      obtain ⟨x, hx, z, hz⟩ := H.1 y.1 y.2
      refine ⟨QuotientAddGroup.mk ⟨x, hx⟩, QuotientAddGroup.eq.2
        (AddSubgroup.mem_addSubgroupOf.2 (AddMonoidHom.mem_range.2 ⟨-z, ?_⟩))⟩
      exact ((map_neg _ z).trans (congrArg Neg.neg hz)).trans ((neg_sub _ _).trans
        (sub_eq_neg_add _ _))

variable (i : SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1}) (j : Fin i.2.card)

/-- The position over `j` of a tuple over `i`. -/
def fibrePosition (X : (base k).Fiber i) : Fin (X.1.obj.obj (op ⦋0⦌)).index.card :=
  Fin.cast (congrArg (fun z => z.2.card) X.2).symm j

/-- A map over `i` takes each position over `j` to that over `j` alone. -/
theorem fibre_fibrePosition {X Y : (base k).Fiber i} (f : X ⟶ Y) :
    fibre (f.1.hom.app (op ⦋0⦌)).indexHom (fibrePosition i j Y) = {fibrePosition i j X} := by
  have key : ∀ {Z Z' : SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1}} (h : Z = Z')
      (g : Z ⟶ Z') (_ : g = eqToHom h) (a : Fin Z.2.card),
      g.2 a = some (Fin.cast (congrArg (fun z => z.2.card) h) a) := by
    rintro Z _ rfl g rfl a
    rfl
  have hf : (base k).map f.1 = eqToHom (X.2.trans Y.2.symm) := by
    have := f.2
    rw [IsHomLift.fac' (base k) (𝟙 i) f.1, Category.id_comp, eqToHom_trans]
  ext a
  rw [mem_fibre, Finset.mem_singleton]
  refine (Eq.congr_left (key (X.2.trans Y.2.symm) _ hf a)).trans ?_
  refine Iff.trans ⟨fun e => (Option.some.inj e :), fun e => congrArg some e⟩ ?_
  exact ⟨fun e => Fin.ext (Fin.ext_iff.1 e :), fun e => Fin.ext (Fin.ext_iff.1 e :)⟩

/-- The homology of the totalization at the position over `j`, on the tuples over `i`. -/
noncomputable def fibreHomology : (base k).Fiber i ⥤ AddCommGrpCat.{u} where
  obj X := AddCommGrpCat.of (X.1.TotalHomology (fibrePosition i j X))
  map {X Y} f := AddCommGrpCat.ofHom (homologyHom f.1 (fibre_fibrePosition i j f))
  map_id X := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun v => ?_)
    induction v using QuotientAddGroup.induction_on with
    | H x =>
      exact congrArg QuotientAddGroup.mk (Subtype.ext (DFinsupp.ext fun p =>
        (totalHom_apply _ _ x.1 p).trans (levelHom_id (fibre_fibrePosition i j (𝟙 X)) _ _)))
  map_comp {X Y Z} f g := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun v => ?_)
    induction v using QuotientAddGroup.induction_on with
    | H x =>
      exact congrArg QuotientAddGroup.mk (Subtype.ext (DFunLike.congr_fun
        (totalHomAt_comp f.1 g.1 (fibre_fibrePosition i j f) (fibre_fibrePosition i j g)
          (fibre_fibrePosition i j (f ≫ g))) x.1))

/-- **Homology inverts the total quasi-isomorphisms over a fixed base.** -/
theorem isInvertedBy_fibreHomology :
    ((verticalQuasiIso k).inverseImage Functor.Fiber.fiberInclusion).IsInvertedBy
      (fibreHomology i j) := fun _ _ f hf =>
  (ConcreteCategory.isIso_iff_bijective _).2 (bijective_homologyHom f.1 (fibre_fibrePosition i j f)
    ((isTotalQuasiIso_iff_isHomologyEquiv f.1).1 hf.2 |>.2 _ _ _))

variable (k) in
/-- The inverted edges of the nerve are those of the vertical total quasi-isomorphisms. -/
theorem nerveEdges_verticalQuasiIso_iff
    (x : (nerve (SimplicialModuleTuple k) : SSet.{u + 1}) _⦋1⦌) :
    nerveEdges (verticalQuasiIso k) x ↔ verticalClass (proj k) (quasiIsoEdges k) x := by
  have : IsIso (nerveBase k) := RelativeLocalization.isIso_lift_nerveMap_fst_nerveSnd
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective x
  rw [← nerveMap_base_comp]
  exact and_comm.trans
    (and_congr Iff.rfl (RelativeLocalization.app_mk₁_eq_σ_iff (nerveBase k) f).symm)

/-- **Homology is an invariant of the fibres of the family**: when transport is stable, tuples
over `i` whose images are joined by an invertible edge of the fibre over `i` have isomorphic
homology at every position. -/
theorem nonempty_iso_fibreHomology
    (hW : RelativeLocalization.IsStableVertical (base k) (verticalQuasiIso k))
    (X Y : (base k).Fiber i)
    {x y : (InfinityCat.fibre (simplicialModuleFamilyProj k)
      ((nerveBase k).app (op ⦋0⦌) (ComposableArrows.mk₀ i)) : SSet.{u + 1}) _⦋0⦌}
    (hx : x.1 = (relativeLocalization.unit (proj k) (quasiIsoEdges k)).app (op ⦋0⦌)
      (nerveEquiv.symm X.1))
    (hy : y.1 = (relativeLocalization.unit (proj k) (quasiIsoEdges k)).app (op ⦋0⦌)
      (nerveEquiv.symm Y.1))
    (g : SSet.Edge x y) (hg : InfinityCat.IsInvertibleEdge g) :
    Nonempty ((fibreHomology i j).obj X ≅ (fibreHomology i j).obj Y) := by
  have : IsIso (nerveBase k) := RelativeLocalization.isIso_lift_nerveMap_fst_nerveSnd
  obtain ⟨e⟩ := RelativeLocalization.nonempty_iso_of_isInvertibleEdge_fibre
    (fun X {i} f => X.exists_isStronglyCocartesian f) hW (nerveBase k) (proj k)
    (nerveMap_base_comp k) (quasiIsoEdges k) (nerveEdges_verticalQuasiIso_iff k) i
    (fibreHomology i j ⋙
      (ULiftHom.up : AddCommGrpCat.{u} ⥤ ULiftHom.{u + 1} AddCommGrpCat.{u})) (fun _ _ f hf =>
      have := isInvertedBy_fibreHomology i j f hf
      inferInstanceAs (IsIso ((ULiftHom.up : AddCommGrpCat.{u} ⥤
        ULiftHom.{u + 1} AddCommGrpCat.{u}).map ((fibreHomology i j).map f)))) X Y hx hy g hg
  exact ⟨(ULiftHom.down : ULiftHom.{u + 1} AddCommGrpCat.{u} ⥤ _).mapIso e⟩

/-- **Homology detects invertibility in the family**: a map over `i` whose image is invertible in
the fibre over `i` is an isomorphism on homology at every position, when transport is stable. -/
theorem isIso_map_fibreHomology
    (hW : RelativeLocalization.IsStableVertical (base k) (verticalQuasiIso k))
    {X Y : (base k).Fiber i} (f : X ⟶ Y)
    {g : (InfinityCat.fibre (simplicialModuleFamilyProj k)
      ((nerveBase k).app (op ⦋0⦌) (ComposableArrows.mk₀ i)) : SSet.{u + 1}) _⦋1⦌}
    (hgf : g.1 = (relativeLocalization.unit (proj k) (quasiIsoEdges k)).app (op ⦋1⦌)
      (ComposableArrows.mk₁ f.1))
    (hg : InfinityCat.IsInvertibleEdge (SSet.Edge.mk' g)) :
    IsIso ((fibreHomology i j).map f) := by
  have : IsIso (nerveBase k) := RelativeLocalization.isIso_lift_nerveMap_fst_nerveSnd
  have h := RelativeLocalization.isIso_map_of_isInvertibleEdge_fibre
    (fun X {i} f => X.exists_isStronglyCocartesian f) hW (nerveBase k) (proj k)
    (nerveMap_base_comp k) (quasiIsoEdges k) (nerveEdges_verticalQuasiIso_iff k) i
    (fibreHomology i j ⋙
      (ULiftHom.up : AddCommGrpCat.{u} ⥤ ULiftHom.{u + 1} AddCommGrpCat.{u})) (fun _ _ f hf =>
      have := isInvertedBy_fibreHomology i j f hf
      inferInstanceAs (IsIso ((ULiftHom.up : AddCommGrpCat.{u} ⥤
        ULiftHom.{u + 1} AddCommGrpCat.{u}).map ((fibreHomology i j).map f)))) f hgf hg
  exact Functor.map_isIso (ULiftHom.down : ULiftHom.{u + 1} AddCommGrpCat.{u} ⥤ _)
    ((fibreHomology i j ⋙
      (ULiftHom.up : AddCommGrpCat.{u} ⥤ ULiftHom.{u + 1} AddCommGrpCat.{u})).map f)

end DerivedGeometry.SimplicialModuleTuple
