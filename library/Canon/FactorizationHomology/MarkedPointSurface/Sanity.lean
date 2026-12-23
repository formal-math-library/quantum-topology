import Canon.FactorizationHomology.MarkedPointSurface
import Canon.Lemmas.FactorizationHomology.InteriorPlanes
import Canon.Lemmas.FactorizationHomology.LargeSurface
import Canon.Lemmas.FactorizationHomology.PlanePoints
import Canon.Lemmas.FactorizationHomology.PlaneShrink
import Canon.Lemmas.FactorizationHomology.SurfaceInvariant
import Canon.Lemmas.FactorizationHomology.SurfaceSmall
import Canon.Lemmas.FactorizationHomology.SurfaceUnion
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.OperadicNerveColimit
import Canon.Lemmas.InfinityCat.OperadicNerveFactor
import Canon.Lemmas.InfinityCat.OperadicNerveMapCells
import Canon.Lemmas.InfinityCat.OperadicNervePair
import Canon.Lemmas.InfinityCat.OperadicNerveUnion
import Canon.Lemmas.InfinityCat.TruthValuesMonoidal

/-!
# Tests for surfaces with marked points

* An embedding of marked surfaces preserves and reflects marks: none goes from the marked plane
  to the plane, and every endomorphism of the marked plane fixes the origin; the mapping spaces
  carry the topology in which evaluation at a point is continuous.
* The edges of `Mkd2Op` are the morphisms of families that cover the marks: the marked points
  correspond bijectively, such morphisms compose, and neither the empty family nor the plane
  has an edge to the marked plane, nor one marked plane to the plane with two marks.
* The objects are the marked surfaces; the unmarked ones are objects with their edges.
* The marked discs contain the empty surface, the plane, the marked plane and disjoint unions
  with several marks, not the half-plane, not the plane with two marks and not infinitely many
  disjoint planes; their edges are the covering morphisms; every marked surface receives one with
  all its marks.
* A coCartesian edge exhibits each member of its target as receiving into a disjoint union.
* Marked surfaces without marked point have exactly the edges of the surfaces.
* Forgetting one of two marked planes is an edge, and so are two marked planes embedded around
  the two marks of the plane with two marks.
* In truth values the pair of `false` on the plain disc and `true` on the marked disc has "has a
  marked point" as factorization homology, and "false" is another; "true" is none, although
  extended from discs, as it is not symmetric monoidal, and "has a boundary point" is none,
  although symmetric monoidal, as it is not extended from discs.  With one truth value over every
  finite set the target has no tensor product, and "false" is none.  The extension is asked at
  every surface when the small sets are those of the surfaces, and at every second countable
  one always; nothing is asked at the surfaces with too many points.
-/

namespace FactorizationHomology.MarkedPointSurfaceSanity

universe u v

open CategoryTheory Simplicial Opposite MonoidalCategory SSet CartesianMonoidalCategory
open InfinityCat InfinityCat.OperadicNerve

noncomputable section

open MarkedPointSurface Mkd2Op

section Morphisms

/-- The origin of the plane. -/
abbrev origin : Surface.plane.{u} false := ModelDisk.ofPlane 0

/-- No embedding of the marked plane in the plane exists. -/
theorem isEmpty_markedPlane_hom_plane : IsEmpty (markedPlane.{u} ⟶ plane) :=
  ⟨fun f => Finset.notMem_empty _ ((f.2 origin).2 (Finset.mem_singleton_self _))⟩

/-- An endomorphism of the marked plane fixes the origin. -/
theorem map_origin (f : markedPlane.{u} ⟶ markedPlane) :
    MarkedPointSurface.forget.map f origin = origin :=
  Finset.mem_singleton.1 ((f.2 origin).2 (Finset.mem_singleton_self _))

/-- No embedding of the plane in the marked plane moves no point. -/
theorem not_exists_hom_id :
    ¬ ∃ f : plane.{u} ⟶ markedPlane, ∀ x, MarkedPointSurface.forget.map f x = x := by
  rintro ⟨f, hf⟩
  exact Finset.notMem_empty _ ((f.2 origin).1 (Finset.mem_singleton.2 (hf origin)))

end Morphisms

section Edges

/-- The edges are the morphisms of families that cover the marked points. -/
theorem edge_mem_iff {X Y : Families.{u}} (F : X ⟶ Y) :
    OperadicNerve.edge F ∈ (coveringSubcomplex.{u}).obj (op ⦋1⦌) ↔ CoversMarks F := by
  refine ⟨fun h => ?_, edge_mem F⟩
  have h' := h (𝟙 _)
  rw [op_id, Functor.map_id_apply] at h'
  exact (edgeCovers_edge_iff _).1 h'

/-- The marked points of the members sent to a member correspond bijectively to its marked
points. -/
theorem existsUnique_mark {X Y : Families.{u}} (F : X ⟶ Y) (hF : CoversMarks F) (j : Fin Y.1)
    (q : (Y.2 j).surface) (hq : q ∈ (Y.2 j).marks) :
    ∃! p : Σ i : Fin X.1, (X.2 i).surface, p.2 ∈ (X.2 p.1).marks ∧
      ∃ f : X.2 p.1 ⟶ Y.2 j, F.1 p.1 = Sum.inr ⟨j, f⟩ ∧ MarkedPointSurface.forget.map f p.2 = q := by
  obtain ⟨i, f, hf, x, hx⟩ := hF j q hq
  refine ⟨⟨i, x⟩, ⟨(f.2 x).1 (by rw [show (Surface.forget false).map f.1 x = q from hx]; exact hq),
    f, hf, hx⟩, ?_⟩
  rintro ⟨i', x'⟩ ⟨-, f', hf', hx'⟩
  obtain rfl : i' = i := by
    by_contra h
    exact Set.disjoint_left.1 (F.2.2 i' i j f' f h hf' hf) ⟨x', hx'⟩ ⟨x, hx⟩
  obtain rfl : f' = f := eq_of_heq (Sigma.mk.inj (Sum.inr.inj (hf'.symm.trans hf))).2
  obtain rfl : x' = x := F.2.1 i' j f' hf' (hx'.trans hx.symm)
  rfl

/-- Morphisms that cover the marked points compose. -/
theorem coversMarks_comp {X Y Z : Families.{u}} (F : X ⟶ Y) (G : Y ⟶ Z) (hF : CoversMarks F)
    (hG : CoversMarks G) : CoversMarks (F ≫ G) := fun j q hq => by
  obtain ⟨m, g, hg, y, hy⟩ := hG j q hq
  obtain ⟨i, f, hf, x, hx⟩ :=
    hF m y ((g.2 y).1 (by rw [show (Surface.forget false).map g.1 y = q from hy]; exact hq))
  exact ⟨i, f ≫ g, (Fam.compComponent_eq_inr_iff _ _ _ _).2 ⟨m, f, g, hf, hg, rfl⟩, x,
    (MarkedPointSurface.forget.map_comp_apply f g x).trans ((congrArg _ hx).trans hy)⟩

/-- The empty family has no edge to the marked plane. -/
theorem ofEmpty_not_mem :
    OperadicNerve.edge (Fam.Hom.ofEmpty (Fam.singleObj MarkedPointSurface.forget.{u}
      MarkedPointSurface.continuous_comp.{u} markedPlane)) ∉
        (coveringSubcomplex.{u}).obj (op ⦋1⦌) := fun h => by
  obtain ⟨i, -⟩ := (edge_mem_iff _).1 h 0 origin (Finset.mem_singleton_self _)
  exact i.elim0

/-- The empty family has an edge to every surface without marked point. -/
theorem ofEmpty_mem (S : Surface.{u} false) :
    OperadicNerve.edge (Fam.Hom.ofEmpty (Fam.singleObj MarkedPointSurface.forget.{u}
      MarkedPointSurface.continuous_comp.{u} (MarkedPointSurface.unmarked S))) ∈
        (coveringSubcomplex.{u}).obj (op ⦋1⦌) :=
  (edge_mem_iff _).2 (coversMarks_of_marks_eq_empty _ fun _ => rfl)

/-- A family of surfaces without marked point has no edge that keeps a member in a marked
surface: an embedding of the plane beside the origin is no edge of `Mkd2Op`. -/
theorem not_mem_of_marks_eq_empty {X Y : Families.{u}} (F : X ⟶ Y) (hX : ∀ i, (X.2 i).marks = ∅)
    {j : Fin Y.1} {q : (Y.2 j).surface} (hq : q ∈ (Y.2 j).marks) :
    OperadicNerve.edge F ∉ (coveringSubcomplex.{u}).obj (op ⦋1⦌) := fun h => by
  obtain ⟨⟨i, x⟩, ⟨hx, -⟩, -⟩ := existsUnique_mark F ((edge_mem_iff _).1 h) j q hq
  simp [hX i] at hx

/-- The identities are edges. -/
theorem edge_id_mem (X : Families.{u}) :
    OperadicNerve.edge (𝟙 X) ∈ (coveringSubcomplex.{u}).obj (op ⦋1⦌) :=
  (edge_mem_iff _).2 (coversMarks_id X)

end Edges

section Objects

/-- A marked surface lies over `⟨1⟩`. -/
theorem proj_vertex (S : MarkedPointSurface.{u}) :
    (Mkd2Op.{u}).2.app _ (Mkd2Op.vertex S).1 = NFin.pt 1 :=
  OperadicNerve.proj_pt _ _ S

/-- A family of two marked surfaces lies over `⟨2⟩`. -/
theorem proj_pair (S T : MarkedPointSurface.{u}) :
    (Mkd2Op.{u}).2.app _ ⟨OperadicNerve.vertex (Fam.pair MarkedPointSurface.forget.{u}
      MarkedPointSurface.continuous_comp.{u} S T), mem_zero _⟩ = NFin.pt 2 :=
  OperadicNerve.proj_app_vertex _

/-- Different marked surfaces are different objects. -/
theorem vertex_injective : Function.Injective (Mkd2Op.vertex.{u}) := fun S T h => by
  have h' := congrArg (fun x => family x.1.1) h
  exact congrFun (eq_of_heq (Sigma.mk.inj (show (⟨1, fun _ => S⟩ : Families.{u}) =
    ⟨1, fun _ => T⟩ from h')).2) 0

/-- Every object is a marked surface. -/
theorem exists_vertex_eq (m : (InfinityCat.underlying (Mkd2Op.{u}).2 : SSet.{u + 1}) _⦋0⦌) :
    ∃ S : MarkedPointSurface.{u}, Mkd2Op.vertex S = m := by
  have h1 : (OperadicNerve.proj MarkedPointSurface.forget.{u}
      MarkedPointSurface.continuous_comp.{u}).app _ m.1.1 = NFin.pt 1 :=
    (vertex_mem_fibre_iff _ _ _).1 m.2
  rw [← vertex_family m.1.1, OperadicNerve.proj_app_vertex] at h1
  have h : m.1.1 = OperadicNerve.vertex (family m.1.1) := (vertex_family _).symm
  have hk : (family m.1.1).1 = 1 := NFin.pt_injective h1
  generalize family m.1.1 = X at h hk
  obtain ⟨k, Y⟩ := X
  obtain rfl : k = 1 := hk
  have hY : Y = fun _ => Y 0 := funext fun i => congrArg Y (Subsingleton.elim i 0)
  rw [hY] at h
  exact ⟨Y 0, Subtype.ext (Subtype.ext h.symm)⟩

/-- A surface without marked point is the marked surface without mark. -/
theorem unmarked_app_pt (S : Surface.{u} false) :
    (Mkd2Op.unmarked.{u}).app _ (Mfld2Op.pt S) =
      (Mkd2Op.vertex (MarkedPointSurface.unmarked S)).1 :=
  Subtype.ext (CoherentNerve.vertex_ext rfl)

/-- The inclusion of the surfaces without marked point commutes with the maps to pointed finite
sets. -/
theorem unmarked_comp_proj : Mkd2Op.unmarked.{u} ≫ (Mkd2Op.{u}).2 = (Mfld2Op.{u} false).2 := by
  have key : ∀ (X Y : Fam (Surface.forget.{u} false) (Surface.continuous_comp.{u} false))
      (a : Fin X.1) (c : Fam.Component X Y a),
      Sum.elim (fun _ => none) (fun p => some p.1)
          (mapComponent (hC := Surface.continuous_comp.{u} false)
            (hC' := MarkedPointSurface.continuous_comp.{u}) (U' := MarkedPointSurface.forget.{u})
            unmarkedFunctor c) =
        Sum.elim (fun _ => none) (fun p => some p.1) c :=
    fun X Y a c => by rcases c with c | ⟨b, f⟩ <;> rfl
  ext Δ x
  refine CategoryTheory.Functor.ext (fun i => rfl) fun i j f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact funext fun a => key _ _ a _

end Objects

section Discs

/-- A family of marked discs. -/
theorem vertex_mem_disk2MkdOp_iff (S : MarkedPointSurface.{u}) :
    (Mkd2Op.vertex S).1 ∈ (Disk2MkdOp.{u}).obj (op ⦋0⦌) ↔ IsDiskUnion S :=
  (vertex_mem_fullSubcomplex_iff _).trans ⟨fun h => h (0 : Fin 1), fun h _ => h⟩

theorem isDiskUnion_of_eq {S : MarkedPointSurface.{u}} (h : S = plane ∨ S = markedPlane) :
    IsDiskUnion S :=
  ⟨1, fun _ => S, fun _ => 𝟙 S, fun _ => h, fun a b hab => absurd (Subsingleton.elim a b) hab,
    Set.iUnion_eq_univ_iff.2 fun x => ⟨0, x, MarkedPointSurface.forget.map_id_apply S x⟩⟩

/-- The plane and the marked plane are marked discs. -/
theorem planes_mem_disk2MkdOp :
    (Mkd2Op.vertex plane.{u}).1 ∈ (Disk2MkdOp.{u}).obj (op ⦋0⦌) ∧
      (Mkd2Op.vertex markedPlane.{u}).1 ∈ (Disk2MkdOp.{u}).obj (op ⦋0⦌) :=
  ⟨(vertex_mem_disk2MkdOp_iff _).2 (isDiskUnion_of_eq (Or.inl rfl)),
    (vertex_mem_disk2MkdOp_iff _).2 (isDiskUnion_of_eq (Or.inr rfl))⟩

/-- A union of marked discs has no boundary point. -/
theorem not_isBoundaryPoint_of_isDiskUnion {S : MarkedPointSurface.{u}} (h : IsDiskUnion S)
    (x : S.surface) : ¬ S.surface.corners.IsBoundaryPoint x := by
  obtain ⟨k, P, φ, hP, -, hcover⟩ := h
  obtain ⟨a, y, rfl⟩ := Set.mem_iUnion.1 (hcover.symm ▸ Set.mem_univ x)
  intro hy
  have hy' := (Surface.Hom.isBoundaryPoint_iff (φ a).1 y).1 hy
  revert y
  rcases hP a with e | e <;> revert e <;> generalize φ a = f <;> generalize P a = Q at * <;>
    rintro rfl y - hy' <;> exact ModelDisk.not_isBoundaryPoint_orthant_empty y hy'

/-- The empty surface is a union of no disc. -/
theorem isDiskUnion_empty :
    IsDiskUnion (MarkedPointSurface.unmarked ((Surface.plane.{u} false).restrict ⊥)) :=
  ⟨0, Fin.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0,
    Set.eq_univ_of_forall fun x => x.2.elim⟩

/-- An edge between two families lies in the marked discs exactly when both families consist of
marked discs and its morphism covers the marks. -/
theorem edge_mem_disk2MkdOp_iff {X Y : Families.{u}} (F : X ⟶ Y) :
    (∃ h : OperadicNerve.edge F ∈ (coveringSubcomplex.{u}).obj (op ⦋1⦌),
      (⟨OperadicNerve.edge F, h⟩ : (Mkd2Op.{u}).1 _⦋1⦌) ∈ (Disk2MkdOp.{u}).obj (op ⦋1⦌)) ↔
      CoversMarks F ∧ (∀ i, IsDiskUnion (X.2 i)) ∧ ∀ j, IsDiskUnion (Y.2 j) := by
  have h1 : (OperadicNerve MarkedPointSurface.forget.{u}
      MarkedPointSurface.continuous_comp.{u}).map (SimplexCategory.δ (1 : Fin 2)).op
        (OperadicNerve.edge F) = OperadicNerve.vertex X := δ_one_edge F
  have h0 : (OperadicNerve MarkedPointSurface.forget.{u}
      MarkedPointSurface.continuous_comp.{u}).map (SimplexCategory.δ (0 : Fin 2)).op
        (OperadicNerve.edge F) = OperadicNerve.vertex Y := δ_zero_edge F
  constructor
  · rintro ⟨h, hD⟩
    have hX : ∀ i, IsDiskUnion ((family ((OperadicNerve MarkedPointSurface.forget.{u}
      MarkedPointSurface.continuous_comp.{u}).map (SimplexCategory.δ (1 : Fin 2)).op
        (OperadicNerve.edge F))).2 i) := hD _
    have hY : ∀ i, IsDiskUnion ((family ((OperadicNerve MarkedPointSurface.forget.{u}
      MarkedPointSurface.continuous_comp.{u}).map (SimplexCategory.δ (0 : Fin 2)).op
        (OperadicNerve.edge F))).2 i) := hD _
    rw [h1] at hX
    rw [h0] at hY
    exact ⟨(edge_mem_iff F).1 h, hX, hY⟩
  · rintro ⟨h, hX, hY⟩
    refine ⟨edge_mem F h, fun v => ?_⟩
    have key : ∀ W : Families.{u}, W = X ∨ W = Y → ∀ i, IsDiskUnion (W.2 i) := by
      rintro W (rfl | rfl)
      exacts [hX, hY]
    exact key _ (family_map_edge F v)

/-- A morphism of marked surfaces as a morphism of one-member families. -/
theorem exists_hom_singleObj {M N : MarkedPointSurface.{u}} (g : M ⟶ N)
    (hg : ∀ q ∈ N.marks, q ∈ Set.range (MarkedPointSurface.forget.map g)) :
    ∃ F : Fam.singleObj MarkedPointSurface.forget.{u} MarkedPointSurface.continuous_comp.{u} M ⟶
        Fam.singleObj MarkedPointSurface.forget.{u} MarkedPointSurface.continuous_comp.{u} N,
      Fam.Hom.index F = some ∧ CoversMarks F :=
  ⟨Fam.Hom.ofCopies (m := 1) (n := 1) id (fun _ => g) (fun _ => Surface.Hom.injective g.1)
      (fun i i' h _ => absurd (Subsingleton.elim i i') h),
    funext fun i => Fam.Hom.index_ofCopies _ _ _ _ i,
    fun j q hq => ⟨j, g, rfl, hg q hq⟩⟩

/-- Every marked surface receives a union of marked discs that contains all its marks, with
planes around the marks. -/
theorem exists_isDiskUnion_covering (S : MarkedPointSurface.{u}) :
    ∃ (N : MarkedPointSurface.{u}) (g : N ⟶ S), IsDiskUnion N ∧
      ∀ q ∈ S.marks, q ∈ Set.range (MarkedPointSurface.forget.map g) := by
  classical
  obtain ⟨f, hf, hd⟩ :=
    Surface.exists_hom_planes_origin S.surface S.marks S.not_isBoundaryPoint
  obtain ⟨U, g, hg, hgd, hgc⟩ := Surface.exists_restrict_planes f hd
  let N : MarkedPointSurface.{u} := ⟨S.surface.restrict U,
    Finset.univ.image fun q : S.marks => Surface.Hom.toContinuousMap (g q) origin, fun p hp => by
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hp
      exact fun h => ModelDisk.not_isBoundaryPoint_orthant_empty origin
        ((Surface.Hom.isBoundaryPoint_iff (g q) _).1 h)⟩
  let h : N ⟶ S := ⟨S.surface.ofRestrict U, fun p => by
    change p.1 ∈ S.marks ↔ p ∈ N.marks
    refine ⟨fun hp => Finset.mem_image.2 ⟨⟨p.1, hp⟩, Finset.mem_univ _,
      Subtype.ext ((hg _ _).trans (hf _))⟩, fun hp => ?_⟩
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hp
    rw [(hg q origin).trans (hf q)]
    exact q.2⟩
  let φ : ∀ q : S.marks, markedPlane.{u} ⟶ N := fun q => ⟨g q, fun x => by
    refine Iff.trans ⟨fun hx => ?_, fun hx => ?_⟩ Finset.mem_singleton.symm
    · obtain ⟨q', -, hq'⟩ := Finset.mem_image.1 hx
      obtain rfl : q' = q := by
        by_contra hne
        exact Set.disjoint_left.1 (hgd hne) ⟨origin, rfl⟩ ⟨x, hq'.symm⟩
      exact (Surface.Hom.injective (g q') hq').symm
    · subst hx
      exact Finset.mem_image.2 ⟨q, Finset.mem_univ _, rfl⟩⟩
  refine ⟨N, h, ?_, fun q hq => ⟨Surface.Hom.toContinuousMap (g ⟨q, hq⟩) origin,
    (hg _ _).trans (hf _)⟩⟩
  let e := (Fintype.equivFin S.marks).symm
  refine ⟨_, fun _ => markedPlane, fun a => φ (e a), fun _ => Or.inr rfl,
    fun a b hab => hgd (e.injective.ne hab), ?_⟩
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨q, y, hy⟩ := Set.mem_iUnion.1 (hgc.symm ▸ Set.mem_univ x)
  obtain ⟨a, rfl⟩ := e.surjective q
  exact Set.mem_iUnion.2 ⟨a, y, hy⟩

/-- The half-plane. -/
abbrev halfPlane : Surface.{u} false := Surface.disk.{u} false {1}

theorem exists_isBoundaryPoint_halfPlane :
    ∃ x : halfPlane.{u}, halfPlane.{u}.corners.IsBoundaryPoint x :=
  ⟨_, ModelDisk.isBoundaryPoint_orthant_zero (Finset.mem_singleton_self 1)⟩

/-- The half-plane is not a marked disc. -/
theorem halfPlane_not_mem_disk2MkdOp :
    (Mkd2Op.vertex (MarkedPointSurface.unmarked halfPlane.{u})).1 ∉
      (Disk2MkdOp.{u}).obj (op ⦋0⦌) := fun h => by
  obtain ⟨x, hx⟩ := exists_isBoundaryPoint_halfPlane.{u}
  exact not_isBoundaryPoint_of_isDiskUnion ((vertex_mem_disk2MkdOp_iff _).1 h) x hx

/-- No marked surface on the half-plane has a mark on the edge, not even as its only mark. -/
theorem not_exists_mark_on_edge :
    ¬ ∃ X : MarkedPointSurface.{u}, X.surface = halfPlane.{u} ∧
      ∃ p ∈ X.marks, X.surface.corners.IsBoundaryPoint p := by
  rintro ⟨X, -, p, hp, hb⟩
  exact X.not_isBoundaryPoint p hp hb

/-- The point `(1, 0)` of the plane. -/
abbrev unitPoint : Surface.plane.{u} false := ModelDisk.ofPlane !₂[1, 0]

open scoped Classical in
/-- The plane with two marked points. -/
def twoMarked : MarkedPointSurface.{u} :=
  ⟨Surface.plane false, {origin, unitPoint}, fun p _ =>
    ModelDisk.not_isBoundaryPoint_orthant_empty p⟩

/-- A marked surface can have two marks. -/
theorem exists_two_marks :
    ∃ X : MarkedPointSurface.{u}, ∃ p ∈ X.marks, ∃ q ∈ X.marks, p ≠ q := by
  classical
  refine ⟨twoMarked, origin, Finset.mem_insert_self _ _, unitPoint,
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _), fun h => ?_⟩
  have := congrArg (fun p => ModelDisk.toPlane p 0) h
  simp [ModelDisk.toPlane_ofPlane] at this

/-- A union of marked discs can have two marks. -/
theorem exists_isDiskUnion_two_marks :
    ∃ N : MarkedPointSurface.{u}, IsDiskUnion N ∧ ∃ p ∈ N.marks, ∃ q ∈ N.marks, p ≠ q := by
  classical
  obtain ⟨N, g, hN, hg⟩ := exists_isDiskUnion_covering twoMarked.{u}
  obtain ⟨a, ha⟩ := hg origin (Finset.mem_insert_self _ _)
  obtain ⟨b, hb⟩ := hg unitPoint (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  refine ⟨N, hN, a, (g.2 a).1 (by
      rw [show (Surface.forget false).map g.1 a = origin from ha]
      exact Finset.mem_insert_self _ _),
    b, (g.2 b).1 (by
      rw [show (Surface.forget false).map g.1 b = unitPoint from hb]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), fun h => ?_⟩
  subst h
  have := congrArg (fun p => ModelDisk.toPlane p 0) (ha.symm.trans hb)
  simp [ModelDisk.toPlane_ofPlane] at this

/-- The plane with two marked points is not a marked disc. -/
theorem twoMarked_not_mem_disk2MkdOp :
    (Mkd2Op.vertex twoMarked.{u}).1 ∉ (Disk2MkdOp.{u}).obj (op ⦋0⦌) := fun h => by
  classical
  obtain ⟨k, P, φ, hP, hdisj, hcover⟩ := (vertex_mem_disk2MkdOp_iff _).1 h
  let R : Fin k → Set (Surface.plane.{u} false) := fun b =>
    Set.range (Surface.Hom.toContinuousMap (φ b).1)
  have hR : ∀ q, ∃ b, q ∈ R b := fun q => Set.mem_iUnion.1 (hcover.symm ▸ Set.mem_univ q)
  have hopen : ∀ b, IsOpen (R b) := fun b => (Surface.Hom.isOpenEmbedding (φ b).1).isOpen_range
  obtain ⟨a, x, hx⟩ := hR origin
  have hclosed : IsClosed (R a) := by
    refine ⟨?_⟩
    have e : (R a)ᶜ = ⋃ b, ⋃ (_ : b ≠ a), R b := by
      ext y
      refine ⟨fun hy => ?_, fun hy => ?_⟩
      · obtain ⟨b, hb⟩ := hR y
        exact Set.mem_iUnion₂.2 ⟨b, fun e => hy (e ▸ hb), hb⟩
      · obtain ⟨b, hne, hb⟩ := Set.mem_iUnion₂.1 hy
        exact Set.disjoint_left.1 (hdisj hne) hb
    rw [e]
    exact isOpen_biUnion fun b _ => hopen b
  have huniv : R a = Set.univ := IsClopen.eq_univ ⟨hclosed, hopen a⟩ ⟨_, x, rfl⟩
  obtain ⟨y, hy⟩ : unitPoint ∈ R a := huniv.symm ▸ Set.mem_univ _
  have key : ∀ z : (P a).surface, z ∈ (P a).marks → ∀ z' ∈ (P a).marks, z = z' := by
    intro z hz z' hz'
    rcases hP a with e | e <;> revert z z' <;> rw [e] <;> intro z hz z' hz'
    · exact absurd hz (Finset.notMem_empty _)
    · exact (Finset.mem_singleton.1 hz).trans (Finset.mem_singleton.1 hz').symm
  have hxm : x ∈ (P a).marks := ((φ a).2 x).1 (by
    rw [show (Surface.forget false).map (φ a).1 x = origin from hx]
    exact Finset.mem_insert_self _ _)
  have hym : y ∈ (P a).marks := ((φ a).2 y).1 (by
    rw [show (Surface.forget false).map (φ a).1 y = unitPoint from hy]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rw [key x hxm y hym] at hx
  have := congrArg (fun p => ModelDisk.toPlane p 0) (hx.symm.trans hy)
  simp [ModelDisk.toPlane_ofPlane] at this

end Discs

section PositiveEdges

/-- The morphism that keeps the first of two marked planes and forgets the second. -/
def forgetSecond : Fam.pair MarkedPointSurface.forget.{u} MarkedPointSurface.continuous_comp.{u}
    markedPlane markedPlane ⟶
      Fam.singleObj MarkedPointSurface.forget.{u} MarkedPointSurface.continuous_comp.{u}
        markedPlane :=
  ⟨fun i => match i with
    | 0 => Sum.inr ⟨0, 𝟙 markedPlane⟩
    | 1 => Sum.inl PUnit.unit,
  ⟨fun i j f h => by
    fin_cases i
    · obtain ⟨rfl, hf⟩ := Sigma.mk.inj (Sum.inr.inj h)
      obtain rfl := eq_of_heq hf
      exact fun x y hxy => ((MarkedPointSurface.forget.map_id_apply markedPlane x).symm.trans
        hxy).trans (MarkedPointSurface.forget.map_id_apply markedPlane y)
    · exact absurd h Sum.inl_ne_inr,
  fun i i' j f f' hne h h' => by
    fin_cases i <;> fin_cases i'
    · exact absurd rfl hne
    · exact absurd h' Sum.inl_ne_inr
    · exact absurd h Sum.inl_ne_inr
    · exact absurd rfl hne⟩⟩

/-- Forgetting one of two marked planes is an edge, although a marked point goes away. -/
theorem forgetSecond_mem :
    OperadicNerve.edge forgetSecond.{u} ∈ (coveringSubcomplex.{u}).obj (op ⦋1⦌) :=
  (edge_mem_iff _).2 fun j q _ => by
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨(0 : Fin 2), 𝟙 markedPlane, rfl, q, MarkedPointSurface.forget.map_id_apply markedPlane q⟩

/-- A small copy of the plane around the point `(c, 0)`. -/
def box (c : ℝ) : Surface.plane.{u} false ⟶ Surface.plane.{u} false :=
  Surface.planeProdHom false (IncreasingMap.arctanBox c (by norm_num : (0 : ℝ) < 1 / 4))
    (IncreasingMap.arctanBox 0 (by norm_num : (0 : ℝ) < 1 / 4))

theorem abs_box_sub_lt (c : ℝ) (x : Surface.plane.{u} false) :
    |ModelDisk.toPlane (Surface.Hom.toContinuousMap (box.{u} c) x) 0 - c| < 1 / 2 := by
  rw [box, Surface.toContinuousMap_planeProdHom, ModelDisk.toPlane_ofPlane]
  refine lt_of_lt_of_eq (IncreasingMap.abs_arctanBox_sub_lt c
    (by norm_num : (0 : ℝ) < 1 / 4) (ModelDisk.toPlane x 0)) ?_
  norm_num

theorem box_origin (c : ℝ) :
    Surface.Hom.toContinuousMap (box.{u} c) origin = ModelDisk.ofPlane !₂[c, 0] := by
  rw [box, Surface.toContinuousMap_planeProdHom]
  refine congrArg ModelDisk.ofPlane (PiLp.ext fun i => ?_)
  fin_cases i
  · change c + 1 / 4 * Real.arctan 0 = c
    simp
  · change (0 : ℝ) + 1 / 4 * Real.arctan 0 = 0
    simp

theorem box_mem_marks_iff (c : ℝ) (hc : c = 0 ∨ c = 1) (p : Surface.plane.{u} false) :
    (Surface.forget false).map (box.{u} c) p ∈ twoMarked.{u}.marks ↔ p ∈ markedPlane.{u}.marks := by
  classical
  change Surface.Hom.toContinuousMap (box.{u} c) p ∈
    ({origin, unitPoint} : Finset (Surface.plane.{u} false)) ↔
      p ∈ ({origin} : Finset (Surface.plane.{u} false))
  have h := abs_box_sub_lt c p
  have hinj := (Surface.Hom.isOpenEmbedding (box.{u} c)).injective
  have h0 : (!₂[(0 : ℝ), 0]) = (0 : EuclideanSpace ℝ (Fin 2)) :=
    PiLp.ext fun i => by fin_cases i <;> rfl
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (e | e) <;> rcases hc with rfl | rfl
    · exact hinj (e.trans ((box_origin (0 : ℝ)).trans (congrArg ModelDisk.ofPlane h0)).symm)
    · rw [e] at h
      norm_num [ModelDisk.toPlane_ofPlane] at h
    · rw [e] at h
      norm_num [ModelDisk.toPlane_ofPlane] at h
    · exact hinj (e.trans (box_origin (1 : ℝ)).symm)
  · rintro rfl
    rcases hc with rfl | rfl
    · exact Or.inl ((box_origin (0 : ℝ)).trans (congrArg ModelDisk.ofPlane h0))
    · exact Or.inr (box_origin (1 : ℝ))

/-- A marked plane around a mark of the plane with two marks. -/
def markedBox (c : ℝ) (hc : c = 0 ∨ c = 1) : markedPlane.{u} ⟶ twoMarked :=
  ⟨box c, box_mem_marks_iff c hc⟩

/-- Two marked planes around the two marks of the plane with two marks. -/
def intoTwoMarked : Fam.pair MarkedPointSurface.forget.{u}
    MarkedPointSurface.continuous_comp.{u} markedPlane markedPlane ⟶
      Fam.singleObj MarkedPointSurface.forget.{u} MarkedPointSurface.continuous_comp.{u}
        twoMarked :=
  Fam.Hom.ofPair (markedBox 0 (Or.inl rfl)) (markedBox 1 (Or.inr rfl))
    (Surface.Hom.isOpenEmbedding (box 0)).injective (Surface.Hom.isOpenEmbedding (box 1)).injective
    (Set.disjoint_left.2 fun z ⟨x, hx⟩ ⟨y, hy⟩ => by
      have h₀ := abs_box_sub_lt.{u} 0 x
      have h₁ := abs_box_sub_lt.{u} 1 y
      have e : Surface.Hom.toContinuousMap (box 1) y = Surface.Hom.toContinuousMap (box 0) x :=
        hy.trans hx.symm
      rw [e] at h₁
      rw [abs_lt] at h₀ h₁
      linarith)

/-- The two marked planes cover the two marks, neither of them alone. -/
theorem intoTwoMarked_mem :
    OperadicNerve.edge intoTwoMarked.{u} ∈ (coveringSubcomplex.{u}).obj (op ⦋1⦌) :=
  (edge_mem_iff _).2 fun j q hq => by
    classical
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    change q ∈ ({origin, unitPoint} : Finset (Surface.plane.{u} false)) at hq
    rcases Finset.mem_insert.1 hq with rfl | hq
    · refine ⟨(0 : Fin 2), markedBox 0 (Or.inl rfl), rfl, origin, ?_⟩
      exact (box_origin (0 : ℝ)).trans (congrArg ModelDisk.ofPlane
        (PiLp.ext fun i => by fin_cases i <;> rfl))
    · obtain rfl := Finset.mem_singleton.1 hq
      exact ⟨(1 : Fin 2), markedBox 1 (Or.inr rfl), rfl, origin, box_origin (1 : ℝ)⟩

/-- One marked plane does not cover the two marks: the morphism of its family to the plane with
two marks is no edge. -/
theorem markedBox_not_mem :
    OperadicNerve.edge (Fam.Hom.ofCopies (U := MarkedPointSurface.forget.{u})
      (hC := MarkedPointSurface.continuous_comp.{u}) (m := 1) (n := 1) id
      (fun _ => markedBox 0 (Or.inl rfl)) (fun _ => Surface.Hom.injective (box 0))
      (fun i i' h _ => absurd (Subsingleton.elim i i') h)) ∉
        (coveringSubcomplex.{u}).obj (op ⦋1⦌) := fun h => by
  classical
  obtain ⟨i, f, hf, x, hx⟩ := (edge_mem_iff _).1 h (0 : Fin 1) unitPoint
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain rfl : f = markedBox 0 (Or.inl rfl) :=
    (eq_of_heq (Sigma.mk.inj (Sum.inr.inj hf)).2).symm
  have h₀ := abs_box_sub_lt.{u} 0 x
  rw [show Surface.Hom.toContinuousMap (box.{u} 0) x = unitPoint from hx,
    ModelDisk.toPlane_ofPlane] at h₀
  norm_num at h₀

/-- A marked plane shrunk around its mark, as an endomorphism of the marked plane. -/
def shrink : markedPlane.{u} ⟶ markedPlane :=
  ⟨box 0, fun p => by
    refine Finset.mem_singleton.trans (Iff.trans ?_ Finset.mem_singleton.symm)
    have h0 : Surface.Hom.toContinuousMap (box.{u} 0) origin = origin :=
      (box_origin (0 : ℝ)).trans (congrArg ModelDisk.ofPlane
        (PiLp.ext fun i => by fin_cases i <;> rfl))
    exact ⟨fun h => Surface.Hom.injective (box 0) (h.trans h0.symm), fun h => by rw [h]; exact h0⟩⟩

/-- Evaluation at a point is continuous on the space of endomorphisms of the marked plane. -/
theorem continuous_apply_unitPoint :
    Continuous fun f : markedPlane.{u} ⟶ markedPlane =>
      Surface.Hom.toContinuousMap f.1 unitPoint :=
  ((continuous_eval_const (F := C(Surface.plane.{u} false, Surface.plane.{u} false))
    unitPoint).comp continuous_subtype_val).comp (continuous_val markedPlane markedPlane)

end PositiveEdges

section InfiniteFamilies

/-- The small planes around the points `(k, 0)`, for natural numbers `k`, are disjoint. -/
theorem pairwise_disjoint_box : Pairwise fun i j : ℕ =>
    Disjoint (Set.range (Surface.Hom.toContinuousMap (box.{u} i)))
      (Set.range (Surface.Hom.toContinuousMap (box.{u} j))) := fun i j hij => by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  have hi := abs_lt.1 (abs_box_sub_lt i x)
  have hj := abs_lt.1 (hy ▸ abs_box_sub_lt j y)
  rcases le_abs.1 (show 1 ≤ |(i : ℝ) - j| from Nat.pairwise_one_le_dist hij) with h | h <;>
    linarith [hi.1, hi.2, hj.1, hj.2]

/-- A marked disc is a union of finitely many planes: a surface that infinitely many disjoint planes
cover is none. -/
theorem exists_infinite_planes_not_mem_disk2MkdOp :
    ∃ (M : Surface.{u} false) (f : ℕ → (Surface.plane.{u} false ⟶ M)),
      (Pairwise fun i j => Disjoint (Set.range (Surface.Hom.toContinuousMap (f i)))
        (Set.range (Surface.Hom.toContinuousMap (f j)))) ∧
        ⋃ i, Set.range (Surface.Hom.toContinuousMap (f i)) = Set.univ ∧
          (Mkd2Op.vertex (MarkedPointSurface.unmarked M)).1 ∉ (Disk2MkdOp.{u}).obj (op ⦋0⦌) := by
  obtain ⟨U, g, -, hd, hc⟩ := Surface.exists_restrict_planes _ pairwise_disjoint_box.{u}
  refine ⟨_, g, hd, hc, fun h => ?_⟩
  obtain ⟨k, P, φ, hP, -, hcover⟩ := (vertex_mem_disk2MkdOp_iff _).1 h
  let R : ℕ → Set ((Surface.plane.{u} false).restrict U) := fun i =>
    Set.range (Surface.Hom.toContinuousMap (g i))
  have hopen : ∀ i, IsOpen (R i) := fun i => (Surface.Hom.isOpenEmbedding (g i)).isOpen_range
  choose a x hx using fun i => Set.mem_iUnion.1
    (hcover.symm ▸ Set.mem_univ (Surface.Hom.toContinuousMap (g i) origin))
  obtain ⟨i, j, hij, e⟩ := Finite.exists_ne_map_eq_of_infinite a
  have : PreconnectedSpace (P (a i)).surface := by
    rcases hP (a i) with e | e <;> rw [e] <;>
      exact inferInstanceAs (PreconnectedSpace (Surface.plane.{u} false))
  have hcov : Set.univ ⊆ R i ∪ ⋃ b, ⋃ (_ : b ≠ i), R b := fun y _ => by
    obtain ⟨b, hb⟩ := Set.mem_iUnion.1 (hc.symm ▸ Set.mem_univ y)
    rcases eq_or_ne b i with rfl | h
    exacts [Or.inl hb, Or.inr (Set.mem_iUnion₂.2 ⟨b, h, hb⟩)]
  have hsub : Set.range (Surface.Hom.toContinuousMap (φ (a i)).1) ⊆ R i :=
    (isPreconnected_range (Surface.Hom.toContinuousMap (φ (a i)).1).continuous
      ).subset_left_of_subset_union (hopen i) (isOpen_biUnion fun b _ => hopen b)
        (Set.disjoint_iUnion₂_right.2 fun b hb => hd (Ne.symm hb))
        ((Set.subset_univ _).trans hcov) ⟨_, ⟨x i, hx i⟩, origin, rfl⟩
  have hj : Surface.Hom.toContinuousMap (g j) origin ∈
      Set.range (Surface.Hom.toContinuousMap (φ (a i)).1) := e ▸ ⟨x j, hx j⟩
  exact Set.disjoint_left.1 (hd hij) (hsub hj) ⟨origin, rfl⟩

end InfiniteFamilies

section Unmarked

variable {X Y : OperadicNerve.Fam (Surface.forget.{u} false) (Surface.continuous_comp.{u} false)}
  {i : Fin X.1}

theorem mapComponent_unmarked_elim
    (c : PUnit.{u + 1} ⊕
      (Σ j, MarkedPointSurface.unmarked (X.2 i) ⟶ MarkedPointSurface.unmarked (Y.2 j))) :
    mapComponent (G := unmarkedFunctor.{u}) (U' := MarkedPointSurface.forget.{u})
        (hC' := MarkedPointSurface.continuous_comp.{u}) (hC := Surface.continuous_comp.{u} false)
        (X := X) (Y := Y) (i := i)
        (Sum.elim (fun _ => Sum.inl PUnit.unit) (fun p => Sum.inr ⟨p.1, p.2.1⟩) c) = c := by
  rcases c with ⟨⟩ | ⟨j, g⟩
  · rfl
  · exact congrArg Sum.inr (congrArg (Sigma.mk j) (Subtype.ext rfl))

theorem elim_mapComponent_unmarked (c : PUnit.{u + 1} ⊕ (Σ j, X.2 i ⟶ Y.2 j)) :
    Sum.elim (fun _ => (Sum.inl PUnit.unit : PUnit.{u + 1} ⊕ (Σ j, X.2 i ⟶ Y.2 j)))
      (fun p => Sum.inr ⟨p.1, p.2.1⟩)
        (mapComponent (G := unmarkedFunctor.{u}) (U' := MarkedPointSurface.forget.{u})
          (hC' := MarkedPointSurface.continuous_comp.{u}) (hC := Surface.continuous_comp.{u} false)
          (X := X) (Y := Y) (i := i) c) = c := by
  rcases c with ⟨⟩ | ⟨j, g⟩ <;> rfl

omit i in
/-- The surfaces without marked point have exactly the edges of the surfaces. -/
theorem existsUnique_unmarked_edge
    (F : Fam.ofFn MarkedPointSurface.forget.{u} MarkedPointSurface.continuous_comp.{u}
        (fun i => MarkedPointSurface.unmarked (X.2 i)) ⟶
      Fam.ofFn MarkedPointSurface.forget.{u} MarkedPointSurface.continuous_comp.{u}
        fun j => MarkedPointSurface.unmarked (Y.2 j)) :
    ∃! G : X ⟶ Y,
      ((Mkd2Op.unmarked.{u}).app _ (OperadicNerve.edge G)).1 = OperadicNerve.edge F := by
  have himage : ∀ G : X ⟶ Y,
      ((Mkd2Op.unmarked.{u}).app _ (OperadicNerve.edge G)).1 = OperadicNerve.edge
        ((famFunctor (hC' := MarkedPointSurface.continuous_comp.{u})
          (U' := MarkedPointSurface.forget.{u}) unmarkedFunctor.{u}).map G) := fun G => by
    change unmarkedNerveMap.{u}.app _ (OperadicNerve.edge G) = _
    exact nerveMap_edge (G := unmarkedFunctor.{u}) (U' := MarkedPointSurface.forget.{u})
      (hC' := MarkedPointSurface.continuous_comp.{u}) (hC := Surface.continuous_comp.{u} false)
      continuous_unmarkedFunctor_map (X := X) (Y := Y) G
  let comp : ∀ i : Fin X.1, Fam.Component (U := Surface.forget.{u} false)
      (hC := Surface.continuous_comp.{u} false) X Y i := fun i =>
    Sum.elim (fun _ => Sum.inl PUnit.unit) (fun p => Sum.inr ⟨p.1, p.2.1⟩) (F.1 i)
  have hcomp : ∀ (i : Fin X.1) (j : Fin Y.1) (f : X.2 i ⟶ Y.2 j), comp i = Sum.inr ⟨j, f⟩ →
      ∃ g, F.1 i = Sum.inr ⟨j, g⟩ ∧ g.1 = f := fun i j f h => by
    rcases hF : F.1 i with c | ⟨j', g⟩
    · simp [comp, hF] at h
    · simp only [comp, hF, Sum.elim_inr] at h
      obtain ⟨rfl, hg⟩ := Sigma.mk.inj (Sum.inr.inj h)
      exact ⟨g, rfl, eq_of_heq hg⟩
  let G : X ⟶ Y := ⟨comp, fun i j f h => by
      obtain ⟨g, hg, rfl⟩ := hcomp i j f h
      exact F.2.1 i j g hg,
    fun i i' j f f' hne h h' => by
      obtain ⟨g, hg, rfl⟩ := hcomp i j f h
      obtain ⟨g', hg', rfl⟩ := hcomp i' j f' h'
      exact F.2.2 i i' j g g' hne hg hg'⟩
  refine ⟨G, (himage G).trans (congrArg OperadicNerve.edge (Subtype.ext (funext fun i => ?_))),
    fun G' hG' => ?_⟩
  · exact mapComponent_unmarked_elim (X := X) (Y := Y) (i := i) (F.1 i)
  · refine Subtype.ext (funext fun i => ?_)
    exact (elim_mapComponent_unmarked (G'.1 i)).symm.trans
      (congrArg (Sum.elim (fun _ => (Sum.inl PUnit.unit : PUnit.{u + 1} ⊕ (Σ j, X.2 i ⟶ Y.2 j)))
          fun p : Σ j, MarkedPointSurface.unmarked (X.2 i) ⟶ MarkedPointSurface.unmarked (Y.2 j) =>
            Sum.inr ⟨p.1, p.2.1⟩)
        (congrFun (congrArg Subtype.val (edge_injective ((himage G').symm.trans hG'))) i))

end Unmarked

section DisjointUnions

/-- Marked surfaces have disjoint unions: marked surfaces indexed by a finite type embed with
disjoint images that cover in one marked surface. -/
theorem exists_union {ι : Type} [Finite ι] (M : ι → MarkedPointSurface.{u}) :
    ∃ (S : MarkedPointSurface.{u}) (inc : ∀ i, M i ⟶ S),
      (Pairwise (Function.onFun Disjoint fun i =>
          Set.range (MarkedPointSurface.forget.map (inc i)))) ∧
        ⋃ i, Set.range (MarkedPointSurface.forget.map (inc i)) = Set.univ := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨S, inc, -, hinj, hd, hc, -⟩ :=
    exists_isDisjointUnion (U := Surface.forget.{u} false) (Surface.continuous_comp.{u} false)
      (fun _ => True)
      ⟨(Surface.plane.{u} false).restrict ⊥, trivial, Surface.isEmpty_restrict_bot _,
        fun W => Surface.nonempty_unique_hom_of_isEmpty _ W⟩
      (fun A B _ _ => let ⟨S, inl, inr, _, _, h⟩ := Surface.exists_isBinaryDisjointUnion A B
        ⟨S, inl, inr, trivial, h⟩)
      ι (fun i => (M i).surface) fun _ => trivial
  refine ⟨⟨S, Finset.univ.biUnion fun i =>
      (M i).marks.image fun p => Surface.Hom.toContinuousMap (inc i) p, fun p hp => ?_⟩,
    fun i => ⟨inc i, fun p => ?_⟩, hd, hc⟩
  · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hi
    exact fun h => (M i).not_isBoundaryPoint q hq ((Surface.Hom.isBoundaryPoint_iff (inc i) q).1 h)
  · refine ⟨fun hp => ?_, fun hp => Finset.mem_biUnion.2
      ⟨i, Finset.mem_univ _, Finset.mem_image.2 ⟨p, hp, rfl⟩⟩⟩
    obtain ⟨i', -, hi'⟩ := Finset.mem_biUnion.1 hp
    obtain ⟨q, hq, hqp⟩ := Finset.mem_image.1 hi'
    obtain rfl : i' = i := by
      by_contra hne
      exact Set.disjoint_left.1 (hd hne) ⟨q, hqp⟩ ⟨p, rfl⟩
    exact Surface.Hom.injective (inc i') hqp ▸ hq

/-- A member of the target of a coCartesian edge maps to a marked surface covered by the members
of the source sent to it: the tensor product is the disjoint union. -/
theorem exists_hom_union_of_isCoCartesianEdge {X Y : Families.{u}} (F : X ⟶ Y)
    (hF : OperadicNerve.edge F ∈ (coveringSubcomplex.{u}).obj (op ⦋1⦌))
    (he : IsCoCartesianEdge (Mkd2Op.{u}).2
      (⟨OperadicNerve.edge F, hF⟩ : (Mkd2Op.{u}).1 _⦋1⦌)) (j : Fin Y.1) :
    ∃ (S : MarkedPointSurface.{u})
      (inc : ∀ i : {i : Fin X.1 // Fam.Hom.index F i = some j}, X.2 i ⟶ S),
      Nonempty (Y.2 j ⟶ S) ∧ ⋃ i, Set.range (MarkedPointSurface.forget.map (inc i)) = Set.univ := by
  obtain ⟨S, inc, hd, hc⟩ := exists_union fun i : {i : Fin X.1 // Fam.Hom.index F i = some j} =>
    X.2 i
  let comp : ∀ i : Fin X.1, Fam.Component X (Fam.singleObj MarkedPointSurface.forget.{u}
      MarkedPointSurface.continuous_comp.{u} S) i := fun i =>
    if h : Fam.Hom.index F i = some j then Sum.inr ⟨0, inc ⟨i, h⟩⟩ else Sum.inl PUnit.unit
  have hcomp : ∀ (i : Fin X.1) (m : Fin 1) (f : X.2 i ⟶ S), comp i = Sum.inr ⟨m, f⟩ →
      ∃ h, inc ⟨i, h⟩ = f := fun i m f hf => by
    by_cases h : Fam.Hom.index F i = some j
    · simp only [comp, dif_pos h] at hf
      exact ⟨h, eq_of_heq (Sigma.mk.inj (Sum.inr.inj hf)).2⟩
    · simp [comp, h] at hf
  let G : X ⟶ Fam.singleObj MarkedPointSurface.forget.{u}
      MarkedPointSurface.continuous_comp.{u} S :=
    ⟨comp, fun i m f hf => by
      obtain ⟨h, rfl⟩ := hcomp i m f hf
      exact Surface.Hom.injective (inc ⟨i, h⟩).1,
    fun i i' m f f' hne hf hf' => by
      obtain ⟨h, rfl⟩ := hcomp i m f hf
      obtain ⟨h', rfl⟩ := hcomp i' m f' hf'
      exact hd fun e => hne (congrArg Subtype.val e)⟩
  have hG : CoversMarks G := fun m q _ => by
    obtain rfl : m = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hc.symm ▸ Set.mem_univ q)
    exact ⟨i.1, inc i, dif_pos i.2, hi⟩
  have hβ : ∀ i, Fam.Hom.index G i =
      (Fam.Hom.index F i).bind fun j' => if j' = j then some 0 else none := fun i => by
    change Sum.elim (fun _ => none) (fun p => some p.1) (comp i) = _
    by_cases h : Fam.Hom.index F i = some j
    · simp [comp, h]
    · rcases hi : Fam.Hom.index F i with _ | j' <;> simp_all [comp]
  obtain ⟨H, hH⟩ := OperadicNerve.exists_hom_of_isCoCartesianEdge coveringSubcomplex.{u} F G _ hF (edge_mem G hG)
    he hβ
  obtain ⟨f, -⟩ := Fam.Hom.exists_of_index_eq_some H (a := j) (b := 0) (by rw [hH]; simp)
  exact ⟨S, inc, ⟨f⟩, hc⟩

end DisjointUnions

section TruthValues

variable (P : MarkedPointSurface.{u} → Prop)
  (hP : ∀ ⦃X Y : MarkedPointSurface.{u}⦄, (X ⟶ Y) → P X → P Y)

/-- The map to truth values of a property inherited along morphisms. -/
def invariantMap : (Mkd2Op.{u}).1 ⟶ nerve PropFam.{u + 1} :=
  coveringSubcomplex.ι ≫ OperadicNerve.ofInvariant P hP

theorem invariantMap_comp_proj : invariantMap P hP ≫ PropFam.proj = (Mkd2Op.{u}).2 :=
  rfl

/-- A property with a marked surface extended from discs holds on some disc. -/
theorem exists_of_isLeftKanExtendedAt (S : MarkedPointSurface.{u})
    (h : IsLeftKanExtendedAt PropFam.proj (Mkd2Op.{u}).2 Disk2MkdOp.{u} (invariantMap P hP)
      (Mkd2Op.vertex S)) (hS : P S) :
    ∃ N, IsDiskUnion N ∧ P N := by
  obtain ⟨c, x, hc, hx, hcol⟩ := h
  have hv : PropFam.val x := by
    obtain ⟨x, hxm⟩ := x
    obtain rfl : x = (OperadicNerve.ofInvariant P hP).app _ (Mkd2Op.vertex S).1.1 := hx
    exact (InfinityCat.OperadicNerve.val_ofInvariant_app P hP _ hxm).2 ⟨(0 : Fin 1), hS⟩
  obtain ⟨k, hk⟩ := ((PropFam.isColimitCocone_iff c x).1 hcol).2 hv
  let v := (Disk2MkdOp.{u}.fromPreimage _ ≫ Disk2MkdOp.{u}.ι).app _ k
  have hk' : ((ι₀ ≫ c).app _ k).1 = (invariantMap P hP).app _ v := by
    have e := congrArg (fun φ => (ι₀ ≫ φ).app (op ⦋0⦌) k) hc
    rw [show ι₀ ≫ subcomplexOverCocone (Mkd2Op.{u}).2 Disk2MkdOp.{u} (Mkd2Op.vertex S) ≫
        (InfinityCat.underlying (Mkd2Op.{u}).2).ι ≫ invariantMap P hP = _ from
      ι₀_cocone_preimage_comp _ _ _ _] at e
    exact e
  have hv' : (invariantMap P hP).app _ v ∈ (underlying PropFam.proj.{u + 1}).obj (op ⦋0⦌) :=
    hk' ▸ Subtype.property _
  have hk'' : PropFam.val ⟨_, hv'⟩ := (congrArg PropFam.val (Subtype.ext hk')).mp hk
  obtain ⟨i, hi⟩ := (InfinityCat.OperadicNerve.val_ofInvariant_app P hP v.1 hv').1 hk''
  have hD : v ∈ (Disk2MkdOp.{u}).obj (op ⦋0⦌) := k.2
  exact ⟨_, (vertex_mem_fullSubcomplex_iff v).1 hD i, hi⟩

/-- A property that holds at a marked surface only if it holds at marked discs with an edge to
it is extended from marked discs there. -/
theorem isLeftKanExtendedAt_of_exists (S : MarkedPointSurface.{u})
    (h : P S → ∃ (N : MarkedPointSurface.{u}) (g : N ⟶ S), IsDiskUnion N ∧ P N ∧
      ∀ q ∈ S.marks, q ∈ Set.range (MarkedPointSurface.forget.map g)) :
    IsLeftKanExtendedAt PropFam.proj (Mkd2Op.{u}).2 Disk2MkdOp.{u} (invariantMap P hP)
      (Mkd2Op.vertex S) := by
  let p := (Mkd2Op.{u}).2
  let m := Mkd2Op.vertex S
  let G := invariantMap P hP
  have hR : (subcomplexOverCocone p Disk2MkdOp.{u} m ≫ (InfinityCat.underlying p).ι ≫ G) ≫
      PropFam.proj = const (NFin.pt 1) := by
    simp only [Category.assoc]
    rw [invariantMap_comp_proj, fibre_ι_comp, comp_const]
  let c := Subcomplex.lift _ (range_le_fibre _ _ _ hR)
  have hc : c ≫ (underlying PropFam.proj.{u + 1}).ι = _ := Subcomplex.lift_ι _ _
  have hm : G.app _ m.1 ∈ (underlying PropFam.proj.{u + 1}).obj (op ⦋0⦌) :=
    (vertex_mem_fibre_iff _ _ _).2 ((vertex_mem_fibre_iff _ _ _).1 m.2)
  refine ⟨c, ⟨_, hm⟩, hc, rfl, (PropFam.isColimitCocone_iff c _).2 ⟨?_, fun hv => ?_⟩⟩
  · rw [← cancel_mono (underlying PropFam.proj.{u + 1}).ι, Category.assoc, hc]
    refine (ι₁_cocone_preimage_comp p Disk2MkdOp.{u} m G).trans ?_
    rfl
  obtain ⟨i, hi⟩ := (InfinityCat.OperadicNerve.val_ofInvariant_app P hP _ hm).1 hv
  obtain ⟨N, g, hN, hPN, hg⟩ := h hi
  obtain ⟨F, hF, hFc⟩ := exists_hom_singleObj g hg
  let e : (Mkd2Op.{u}).1 _⦋1⦌ := ⟨OperadicNerve.edge F, edge_mem F hFc⟩
  obtain ⟨k, hk⟩ := exists_vertex_preimage_of_edge p Disk2MkdOp.{u} m e
    (OperadicNerve.edge_mem_underlying F hF) (Subtype.ext (δ_zero_edge F))
    ((vertex_mem_fullSubcomplex_iff _).2 (by
      change ∀ i, IsDiskUnion ((family ((OperadicNerve _ _).δ 1 (OperadicNerve.edge F))).2 i)
      rw [δ_one_edge]
      exact fun _ => hN))
  refine ⟨k, ?_⟩
  have hk' : ((ι₀ ≫ c).app _ k).1 =
      (OperadicNerve.ofInvariant P hP).app _
        (pt MarkedPointSurface.forget.{u} MarkedPointSurface.continuous_comp.{u} N) := by
    have e₁ := congrArg (fun φ => (ι₀ ≫ φ).app (op ⦋0⦌) k) hc
    refine (e₁.trans (congrArg (fun φ => φ.app (op ⦋0⦌) k)
      (ι₀_cocone_preimage_comp p Disk2MkdOp.{u} m G))).trans (congrArg ((OperadicNerve.ofInvariant P hP).app _) ?_)
    exact (congrArg Subtype.val hk).trans (δ_one_edge F)
  exact (iff_of_eq (congrArg PropFam.val (Subtype.ext hk'))).2
    ((val_ofInvariant_app_pt P hP N (hk' ▸ Subtype.property _)).2 hPN)

/-- A property that every covering morphism reflects sends every edge to a coCartesian edge. -/
theorem isCoCartesianEdge_of_covers {X : SSet.{u + 1}} (e : X _⦋1⦌)
    (g : X ⟶ (Mkd2Op.{u}).1)
    (h : ∀ {A B : Families.{u}} (F : A ⟶ B), CoversMarks F →
      ∀ j, P (B.2 j) → ∃ i, Fam.Hom.index F i = some j ∧ P (A.2 i)) :
    IsCoCartesianEdge PropFam.proj.{u + 1} ((g ≫ invariantMap P hP).app _ e) := by
  obtain ⟨A, B, F, hF⟩ := exists_edge_eq (g.app _ e).1
  have hF' : CoversMarks F := (edge_mem_iff F).1 (hF ▸ (g.app _ e).2)
  change IsCoCartesianEdge _ ((OperadicNerve.ofInvariant P hP).app _ (g.app _ e).1)
  rw [hF, ofInvariant_app_edge]
  exact PropFam.isCoCartesianEdge_of_forall_mem _ fun j hj => h F hF' j hj

/-- Example: "false" is a factorization homology of marked surfaces. -/
theorem isMarkedSurfaceFactorizationHomology_false :
    IsMarkedSurfaceFactorizationHomology.{u, v} PropFam.proj.{u + 1}
      (invariantMap (fun _ => False) fun _ _ _ h => h) := by
  refine ⟨PropFam.isSymmetricMonoidal_proj, ⟨?_, fun e _ => ?_⟩, ⟨rfl, fun e _ => ?_⟩,
    fun S _ => isLeftKanExtendedAt_of_exists _ _ S False.elim⟩
  · rw [Category.assoc, invariantMap_comp_proj]
  · exact isCoCartesianEdge_of_covers _ _ e (Disk2MkdOp.{u}).ι fun _ _ _ h => h.elim
  · exact isCoCartesianEdge_of_covers _ _ e (𝟙 _) fun _ _ _ h => h.elim

/-- Having a marked point is inherited along embeddings. -/
theorem marks_nonempty_of_hom ⦃X Y : MarkedPointSurface.{u}⦄ (f : X ⟶ Y) :
    X.marks.Nonempty → Y.marks.Nonempty :=
  fun ⟨p, hp⟩ => ⟨_, (f.2 p).2 hp⟩

/-- Example: "has a marked point" is the factorization homology of the pair of "false" on the
plain disc and "true" on the marked disc. -/
theorem isMarkedSurfaceFactorizationHomology_marks_nonempty :
    IsMarkedSurfaceFactorizationHomology.{u, v} PropFam.proj.{u + 1}
      (invariantMap (fun X => X.marks.Nonempty) marks_nonempty_of_hom) := by
  have key : ∀ {A B : Families.{u}} (F : A ⟶ B), CoversMarks F → ∀ j, (B.2 j).marks.Nonempty →
      ∃ i, Fam.Hom.index F i = some j ∧ (A.2 i).marks.Nonempty := fun F hF j ⟨q, hq⟩ => by
    obtain ⟨⟨i, x⟩, ⟨hx, f, hf, -⟩, -⟩ := existsUnique_mark F hF j q hq
    exact ⟨i, Fam.Hom.index_of_eq_inr _ hf, x, hx⟩
  refine ⟨PropFam.isSymmetricMonoidal_proj, ⟨?_, fun e _ => ?_⟩, ⟨rfl, fun e _ => ?_⟩,
    fun S _ => isLeftKanExtendedAt_of_exists _ _ S fun ⟨q, hq⟩ => ?_⟩
  · rw [Category.assoc, invariantMap_comp_proj]
  · exact isCoCartesianEdge_of_covers _ _ e (Disk2MkdOp.{u}).ι key
  · exact isCoCartesianEdge_of_covers _ _ e (𝟙 _) key
  · obtain ⟨N, g, hN, hg⟩ := exists_isDiskUnion_covering S
    obtain ⟨x, hx⟩ := hg q hq
    exact ⟨N, g, hN, ⟨x, (g.2 x).1 (by
      rw [show (Surface.forget false).map g.1 x = q from hx]; exact hq)⟩, hg⟩

/-- Its values on the two discs: `false` on the plane and `true` on the marked plane. -/
theorem marks_nonempty_values :
    ¬ plane.{u}.marks.Nonempty ∧ markedPlane.{u}.marks.Nonempty :=
  ⟨Finset.not_nonempty_empty, origin, Finset.mem_singleton_self _⟩

/-- "Has a boundary point" is symmetric monoidal: a disjoint union has one only in a member. -/
theorem isSymMonFunctor_boundary :
    IsSymMonFunctor (Mkd2Op.{u}).2 PropFam.proj.{u + 1}
      (invariantMap (fun X => ∃ x : X.surface, X.surface.corners.IsBoundaryPoint x)
        fun _ _ f h => Surface.exists_isBoundaryPoint_of_hom f.1 h) := by
  refine ⟨rfl, fun e he => ?_⟩
  obtain ⟨e, hmem⟩ := e
  obtain ⟨X, Y, F, rfl⟩ := exists_edge_eq e
  change IsCoCartesianEdge _ ((OperadicNerve.ofInvariant _ _).app _ (OperadicNerve.edge F))
  rw [ofInvariant_app_edge]
  refine PropFam.isCoCartesianEdge_of_forall_mem _ fun j hj => ?_
  obtain ⟨S, inc, ⟨f⟩, hc⟩ := exists_hom_union_of_isCoCartesianEdge F hmem he j
  obtain ⟨x, hx⟩ := Surface.exists_isBoundaryPoint_of_hom f.1 hj
  obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.1 (hc.symm ▸ Set.mem_univ x)
  exact ⟨i.1, i.2, y, (Surface.Hom.isBoundaryPoint_iff (inc i).1 y).1 hx⟩

/-- Non-example: "has a boundary point" is not extended from marked discs. -/
theorem not_isMarkedSurfaceFactorizationHomology_boundary :
    ¬ IsMarkedSurfaceFactorizationHomology.{u, u} PropFam.proj.{u + 1}
      (invariantMap (fun X => ∃ x : X.surface, X.surface.corners.IsBoundaryPoint x)
        fun _ _ f h => Surface.exists_isBoundaryPoint_of_hom f.1 h) := fun h => by
  obtain ⟨N, hN, x, hx⟩ := exists_of_isLeftKanExtendedAt _ _
    (MarkedPointSurface.unmarked halfPlane.{u}) (h.2.2.2 _ inferInstance)
    exists_isBoundaryPoint_halfPlane
  exact not_isBoundaryPoint_of_isDiskUnion hN x hx

/-- An edge to a family without marks covers. -/
theorem edgeCovers_of_marks_eq_empty
    (e : (OperadicNerve MarkedPointSurface.forget.{u} MarkedPointSurface.continuous_comp.{u}) _⦋1⦌)
    (h : ∀ j, ((family ((OperadicNerve _ _).δ 0 e)).2 j).marks = ∅) : EdgeCovers e := by
  obtain ⟨A, B, F, rfl⟩ := exists_edge_eq e
  rw [δ_zero_edge] at h
  exact (edgeCovers_edge_iff F).2 (coversMarks_of_marks_eq_empty F h)

/-- A covering edge out of the empty family ends at a family without marks. -/
theorem marks_eq_empty_of_edgeCovers
    (e : (OperadicNerve MarkedPointSurface.forget.{u} MarkedPointSurface.continuous_comp.{u}) _⦋1⦌)
    (he : EdgeCovers e) (h : (family ((OperadicNerve _ _).δ 1 e)).1 = 0) :
    ∀ j, ((family ((OperadicNerve _ _).δ 0 e)).2 j).marks = ∅ := by
  obtain ⟨A, B, F, rfl⟩ := exists_edge_eq e
  rw [δ_one_edge] at h
  rw [δ_zero_edge]
  intro j
  refine Finset.eq_empty_of_forall_notMem fun q hq => ?_
  obtain ⟨i, -⟩ := (edgeCovers_edge_iff F).1 he j q hq
  have : i.1 < 0 := lt_of_lt_of_eq i.2 h
  omega

/-- The unit: the edge from the empty family to an empty surface is coCartesian among marked
surfaces. -/
theorem isCoCartesianEdge_edge_empty (S₀ : Surface.{u} false) [IsEmpty S₀] :
    IsCoCartesianEdge (Mkd2Op.{u}).2
      (⟨OperadicNerve.edge (Fam.Hom.ofEmpty (Fam.singleObj MarkedPointSurface.forget.{u}
          MarkedPointSurface.continuous_comp.{u} (MarkedPointSurface.unmarked S₀))),
        ofEmpty_mem S₀⟩ : (Mkd2Op.{u}).1 _⦋1⦌) := by
  have huniq : ∀ Z : MarkedPointSurface.{u}, Nonempty
      (Unique (MarkedPointSurface.unmarked S₀ ⟶ Z)) := fun Z => by
    obtain ⟨hu⟩ := Surface.nonempty_unique_hom_of_isEmpty S₀ Z.surface
    exact ⟨{ default := ⟨hu.default, fun p => (IsEmpty.false (α := S₀) p).elim⟩
             uniq := fun f => Subtype.ext (hu.uniq f.1) }⟩
  have he := OperadicNerve.isCoCartesianEdge_edge_of_isEmpty
    (U := MarkedPointSurface.forget.{u}) (hC := MarkedPointSurface.continuous_comp.{u})
    (S₀ := MarkedPointSurface.unmarked S₀) (inferInstanceAs (IsEmpty S₀)) huniq
    (Fam.Hom.ofEmpty _)
  intro n σ₀ τ hτ h0
  obtain ⟨σ, hσ, hσp⟩ := he n (σ₀ ≫ coveringSubcomplex.{u}.ι) τ
    ((Category.assoc _ _ _).trans hτ) (congrArg Subtype.val h0)
  have hv : ∀ b : Fin (n + 3), ∀ j,
      ((family (σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm b))).2 j).marks = ∅ := by
    intro b
    let ed := stdSimplex.edge.{u + 1} (n + 2) 0 b (Fin.zero_le b)
    have hmem : ed ∈ (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u + 1}).Subcomplex).obj (op ⦋1⦌) :=
      (horn.edge (n + 2) 0 0 b (Fin.zero_le b) (by
        refine (Finset.card_le_two (a := (0 : Fin (n + 3))) (b := b)).trans' ?_ |>.trans (by omega)
        simp)).2
    have hedge : σ.app _ ed = (σ₀.app _ ⟨_, hmem⟩).1 :=
      congrArg (fun f => f.app (op ⦋1⦌) ⟨_, hmem⟩) hσ
    have hcov : EdgeCovers (σ.app _ ed) := by
      rw [hedge]
      have h := (σ₀.app _ ⟨_, hmem⟩).2 (𝟙 _)
      rw [op_id, Functor.map_id_apply] at h
      exact h
    have hb : stdSimplex.obj₀Equiv.symm b = (Δ[n + 2] : SSet.{u + 1}).δ 0 ed :=
      stdSimplex.obj₀Equiv.injective ((Equiv.apply_symm_apply _ _).trans rfl)
    have h₀ : stdSimplex.obj₀Equiv.symm (0 : Fin (n + 3)) = (Δ[n + 2] : SSet.{u + 1}).δ 1 ed :=
      stdSimplex.obj₀Equiv.injective ((Equiv.apply_symm_apply _ _).trans rfl)
    let e₁ := (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u + 1}).Subcomplex).ι.app _ (hornInitialEdge n)
    have h₁ : stdSimplex.obj₀Equiv.symm (0 : Fin (n + 3)) = (Δ[n + 2] : SSet.{u + 1}).δ 1 e₁ :=
      stdSimplex.obj₀Equiv.injective ((Equiv.apply_symm_apply _ _).trans rfl)
    have hσ₁ : σ.app _ e₁ = OperadicNerve.edge (Fam.Hom.ofEmpty (Fam.singleObj
        MarkedPointSurface.forget.{u} MarkedPointSurface.continuous_comp.{u}
          (MarkedPointSurface.unmarked S₀))) :=
      (congrArg (fun f => f.app (op ⦋1⦌) (hornInitialEdge n)) hσ).trans (congrArg Subtype.val h0)
    rw [congrArg (σ.app (op ⦋0⦌)) hb, SSet.δ_naturality_apply σ 0 ed]
    refine marks_eq_empty_of_edgeCovers _ hcov ?_
    rw [← SSet.δ_naturality_apply σ 1 ed, ← congrArg (σ.app (op ⦋0⦌)) h₀,
      congrArg (σ.app (op ⦋0⦌)) h₁, SSet.δ_naturality_apply σ 1 e₁, hσ₁, δ_one_edge]
    rfl
  have hrange : Subcomplex.range σ ≤ coveringSubcomplex.{u} := by
    intro Δ x hx e
    obtain ⟨y, rfl⟩ := hx
    refine edgeCovers_of_marks_eq_empty _ ?_
    rw [← NatTrans.naturality_apply σ e.op y, ← SSet.δ_naturality_apply σ (0 : Fin 2)]
    obtain ⟨b, hb⟩ := stdSimplex.obj₀Equiv.symm.surjective
      ((Δ[n + 2] : SSet.{u + 1}).δ 0 ((Δ[n + 2] : SSet.{u + 1}).map e.op y))
    rw [← hb]
    exact hv b
  refine ⟨Subcomplex.lift σ hrange, ?_, ?_⟩
  · exact (cancel_mono coveringSubcomplex.{u}.ι).1 ((Category.assoc _ _ _).trans
      ((congrArg ((Λ[n + 2, 0]).ι ≫ ·) (Subcomplex.lift_ι σ hrange)).trans hσ))
  · exact (Category.assoc (Subcomplex.lift σ hrange) coveringSubcomplex.ι
      (OperadicNerve.proj _ _)).symm.trans
        ((congrArg (· ≫ OperadicNerve.proj _ _) (Subcomplex.lift_ι σ hrange)).trans hσp)

/-- "True" is a left Kan extension from marked discs at every marked surface. -/
theorem isLeftKanExtendedAt_true (S : MarkedPointSurface.{u}) :
    IsLeftKanExtendedAt PropFam.proj (Mkd2Op.{u}).2 Disk2MkdOp.{u}
      (invariantMap (fun _ => True) fun _ _ _ h => h) (Mkd2Op.vertex S) :=
  isLeftKanExtendedAt_of_exists _ _ S fun _ =>
    let ⟨N, g, hN, hg⟩ := exists_isDiskUnion_covering S
    ⟨N, g, hN, trivial, hg⟩

/-- Non-example: "true" is extended from marked discs and is no factorization homology, as it
sends the empty surface, the unit, to `true`. -/
theorem not_isMarkedSurfaceFactorizationHomology_true :
    ¬ IsMarkedSurfaceFactorizationHomology.{u, u} PropFam.proj.{u + 1}
      (invariantMap (fun _ => True) fun _ _ _ h => h) := fun h => by
  have h1 := h.2.2.1.2 _ (isCoCartesianEdge_edge_empty ((Surface.plane.{u} false).restrict ⊥))
  change IsCoCartesianEdge _ ((OperadicNerve.ofInvariant _ _).app _ (OperadicNerve.edge _)) at h1
  rw [ofInvariant_app_edge, PropFam.isCoCartesianEdge_iff] at h1
  obtain ⟨a, -⟩ := (h1 (0 : Fin 1)).1 trivial
  exact a.elim0

/-- "False" with one truth value over every finite set, whatever its number of elements. -/
def singleFalse : (Mkd2Op.{u}).1 ⟶ nerve (ULift.{u + 1} Prop) ⊗ NFin.{u + 1} :=
  lift (SSet.const (nerveEquiv.symm ⟨False⟩)) (Mkd2Op.{u}).2

/-- Non-example: with one truth value over every finite set there is no tensor product, and "false"
is no factorization homology. -/
theorem singleFalse_not_isMarkedSurfaceFactorizationHomology :
    ¬ IsMarkedSurfaceFactorizationHomology.{u, v}
      (snd (nerve (ULift.{u + 1} Prop)) NFin.{u + 1}) singleFalse := by
  rintro ⟨h, -⟩
  obtain ⟨F, -, hX, -, G, hG, -⟩ := h.segal 0
  let X : SSet.{u + 1} := fibre (snd (nerve (ULift.{u + 1} Prop)) NFin.{u + 1}) (NFin.pt 0)
  let π : X ⟶ nerve (ULift.{u + 1} Prop) := (fibre _ _).ι ≫ fst _ _
  let a : Prop → X _⦋0⦌ := fun P =>
    ⟨(nerveEquiv.symm ⟨P⟩, NFin.pt 0), (vertex_mem_fibre_iff _ _ _).2 rfl⟩
  have hc : (Limits.Pi.lift F ≫ G).app (op ⦋0⦌) (a True) =
      (Limits.Pi.lift F ≫ G).app (op ⦋0⦌) (a False) := by
    have h : (const (a True) : Δ[0] ⟶ X) ≫ Limits.Pi.lift F = const (a False) ≫ Limits.Pi.lift F :=
      Limits.Pi.hom_ext _ _ fun i => i.elim0
    exact congrArg (fun f => yonedaEquiv (f ≫ G)) h
  have key : ∀ {f g : X ⟶ X}, AreNaturallyEquivalent f g → ∀ x : X _⦋0⦌,
      nerveEquiv (π.app (op ⦋0⦌) (f.app (op ⦋0⦌) x)) ≤
        nerveEquiv (π.app (op ⦋0⦌) (g.app (op ⦋0⦌) x)) := by
    rintro f g ⟨H, rfl, rfl, -⟩ x
    exact nerve_homotopy_le (H ≫ π) x
  have h₁ := key hG (a True)
  rw [hc] at h₁
  exact (h₁.trans (key hG.symm (a False)) : True → False) trivial

/-- The extension holds at every second countable surface, and at every surface when the small
sets are those of the surfaces. -/
theorem isLeftKanExtendedAt_of_isMarkedSurfaceFactorizationHomology {V : SSet.{u + 1}}
    (q : V ⟶ InfinityCat.NFin.{u + 1}) (G : (Mkd2Op.{u}).1 ⟶ V) :
    (IsMarkedSurfaceFactorizationHomology.{u, u} q G → ∀ S : MarkedPointSurface.{u},
        IsLeftKanExtendedAt q (Mkd2Op.{u}).2 Disk2MkdOp.{u} G (Mkd2Op.vertex S)) ∧
      (IsMarkedSurfaceFactorizationHomology.{u, v} q G → ∀ S : MarkedPointSurface.{u},
        SecondCountableTopology S.surface →
          IsLeftKanExtendedAt q (Mkd2Op.{u}).2 Disk2MkdOp.{u} G (Mkd2Op.vertex S)) :=
  ⟨fun h S => h.2.2.2 S inferInstance,
    fun h S _ => h.2.2.2 S (Surface.small_of_secondCountableTopology S.surface)⟩

/-- Finitely many discs make up a small set of points. -/
theorem small_of_isDiskUnion {N : MarkedPointSurface.{u}} (h : IsDiskUnion N) :
    Small.{v} N.surface := by
  obtain ⟨k, P, φ, hP, -, hc⟩ := h
  have hs : ∀ a, Small.{v} (P a).surface := fun a => by
    rcases hP a with h | h <;> rw [h] <;> exact Surface.small_disk ∅
  refine small_of_surjective (f := fun p : Σ a, (P a).surface =>
    MarkedPointSurface.forget.map (φ p.1) p.2) fun x => ?_
  obtain ⟨a, y, hy⟩ := Set.mem_iUnion.1 (hc.symm ▸ Set.mem_univ x)
  exact ⟨⟨a, y⟩, hy⟩

/-- Sizes: "the set of points is not small" is a factorization homology of marked surfaces, as
nothing is asked at the surfaces that are too large for the colimits of the target; it is none when
the small sets are those of the surfaces. -/
theorem isMarkedSurfaceFactorizationHomology_not_small :
    IsMarkedSurfaceFactorizationHomology.{v + 1, v} PropFam.proj.{v + 2}
        (invariantMap (fun X => ¬ Small.{v} X.surface)
          fun _ _ f h _ => h (Surface.small_of_hom f.1)) ∧
      ¬ IsMarkedSurfaceFactorizationHomology.{v + 1, v + 1} PropFam.proj.{v + 2}
        (invariantMap (fun X => ¬ Small.{v} X.surface)
          fun _ _ f h _ => h (Surface.small_of_hom f.1)) := by
  refine ⟨⟨PropFam.isSymmetricMonoidal_proj, ⟨?_, fun e _ => ?_⟩, ⟨rfl, fun e he => ?_⟩,
    fun S hS => isLeftKanExtendedAt_of_exists _ _ S fun h => (h hS).elim⟩, fun h => ?_⟩
  · rw [Category.assoc, invariantMap_comp_proj]
  · obtain ⟨⟨e, hmem⟩, hD⟩ := e
    obtain ⟨X, Y, F, rfl⟩ := exists_edge_eq e
    change IsCoCartesianEdge _ ((OperadicNerve.ofInvariant _ _).app _ (OperadicNerve.edge F))
    rw [ofInvariant_app_edge]
    exact PropFam.isCoCartesianEdge_of_forall_mem _ fun j hj =>
      (hj (small_of_isDiskUnion (((edge_mem_disk2MkdOp_iff F).1 ⟨hmem, hD⟩).2.2 j))).elim
  · obtain ⟨e, hmem⟩ := e
    obtain ⟨X, Y, F, rfl⟩ := exists_edge_eq e
    change IsCoCartesianEdge _ ((OperadicNerve.ofInvariant _ _).app _ (OperadicNerve.edge F))
    rw [ofInvariant_app_edge]
    refine PropFam.isCoCartesianEdge_of_forall_mem _ fun j hj => ?_
    obtain ⟨S, inc, ⟨f⟩, hc⟩ := exists_hom_union_of_isCoCartesianEdge F hmem he j
    by_contra hn
    push Not at hn
    have hs : ∀ i : {i : Fin X.1 // Fam.Hom.index F i = some j}, Small.{v} (X.2 i).surface :=
      fun i => not_not.1 (hn i.1 i.2)
    have hS : Small.{v} S.surface := small_of_surjective
      (f := fun p : Σ i : {i : Fin X.1 // Fam.Hom.index F i = some j}, (X.2 i).surface =>
        MarkedPointSurface.forget.map (inc p.1) p.2) fun x => by
          obtain ⟨i, y, hy⟩ := Set.mem_iUnion.1 (hc.symm ▸ Set.mem_univ x)
          exact ⟨⟨i, y⟩, hy⟩
    exact hj (Surface.small_of_hom f.1)
  · obtain ⟨M, hM⟩ := Surface.exists_not_small.{v}
    obtain ⟨N, hN, h'⟩ := exists_of_isLeftKanExtendedAt _ _ (MarkedPointSurface.unmarked M)
      (h.2.2.2 _ inferInstance) hM
    exact h' (small_of_isDiskUnion hN)

end TruthValues

end

end FactorizationHomology.MarkedPointSurfaceSanity
