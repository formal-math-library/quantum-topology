import Canon.DerivedGeometry.ClassicalPoints
import Canon.DerivedGeometry.SchemeStack.ElementsFibration
import Canon.Lemmas.DerivedGeometry.MappingPrestack.SliceElements
import Canon.Lemmas.DerivedGeometry.ReducedPoints.ReducedCocone
import Canon.Lemmas.InfinityCat.ElementsIdentification
import Canon.Lemmas.InfinityCat.NerveLift
import Canon.Lemmas.InfinityCat.UniqueLiftsLeftFibration

/-!
# Tests of the left fibration of a functor to sets

The left fibration of a functor to sets has the elements of its values as points and the maps of
the functor as edges. Maps over the base are the natural transformations, and the left fibrations
that arise are those with exactly one lift of every simplex from a given first vertex. For a functor
on algebras it is the prestack of its elements.
-/

namespace DerivedGeometry.ElementsFibrationSanity

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat ClassicalPrestack

variable {C : Type (u + 1)} [Category.{u} C] {F G : C ⥤ Type u}

/-- It is a left fibration. -/
theorem leftFibrations_elementsFibration (F : C ⥤ Type u) :
    leftFibrations (elementsFibration.{u + 1} F).hom :=
  leftFibrations_nerveMap_π_small F

/-- **A simplex of the source has exactly one lift with a given first vertex.** -/
theorem existsUnique_lift (F : C ⥤ Type u) {n : ℕ} (t : (nerve C : SSet.{u + 1}) _⦋n⦌)
    (x : (elementsFibration.{u + 1} F).left _⦋0⦌)
    (h : (elementsFibration.{u + 1} F).hom.app _ x = vertexOf t 0) :
    ∃! y, (elementsFibration.{u + 1} F).hom.app _ y = t ∧ vertexOf y 0 = x :=
  ReducedPoints.isDiscreteLeftFibration_elements_small F n t x h

/-- The point over `c` of an element of `F c`. -/
abbrev point {c : C} (a : F.obj c) : (elementsFibration.{u + 1} F).left _⦋0⦌ :=
  nerveEquiv.symm (Functor.elementsMk F c a)

/-- Different elements are different points. -/
theorem point_injective (c : C) : Function.Injective (point (F := F) (c := c)) := fun _ _ h =>
  eq_of_heq (Sigma.mk.inj ((nerveEquiv (C := F.Elements)).symm.injective h)).2

/-- **The points over an object are the elements of the value there.** -/
theorem existsUnique_point (c : C) (x : (elementsFibration.{u + 1} F).left _⦋0⦌)
    (hx : (elementsFibration.{u + 1} F).hom.app _ x = nerveEquiv.symm c) :
    ∃! a : F.obj c, point a = x := by
  obtain ⟨⟨d, b⟩, rfl⟩ := (nerveEquiv (C := F.Elements)).symm.surjective x
  obtain rfl : d = c := nerveEquiv.symm.injective hx
  exact ⟨b, rfl, fun a h => point_injective d h⟩

/-- **The points over an object correspond to the elements of the value there.** -/
theorem nonempty_points_equiv (F : C ⥤ Type u) (c : C) :
    Nonempty ({x : (elementsFibration.{u + 1} F).left _⦋0⦌ //
      (elementsFibration.{u + 1} F).hom.app _ x = nerveEquiv.symm c} ≃ F.obj c) :=
  ⟨(Equiv.ofBijective (fun a => ⟨point a, rfl⟩) ⟨fun _ _ h =>
    point_injective c (congrArg Subtype.val h), fun x =>
      (existsUnique_point c x.1 x.2).exists.imp fun _ h => Subtype.ext h⟩).symm⟩

/-- **The edges over a map `f` go from an element to its image under `F f`.** -/
theorem exists_edge_iff {c d : C} (f : c ⟶ d) (a : F.obj c) (b : F.obj d) :
    (∃ e : SSet.Edge (point a) (point b),
      nerve.homEquiv (e.map (elementsFibration.{u + 1} F).hom) = f) ↔ F.map f a = b := by
  constructor
  · rintro ⟨e, rfl⟩
    obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective e
    exact (congrArg (fun m => F.map m a)
      (nerve.homEquiv_edgeMk_map_nerveMap g (CategoryOfElements.π F))).trans g.2
  · exact fun h => ⟨nerve.edgeMk (CategoryOfElements.homMk _ _ f h),
      nerve.homEquiv_edgeMk_map_nerveMap _ (CategoryOfElements.π F)⟩

/-- **Maps over the base are natural transformations.** -/
theorem existsUnique_natTrans (m : elementsFibration.{u + 1} F ⟶ elementsFibration.{u + 1} G) :
    ∃! α : F ⟶ G, ∀ (c : C) (a : F.obj c), m.left.app _ (point a) = point (α.app c a) := by
  obtain ⟨α, hα⟩ := exists_natTrans_nerveMap_elements m.left (Over.w m)
  have h (c : C) (a : F.obj c) : m.left.app _ (point a) = point (α.app c a) :=
    hα ▸ nerveEquiv.injective rfl
  exact ⟨α, h, fun β hβ => by
    ext c a
    exact point_injective c ((hβ c a).symm.trans (h c a))⟩

/-- **For a monoid that acts on a set, the edges from `a` to `b` are the elements taking `a` to
`b`.** -/
theorem nonempty_edge_equiv_smul (M X : Type) [Monoid M] [MulAction M X] (a b : X) :
    Nonempty (SSet.Edge (X := (elementsFibration.{0} (actionAsFunctor M X)).left)
      (nerveEquiv.symm (Functor.elementsMk _ (SingleObj.star M) a))
      (nerveEquiv.symm (Functor.elementsMk _ (SingleObj.star M) b)) ≃ {m : M // m • a = b}) :=
  ⟨nerve.homEquiv (C := (actionAsFunctor M X).Elements)⟩

section Lifts

variable {X : SSet.{u + 1}} {q : X ⟶ nerve C}

/-- The points over an object. -/
abbrev PointsOver (q : X ⟶ nerve C) (c : C) : Type (u + 1) :=
  {x : X _⦋0⦌ // q.app _ x = nerveEquiv.symm c}

/-- If simplices lift uniquely from the first vertex, the points over the objects form a functor. -/
theorem exists_functor_of_existsUnique_lift (hq : IsDiscreteLeftFibration q)
    [∀ c : C, Small.{u} (PointsOver q c)] :
    ∃ (F : C ⥤ Type u) (e : ∀ c, F.obj c ≃ PointsOver q c), ∀ {c d : C} (f : c ⟶ d) (a : F.obj c)
      (y : X _⦋1⦌), q.app _ y = ComposableArrows.mk₁ f → vertexOf y 0 = (e _ a).1 →
        vertexOf y 1 = (e _ (F.map f a)).1 := by
  have key : ∀ (c d : C) (f : c ⟶ d) (x : PointsOver q c), ∃ z : PointsOver q d, ∀ y : X _⦋1⦌,
      q.app _ y = ComposableArrows.mk₁ f → vertexOf y 0 = x.1 → vertexOf y 1 = z.1 := by
    intro c d f x
    obtain ⟨y, ⟨hy, hy0⟩, h⟩ := hq 1 (ComposableArrows.mk₁ f) x.1
      (x.2.trans (ComposableArrows.ext₀ rfl))
    refine ⟨⟨vertexOf y 1, ?_⟩, fun y' h1 h2 => by rw [h y' ⟨h1, h2⟩]⟩
    rw [← vertexOf_app, hy]
    exact ComposableArrows.ext₀ rfl
  choose push hpush using key
  have hid (c : C) (x : PointsOver q c) : push c c (𝟙 c) x = x := by
    have hv (i : Fin 2) : vertexOf (X.σ 0 x.1) i = x.1 :=
      (vertexOf_map _ _ _).trans ((congrArg (vertexOf x.1)
        (Subsingleton.elim (α := Fin 1) _ _)).trans (vertexOf_zero_self _))
    refine Subtype.ext ((hpush c c (𝟙 c) x (X.σ 0 x.1) ?_ (hv 0)).symm.trans (hv 1))
    exact (σ_naturality_apply q 0 x.1).trans ((congrArg _ x.2).trans (nerve.σ₀_mk₀_eq c))
  have hcomp (c d b : C) (f : c ⟶ d) (g : d ⟶ b) (x : PointsOver q c) :
      push c b (f ≫ g) x = push d b g (push c d f x) := by
    obtain ⟨z, ⟨hz, hz0⟩, -⟩ := hq 2 (ComposableArrows.mk₂ f g) x.1
      (x.2.trans (ComposableArrows.ext₀ rfl))
    have h1 : vertexOf z 1 = (push c d f x).1 := by
      refine (vertexOf_δ 2 z 1).symm.trans
        (hpush c d f x (X.δ 2 z) ?_ ((vertexOf_δ 2 z 0).trans hz0))
      exact (δ_naturality_apply q 2 z).trans ((congrArg _ hz).trans (nerve.δ₂_mk₂_eq f g))
    refine Subtype.ext ((hpush c b (f ≫ g) x (X.δ 1 z) ?_ ((vertexOf_δ 1 z 0).trans hz0)).symm.trans
      (((vertexOf_δ 1 z 1).trans (vertexOf_δ 0 z 1).symm).trans
        (hpush d b g _ (X.δ 0 z) ?_ ((vertexOf_δ 0 z 0).trans h1))))
    · exact (δ_naturality_apply q 1 z).trans ((congrArg _ hz).trans (nerve.δ₁_mk₂_eq f g))
    · exact (δ_naturality_apply q 0 z).trans ((congrArg _ hz).trans (nerve.δ₀_mk₂_eq f g))
  refine ⟨{ obj := fun c => Shrink.{u} (PointsOver q c)
            map := fun {c d} f => ↾fun a => equivShrink _ (push c d f ((equivShrink _).symm a))
            map_id := ?_, map_comp := ?_ }, fun c => (equivShrink _).symm, ?_⟩
  · intro c; ext a; simp [hid]
  · intro c d b f g; ext a; simp [hcomp]
  · intro c d f a y hy h0
    simpa using hpush c d f _ y hy h0

/-- **Every map with unique lifts from the first vertex and small fibres arises.** -/
theorem exists_iso_elementsFibration (hq : IsDiscreteLeftFibration q)
    [∀ c : C, Small.{u} (PointsOver q c)] :
    ∃ F : C ⥤ Type u, Nonempty (elementsFibration.{u + 1} F ≅ Over.mk q) := by
  obtain ⟨F, e, he⟩ := exists_functor_of_existsUnique_lift hq
  have hv {n : SimplexCategoryᵒᵖ} (y : X.obj n) (s : (nerve F.Elements : SSet.{u + 1}).obj n)
      (h : q.app _ y = (nerveMap (CategoryOfElements.π F)).app _ s)
      (h0 : vertexOf y 0 = (e _ (s.obj 0).2).1) (i : Fin (n.unop.len + 1)) :
      vertexOf y i = (e _ (s.obj i).2).1 := by
    let f := s.map (homOfLE (Fin.zero_le i))
    let y' : X _⦋1⦌ :=
      X.map (SimplexCategory.mkOfLe (n := n.unop.len) 0 i (Fin.zero_le i)).op y
    have h1 (j : Fin 2) : vertexOf y' j = vertexOf y (![0, i] j) :=
      (vertexOf_map _ _ _).trans (by congr 1; fin_cases j <;> rfl)
    refine (h1 1).symm.trans ((he f.1 (s.obj 0).2 y' ?_ ((h1 0).trans h0)).trans ?_)
    · refine (NatTrans.naturality_apply q _ y).trans ((congrArg _ h).trans ?_)
      exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    · rw [f.2]
  have lift (n : SimplexCategoryᵒᵖ) (s : (nerve F.Elements : SSet.{u + 1}).obj n) :
      ∃ y : X.obj n, q.app _ y = (nerveMap (CategoryOfElements.π F)).app _ s ∧
        vertexOf y 0 = (e _ (s.obj 0).2).1 :=
    (hq n.unop.len ((nerveMap (CategoryOfElements.π F)).app _ s) (e _ (s.obj 0).2).1
      ((e _ (s.obj 0).2).2.trans (ComposableArrows.ext₀ rfl))).exists
  choose L hL hL0 using lift
  let h : (nerve F.Elements : SSet.{u + 1}) ⟶ X :=
    { app := fun n => ↾L n
      naturality := fun n m φ => by
        ext s
        refine hq.eq_of_app_eq (n := m.unop.len) ((hL m _).trans
          ((NatTrans.naturality_apply q φ _).trans ((congrArg _ (hL n s)).trans
            (NatTrans.naturality_apply (nerveMap (CategoryOfElements.π F)) φ s).symm)).symm) ?_
        exact (hL0 m _).trans (((vertexOf_map φ _ _).trans (hv _ s (hL n s) (hL0 n s) _)).symm) }
  have h0 (s : (nerve F.Elements : SSet.{u + 1}) _⦋0⦌) : h.app _ s = (e _ (s.obj 0).2).1 :=
    (vertexOf_zero_self _).symm.trans (hL0 _ s)
  have hi : IsIso h := (ReducedPoints.isDiscreteLeftFibration_elements_small F).isIso_of_bijective
    hq h (by ext n s; exact hL n s) (by
      refine ⟨fun s t hst => ?_, fun x => ?_⟩
      · obtain ⟨⟨c, a⟩, rfl⟩ := (nerveEquiv (C := F.Elements)).symm.surjective s
        obtain ⟨⟨d, b⟩, rfl⟩ := (nerveEquiv (C := F.Elements)).symm.surjective t
        have hst' : (e c a).1 = (e d b).1 := (h0 _).symm.trans (hst.trans (h0 _))
        obtain rfl : c = d := nerveEquiv.symm.injective ((e c a).2.symm.trans
          ((congrArg _ hst').trans (e d b).2))
        rw [(e c).injective (Subtype.ext hst')]
      · refine ⟨nerveEquiv.symm (F.elementsMk (nerveEquiv (q.app _ x)) ((e _).symm
          ⟨x, (nerveEquiv.symm_apply_apply _).symm⟩)), (h0 _).trans ?_⟩
        exact congrArg Subtype.val ((e _).apply_symm_apply _))
  exact ⟨F, ⟨Over.isoMk (@asIso _ _ _ _ h hi) (by ext n s; exact hL n s)⟩⟩

end Lifts

section SmallCategories

variable {D : Type u} [SmallCategory D] (H : D ⥤ Type u)

/-- **Small categories.** A simplex has exactly one lift with a given first vertex. -/
theorem existsUnique_lift_of_small {n : ℕ} (t : (nerve D) _⦋n⦌)
    (x : (elementsFibration.{u} H).left _⦋0⦌)
    (h : (elementsFibration.{u} H).hom.app _ x = vertexOf t 0) :
    ∃! y, (elementsFibration.{u} H).hom.app _ y = t ∧ vertexOf y 0 = x :=
  isDiscreteLeftFibration_nerveMap_π H n t x h

/-- **Small categories.** The category of elements is cofibred over the source: a left fibration. -/
theorem leftFibrations_of_small : leftFibrations (elementsFibration.{u} H).hom :=
  IsDiscreteLeftFibration.leftFibrations fun _ t x h => existsUnique_lift_of_small H t x h

/-- **Small categories.** The value of a functor is recovered as the fibre. -/
theorem nonempty_fibre_equiv_of_small (d : D) :
    Nonempty ({x : (elementsFibration.{u} H).left _⦋0⦌ //
      (elementsFibration.{u} H).hom.app _ x = nerveEquiv.symm d} ≃ H.obj d) := by
  refine ⟨(Equiv.ofBijective (fun a => ⟨nerveEquiv.symm (H.elementsMk d a), rfl⟩)
    ⟨fun a b h => ?_, fun ⟨x, hx⟩ => ?_⟩).symm⟩
  · exact eq_of_heq (Sigma.mk.inj ((nerveEquiv (C := H.Elements)).symm.injective
      (congrArg Subtype.val h))).2
  · obtain ⟨⟨c, a⟩, rfl⟩ := (nerveEquiv (C := H.Elements)).symm.surjective x
    obtain rfl : c = d := nerveEquiv.symm.injective hx
    exact ⟨a, rfl⟩

end SmallCategories

section Algebras

variable {k : Type u} [CommRing k] {F G : CommAlgCat.{u} k ⥤ Type u}

/-- **For a functor on algebras it is the prestack of its elements.** -/
theorem elementsFibration_eq (F : CommAlgCat.{u} k ⥤ Type u) :
    elementsFibration.{u + 1} F = Over.mk (ofFunctor F).pointsProjection :=
  rfl

/-- Placed over animated algebras it is the simplicial set of points of the prestack of `F`. -/
theorem map_elementsFibration (F : CommAlgCat.{u} k ⥤ Type u) :
    (Over.map (animatedAlgebras.ofAlgebraFunctor k)).obj (elementsFibration.{u + 1} F) =
      (ofFunctor F).animatedPoints :=
  rfl

/-- **The edges over a map `f` of algebras go from an element to its image under `F f`.** -/
theorem exists_edge_over_iff {c d : CommAlgCat.{u} k} (f : c ⟶ d) (a : F.obj c) (b : F.obj d) :
    (∃ e : SSet.Edge (X := ((elementsFibrationFunctor k).obj F).left) (point a) (point b),
      ((elementsFibrationFunctor k).obj F).hom.app _ e.edge = ComposableArrows.mk₁ f) ↔
      F.map f a = b := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective e
    have h : g.1 = f := Arrow.mk_injective _ _ (congrArg ComposableArrows.arrowEquiv he)
    exact h ▸ g.2
  · exact fun h => ⟨nerve.edgeMk (CategoryOfElements.homMk _ _ f h),
      ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm⟩

/-- A natural map acts on the points by its values. -/
theorem map_point (α : F ⟶ G) {c : CommAlgCat.{u} k} (a : F.obj c) :
    ((elementsFibrationFunctor k).map α).left.app _ (point a) = point (α.app c a) :=
  nerveEquiv.injective rfl

/-- **Maps over the base are natural transformations**: the functor is full. -/
theorem full_elementsFibration : (elementsFibrationFunctor k).Full :=
  ⟨fun m => by
    obtain ⟨τ, hτ⟩ := exists_natTrans_nerveMap_elements m.left (Over.w m)
    exact ⟨τ, Over.OverMorphism.ext hτ.symm⟩⟩

/-- **A natural transformation is determined by its map of fibrations**: the functor is
faithful. -/
theorem faithful_elementsFibration : (elementsFibrationFunctor k).Faithful :=
  ⟨fun {F G α β} h => by
    ext c a
    exact point_injective c ((map_point α a).symm.trans
      ((congrArg (fun m => m.left.app (op ⦋0⦌) (point a)) h).trans (map_point β a)))⟩

end Algebras

end DerivedGeometry.ElementsFibrationSanity
