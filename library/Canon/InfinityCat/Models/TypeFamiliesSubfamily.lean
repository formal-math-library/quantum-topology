/-
Families of subsets of a type along a functor to pointed finite sets.
-/
import Canon.Lemmas.InfinityCat.TypeFamiliesConstant
import Canon.InfinityCat.Models.TypeFamiliesTotalColimit

/-!
# Families of subsets in the types with disjoint union

In a pullback of the symmetric monoidal infinity-category of finite families of types along
the nerve of a functor to pointed finite sets, a family of subsets of a type `S`, one for each
point of each value of a functor `Φ` and increasing along the maps of points, gives a map from
the nerve of the source of `Φ`: an object goes to the family of these subsets, and a morphism
to the inclusions.  Unlike a constant family it has different members.  This file describes
its coCartesian edges and pushes it forward along a cocone of the base whose vertex has one
point: the result is the diagram of the disjoint unions of the subsets, with a cocone to the
subset at the vertex, which is a colimit cocone as soon as every point of that subset comes
from the diagram and two points of the diagram with the same image are joined by a chain of
morphisms of the diagram.

## Main definitions and results

* `InfinityCat.TypeFam.subFam`, `InfinityCat.TypeFam.subMap`: the family of subsets, as a
  functor and as a map into a pullback.
* `InfinityCat.TypeFam.isCoCartesianEdge_subMap`: coCartesian edges of the map of a family of
  subsets.
* `InfinityCat.TypeFam.exists_prism_subFam`: the pushforward of the map of a family of subsets
  along a cocone and its colimit.
-/

open CategoryTheory SSet Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

namespace TypeFam

section Sub

variable {B : Type 1} [Category.{0} B] (Φ : B ⥤ FinPtd.{1}) {S : Type}
  (Q : ∀ b, Fin (Φ.obj b).card → Set S)
  (hQ : ∀ {b b' : B} (f : b ⟶ b') (i : Fin (Φ.obj b).card) (i' : Fin (Φ.obj b').card),
    Φ.map f i = some i' → Q b i ⊆ Q b' i')

/-- The partial map between the disjoint unions of two families of subsets of `S` along a
morphism `f`: a point of the subset of index `i` goes to itself in the subset of index
`Φ f i`, and nowhere if `Φ f i` is the base point. -/
def subFun {b b' : B} (f : b ⟶ b') (x : Σ i : Fin (Φ.obj b).card, ↥(Q b i)) :
    Option (Σ i' : Fin (Φ.obj b').card, ↥(Q b' i')) :=
  (Φ.map f x.1).pmap (fun i' h => ⟨i', ⟨x.2.1, hQ f x.1 i' h x.2.2⟩⟩) fun _ h => h

variable {Φ Q}

/-- The partial map along `f` sends `x` to `y` exactly when `Φ f` sends the index of `x` to
the index of `y` and the two are the same point of `S`. -/
theorem subFun_eq_some_iff {b b' : B} (f : b ⟶ b') (x : Σ i : Fin (Φ.obj b).card, ↥(Q b i))
    (y : Σ i' : Fin (Φ.obj b').card, ↥(Q b' i')) :
    subFun Φ Q hQ f x = some y ↔ Φ.map f x.1 = some y.1 ∧ (y.2 : S) = x.2 := by
  unfold subFun
  rw [Option.pmap_eq_some_iff]
  constructor
  · rintro ⟨i', h, -, rfl⟩
    exact ⟨h, rfl⟩
  · rintro ⟨h, hs⟩
    obtain ⟨i', s, hs'⟩ := y
    obtain rfl : s = x.2.1 := hs
    exact ⟨i', h, h, rfl⟩

/-- The partial map along `f` lies over `Φ f`. -/
theorem subFun_map_fst {b b' : B} (f : b ⟶ b') (x : Σ i : Fin (Φ.obj b).card, ↥(Q b i)) :
    (subFun Φ Q hQ f x).map Sigma.fst = Φ.map f x.1 := by
  unfold subFun
  rw [Option.map_pmap]
  exact Option.pmap_eq_map _ _ _ _ |>.trans Option.map_id'

/-- Two points of the disjoint union of a family of subsets of `S` with the same index and
the same underlying point of `S` are equal. -/
theorem sigma_subtype_ext {b : B} {y y' : Σ i : Fin (Φ.obj b).card, ↥(Q b i)}
    (h₁ : y.1 = y'.1) (h₂ : (y.2 : S) = y'.2) : y = y' := by
  obtain ⟨i, s, hs⟩ := y
  obtain ⟨i', s', hs'⟩ := y'
  obtain rfl : i = i' := h₁
  obtain rfl : s = s' := h₂
  rfl

variable (Φ Q)

/-- The family of subsets of `S` along a functor `Φ` to pointed finite sets given by subsets
`Q b i`, for the points `i` of the values `Φ b`, that increase along the maps of points: an
object `b` goes to the family of the `Q b i`, and a morphism `f` to the partial map that sends
the subset of index `i` into the subset of index `Φ f i` by the inclusion. -/
def subFam : B ⥤ TypeFam where
  obj b := ⟨(Φ.obj b).card, fun i => ↥(Q b i)⟩
  map f := ⟨(Φ.map f, subFun Φ Q hQ f), subFun_map_fst hQ f⟩
  map_id b := hom_ext (Φ.map_id b) (funext fun x =>
    (subFun_eq_some_iff hQ (𝟙 b) x x).2 ⟨congrFun (Φ.map_id b) x.1, rfl⟩)
  map_comp {b b' b''} f g := hom_ext (Φ.map_comp f g) (funext fun x => by
    refine Option.ext fun z => ?_
    change subFun Φ Q hQ (f ≫ g) x = some z ↔
      (subFun Φ Q hQ f x).bind (subFun Φ Q hQ g) = some z
    rw [Option.bind_eq_some_iff, subFun_eq_some_iff, Φ.map_comp]
    change (Φ.map f x.1).bind (Φ.map g) = some z.1 ∧ _ ↔ _
    rw [Option.bind_eq_some_iff]
    constructor
    · rintro ⟨⟨i', h1, h2⟩, hs⟩
      exact ⟨⟨i', ⟨x.2.1, hQ f x.1 i' h1 x.2.2⟩⟩, (subFun_eq_some_iff hQ f x _).2 ⟨h1, rfl⟩,
        (subFun_eq_some_iff hQ g _ z).2 ⟨h2, hs⟩⟩
    · rintro ⟨y, h1, h2⟩
      obtain ⟨h1, hs1⟩ := (subFun_eq_some_iff hQ f x y).1 h1
      obtain ⟨h2, hs2⟩ := (subFun_eq_some_iff hQ g y z).1 h2
      exact ⟨⟨y.1, h1, h2⟩, hs2.trans hs1⟩)

variable {Φ Q}

/-- The partial map of the family of subsets at a morphism `f` sends `x` to `y` exactly when
`Φ f` sends the index of `x` to the index of `y` and the two are the same point of `S`. -/
theorem subFam_map_eq_some_iff {b b' : B} (f : b ⟶ b')
    (x : Σ i : Fin (Φ.obj b).card, ↥(Q b i)) (y : Σ i' : Fin (Φ.obj b').card, ↥(Q b' i')) :
    ((subFam Φ Q hQ).map f).1.2 x = some y ↔ Φ.map f x.1 = some y.1 ∧ (y.2 : S) = x.2 :=
  subFun_eq_some_iff hQ f x y

end Sub

section Lift

variable {B₀ : Type 1} [Category.{0} B₀] {Φ₀ : B₀ ⥤ FinPtd.{1}} {C : SSet.{1}}
  {t : C ⟶ nerve TypeFam} {p : C ⟶ nerve B₀} (sq : IsPullback t p proj (nerveMap Φ₀))
  {B : Type 1} [Category.{0} B] (U : B ⥤ B₀) {S : Type}
  (Q : ∀ b, Fin ((U ⋙ Φ₀).obj b).card → Set S)
  (hQ : ∀ {b b' : B} (f : b ⟶ b') (i : Fin ((U ⋙ Φ₀).obj b).card)
    (i' : Fin ((U ⋙ Φ₀).obj b').card), (U ⋙ Φ₀).map f i = some i' → Q b i ⊆ Q b' i')

/-- The map of a family of subsets of `S` into a pullback of the finite families of types
along the nerve of `Φ₀`, over the nerve of a functor `U`: it sends an object `b` to the family
of the subsets `Q b i`, for the points `i` of `Φ₀ (U b)`. -/
noncomputable def subMap : nerve B ⟶ C :=
  sq.lift (nerveMap (subFam (U ⋙ Φ₀) Q hQ)) (nerveMap U) rfl

/-- The map of a family of subsets, followed by the projection to the finite families of
types, is the nerve of the family. -/
theorem subMap_fst : subMap sq U Q hQ ≫ t = nerveMap (subFam (U ⋙ Φ₀) Q hQ) :=
  sq.lift_fst _ _ _

/-- The map of a family of subsets lies over the nerve of `U`. -/
theorem subMap_snd : subMap sq U Q hQ ≫ p = nerveMap U :=
  sq.lift_snd _ _ _

/-- The map of a family of subsets sends the vertex of an object `b` to the family of the
subsets at `b`. -/
theorem subMap_app_symm (b : B) :
    t.app (op ⦋0⦌) ((subMap sq U Q hQ).app (op ⦋0⦌) (nerveEquiv.symm b)) =
      nerveEquiv.symm ((subFam (U ⋙ Φ₀) Q hQ).obj b) :=
  (congrArg (fun φ : nerve B ⟶ nerve TypeFam => φ.app (op ⦋0⦌) (nerveEquiv.symm b))
    (subMap_fst sq U Q hQ)).trans (nerveMap_app_mk₀ (subFam (U ⋙ Φ₀) Q hQ) b)

/-- The map of a family of subsets sends the edge of a morphism `f` to a coCartesian edge as
soon as every point of the target of `Φ₀ (U f)` is the image of exactly one point, and the
subsets at the two points are equal. -/
theorem isCoCartesianEdge_subMap {b b' : B} (f : b ⟶ b')
    (hf : ∀ i' : Fin ((U ⋙ Φ₀).obj b').card, ∃! i, (U ⋙ Φ₀).map f i = some i')
    (hf' : ∀ (i : Fin ((U ⋙ Φ₀).obj b).card) (i' : Fin ((U ⋙ Φ₀).obj b').card),
      (U ⋙ Φ₀).map f i = some i' → Q b' i' ⊆ Q b i) :
    IsCoCartesianEdge p ((subMap sq U Q hQ).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := by
  apply IsCoCartesianEdge.of_isPullback sq
  have h1 : t.app _ ((subMap sq U Q hQ).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      ComposableArrows.mk₁ ((subFam (U ⋙ Φ₀) Q hQ).map f) :=
    (congrArg (fun φ : nerve B ⟶ nerve TypeFam => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f))
      (subMap_fst sq U Q hQ)).trans (nerveMap_app_mk₁ (subFam (U ⋙ Φ₀) Q hQ) f)
  rw [h1]
  refine isCoCartesianEdge_of_bijective _ fun y => ?_
  obtain ⟨i, hi, hi'⟩ := hf y.1
  refine ⟨⟨i, ⟨y.2.1, hf' i y.1 hi y.2.2⟩⟩, (subFam_map_eq_some_iff hQ f _ y).2 ⟨hi, rfl⟩, ?_⟩
  rintro ⟨i₂, s₂⟩ h
  obtain ⟨h2, h3⟩ := (subFam_map_eq_some_iff hQ f _ y).1 h
  obtain rfl : i₂ = i := hi' i₂ h2
  exact congrArg (Sigma.mk i₂) (Subtype.ext h3.symm)

end Lift

section Prism

variable {B : Type 1} [Category.{0} B] {Φ : B ⥤ FinPtd.{1}} {S : Type}
  (Q : ∀ b, Fin (Φ.obj b).card → Set S)
  (hQ : ∀ {b b' : B} (f : b ⟶ b') (i : Fin (Φ.obj b).card) (i' : Fin (Φ.obj b').card),
    Φ.map f i = some i' → Q b i ⊆ Q b' i')
  {J : Type 1} [Category.{0} J] {F : J ⥤ B} (c : Cocone F)
  (htot : ∀ j x, (Φ.map (c.ι.app j) x).isSome)

/-- The diagram of tuples of types whose members at `j` are all the disjoint union of the
family of subsets at `F j`. -/
def totFam : J ⥤ (Fin (Φ.obj c.pt).card → Type) where
  obj j := fun _ => Σ x : Fin (Φ.obj (F.obj j)).card, ↥(Q (F.obj j) x)
  map f := fun _ => ↾fun y => ⟨(points c htot).map f y.1,
    ⟨y.2.1, hQ (F.map f) y.1 _ (map_eq_some_points c htot f y.1) y.2.2⟩⟩
  map_id j := by
    funext i
    refine ConcreteCategory.hom_ext _ _ fun y => sigma_subtype_ext ?_ ?_
    · change (points c htot).map (𝟙 j) y.1 = y.1
      rw [(points c htot).map_id]
      rfl
    · rfl
  map_comp f g := by
    funext i
    refine ConcreteCategory.hom_ext _ _ fun y => sigma_subtype_ext ?_ ?_
    · change (points c htot).map (f ≫ g) y.1 =
        (points c htot).map g ((points c htot).map f y.1)
      rw [(points c htot).map_comp]
      rfl
    · rfl

/-- The partial map of the family of subsets at a morphism of the diagram is given by the
diagram of the disjoint unions. -/
theorem subFam_map_eq_some_totFam {j j' : J} (f : j ⟶ j') (i : Fin (Φ.obj c.pt).card)
    (y : Σ x : Fin (Φ.obj (F.obj j)).card, ↥(Q (F.obj j) x)) :
    ((subFam Φ Q hQ).map (F.map f)).1.2 y = some ((totFam Q hQ c htot).map f i y) :=
  (subFam_map_eq_some_iff hQ (F.map f) y _).2 ⟨map_eq_some_points c htot f y.1, rfl⟩

variable (h₁ : (Φ.obj c.pt).card = 1)

include htot h₁ in
/-- If `Φ` sends the vertex of a cocone to `⟨1⟩` and its legs to maps that keep all points,
it sends every leg to the map with any given point as its only value. -/
theorem map_ι_eq_some (j : J) (x : Fin (Φ.obj (F.obj j)).card) (i : Fin (Φ.obj c.pt).card) :
    Φ.map (c.ι.app j) x = some i := by
  obtain ⟨i', hi'⟩ := Option.isSome_iff_exists.1 (htot j x)
  rw [hi']
  have h2 : (i' : ℕ) < (Φ.obj c.pt).card := i'.2
  have h3 := i.2
  exact congrArg some (Fin.ext (by omega))

/-- The cocone under the diagram of the disjoint unions of the families of subsets with vertex
the tuple of the subsets at the vertex of `c`: its legs are the inclusions. -/
def totCocone : Cocone (totFam Q hQ c htot) where
  pt := fun i => ↥(Q c.pt i)
  ι :=
    { app := fun j i => ↾fun y =>
        ⟨y.2.1, hQ (c.ι.app j) y.1 i (map_ι_eq_some c htot h₁ j y.1 i) y.2.2⟩
      naturality := fun j j' f => by
        funext i
        refine ConcreteCategory.hom_ext _ _ fun y => ?_
        rfl }

/-- The partial map of the family of subsets at a leg of the cocone is given by the legs of
the cocone of the disjoint unions. -/
theorem subFam_map_ι_eq_some (j : J) (i : Fin (Φ.obj c.pt).card)
    (y : Σ x : Fin (Φ.obj (F.obj j)).card, ↥(Q (F.obj j) x)) :
    ((subFam Φ Q hQ).map (c.ι.app j)).1.2 y =
      some ⟨i, (totCocone Q hQ c htot h₁).ι.app j i y⟩ :=
  (subFam_map_eq_some_iff hQ (c.ι.app j) y _).2 ⟨map_ι_eq_some c htot h₁ j y.1 i, rfl⟩

/-- The cocone of the disjoint unions of the families of subsets is a colimit cocone as soon
as every point of the subsets at the vertex is the image of a point of the diagram, and two
points of the diagram with the same image are joined by a chain of morphisms of the
diagram. -/
noncomputable def isColimitTotCocone
    (hsurj : ∀ z : ((subFam Φ Q hQ).obj c.pt).total,
      ∃ j y, ((subFam Φ Q hQ).map (c.ι.app j)).1.2 y = some z)
    (hconn : ∀ (j j' : J) (y : ((F ⋙ subFam Φ Q hQ).obj j).total)
      (y' : ((F ⋙ subFam Φ Q hQ).obj j').total) (z : ((subFam Φ Q hQ).obj c.pt).total),
      ((subFam Φ Q hQ).map (c.ι.app j)).1.2 y = some z →
        ((subFam Φ Q hQ).map (c.ι.app j')).1.2 y' = some z →
          Relation.EqvGen (TotalRel (F ⋙ subFam Φ Q hQ)) ⟨j, y⟩ ⟨j', y'⟩) :
    IsColimit (totCocone Q hQ c htot h₁) :=
  have key : ∀ (s : Cocone (totFam Q hQ c htot)) (i : Fin (Φ.obj c.pt).card)
      (q q' : Σ j, ((F ⋙ subFam Φ Q hQ).obj j).total),
      Relation.EqvGen (TotalRel (F ⋙ subFam Φ Q hQ)) q q' →
        s.ι.app q.1 i q.2 = s.ι.app q'.1 i q'.2 := by
    intro s i q q' h
    induction h with
    | rel q q' h =>
      obtain ⟨f, hf⟩ := h
      have h1 : (totFam Q hQ c htot).map f i q.2 = q'.2 :=
        Option.some_injective _ ((subFam_map_eq_some_totFam Q hQ c htot f i q.2).symm.trans hf)
      have h2 : ((totFam Q hQ c htot).map f i ≫ s.ι.app q'.1 i :
          (totFam Q hQ c htot).obj q.1 i ⟶ s.pt i) = s.ι.app q.1 i :=
        (congrFun (s.ι.naturality f) i).trans (congrFun (Category.comp_id (s.ι.app q.1)) i)
      have h3 := ConcreteCategory.congr_hom h2 q.2
      change s.ι.app q'.1 i ((totFam Q hQ c htot).map f i q.2) = s.ι.app q.1 i q.2 at h3
      rw [← h3, h1]
    | refl q => rfl
    | symm q q' _ ih => exact ih.symm
    | trans q q' q'' _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  { desc := fun s i => ↾fun w =>
      s.ι.app (hsurj ⟨i, w⟩).choose i (hsurj ⟨i, w⟩).choose_spec.choose
    fac := fun s j => by
      funext i
      refine ConcreteCategory.hom_ext _ _ fun y => ?_
      exact key s i ⟨_, (hsurj ⟨i, (totCocone Q hQ c htot h₁).ι.app j i y⟩).choose_spec.choose⟩
        ⟨j, y⟩ (hconn _ _ _ _ _
          (hsurj ⟨i, (totCocone Q hQ c htot h₁).ι.app j i y⟩).choose_spec.choose_spec
          (subFam_map_ι_eq_some Q hQ c htot h₁ j i y))
    uniq := fun s m hm => by
      funext i
      refine ConcreteCategory.hom_ext _ _ fun w => ?_
      have h2 : ((totCocone Q hQ c htot h₁).ι.app (hsurj ⟨i, w⟩).choose i ≫ m i :
          (totFam Q hQ c htot).obj (hsurj ⟨i, w⟩).choose i ⟶ s.pt i) =
          s.ι.app (hsurj ⟨i, w⟩).choose i := congrFun (hm (hsurj ⟨i, w⟩).choose) i
      have h3 := ConcreteCategory.congr_hom h2 (hsurj ⟨i, w⟩).choose_spec.choose
      have h4 : (totCocone Q hQ c htot h₁).ι.app (hsurj ⟨i, w⟩).choose i
          (hsurj ⟨i, w⟩).choose_spec.choose = w := by
        have h5 := (subFam_map_ι_eq_some Q hQ c htot h₁ _ i
          (hsurj ⟨i, w⟩).choose_spec.choose).symm.trans
            (hsurj ⟨i, w⟩).choose_spec.choose_spec
        exact eq_of_heq (Sigma.mk.inj (Option.some.inj h5)).2
      exact (congrArg (fun u => m i u) h4).symm.trans h3 }

/-- The morphism from the family of subsets at `F j` to the family of its disjoint unions,
over the image under `Φ` of the leg of the cocone at `j`: a point goes to itself. -/
def toTotHom (j : J) :
    (F ⋙ subFam Φ Q hQ).obj j ⟶ (totFam Q hQ c htot ⋙ fam (Φ.obj c.pt).card).obj j :=
  ⟨(Φ.map (c.ι.app j), fun y => (Φ.map (c.ι.app j) y.1).map fun i => ⟨i, y⟩),
    fun y => by
      change ((Φ.map (c.ι.app j) y.1).map _).map Sigma.fst = Φ.map (c.ι.app j) y.1
      cases Φ.map (c.ι.app j) y.1 <;> rfl⟩

/-- The morphisms from the families of subsets to the families of their disjoint unions form a
natural transformation. -/
def toTot : F ⋙ subFam Φ Q hQ ⟶ totFam Q hQ c htot ⋙ fam (Φ.obj c.pt).card where
  app j := toTotHom Q hQ c htot j
  naturality j j' f := by
    have hw : ∀ x, Φ.map (c.ι.app j) x = Φ.map (c.ι.app j') ((points c htot).map f x) := by
      intro x
      rw [← c.w f, Φ.map_comp]
      change (Φ.map (F.map f) x).bind (Φ.map (c.ι.app j')) = _
      rw [map_eq_some_points c htot f x]
      rfl
    refine hom_ext (funext fun x => ?_) (funext fun y => ?_)
    · change (Φ.map (F.map f) x).bind (Φ.map (c.ι.app j')) = (Φ.map (c.ι.app j) x).bind some
      rw [map_eq_some_points c htot f x, hw x, Option.bind_fun_some]
      rfl
    · obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 (htot j y.1)
      change (((subFam Φ Q hQ).map (F.map f)).1.2 y).bind
          (fun y' => (Φ.map (c.ι.app j') y'.1).map fun i =>
            (⟨i, y'⟩ : Σ _ : Fin (Φ.obj c.pt).card,
              Σ x : Fin (Φ.obj (F.obj j')).card, ↥(Q (F.obj j') x))) =
        ((Φ.map (c.ι.app j) y.1).map fun i =>
            (⟨i, y⟩ : Σ _ : Fin (Φ.obj c.pt).card,
              Σ x : Fin (Φ.obj (F.obj j)).card, ↥(Q (F.obj j) x))).bind
          fun z => some ⟨z.1, (totFam Q hQ c htot).map f z.1 z.2⟩
      rw [subFam_map_eq_some_totFam Q hQ c htot f i y, hi]
      change (Φ.map (c.ι.app j') ((points c htot).map f y.1)).map _ = _
      rw [← hw y.1, hi]
      rfl

include h₁ in
/-- The partial map of the morphism from the family of subsets at `F j` to the family of its
disjoint unions is a bijection onto the disjoint union of the target, when `Φ` sends the
vertex of the cocone to `⟨1⟩`. -/
theorem existsUnique_toTotHom (j : J)
    (z : ((totFam Q hQ c htot ⋙ fam (Φ.obj c.pt).card).obj j).total) :
    ∃! y, (toTotHom Q hQ c htot j).1.2 y = some z := by
  obtain ⟨i, y₀⟩ := z
  refine ⟨y₀, ?_, fun y h => ?_⟩
  · change (Φ.map (c.ι.app j) y₀.1).map _ = _
    rw [map_ι_eq_some c htot h₁ j y₀.1 i]
    rfl
  · change (Φ.map (c.ι.app j) y.1).map (fun i =>
      (⟨i, y⟩ : Σ _ : Fin (Φ.obj c.pt).card,
        Σ x : Fin (Φ.obj (F.obj j)).card, ↥(Q (F.obj j) x))) = some ⟨i, y₀⟩ at h
    rw [map_ι_eq_some c htot h₁ j y.1 i] at h
    exact eq_of_heq (Sigma.mk.inj (Option.some.inj h)).2

/-- The prism of the morphisms to the families of disjoint unions and of the legs of their
cocone lies over the image under `Φ` of the prism of the legs of `c` and the identity. -/
theorem prismFunctor_toTot_comp_index :
    prismFunctor (toTot Q hQ c htot)
        ((fam (Φ.obj c.pt).card).mapCocone (totCocone Q hQ c htot h₁)).ι ⋙ index =
      prismFunctor c.ι (𝟙 ((Functor.const J).obj c.pt)) ⋙ Φ := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨i, j⟩
    fin_cases i <;> rfl
  · rintro ⟨i, j⟩ ⟨i', j'⟩ ⟨f, g⟩
    have hid : (some : Fin (Φ.obj c.pt).card → Option (Fin (Φ.obj c.pt).card)) =
        Φ.map (𝟙 c.pt ≫ 𝟙 c.pt) := by
      rw [Category.comp_id, Φ.map_id]
      rfl
    fin_cases i <;> fin_cases i'
    · refine heq_of_eq ?_
      change Φ.map (F.map g) = Φ.map (𝟙 (F.obj j) ≫ F.map g)
      rw [Category.id_comp]
    · refine heq_of_eq ?_
      change (fun i => (Φ.map (c.ι.app j) i).bind some) = Φ.map (c.ι.app j ≫ 𝟙 c.pt)
      exact (funext fun i => Option.bind_fun_some _).trans
        (congrArg (fun φ : F.obj j ⟶ c.pt => Φ.map φ) (Category.comp_id (c.ι.app j)).symm)
    · refine heq_of_eq ?_
      change (fun i => ((Φ.map (c.ι.app j) i).bind some).bind some) =
        Φ.map ((c.ι.app j ≫ 𝟙 c.pt) ≫ 𝟙 c.pt)
      exact (funext fun i => (Option.bind_fun_some _).trans (Option.bind_fun_some _)).trans
        (congrArg (fun φ : F.obj j ⟶ c.pt => Φ.map φ)
          ((Category.comp_id _).trans (Category.comp_id (c.ι.app j))).symm)
    · exact absurd (show (1 : Fin 3) ≤ 0 from leOfHom f) (by decide)
    · exact heq_of_eq hid
    · exact heq_of_eq hid
    · exact absurd (show (2 : Fin 3) ≤ 0 from leOfHom f) (by decide)
    · exact absurd (show (2 : Fin 3) ≤ 1 from leOfHom f) (by decide)
    · exact heq_of_eq hid

/-- The morphisms to the families of disjoint unions followed by the legs of their cocone are
the images of the legs of `c` under the family of subsets. -/
theorem toTot_comp_mapCocone_ι :
    toTot Q hQ c htot ≫ ((fam (Φ.obj c.pt).card).mapCocone (totCocone Q hQ c htot h₁)).ι =
      ((subFam Φ Q hQ).mapCocone c).ι := by
  ext j
  refine hom_ext (funext fun x => ?_) (funext fun y => ?_)
  · exact Option.bind_fun_some _
  · obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 (htot j y.1)
    change ((Φ.map (c.ι.app j) y.1).map fun i =>
        (⟨i, y⟩ : Σ _ : Fin (Φ.obj c.pt).card,
          Σ x : Fin (Φ.obj (F.obj j)).card, ↥(Q (F.obj j) x))).bind
      (fun z => some (⟨z.1, (totCocone Q hQ c htot h₁).ι.app j z.1 z.2⟩ :
        Σ i : Fin (Φ.obj c.pt).card, ↥(Q c.pt i))) =
      ((subFam Φ Q hQ).map (c.ι.app j)).1.2 y
    rw [subFam_map_ι_eq_some Q hQ c htot h₁ j i y, hi]
    rfl

end Prism

section Main

variable {B₀ : Type 1} [Category.{0} B₀] {Φ₀ : B₀ ⥤ FinPtd.{1}} {C : SSet.{1}}
  {t : C ⟶ nerve TypeFam} {p : C ⟶ nerve B₀} (sq : IsPullback t p proj (nerveMap Φ₀))
  {B : Type 1} [Category.{0} B] (U : B ⥤ B₀) {S : Type}
  (Q : ∀ b, Fin ((U ⋙ Φ₀).obj b).card → Set S)
  (hQ : ∀ {b b' : B} (f : b ⟶ b') (i : Fin ((U ⋙ Φ₀).obj b).card)
    (i' : Fin ((U ⋙ Φ₀).obj b').card), (U ⋙ Φ₀).map f i = some i' → Q b i ⊆ Q b' i')
  {J : Type 1} [Category.{0} J] {F : J ⥤ B} (c : Cocone F)
  (htot : ∀ j x, ((U ⋙ Φ₀).map (c.ι.app j) x).isSome)
  (h₁ : ((U ⋙ Φ₀).obj c.pt).card = 1)

include sq htot h₁ in
/-- **A family of subsets, pushed forward along a cocone.**  In a pullback of the finite
families of types along the nerve of `Φ₀`, let `c` be a cocone over the base whose vertex goes
to `⟨1⟩` and whose legs go to maps that keep all points.  Suppose that every point of the
subset at the vertex of `c` is the image of a point of the diagram, and that two points of the
diagram with the same image are joined by a chain of morphisms of the diagram.  Then there is
a map `G` on the product with `Δ[2]` whose face opposite to the vertex `1` is the image of the
cocone under the map of the family of subsets, whose face opposite to the vertex `2` consists
of coCartesian edges over the legs of `c`, and whose face opposite to the vertex `0` is a
colimit cocone in the fibre over the vertex of `c`. -/
theorem exists_prism_subFam
    (hsurj : ∀ z : ((subFam (U ⋙ Φ₀) Q hQ).obj c.pt).total,
      ∃ j y, ((subFam (U ⋙ Φ₀) Q hQ).map (c.ι.app j)).1.2 y = some z)
    (hconn : ∀ (j j' : J) (y : ((F ⋙ subFam (U ⋙ Φ₀) Q hQ).obj j).total)
      (y' : ((F ⋙ subFam (U ⋙ Φ₀) Q hQ).obj j').total)
      (z : ((subFam (U ⋙ Φ₀) Q hQ).obj c.pt).total),
      ((subFam (U ⋙ Φ₀) Q hQ).map (c.ι.app j)).1.2 y = some z →
        ((subFam (U ⋙ Φ₀) Q hQ).map (c.ι.app j')).1.2 y' = some z →
          Relation.EqvGen (TotalRel (F ⋙ subFam (U ⋙ Φ₀) Q hQ)) ⟨j, y⟩ ⟨j', y'⟩) :
    ∃ (G : nerve J ⊗ Δ[2] ⟶ C)
      (h : nerve J ⊗ Δ[1] ⟶ (fibre p (nerveEquiv.symm (U.obj c.pt)) : SSet.{1}))
      (x : (fibre p (nerveEquiv.symm (U.obj c.pt)) : SSet.{1}) _⦋0⦌),
      (nerve J ◁ stdSimplex.δ 1) ≫ G = nerveCocone c ≫ subMap sq U Q hQ ∧
      (∀ j, IsCoCartesianEdge p (yonedaEquiv (lift (const (nerveEquiv.symm j)) (𝟙 Δ[1]) ≫
          (nerve J ◁ stdSimplex.δ 2) ≫ G)) ∧
        p.app _ (yonedaEquiv (lift (const (nerveEquiv.symm j)) (𝟙 Δ[1]) ≫
          (nerve J ◁ stdSimplex.δ 2) ≫ G)) = ComposableArrows.mk₁ (U.map (c.ι.app j))) ∧
      (nerve J ◁ stdSimplex.δ 0) ≫ G = h ≫ (fibre p (nerveEquiv.symm (U.obj c.pt))).ι ∧
      IsColimitCocone h x := by
  let G : nerve J ⊗ Δ[2] ⟶ C := sq.lift
    (nervePrism (toTot Q hQ c htot)
      ((fam ((U ⋙ Φ₀).obj c.pt).card).mapCocone (totCocone Q hQ c htot h₁)).ι)
    (nervePrism c.ι (𝟙 ((Functor.const J).obj c.pt)) ≫ nerveMap U)
    (congrArg (fun X => prismMap J 2 ≫ nerveMap X)
      (prismFunctor_toTot_comp_index Q hQ c htot h₁))
  have hGt : G ≫ t = nervePrism (toTot Q hQ c htot)
      ((fam ((U ⋙ Φ₀).obj c.pt).card).mapCocone (totCocone Q hQ c htot h₁)).ι :=
    sq.lift_fst _ _ _
  have hGp : G ≫ p = nervePrism c.ι (𝟙 ((Functor.const J).obj c.pt)) ≫ nerveMap U :=
    sq.lift_snd _ _ _
  have h0p : ((nerve J ◁ stdSimplex.δ 0) ≫ G) ≫ p = const (nerveEquiv.symm (U.obj c.pt)) := by
    rw [Category.assoc, hGp, ← Category.assoc, δ_zero_nervePrism, nerveHomotopy_id_const]
    exact (const_comp _ _).trans (congrArg const (nerveMap_app_mk₀ U c.pt))
  have h0t : ((nerve J ◁ stdSimplex.δ 0) ≫ G) ≫ t =
      nerveCocone ((fam ((U ⋙ Φ₀).obj c.pt).card).mapCocone (totCocone Q hQ c htot h₁)) := by
    rw [Category.assoc, hGt, δ_zero_nervePrism]
    rfl
  obtain ⟨e, he⟩ : ∃ e : (fibre p (nerveEquiv.symm (U.obj c.pt)) : SSet.{1}) ≅
      (fibre proj (NFin.pt ((U ⋙ Φ₀).obj c.pt).card) : SSet.{1}),
      e.hom ≫ (fibre proj (NFin.pt ((U ⋙ Φ₀).obj c.pt).card)).ι =
        (fibre p (nerveEquiv.symm (U.obj c.pt))).ι ≫ t :=
    exists_fibre_iso_of_isPullback sq (nerveMap_app_symm (Φ := Φ₀) (U.obj c.pt))
  let h : nerve J ⊗ Δ[1] ⟶ (fibre p (nerveEquiv.symm (U.obj c.pt)) : SSet.{1}) :=
    Subcomplex.lift ((nerve J ◁ stdSimplex.δ 0) ≫ G) (range_le_fibre p _ _ h0p)
  have hh : h ≫ (fibre p (nerveEquiv.symm (U.obj c.pt))).ι = (nerve J ◁ stdSimplex.δ 0) ≫ G :=
    Subcomplex.lift_ι _ _
  have hhe : h ≫ e.hom = nerveCocone (totCocone Q hQ c htot h₁) ≫
      (fibreIso ((U ⋙ Φ₀).obj c.pt).card).hom := by
    rw [← cancel_mono (fibre proj (NFin.pt ((U ⋙ Φ₀).obj c.pt).card)).ι, Category.assoc, he,
      ← Category.assoc, hh, h0t, Category.assoc, fibreIso_hom_ι, nerveCocone_comp_nerveMap]
  have hcol := ((isColimitCocone_nerveCocone_iff (totCocone Q hQ c htot h₁)).2
    ⟨isColimitTotCocone Q hQ c htot h₁ hsurj hconn⟩).comp_iso
      (fibreIso ((U ⋙ Φ₀).obj c.pt).card)
  rw [← hhe] at hcol
  have hcol' := hcol.comp_iso e.symm
  have e1 : (h ≫ e.hom) ≫ e.symm.hom = h := by simp
  rw [e1] at hcol'
  refine ⟨G, h, _, sq.hom_ext ?_ ?_, fun j => ⟨?_, ?_⟩, hh.symm, hcol'⟩
  · rw [Category.assoc, hGt, δ_one_nervePrism, toTot_comp_mapCocone_ι, Category.assoc,
      subMap_fst, nerveCocone_comp_nerveMap]
    rfl
  · have hp1 : ((nerve J ◁ stdSimplex.δ 1) ≫ G) ≫ p = nerveCocone c ≫ nerveMap U :=
      (Category.assoc _ _ _).trans ((congrArg ((nerve J ◁ stdSimplex.δ 1) ≫ ·) hGp).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ nerveMap U)
          ((δ_one_nervePrism c.ι (𝟙 ((Functor.const J).obj c.pt))).trans
            (congrArg nerveHomotopy (Category.comp_id c.ι))))))
    exact hp1.trans ((congrArg (nerveCocone c ≫ ·) (subMap_snd sq U Q hQ)).symm.trans
      (Category.assoc _ _ _).symm)
  · apply IsCoCartesianEdge.of_isPullback sq
    have h2t : (nerve J ◁ stdSimplex.δ 2) ≫ G ≫ t = nerveHomotopy (toTot Q hQ c htot) := by
      rw [hGt, δ_two_nervePrism]
    have ht : t.app (op ⦋1⦌) (SSet.yonedaEquiv (lift (const (nerveEquiv.symm j)) (𝟙 Δ[1]) ≫
        (nerve J ◁ stdSimplex.δ 2) ≫ G)) =
        ComposableArrows.mk₁ ((toTot Q hQ c htot).app j) := by
      rw [← component_nerveHomotopy (toTot Q hQ c htot) j, ← h2t]
      rfl
    rw [ht]
    exact isCoCartesianEdge_of_bijective _ (existsUnique_toTotHom Q hQ c htot h₁ j)
  · have h2p : ((nerve J ◁ stdSimplex.δ 2) ≫ G) ≫ p = nerveHomotopy c.ι ≫ nerveMap U :=
      (Category.assoc _ _ _).trans ((congrArg ((nerve J ◁ stdSimplex.δ 2) ≫ ·) hGp).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ nerveMap U)
          (δ_two_nervePrism c.ι (𝟙 ((Functor.const J).obj c.pt))))))
    have e1 : p.app (op ⦋1⦌) (SSet.yonedaEquiv (lift (const (nerveEquiv.symm j)) (𝟙 Δ[1]) ≫
        (nerve J ◁ stdSimplex.δ 2) ≫ G)) =
        SSet.yonedaEquiv (lift (const (nerveEquiv.symm j)) (𝟙 Δ[1]) ≫
          ((nerve J ◁ stdSimplex.δ 2) ≫ G) ≫ p) :=
      (component_comp ((nerve J ◁ stdSimplex.δ 2) ≫ G) p (nerveEquiv.symm j)).symm
    have e2 : SSet.yonedaEquiv (lift (const (nerveEquiv.symm j)) (𝟙 Δ[1]) ≫
        nerveHomotopy c.ι ≫ nerveMap U) =
        (nerveMap U).app (op ⦋1⦌) (ComposableArrows.mk₁ (c.ι.app j)) :=
      (component_comp (nerveHomotopy c.ι) (nerveMap U) (nerveEquiv.symm j)).trans
        (congrArg ((nerveMap U).app (op ⦋1⦌)) (component_nerveHomotopy c.ι j))
    rw [e1, h2p, e2]
    exact nerveMap_app_mk₁ U (c.ι.app j)

end Main

end TypeFam

end InfinityCat
