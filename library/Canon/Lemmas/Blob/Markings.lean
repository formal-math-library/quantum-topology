import Canon.Lemmas.Blob.Arcs
import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.Data.Finset.Sort

/-! # Markings of the circle by morphisms

A marking carries a morphism at each of finitely many points of the circle, consecutive morphisms
being composable. It is recorded as a finite set of points and a family of arrows indexed by all
points, identities away from that set. `Marking.composite X u v` composes the arrows over the
half-open interval `(u, v]`; it is additive in the interval.
-/

namespace BlobComplex

open CategoryTheory Set

universe w v

variable {C : Type w} [Category.{v} C]

open Classical in
/-- The composite of two arrows, when the first ends where the second begins. -/
noncomputable def arrowComp (f g : Arrow C) : Arrow C :=
  if h : f.right = g.left then Arrow.mk (f.hom ≫ eqToHom h ≫ g.hom) else f

/-- The source of a composite. -/
theorem arrowComp_left (f g : Arrow C) : (arrowComp f g).left = f.left := by
  rw [arrowComp]
  split_ifs <;> rfl

/-- The target of a composite. -/
theorem arrowComp_right {f g : Arrow C} (h : f.right = g.left) :
    (arrowComp f g).right = g.right := by
  rw [arrowComp, dif_pos h]
  rfl

/-- Composition of arrows, for given morphisms. -/
theorem arrowComp_mk {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    arrowComp (Arrow.mk f) (Arrow.mk g) = Arrow.mk (f ≫ g) := by
  rw [arrowComp, dif_pos (by rfl)]
  simp

/-- Composition of arrows is associative. -/
theorem arrowComp_assoc {f g h : Arrow C} (h₁ : f.right = g.left) (h₂ : g.right = h.left) :
    arrowComp (arrowComp f g) h = arrowComp f (arrowComp g h) := by
  obtain ⟨a, b, f⟩ := f
  obtain ⟨c, d, g⟩ := g
  obtain ⟨e, i, h⟩ := h
  obtain rfl : b = c := h₁
  obtain rfl : d = e := h₂
  change arrowComp (arrowComp (Arrow.mk f) (Arrow.mk g)) (Arrow.mk h) =
    arrowComp (Arrow.mk f) (arrowComp (Arrow.mk g) (Arrow.mk h))
  rw [arrowComp_mk, arrowComp_mk, arrowComp_mk, arrowComp_mk, Category.assoc]

/-- An identity arrow is a left unit. -/
theorem arrowComp_id_left {a : C} {f : Arrow C} (h : f.left = a) :
    arrowComp (Arrow.mk (𝟙 a)) f = f := by
  obtain ⟨c, d, f⟩ := f
  obtain rfl : c = a := h
  change arrowComp (Arrow.mk (𝟙 c)) (Arrow.mk f) = Arrow.mk f
  rw [arrowComp_mk, Category.id_comp]

/-- An identity arrow is a right unit. -/
theorem arrowComp_id_right {a : C} {f : Arrow C} (h : f.right = a) :
    arrowComp f (Arrow.mk (𝟙 a)) = f := by
  obtain ⟨c, d, f⟩ := f
  obtain rfl : d = a := h
  change arrowComp (Arrow.mk f) (Arrow.mk (𝟙 d)) = Arrow.mk f
  rw [arrowComp_mk]; exact congrArg _ (Category.comp_id f)

/-- The composite of a list of arrows starting at an object. -/
noncomputable def listComposite : C → List (Arrow C) → Arrow C
  | c, [] => Arrow.mk (𝟙 c)
  | _, a :: l => arrowComp a (listComposite a.right l)

/-- A list of consecutive arrows from one object to another. -/
def IsPath : C → List (Arrow C) → C → Prop
  | c, [], d => c = d
  | c, a :: l, d => a.left = c ∧ IsPath a.right l d

/-- The composite of a path joins its ends. -/
theorem IsPath.composite_ends : ∀ {c d : C} {l : List (Arrow C)}, IsPath c l d →
    (listComposite c l).left = c ∧ (listComposite c l).right = d
  | _, _, [], h => ⟨rfl, h⟩
  | c, d, a :: l, h => by
    obtain ⟨h1, h2⟩ := h
    obtain ⟨h3, h4⟩ := h2.composite_ends
    exact ⟨(arrowComp_left _ _).trans h1, (arrowComp_right h3.symm).trans h4⟩

/-- The composite of a concatenation of paths. -/
theorem listComposite_append : ∀ {c d e : C} {l l' : List (Arrow C)}, IsPath c l d →
    IsPath d l' e → listComposite c (l ++ l') = arrowComp (listComposite c l) (listComposite d l')
  | _, _, _, [], l', h, h' => by
    obtain rfl := h
    exact (arrowComp_id_left h'.composite_ends.1).symm
  | c, d, e, a :: l, l', h, h' => by
    rw [List.cons_append, listComposite, listComposite, listComposite_append h.2 h',
      arrowComp_assoc h.2.composite_ends.1.symm
        (h.2.composite_ends.2.trans h'.composite_ends.1.symm)]

variable (C) in
/-- Finitely many marked points on the circle with composable arrows at them. -/
structure Marking where
  /-- The marked points. -/
  pts : Finset UnitAddCircle
  /-- The arrow at each point. -/
  arr : UnitAddCircle → Arrow C
  arr_eq : ∀ x ∉ pts, arr x = Arrow.mk (𝟙 (arr x).left)
  adjacent : ∀ u v : ℝ, u < v → (∀ w ∈ Ioo u v, (w : UnitAddCircle) ∉ pts) →
    (arr u).right = (arr v).left

namespace Marking

variable (X : Marking C)

/-- An unmarked point has the same object on both sides. -/
theorem right_eq_left {x : UnitAddCircle} (hx : x ∉ X.pts) : (X.arr x).right = (X.arr x).left :=
  congrArg (fun f : Arrow C ↦ f.right) (X.arr_eq x hx)

open Classical in
/-- The marked numbers in `(u, v]`. -/
noncomputable def lifts (u v : ℝ) : Finset ℝ :=
  (X.pts.image fun x ↦ (AddCircle.equivIoc (1 : ℝ) u x : ℝ)).filter (· ≤ v)

/-- The marked numbers of an interval of length at most one. -/
theorem mem_lifts {u v w : ℝ} (hv : v ≤ u + 1) :
    w ∈ X.lifts u v ↔ w ∈ Ioc u v ∧ (w : UnitAddCircle) ∈ X.pts := by
  simp only [lifts, Finset.mem_filter, Finset.mem_image, mem_Ioc]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hwv⟩
    refine ⟨⟨(AddCircle.equivIoc (1 : ℝ) u x).2.1, hwv⟩, ?_⟩
    have he : ((AddCircle.equivIoc (1 : ℝ) u x : ℝ) : UnitAddCircle) = x :=
      (AddCircle.equivIoc (1 : ℝ) u).symm_apply_apply x
    rwa [he]
  · rintro ⟨⟨h1, h2⟩, hw⟩
    exact ⟨⟨_, hw, by rw [AddCircle.equivIoc_coe_eq ⟨h1, h2.trans hv⟩]⟩, h2⟩

/-- The composite of the arrows over `(u, v]`. -/
noncomputable def composite (u v : ℝ) : Arrow C :=
  listComposite (X.arr u).right (((X.lifts u v).sort (· ≤ ·)).map fun w : ℝ ↦ X.arr (w : UnitAddCircle))

/-- An interval without marked points has a single object. -/
theorem right_eq_of_no_pts {u v : ℝ} (huv : u ≤ v)
    (h : ∀ w ∈ Ioc u v, (w : UnitAddCircle) ∉ X.pts) : (X.arr u).right = (X.arr v).right := by
  rcases huv.eq_or_lt with rfl | huv
  · rfl
  · rw [X.right_eq_left (h v ⟨huv, le_rfl⟩)]
    exact X.adjacent u v huv fun w hw ↦ h w ⟨hw.1, hw.2.le⟩

/-- The arrows over a half-open interval form a path. -/
theorem isPath_lifts {u v : ℝ} (huv : u ≤ v) (hv : v ≤ u + 1) :
    IsPath (X.arr u).right (((X.lifts u v).sort (· ≤ ·)).map fun w : ℝ ↦ X.arr (w : UnitAddCircle))
      (X.arr v).right := by
  suffices key : ∀ (l : List ℝ) (u : ℝ), u ≤ v → l.Pairwise (· < ·) →
      (∀ w, w ∈ l ↔ w ∈ Ioc u v ∧ (w : UnitAddCircle) ∈ X.pts) →
      IsPath (X.arr u).right (l.map fun w : ℝ ↦ X.arr (w : UnitAddCircle)) (X.arr v).right by
    refine key _ u huv ?_ fun w ↦ by rw [Finset.mem_sort, X.mem_lifts hv]
    exact ((X.lifts u v).pairwise_sort (· ≤ ·)).imp₂ (fun a b h h' ↦ lt_of_le_of_ne h h')
      ((X.lifts u v).sort_nodup (· ≤ ·))
  intro l
  induction l with
  | nil =>
    intro u huv _ h
    exact X.right_eq_of_no_pts huv fun w hw hp ↦ by simpa using (h w).2 ⟨hw, hp⟩
  | cons m l ih =>
    intro u _ hl h
    have hm := (h m).1 (List.mem_cons_self ..)
    rw [List.pairwise_cons] at hl
    refine ⟨(X.adjacent u m hm.1.1 fun w hw hp ↦ ?_).symm, ih m hm.1.2 hl.2 fun w ↦ ?_⟩
    · rcases List.mem_cons.1 ((h w).2 ⟨⟨hw.1, hw.2.le.trans hm.1.2⟩, hp⟩) with rfl | hwl
      · exact hw.2.false
      · exact (hw.2.trans (hl.1 w hwl)).false
    · constructor
      · intro hw
        have := (h w).1 (List.mem_cons_of_mem _ hw)
        exact ⟨⟨hl.1 w hw, this.1.2⟩, this.2⟩
      · intro hw
        rcases List.mem_cons.1 ((h w).2 ⟨⟨hm.1.1.trans hw.1.1, hw.1.2⟩, hw.2⟩) with rfl | hwl
        · exact absurd hw.1.1 (lt_irrefl _)
        · exact hwl

/-- The composite over an interval starts at the object after its left end. -/
theorem composite_left {u v : ℝ} (huv : u ≤ v) (hv : v ≤ u + 1) :
    (X.composite u v).left = (X.arr u).right :=
  (X.isPath_lifts huv hv).composite_ends.1

/-- The composite over an interval ends at the object after its right end. -/
theorem composite_right {u v : ℝ} (huv : u ≤ v) (hv : v ≤ u + 1) :
    (X.composite u v).right = (X.arr v).right :=
  (X.isPath_lifts huv hv).composite_ends.2

/-- The composite is additive in the interval. -/
theorem composite_add {u v w : ℝ} (huv : u ≤ v) (hvw : v ≤ w) (hw : w ≤ u + 1) :
    X.composite u w = arrowComp (X.composite u v) (X.composite v w) := by
  have hv : v ≤ u + 1 := hvw.trans hw
  have hw' : w ≤ v + 1 := hw.trans (by linarith)
  have hsort : (X.lifts u w).sort (· ≤ ·) =
      (X.lifts u v).sort (· ≤ ·) ++ (X.lifts v w).sort (· ≤ ·) := by
    refine List.Perm.eq_of_pairwise' ((X.lifts u w).pairwise_sort _) ?_ ?_
    · refine List.pairwise_append.2 ⟨(X.lifts u v).pairwise_sort _,
        (X.lifts v w).pairwise_sort _, fun a ha b hb ↦ ?_⟩
      rw [Finset.mem_sort, X.mem_lifts hv] at ha
      rw [Finset.mem_sort, X.mem_lifts hw'] at hb
      exact ha.1.2.trans hb.1.1.le
    · refine List.perm_of_nodup_nodup_toFinset_eq (Finset.sort_nodup _ _) ?_ ?_
      · refine List.nodup_append.2 ⟨Finset.sort_nodup _ _, Finset.sort_nodup _ _,
          fun a ha b hb ↦ ?_⟩
        rw [Finset.mem_sort, X.mem_lifts hv] at ha
        rw [Finset.mem_sort, X.mem_lifts hw'] at hb
        exact (ha.1.2.trans_lt hb.1.1).ne
      · ext a
        simp only [List.mem_toFinset, List.mem_append, Finset.mem_sort, X.mem_lifts hv,
          X.mem_lifts hw, X.mem_lifts hw', mem_Ioc]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          rcases le_or_gt a v with h | h
          exacts [Or.inl ⟨⟨h1, h⟩, h3⟩, Or.inr ⟨⟨h, h2⟩, h3⟩]
        · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
          exacts [⟨⟨h1, h2.trans hvw⟩, h3⟩, ⟨⟨huv.trans_lt h1, h2⟩, h3⟩]
  rw [composite, hsort, List.map_append,
    listComposite_append (X.isPath_lifts huv hv) (X.isPath_lifts hvw hw')]
  rfl

/-- The composite over an interval without marked points is an identity. -/
theorem composite_of_no_pts {u v : ℝ} (hv : v ≤ u + 1) (h : ∀ w ∈ Ioc u v, (w : UnitAddCircle) ∉ X.pts) :
    X.composite u v = Arrow.mk (𝟙 (X.arr u).right) := by
  have he : X.lifts u v = ∅ := Finset.eq_empty_of_forall_notMem fun w hw ↦
    h w ((X.mem_lifts hv).1 hw).1 ((X.mem_lifts hv).1 hw).2
  rw [composite, he, Finset.sort_empty]
  rfl

/-- The composite over an interval whose only marked point is its right end is the arrow there. -/
theorem composite_of_right_only {u v : ℝ} (huv : u < v) (hv : v ≤ u + 1)
    (h : ∀ w ∈ Ioo u v, (w : UnitAddCircle) ∉ X.pts) : X.composite u v = X.arr v := by
  by_cases hp : (v : UnitAddCircle) ∈ X.pts
  · have he : X.lifts u v = {v} := by
      ext w
      rw [X.mem_lifts hv, Finset.mem_singleton]
      constructor
      · rintro ⟨hw, hwp⟩
        by_contra hne
        exact h w ⟨hw.1, lt_of_le_of_ne hw.2 hne⟩ hwp
      · rintro rfl
        exact ⟨⟨huv, le_rfl⟩, hp⟩
    rw [composite, he, Finset.sort_singleton]
    exact arrowComp_id_right rfl
  · rw [X.composite_of_no_pts hv fun w hw ↦ by
      rcases hw.2.eq_or_lt with rfl | hlt
      exacts [hp, h w ⟨hw.1, hlt⟩], X.adjacent u v huv h]
    exact (X.arr_eq _ hp).symm

/-- Markings agreeing on `(u, v]` have the same composite there. -/
theorem composite_congr (Y : Marking C) {u v : ℝ} (hv : v ≤ u + 1)
    (hu : (X.arr u).right = (Y.arr u).right)
    (hp : ∀ w ∈ Ioc u v, ((w : UnitAddCircle) ∈ X.pts ↔ (w : UnitAddCircle) ∈ Y.pts))
    (ha : ∀ w ∈ Ioc u v, (w : UnitAddCircle) ∈ X.pts → X.arr w = Y.arr w) :
    X.composite u v = Y.composite u v := by
  have he : X.lifts u v = Y.lifts u v := by
    ext w
    rw [X.mem_lifts hv, Y.mem_lifts hv]
    exact and_congr_right fun hw ↦ hp w hw
  rw [composite, composite, hu, ← he]
  congr 1
  refine List.map_congr_left fun w hw ↦ ?_
  rw [Finset.mem_sort, X.mem_lifts hv] at hw
  exact ha w hw.1 hw.2

/-- Two markings are equal when their points and arrows agree. -/
theorem ext' {Y : Marking C} (h : X.pts = Y.pts) (h' : ∀ x, X.arr x = Y.arr x) : X = Y := by
  obtain ⟨p, a, _, _⟩ := X
  obtain ⟨p', a', _, _⟩ := Y
  obtain rfl : p = p' := h
  obtain rfl : a = a' := funext h'
  rfl

end Marking

end BlobComplex
