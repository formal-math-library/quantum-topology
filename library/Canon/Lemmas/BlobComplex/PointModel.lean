/-
Labelled points as a one-dimensional system of fields.
-/
import Canon.Lemmas.BlobComplex.MoveOff

/-!
# Labelled points in curves

Fields on a curve are finitely many labelled points in its interior, fields on finitely many points
carry no datum: the pictures of an algebra with trivial involution.  A field splits along a cut
exactly if no labelled point lies on it.

## Main definitions and results

* `BlobComplex.PointModel.points L`: the system of fields.
* `BlobComplex.PointModel.exists_glue_eq_some_iff`: when a field splits.
-/

open Set Filter Topology

noncomputable section

namespace BlobComplex.PointModel

variable {L : Type} {k : ℕ}

/-- The interior of a curve; a manifold of dimension `0` has none here. -/
def inner : ∀ {k : ℕ} (X : Manifold k), Set X
  | 0, _ => ∅
  | k + 1, X => (TopManifold.boundary (k + 1) X)ᶜ

theorem mem_inner_succ {X : Manifold (k + 1)} {x : X} :
    x ∈ inner X ↔ x ∉ TopManifold.boundary (k + 1) X :=
  Iff.rfl

theorem apply_mem_inner : ∀ {k : ℕ} {X Y : Manifold k} (e : X ≃ₜ Y) (x : X),
    e x ∈ inner Y ↔ x ∈ inner X
  | 0, _, _, _, _ => Iff.rfl
  | _ + 1, _, _, e, x =>
    (TopManifold.mem_boundary_iff_of_isOpenEmbedding e.isOpenEmbedding x).not

theorem inl_mem_inner : ∀ {k : ℕ} {X Y : Manifold k} (x : X),
    (Sum.inl x : X.sum Y) ∈ inner (X.sum Y) ↔ x ∈ inner X
  | 0, _, _, _ => Iff.rfl
  | _ + 1, _, _, x => (Manifold.inl_mem_boundarySet x).not

theorem inr_mem_inner : ∀ {k : ℕ} {X Y : Manifold k} (y : Y),
    (Sum.inr y : X.sum Y) ∈ inner (X.sum Y) ↔ y ∈ inner Y
  | 0, _, _, _ => Iff.rfl
  | _ + 1, _, _, y => (Manifold.inr_mem_boundarySet y).not

variable (L)

/-- Labelled points in the interior of a manifold of dimension at most `1`. -/
abbrev PointField {k : ℕ} (X : Manifold k) : Type :=
  {f : X → Option L // k ≤ 1 ∧ {x | f x ≠ none}.Finite ∧ ∀ x, f x ≠ none → x ∈ inner X}

variable {L}

theorem eq_none {X : Manifold k} (f : PointField L X) {x : X} (hx : x ∉ inner X) : f.1 x = none :=
  by_contra fun h => hx (f.2.2.2 x h)

theorem eq_none_of_boundary {X : Manifold (k + 1)} (f : PointField L X) (p : X.boundary) :
    f.1 p.1 = none :=
  eq_none f fun h => h p.2

/-- Two fields in dimension `0` are equal. -/
theorem eq_of_eq_zero {X : Manifold k} (hk : k = 0) (f g : PointField L X) : f = g := by
  subst hk
  exact Subtype.ext (funext fun x => (eq_none f (notMem_empty x)).trans
    (eq_none g (notMem_empty x)).symm)

/-- The field without points. -/
def blank (X : Manifold k) (hk : k ≤ 1) : PointField L X :=
  ⟨fun _ => none, hk, by simp, fun _ h => absurd rfl h⟩

/-- Transport of points along a homeomorphism. -/
def mapPoints {X Y : Manifold k} (e : X ≃ₜ Y) : PointField L X ≃ PointField L Y where
  toFun f := ⟨fun y => f.1 (e.symm y), f.2.1, f.2.2.1.preimage e.symm.injective.injOn,
    fun y h => (apply_mem_inner e.symm y).1 (f.2.2.2 _ h)⟩
  invFun f := ⟨fun x => f.1 (e x), f.2.1, f.2.2.1.preimage e.injective.injOn,
    fun x h => (apply_mem_inner e x).1 (f.2.2.2 _ h)⟩
  left_inv f := Subtype.ext (funext fun x => congrArg f.1 (e.symm_apply_apply x))
  right_inv f := Subtype.ext (funext fun y => congrArg f.1 (e.apply_symm_apply y))

/-- Points of a disjoint union. -/
def sumPoints (X Y : Manifold k) : PointField L X × PointField L Y ≃ PointField L (X.sum Y) where
  toFun f := ⟨Sum.elim f.1.1 f.2.1, f.1.2.1,
    ((f.1.2.2.1.image Sum.inl).union (f.2.2.2.1.image Sum.inr)).subset (by
      rintro (x | y) h
      exacts [Or.inl ⟨x, h, rfl⟩, Or.inr ⟨y, h, rfl⟩]), by
    rintro (x | y) h
    exacts [(inl_mem_inner x).2 (f.1.2.2.2 x h), (inr_mem_inner y).2 (f.2.2.2.2 y h)]⟩
  invFun f := (⟨fun x => f.1 (Sum.inl x), f.2.1, f.2.2.1.preimage Sum.inl_injective.injOn,
      fun x h => (inl_mem_inner x).1 (f.2.2.2 _ h)⟩,
    ⟨fun y => f.1 (Sum.inr y), f.2.1, f.2.2.1.preimage Sum.inr_injective.injOn,
      fun y h => (inr_mem_inner y).1 (f.2.2.2 _ h)⟩)
  left_inv _ := rfl
  right_inv f := Subtype.ext (funext fun p => by rcases p with p | p <;> rfl)

/-- Points that a gluing identifies carry the same datum. -/
theorem apply_eq_of_proj_eq {X W : Manifold (k + 1)} (g : Gluing X W) (f : PointField L X)
    {x y : X} (h : g.proj x = g.proj y) : f.1 x = f.1 y := by
  rcases (g.proj_eq_iff x y).1 h with rfl | ⟨p, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rfl
  all_goals rw [eq_none_of_boundary, eq_none_of_boundary]

/-- The image of the points under a gluing, which is always defined. -/
def glueField {X W : Manifold (k + 1)} (g : Gluing X W) (f : PointField L X) : PointField L W :=
  ⟨fun y => f.1 (Function.surjInv g.proj_surjective y), f.2.1,
    (f.2.2.1.image g.proj).subset fun y h => ⟨_, h, Function.surjInv_eq g.proj_surjective y⟩,
    fun y h => Function.surjInv_eq g.proj_surjective y ▸ g.proj_notMem_boundary (f.2.2.2 _ h)⟩

/-- Gluing of points. -/
def gluePoints {X W : Manifold (k + 1)} (g : Gluing X W) (f : PointField L X) :
    Option (PointField L W) :=
  some (glueField g f)

theorem glueField_proj {X W : Manifold (k + 1)} (g : Gluing X W) (f : PointField L X) (x : X) :
    (glueField g f).1 (g.proj x) = f.1 x :=
  apply_eq_of_proj_eq g f (Function.surjInv_eq g.proj_surjective _)

theorem gluePoints_eq_some {X W : Manifold (k + 1)} {g : Gluing X W} {f : PointField L X}
    {w : PointField L W} : gluePoints g f = some w ↔ ∀ x, w.1 (g.proj x) = f.1 x := by
  refine ⟨fun h x => by rw [← Option.some.inj h]; exact glueField_proj g f x,
    fun h => congrArg some (Subtype.ext (funext fun y => ?_))⟩
  obtain ⟨x, rfl⟩ := g.proj_surjective y
  exact (glueField_proj g f x).trans (h x).symm

theorem glueAlong_eq_some : ∀ {k : ℕ} {X W : Manifold k} (h : GluingSequence X W)
    (f : PointField L X) (w : PointField L W),
    FieldOps.glueAlong mapPoints gluePoints h f = some w ↔ ∀ x, w.1 (h.proj x) = f.1 x
  | _, _, _, .homeo e, f, w => by
    constructor
    · intro h x
      obtain rfl := Option.some.inj h
      exact congrArg f.1 (e.symm_apply_apply x)
    · intro h
      refine congrArg some (Subtype.ext (funext fun y => ?_))
      obtain ⟨x, rfl⟩ := e.surjective y
      exact (congrArg f.1 (e.symm_apply_apply x)).trans (h x).symm
  | _, _, _, .glue g h, f, w => by
    show (gluePoints g f).bind _ = some w ↔ _
    rw [gluePoints, Option.bind_some, glueAlong_eq_some h]
    refine ⟨fun hw x => (hw (g.proj x)).trans (glueField_proj g f x), fun hw y => ?_⟩
    obtain ⟨x, rfl⟩ := g.proj_surjective y
    exact (hw x).trans (glueField_proj g f x).symm

/-- Gluing along a decomposition in dimension `0`. -/
theorem glueAlong_eq_zero {X W : Manifold k} (hk : k = 0) (h : GluingSequence X W)
    (f : PointField L X) (w : PointField L W) :
    FieldOps.glueAlong mapPoints gluePoints h f = some w :=
  (glueAlong_eq_some h f w).2 fun x => by
    subst hk
    exact (eq_none w (notMem_empty _)).trans (eq_none f (notMem_empty x)).symm

/-- The points of a seam of curves are finite in number. -/
theorem finite_range_seam {X W : Manifold 1} (g : Gluing X W) :
    (range fun p => g.proj (g.fst p).1).Finite := by
  have := g.seam.isTopologicalManifold.discreteTopology
  have : Finite g.seam := finite_of_compact_of_discrete
  exact finite_range _

/-- A field is glued from one on the cut manifold exactly if no point lies on the cut. -/
theorem exists_gluePoints_iff {X W : Manifold (k + 1)} (g : Gluing X W) (w : PointField L W) :
    (∃ x, gluePoints g x = some w) ↔ ∀ p, w.1 (g.proj (g.fst p).1) = none := by
  constructor
  · rintro ⟨x, hx⟩ p
    rw [gluePoints_eq_some.1 hx]
    exact eq_none_of_boundary x _
  · intro h
    have h' : ∀ p, w.1 (g.proj (g.snd p).1) = none := fun p => by
      rw [← (g.proj_eq_iff _ _).2 (Or.inr ⟨p, Or.inl ⟨rfl, rfl⟩⟩)]
      exact h p
    have hoff : ∀ x, w.1 (g.proj x) ≠ none → (∀ p, x ≠ (g.fst p).1) ∧ ∀ p, x ≠ (g.snd p).1 :=
      fun x hx => ⟨fun p e => hx (e ▸ h p), fun p e => hx (e ▸ h' p)⟩
    refine ⟨⟨fun x => w.1 (g.proj x), w.2.1, ?_, fun x hx hb => ?_⟩,
      gluePoints_eq_some.2 fun _ => rfl⟩
    · refine w.2.2.1.preimage fun x hx y _ e => ?_
      rcases (g.proj_eq_iff x y).1 e with e | ⟨p, ⟨e, -⟩ | ⟨e, -⟩⟩
      exacts [e, absurd e ((hoff x hx).1 p), absurd e ((hoff x hx).2 p)]
    · exact (w.2.2.2 _ hx) ((g.mem_boundary_proj_iff (hoff x hx).1 (hoff x hx).2).2 hb)

/-- A field is taken off finitely many interior points of a curve by an isotopy. -/
theorem exists_dense_avoid {X W : Manifold 1} (g : Gluing X W) {m : ℕ}
    (w : Fin m → PointField L W) (f₀ : W ≃ₜ W) {O : Set C(W, W)}
    (hO : O ∈ 𝓝 (⟨f₀, f₀.continuous⟩ : C(W, W))) :
    ∃ e : W ≃ₜ W, IsIsotopicRelBoundary e ∧
      (⟨f₀.trans e, (f₀.trans e).continuous⟩ : C(W, W)) ∈ O ∧
      ∀ i, ∃ x, FieldOps.glueAlong mapPoints gluePoints (.glue g (.homeo (f₀.trans e))) x =
        some (w i) := by
  have hpre : {e : C(W, W) | e.comp ⟨f₀, f₀.continuous⟩ ∈ O} ∈ 𝓝 (ContinuousMap.id W) :=
    (ContinuousMap.continuous_precomp (Z := W) ⟨f₀, f₀.continuous⟩).continuousAt.preimage_mem_nhds
      (by rwa [ContinuousMap.id_comp])
  obtain ⟨e, he, heO, hav⟩ := exists_isotopic_avoid W ((finite_range_seam g).image f₀)
    (finite_iUnion fun i => (w i).2.2.1) hpre
  refine ⟨e, he, heO, fun i => ?_⟩
  obtain ⟨x, hx⟩ := (exists_gluePoints_iff g ((mapPoints (f₀.trans e)).symm (w i))).2 fun p => by
    show (w i).1 (e (f₀ (g.proj (g.fst p).1))) = none
    by_cases hb : f₀ (g.proj (g.fst p).1) ∈ TopManifold.boundary 1 W
    · rw [he.apply_boundary ⟨_, hb⟩]
      exact eq_none_of_boundary (w i) ⟨_, hb⟩
    · exact by_contra fun h => hav _ ⟨_, ⟨p, rfl⟩, rfl⟩ hb (mem_iUnion.2 ⟨i, h⟩)
  refine ⟨x, ?_⟩
  show (gluePoints g x).bind _ = _
  rw [hx]
  exact congrArg some (Equiv.apply_symm_apply _ _)

variable (L)

/-- Labelled points form a one-dimensional system of fields. -/
def points : SystemOfFields 1 where
  Field := PointField L
  isEmpty_field _ hk := ⟨fun f => absurd f.2.1 (not_le.2 hk)⟩
  nonempty_unique_field X hk hX :=
    ⟨{ default := blank X hk, uniq := fun f => Subtype.ext (funext isEmptyElim) }⟩
  map := mapPoints
  map_refl _ _ := rfl
  map_trans _ _ _ := rfl
  bd {k X} f := blank X.boundary ((Nat.le_succ k).trans f.2.1)
  bd_map _ _ := rfl
  sumEquiv := sumPoints
  map_sumEquiv e e' x y := Subtype.ext (funext fun p => by rcases p with p | p <;> rfl)
  map_sumComm X Y x y := Subtype.ext (funext fun p => by rcases p with p | p <;> rfl)
  map_sumAssoc X Y Z x y z := Subtype.ext (funext fun p => by rcases p with p | p | p <;> rfl)
  bd_sumEquiv {k} X Y x y := eq_of_eq_zero (by have := x.2.1; omega) _ _
  glue := gluePoints
  isSome_glue _ _ _ _ _ _ _ _ := rfl
  exists_split_of_isSome_glue {k} _ _ _ R h _ _ x _ :=
    ⟨blank _ ((Nat.le_succ k).trans x.2.1), blank R ((Nat.le_succ k).trans x.2.1),
      glueAlong_eq_zero (by have := x.2.1; omega) h _ _⟩
  glue_injective g x y _ hxy := Subtype.ext (funext fun p =>
    (glueField_proj g x p).symm.trans ((congrArg (fun f => f.1 (g.proj p))
      (Option.some.inj hxy)).trans (glueField_proj g y p)))
  glue_map g g' e e' he x := gluePoints_eq_some.2 fun p => by
    obtain ⟨q, rfl⟩ := e.surjective p
    show (glueField g x).1 (e'.symm (g'.proj (e q))) = x.1 (e.symm (e q))
    rw [he, e'.symm_apply_apply, glueField_proj, e.symm_apply_apply]
  glue_sumEquiv g₁ g₂ g' hl hr x z := gluePoints_eq_some.2 fun p => by
    rcases p with p | p
    · exact (congrArg (sumPoints _ _ (glueField g₁ x, glueField g₂ z)).1 (hl p)).trans
        (glueField_proj g₁ x p)
    · exact (congrArg (sumPoints _ _ (glueField g₁ x, glueField g₂ z)).1 (hr p)).trans
        (glueField_proj g₂ z p)
  bd_glue _ _ _ h' _ _ x _ _ _ _ _ := glueAlong_eq_zero (by have := x.2.1; omega) h' _ _
  bd_glue_congr g x y w _ _ := ⟨glueField g y, rfl, rfl⟩
  glue_assoc h h' hp x w w' hw hw' := Subtype.ext (funext fun y => by
    obtain ⟨p, rfl⟩ := h.proj_surjective y
    exact ((glueAlong_eq_some h x w).1 hw p).trans ((congrArg w'.1 (DFunLike.congr_fun hp p)).trans
      ((glueAlong_eq_some h' x w').1 hw' p)).symm)
  prod Y hk _ := blank Y.prodInterval (Nat.succ_le_iff.2 hk)
  map_prod _ _ _ _ _ := rfl
  prod_sumEquiv X Y hk x y := Subtype.ext (funext fun p => by rcases p with p | p <;> rfl)
  bd_prod_end {k} Y hk c i t _ _ R h _ _ :=
    ⟨blank R hk.le, glueAlong_eq_zero (by omega) h _ _⟩
  bd_prod_side Y hk := absurd hk (by omega)
  glue_prod hk := absurd hk (by omega)
  glue_prod_interval _ _ g _ _ := gluePoints_eq_some.2 fun p => by rcases p with p | p <;> rfl
  exists_extendedIsotopic_glue {k X W} g R h h' _ _ w r _ := by
    obtain rfl : k = 0 := by have := w.2.1; omega
    obtain ⟨e, he, -, hav⟩ := exists_isotopic_avoid W w.2.2.1 (finite_range_seam g)
      (O := univ) univ_mem
    obtain ⟨x, hx⟩ := (exists_gluePoints_iff g (mapPoints e w)).2 fun p => by_contra fun h => by
      have h : w.1 (e.symm (g.proj (g.fst p).1)) ≠ none := h
      exact hav _ h (w.2.2.2 _ h) (by rw [e.apply_symm_apply]; exact ⟨p, rfl⟩)
    exact ⟨_, x, Relation.EqvGen.rel _ _ ⟨eq_of_eq_zero rfl _ _, Or.inl ⟨e, he, rfl⟩⟩, hx⟩
  exists_dense_splittable {k X W} g R h h' _ _ m w := fun f => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine closure_subtype.2 (mem_closure_iff_nhds.2 fun O hO => ?_)
      obtain ⟨e, -, heO, hx⟩ := exists_dense_avoid g w f.2.homeomorph hO
      exact ⟨_, heO, ⟨⟨_, (f.2.homeomorph.trans e).isHomeomorph⟩, fun i => by
        obtain ⟨x, hx⟩ := hx i
        refine ⟨x, Eq.trans ?_ hx⟩
        congr 4; exact Homeomorph.ext fun _ => rfl, rfl⟩⟩
    · exact subset_closure fun i => absurd (w i).2.1 (by omega)
  exists_dense_splittable_rel {k X W} g R h h' _ _ m w r _ := fun f => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine closure_subtype.2 (mem_closure_iff_nhds.2 fun O hO => ?_)
      obtain ⟨e, he, heO, hx⟩ := exists_dense_avoid g w f.2.1.homeomorph hO
      refine ⟨_, heO, ⟨⟨_, (f.2.1.homeomorph.trans e).isHomeomorph, fun p => ?_⟩, fun i => by
        obtain ⟨x, hx⟩ := hx i
        refine ⟨x, Eq.trans ?_ hx⟩
        congr 4; exact Homeomorph.ext fun _ => rfl, rfl⟩⟩
      show e (f.1 p.1) = p.1
      rw [f.2.2]
      exact he.apply_boundary p
    · exact subset_closure fun i => absurd (w i).2.1 (by omega)

variable {L}

/-- A field of labelled points splits along a cut exactly if no point lies on it. -/
theorem exists_glue_eq_some_iff {X W : Manifold (k + 1)} (g : Gluing X W)
    (w : (points L).Field W) :
    (∃ x, (points L).glue g x = some w) ↔ ∀ p, w.1 (g.proj (g.fst p).1) = none :=
  exists_gluePoints_iff g w

end BlobComplex.PointModel

end
