/-
Paths in the tetrahedra of a triangulation and the loops between them.
-/
import Canon.KnotResurgence.ShapeHolonomy
import Canon.Lemmas.ThreeDIndex.Gluing
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Subpath

/-!
# Paths in tetrahedra

A truncated tetrahedron is convex, so its points are joined by one class of paths in it, and glued
points of two sides are joined by equal classes.  With a class of paths from the base point to
every centre, two points of tetrahedra with the same image give a loop; for the two sides of a
face it is the loop through that face, wherever the point is.

## Main results

* `SpineCalculus.OneLoop.tetSeg_trans`: classes in one tetrahedron compose.
* `SpineCalculus.OneLoop.loopBetween_trans_tetSeg_glue`: the loop between glued points does not
  depend on the point.
* `SpineCalculus.OneLoop.loopBetween_glue_eq_crossingLoop`: it is the loop through the face.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra
open scoped unitInterval

namespace SpineCalculus.OneLoop

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The map of a truncated tetrahedron into the space. -/
def tetMap (t : T.Tet) : C(truncatedTetrahedron (T.ideal t), M) :=
  ⟨fun p => T.homeo (Quot.mk _ ⟨t, p⟩),
    T.homeo.continuous.comp (continuous_quot_mk.comp continuous_sigmaMk)⟩

/-- A truncated tetrahedron is convex. -/
theorem convex_truncatedTetrahedron_set (J : Fin 4 → Prop) :
    Convex ℝ (truncatedTetrahedron J) :=
  fun x hx y hy a b ha hb hab => ⟨convex_stdSimplex ℝ (Fin 4) hx.1 hy.1 ha hb hab, fun i hi => by
    have h1 := mul_le_mul_of_nonneg_left (hx.2 i hi) ha
    have h2 := mul_le_mul_of_nonneg_left (hy.2 i hi) hb
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination h1 + h2 + (2 / 3 : ℝ) * hab⟩

/-- The straight path between two points of a truncated tetrahedron. -/
def straightPath {J : Fin 4 → Prop} (p q : truncatedTetrahedron J) : Path p q where
  toFun s := ⟨(1 - (s : ℝ)) • (p : Fin 4 → ℝ) + (s : ℝ) • (q : Fin 4 → ℝ),
    convex_truncatedTetrahedron_set J p.2 q.2 (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel _ _)⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

/-- The class of the paths in a tetrahedron between two of its points. -/
def tetSeg (t : T.Tet) (p q : truncatedTetrahedron (T.ideal t)) :
    Path.Homotopic.Quotient (tetMap T t p) (tetMap T t q) :=
  (Path.Homotopic.Quotient.mk (straightPath p q)).map (tetMap T t)

/-- Any path in a tetrahedron is in the class of its ends. -/
theorem map_eq_tetSeg {t : T.Tet} {p q : truncatedTetrahedron (T.ideal t)} (γ : Path p q) :
    (Path.Homotopic.Quotient.mk γ).map (tetMap T t) = tetSeg T t p q := by
  have : ContractibleSpace (truncatedTetrahedron (T.ideal t)) :=
    (convex_truncatedTetrahedron_set _).contractibleSpace ⟨_, p.2⟩
  rw [tetSeg, Path.Homotopic.Quotient.eq.2 (SimplyConnectedSpace.paths_homotopic γ _)]

/-- Classes in one tetrahedron compose. -/
theorem tetSeg_trans (t : T.Tet) (p q r : truncatedTetrahedron (T.ideal t)) :
    (tetSeg T t p q).trans (tetSeg T t q r) = tetSeg T t p r := by
  rw [← map_eq_tetSeg T ((straightPath p q).trans (straightPath q r))]
  show Path.Homotopic.Quotient.mk (((straightPath p q).map (tetMap T t).continuous).trans
    ((straightPath q r).map (tetMap T t).continuous)) =
      Path.Homotopic.Quotient.mk (((straightPath p q).trans (straightPath q r)).map
        (tetMap T t).continuous)
  rw [Path.map_trans]

/-- The point glued to a point of a side. -/
def glueImage (t : T.Tet) (b : Fin 4) (p : truncatedTetrahedron (T.ideal t))
    (hp : (p : Fin 4 → ℝ) b = 0) : truncatedTetrahedron (T.ideal (T.neighbourSide t b).1) :=
  ⟨(p : Fin 4 → ℝ) ∘ (T.gluingPerm t b).symm,
    ⟨fun _ => p.2.1.1 _, by rw [← p.2.1.2]; exact Equiv.sum_comp _ _⟩, fun i hi => by
      obtain ⟨a, rfl⟩ := (T.gluingPerm t b).surjective i
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      rcases eq_or_ne a b with rfl | hab
      · rw [hp]
        norm_num
      · refine p.2.2 a ?_
        obtain ⟨f, s, h⟩ := T.exists_side_eq (t, b)
        obtain ⟨rfl, rfl⟩ : (T.side (f, s)).1 = t ∧ (T.side (f, s)).2 = b := by simp [h]
        cases s
        · rw [T.neighbourSide_side_false, T.gluingPerm_side_false] at hi
          exact (T.ideal_perm f a hab).1 hi
        · rw [T.neighbourSide_side_true, T.gluingPerm_side_true] at hi
          have hne : (T.perm f).symm a ≠ (T.side (f, false)).2 := fun e =>
            hab (by rw [← T.perm_apex, ← e, Equiv.apply_symm_apply])
          have := (T.ideal_perm f _ hne).2 hi
          rwa [Equiv.apply_symm_apply] at this⟩

/-- Glued points are one point of the space. -/
theorem tetMap_glueImage (t : T.Tet) (b : Fin 4) (p : truncatedTetrahedron (T.ideal t))
    (hp : (p : Fin 4 → ℝ) b = 0) :
    tetMap T t p = tetMap T (T.neighbourSide t b).1 (glueImage T t b p hp) := by
  refine congrArg T.homeo ?_
  obtain ⟨f, s, h⟩ := T.exists_side_eq (t, b)
  obtain ⟨rfl, rfl⟩ : (T.side (f, s)).1 = t ∧ (T.side (f, s)).2 = b := by simp [h]
  cases s
  · exact Quot.sound ⟨f, rfl, hp, congrArg Prod.fst (T.neighbourSide_side_false f), by
      simp [glueImage, T.gluingPerm_side_false]⟩
  · refine (Quot.sound ⟨f, congrArg Prod.fst (T.neighbourSide_side_true f), ?_, rfl, ?_⟩).symm
    · show (p : Fin 4 → ℝ) ((T.gluingPerm _ _).symm _) = 0
      rw [T.gluingPerm_side_true, Equiv.symm_symm, T.perm_apex, hp]
    · funext i
      simp [glueImage, T.gluingPerm_side_true]

/-- A point with the coordinates of a glued point gives the same point of the space. -/
theorem tetMap_eq_of_glued {t t' : T.Tet} {b : Fin 4} (e : t' = (T.neighbourSide t b).1)
    (p : truncatedTetrahedron (T.ideal t)) (hp : (p : Fin 4 → ℝ) b = 0)
    (q : truncatedTetrahedron (T.ideal t'))
    (hq : (q : Fin 4 → ℝ) = (p : Fin 4 → ℝ) ∘ (T.gluingPerm t b).symm) :
    tetMap T t p = tetMap T t' q := by
  subst e
  obtain rfl : q = glueImage T t b p hp := Subtype.ext hq
  exact tetMap_glueImage T t b p hp

variable {x₀ : M}

/-- The loop along the first class and back along the second, for classes with the same end. -/
def loopBetween {u v : M} (A : Path.Homotopic.Quotient x₀ u) (B : Path.Homotopic.Quotient x₀ v)
    (h : u = v) : FundamentalGroup M x₀ :=
  FundamentalGroup.fromPath (A.trans (B.cast rfl h).symm)

/-- A class with its end renamed gives the trivial loop with itself. -/
theorem loopBetween_cast {u v : M} (A : Path.Homotopic.Quotient x₀ v) (h : u = v) :
    loopBetween (A.cast rfl h) A h = 1 := by
  subst h
  simp only [loopBetween, Path.Homotopic.Quotient.cast_rfl_rfl,
    Path.Homotopic.Quotient.trans_symm]
  rfl

/-- Loops between compose, the right factor first. -/
theorem loopBetween_mul {u v w : M} (A : Path.Homotopic.Quotient x₀ u)
    (B : Path.Homotopic.Quotient x₀ v) (C : Path.Homotopic.Quotient x₀ w) (h : u = v) (h' : v = w) :
    loopBetween B C h' * loopBetween A B h = loopBetween A C (h.trans h') := by
  subst h h'
  simp only [loopBetween, Path.Homotopic.Quotient.cast_rfl_rfl, FundamentalGroup.mul_def]
  show (A.trans B.symm).trans (B.trans C.symm) = A.trans C.symm
  rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc B.symm,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

/-- The loop between a class and itself is trivial. -/
theorem loopBetween_self {u : M} (A : Path.Homotopic.Quotient x₀ u) :
    loopBetween A A rfl = 1 := by
  rw [← loopBetween_cast A rfl, Path.Homotopic.Quotient.cast_rfl_rfl]

/-- Exchanging the classes inverts the loop between them. -/
theorem loopBetween_symm {u v : M} (A : Path.Homotopic.Quotient x₀ u)
    (B : Path.Homotopic.Quotient x₀ v) (h : u = v) :
    loopBetween B A h.symm = (loopBetween A B h)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, loopBetween_mul, loopBetween_self]

/-- A loop does not depend on the names of the ends of its parts. -/
theorem loopBetween_cast_cast {u p a b : M} (Z : Path.Homotopic.Quotient u u)
    (B : Path.Homotopic.Quotient x₀ p) (hu : u = p) (hu' : u = p) (ha : a = u) (hb : b = u)
    (h : b = p) :
    loopBetween ((B.cast rfl hu).trans Z) (B.cast rfl hu') rfl =
      loopBetween (((B.cast rfl hu).cast rfl ha).trans (Z.cast ha hb)) B h := by
  subst ha hb hu
  simp only [Path.Homotopic.Quotient.cast_rfl_rfl]

/-- The loop between two classes continued by one class. -/
theorem loopBetween_trans_trans {u v u' v' : M} (A : Path.Homotopic.Quotient x₀ u)
    (B : Path.Homotopic.Quotient x₀ v) (h : u = v) (h' : u' = v')
    (S : Path.Homotopic.Quotient u u') (S' : Path.Homotopic.Quotient v v')
    (hS : S = S'.cast h h') :
    loopBetween (A.trans S) (B.trans S') h' = loopBetween A B h := by
  subst h h'
  rw [Path.Homotopic.Quotient.cast_rfl_rfl] at hS
  subst hS
  simp only [loopBetween, Path.Homotopic.Quotient.cast_rfl_rfl]
  have e : (B.trans S).symm = S.symm.trans B.symm := by
    induction B using Path.Homotopic.Quotient.ind with | mk B =>
    induction S using Path.Homotopic.Quotient.ind with | mk S =>
    simp only [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
      Path.trans_symm]
  rw [e, Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc S,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

/-- The centre of a truncated tetrahedron. -/
def centrePoint (t : T.Tet) : truncatedTetrahedron (T.ideal t) :=
  ⟨towardsSide 0 0, towardsSide_mem 0 0 _⟩

/-- The centre of a tetrahedron is the image of the centre of its truncated tetrahedron. -/
theorem tetMap_centrePoint (t : T.Tet) : tetMap T t (centrePoint T t) = T.centre t :=
  rfl

/-- The class from the base point to a point of a tetrahedron through its centre. -/
def toPoint (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t)) (t : T.Tet)
    (p : truncatedTetrahedron (T.ideal t)) : Path.Homotopic.Quotient x₀ (tetMap T t p) :=
  ((γ t).cast rfl (tetMap_centrePoint T t)).trans (tetSeg T t (centrePoint T t) p)

/-- Continuing to a point of the same tetrahedron. -/
theorem toPoint_trans_tetSeg (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t)) (t : T.Tet)
    (p q : truncatedTetrahedron (T.ideal t)) :
    (toPoint T γ t p).trans (tetSeg T t p q) = toPoint T γ t q := by
  rw [toPoint, toPoint, Path.Homotopic.Quotient.trans_assoc, tetSeg_trans]

/-- The classes between glued points on the two sides are equal. -/
theorem tetSeg_glueImage (t : T.Tet) (b : Fin 4) (p q : truncatedTetrahedron (T.ideal t))
    (hp : (p : Fin 4 → ℝ) b = 0) (hq : (q : Fin 4 → ℝ) b = 0) :
    tetSeg T t p q =
      (tetSeg T (T.neighbourSide t b).1 (glueImage T t b p hp) (glueImage T t b q hq)).cast
        (tetMap_glueImage T t b p hp) (tetMap_glueImage T t b q hq) := by
  show Path.Homotopic.Quotient.mk ((straightPath p q).map (tetMap T t).continuous) =
    (Path.Homotopic.Quotient.mk ((straightPath (glueImage T t b p hp) (glueImage T t b q hq)).map
      (tetMap T (T.neighbourSide t b).1).continuous)).cast _ _
  rw [← Path.Homotopic.Quotient.mk_cast]
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun s => ?_))
  have hs : (((straightPath p q) s : truncatedTetrahedron (T.ideal t)) : Fin 4 → ℝ) b = 0 := by
    show (1 - (s : ℝ)) * (p : Fin 4 → ℝ) b + (s : ℝ) * (q : Fin 4 → ℝ) b = 0
    rw [hp, hq]
    ring
  show tetMap T t _ = tetMap T (T.neighbourSide t b).1 _
  rw [tetMap_glueImage T t b _ hs]
  rfl

/-- **Independence of the point**: the loop between glued points is one for the whole side. -/
theorem loopBetween_trans_tetSeg_glue (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t))
    (t : T.Tet) (b : Fin 4) (p q : truncatedTetrahedron (T.ideal t))
    (hp : (p : Fin 4 → ℝ) b = 0) (hq : (q : Fin 4 → ℝ) b = 0) :
    loopBetween (toPoint T γ t q) (toPoint T γ (T.neighbourSide t b).1 (glueImage T t b q hq))
        (tetMap_glueImage T t b q hq) =
      loopBetween (toPoint T γ t p) (toPoint T γ (T.neighbourSide t b).1 (glueImage T t b p hp))
        (tetMap_glueImage T t b p hp) := by
  rw [← toPoint_trans_tetSeg T γ t p q,
    ← toPoint_trans_tetSeg T γ (T.neighbourSide t b).1 (glueImage T t b p hp)
      (glueImage T t b q hq)]
  exact loopBetween_trans_trans _ _ _ _ _ _ (tetSeg_glueImage T t b p q hp hq)

/-- The middle of a side. -/
def sideCentre (t : T.Tet) (a : Fin 4) : truncatedTetrahedron (T.ideal t) :=
  ⟨towardsSide a 1, towardsSide_mem a 1 _⟩

/-- The middle of a side lies on it. -/
theorem sideCentre_apply_self (t : T.Tet) (a : Fin 4) :
    (sideCentre T t a : Fin 4 → ℝ) a = 0 := by
  simp [sideCentre, towardsSide]

/-- The class to a middle of a side is that of the segment towards it. -/
theorem toPoint_sideCentre (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t)) (t : T.Tet)
    (a : Fin 4) :
    toPoint T γ t (sideCentre T t a) = (γ t).trans
      (Path.Homotopic.Quotient.mk
        { toContinuousMap := T.towardsSideMap t a
          source' := T.towardsSideMap_zero t a
          target' := rfl }) := by
  have hc : (⟨towardsSide a 0, towardsSide_mem a 0 _⟩ : truncatedTetrahedron (T.ideal t)) =
      centrePoint T t := Subtype.ext (by funext c; simp [centrePoint, towardsSide])
  let seg : Path (centrePoint T t) (sideCentre T t a) :=
    { toFun := fun s => ⟨towardsSide a s, towardsSide_mem a s _⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_pi fun b => ?_) _
        simp only [towardsSide]
        split_ifs <;> fun_prop
      source' := hc
      target' := rfl }
  rw [toPoint, ← map_eq_tetSeg T seg]
  generalize γ t = g
  induction g using Path.Homotopic.Quotient.ind with | mk g =>
  exact congrArg Path.Homotopic.Quotient.mk rfl

/-- **The loop through a face**: the loop between glued points of the two sides of a face is its
crossing loop. -/
theorem loopBetween_glue_eq_crossingLoop (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t))
    (f : T.Face) :
    loopBetween (toPoint T γ (T.side (f, false)).1 (sideCentre T _ (T.side (f, false)).2))
        (toPoint T γ (T.side (f, true)).1 (sideCentre T _ (T.side (f, true)).2))
        (T.towardsSideMap_one f) = T.crossingLoop γ f := by
  unfold loopBetween crossingLoop crossingPath
  rw [toPoint_sideCentre, toPoint_sideCentre,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  refine congrArg FundamentalGroup.fromPath ?_
  have key : ∀ {u v w w' : M} (A : Path.Homotopic.Quotient x₀ u)
      (B : Path.Homotopic.Quotient x₀ v) (S : Path.Homotopic.Quotient u w)
      (S' : Path.Homotopic.Quotient v w') (h : w = w'),
      (A.trans S).trans ((B.trans S').cast rfl h).symm =
        (A.trans (S.trans (S'.cast rfl h).symm)).trans B.symm := by
    intro u v w w' A B S S' h
    subst h
    simp only [Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.trans_assoc]
    congr 2
    induction B using Path.Homotopic.Quotient.ind with | mk B =>
    induction S' using Path.Homotopic.Quotient.ind with | mk S' =>
    simp only [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
      Path.trans_symm]
  exact key _ _ _ _ _

/-- The middles of glued sides are glued. -/
theorem glueImage_sideCentre (t : T.Tet) (b : Fin 4) :
    glueImage T t b (sideCentre T t b) (sideCentre_apply_self T t b) =
      sideCentre T (T.neighbourSide t b).1 (T.neighbourSide t b).2 := by
  refine Subtype.ext (funext fun c => ?_)
  obtain ⟨a, rfl⟩ := (T.gluingPerm t b).surjective c
  simp [glueImage, sideCentre, towardsSide, ← T.gluingPerm_apply_self]

/-- The classes to equal points give equal loops. -/
theorem loopBetween_toPoint_congr (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t)) {u : M}
    (A : Path.Homotopic.Quotient x₀ u) {t t' : T.Tet} (e : t = t')
    (p : truncatedTetrahedron (T.ideal t)) (q : truncatedTetrahedron (T.ideal t'))
    (hpq : (p : Fin 4 → ℝ) = q) (h : u = tetMap T t p) (h' : u = tetMap T t' q) :
    loopBetween A (toPoint T γ t p) h = loopBetween A (toPoint T γ t' q) h' := by
  subst e
  obtain rfl : p = q := Subtype.ext hpq
  rfl

end SpineCalculus.OneLoop

end
