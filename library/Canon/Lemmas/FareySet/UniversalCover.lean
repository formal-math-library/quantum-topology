/-
The covering of a triangulated surface glued from the lifted faces of its triangulation.
-/
import Canon.Lemmas.FareySet.Circular
import Canon.Lemmas.Surface.IdealRealization.TranslateCover

/-!
# The covering space glued from the lifted faces of an ideal triangulation

Let a group `G` act on a cyclically ordered set `C` of cusps, as the fundamental group of a
punctured surface acts on its Farey set, and let `label` give an index to some pairs of cusps,
the lifts of the edges of an ideal triangulation.  Choose one lift `c0 f = (v, x, y)`, a triangle
of cusps, of every face `f` of the triangulation.  The lifted faces are then the translates
`g • c0 f`, and gluing one ideal triangle for every pair `(g, f)` along the sides that span the
same pair of cusps gives a space on which `G` acts by translation of the triangles.

This file shows that this space lies over the surface as in
`Surface.IdealRealization.IsTranslateCover`: if the side `k` of the lift `c0 f` spans a pair of
cusps whose index is the edge on which the side `k` of the face `f` lies, then the labelling of
the lifted faces lies over the labelling of the faces.  So the map that sends the triangle
`(g, f)` to the face `f` is the quotient map of a free, properly discontinuous action
(`Surface.IdealRealization.IsTranslateCover.isQuotientCoveringMap`), and the glued space is a
covering space of the surface with `G` as its group of deck transformations.

## Main definitions and statements

* `FareySet.cornerVertex`, `FareySet.cornerSide`: the vertices and the sides of a triangle of
  cusps.
* `FareySet.liftedSide G c0`: the labelling of the sides of the translates of the triangles
  `c0 f` by the pairs of cusps that they span.
* `FareySet.isTranslateCover_liftedSide`: the labelling of the lifted faces lies over the
  labelling of the faces.
-/

open Surface Surface.IdealRealization

namespace FareySet

variable {G C ι F : Type*}

/-- The vertex `k` of a triangle of cusps `p = (v, x, y)`: the cusps `v`, `x`, `y` for
`k = 0, 1, 2`. -/
def cornerVertex (p : C × C × C) (k : Fin 3) : C :=
  ![p.1, p.2.1, p.2.2] k

/-- The side `k` of a triangle of cusps: the pair of its vertices `k` and `k + 1`, so that the
sides `0, 1, 2` of `(v, x, y)` are `vx`, `xy`, `yv`. -/
def cornerSide (p : C × C × C) (k : Fin 3) : Sym2 C :=
  s(cornerVertex p k, cornerVertex p (k + 1))

section Action

variable [Group G] [MulAction G C]

/-- The vertices of a translate of a triangle of cusps are the translates of its vertices. -/
theorem cornerVertex_smul (g : G) (p : C × C × C) (k : Fin 3) :
    cornerVertex (g • p) k = g • cornerVertex p k := by
  fin_cases k <;> rfl

/-- The sides of a translate of a triangle of cusps are the translates of its sides. -/
theorem cornerSide_smul (g : G) (p : C × C × C) (k : Fin 3) :
    cornerSide (g • p) k = Sym2.map (fun x => g • x) (cornerSide p k) := by
  simp only [cornerSide, cornerVertex_smul, Sym2.map_mk]

variable (G) in
/-- The labelling of the sides of the translates of a family of triangles of cusps `c0 f`: the
side `k` of the copy `(g, f)`, which stands for the triangle `g • c0 f`, is labelled by the pair
of cusps that it spans.  Two sides are glued when they span the same pair. -/
def liftedSide (c0 : F → C × C × C) : G × F → Fin 3 → Sym2 C :=
  fun p k => cornerSide (p.1 • c0 p.2) k

/-- The label of a side of a translated copy is the translate of the label of that side. -/
theorem liftedSide_mul (c0 : F → C × C × C) (g : G) (p : G × F) (k : Fin 3) :
    liftedSide G c0 (g * p.1, p.2) k = Sym2.map (fun x => g • x) (liftedSide G c0 p k) := by
  simp only [liftedSide, mul_smul, cornerSide_smul]

/-- The group acts on the space glued from the translates of a family of triangles of cusps, by
translation of the triangles. -/
instance instMulActionLiftedSide (c0 : F → C × C × C) :
    MulAction G (IdealRealization (liftedSide G c0)) :=
  translateAction fun g p q k l h => by rw [liftedSide_mul, liftedSide_mul, h]

/-- A translation carries the point of the copy `(h, f)` with given barycentric coordinates to
the point of the copy `(g * h, f)` with the same coordinates. -/
@[simp]
theorem smul_mk_liftedSide (c0 : F → C × C × C) (g : G) (p : G × F) (x : idealTriangle) :
    g • mk (liftedSide G c0) p x = mk (liftedSide G c0) (g * p.1, p.2) x :=
  rfl

end Action

section Cover

variable [Group G] [MulAction G C] [CircularOrder C] [IsFareyAction G C]
  {label : Sym2 C → Option ι}

/-- The labelling of the lifted faces of a triangulation lies over the labelling of its faces.
Here the pairs of cusps with an index are permuted by the group, two pairs with the same index
are translates of each other, the two cusps of a pair with an index are distinct, and the side
`k` of the chosen lift `c0 f` of the face `f` spans a pair whose index is the edge `side f k`. -/
theorem isTranslateCover_liftedSide
    (label_smul : ∀ (g : G) (s : Sym2 C), label (Sym2.map (fun x => g • x) s) = label s)
    (exists_smul_eq : ∀ (s t : Sym2 C) (i : ι), label s = some i → label t = some i →
      ∃ g : G, Sym2.map (fun x => g • x) s = t)
    (label_eq_none_of_isDiag : ∀ s : Sym2 C, s.IsDiag → label s = none)
    {side : F → Fin 3 → ι} {c0 : F → C × C × C}
    (hc0 : ∀ f k, label (cornerSide (c0 f) k) = some (side f k)) :
    IsTranslateCover side (liftedSide G c0) where
  side_eq p q k l h := by
    have hp : label (liftedSide G c0 p k) = some (side p.2 k) := by
      rw [liftedSide, cornerSide_smul, label_smul, hc0]
    have hq : label (liftedSide G c0 q l) = some (side q.2 l) := by
      rw [liftedSide, cornerSide_smul, label_smul, hc0]
    rw [h, hq] at hp
    exact (Option.some.inj hp).symm
  eq_of_side_eq g h f k e := by
    have hdiag : ¬ (cornerSide (c0 f) k).IsDiag := fun hd => by
      have := label_eq_none_of_isDiag _ hd
      rw [hc0] at this
      exact Option.some_ne_none _ this
    have e' : Sym2.map (fun x => (h⁻¹ * g) • x) (cornerSide (c0 f) k) = cornerSide (c0 f) k := by
      have e1 := congrArg (Sym2.map fun x => h⁻¹ • x) e
      simp only [liftedSide, cornerSide_smul, Sym2.map_map, Function.comp_def, inv_smul_smul,
        Sym2.map_id', id] at e1
      simpa only [mul_smul] using e1
    exact inv_mul_eq_one.1 (eq_one_of_map_smul_eq hdiag e') |>.symm
  exists_side_eq f f' k l _ hs := by
    obtain ⟨g, hg⟩ := exists_smul_eq (cornerSide (c0 f') l) (cornerSide (c0 f) k) (side f k)
      (by rw [hc0, hs]) (hc0 f k)
    exact ⟨g, by simp only [liftedSide, one_smul, cornerSide_smul, hg]⟩

end Cover

end FareySet
