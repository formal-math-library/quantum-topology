import Canon.Bordism.Higher.Stable
import Canon.Lemmas.Bordism.Higher.Box
import Canon.Lemmas.Tangle.Higher.EmptyFibre
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# The component of the empty bordism of dimension zero

A family of bordisms of dimension zero with one empty fibre is empty.  So, in every level of the
space of bordisms of dimension zero embedded in `ℝ^∞ × ℝ^d`, being empty is constant along
edges: the empty bordisms are a union of path components, and no bordism with a point lies in
the path component of an empty one.

## Main definitions

* `HigherBord.PBord.emptyVertex n d K`: the empty bordism with unit intervals, a vertex of the
  level `K` of the space of `n`-dimensional bordisms.
* `HigherBord.PBord.boxVertex I`: the open box spanned by intervals `I`, embedded in
  `ℝ^0 × ℝ^d`, a vertex of the space of `d`-dimensional bordisms; for `d = 0` it is the point.

## Main results

* `HigherBord.PBord.total_eq_empty_iff_of_edge`: the two ends of an edge of the space of
  bordisms of dimension zero are both empty or both not empty.
* `HigherBord.PBord.mk_ne_mk_of_total_eq_empty`: an empty bordism of dimension zero and one
  with a point lie in different path components.
-/

open CategoryTheory Opposite Simplicial

namespace HigherBord

variable {n d l m : ℕ} {k : Fin d → ℕ}

/-- A family of bordisms of dimension zero embedded in `ℝ^∞ × ℝ^d` whose pullback along a map of
vertex sets, a vertex or a face say, is empty is itself empty. -/
theorem StablePBordSimplex.eq_empty_of_spatial_eq_empty (f : Fin (m + 1) → Fin (l + 1))
    (p : StablePBordSimplex 0 d k l) (h : (p.spatial f).1.2 = ∅) : p.1.2 = ∅ := by
  obtain ⟨r, σ, -, hM⟩ := p.2
  have hσ : σ.M = ∅ := by
    refine σ.M_eq_empty_of_forall_ne (ExtSimplex.map f (ExtSimplex.vertex 0)) fun x hx hxs => ?_
    have hmem : ((extendZero r x.1, x.2.1, ExtSimplex.vertex 0) : TotalInf d m) ∈
        (p.spatial f).1.2 := by
      change TotalInf.map f (extendZero r x.1, x.2.1, ExtSimplex.vertex 0) ∈ p.1.2
      rw [← hM]
      exact ⟨x, hx, Prod.ext rfl (Prod.ext rfl hxs)⟩
    rw [h] at hmem
    exact hmem
  rw [← hM, hσ, Set.image_empty]

namespace PBord

variable {K : (Fin d → SimplexCategory)ᵒᵖ}

/-- The total space of a face of a simplex of the space of bordisms is the preimage of the total
space of the simplex. -/
theorem total_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (p : ((PBord n d).obj K).obj L) :
    total (((PBord n d).obj K).map f p) = TotalInf.map f.unop.toOrderHom ⁻¹' total p :=
  rfl

/-- A simplex of the space of bordisms of dimension zero one of whose faces is empty is
empty. -/
theorem total_eq_empty_of_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (p : ((PBord 0 d).obj K).obj L) (h : total (((PBord 0 d).obj K).map f p) = ∅) :
    total p = ∅ :=
  StablePBordSimplex.eq_empty_of_spatial_eq_empty f.unop.toOrderHom p h

/-- The two ends of an edge of the space of bordisms of dimension zero are both empty or both
not empty. -/
theorem total_eq_empty_iff_of_edge {x y : ((PBord 0 d).obj K) _⦋0⦌} (e : SSet.Edge x y) :
    total x = ∅ ↔ total y = ∅ := by
  have key : ∀ i : Fin 2, total (((PBord 0 d).obj K).δ i e.edge) = ∅ ↔ total e.edge = ∅ :=
    fun i => ⟨total_eq_empty_of_map _ _,
      fun h => (total_map _ _).trans (by rw [h, Set.preimage_empty])⟩
  have hx := key 1
  have hy := key 0
  rw [e.src_eq] at hx
  rw [e.tgt_eq] at hy
  rw [hx, hy]

/-- In the space of bordisms of dimension zero, an empty bordism and a bordism with a point lie
in different path components. -/
theorem mk_ne_mk_of_total_eq_empty {x y : ((PBord 0 d).obj K) _⦋0⦌} (hx : total x = ∅)
    (hy : (total y).Nonempty) : SSet.π₀.mk x ≠ SSet.π₀.mk y := by
  intro h
  have h' := congrArg (SSet.π₀.lift (fun z : ((PBord 0 d).obj K) _⦋0⦌ => total z = ∅)
    fun _ _ e => propext (total_eq_empty_iff_of_edge e)) h
  simp only [SSet.π₀.lift_mk] at h'
  exact hy.ne_empty (h'.mp hx)

/-- The empty bordism with the unit interval in every direction, a vertex of the level `K` of
the space of `n`-dimensional bordisms embedded in `ℝ^∞ × ℝ^d`. -/
def emptyVertex (n d : ℕ) (K : (Fin d → SimplexCategory)ᵒᵖ) : ((PBord n d).obj K) _⦋0⦌ :=
  ⟨(fun i => IntSimplex.unitFamily (K.unop i).len 0, ∅),
    ⟨0, PBordSimplex.empty 0 n fun i => IntSimplex.unitFamily (K.unop i).len 0, rfl,
      Set.image_empty _⟩⟩

/-- The empty bordism has no point. -/
@[simp]
theorem total_emptyVertex (n d : ℕ) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    total (emptyVertex n d K) = ∅ :=
  rfl

/-- The open box spanned by the intervals `I`, embedded in `ℝ^0 × ℝ^d`, as a vertex of the level
`K` of the space of `d`-dimensional bordisms embedded in `ℝ^∞ × ℝ^d`. For `d = 0` it is the
point. -/
def boxVertex (I : ∀ i : Fin d, IntSimplex (K.unop i).len 0) : ((PBord d d).obj K) _⦋0⦌ :=
  ⟨(I, Total.toInf '' (PBordSimplex.box I).M), ⟨0, PBordSimplex.box I, rfl, rfl⟩⟩

/-- The points of the box vertex are the points over the origin of `ℝ^∞` whose box coordinates
lie in the open box. -/
theorem mem_total_boxVertex (I : ∀ i : Fin d, IntSimplex (K.unop i).len 0) (y : TotalInf d 0) :
    y ∈ total (boxVertex I) ↔ y.1 = 0 ∧ y.2 ∈ boxFamily I := by
  change y ∈ Total.toInf '' (Prod.snd ⁻¹' boxFamily I) ↔ _
  rw [Total.toInf_image_zero]
  rfl

/-- Without any box direction the box vertex is one point: its total space is the origin of
`ℝ^∞`. -/
theorem total_boxVertex_zero {K : (Fin 0 → SimplexCategory)ᵒᵖ}
    (I : ∀ i : Fin 0, IntSimplex (K.unop i).len 0) :
    total (boxVertex I) = {y | y.1 = 0} := by
  ext y
  rw [mem_total_boxVertex]
  exact ⟨fun h => h.1, fun h => ⟨h, fun i => i.elim0⟩⟩

/-- Without any box direction the box vertex is not empty. -/
theorem total_boxVertex_zero_nonempty {K : (Fin 0 → SimplexCategory)ᵒᵖ}
    (I : ∀ i : Fin 0, IntSimplex (K.unop i).len 0) : (total (boxVertex I)).Nonempty :=
  ⟨(0, fun i => i.elim0, ExtSimplex.vertex 0), by rw [total_boxVertex_zero]; rfl⟩

end PBord

end HigherBord
