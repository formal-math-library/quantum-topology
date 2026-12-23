/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.HigherCat.Core
import Canon.Lemmas.Bordism.ExtendedSimplexGeometry
import Canon.Lemmas.Bordism.Higher.FramedPoint

/-!
# The point of the bordism categories does not depend on the box

The point with the structure of a frame is an open unit cube.  Every other open box with the
structure of the same frame lies in the same path component of the space of objects.

* `HigherBord.PBordStrGamma.exists_edge_point`
-/

open CategoryTheory Bundle HigherCat Simplicial

namespace HigherBord

/-- A family of intervals from `[0, 1]` to `[a, b]`, over the line of which the extended `1`-simplex
consists. -/
noncomputable def IntSimplex.toInterval {a b : ℝ} (h : a < b) : IntSimplex 0 1 where
  a _ s := s.1 1 * a
  b _ s := s.1 1 * a + (s.1 0 * s.1 0 + s.1 1 * s.1 1 * (b - a))
  smooth_a _ := (ExtSimplex.isSmooth_coord 1).mul (ExtSimplex.isSmooth_const a)
  smooth_b _ := ((ExtSimplex.isSmooth_coord 1).mul (ExtSimplex.isSmooth_const a)).add
    (((ExtSimplex.isSmooth_coord 0).mul (ExtSimplex.isSmooth_coord 0)).add
      (((ExtSimplex.isSmooth_coord 1).mul (ExtSimplex.isSmooth_coord 1)).mul
        (ExtSimplex.isSmooth_const (b - a))))
  lt _ s := by
    have h1 : s.1 0 + s.1 1 = 1 := (Fin.sum_univ_two _).symm.trans s.2
    have h2 := sub_pos.2 h
    refine lt_add_of_pos_right _ ?_
    rcases eq_or_ne (s.1 1) 0 with h0 | h0
    · rw [h0, add_zero] at h1
      simp [h0, h1]
    · have := mul_pos (mul_self_pos.2 h0) h2
      nlinarith [mul_self_nonneg (s.1 0)]
  a_mono _ _ _ _ := le_rfl
  b_mono _ _ _ _ := le_rfl

variable {n : ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-- **The choice of the box.**  Let an object of the bordisms with an `(X, E)`-structure be the open
box of its intervals, with the structure of the frame `b` over `x`.  Then an edge of the space of
objects joins it to the point with the structure of that frame. -/
theorem PBordStrGamma.exists_edge_point {x : X} {b : OrthonormalBasis (Fin n) ℝ (E x)}
    {p : NUpleSimplicialSpace.Obj ((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj (1 : ℕ))}
    (hp : ∀ z, z ∈ p.1.2 0 ↔ z.1.1.1 = 0 ∧ (∀ i, (p.1.1 i).a 0 z.1.1.2.2 < z.1.1.2.1 i ∧
      z.1.1.2.1 i < (p.1.1 i).b 0 z.1.1.2.2) ∧ z.1.2.1 = 0 ∧ z.2 = ⟨x, ∑ i, z.1.2.2 i • b i⟩) :
    ∃ e : (NUpleSimplicialSpace.core
        ((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj (1 : ℕ))) _⦋1⦌,
      (NUpleSimplicialSpace.core
          ((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj (1 : ℕ))).δ 1 e =
            PBordStrGamma.point x b ∧
        (NUpleSimplicialSpace.core
          ((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj (1 : ℕ))).δ 0 e = p := by
  have hv (j k : Fin 2) (s : ExtSimplex 0) :
      (ExtSimplex.map (SimplexCategory.δ j).toOrderHom s).1 k =
        if k = j.succAbove 0 then 1 else 0 := by
    rw [ExtSimplex.eq_vertex_zero s, ExtSimplex.map_vertex]
    exact Pi.single_apply _ _ _
  have h10 (s : ExtSimplex 0) := (hv 1 0 s).trans (if_pos rfl)
  have h11 (s : ExtSimplex 0) := (hv 1 1 s).trans (if_neg (by decide))
  have h00 (s : ExtSimplex 0) := (hv 0 0 s).trans (if_neg (by decide))
  have h01 (s : ExtSimplex 0) := (hv 0 1 s).trans (if_pos rfl)
  let J (i : Fin n) : IntSimplex 0 1 := .toInterval ((p.1.1 i).lt 0 (ExtSimplex.vertex 0))
  let g : (Fin n → ℝ) ≃ₗ[ℝ] E x :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.trans b.repr.symm.toLinearEquiv
  have hJ0 : (fun i => (J i).spatial (SimplexCategory.δ (1 : Fin 2)).toOrderHom) =
      fun _ => IntSimplex.unitFamily 0 0 := by
    funext i
    refine IntSimplex.ext (funext₂ fun j s => ?_) (funext₂ fun j s => ?_)
    · change (ExtSimplex.map _ s).1 1 * _ = 0
      rw [h11, zero_mul]
    · change (ExtSimplex.map _ s).1 1 * _ + ((ExtSimplex.map _ s).1 0 * (ExtSimplex.map _ s).1 0 +
        (ExtSimplex.map _ s).1 1 * (ExtSimplex.map _ s).1 1 * _) = 1
      rw [h11, h10]
      ring
  have hJ1 : (fun i => (J i).spatial (SimplexCategory.δ (0 : Fin 2)).toOrderHom) = p.1.1 := by
    funext i
    refine IntSimplex.ext (funext₂ fun j s => ?_) (funext₂ fun j s => ?_) <;>
      obtain rfl := Fin.fin_one_eq_zero j
    · change (ExtSimplex.map _ s).1 1 * _ = _
      rw [h01, one_mul, ExtSimplex.eq_vertex_zero s]
    · change (ExtSimplex.map _ s).1 1 * _ + ((ExtSimplex.map _ s).1 0 * (ExtSimplex.map _ s).1 0 +
        (ExtSimplex.map _ s).1 1 * (ExtSimplex.map _ s).1 1 * _) = _
      rw [h01, h00, ExtSimplex.eq_vertex_zero s]
      ring
  let e : StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n 1 (fun _ => 0) 1 :=
    ⟨(J, fun _ => (StrSimplex.box J x g).graphInf), ⟨0, fun _ => ⟨_, rfl, rfl⟩⟩,
      Subsingleton.pairwise⟩
  refine ⟨e, Subtype.ext (Prod.ext hJ0 (funext fun β => ?_)),
    Subtype.ext (Prod.ext hJ1 (funext fun β => Set.ext fun z => ?_))⟩
  · exact (StrSimplex.preimage_graphInf_box _ J x g).trans
      (congrArg (fun K => (StrSimplex.box K x g).graphInf) hJ0)
  · obtain rfl := Fin.fin_one_eq_zero β
    refine (Set.ext_iff.1 ((StrSimplex.preimage_graphInf_box _ J x g).trans
      (congrArg (fun K => (StrSimplex.box K x g).graphInf) hJ1)) z).trans
      ((StrSimplex.mem_graphInf_box _ _ _ z).trans (Iff.trans ?_ (hp z).symm))
    have h : g z.1.2.2 = ∑ i, z.1.2.2 i • b i := (b.sum_repr_symm _).symm
    rw [h]
    rfl

end HigherBord
