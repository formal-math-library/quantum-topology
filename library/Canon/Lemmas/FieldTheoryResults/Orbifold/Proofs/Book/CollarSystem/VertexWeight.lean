/-
Systems under a pattern, and the room for a layer at one of its vertices.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.FlagCylinder

/-!
# Room for a layer at a vertex

A system in the cylinder lies under a pattern when its free faces at the upper end are the
triangles of the pattern.  The weight of a vertex of a pattern is a function on the surface, and
the cylinder under the graph of one minus half of it leaves room for a new vertex below that one.

## Main definitions

* `FieldTheoryResults.Orbifold.SurfacePattern.IsTop T face`: the pattern is the upper end of `T`.
* `FieldTheoryResults.Orbifold.SurfacePattern.cornerWeight x`: the weight of the vertex at `x`.
* `FieldTheoryResults.Orbifold.SurfacePattern.shrink x`: the cylinder moved under the graph.

## Main results

* `FieldTheoryResults.Orbifold.SurfacePattern.cornerWeight_tri`: the weight in a triangle.
* `FieldTheoryResults.Orbifold.SurfacePattern.isTop_flagCylinder`: the cylinder of the flags.
-/

open Set Function DefectTQFT
open scoped Manifold Topology
open Relation (EqvGen)

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- The point opposite a face has coordinate zero on it. -/
theorem coord_face_self {n : ℕ} (i : Fin (n + 2)) (q : stdSimplex ℝ (Fin (n + 1))) :
    stdSimplex.map i.succAbove q i = 0 :=
  stdSimplex.map_succAbove_apply_self i q

/-- The other coordinates on a face. -/
theorem coord_face {n : ℕ} (i : Fin (n + 2)) (q : stdSimplex ℝ (Fin (n + 1))) (l : Fin (n + 1)) :
    stdSimplex.map i.succAbove q (i.succAbove l) = q l :=
  stdSimplex.map_succAbove_apply i q l

/-- The top of the first piece is the triangle at height one. -/
theorem prism_top (q : stdSimplex ℝ (Fin 3)) :
    prismHeight (stdSimplex.map (pieceLabel 0) (stdSimplex.map (Fin.succAbove 3) q)) = 1 ∧
      prismBase (stdSimplex.map (pieceLabel 0) (stdSimplex.map (Fin.succAbove 3) q)) = q := by
  refine ⟨?_, Subtype.ext (funext fun r => ?_)⟩
  · have hq := stdSimplex.sum_eq_one q
    rw [Fin.sum_univ_three] at hq
    rw [prismHeight_map, Fin.sum_univ_four,
      show stdSimplex.map (Fin.succAbove (3 : Fin 4)) q 0 = q 0 from coord_face 3 q 0,
      show stdSimplex.map (Fin.succAbove (3 : Fin 4)) q 1 = q 1 from coord_face 3 q 1,
      show stdSimplex.map (Fin.succAbove (3 : Fin 4)) q 2 = q 2 from coord_face 3 q 2]
    simp [pieceLabel, hq]
  · show prismBase _ r = _
    rw [stdSimplex.map_comp_apply, prismBase, spanMap_map, Fin.sum_univ_three]
    show q 0 * labelCoord 0 r + q 1 * labelCoord 1 r + q 2 * labelCoord 2 r = q r
    fin_cases r <;> simp [labelCoord]

namespace SurfacePattern

variable {S : BordismB.ClosedOrientedManifold 2} (P : SurfacePattern S)

/-- The pattern is the upper end of a system in the cylinder: its triangles are free faces, in
their order and with their signs, and the other free faces are at height zero. -/
structure IsTop (T : TetraSystem (BordismB.cylinder S).carrier
    ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier))
    (face : Fin P.card → Fin T.card × Fin 4) : Prop where
  /-- The system is glued. -/
  isGlued : T.IsGlued
  /-- The faces of the triangles are different. -/
  injective : Injective face
  /-- They are free. -/
  mate_eq_none : ∀ i, T.mate (face i) = none
  /-- They are the triangles at height one. -/
  cell_apply : ∀ i q, T.cell (face i).1 (stdSimplex.map (face i).2.succAbove q) =
    cylinderLevel S (⟨1, right_mem_Icc.2 zero_le_one⟩, P.tri i q)
  /-- The dual strand leaves by them when the triangle is positive. -/
  outgoing_eq : ∀ i, T.outgoing (face i) = P.positive i
  /-- All other free faces are at height zero. -/
  eq_face_or : ∀ a, T.mate a = none → (∃ i, face i = a) ∨
    ∀ q, ((BordismB.cylinderDiffeomorph S
      (T.cell a.1 (stdSimplex.map a.2.succAbove q))).1 : ℝ) = 0

/-- The height and place of a point given by them. -/
theorem cylinderDiffeomorph_level (z : Icc (0 : ℝ) 1 × S.carrier) :
    BordismB.cylinderDiffeomorph S (cylinderLevel S z) = z :=
  (BordismB.cylinderDiffeomorph S).apply_symm_apply z

/-- The last face of the first piece over a triangle. -/
def flagTopFace (i : Fin P.card) : Fin P.flagCylinder.card × Fin 4 :=
  (finProdFinEquiv (i, 0), 3)

/-- **The pattern is the top of the cylinder of its flags.** -/
theorem isTop_flagCylinder : P.IsTop P.flagCylinder P.flagTopFace where
  isGlued := P.isGlued_flagCylinder
  injective i i' h := congrArg Prod.fst (finProdFinEquiv.injective (congrArg Prod.fst h))
  mate_eq_none i := P.mate_flagCylinder_eq_none_iff.2 (by decide)
  cell_apply i q := by
    refine congrArg (cylinderLevel S) ?_
    show ((⟨prismHeight _, _⟩ : Icc (0 : ℝ) 1), P.tri (finProdFinEquiv.symm _).1 (prismBase _)) = _
    simp only [flagTopFace, Equiv.symm_apply_apply, ContinuousMap.coe_mk]
    obtain ⟨h₁, h₂⟩ := prism_top q
    exact Prod.ext (Subtype.ext h₁) (congrArg (P.tri i) h₂)
  outgoing_eq i := by
    show (P.flagSign (finProdFinEquiv (i, 0)) == DualModel.isUpper 3) = _
    simp [flagSign, pieceAgrees, isUpper_eq]
  eq_face_or a ha := by
    obtain ⟨t, l⟩ := a
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective t
    have he := P.mate_flagCylinder_eq_none_iff.1 ha
    by_cases hu : (pieceLabel j l : ℕ) < 3
    · refine Or.inr fun q => ?_
      show ((BordismB.cylinderDiffeomorph S (P.flagCell _ _)).1 : ℝ) = 0
      simp only [flagCell, prismPoint, ContinuousMap.comp_apply, Equiv.symm_apply_apply,
        ContinuousMap.coe_mk, cylinderDiffeomorph_level, prismHeight_map]
      refine Finset.sum_eq_zero fun b _ => ?_
      rcases eq_or_ne b l with rfl | hne
      · rw [show stdSimplex.map b.succAbove q b = 0 from coord_face_self b q, ite_self]
      · exact if_neg (by simpa [hu] using endFace_labels j l he b hne)
    · refine Or.inl ⟨i, ?_⟩
      have h0 : ∀ (j : Fin 10) (l : Fin 4), isEndFace (j, l) = true →
          ¬(pieceLabel j l : ℕ) < 3 → j = 0 ∧ l = 3 := by decide
      obtain ⟨rfl, rfl⟩ := h0 j l he hu
      rfl

/-- All triangles as one map. -/
def triMap : C((Σ _ : Fin P.card, stdSimplex ℝ (Fin 3)), S.carrier) :=
  ⟨fun z => P.tri z.1 z.2, continuous_sigma fun i => (P.tri i).continuous⟩

/-- Each point of the surface is in a triangle, and the covering is a quotient map. -/
theorem isQuotientMap_tri : Topology.IsQuotientMap P.triMap :=
  Topology.IsQuotientMap.of_surjective_continuous
    (fun p => (P.surjective p).elim fun i h => h.elim fun z hz => ⟨⟨i, z⟩, hz⟩)
    P.triMap.continuous

open scoped Classical in
/-- The weight at `x` of a point of a triangle. -/
def cornerSum (x : S.carrier) (z : Fin P.card × stdSimplex ℝ (Fin 3)) : ℝ :=
  ∑ l, if P.tri z.1 (stdSimplex.vertex l) = x then z.2 l else 0

/-- The weight at `x` is the same on both sides of an edge. -/
theorem cornerSum_eq_of_step {x : S.carrier} {z z' : Fin P.card × stdSimplex ℝ (Fin 3)}
    (h : P.Step z z') : P.cornerSum x z = P.cornerSum x z' := by
  classical
  obtain ⟨k, q, hz, rfl⟩ := h
  simp only [cornerSum, hz]
  rw [Fin.sum_univ_succAbove _ k, Fin.sum_univ_succAbove _ (P.mate (z.1, k)).2,
    coord_face_self k q, coord_face_self (P.mate (z.1, k)).2 q]
  simp only [ite_self, zero_add, coord_face]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hv := P.tri_edge (z.1, k) (stdSimplex.vertex l)
  rw [stdSimplex.map_vertex, stdSimplex.map_vertex] at hv
  rw [hv]

/-- The weights at `x` on all triangles. -/
def cornerSums (x : S.carrier) : C((Σ _ : Fin P.card, stdSimplex ℝ (Fin 3)), ℝ) :=
  ⟨fun z => P.cornerSum x (z.1, z.2), continuous_sigma fun i => by
    classical
    exact continuous_finsetSum _ fun l _ => by
      by_cases h : P.tri i (stdSimplex.vertex l) = x
      · simp only [h, if_true]
        exact (continuous_apply l).comp continuous_subtype_val
      · simp only [h, if_false]
        exact continuous_const⟩

/-- The weights at `x` agree at equal points. -/
theorem factorsThrough_cornerSums (x : S.carrier) : FactorsThrough (P.cornerSums x) P.triMap := by
  intro z z' h
  suffices key : ∀ c d, EqvGen P.Step c d → P.cornerSum x c = P.cornerSum x d from
    key _ _ (P.eqvGen_step (x := (z.1, z.2)) (x' := (z'.1, z'.2)) h)
  intro c d hcd
  induction hcd with
  | rel a b hab => exact P.cornerSum_eq_of_step hab
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The weight at `x` of the corners at `x`. -/
def cornerWeight (x : S.carrier) : C(S.carrier, ℝ) :=
  P.isQuotientMap_tri.lift (P.cornerSums x) (P.factorsThrough_cornerSums x)

/-- The weight in a triangle. -/
theorem cornerWeight_tri (x : S.carrier) (i : Fin P.card) (z : stdSimplex ℝ (Fin 3)) :
    P.cornerWeight x (P.tri i z) = P.cornerSum x (i, z) :=
  DFunLike.congr_fun (P.isQuotientMap_tri.lift_comp (P.cornerSums x)
    (P.factorsThrough_cornerSums x)) ⟨i, z⟩

/-- In a triangle with a corner at `x` the weight is the coordinate of that corner. -/
theorem cornerWeight_of_corner {x : S.carrier} {i : Fin P.card} {k : Fin 3}
    (hk : P.tri i (stdSimplex.vertex k) = x) (z : stdSimplex ℝ (Fin 3)) :
    P.cornerWeight x (P.tri i z) = z k := by
  classical
  rw [cornerWeight_tri, cornerSum, Finset.sum_eq_single k (fun l _ hne => if_neg fun e =>
    hne (P.vertex_injective i (e.trans hk.symm))) fun h => absurd (Finset.mem_univ k) h, if_pos hk]

/-- A triangle with positive weight at `x` has a corner there. -/
theorem exists_corner_of_pos {x : S.carrier} {i : Fin P.card} {z : stdSimplex ℝ (Fin 3)}
    (h : P.cornerWeight x (P.tri i z) ≠ 0) : ∃ k, P.tri i (stdSimplex.vertex k) = x := by
  classical
  by_contra hne
  push Not at hne
  exact h (by rw [cornerWeight_tri, cornerSum]; exact Finset.sum_eq_zero fun l _ => if_neg (hne l))

/-- The weight lies between `0` and `1`. -/
theorem cornerWeight_mem (x p : S.carrier) : P.cornerWeight x p ∈ Icc (0 : ℝ) 1 := by
  classical
  obtain ⟨i, z, rfl⟩ := P.surjective p
  rw [cornerWeight_tri, cornerSum]
  refine ⟨Finset.sum_nonneg fun l _ => ?_,
    (Finset.sum_le_sum fun l _ => ?_).trans (stdSimplex.sum_eq_one z).le⟩
  · split_ifs <;> simp [stdSimplex.zero_le z l]
  · split_ifs <;> simp [stdSimplex.zero_le z l]

/-- The roof of the part left to the old system. -/
def roof (x p : S.carrier) : ℝ :=
  1 - P.cornerWeight x p / 2

/-- The roof lies between one half and one. -/
theorem roof_mem (x p : S.carrier) : P.roof x p ∈ Icc (1 / 2 : ℝ) 1 := by
  have h := P.cornerWeight_mem x p
  constructor <;> unfold roof <;> linarith [h.1, h.2]

/-- The cylinder moved under the roof. -/
def shrink (x : S.carrier) : C((BordismB.cylinder S).carrier, (BordismB.cylinder S).carrier) :=
  (cylinderLevel S).comp
    ⟨fun c => (⟨((BordismB.cylinderDiffeomorph S c).1 : ℝ) *
        P.roof x (BordismB.cylinderDiffeomorph S c).2,
      mul_nonneg (BordismB.cylinderDiffeomorph S c).1.2.1
        (le_trans (by norm_num) (P.roof_mem x _).1),
      mul_le_one₀ (BordismB.cylinderDiffeomorph S c).1.2.2
        (le_trans (by norm_num) (P.roof_mem x _).1) (P.roof_mem x _).2⟩,
        (BordismB.cylinderDiffeomorph S c).2),
      ((continuous_subtype_val.comp (BordismB.cylinderDiffeomorph S).continuous.fst).mul
        ((continuous_const.sub ((P.cornerWeight x).continuous.div_const 2)).comp
          (BordismB.cylinderDiffeomorph S).continuous.snd)).subtype_mk _ |>.prodMk
        (BordismB.cylinderDiffeomorph S).continuous.snd⟩

/-- The moved point has the scaled height over the same place. -/
theorem cylinderDiffeomorph_shrink (x : S.carrier) (c : (BordismB.cylinder S).carrier) :
    ((BordismB.cylinderDiffeomorph S (P.shrink x c)).1 : ℝ) =
        ((BordismB.cylinderDiffeomorph S c).1 : ℝ) *
          P.roof x (BordismB.cylinderDiffeomorph S c).2 ∧
      (BordismB.cylinderDiffeomorph S (P.shrink x c)).2 = (BordismB.cylinderDiffeomorph S c).2 := by
  rw [shrink, ContinuousMap.comp_apply, cylinderDiffeomorph_level]
  exact ⟨rfl, rfl⟩

/-- Moving under the roof is injective. -/
theorem shrink_injective (x : S.carrier) : Injective (P.shrink x) := fun c c' h => by
  obtain ⟨h₁, h₂⟩ := P.cylinderDiffeomorph_shrink x c
  obtain ⟨h₁', h₂'⟩ := P.cylinderDiffeomorph_shrink x c'
  rw [h] at h₁ h₂
  have hp := h₂.symm.trans h₂'
  have hs := h₁.symm.trans h₁'
  rw [hp] at hs
  have h0 : P.roof x (BordismB.cylinderDiffeomorph S c').2 ≠ 0 :=
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (P.roof_mem x _).1).ne'
  exact (BordismB.cylinderDiffeomorph S).injective
    (Prod.ext (Subtype.ext (mul_right_cancel₀ h0 hs)) hp)

end SurfacePattern

end FieldTheoryResults.Orbifold
