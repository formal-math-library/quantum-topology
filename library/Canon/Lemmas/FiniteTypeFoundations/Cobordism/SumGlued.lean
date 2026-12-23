/-
The manifold glued from two cobordisms along facing sides, with its boundary parametrised.
-/
import Canon.Lemmas.FiniteTypeFoundations.Cobordism.SumBoundary
import Canon.Lemmas.FiniteTypeFoundations.StandardSurface
import Canon.Lemmas.FiniteTypeFoundations.Topology.SeamHomology

/-!
# The underlying manifold of a sum along the side

Gluing the right face of the side of `M` to the left face of the side of `N` gives a compact
connected 3-manifold whose boundary is parametrised by the model surface of the sum, through the
two cut pieces.

## Main results

* `FiniteTypeFoundations.Cobordism.exists_sumGlued`.
-/

open Set Topology TopManifold

noncomputable section

namespace FiniteTypeFoundations.Cobordism

variable {g f h k : ℕ}

/-- A cut piece is compact. -/
theorem compactSpace_cutPiece {σ : ℝ} : CompactSpace (CutPiece g f σ) := by
  have hs : IsCompact sideFaces := by
    have hcl : IsClosed sideFaces :=
      IsClosed.inter (s₁ := {q : Space | max |q 0| |q 1| = 1}) (s₂ := {q : Space | |q 2| ≤ 1})
        (isClosed_eq (by fun_prop) continuous_const) (isClosed_le (by fun_prop) continuous_const)
    refine Metric.isCompact_of_isClosed_isBounded hcl
      ((Metric.isBounded_closedBall (x := (0 : Space)) (r := 3)).subset fun q hq => ?_)
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [abs_le.1 ((le_max_left _ _).trans hq.1.le),
      abs_le.1 ((le_max_right _ _).trans hq.1.le), abs_le.1 hq.2]
  have := isCompact_iff_compactSpace.1 hs
  have : CompactSpace (cutSide σ) := isCompact_iff_compactSpace.1
    (((isClosed_eq (by fun_prop) continuous_const).union
      (isClosed_eq (by fun_prop) continuous_const)).isCompact)
  infer_instance

/-- The points of a face are given by their two signed coordinates. -/
theorem exists_signedUnit (y : Icc (-1 : ℝ) 1) : ∃ t, signedUnit t = y :=
  ⟨⟨((y : ℝ) + 1) / 2, by constructor <;> linarith [y.2.1, y.2.2]⟩, Subtype.ext (by
    show 2 * (((y : ℝ) + 1) / 2) - 1 = y
    ring)⟩

/-- The boundary outside the inside of a face is the image of the cut piece. -/
theorem diff_faceMap_interior (M : Cobordism g f) (b : Bool) :
    TopManifold.boundary 3 M.carrier \ M.faceMap b '' (boundary 2 (unitInterval × unitInterval))ᶜ =
      M.param '' range (cutIncl g f (faceSign b)) := by
  have hσ : |faceSign b| = 1 := by cases b <;> simp [faceSign]
  rw [← show range M.param = TopManifold.boundary 3 M.carrier from M.range_param,
    range_cutIncl g f hσ]
  refine Set.ext fun u => ⟨?_, ?_⟩
  · rintro ⟨⟨p, rfl⟩, hu⟩
    refine ⟨p, fun ⟨h0, h1, h2⟩ => hu ?_, rfl⟩
    obtain ⟨t, ht⟩ := exists_signedUnit ⟨_, abs_le.1 h1.le⟩
    obtain ⟨t', ht'⟩ := exists_signedUnit ⟨_, abs_le.1 h2.le⟩
    refine ⟨(t, t'), fun hb => ?_, congrArg M.param (Subtype.ext ?_)⟩
    · rcases abs_eq_one_of_mem_boundary_unitSquare hb with e | e
      · rw [ht] at e; exact h1.ne e
      · rw [ht'] at e; exact h2.ne e
    · show (face b (signedUnit t) (signedUnit t') : Space) = p
      rw [face_coe, ht, ht']
      exact space_ext h0.symm rfl rfl
  · rintro ⟨p, hp, rfl⟩
    refine ⟨⟨p, rfl⟩, fun ⟨t, ht, e⟩ => hp ?_⟩
    obtain ⟨a1, a2⟩ := abs_lt_one_of_notMem_boundary_unitSquare ht
    have e' : (face b (signedUnit t.1) (signedUnit t.2) : Space) = p :=
      congrArg Subtype.val (M.isEmbedding_param.injective e)
    rw [face_coe] at e'
    rw [← e']
    exact ⟨rfl, a1, a2⟩

/-- **The glued manifold of a sum.**  It is covered by embedded copies of `M` and `N` meeting
exactly in the seam faces, and its boundary is parametrised by the model surface of the sum as
prescribed by the parametrisations of `M` and `N`. -/
theorem exists_sumGlued (M : Cobordism g f) (N : Cobordism h k) :
    ∃ (P : Type) (_ : TopologicalSpace P) (i : C(M.carrier, P)) (j : C(N.carrier, P))
      (m : C(modelSurface (g + h) (f + k), P)),
      IsSeamGluing (M.faceMap true) (N.faceMap false) i j ∧
      IsTopologicalManifold 3 P ∧ CompactSpace P ∧ ConnectedSpace P ∧
      IsEmbedding m ∧ range m = manifoldBoundary 3 P ∧
      (∀ a b, i a = j b ↔ ∃ y z, a = M.side (rightFace y z) ∧ b = N.side (leftFace y z)) ∧
      (∀ a, m (cutLeft g f h k a) = i (M.param (cutIncl g f 1 a))) ∧
      ∀ a, m (cutRight g f h k a) = j (N.param (cutIncl h k (-1) a)) := by
  obtain ⟨P, _, i, j, hP⟩ :=
    exists_isSeamGluing (M.isSeamSide_faceMap true) (N.isSeamSide_faceMap false)
  have hmeet : ∀ a b, i a = j b ↔
      ∃ y z, a = M.side (rightFace y z) ∧ b = N.side (leftFace y z) := by
    refine fun a b => ⟨fun e => ?_, ?_⟩
    · obtain ⟨t, ha, hb⟩ := hP.meet a b e
      exact ⟨signedUnit t.1, signedUnit t.2, ha, hb⟩
    · rintro ⟨y, z, rfl, rfl⟩
      obtain ⟨t, rfl⟩ := exists_signedUnit y
      obtain ⟨t', rfl⟩ := exists_signedUnit z
      exact hP.glue (t, t')
  have := M.compactSpace
  have := N.compactSpace
  have := M.connectedSpace
  have := N.connectedSpace
  have := hP.t2Space
  have := hP.compactSpace
  have hM : CompactSpace (CutPiece g f 1) := compactSpace_cutPiece
  obtain ⟨m, hm⟩ : ∃ m : C(modelSurface (g + h) (f + k), P),
      (∀ a, m (cutLeft g f h k a) = i (M.param (cutIncl g f 1 a))) ∧
      ∀ a, m (cutRight g f h k a) = j (N.param (cutIncl h k (-1) a)) := by
    have hN : CompactSpace (CutPiece h k (-1)) := compactSpace_cutPiece
    let u : CutPiece g f 1 ⊕ CutPiece h k (-1) → modelSurface (g + h) (f + k) :=
      Sum.elim (cutLeft g f h k) (cutRight g f h k)
    have huc : Continuous u :=
      (cutLeft g f h k).continuous.sumElim (cutRight g f h k).continuous
    have hus : Function.Surjective u := fun p => by
      rcases (range_cutLeft_union_range_cutRight g f h k).symm.subset (mem_univ p) with
        ⟨a, rfl⟩ | ⟨a, rfl⟩
      exacts [⟨Sum.inl a, rfl⟩, ⟨Sum.inr a, rfl⟩]
    let q : C(CutPiece g f 1 ⊕ CutPiece h k (-1), modelSurface (g + h) (f + k)) := ⟨u, huc⟩
    have hq : IsQuotientMap q := huc.isClosedMap.isQuotientMap huc hus
    let v : C(CutPiece g f 1 ⊕ CutPiece h k (-1), P) :=
      ⟨Sum.elim (fun a => i (M.param (cutIncl g f 1 a)))
        (fun a => j (N.param (cutIncl h k (-1) a))),
        ((i.comp M.param).comp (cutIncl g f 1)).continuous.sumElim
          ((j.comp N.param).comp (cutIncl h k (-1))).continuous⟩
    have hf : Function.FactorsThrough v q := by
      rintro (a | a) (b | b) e <;> simp only [q, ContinuousMap.coe_mk, u, Sum.elim_inl,
        Sum.elim_inr] at e <;> simp only [v, ContinuousMap.coe_mk, Sum.elim_inl, Sum.elim_inr]
      · rw [(cutLeft_eq_iff a b).1 e]
      · obtain ⟨y, z, ea, eb⟩ := (cutLeft_eq_cutRight_iff a b).1 e
        exact (hmeet _ _).2 ⟨y, z, congrArg M.param ea, congrArg N.param eb⟩
      · obtain ⟨y, z, ea, eb⟩ := (cutLeft_eq_cutRight_iff b a).1 e.symm
        exact ((hmeet _ _).2 ⟨y, z, congrArg M.param ea, congrArg N.param eb⟩).symm
      · rw [(cutRight_eq_iff a b).1 e]
    exact ⟨hq.lift v hf, fun a => DFunLike.congr_fun (hq.lift_comp v hf) (Sum.inl a),
      fun a => DFunLike.congr_fun (hq.lift_comp v hf) (Sum.inr a)⟩
  have hinj : Function.Injective m := fun p p' e => by
    rcases (range_cutLeft_union_range_cutRight g f h k).symm.subset (mem_univ p) with
      ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases (range_cutLeft_union_range_cutRight g f h k).symm.subset (mem_univ p') with
      ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
    simp only [hm.1, hm.2] at e
    · exact (cutLeft_eq_iff a b).2
        (M.isEmbedding_param.injective (hP.injective_left e))
    · obtain ⟨y, z, ea, eb⟩ := (hmeet _ _).1 e
      exact (cutLeft_eq_cutRight_iff a b).2
        ⟨y, z, M.isEmbedding_param.injective ea, N.isEmbedding_param.injective eb⟩
    · obtain ⟨y, z, ea, eb⟩ := (hmeet _ _).1 e.symm
      exact ((cutLeft_eq_cutRight_iff b a).2
        ⟨y, z, M.isEmbedding_param.injective ea, N.isEmbedding_param.injective eb⟩).symm
    · exact (cutRight_eq_iff a b).2
        (N.isEmbedding_param.injective (hP.injective_right e))
  have hX := hP.isTopologicalManifold
  have : CompactSpace (modelSurface (g + h) (f + k)) := by
    have := compactSpace_cutPiece (g := g) (f := f) (σ := 1)
    have := compactSpace_cutPiece (g := h) (f := k) (σ := -1)
    exact ⟨range_cutLeft_union_range_cutRight g f h k ▸
      (isCompact_range (cutLeft g f h k).continuous).union
        (isCompact_range (cutRight g f h k).continuous)⟩
  refine ⟨P, inferInstance, i, j, m, hP, hX.1, inferInstance, hP.connectedSpace,
    (m.continuous.isClosedEmbedding hinj).isEmbedding, ?_, hmeet, hm.1, hm.2⟩
  show range m = TopManifold.boundary 3 P
  rw [hX.2, diff_faceMap_interior, diff_faceMap_interior]
  refine Set.ext fun z => ⟨?_, ?_⟩
  · rintro ⟨p, rfl⟩
    rcases (range_cutLeft_union_range_cutRight g f h k).symm.subset (mem_univ p) with
      ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact Or.inl ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, (hm.1 a).symm⟩
    · exact Or.inr ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, (hm.2 a).symm⟩
  · rintro (⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, rfl⟩ | ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, rfl⟩)
    · exact ⟨_, hm.1 a⟩
    · exact ⟨_, hm.2 a⟩

end FiniteTypeFoundations.Cobordism

end
