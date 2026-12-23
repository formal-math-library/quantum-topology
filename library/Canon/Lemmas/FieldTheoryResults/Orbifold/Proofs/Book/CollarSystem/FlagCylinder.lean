/-
The system of tetrahedra between a pattern of triangles and its barycentric subdivision.
-/
import Canon.Bordism.Cylinder
import Canon.Lemmas.Bordism.CylinderUnit
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.GluedSystem
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.PrismSides

/-!
# The cylinder between a pattern and its flags

The prisms over the triangles of a pattern make a system in the cylinder over the surface: its
free faces are the triangles of the pattern at the outgoing end, in their order, and the
triangles of the barycentric subdivision at the incoming end.

## Main definitions

* `FieldTheoryResults.Orbifold.cylinderLevel S`: the points of the cylinder.
* `FieldTheoryResults.Orbifold.SurfacePattern.flagCylinder`: the system.

## Main results

* `FieldTheoryResults.Orbifold.SurfacePattern.isGlued_flagCylinder`: it is glued.
* `FieldTheoryResults.Orbifold.SurfacePattern.mate_flagCylinder_eq_none_iff`: its free faces.
-/

open Set Function DefectTQFT
open scoped Manifold
open Relation (EqvGen)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {S : BordismB.ClosedOrientedManifold 2}

/-- The point of the cylinder with given height and place. -/
def cylinderLevel (S : BordismB.ClosedOrientedManifold 2) :
    C(Icc (0 : ℝ) 1 × S.carrier, (BordismB.cylinder S).carrier) :=
  ⟨(BordismB.cylinderDiffeomorph S).symm, (BordismB.cylinderDiffeomorph S).symm.continuous⟩

/-- The points of the cylinder are known by height and place. -/
theorem bijective_cylinderLevel : Bijective (cylinderLevel S) :=
  (BordismB.cylinderDiffeomorph S).symm.bijective

/-- The boundary of the cylinder consists of the levels `0` and `1`. -/
theorem cylinderLevel_mem_boundary_iff (s : Icc (0 : ℝ) 1) (x : S.carrier) :
    cylinderLevel S (s, x) ∈ (𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier ↔
      (s : ℝ) = 0 ∨ (s : ℝ) = 1 := by
  rw [(BordismB.cylinder S).boundary_eq, mem_union,
    BordismB.mem_inCollar_image_iff_of_cylinder (BordismB.cylinder S)
      (BordismB.cylinderDiffeomorph S) (fun _ => rfl),
    BordismB.mem_outCollar_image_iff_of_cylinder (BordismB.cylinder S)
      (BordismB.cylinderDiffeomorph S) (fun _ => rfl)]
  rfl

/-- A face on the two ends of the prism. -/
def isEndFace (a : Fin 10 × Fin 4) : Bool :=
  (innerMate a).isNone && !(a.2 == 3 && !(a.1 == 0))

/-- Where the weights above, or below, vanish on an open tetrahedron or face it is an end face. -/
theorem exists_endFace : ∀ (j : Fin 10) (up : Bool),
    (∃ a, isEndFace (j, a) = true ∧ decide ((pieceLabel j a : ℕ) < 3) = up) ∨
      ∃ a b, a ≠ b ∧ decide ((pieceLabel j a : ℕ) < 3) = up ∧
        decide ((pieceLabel j b : ℕ) < 3) = up := by
  decide

/-- The other labels of an end face are on the other end. -/
theorem endFace_labels : ∀ (j : Fin 10) (a : Fin 4), isEndFace (j, a) = true → ∀ b, b ≠ a →
    decide ((pieceLabel j b : ℕ) < 3) = !decide ((pieceLabel j a : ℕ) < 3) := by
  decide

/-- A face on a side avoids the opposite corner. -/
theorem labelHas_sideOpposite : ∀ j : Fin 10, j ≠ 0 → ∀ l : Fin 3,
    labelHas (pieceLabel j (Fin.succAbove 3 l)) (sideOpposite j) = false ∧
      innerMate (j, 3) = none := by
  decide

/-- The faces on which the dual strand goes up are the odd ones. -/
theorem isUpper_eq : ∀ j : Fin 4, DualModel.isUpper j = decide ((j : ℕ) % 2 = 1) := by
  decide

/-- The height of a point of one piece. -/
theorem prismHeight_map (j : Fin 10) (y : stdSimplex ℝ (Fin 4)) :
    prismHeight (stdSimplex.map (pieceLabel j) y) =
      ∑ a, if (pieceLabel j a : ℕ) < 3 then y a else 0 := by
  rw [prismHeight_eq_sum, ← Finset.sum_fiberwise Finset.univ (pieceLabel j) fun a =>
    if (pieceLabel j a : ℕ) < 3 then y a else 0]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  split_ifs with h
  · exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2, if_pos h]
  · exact (Finset.sum_eq_zero fun a ha => by rw [(Finset.mem_filter.1 ha).2, if_neg h]).symm

namespace SurfacePattern

variable (P : SurfacePattern S)

/-- Height and place of the weights on the labels in the prism over a triangle. -/
def prismPoint (i : Fin P.card) : C(stdSimplex ℝ (Fin 10), (BordismB.cylinder S).carrier) :=
  (cylinderLevel S).comp
    ⟨fun w => (⟨prismHeight w, prismHeight_mem w⟩, P.tri i (prismBase w)),
      (continuous_prismHeight.subtype_mk _).prodMk
        ((P.tri i).continuous.comp prismBase.continuous)⟩

/-- Equal points have equal heights and places. -/
theorem prismPoint_eq_iff {i i' : Fin P.card} {w w' : stdSimplex ℝ (Fin 10)} :
    P.prismPoint i w = P.prismPoint i' w' ↔
      prismHeight w = prismHeight w' ∧ P.tri i (prismBase w) = P.tri i' (prismBase w') := by
  refine bijective_cylinderLevel.injective.eq_iff.trans ?_
  simp [Prod.ext_iff]

/-- The tetrahedron of a piece. -/
def flagCell (t : Fin (P.card * 10)) : C(stdSimplex ℝ (Fin 4), (BordismB.cylinder S).carrier) :=
  (P.prismPoint (finProdFinEquiv.symm t).1).comp
    ⟨stdSimplex.map (pieceLabel (finProdFinEquiv.symm t).2), stdSimplex.continuous_map _⟩

/-- The sign of a piece. -/
def flagSign (t : Fin (P.card * 10)) : Bool :=
  P.positive (finProdFinEquiv.symm t).1 == pieceAgrees (finProdFinEquiv.symm t).2

/-- The gluing of the pieces. -/
def flagMate (a : Fin (P.card * 10) × Fin 4) : Option (Fin (P.card * 10) × Fin 4) :=
  match innerMate ((finProdFinEquiv.symm a.1).2, a.2) with
  | some b => some (finProdFinEquiv ((finProdFinEquiv.symm a.1).1, b.1), b.2)
  | none => if a.2 = 3 ∧ (finProdFinEquiv.symm a.1).2 ≠ 0 then
      some (finProdFinEquiv
        ((P.mate ((finProdFinEquiv.symm a.1).1, sideOpposite (finProdFinEquiv.symm a.1).2)).1,
          sidePiece (P.opposite
            ((finProdFinEquiv.symm a.1).1, sideOpposite (finProdFinEquiv.symm a.1).2))
            (finProdFinEquiv.symm a.1).2), 3)
    else none

/-- A glued face is glued inside the prism or across a side. -/
theorem flagMate_cases {i : Fin P.card} {j : Fin 10} {l : Fin 4}
    {b : Fin (P.card * 10) × Fin 4} (h : P.flagMate (finProdFinEquiv (i, j), l) = some b) :
    (∃ k, innerMate (j, l) = some k ∧ b = (finProdFinEquiv (i, k.1), k.2)) ∨
      (l = 3 ∧ j ≠ 0 ∧ b = (finProdFinEquiv ((P.mate (i, sideOpposite j)).1,
        sidePiece (P.opposite (i, sideOpposite j)) j), 3)) := by
  simp only [flagMate, Equiv.symm_apply_apply] at h
  split at h
  · exact Or.inl ⟨_, ‹_›, (Option.some.inj h).symm⟩
  · split_ifs at h with hl
    exact Or.inr ⟨hl.1, hl.2, (Option.some.inj h).symm⟩

/-- A face is free exactly when it is on an end. -/
theorem flagMate_eq_none_iff {i : Fin P.card} {j : Fin 10} {l : Fin 4} :
    P.flagMate (finProdFinEquiv (i, j), l) = none ↔ isEndFace (j, l) = true := by
  simp only [flagMate, Equiv.symm_apply_apply, isEndFace]
  split <;> simp_all
  tauto

/-- Across a side lies the piece with the moved labels. -/
theorem flagMate_side {i : Fin P.card} {j : Fin 10} (hj : j ≠ 0) :
    P.flagMate (finProdFinEquiv (i, j), 3) = some (finProdFinEquiv
      ((P.mate (i, sideOpposite j)).1, sidePiece (P.opposite (i, sideOpposite j)) j), 3) := by
  simp [flagMate, Equiv.symm_apply_apply, (labelHas_sideOpposite j hj 0).2, hj]

/-- A point of a side lies over the edge. -/
theorem prismBase_side {j : Fin 10} (hj : j ≠ 0) (q : stdSimplex ℝ (Fin 3)) :
    prismBase (stdSimplex.map (pieceLabel j) (stdSimplex.map (Fin.succAbove 3) q))
      (sideOpposite j) = 0 := by
  rw [stdSimplex.map_comp_apply, prismBase, spanMap_map]
  refine Finset.sum_eq_zero fun l _ => ?_
  show q l * labelCoord (pieceLabel j (Fin.succAbove 3 l)) (sideOpposite j) = 0
  rw [labelCoord_eq, (labelHas_sideOpposite j hj l).1]
  simp

/-- A point of a side has moved weights seen from the other piece. -/
theorem map_sidePiece (i : Fin P.card) {j : Fin 10} (hj : j ≠ 0) (q : stdSimplex ℝ (Fin 3)) :
    stdSimplex.map (pieceLabel (sidePiece (P.opposite (i, sideOpposite j)) j))
        (stdSimplex.map (Fin.succAbove 3) q) =
      stdSimplex.map (relabelPrism (P.opposite (i, sideOpposite j)))
        (stdSimplex.map (pieceLabel j) (stdSimplex.map (Fin.succAbove 3) q)) := by
  simp only [stdSimplex.map_comp_apply]
  refine congrArg (fun f => stdSimplex.map f q) (funext fun l => ?_)
  have h3 : (3 : Fin 4).succAbove l = l.castSucc :=
    (by decide : ∀ b : Fin 3, Fin.succAbove 3 b = b.castSucc) l
  simp only [comp_apply, h3]
  exact (sidePiece_spec j (P.mate (i, sideOpposite j)).2 hj).2.2.1 l

/-- The gluing is mutual. -/
theorem flagMate_symm (a b : Fin (P.card * 10) × Fin 4) (h : P.flagMate a = some b) :
    P.flagMate b = some a := by
  obtain ⟨t, l⟩ := a
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective t
  rcases P.flagMate_cases h with ⟨k, hk, rfl⟩ | ⟨rfl, hj, rfl⟩
  · simp [flagMate, Equiv.symm_apply_apply, innerMate_symm _ _ hk]
  · obtain ⟨h0, hopp, -, hback, -⟩ := sidePiece_spec j (P.mate (i, sideOpposite j)).2 hj
    simp only [SurfacePattern.opposite]
    rw [P.flagMate_side (i := _) h0, hopp, Prod.mk.eta, P.mate_mate]
    refine congrArg some (Prod.ext (congrArg finProdFinEquiv (Prod.ext rfl ?_)) rfl)
    show sidePiece (edgeTransfer _ (P.mate (P.mate (i, sideOpposite j))).2) _ = j
    rw [P.mate_mate]
    exact hback

/-- No face is glued to itself. -/
theorem flagMate_ne (a : Fin (P.card * 10) × Fin 4) : P.flagMate a ≠ some a := by
  obtain ⟨t, l⟩ := a
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective t
  intro h
  rcases P.flagMate_cases h with ⟨k, hk, e⟩ | ⟨rfl, hj, e⟩
  · simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at e
    exact innerMate_ne (j, l) (hk.trans (by rw [← Prod.mk.eta (p := k), ← e.1.2, ← e.2]))
  · simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at e
    obtain ⟨-, hopp, -, -, -⟩ := sidePiece_spec j (P.mate (i, sideOpposite j)).2 hj
    refine P.mate_ne (i, sideOpposite j) (Prod.ext e.1.1.symm ?_)
    have h₂ := congrArg sideOpposite e.1.2
    rw [SurfacePattern.opposite, hopp] at h₂
    exact h₂.symm

/-- Glued faces agree. -/
theorem flagCell_face (a b : Fin (P.card * 10) × Fin 4) (h : P.flagMate a = some b)
    (q : stdSimplex ℝ (Fin 3)) : P.flagCell a.1 (stdSimplex.map a.2.succAbove q) =
      P.flagCell b.1 (stdSimplex.map b.2.succAbove q) := by
  obtain ⟨t, l⟩ := a
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective t
  rcases P.flagMate_cases h with ⟨k, hk, rfl⟩ | ⟨rfl, hj, rfl⟩ <;>
    simp only [flagCell, ContinuousMap.comp_apply, Equiv.symm_apply_apply, ContinuousMap.coe_mk]
  · exact congrArg (P.prismPoint i) (map_pieceLabel_of_innerStep
      (z := (j, stdSimplex.map l.succAbove q)) (z' := (k.1, stdSimplex.map k.2.succAbove q))
      ⟨l, k.2, q, hk, rfl, rfl⟩)
  · rw [P.map_sidePiece i hj, P.prismPoint_eq_iff, prismHeight_relabelPrism,
      prismBase_relabelPrism]
    exact ⟨rfl, P.tri_eq_of_step (P.step_transfer (prismBase_side hj q))⟩

/-- The strand leaves one of two glued faces and enters the other. -/
theorem flagSign_direction (a b : Fin (P.card * 10) × Fin 4) (h : P.flagMate a = some b) :
    (P.flagSign a.1 == DualModel.isUpper a.2) = !(P.flagSign b.1 == DualModel.isUpper b.2) := by
  obtain ⟨t, l⟩ := a
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective t
  rcases P.flagMate_cases h with ⟨k, hk, rfl⟩ | ⟨rfl, hj, rfl⟩ <;>
    simp only [flagSign, Equiv.symm_apply_apply, isUpper_eq]
  · have h₁ := pieceAgrees_innerMate _ _ hk
    revert h₁
    generalize pieceAgrees j = A
    generalize pieceAgrees k.1 = A'
    generalize decide ((l : ℕ) % 2 = 1) = u
    generalize decide ((k.2 : ℕ) % 2 = 1) = u'
    generalize P.positive i = p
    revert A A' u u' p
    decide
  · obtain ⟨-, -, -, -, h₁⟩ := sidePiece_spec j (P.mate (i, sideOpposite j)).2 hj
    have h₂ := P.direction (i, sideOpposite j)
    simp only [SurfacePattern.opposite,
      show ∀ x : Fin 3, (x == 1) = decide (x = 1) from fun _ => rfl] at h₁ h₂ ⊢
    revert h₁ h₂
    generalize pieceAgrees j = A
    generalize pieceAgrees _ = A'
    generalize decide (sideOpposite j = 1) = u
    generalize decide ((P.mate (i, sideOpposite j)).2 = 1) = u'
    generalize P.positive i = p
    generalize P.positive _ = p'
    revert A A' u u' p p'
    decide

/-- Weights that agree on one triangle are joined. -/
theorem eqvGen_flag_local {i : Fin P.card} {j j' : Fin 10} {y y' : stdSimplex ℝ (Fin 4)}
    (h : stdSimplex.map (pieceLabel j) y = stdSimplex.map (pieceLabel j') y') :
    EqvGen (FaceStep P.flagMate) (finProdFinEquiv (i, j), y) (finProdFinEquiv (i, j'), y') := by
  suffices H : ∀ z z', EqvGen InnerStep z z' → EqvGen (FaceStep P.flagMate)
      (finProdFinEquiv (i, z.1), z.2) (finProdFinEquiv (i, z'.1), z'.2) from
    H _ _ (eqvGen_innerStep h)
  intro z z' hz
  induction hz with
  | rel c d hcd =>
    obtain ⟨a, b, q, hm, hc, hd⟩ := hcd
    refine EqvGen.rel _ _ ⟨a, b, q, ?_, hc, hd⟩
    simp [flagMate, Equiv.symm_apply_apply, hm]
  | refl c => exact EqvGen.refl _
  | symm c d _ ih => exact ih.symm
  | trans c d e _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂

/-- The weights of a point of a piece vanish off its labels. -/
theorem weight_support (j : Fin 10) (y : stdSimplex ℝ (Fin 4)) :
    ∀ l, (∀ a, pieceLabel j a ≠ l) → stdSimplex.map (pieceLabel j) y l = 0 :=
  fun _ hl => map_pieceLabel_eq_zero j y hl

/-- **Equal points are joined by the gluing.** -/
theorem eqvGen_flag (x x' : Fin (P.card * 10) × stdSimplex ℝ (Fin 4))
    (h : P.flagCell x.1 x.2 = P.flagCell x'.1 x'.2) : EqvGen (FaceStep P.flagMate) x x' := by
  suffices H : ∀ z z', EqvGen P.Step z z' → ∀ j y j' y',
      prismBase (stdSimplex.map (pieceLabel j) y) = z.2 →
      prismBase (stdSimplex.map (pieceLabel j') y') = z'.2 →
      prismHeight (stdSimplex.map (pieceLabel j) y) =
        prismHeight (stdSimplex.map (pieceLabel j') y') →
      EqvGen (FaceStep P.flagMate) (finProdFinEquiv (z.1, j), y)
        (finProdFinEquiv (z'.1, j'), y') by
    obtain ⟨t, y⟩ := x
    obtain ⟨t', y'⟩ := x'
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective t
    obtain ⟨⟨i', j'⟩, rfl⟩ := finProdFinEquiv.surjective t'
    simp only [flagCell, ContinuousMap.comp_apply, Equiv.symm_apply_apply, ContinuousMap.coe_mk,
      P.prismPoint_eq_iff] at h
    exact H _ _ (P.eqvGen_step (x := (i, _)) (x' := (i', _)) h.2) j y j' y' rfl rfl h.1
  intro z z' hz
  induction hz with
  | rel c d hcd =>
    intro j y j' y' hc hd hh
    obtain ⟨k, q, hq, rfl⟩ := hcd
    have hk : prismBase (stdSimplex.map (pieceLabel j) y) k = 0 := by
      rw [hc, hq]
      exact stdSimplex.map_succAbove_apply_self k q
    obtain ⟨s, hs, rfl, v, hv⟩ := exists_sidePiece (weight_support j y) hk
    refine (P.eqvGen_flag_local (i := c.1) hv.symm).trans _ _ _ ?_
    refine EqvGen.trans _ (finProdFinEquiv ((P.mate (c.1, sideOpposite s)).1,
      sidePiece (P.opposite (c.1, sideOpposite s)) s), stdSimplex.map (Fin.succAbove 3) v) _
      (EqvGen.rel _ _ ⟨3, 3, v, P.flagMate_side hs, rfl, rfl⟩) ?_
    refine P.eqvGen_flag_local (eq_of_prism_eq (weight_support _ _) (weight_support j' y') ?_ ?_)
    · rw [P.map_sidePiece c.1 hs, prismBase_relabelPrism, hv, hc, hd, hq,
        stdSimplex.map_comp_apply]
      exact congrArg (fun f => stdSimplex.map f q)
        (funext fun l => edgeTransfer_succAbove _ _ l)
    · rw [P.map_sidePiece c.1 hs, prismHeight_relabelPrism, hv, hh]
  | refl c =>
    intro j y j' y' hc hd hh
    exact P.eqvGen_flag_local
      (eq_of_prism_eq (weight_support j y) (weight_support j' y') (hc.trans hd.symm) hh)
  | symm c d _ ih => exact fun j y j' y' hc hd hh => (ih j' y' j y hd hc hh.symm).symm
  | trans c d e _ _ ih₁ ih₂ =>
    intro j y j' y' hc he hh
    obtain ⟨k, v, hd, hk⟩ :=
      exists_prism_eq d.2 (prismHeight_mem (stdSimplex.map (pieceLabel j) y))
    exact (ih₁ j y k v hc hd hk.symm).trans _ _ _ (ih₂ k v j' y' hd he (hk.trans hh))

/-- The pieces cover the cylinder. -/
theorem flagCell_surjective (p : (BordismB.cylinder S).carrier) :
    ∃ t y, P.flagCell t y = p := by
  obtain ⟨⟨s, x⟩, rfl⟩ := bijective_cylinderLevel.surjective p
  obtain ⟨i, z, rfl⟩ := P.surjective x
  obtain ⟨j, y, hz, hs⟩ := exists_prism_eq z s.2
  refine ⟨finProdFinEquiv (i, j), y, ?_⟩
  simp only [flagCell, ContinuousMap.comp_apply, Equiv.symm_apply_apply, ContinuousMap.coe_mk,
    prismPoint, hz]
  exact congrArg (cylinderLevel S) (Prod.ext (Subtype.ext hs) rfl)

/-- Exactly the faces on the ends lie on the boundary. -/
theorem flagCell_mem_boundary (t : Fin (P.card * 10)) (y : stdSimplex ℝ (Fin 4))
    (hy : (Finset.univ.filter fun i => y i = 0).card ≤ 1) :
    P.flagCell t y ∈ (𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier ↔
      ∃ a, y a = 0 ∧ P.flagMate (t, a) = none := by
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective t
  simp only [flagCell, ContinuousMap.comp_apply, Equiv.symm_apply_apply, ContinuousMap.coe_mk,
    prismPoint, cylinderLevel_mem_boundary_iff, flagMate_eq_none_iff, prismHeight_map]
  have hsum : ∑ a, y a = 1 := stdSimplex.sum_eq_one y
  have hzero : ∀ up : Bool,
      (∑ a, if decide ((pieceLabel j a : ℕ) < 3) = up then y a else 0) = 0 →
        ∃ a, y a = 0 ∧ isEndFace (j, a) = true := fun up h => by
    have hz : ∀ a, decide ((pieceLabel j a : ℕ) < 3) = up → y a = 0 := fun a ha => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => by
        split_ifs <;> simp [stdSimplex.zero_le y b]).1 h a (Finset.mem_univ a)
      rwa [if_pos ha] at this
    rcases exists_endFace j up with ⟨a, ha, hu⟩ | ⟨a, b, hab, ha, hb⟩
    · exact ⟨a, hz a hu, ha⟩
    · exact absurd (Finset.card_le_one.1 hy a (by simp [hz a ha]) b (by simp [hz b hb])) hab
  have hsplit : (∑ a, if decide ((pieceLabel j a : ℕ) < 3) = false then y a else 0) =
      1 - ∑ a, if (pieceLabel j a : ℕ) < 3 then y a else 0 := by
    rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib, ← hsum]
    exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp_all
  constructor
  · rintro (h | h)
    · exact hzero true (by simpa using h)
    · exact hzero false (by rw [hsplit, h, sub_self])
  · rintro ⟨a, hya, ha⟩
    by_cases hu : (pieceLabel j a : ℕ) < 3
    · refine Or.inl (Finset.sum_eq_zero fun b _ => ?_)
      rcases eq_or_ne b a with rfl | hne
      · simp [hya]
      · exact if_neg (by simpa [hu] using endFace_labels j a ha b hne)
    · refine Or.inr (Eq.trans (Finset.sum_congr rfl fun b _ => ?_) hsum)
      rcases eq_or_ne b a with rfl | hne
      · simp [hya]
      · exact if_pos (by simpa [hu] using endFace_labels j a ha b hne)

/-- **The cylinder between a pattern and its flags.** -/
def flagCylinder : TetraSystem (BordismB.cylinder S).carrier
    ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier) :=
  systemOfGluing P.flagCell P.flagSign P.flagMate P.flagMate_symm P.flagMate_ne P.flagCell_face
    P.flagSign_direction P.eqvGen_flag P.flagCell_surjective P.flagCell_mem_boundary

/-- The cylinder is glued. -/
theorem isGlued_flagCylinder : P.flagCylinder.IsGlued :=
  P.eqvGen_flag

/-- Its free faces are those on the two ends of the prisms. -/
theorem mate_flagCylinder_eq_none_iff {i : Fin P.card} {j : Fin 10} {l : Fin 4} :
    P.flagCylinder.mate (finProdFinEquiv (i, j), l) = none ↔ isEndFace (j, l) = true :=
  P.flagMate_eq_none_iff

end SurfacePattern

end FieldTheoryResults.Orbifold
