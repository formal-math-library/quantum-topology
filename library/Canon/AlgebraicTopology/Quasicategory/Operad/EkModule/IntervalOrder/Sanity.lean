import Canon.AlgebraicTopology.Quasicategory.Operad.EkModule.IntervalOrder
import Canon.AlgebraicTopology.Quasicategory.Model.RelativeCategory

namespace Operad.LittleCubesTensor.IntervalOrderSanity

open CategoryTheory

/-- The little interval `(0, 1/2)`.

See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
noncomputable def cL : LittleCube 1 :=
  ⟨fun _ ↦ 0, fun _ ↦ 1 / 2, fun _ ↦ le_rfl, fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩

/-- The little interval `(1/2, 1)`.

See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
noncomputable def cR : LittleCube 1 :=
  ⟨fun _ ↦ 1 / 2, fun _ ↦ 1, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ le_rfl⟩

/-- `(0, 1/2)` and `(1/2, 1)` are disjoint.

See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem disjoint_cL_cR : Disjoint cL.openBox cR.openBox := Set.disjoint_left.2 fun x hx hy ↦ by
  have h1 := (mem_openBox_one.1 hx).2
  have h2 := (mem_openBox_one.1 hy).1
  change x 0 < 1 / 2 at h1
  change 1 / 2 < x 0 at h2
  linarith

/-- The print's clause of Example 5.1.0.7 at `L`, `R`: every point of `L` lies below every point
of `R`, as the left ends say (`lo_lt_iff_forall_lt` applied).

See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem cL_before_cR : ∀ x ∈ cL.openBox, ∀ y ∈ cR.openBox, x 0 < y 0 :=
  (lo_lt_iff_forall_lt disjoint_cL_cR).1 (by change (0 : ℝ) < 1 / 2; norm_num)

/-- ... and `R` does not come before `L` (the order is not symmetric).

See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem not_cR_before_cL : ¬ ∀ x ∈ cR.openBox, ∀ y ∈ cL.openBox, x 0 < y 0 := fun h ↦ by
  have := (lo_lt_iff_forall_lt disjoint_cL_cR.symm).2 h
  change (1 / 2 : ℝ) < 0 at this
  norm_num at this

/-- `⟨2⟩ → ⟨1⟩` of `tE⊗_1` with the points `0, 1` in the disjoint intervals `c, d`.

See more: Lurie, Higher Algebra, Definition 5.1.0.2, pdf pp. 758-759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
noncomputable def two (c d : LittleCube 1) (h : Disjoint c.openBox d.openBox) : Hom 1 2 1 :=
  ⟨![some (0, c), some (0, d)], by
    intro a b j c' d' hab ha hb
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Option.some.injEq,
        Prod.mk.injEq, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] at ha hb
      rw [← ha.2, ← hb.2]; exact h
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Option.some.injEq,
        Prod.mk.injEq, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] at ha hb
      rw [← ha.2, ← hb.2]; exact h.symm
    · exact absurd rfl hab⟩

/-- `μ : ⟨2⟩ → ⟨1⟩`: `0` in `L`, `1` in `R`.

See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
noncomputable def μ : Hom 1 2 1 := two cL cR disjoint_cL_cR

/-- `μʳ : ⟨2⟩ → ⟨1⟩`: `0` in `R`, `1` in `L`.

See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
noncomputable def μr : Hom 1 2 1 := two cR cL disjoint_cL_cR.symm

/-- `ν : ⟨3⟩ → ⟨2⟩`: `0` in `L` and `1` in `R` over `0`; `2` in the whole interval over `1`.

See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
noncomputable def ν : Hom 1 3 2 :=
  ⟨![some (0, cL), some (0, cR), some (1, LittleCube.unit)], by
    intro a b j c' d' hab ha hb
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Option.some.injEq,
        Prod.mk.injEq, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, Fin.reduceFinMk] at ha hb
    all_goals first
      | exact absurd rfl hab
      | (rw [← ha.2, ← hb.2]; exact disjoint_cL_cR)
      | (rw [← ha.2, ← hb.2]; exact disjoint_cL_cR.symm)
      | exact absurd (ha.1.trans hb.1.symm) (by decide)⟩

/-- The left ends of `μʳ`: `1/2` for `0`, `0` for `1`, so `1` comes first.

See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem leftEnd_μr : leftEnd μr 1 < leftEnd μr 0 := by
  rw [leftEnd_of (j := 0) (c := cL) rfl, leftEnd_of (j := 0) (c := cR) rfl]
  change (0 : ℝ) < 1 / 2
  norm_num

/-- The fibre of `μ` is listed `[0, 1]`.

See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem fibreList_μ : fibreList μ 0 = [0, 1] := by
  refine (eq_fibreList (by decide) (fun a ↦ ?_) (List.pairwise_pair.2 ?_)).symm
  · fin_cases a <;> simp only [List.mem_cons, List.not_mem_nil] <;> decide
  · rw [leftEnd_of (j := 0) (c := cL) rfl, leftEnd_of (j := 0) (c := cR) rfl]
    change (0 : ℝ) < 1 / 2
    norm_num

/-- The fibre of `μʳ` is listed `[1, 0]`: by the position of the intervals, not by index.

See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem fibreList_μr : fibreList μr 0 = [1, 0] := by
  refine (eq_fibreList (by decide) (fun a ↦ ?_) (List.pairwise_pair.2 leftEnd_μr)).symm
  fin_cases a <;> simp only [List.mem_cons, List.not_mem_nil] <;> decide

/-- The fibres of `ν`: `[0, 1]` over `0`, `[2]` over `1`.

See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem fibreList_ν : fibreList ν 0 = [0, 1] ∧ fibreList ν 1 = [2] := by
  constructor
  · refine (eq_fibreList (by decide) (fun a ↦ ?_) (List.pairwise_pair.2 ?_)).symm
    · fin_cases a <;> simp only [List.mem_cons, List.not_mem_nil] <;> decide
    · rw [leftEnd_of (j := 0) (c := cL) rfl, leftEnd_of (j := 0) (c := cR) rfl]
      change (0 : ℝ) < 1 / 2
      norm_num
  · refine (eq_fibreList (by decide) (fun a ↦ ?_) (List.pairwise_singleton _ _)).symm
    fin_cases a <;> simp only [List.mem_cons, List.not_mem_nil] <;> decide

/-- The composite `ν ≫ μʳ : ⟨3⟩ → ⟨1⟩`: its fibre is listed `[2, 0, 1]` (the point in `L` of
`μʳ` first, then the two points inside `R`), computed from the intervals of the composite.

See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem fibreList_comp : fibreList (Hom.comp ν μr) 0 = [2, 0, 1] := by
  have h0 := comp_apply_of (f := ν) (g := μr) (x := 0) (b := 0) (k := 0) (cx := cL) (cb := cR)
    rfl rfl
  have h1 := comp_apply_of (f := ν) (g := μr) (x := 1) (b := 0) (k := 0) (cx := cR) (cb := cR)
    rfl rfl
  have h2 := comp_apply_of (f := ν) (g := μr) (x := 2) (b := 1) (k := 0)
    (cx := LittleCube.unit) (cb := cL) rfl rfl
  refine (eq_fibreList (by decide) (fun a ↦ ?_) ?_).symm
  · have hall : ∀ a : Fin 3, a ∈ [2, 0, 1] := by decide
    have hf : ∀ a : Fin 3, fibreOf (Hom.comp ν μr) a = some 0 := by
      intro a
      fin_cases a
      · exact congrArg (Option.map Prod.fst) h0
      · exact congrArg (Option.map Prod.fst) h1
      · exact congrArg (Option.map Prod.fst) h2
    exact iff_of_true (hall a) (hf a)
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil,
      forall_eq_or_imp, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    rw [leftEnd_of h0, leftEnd_of h1, leftEnd_of h2]
    simp only [LittleCube.comp, LittleCube.unit, cL, cR]
    norm_num

/-- The composite in `Assoc` of the images agrees: `(fibre of μʳ).flatMap (fibres of ν)` is the
list of the composite, so `toAss` composes lexicographically at this instance.

See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem flatMap_eq_comp :
    (fibreList μr 0).flatMap (fibreList ν) = fibreList (Hom.comp ν μr) 0 := by
  rw [fibreList_comp, fibreList_μr, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil,
    fibreList_ν.1, fibreList_ν.2]
  rfl

/-- `μ` and `μʳ` have one image in `Fin∗` (`forget 1`) but two in `Assoc` (`toAss`): the order of
Example 5.1.0.7 is data beyond the map of `Fin∗`.

See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem toAss_separates :
    (forget 1).map (X := (2 : ℕ)) (Y := (1 : ℕ)) μ =
        (forget 1).map (X := (2 : ℕ)) (Y := (1 : ℕ)) μr ∧
      toAss.map (X := (2 : ℕ)) (Y := (1 : ℕ)) μ ≠ toAss.map (X := (2 : ℕ)) (Y := (1 : ℕ)) μr := by
  refine ⟨InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o ↦ ?_)), fun h ↦ ?_⟩
  · rcases o with _ | a
    · rfl
    · fin_cases a <;> rfl
  · have h' := congrArg (fun f : Ass.Hom 2 1 ↦ f.fibre 0) h
    change fibreList μ 0 = fibreList μr 0 at h'
    rw [fibreList_μ, fibreList_μr] at h'
    exact absurd h' (by decide)

/-- `continuous_toAss_map` applied at `Hom(⟨2⟩, ⟨1⟩)`, where `μ` and `μʳ` have different images
in `Assoc` (`toAss_separates`).

See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem continuous_toAss_two_one :
    Continuous ((toAss ⋙ LocallyDiscreteTop.of Assoc).map :
      ((show LittleCubesTensor 1 from (2 : ℕ)) ⟶ (show LittleCubesTensor 1 from (1 : ℕ))) → _) :=
  continuous_toAss_map 2 1

/-- The multiplication `⟨3⟩ → ⟨1⟩` of `Assoc` with the fibre listed `[2, 0, 1]`.

See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def mul201 : Ass.Hom 3 1 where
  toFinPointed := FinPointed.ofPartial fun _ ↦ some 0
  fibre _ := [2, 0, 1]
  nodup _ := by decide
  mem_fibre i j := by
    change i ∈ [2, 0, 1] ↔ some 0 = some j
    exact iff_of_true (by fin_cases i <;> decide) (by rw [Subsingleton.elim j 0])

/-- `toAssMap_surjective` applied at `[2, 0, 1]`: some three intervals of `(0, 1)` realise it,
and in that realisation the interval of `2` lies left of that of `0`, which lies left of that
of `1`.

See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem realise_mul201 : ∃ f : Hom 1 3 1, toAssMap f = mul201 ∧
    leftEnd f 2 < leftEnd f 0 ∧ leftEnd f 0 < leftEnd f 1 := by
  obtain ⟨f, hf⟩ := toAssMap_surjective mul201
  refine ⟨f, hf, ?_⟩
  have hl : fibreList f 0 = [2, 0, 1] := congrFun (congrArg Ass.Hom.fibre hf) 0
  have hp := pairwise_fibreList f 0
  rw [hl] at hp
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, forall_eq_or_imp,
    List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hp
  exact ⟨hp.1.1, hp.2⟩

/-- The little interval `(0, 1/4)`.

See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
noncomputable def cQ : LittleCube 1 :=
  ⟨fun _ ↦ 0, fun _ ↦ 1 / 4, fun _ ↦ le_rfl, fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩

/-- `(0, 1/4)` and `(1/2, 1)` are disjoint.

See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem disjoint_cQ_cR : Disjoint cQ.openBox cR.openBox :=
  disjoint_of_hi_le (by change (1 / 4 : ℝ) ≤ 1 / 2; norm_num)

/-- `μ' : ⟨2⟩ → ⟨1⟩`: `0` in `(0, 1/4)`, `1` in `R`: another point of the component of `μ`.

See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
noncomputable def μ' : Hom 1 2 1 := two cQ cR disjoint_cQ_cR

/-- `μ` and `μ'` have one image in `Assoc`.

See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem toAssMap_μ_μ' : toAssMap μ = toAssMap μ' := by
  have hα : fibreOf μ = fibreOf μ' := funext fun a ↦ by fin_cases a <;> rfl
  refine Ass.Hom.ext (congrArg FinPointed.ofPartial hα) (funext fun j ↦ ?_)
  rw [Subsingleton.elim j 0]
  change fibreList μ 0 = fibreList μ' 0
  rw [fibreList_μ]
  refine eq_fibreList (by decide) (fun a ↦ ?_) (List.pairwise_pair.2 ?_)
  · fin_cases a <;> simp only [List.mem_cons, List.not_mem_nil] <;> decide
  · rw [leftEnd_of (j := 0) (c := cQ) rfl, leftEnd_of (j := 0) (c := cR) rfl]
    change (0 : ℝ) < 1 / 2
    norm_num

/-- `cubeLerp` computed: half way from `(0, 1/2)` to `(1/2, 1)` is `(1/4, 3/4)`.

See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem cubeLerp_half : (cubeLerp cL cR ⟨1 / 2, by norm_num, by norm_num⟩).lo 0 = 1 / 4 ∧
    (cubeLerp cL cR ⟨1 / 2, by norm_num, by norm_num⟩).hi 0 = 3 / 4 := by
  constructor
  · change (1 - (1 / 2 : ℝ)) * 0 + 1 / 2 * (1 / 2) = 1 / 4
    norm_num
  · change (1 - (1 / 2 : ℝ)) * (1 / 2) + 1 / 2 * 1 = 3 / 4
    norm_num

/-- The segment from `μ` to `μ'` at `t = 1/2`: the point `0` has right end `3/8`;
the segment keeps `toAssMap μ` (`toAssMap_segment` applied).

See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem segment_half :
    (segmentAt μ μ' ⟨1 / 2, by norm_num, by norm_num⟩ 0).map (fun p ↦ p.2.hi 0) = some (3 / 8) ∧
      toAssMap (segment μ μ' toAssMap_μ_μ' ⟨1 / 2, by norm_num, by norm_num⟩) = toAssMap μ := by
  refine ⟨?_, toAssMap_segment _ _ _ _⟩
  rw [segmentAt_of (j := 0) (j' := 0) (c := cL) (d := cQ) rfl rfl]
  change some ((1 - (1 / 2 : ℝ)) * (1 / 2) + 1 / 2 * (1 / 4)) = some (3 / 8)
  norm_num

/-- `isPathConnected_toAssMap_fibre` applied at the image `[1, 0]` of `μʳ`: the morphisms
`⟨2⟩ → ⟨1⟩` placing `1` left of `0` form a path-connected space, and `μʳ` lies in it while `μ`
does not.

See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem component_μr :
    IsPathConnected (Set.ofPred fun f : Hom 1 2 1 ↦ toAssMap f = toAssMap μr) ∧
      toAssMap μ ≠ toAssMap μr :=
  ⟨isPathConnected_toAssMap_fibre _, toAss_separates.2⟩

open Limits MonoidalCategory Simplicial Opposite SSet

/-- The category underlying `Sing(tE⊗_1)`, whose simplicial nerve is `E⊗_1`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
abbrev SingE1 : Type :=
  ForgetEnrichment SSet.{0} (TransportEnrichment TopCat.toSSet.{0} (LittleCubesTensor 1))

/-- The vertex of `E⊗_1` at the object `⟨n⟩` of `tE⊗_1`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
noncomputable def e1Vertex (n : ℕ) : (topCoherentNerve (LittleCubesTensor 1)) _⦋0⦌ :=
  (𝟭 SingE1).thickeningMap (n := op ⦋0⦌) (ComposableArrows.mk₀
    (ForgetEnrichment.of SSet.{0} (C := TransportEnrichment TopCat.toSSet.{0} (LittleCubesTensor 1))
      (show LittleCubesTensor 1 from n)))

/-- `e1ToAssoc` on vertices: the vertex `⟨n⟩` of `E⊗_1` goes to the vertex `⟨n⟩` of `Assoc⊗`.

See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem e1ToAssoc_e1Vertex (n : ℕ) :
    e1ToAssoc.app (op ⦋0⦌) (e1Vertex n) = ULift.up (ComposableArrows.mk₀ (show Assoc from n)) :=
  ULift.ext _ _ (ComposableArrows.ext₀ rfl)

/-- The edge of `E⊗_1` at a morphism `f : ⟨m⟩ → ⟨n⟩` of `tE⊗_1` (the constant singular simplex).

See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
noncomputable def e1Edge {m n : ℕ} (f : Hom 1 m n) :
    (topCoherentNerve (LittleCubesTensor 1)) _⦋1⦌ :=
  (𝟭 SingE1).thickeningMap (n := op ⦋1⦌) (ComposableArrows.mk₁
    (ForgetEnrichment.homOf SSet.{0} ((SSet.unitHomEquiv _).symm (TopCat.toSSetObj₀Equiv.symm
      (show TopCat.of ((show LittleCubesTensor 1 from m) ⟶ (show LittleCubesTensor 1 from n))
        from f)))))

/-- `e1ToAssoc` on edges: the edge of `f` goes to the edge `toAssMap f` of `Assoc⊗`.

See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem e1ToAssoc_e1Edge {m n : ℕ} (f : Hom 1 m n) :
    (show Ass.Hom m n from (e1ToAssoc.app (op ⦋1⦌) (e1Edge f)).down.hom) = toAssMap f :=
  rfl

/-- `e1ToAssoc` at the edge of `μʳ`: its fibre is listed `[1, 0]` in `Assoc⊗`, by the position of
the intervals; it fails if the nerve map read the fibre by index (`[0, 1]`), or forgot the order
(the edge of `μ` has the same map of `Fin∗` and the fibre `[0, 1]`).

See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem e1ToAssoc_μr :
    (show Ass.Hom 2 1 from (e1ToAssoc.app (op ⦋1⦌) (e1Edge μr)).down.hom).fibre 0 = [1, 0] ∧
      (show Ass.Hom 2 1 from (e1ToAssoc.app (op ⦋1⦌) (e1Edge μ)).down.hom).fibre 0 = [0, 1] :=
  ⟨(congrArg (fun φ : Ass.Hom 2 1 ↦ φ.fibre 0) (e1ToAssoc_e1Edge μr)).trans fibreList_μr,
    (congrArg (fun φ : Ass.Hom 2 1 ↦ φ.fibre 0) (e1ToAssoc_e1Edge μ)).trans fibreList_μ⟩

/-- The initial vertex `([0], 0)` of `N(Δ)ᵒᵖ × Δ¹` goes, by `r ∘ m : N(Δ)ᵒᵖ × Δ¹ → RM⊗ → Assoc⊗`,
to the vertex `⟨1⟩` of `Assoc⊗`, not `⟨0⟩` (`RCut([0])` has one point).

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem rmToAss_initial : EkModule.rmToAss.app _ (rmSqMap.app _ lmSqInitialVertex) =
    ULift.up (ComposableArrows.mk₀ (show Assoc from (1 : ℕ))) :=
  ULift.ext _ _ (ComposableArrows.ext₀ rfl)

/-- The square that places `⟨1⟩ ∈ E⊗_1` over the image of `([0], 0)` in `Assoc⊗`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem e1Vertex_sq : const (rmSqMap.app _ lmSqInitialVertex) ≫ EkModule.rmToAss =
    (const (e1Vertex 1) : Δ[0] ⟶ _) ≫ e1ToAssoc := by
  rw [const_comp, const_comp, rmToAss_initial, e1ToAssoc_e1Vertex]

/-- A vertex `x ∈ X = (N(Δ)ᵒᵖ × Δ¹) ×_{RM⊗} (RM⊗ ×_{Assoc⊗} E⊗_1)` over `([0], 0)`, at
`e = e1ToAssoc`: `(([0], 0), (m([0], 0), ⟨1⟩))`. The print's ⸤unique vertex⸥ is not shown.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
noncomputable def xE1 :
    {x : (pullback rmSqMap.{0} (pullback.fst EkModule.rmToAss e1ToAssoc)) _⦋0⦌ //
      (pullback.fst rmSqMap (pullback.fst EkModule.rmToAss e1ToAssoc)).app _ x =
        lmSqInitialVertex} :=
  ⟨SSet.yonedaEquiv (pullback.lift (const lmSqInitialVertex)
      (pullback.lift (const (rmSqMap.app _ lmSqInitialVertex)) (const (e1Vertex 1)) e1Vertex_sq)
      (by rw [pullback.lift_fst, const_comp])), by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst]
    rfl⟩

/-- The vertex `xE1` lies over the vertex `⟨1⟩` of `E⊗_1` (the second projection of `X`), and
that vertex goes to `⟨1⟩` in `Assoc⊗`, not to `⟨0⟩`: a non-trivial point of `E⊗_1`, not a
base-point artefact.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem xE1_over : (pullback.snd _ _ ≫ pullback.snd EkModule.rmToAss e1ToAssoc).app _ xE1.1 =
      e1Vertex 1 ∧
    e1ToAssoc.app _ (e1Vertex 1) ≠ ULift.up (ComposableArrows.mk₀ (show Assoc from (0 : ℕ))) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · change (pullback.snd _ _ ≫ pullback.snd EkModule.rmToAss e1ToAssoc).app _
      (SSet.yonedaEquiv _) = _
    rw [← SSet.yonedaEquiv_comp, pullback.lift_snd_assoc, pullback.lift_snd]
    change (topCoherentNerve (LittleCubesTensor 1)).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
      (e1Vertex 1) = _
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from by ext i; fin_cases i; rfl]
    simp
  · rw [e1ToAssoc_e1Vertex] at h
    have := congrArg (fun v ↦ (show ℕ from v.down.obj 0)) h
    exact absurd this (by decide)

/-- `RMod²(C)` at the print's `E⊗_1` and `e`, at the vertex `xE1`, for the family `q = 𝟙` of
`E⊗_1` over a point: `SSet.rmodSqE1` applied to an actual vertex `x` (its vertices are not
computed here).

See more: Lurie, Higher Algebra, Construction 5.1.4.2, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
noncomputable abbrev rmodSqE1AtX :
    (familyFunctorSpace (lmSq.toE rmSqMap EkModule.rmToAss e1ToAssoc xE1)
      (CartesianMonoidalCategory.lift (𝟙 (topCoherentNerve (LittleCubesTensor 1)))
        (stdSimplex.isTerminalObj₀.from _))).Subcomplex :=
  rmodSqE1 xE1 (CartesianMonoidalCategory.lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _))

end Operad.LittleCubesTensor.IntervalOrderSanity
