import Canon.Bridge.Proofs.ShadowStateSum.Rows.VertexValues

/-!
# The row summed over its indices

In a colouring of the regions, the blocks of the row summed over the indices at their pairs are the
roots of the twists to the half turns of the crossings, the dimensions of the circles and the
vertex-and-edge factor of the colouring.

## Main results

* `Canon.ShadowRow.prod_blockWeight`: the half turns triangle by triangle.
* `Canon.ShadowRow.sum_prod_blockValue`: the sum over the indices.
-/

noncomputable section

open CategoryTheory MonoidalCategory Geometry Geometry.SimplicialComplex Canon.GluingSpines

namespace Canon.ShadowRow

open SlicedTangle StateSum
open ChainMail (closeRow)

universe w v u z

/-- A power to a sum of integers. -/
theorem prod_zpow_eq_zpow_sum {G : Type*} [CommGroupWithZero G] {a : G} (ha : a ≠ 0) {ι : Type z}
    (s : Finset ι) (f : ι → ℤ) : ∏ i ∈ s, a ^ f i = a ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ ha]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} (ε : T.RegionOrientation) (F : T.GermFrame) [Nonempty (Triangle T)]
  (hK : IsSpineComplex T) (n : Triangle T → ℤ) {Q : Type} (region : Finset E → Q)
  (hbeside : ∀ v y a b, IsRegularEdge T v y → T.IsOrderedFace ![v, y, a] →
    T.IsOrderedFace ![v, y, b] → region {v, y, a} = region {v, y, b})
  {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C]
  (φ : Q → SimpleClass C)

/-- **The half turns of all blocks**, triangle by triangle. -/
theorem prod_blockWeight [Fintype (RowBlock ε F)] [Fintype (Triangle T)] {r : SimpleClass C → k}
    (hr : ∀ a, r a ≠ 0) :
    ∏ ξ, blockWeight ε F region φ r ξ =
      ∏ Δ : Triangle T, r (φ (region Δ.1)) ^ rowHalves ε F Δ := by
  classical
  simp only [blockWeight, rowHalves, finsum_eq_sum_of_fintype, ← prod_zpow_eq_zpow_sum (hr _)]
  rw [Finset.prod_comm (s := (Finset.univ : Finset (Triangle T)))]
  refine Finset.prod_congr rfl fun ξ _ => ?_
  rw [Finset.prod_comm (s := (Finset.univ : Finset (Triangle T)))]
  refine Finset.prod_congr rfl fun j _ => ?_
  refine (Finset.prod_eq_single (arcStrand ε F ξ j).1 (fun b _ hb => ?_)
    fun h => absurd (Finset.mem_univ _) h).trans ?_ |>.symm
  · rw [if_neg (Ne.symm hb), zpow_zero]
  · rw [if_pos rfl]
    rfl

variable [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [BraidedCategory C] [RibbonCategory C] [IsFiniteSemisimpleSpherical k C]
  [TensorCat.IsFusion k C] {r : SimpleClass C → k}
  (hθ : TensorCat.IsRibbon (twistIso : 𝟭 C ≅ 𝟭 C))
  (htw : ∀ a : SimpleClass C,
    (twistIso : 𝟭 C ≅ 𝟭 C).hom.app a.rep = r a ^ 2 • 𝟙 a.rep)
  (hr : ∀ a, r a ≠ 0)

/-- The core of a true vertex sees only the indices at it. -/
theorem blockValue_trueCore_congr (v : TrueVertex T) (part : Fin 3)
    {p p' : ∀ c, JointIndex ε F hK n region φ k c} (hcore : ∀ b, p (.core v b) = p' (.core v b))
    (hstep : ∀ m, p (.step (v.germ F m) ⟨0, germSteps_length_pos ε F _ _⟩) =
      p' (.step (v.germ F m) ⟨0, germSteps_length_pos ε F _ _⟩)) :
    blockValue ε F hK n region hbeside φ hθ htw hr p (.trueCore v part) =
      blockValue ε F hK n region hbeside φ hθ htw hr p' (.trueCore v part) := by
  have hside : ∀ x ∈ (rowData ε F hK n).blockSides (.trueCore v part),
      rowFunctional ε F hK n region hbeside φ hθ htw hr p x =
        rowFunctional ε F hK n region hbeside φ hθ htw hr p' x := by
    have key : ∀ c b, p c = p' c → rowFunctional ε F hK n region hbeside φ hθ htw hr p (.inl c, b) =
        rowFunctional ε F hK n region hbeside φ hθ htw hr p' (.inl c, b) := fun c b h => by
      classical
      cases b
      · exact congrArg (fun q => mirrorFunctional (Coupon := NoCoupon C) (fun Z : C => Z)
          (noCouponMap _) (jointBasis ε F hK n region hbeside φ hθ htw hr c q)) h
      · exact congrArg (fun q => traceDual (jointBasis ε F hK n region hbeside φ hθ htw hr c) q) h
    intro x hx
    rw [blockSides_rowData, List.mem_map] at hx
    obtain ⟨l, hl, rfl⟩ := hx
    fin_cases part <;> simp [blockShape, RowShape.fingerList] at hl <;>
      rcases hl with rfl | rfl | rfl <;>
      simp [blockSide, fingerKey, coreSide] <;>
      first | exact key _ _ (hcore _) | exact key _ _ (hstep _)
  have hclose : ∀ L : List (RowJoint ε F × Bool), (∀ x ∈ L,
      rowFunctional ε F hK n region hbeside φ hθ htw hr p x =
        rowFunctional ε F hK n region hbeside φ hθ htw hr p' x) →
      closeRow (fun Z : C => Z) (sideEnds (colouredEnds ε F hK n region φ))
          (rowFunctional ε F hK n region hbeside φ hθ htw hr p) L =
        closeRow (fun Z : C => Z) (sideEnds (colouredEnds ε F hK n region φ))
          (rowFunctional ε F hK n region hbeside φ hθ htw hr p') L := by
    intro L
    induction L with
    | nil => exact fun _ => rfl
    | cons x L ih =>
      intro h
      simp only [closeRow]
      rw [h x (List.mem_cons_self ..), ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
  exact congrArg (fun u => endScalar k (X := 𝟙_ C) (_ ≫ u)) (hclose _ hside)

omit [Nonempty (Triangle T)] in
/-- The sum over the indices of the pairs, sorted by their kind. -/
theorem sum_jointIndex_eq {κ : ThreeJoint ε F → Type*} {M : Type*} [AddCommMonoid M]
    [Fintype (∀ c, κ c)] [Fintype (∀ e, κ (.edge e))]
    [Fintype (∀ (g : Germ T) (j : Fin (germSteps ε F g.1.1 g.1.2).length), κ (.step g j))]
    [Fintype (∀ v : TrueVertex T, κ (.core v false) × κ (.core v true))]
    (f : (∀ c, κ c) → M) :
    ∑ p, f p = ∑ pe : ∀ e, κ (.edge e),
      ∑ ps : ∀ (g : Germ T) (j : Fin (germSteps ε F g.1.1 g.1.2).length), κ (.step g j),
        ∑ pc : ∀ v : TrueVertex T, κ (.core v false) × κ (.core v true),
          f fun
            | .edge e => pe e
            | .step g j => ps g j
            | .core v false => (pc v).1
            | .core v true => (pc v).2 := by
  let eqv : ((∀ e, κ (.edge e)) ×
      (∀ (g : Germ T) (j : Fin (germSteps ε F g.1.1 g.1.2).length), κ (.step g j)) ×
        (∀ v : TrueVertex T, κ (.core v false) × κ (.core v true))) ≃ ∀ c, κ c :=
    { toFun := fun x => fun
        | .edge e => x.1 e
        | .step g j => x.2.1 g j
        | .core v false => (x.2.2 v).1
        | .core v true => (x.2.2 v).2
      invFun := fun p =>
        (fun e => p (.edge e), fun g j => p (.step g j), fun v => (p (.core v false), p (.core v true)))
      left_inv := fun _ => rfl
      right_inv := fun p => funext fun
        | .edge _ => rfl
        | .step _ _ => rfl
        | .core _ false => rfl
        | .core _ true => rfl }
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun pe _ => Fintype.sum_prod_type _

omit [Nonempty (Triangle T)] in
/-- A product over the blocks, sorted by their kind. -/
theorem prod_rowBlock {M : Type*} [CommMonoid M] [Fintype (RowBlock ε F)]
    [Fintype (PairVertex T)] [Fintype (TrueVertex T)] [Fintype (Germ T)] [Fintype (Sector ε F)]
    [Fintype (DiscVertex T)] (f : RowBlock ε F → M) :
    ∏ ξ, f ξ = (∏ v, f (.pairCore v)) *
      ((∏ v, ∏ part, f (.trueCore v part)) * ((∏ g, ∏ j, f (.step g j)) *
        ((∏ s, ∏ i, f (.sector s i)) * ∏ v, ∏ i, f (.disc v i)))) := by
  rw [← (rowBlockEquiv ε F).symm.prod_comp]
  simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_sigma]
  rfl

variable (pe : EdgeStates k colourObj ε F (φ ∘ region))
  (ps : ∀ (g : Germ T) (_ : Fin (germSteps ε F g.1.1 g.1.2).length),
    EdgeIndex ε F k (φ ∘ region) (germEdge F g))
  (pc : ∀ v : TrueVertex T, JointIndex ε F hK n region φ k (.core v false) ×
    JointIndex ε F hK n region φ k (.core v true))

/-- Indices at all pairs from those at the three kinds. -/
def rowIndex : ∀ c, JointIndex ε F hK n region φ k c
  | .edge e => pe e
  | .step g j => ps g j
  | .core v false => (pc v).1
  | .core v true => (pc v).2

omit [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] [RibbonCategory C]
  [IsFiniteSemisimpleSpherical k C] [TensorCat.IsFusion k C] in
theorem nextIndex_rowIndex (g : Germ T) (j : ℕ) :
    nextIndex ε F hK n region φ
        (rowIndex ε F hK n region φ pe (fun g _ => pe (germEdge F g)) pc) g j =
      pe (germEdge F g) := by
  by_cases h : j + 1 < (germSteps ε F g.1.1 g.1.2).length
  · rw [nextIndex_of_lt ε F hK n region φ _ h]
    rfl
  · rw [nextIndex_of_not_lt ε F hK n region φ _ h]
    rfl

/-- Indices that change along a germ give zero. -/
theorem prod_blockValue_rowIndex_eq_zero [Fintype (RowBlock ε F)]
    (h : ps ≠ fun g _ => pe (germEdge F g)) :
    ∏ ξ, blockValue ε F hK n region hbeside φ hθ htw hr (rowIndex ε F hK n region φ pe ps pc) ξ =
      0 := by
  classical
  obtain ⟨g, j, hj⟩ : ∃ g j, rowIndex ε F hK n region φ pe ps pc (.step g j) ≠
      nextIndex ε F hK n region φ (rowIndex ε F hK n region φ pe ps pc) g (j : ℕ) := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    refine h (funext fun g => funext fun j => ?_)
    have main : ∀ d, ∀ j : Fin (germSteps ε F g.1.1 g.1.2).length,
        (germSteps ε F g.1.1 g.1.2).length = j + 1 + d → ps g j = pe (germEdge F g) := by
      intro d
      induction d with
      | zero =>
        intro j hj
        refine (hall g j).trans ?_
        rw [nextIndex_of_not_lt ε F hK n region φ _ (by omega)]
        rfl
      | succ d ih =>
        intro j hj
        refine (hall g j).trans ?_
        rw [nextIndex_of_lt ε F hK n region φ _ (show (j : ℕ) + 1 < _ by omega)]
        exact ih ⟨j + 1, by omega⟩ (by simp only; omega)
    exact main ((germSteps ε F g.1.1 g.1.2).length - (j + 1)) j (by omega)
  refine Finset.prod_eq_zero (Finset.mem_univ (RowBlock.step g j)) ?_
  rw [blockValue_step, if_neg hj, mul_zero]

/-- The core of a vertex of valence two for constant indices. -/
theorem blockValue_pairCore_rowIndex (v : PairVertex T) :
    blockValue ε F hK n region hbeside φ hθ htw hr
        (rowIndex ε F hK n region φ pe (fun g _ => pe (germEdge F g)) pc) (.pairCore v) =
      pairValue k twistIso colourObj r ε F (φ ∘ region) pe v := by
  rw [blockValue_pairCore]
  change TensorCat.multiplicityPairing k twistIso colourObj
    (germBasis ε F hθ htw hr (φ ∘ region) (v.germ F 0) (pe (germEdge F (v.germ F 0))))
    (recast colourObj (germBasis ε F hθ htw hr (φ ∘ region) (v.germ F 1)
      (pe (germEdge F (v.germ F 1))))) = _
  rw [germBasis_apply, germBasis_apply]
  rfl

/-- A true vertex for constant indices, summed over those between its blocks. -/
theorem sum_trueCore_rowIndex (v : TrueVertex T)
    (P : JointIndex ε F hK n region φ k (.core v false) →
      JointIndex ε F hK n region φ k (.core v true) → ∀ c, JointIndex ε F hK n region φ k c)
    (h0 : ∀ q q', P q q' (.core v false) = q) (h1 : ∀ q q', P q q' (.core v true) = q')
    (hs : ∀ q q' m, P q q' (.step (v.germ F m) ⟨0, germSteps_length_pos ε F _ _⟩) =
      pe (germEdge F (v.germ F m))) :
    ∑ q, ∑ q', ∏ part : Fin 3,
        blockValue ε F hK n region hbeside φ hθ htw hr (P q q') (.trueCore v part) =
      blockWeight ε F region φ r (.trueCore v 1) *
        quadValue k twistIso colourObj r ε F (φ ∘ region) pe v := by
  refine (sum_blockValue_trueCore ε F hK n region hbeside φ hθ htw hr v P h0 h1
    (fun m => pe (germEdge F (v.germ F m))) hs).trans (congrArg (_ * ·) ?_)
  rw [germBasis_apply, germBasis_apply, germBasis_apply, germBasis_apply]
  rfl

open Classical in
/-- All true vertices, summed over the indices between their blocks. -/
theorem sum_prod_trueCore [Fintype (TrueVertex T)] :
    ∑ pc, ∏ v : TrueVertex T, ∏ part, blockValue ε F hK n region hbeside φ hθ htw hr
        (rowIndex ε F hK n region φ pe (fun g _ => pe (germEdge F g)) pc) (.trueCore v part) =
      ∏ v : TrueVertex T, blockWeight ε F region φ r (.trueCore v 1) *
        quadValue k twistIso colourObj r ε F (φ ∘ region) pe v := by
  by_cases hne : Nonempty (∀ v : TrueVertex T, JointIndex ε F hK n region φ k (.core v false) ×
      JointIndex ε F hK n region φ k (.core v true))
  · obtain ⟨pc₀⟩ := hne
    let f : ∀ v : TrueVertex T, JointIndex ε F hK n region φ k (.core v false) ×
        JointIndex ε F hK n region φ k (.core v true) → k := fun v q =>
      ∏ part, blockValue ε F hK n region hbeside φ hθ htw hr
        (rowIndex ε F hK n region φ pe (fun g _ => pe (germEdge F g)) (Function.update pc₀ v q))
        (.trueCore v part)
    have hlocal : ∀ pc v, ∏ part, blockValue ε F hK n region hbeside φ hθ htw hr
        (rowIndex ε F hK n region φ pe (fun g _ => pe (germEdge F g)) pc) (.trueCore v part) =
        f v (pc v) :=
      fun pc v => Finset.prod_congr rfl fun part _ =>
        blockValue_trueCore_congr ε F hK n region hbeside φ hθ htw hr v part
          (fun b => by cases b <;> simp [rowIndex]) fun m => rfl
    simp only [hlocal]
    rw [← Fintype.prod_sum f]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [Fintype.sum_prod_type]
    exact sum_trueCore_rowIndex ε F hK n region hbeside φ hθ htw hr pe v
      (fun q q' => rowIndex ε F hK n region φ pe (fun g _ => pe (germEdge F g))
        (Function.update pc₀ v (q, q')))
      (fun q q' => by simp [rowIndex]) (fun q q' => by simp [rowIndex]) fun _ _ _ => rfl
  · have hempty := not_nonempty_iff.1 hne
    obtain ⟨v, hv⟩ := not_forall.1 fun h => hne (Classical.nonempty_pi.2 h)
    have hv' := not_nonempty_iff.1 hv
    rw [Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_eq_zero (Finset.mem_univ v)]
    rw [← sum_trueCore_rowIndex ε F hK n region hbeside φ hθ htw hr pe v
      (fun q q' => (hv'.false (q, q')).elim) (fun q q' => (hv'.false (q, q')).elim)
      (fun q q' => (hv'.false (q, q')).elim) fun q q' => (hv'.false (q, q')).elim]
    exact Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun q' _ =>
      (hv'.false (q, q')).elim

open Classical in
/-- The blocks summed over the indices at steps and between cores. -/
theorem sum_sum_prod_blockValue [Fintype (RowBlock ε F)] [Fintype (PairVertex T)]
    [Fintype (TrueVertex T)] [Fintype (Germ T)] [Fintype (Sector ε F)] [Fintype (DiscVertex T)] :
    ∑ ps, ∑ pc, ∏ ξ,
        blockValue ε F hK n region hbeside φ hθ htw hr (rowIndex ε F hK n region φ pe ps pc) ξ =
      (∏ ξ, blockWeight ε F region φ r ξ) *
        (∏ x, qdim k (φ (region (circleTriangle ε F x).1)).rep) *
        ((∏ v : PairVertex T, pairValue k twistIso colourObj r ε F (φ ∘ region) pe v) *
          ∏ v : TrueVertex T, quadValue k twistIso colourObj r ε F (φ ∘ region) pe v) := by
  rw [Finset.sum_eq_single (fun g _ => pe (germEdge F g))
    (fun ps _ h => Finset.sum_eq_zero fun pc _ =>
      prod_blockValue_rowIndex_eq_zero ε F hK n region hbeside φ hθ htw hr pe ps pc h)
    fun h => absurd (Finset.mem_univ _) h]
  have one : ∀ {ξ}, (∀ j, (blockShape ε F ξ).halves j = 0) → blockWeight ε F region φ r ξ = 1 :=
    fun h => blockWeight_of_halves ε F region φ r h
  have hW : ∏ ξ, blockWeight ε F region φ r ξ =
      (∏ g : Germ T, ∏ j, blockWeight ε F region φ r (.step g j)) *
        ∏ v : TrueVertex T, blockWeight ε F region φ r (.trueCore v 1) := by
    have hpart : ∀ v : TrueVertex T, ∏ part, blockWeight ε F region φ r (.trueCore v part) =
        blockWeight ε F region φ r (.trueCore v 1) := fun v => by
      rw [Fin.prod_univ_three, one (ξ := .trueCore v 0) fun _ => rfl,
        one (ξ := .trueCore v 2) fun _ => rfl, one_mul, mul_one]
    rw [prod_rowBlock,
      Finset.prod_eq_one (f := fun v : PairVertex T => blockWeight ε F region φ r (.pairCore v))
        fun v _ => one fun _ => rfl,
      Finset.prod_eq_one (f := fun s : Sector ε F =>
          ∏ i, blockWeight ε F region φ r (.sector s i))
        fun s _ => Finset.prod_eq_one fun i _ => one fun _ => rfl,
      Finset.prod_eq_one (f := fun v : DiscVertex T =>
          ∏ i, blockWeight ε F region φ r (.disc v i))
        fun v _ => Finset.prod_eq_one fun i _ => one fun _ => rfl]
    simp only [hpart]
    ring
  have hconst : ∀ pc, ∏ ξ, blockValue ε F hK n region hbeside φ hθ htw hr
      (rowIndex ε F hK n region φ pe (fun g _ => pe (germEdge F g)) pc) ξ =
      ((∏ v : PairVertex T, pairValue k twistIso colourObj r ε F (φ ∘ region) pe v) *
        ((∏ g : Germ T, ∏ j, blockWeight ε F region φ r (.step g j)) *
          ∏ x, qdim k (φ (region (circleTriangle ε F x).1)).rep)) *
        ∏ v : TrueVertex T, ∏ part, blockValue ε F hK n region hbeside φ hθ htw hr
          (rowIndex ε F hK n region φ pe (fun g _ => pe (germEdge F g)) pc)
          (.trueCore v part) := fun pc => by
    have hstep : ∀ (g : Germ T) (j : Fin (germSteps ε F g.1.1 g.1.2).length),
        blockValue ε F hK n region hbeside φ hθ htw hr
          (rowIndex ε F hK n region φ pe (fun g _ => pe (germEdge F g)) pc) (.step g j) =
        blockWeight ε F region φ r (.step g j) := fun g j => by
      rw [blockValue_step]
      exact (congrArg (_ * ·) (if_pos (nextIndex_rowIndex ε F hK n region φ pe pc g j).symm)).trans
        (mul_one _)
    rw [prod_rowBlock]
    simp only [hstep, blockValue_pairCore_rowIndex, blockValue_sector, blockValue_disc,
      Fintype.prod_sum_type, Fintype.prod_sigma]
    ring
  rw [Finset.sum_congr rfl fun pc _ => hconst pc, ← Finset.mul_sum,
    sum_prod_trueCore ε F hK n region hbeside φ hθ htw hr pe, Finset.prod_mul_distrib, hW]
  ring

open Classical in
/-- **The blocks summed over the indices at their pairs.** -/
theorem sum_prod_blockValue [Fintype (RowBlock ε F)] [Fintype (ThreeJoint ε F)]
    [Fintype (Triangle T)] [Fintype (Sector ε F)] [Fintype (DiscVertex T)] :
    ∑ p : ∀ c, JointIndex ε F hK n region φ k c,
        ∏ ξ, blockValue ε F hK n region hbeside φ hθ htw hr p ξ =
      (∏ Δ : Triangle T, r (φ (region Δ.1)) ^ rowHalves ε F Δ) *
        (∏ x, qdim k (φ (region (circleTriangle ε F x).1)).rep) *
        vertexEdgeFactor k twistIso colourObj r ε F (φ ∘ region) := by
  have : Finite (PairVertex T) := finite_vertexOfValence hK 2 (by decide)
  have : Finite (TrueVertex T) := finite_vertexOfValence hK 4 (by decide)
  have := finite_germ hK
  have : Finite (FirstEnds F) := Canon.ShadowRow.finite_firstEnds F hK
  have hfin := fun X Y : C => TensorCat.IsLocallyFinite.finite_hom (k := k) X Y
  let _ := Fintype.ofFinite (PairVertex T)
  let _ := Fintype.ofFinite (TrueVertex T)
  let _ := Fintype.ofFinite (Germ T)
  let _ := Fintype.ofFinite (FirstEnds F)
  rw [sum_jointIndex_eq ε F, vertexEdgeFactor, finsum_eq_sum_of_fintype, Finset.mul_sum,
    ← prod_blockWeight ε F region φ hr]
  refine Finset.sum_congr rfl fun pe _ => ?_
  rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
  refine Eq.trans ?_ (sum_sum_prod_blockValue ε F hK n region hbeside φ hθ htw hr pe)
  refine Finset.sum_congr rfl fun ps _ => Finset.sum_congr rfl fun pc _ => ?_
  refine Finset.prod_congr rfl fun ξ _ => congrArg (fun p => blockValue ε F hK n region hbeside φ
    hθ htw hr p ξ) (funext fun c => ?_)
  rcases c with _ | _ | ⟨_, _ | _⟩ <;> rfl

end Canon.ShadowRow

end
