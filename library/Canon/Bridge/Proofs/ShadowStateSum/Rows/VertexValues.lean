import Canon.Bridge.Proofs.ShadowStateSum.Rows.BlockValues
import Canon.Bridge.Proofs.ShadowStateSum.Rows.VertexShapes

/-!
# The number of a true vertex in a row

Summed over the indices between its two letters `H` and its shift, a true vertex is the
tetrahedral symbol of its four germs times the roots of the twists to the half turns of the shift.

## Main results

* `Canon.ShadowRow.sum_blockValue_trueCore`: the sum.
-/

noncomputable section

open CategoryTheory MonoidalCategory Geometry Geometry.SimplicialComplex Canon.GluingSpines

namespace Canon.ShadowRow

open SlicedTangle StateSum
open TensorCat (negLeg multiplicitySpace normalisedSixJ swapFirst swapLast)

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C]

omit [RibbonCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A turn of the legs commutes with a move to equal legs. -/
theorem turn_recast (r : SimpleClass C → k) {x y z x' y' z' : SimpleClass C × Bool}
    (hx : x = x') (hy : y = y') (hz : z = z') (f : multiplicitySpace colourObj x y z) :
    (recast colourObj (swapLast k colourObj r (swapFirst k colourObj r f)) :
        multiplicitySpace colourObj y' z' x') =
      swapLast k colourObj r (swapFirst k colourObj r
        (recast colourObj f : multiplicitySpace colourObj x' y' z')) := by
  subst hx hy hz
  rw [recast_self, recast_self]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A mirror of an equal vector. -/
theorem IsLegMirrorAt.congr_vector {β : Type*} {ends : β → List (TangleEnd C)}
    {ψ : ∀ x, endsObject (fun Z : C => Z) (ends x) ⟶ 𝟙_ C} {x : β}
    {p q s : SimpleClass C × Bool} {f g : multiplicitySpace colourObj p q s}
    (h : IsLegMirrorAt (k := k) ends ψ x f) (e : g = f) :
    IsLegMirrorAt (k := k) ends ψ x g :=
  e ▸ h

variable [IsFiniteSemisimpleSpherical k C] [TensorCat.IsFusion k C]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} (ε : T.RegionOrientation) (F : T.GermFrame) [Nonempty (Triangle T)]
  (hK : IsSpineComplex T) (n : Triangle T → ℤ) {Q : Type} (region : Finset E → Q)
  (hbeside : ∀ v y a b, IsRegularEdge T v y → T.IsOrderedFace ![v, y, a] →
    T.IsOrderedFace ![v, y, b] → region {v, y, a} = region {v, y, b})
  (φ : Q → SimpleClass C) {r : SimpleClass C → k}
  (hθ : TensorCat.IsRibbon (twistIso : 𝟭 C ≅ 𝟭 C))
  (htw : ∀ a : SimpleClass C,
    (twistIso : 𝟭 C ≅ 𝟭 C).hom.app a.rep = r a ^ 2 • 𝟙 a.rep)
  (hr : ∀ a, r a ≠ 0)

open Classical in
/-- **The number of a true vertex**, summed over the indices between its blocks. -/
theorem sum_blockValue_trueCore (v : TrueVertex T)
    (P : JointIndex ε F hK n region φ k (.core v false) →
      JointIndex ε F hK n region φ k (.core v true) → ∀ c, JointIndex ε F hK n region φ k c)
    (hP0 : ∀ q q', P q q' (.core v false) = q) (hP1 : ∀ q q', P q q' (.core v true) = q')
    (i : ∀ m : Fin 4, EdgeIndex ε F k (φ ∘ region) (germEdge F (v.germ F m)))
    (hi : ∀ q q' m, P q q' (.step (v.germ F m) ⟨0, germSteps_length_pos ε F _ _⟩) = i m) :
    ∑ q, ∑ q', ∏ part : Fin 3,
        blockValue ε F hK n region hbeside φ hθ htw hr (P q q') (.trueCore v part) =
      blockWeight ε F region φ r (.trueCore v 1) *
        normalisedSixJ k twistIso colourObj
          (a := germLeg ε (φ ∘ region) v.1 (F.quadNumbering v.1 0)
            (F.side v.1 (F.quadNumbering v.1 0) 0))
          (b := germLeg ε (φ ∘ region) v.1 (F.quadNumbering v.1 0)
            (F.side v.1 (F.quadNumbering v.1 0) 1))
          (c := germLeg ε (φ ∘ region) v.1 (F.quadNumbering v.1 0)
            (F.side v.1 (F.quadNumbering v.1 0) 2))
          (d := germLeg ε (φ ∘ region) v.1 (F.quadNumbering v.1 1)
            (F.side v.1 (F.quadNumbering v.1 1) 1))
          (e := germLeg ε (φ ∘ region) v.1 (F.quadNumbering v.1 1)
            (F.side v.1 (F.quadNumbering v.1 1) 2))
          (f := germLeg ε (φ ∘ region) v.1 (F.quadNumbering v.1 2)
            (F.side v.1 (F.quadNumbering v.1 2) 1))
          (germBasis ε F hθ htw hr (φ ∘ region) (v.germ F 0) (i 0))
          (recast colourObj (germBasis ε F hθ htw hr (φ ∘ region) (v.germ F 1) (i 1)))
          (recast colourObj (germBasis ε F hθ htw hr (φ ∘ region) (v.germ F 2) (i 2)))
          (recast colourObj (germBasis ε F hθ htw hr (φ ∘ region) (v.germ F 3) (i 3))) := by
  let L := fun m l => germLeg ε (φ ∘ region) v.1 (F.quadNumbering v.1 m)
    (F.side v.1 (F.quadNumbering v.1 m) l)
  let G := fun m => germBasis ε F hθ htw hr (φ ∘ region) (v.germ F m) (i m)
  have hcol : ∀ v y a b, IsRegularEdge T v y → T.IsOrderedFace ![v, y, a] →
      T.IsOrderedFace ![v, y, b] → (φ ∘ region) {v, y, a} = (φ ∘ region) {v, y, b} :=
    fun v y a b hy ha hb => congrArg φ (hbeside v y a b hy ha hb)
  let π : Fin 4 → Fin 3 → Fin 3 := fun m => if 2 ≤ m then ![1, 2, 0] else id
  have hlist : ∀ m, stepListing ε F (v.germ F m) 0 =
      F.side v.1 (F.quadNumbering v.1 m) ∘ π m := fun m => by
    rw [stepListing_zero]
    exact congrArg (F.side v.1 (F.quadNumbering v.1 m) ∘ ·)
      (if_congr (trueGerm_flags F v m).1 rfl rfl)
  have hcore : ∀ m l, legColour (φ ∘ region) (coreLeg ε F (v.germ F m) l) = L m (π m l) :=
    fun m l => by
      refine (legColour_legStrand ε F hK hcol (v.germ F m) (Nat.zero_le _) l).trans ?_
      exact congrArg (germLeg ε (φ ∘ region) v.1 (F.quadNumbering v.1 m)) (congrFun (hlist m) l)
  have hfull : ∀ m l, legColour (φ ∘ region) (fullLeg ε F (v.germ F m) l) = L m l := fun m l => by
    obtain ⟨l', rfl⟩ : ∃ l', π m l' = l := by
      have : ∀ m l, ∃ l', (if (2 : Fin 4) ≤ m then ![1, 2, 0] else id) l' = (l : Fin 3) := by
        decide
      exact this m l
    rw [← hcore, coreLeg_eq]
    refine congrArg (fun f : Fin 3 → Fin 3 => legColour (φ ∘ region)
      (fullLeg ε F (v.germ F m) (f l'))) ?_
    exact (if_congr (trueGerm_flags F v m).1 rfl rfl).symm
  have hopp : ∀ {p q : Fin 4} {i j : Fin 3}, planarTarget p i = q → planarTarget q j = p →
      L q j = negLeg (L p i) := fun {p q i j} h h' => by
    rw [← hfull, ← hfull, fullLeg_true ε F hK v h h']
    rfl
  have h10 := hopp (p := 0) (q := 1) (i := 2) (j := 0) (by decide) (by decide)
  have h22 := hopp (p := 0) (q := 2) (i := 0) (j := 2) (by decide) (by decide)
  have h20 := hopp (p := 1) (q := 2) (i := 2) (j := 0) (by decide) (by decide)
  have h30 := hopp (p := 2) (q := 3) (i := 1) (j := 0) (by decide) (by decide)
  have h31 := hopp (p := 1) (q := 3) (i := 1) (j := 1) (by decide) (by decide)
  have h32 := hopp (p := 0) (q := 3) (i := 1) (j := 2) (by decide) (by decide)
  have hneg : ∀ x : SimpleClass C × Bool, negLeg (negLeg x) = x := by
    rintro ⟨_, _ | _⟩ <;> rfl
  have hy0 : colouredEnds ε F hK n region φ (.inl (.core v false)) =
      [legEnd (L 0 0), legEnd (L 0 1), legEnd (L 1 1), legEnd (L 1 2)] := by
    rw [colouredEnds_core ε F hK n region hbeside φ v false]
    simp only [cond_false, hlist]
    rfl
  have hy1 : colouredEnds ε F hK n region φ (.inl (.core v true)) =
      [legEnd (negLeg (L 1 1)), legEnd (negLeg (L 0 1)), legEnd (negLeg (L 0 0)),
        legEnd (negLeg (L 1 2))] := by
    rw [colouredEnds_core ε F hK n region hbeside φ v true, ← h31, ← h32, ← h22, ← h20]
    simp only [cond_true, hlist]
    rfl
  let b0 := jointBasis ε F hK n region hbeside φ hθ htw hr (.core v false)
  let b1 := jointBasis ε F hK n region hbeside φ hθ htw hr (.core v true)
  let f₁ : multiplicitySpace colourObj (negLeg (L 0 2)) (L 1 1) (L 1 2) := recast colourObj (G 1)
  let f₂ : multiplicitySpace colourObj (negLeg (L 1 2)) (L 2 1) (negLeg (L 0 0)) :=
    recast colourObj (G 2)
  let f₃ : multiplicitySpace colourObj (negLeg (L 2 1)) (negLeg (L 1 1)) (negLeg (L 0 1)) :=
    recast colourObj (G 3)
  let J0 := joinedVector (G 0) f₁
  let J1 := joinedVector (swapLast k colourObj r (swapFirst k colourObj r f₃))
    (recast colourObj (swapLast k colourObj r (swapFirst k colourObj r f₂)) :
      multiplicitySpace colourObj (negLeg (negLeg (L 2 1))) (negLeg (L 0 0)) (negLeg (L 1 2)))
  have ha : dualEnds (colouredEnds ε F hK n region φ (.inl (.core v false))) =
      [legEnd (negLeg (L 1 2)), legEnd (negLeg (L 1 1)), legEnd (negLeg (L 0 1)),
        legEnd (negLeg (L 0 0))] :=
    congrArg dualEnds hy0
  let S := eqToHom (congrArg (endsObject fun Z : C => Z) hy1) ≫
    shiftLast (fun Z : C => Z) (legEnd (negLeg (L 1 2))) (legEnd (negLeg (L 1 1)))
      (legEnd (negLeg (L 0 1))) (legEnd (negLeg (L 0 0))) ≫
    eqToHom (congrArg (endsObject fun Z : C => Z) ha.symm)
  have hturn : ∀ m, 2 ≤ m →
      stepBasis ε F hθ htw hr (φ ∘ region) (v.germ F m) 0 (Nat.zero_le _) (i m) =
        recast colourObj (swapLast k colourObj r (swapFirst k colourObj r (G m))) := fun m hm => by
    have hp := (F.side_spec _ _ (v.germ F m).2).1
    have hq : stepListing ε F (v.germ F m) 0 =
        ![F.side (v.germ F m).1.1 (v.germ F m).1.2 1, F.side (v.germ F m).1.1 (v.germ F m).1.2 2,
          F.side (v.germ F m).1.1 (v.germ F m).1.2 0] := by
      rw [hlist m]
      funext l
      simp only [π, if_pos hm, Function.comp_apply]
      fin_cases l <;> rfl
    rw [stepBasis_apply, ← recast_relist _ hq.symm]
    refine congrArg (recast colourObj) ?_
    have hrange := fun l => Set.mem_range_self (f := F.side (v.germ F m).1.1 (v.germ F m).1.2) l
    have hinj : Function.Injective ![F.side (v.germ F m).1.1 (v.germ F m).1.2 1,
        F.side (v.germ F m).1.1 (v.germ F m).1.2 0, F.side (v.germ F m).1.1 (v.germ F m).1.2 2] := by
      intro a b h
      fin_cases a <;> fin_cases b <;> simp_all [hp.eq_iff]
    refine (relist_swapLast hθ htw hr _ hp hinj (fun l => by fin_cases l <;> exact hrange _)
      _).trans ?_
    refine congrArg (swapLast k colourObj r) ?_
    refine (relist_swapFirst hθ htw hr _ hp hp hrange _).trans ?_
    exact congrArg (swapFirst k colourObj r) (relist_self _ _ _)
  have hvalue : ∀ q q', ∏ part : Fin 3,
      blockValue ε F hK n region hbeside φ hθ htw hr (P q q') (.trueCore v part) =
        endScalar k (X := 𝟙_ C)
            ((J0 ≫ eqToHom (congrArg (endsObject fun Z : C => Z) hy0.symm)) ≫ traceDual b0 q) *
          endScalar k (X := 𝟙_ C) ((b1 q' ≫ S) ≫
            mirrorFunctional (Coupon := NoCoupon C) (fun Z : C => Z) (noCouponMap _) (b0 q)) *
          endScalar k (X := 𝟙_ C)
            ((J1 ≫ eqToHom (congrArg (endsObject fun Z : C => Z) hy1.symm)) ≫
              traceDual b1 q') := by
    intro q q'
    have hstep : ∀ m, IsLegMirrorAt (k := k) (sideEnds (colouredEnds ε F hK n region φ))
        (rowFunctional ε F hK n region hbeside φ hθ htw hr (P q q'))
        (coreSide ε F (v.germ F m))
        (stepBasis ε F hθ htw hr (φ ∘ region) (v.germ F m) 0 (Nat.zero_le _) (i m)) := fun m => by
      rw [← hi q q' m]
      exact isLegMirrorAt_step ε F hK n region hbeside φ hθ htw hr (P q q') (v.germ F m)
        ⟨0, germSteps_length_pos ε F _ _⟩
    rw [Fin.prod_univ_three]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
    · obtain ⟨d, hd, hv⟩ :=
        exists_blockValue ε F hK n region hbeside φ hθ htw hr (P q q') (.trueCore v 0)
      rw [hv]
      generalize hL : (blockShape ε F (.trueCore v 0)).fingerList.map
        (blockSide ε F (.trueCore v 0)) = M at d hd
      have hfin : [coreSide ε F (v.germ F 0), (.inl (.core v false), true),
          coreSide ε F (v.germ F 1)] = M := by
        rw [← hL]
        rfl
      subst hfin
      have hw : d.slices = barSlices (legEnd (negLeg (L 0 2))) (legEnd (negLeg (L 0 1)))
          (legEnd (negLeg (L 0 0))) (legEnd (L 1 1)) (legEnd (L 1 2)) := by
        rw [hd]
        change RowShape.slices _ RowShape.bar = _
        rw [show L 0 2 = _ from (hcore 0 2).symm, show L 0 1 = _ from (hcore 0 1).symm,
          show L 0 0 = _ from (hcore 0 0).symm, show L 1 1 = _ from (hcore 1 1).symm,
          show L 1 2 = _ from (hcore 1 2).symm]
        rfl
      have hx : IsLegMirrorAt (k := k) (sideEnds (colouredEnds ε F hK n region φ))
          (rowFunctional ε F hK n region hbeside φ hθ htw hr (P q q'))
          (coreSide ε F (v.germ F 0)) (G 0) := by
        have h' := (hstep 0).recast (p' := L 0 0) (q' := L 0 1) (s' := L 0 2)
          (by rw [hlist 0]; rfl) (by rw [hlist 0]; rfl) (by rw [hlist 0]; rfl)
        refine h'.congr_vector ?_
        rw [stepBasis_apply]
        exact ((recast_relist _ (hlist 0) _).trans (relist_self _ _ _)).symm
      have hz : IsLegMirrorAt (k := k) (sideEnds (colouredEnds ε F hK n region φ))
          (rowFunctional ε F hK n region hbeside φ hθ htw hr (P q q'))
          (coreSide ε F (v.germ F 1)) f₁ := by
        have h' := ((hstep 1).recast (p' := L 1 0) (q' := L 1 1) (s' := L 1 2)
          (by rw [hlist 1]; rfl) (by rw [hlist 1]; rfl) (by rw [hlist 1]; rfl)).recast
            (p' := negLeg (L 0 2)) h10 rfl rfl
        refine h'.congr_vector ?_
        refine congrArg (recast colourObj) ?_
        rw [stepBasis_apply]
        exact ((recast_relist _ (hlist 1) _).trans (relist_self _ _ _)).symm
      refine (congrArg (endScalar k (X := 𝟙_ C)) (barValue _ _ d hw hx hy0 hz)).trans ?_
      refine (congrArg (endScalar k (X := 𝟙_ C)) (Category.assoc _ _ _).symm).trans ?_
      exact congrArg (fun z => endScalar k (X := 𝟙_ C) (_ ≫ traceDual b0 z)) (hP0 q q')
    · obtain ⟨d, hd, hv⟩ :=
        exists_blockValue ε F hK n region hbeside φ hθ htw hr (P q q') (.trueCore v 1)
      rw [hv]
      generalize hL : (blockShape ε F (.trueCore v 1)).fingerList.map
        (blockSide ε F (.trueCore v 1)) = M at d hd
      have hfin : [((.inl (.core v false), false) : RowJoint ε F × Bool),
          (.inl (.core v true), false)] = M := by
        rw [← hL]
        rfl
      subst hfin
      have hw : d.slices = shiftSlices (legEnd (negLeg (L 1 2))) (legEnd (negLeg (L 1 1)))
          (legEnd (negLeg (L 0 1))) (legEnd (negLeg (L 0 0))) := by
        rw [hd]
        change RowShape.slices _ RowShape.shift = _
        rw [show L 0 0 = _ from (hcore 0 0).symm, show L 0 1 = _ from (hcore 0 1).symm,
          show L 1 1 = _ from (hcore 1 1).symm, show L 1 2 = _ from (hcore 1 2).symm]
        rfl
      have hb : IsMirrorAt (fun Z : C => Z) (sideEnds (colouredEnds ε F hK n region φ))
          (rowFunctional ε F hK n region hbeside φ hθ htw hr (P q q'))
          (.inl (.core v true), false)
          (b1 q' ≫ eqToHom (congrArg (endsObject fun Z : C => Z) hy1)) := by
        refine ⟨congrArg dualEnds hy1, ?_⟩
        rw [mirrorFunctional_comp_eqToHom (fun Z : C => Z) hy1, eqToHom_trans_assoc]
        refine Eq.trans ?_ (Category.id_comp _).symm
        exact congrArg (fun z => mirrorFunctional (Coupon := NoCoupon C) (fun Z : C => Z)
          (noCouponMap _) (b1 z)) (hP1 q q')
      refine (congrArg (endScalar k (X := 𝟙_ C))
        (closeRow_shift (fun Z : C => Z) _ _ d hw ha hb)).trans ?_
      refine congrArg (endScalar k (X := 𝟙_ C)) ?_
      simp only [S, Category.assoc]
      refine congrArg (fun u => b1 q' ≫ eqToHom _ ≫ shiftLast _ _ _ _ _ ≫ eqToHom _ ≫ u) ?_
      exact congrArg (fun z => mirrorFunctional (Coupon := NoCoupon C) (fun Z : C => Z)
        (noCouponMap _) (b0 z)) (hP0 q q')
    · obtain ⟨d, hd, hv⟩ :=
        exists_blockValue ε F hK n region hbeside φ hθ htw hr (P q q') (.trueCore v 2)
      rw [hv]
      generalize hL : (blockShape ε F (.trueCore v 2)).fingerList.map
        (blockSide ε F (.trueCore v 2)) = M at d hd
      have hfin : [coreSide ε F (v.germ F 3), (.inl (.core v true), true),
          coreSide ε F (v.germ F 2)] = M := by
        rw [← hL]
        rfl
      subst hfin
      have hw : d.slices = barSlices (legEnd (negLeg (negLeg (L 2 1))))
          (legEnd (negLeg (negLeg (L 0 1)))) (legEnd (negLeg (negLeg (L 1 1))))
          (legEnd (negLeg (L 0 0))) (legEnd (negLeg (L 1 2))) := by
        rw [hd, ← h30, ← h32, ← h31, ← h22, ← h20]
        change RowShape.slices _ RowShape.bar = _
        rw [show L 3 0 = _ from (hcore 3 2).symm, show L 3 2 = _ from (hcore 3 1).symm,
          show L 3 1 = _ from (hcore 3 0).symm, show L 2 2 = _ from (hcore 2 1).symm,
          show L 2 0 = _ from (hcore 2 2).symm]
        rfl
      have hx : IsLegMirrorAt (k := k) (sideEnds (colouredEnds ε F hK n region φ))
          (rowFunctional ε F hK n region hbeside φ hθ htw hr (P q q'))
          (coreSide ε F (v.germ F 3)) (swapLast k colourObj r (swapFirst k colourObj r f₃)) := by
        have h' := (hstep 3).recast (p' := negLeg (L 1 1)) (q' := negLeg (L 0 1))
          (s' := negLeg (L 2 1))
          (by rw [hlist 3]; exact h31) (by rw [hlist 3]; exact h32) (by rw [hlist 3]; exact h30)
        refine h'.congr_vector ?_
        rw [hturn 3 (by decide), recast_recast colourObj _
          (by rw [hlist 3]; rfl) (by rw [hlist 3]; rfl) (by rw [hlist 3]; rfl)]
        exact (turn_recast r h30 h31 h32 (G 3)).symm
      have hz : IsLegMirrorAt (k := k) (sideEnds (colouredEnds ε F hK n region φ))
          (rowFunctional ε F hK n region hbeside φ hθ htw hr (P q q'))
          (coreSide ε F (v.germ F 2))
          (recast colourObj (swapLast k colourObj r (swapFirst k colourObj r f₂)) :
            multiplicitySpace colourObj (negLeg (negLeg (L 2 1))) (negLeg (L 0 0))
              (negLeg (L 1 2))) := by
        have h' := ((hstep 2).recast (p' := L 2 1) (q' := negLeg (L 0 0)) (s' := negLeg (L 1 2))
          (by rw [hlist 2]; rfl) (by rw [hlist 2]; exact h22) (by rw [hlist 2]; exact h20)).recast
            (p' := negLeg (negLeg (L 2 1))) (hneg _).symm rfl rfl
        refine h'.congr_vector ?_
        refine congrArg (recast colourObj) ?_
        rw [hturn 2 (by decide), recast_recast colourObj _
          (by rw [hlist 2]; rfl) (by rw [hlist 2]; rfl) (by rw [hlist 2]; rfl)]
        exact (turn_recast r h20 rfl h22 (G 2)).symm
      refine (congrArg (endScalar k (X := 𝟙_ C)) (barValue _ _ d hw hx hy1 hz)).trans ?_
      refine (congrArg (endScalar k (X := 𝟙_ C)) (Category.assoc _ _ _).symm).trans ?_
      exact congrArg (fun z => endScalar k (X := 𝟙_ C) (_ ≫ traceDual b1 z)) (hP1 q q')
  rw [Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => hvalue q q',
    sum_sum_traceDual_mirror]
  erw [mirrorFunctional_comp_eqToHom (fun Z : C => Z) hy0.symm]
  simp only [S, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc]
  refine (congrArg (endScalar k (X := 𝟙_ C)) (congrArg (_ ≫ ·) (Category.id_comp _))).trans
    ((endScalar_shift_mirror_joined hθ htw hr (G 0) f₁ f₂ f₃).trans ?_)
  congr 1
  simp only [blockWeight, Fin.prod_univ_succ]
  have hc : (φ ∘ region) (arcStrand ε F (.trueCore v 1) 3).1.1 = (L 1 2).1 :=
    congrArg Prod.fst (hcore 1 2)
  simp [blockShape, RowShape.halves, ← hc]

end Canon.ShadowRow

end
