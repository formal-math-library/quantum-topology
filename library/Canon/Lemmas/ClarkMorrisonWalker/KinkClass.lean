/-
The class of two discs in the complex of the unknot with one negative crossing.
-/
import Canon.BarNatan.LinkCode
import Canon.ClarkMorrisonWalker.Cube
import Canon.ClarkMorrisonWalker.MovieClass
import Canon.Lemmas.ClarkMorrisonWalker.DottedDiscs
import Canon.Lemmas.ClarkMorrisonWalker.HomologyGrading

/-!
# A class of the negative kink

The oriented state of the unknot with one negative crossing has two circles and stands in height
zero, where every chain is a cycle.  Closed by discs with one dot, the two discs without dots have
value one, and what comes through the saddle has two dots on one component, hence value zero.  So
the class of the two discs is in one quantum degree alone, two above the shift of its state.

## Main results

* `ClarkMorrisonWalker.KinkClass.kinkClass_mem`, `kinkClass_notMem`.
-/

namespace ClarkMorrisonWalker.KinkClass

open BarNatan CategoryTheory Sum

/-- The diagram of the unknot with one negative crossing. -/
def negativeKink : OrientedTangleDiagram [] where
  toTangleDiagram := TangleDiagram.ofTable 0 1 ![1, 0, 3, 2] (fun _ => false) 3 ![2, 0, 2, 1] 2
  start := OrientedTangleDiagram.tableStart 0 1 ![false, true, true, false]
  start_pair := by decide +revert
  start_opp := by decide +revert
  start_outer := fun q => q.elim0
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- The code of the negative kink. -/
abbrev kinkPD : Diagram.PD := negativeKink.toCode.1

/-- Its direction. -/
abbrev kinkOut : kinkPD.Orientation := negativeKink.toCode.2

section Closing

open DisorientedSurface

variable {A : DisorientedSmoothing}

/-- A closed surface has value zero if on one component of its upper half there are two dots. -/
theorem value_comp_eq_zero (f : DisorientedSurface DisorientedSmoothing.empty A)
    (g : DisorientedSurface A DisorientedSmoothing.empty) (k : g.Component) (hk : 2 ≤ g.dotsOn k) :
    ClosedValue.cobordismValue
      ((DisorientedCobordism.mk f).comp (DisorientedCobordism.mk g)) = 0 := by
  classical
  let e := f.componentComp g
  refine if_neg fun hw => ?_
  have h1 : (f.comp g).dotsOn (e.symm (Quot.mk _ (inr k))) = 1 := hw.2 _
  have := Fintype.ofFinite f.Region
  have := Fintype.ofFinite g.Region
  have hle : g.dotsOn k ≤ (f.comp g).dotsOn (e.symm (Quot.mk _ (inr k))) := by
    refine le_of_le_of_eq ?_ (fiberSum_fiberSum (Sum.elim f.dots g.dots)
      (Quot.mk (f.RegionJoined g)) (f.comp g).compOf _).symm
    rw [fiberSum_elim]
    refine le_trans ?_ (Nat.le_add_left _ _)
    simp only [DisorientedSurface.dotsOn, fiberSum, finsum_eq_sum_of_fintype]
    refine Finset.sum_le_sum fun r _ => ?_
    by_cases hr : g.compOf r = k
    · rw [if_pos hr, if_pos]
      refine e.injective ((Equiv.apply_symm_apply e _).symm ▸ ?_)
      exact congrArg (fun c => Quot.mk _ (inr c)) hr
    · rw [if_neg hr]; exact Nat.zero_le _
  omega

end Closing

section Kink

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- The state with the one crossing resolved in the disoriented way. -/
abbrev stateA : kinkPD.State := fun _ => false

/-- The oriented state. -/
abbrev stateB : kinkPD.State := fun _ => true

instance : IsEmpty (kinkPD.disorientedSmoothing kinkOut stateB).Source :=
  ⟨fun c => (show ∀ c, ¬ kinkPD.IsDisorientedAt kinkOut stateB c by decide +kernel) c.1 c.2⟩

instance : IsEmpty (kinkPD.disorientedSmoothing kinkOut stateB).Sink :=
  ⟨fun c => (show ∀ c, ¬ kinkPD.IsDisorientedAt kinkOut stateB c by decide +kernel) c.1 c.2⟩

/-- The saddle of the negative kink, capped by discs with one dot, has two dots on one component. -/
theorem exists_two_dots :
    let g := (kinkPD.saddleSurface kinkOut stateA stateB).comp (DottedDiscs.caps fun _ => 1)
    ∃ k : g.Component, 2 ≤ g.dotsOn k := by
  intro g
  let S := kinkPD.saddleSurface kinkOut stateA stateB
  let L : DisorientedSurface (kinkPD.disorientedSmoothing kinkOut stateB) _ :=
    DottedDiscs.caps fun _ => 1
  let e := S.componentComp L
  let Src := {c : kinkPD.Crossing // kinkPD.IsDisorientedAt kinkOut stateA c}
  have hc : kinkPD.IsDisorientedAt kinkOut stateA (0 : Fin 1) :=
    (show ∀ c, kinkPD.IsDisorientedAt kinkOut stateA c by decide +kernel) (0 : Fin 1)
  have hsub : ∀ c : Src, c = ⟨(0 : Fin 1), hc⟩ := fun c =>
    Subtype.ext (Subsingleton.elim (α := Fin 1) _ _)
  have hlie : ∀ t : kinkPD.UnmarkedCircle kinkOut stateB, ∃ (c : Src) (b : Bool),
      kinkPD.dartCircle stateB (kinkPD.markDart kinkOut stateA ((c, false), b)).1 = t.1 := by
    decide +kernel
  classical
  let z : S.Seam := S.seamOf (inl (inl ⟨(0 : Fin 1), hc⟩))
  have hup : ∀ t, S.compOf (S.regionOf (inr (inl t))) = S.seamComp z := by
    intro t
    obtain ⟨c, b, ht⟩ := hlie t
    have hstep : S.regionOf (sidePiece S.seamOf (inl (inl c)) b) = S.regionOf (inr (inl t)) := by
      refine Quot.sound (.inr ⟨inl (inr (c, b)), inr (inl t), ⟨inl (inl _), inr (inl _),
        ⟨inl _, rfl, rfl⟩, .inl (Relation.EqvGen.refl _), .inr ht⟩, rfl, rfl⟩)
    rw [← hstep]
    refine (S.compOf_side _ _).trans ?_
    rw [hsub c]
  let t₀ : kinkPD.UnmarkedCircle kinkOut stateB :=
    Classical.choice (Fintype.card_pos_iff.1 (by decide +kernel))
  refine ⟨e.symm (Quot.mk _ (inl (S.seamComp z))), ?_⟩
  refine le_of_le_of_eq ?_ (DisorientedSurface.fiberSum_fiberSum (Sum.elim S.dots L.dots)
    (Quot.mk (S.RegionJoined L)) g.compOf _).symm
  rw [DisorientedSurface.fiberSum_elim]
  refine le_trans ?_ (Nat.le_add_left _ _)
  have hall : ∀ t, g.compOf (Quot.mk _ (inr t)) = e.symm (Quot.mk _ (inl (S.seamComp z))) := by
    intro t
    refine e.injective ((Equiv.apply_symm_apply e _).symm ▸ ?_)
    refine (Quot.sound ⟨Quot.mk _ (inl t), ?_, rfl⟩).symm
    exact congrArg inl (hup t).symm
  refine le_of_le_of_eq ?_ (finsum_congr fun t => (if_pos (hall t)).symm)
  show 2 ≤ ∑ᶠ _t : kinkPD.UnmarkedCircle kinkOut stateB, 1
  rw [finsum_eq_sum_of_fintype]
  decide +kernel

variable [Algebra R (ZMod 2)]

/-- A combination of closed cobordisms of a degree other than zero is the class of one of value
zero. -/
theorem exists_value_zero {n : ℤ} (hn : n ≠ 0)
    {x : (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶ DisCob.of _}
    (hx : x ∈ DisCob.ofDegree R ω n DisorientedSmoothing.empty DisorientedSmoothing.empty) :
    ∃ z, x = (DisCob.classFunctor R ω).map z ∧ ClosedValue.combinationValue z = 0 := by
  induction hx using Submodule.span_induction with
  | zero => exact ⟨0, ((DisCob.classFunctor R ω).map_zero _ _).symm, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨z, rfl, hz⟩ := hx
    obtain ⟨w, rfl, hw⟩ := hy
    exact ⟨z + w, ((DisCob.classFunctor R ω).map_add).symm, by rw [map_add, hz, hw, add_zero]⟩
  | smul c x _ hx =>
    obtain ⟨z, rfl, hz⟩ := hx
    exact ⟨c • z, rfl, by rw [map_smul, hz, smul_zero]⟩
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    refine ⟨Finsupp.single g 1, rfl, (Finsupp.linearCombination_single _ _ _).trans ?_⟩
    rw [one_smul]
    exact ((show ∀ v : ZMod 2, v = 0 ∨ v = 1 by decide) _).resolve_right fun h =>
      DisCob.ofCobordism_notMem_ofDegree ω hn g h (Submodule.subset_span ⟨g, hg, rfl⟩)

/-- What the saddle carries over, added to anything of a degree other than two, is not the pair of
discs without dots. -/
theorem comp_saddle_add_ne {n : ℤ} (hn : n ≠ 2)
    (x : (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶
      DisCob.of (kinkPD.disorientedSmoothing kinkOut stateA))
    {w : (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶
      DisCob.of (kinkPD.disorientedSmoothing kinkOut stateB)}
    (hw : w ∈ DisCob.ofDegree R ω n DisorientedSmoothing.empty
      (kinkPD.disorientedSmoothing kinkOut stateB)) :
    x ≫ DisCob.ofSurface (kinkPD.saddleSurface kinkOut stateA stateB) + w ≠
      DisCob.ofSurface (DottedDiscs.cups fun _ => 0) := by
  intro h
  let L : DisorientedSurface (kinkPD.disorientedSmoothing kinkOut stateB) _ :=
    DottedDiscs.caps fun _ => 1
  let W := (kinkPD.saddleSurface kinkOut stateA stateB).comp L
  obtain ⟨k, hk⟩ := exists_two_dots
  have : (DisCob.classFunctor R ω).Full :=
    inferInstanceAs (CategoryTheory.Quotient.functor (relationRel ω)).Full
  obtain ⟨y, rfl⟩ := (DisCob.classFunctor R ω).map_surjective x
  let hW : Free.of R (kinkPD.disorientedSmoothing kinkOut stateA) ⟶
      Free.of R DisorientedSmoothing.empty := Finsupp.single (DisorientedCobordism.mk W) 1
  have h0 : ∀ y : Free.of R DisorientedSmoothing.empty ⟶
      Free.of R (kinkPD.disorientedSmoothing kinkOut stateA),
      ClosedValue.combinationValue (y ≫ hW) = 0 := by
    intro y
    induction y using Finsupp.induction_linear with
    | zero => rw [Limits.zero_comp, map_zero]
    | add a b ha hb => rw [Preadditive.add_comp, map_add, ha, hb, add_zero]
    | single a c =>
      refine (congrArg ClosedValue.combinationValue (Free.single_comp_single ..)).trans ?_
      refine (Finsupp.linearCombination_single _ _ _).trans ?_
      induction a using Quotient.ind with | _ f => ?_
      refine (congrArg ((c * 1) • ·) (value_comp_eq_zero f W k hk)).trans (smul_zero _)
  let hV : Free.of R DisorientedSmoothing.empty ⟶ Free.of R DisorientedSmoothing.empty :=
    Finsupp.single ((DisorientedCobordism.mk (DottedDiscs.cups fun _ => 0)).comp
      (DisorientedCobordism.mk L)) 1
  let cy : (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶
      DisCob.of (kinkPD.disorientedSmoothing kinkOut stateA) :=
    (DisCob.classFunctor R ω).map y
  have e₁ : (DisCob.classFunctor R ω).map (y ≫ hW) = cy ≫ DisCob.ofSurface W :=
    (DisCob.classFunctor R ω).map_comp y hW
  have e₂ : (DisCob.ofSurface W : (DisCob.of _ : DisCob R ω) ⟶ _) =
      DisCob.ofSurface (kinkPD.saddleSurface kinkOut stateA stateB) ≫ DisCob.ofSurface L :=
    (DisCob.ofCobordism_comp (DisorientedCobordism.mk
      (kinkPD.saddleSurface kinkOut stateA stateB)) (DisorientedCobordism.mk L)).symm
  have hL : (DisCob.ofSurface L : (DisCob.of _ : DisCob R ω) ⟶ _) ∈ DisCob.ofDegree R ω (-2)
      (kinkPD.disorientedSmoothing kinkOut stateB) DisorientedSmoothing.empty := by
    refine Submodule.subset_span ⟨DisorientedCobordism.mk L, ?_, rfl⟩
    show L.eulerChar - 2 * ∑ᶠ _r : kinkPD.UnmarkedCircle kinkOut stateB, ((1 : ℕ) : ℤ) = _
    rw [DisorientedSurface.eulerChar, DisorientedSurface.natCard_entry]
    show ∑ᶠ _r : kinkPD.UnmarkedCircle kinkOut stateB, (1 : ℤ) -
      ((Nat.card (kinkPD.disorientedSmoothing kinkOut stateB).Sink + Nat.card PEmpty : ℕ) :
        ℤ) - _ = _
    simp only [finsum_eq_sum_of_fintype, Nat.card_of_isEmpty, Finset.sum_const, Finset.card_univ]
    rw [show Fintype.card (kinkPD.UnmarkedCircle kinkOut stateB) = 2 by decide +kernel]
    norm_num
  obtain ⟨z, hz, hz0⟩ := exists_value_zero (n := n + -2) (by omega)
    (DisCob.comp_mem_ofDegree rfl hw hL)
  have e₃ : cy ≫ (DisCob.ofSurface (kinkPD.saddleSurface kinkOut stateA stateB) ≫
      DisCob.ofSurface L) + w ≫ DisCob.ofSurface L =
        DisCob.ofSurface (DottedDiscs.cups fun _ => 0) ≫ DisCob.ofSurface L :=
    (congrArg (· + _) (Category.assoc _ _ _).symm).trans
      ((Preadditive.add_comp _ _ _ _ _ _).symm.trans (congrArg (· ≫ DisCob.ofSurface L) h))
  have he : (DisCob.classFunctor R ω).map (y ≫ hW + z) = (DisCob.classFunctor R ω).map hV := by
    refine ((DisCob.classFunctor R ω).map_add).trans ?_
    refine (congrArg₂
      (fun a b : (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶
        DisCob.of DisorientedSmoothing.empty => a + b)
      (e₁.trans (congrArg (cy ≫ ·) e₂)) hz.symm).trans ?_
    exact e₃.trans (DisCob.ofCobordism_comp _ _)
  have h1 := ClosedValue.combinationValue_eq_zero (ω := ω)
    ((CategoryTheory.Quotient.functor_map_eq_iff (relationRel ω) (y ≫ hW + z) hV).1 he)
  rw [map_sub, map_add, h0 y, hz0, add_zero, zero_sub, neg_eq_zero] at h1
  have hv : ClosedValue.cobordismValue
      ((DisorientedCobordism.mk (DottedDiscs.cups fun _ => 0)).comp
        (DisorientedCobordism.mk L)) = 1 := by
    refine Eq.trans ?_ (DottedDiscs.value_product
      (S := kinkPD.disorientedSmoothing kinkOut stateB) (fun _ => 0) (fun _ => 1) fun _ => rfl)
    exact (congrArg (fun a => ClosedValue.cobordismValue (DisorientedCobordism.comp a _))
      (Quotient.sound (DisorientedSurface.isHomeomorphic_comp_product _))).symm
  exact zero_ne_one (h1.symm.trans ((Finsupp.linearCombination_single _ _ _).trans
    ((one_smul _ _).trans hv)))

variable (R ω) in
/-- The complex of the negative kink. -/
noncomputable abbrev kinkComplex : CochainComplex (Mat_ (DisCob R ω)) ℤ :=
  recordComplex R ω negativeKink

omit [Algebra R (ZMod 2)] in
/-- The oriented state stands shifted by the writhe, minus one. -/
theorem stateShift_stateB (p : ((kinkComplex R ω).X 0).ι) :
    recordShifts R ω negativeKink 0 p = -1 := by
  show kinkPD.stateShift kinkOut p.1 = -1
  revert p
  show ∀ p : kinkPD.StateLayer kinkOut 0, kinkPD.stateShift kinkOut p.1 = -1
  decide +kernel

omit [Algebra R (ZMod 2)] in
/-- The states of height zero are the oriented state. -/
theorem eq_stateB : ∀ p : ((kinkComplex R ω).X 0).ι, p.1 = stateB :=
  show ∀ p : kinkPD.StateLayer kinkOut 0, p.1 = stateB by decide +kernel

/-- The discs without dots on the two circles of the oriented state. -/
noncomputable def discChain : Chains (kinkComplex R ω) 0 := fun p =>
  @DisCob.ofSurface DisorientedSmoothing.empty
    (DisCob.smoothing (((kinkComplex R ω).X 0).X p)) R _ ω
    (Eq.mpr (congrArg (fun s => DisorientedSurface DisorientedSmoothing.empty
      (kinkPD.disorientedSmoothing kinkOut s)) (eq_stateB p)) (DottedDiscs.cups fun _ => 0))

omit [Algebra R (ZMod 2)] in
/-- Above height zero there is no state, so every chain there is a cycle. -/
theorem chainsD_eq_zero (x : Chains (kinkComplex R ω) 0) :
    x ∈ LinearMap.ker (chainsD (kinkComplex R ω) 0 (0 + 1)) :=
  have : IsEmpty ((kinkComplex R ω).X (0 + 1)).ι :=
    show IsEmpty (kinkPD.StateLayer kinkOut (0 + 1)) by
      rw [← Fintype.card_eq_zero_iff]; decide +kernel
  LinearMap.mem_ker.2 (funext fun i => isEmptyElim i)

/-- The class of the two discs. -/
noncomputable def kinkClass : (khFunctor R ω 0).obj (kinkComplex R ω) :=
  cycleClass (kinkComplex R ω) 0 ⟨discChain, chainsD_eq_zero _⟩

omit [Algebra R (ZMod 2)] in
/-- The class is in the quantum degree two above the shift of the oriented state. -/
theorem kinkClass_mem (s : ∀ r, ((kinkComplex R ω).X r).ι → ℤ) (hs : ∀ p, s 0 p = -1) :
    (kinkClass : (khFunctor R ω 0).obj (kinkComplex R ω)) ∈
      homologyPart (kinkComplex R ω) s 0 1 := by
  refine (map_cycleClass_eq_homologyPart (kinkComplex R ω) s 0 1).le
    (LinearMap.mem_range_self _ (⟨discChain, ?_, chainsD_eq_zero _⟩ :
      homogeneousCycles (kinkComplex R ω) s 0 1))
  refine Submodule.mem_pi.2 fun p _ => ?_
  obtain ⟨p, hp'⟩ := p
  obtain rfl : p = stateB := eq_stateB (R := R) (ω := ω) ⟨p, hp'⟩
  show _ ∈ DisCob.ofDegree R ω (1 - s 0 ⟨stateB, hp'⟩) DisorientedSmoothing.empty
    (kinkPD.disorientedSmoothing kinkOut stateB)
  refine Submodule.subset_span ⟨DisorientedCobordism.mk (DottedDiscs.cups fun _ => 0), ?_, rfl⟩
  refine Eq.trans ?_ (congrArg ((1 : ℤ) - ·) (hs ⟨stateB, hp'⟩)).symm
  show (DottedDiscs.cups (S := kinkPD.disorientedSmoothing kinkOut stateB)
    fun _ => 0).eulerChar - 2 * ∑ᶠ _r, ((0 : ℕ) : ℤ) = _
  rw [DisorientedSurface.eulerChar, DisorientedSurface.natCard_entry]
  show ∑ᶠ _r : kinkPD.UnmarkedCircle kinkOut stateB, (1 : ℤ) -
    ((Nat.card PEmpty + Nat.card (kinkPD.disorientedSmoothing kinkOut stateB).Source : ℕ) :
      ℤ) - _ = _
  simp only [finsum_eq_sum_of_fintype, Nat.card_of_isEmpty, Finset.sum_const, Finset.card_univ]
  rw [show Fintype.card (kinkPD.UnmarkedCircle kinkOut stateB) = 2 by decide +kernel]
  norm_num

/-- The class is in no other quantum degree, whatever the shifts: with the shift `a` of the
oriented state it avoids every degree but `a + 2`. -/
theorem kinkClass_notMem (s : ∀ r, ((kinkComplex R ω).X r).ι → ℤ) {a : ℤ}
    (hs : ∀ p, s 0 p = a) {j : ℤ} (hj : j ≠ a + 2) :
    (kinkClass : (khFunctor R ω 0).obj (kinkComplex R ω)) ∉
      homologyPart (kinkComplex R ω) s 0 j := by
  intro h
  obtain ⟨w, hw⟩ := (map_cycleClass_eq_homologyPart (kinkComplex R ω) s 0 j).ge h
  let w' : LinearMap.ker (chainsD (kinkComplex R ω) 0 (0 + 1)) := ⟨w.1, w.2.2⟩
  have hw' : cycleClass (kinkComplex R ω) 0 w' = kinkClass := hw
  obtain ⟨u, hu⟩ := (cycleClass_eq_zero_iff (kinkComplex R ω) (⟨discChain, chainsD_eq_zero _⟩ - w')).1
    (by rw [map_sub, hw']; exact sub_self _)
  let q₀ : ((kinkComplex R ω).X (0 - 1)).ι := show kinkPD.StateLayer kinkOut (0 - 1) from
    ⟨stateA, by decide +kernel⟩
  let p₀ : ((kinkComplex R ω).X 0).ι := show kinkPD.StateLayer kinkOut 0 from
    ⟨stateB, by decide +kernel⟩
  have hq : ∀ q : ((kinkComplex R ω).X (0 - 1)).ι, q.1 = stateA :=
    show ∀ q : kinkPD.StateLayer kinkOut (0 - 1), q.1 = stateA by decide +kernel
  have he : kinkPD.edgeMap kinkOut R ω stateA stateB =
      DisCob.ofSurface (kinkPD.saddleSurface kinkOut stateA stateB) := by
    have h1 : ∀ c, stateA c = false ∧ stateB = Function.update stateA c true := by decide +kernel
    have h2 : ∀ c, kinkPD.laterDisoriented kinkOut stateA c = 0 := by decide +kernel
    unfold Diagram.PD.edgeMap
    refine (Finset.sum_eq_single (0 : Fin 1) (fun c _ hc => absurd (Subsingleton.elim (α := Fin 1) c 0) hc)
      (fun hc => absurd (Finset.mem_univ _) hc)).trans ?_
    refine (if_pos (h1 (0 : Fin 1))).trans ?_
    exact (congrArg (fun n => (-1 : R) ^ n • _) (h2 (0 : Fin 1))).trans (by rw [pow_zero, one_smul])
  have hd : (kinkComplex R ω).d (0 - 1) 0 q₀ p₀ =
      DisCob.ofSurface (kinkPD.saddleSurface kinkOut stateA stateB) :=
    ((congrFun (congrFun (CochainComplex.of_d (kinkPD.cubeObj kinkOut R ω)
      (kinkPD.cubeDifferential kinkOut R ω) (0 - 1)) q₀) p₀).trans he)
  have hu₀ : (u q₀) ≫ (kinkComplex R ω).d (0 - 1) 0 q₀ p₀ = discChain p₀ - w.1 p₀ := by
    refine Eq.trans ?_ (congrFun hu p₀)
    exact Eq.symm ((matrixAct_apply _ u p₀).trans
      (Finset.sum_eq_single q₀ (fun q _ hne => absurd (Subtype.ext (hq q)) hne)
        fun h => absurd (Finset.mem_univ _) h))
  have hwmem : w.1 p₀ ∈ DisCob.ofDegree R ω (j - a) DisorientedSmoothing.empty
      (kinkPD.disorientedSmoothing kinkOut stateB) := by
    rw [← hs p₀]
    exact Submodule.mem_pi.1 w.2.1 p₀ (Set.mem_univ _)
  let x : (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶
      DisCob.of (kinkPD.disorientedSmoothing kinkOut stateA) := u q₀
  let y : (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶
      DisCob.of (kinkPD.disorientedSmoothing kinkOut stateB) := w.1 p₀
  have hu₁ : x ≫ DisCob.ofSurface (kinkPD.saddleSurface kinkOut stateA stateB) =
      DisCob.ofSurface (DottedDiscs.cups fun _ => 0) - y :=
    (congrArg (x ≫ ·) hd.symm).trans hu₀
  exact comp_saddle_add_ne (n := j - a) (by omega) x hwmem (eq_sub_iff_add_eq.1 hu₁)

end Kink

end ClarkMorrisonWalker.KinkClass
