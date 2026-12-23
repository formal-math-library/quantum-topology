/-
A closed third move whose maps are not homotopic to zero.
-/
import Canon.Lemmas.ClarkMorrisonWalker.ClosedByCaps
import Canon.Lemmas.ClarkMorrisonWalker.NestedClosure
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.ThirdMoveCore

/-!
# Zero is no map of a third move

Three strands with all crossings negative are closed up by nested arcs, from the end `0` to `5`,
from `1` to `4` and from `2` to `3`.  At the last state, all crossings with their `1`-smoothings,
both sides have three circles without marks and every saddle into it on the second side splits a
circle.  So closing the circles of that state by discs with one dot kills all boundaries, and
takes the entry of a map of the move, a cylinder, to one modulo two.

## Main results

* `ClarkMorrisonWalker.NestedClosure.not_isThirdMoveMap_zero`.
-/

namespace ClarkMorrisonWalker.NestedClosure

open BarNatan CategoryTheory Sum

/-- The label of a circle of the last state. -/
noncomputable def circleLabel₀ (C : (S₀ top₀).Circle) : Fin 3 :=
  label₀ (exists_dart₀ C).choose

/-- The label of a circle after the slide. -/
noncomputable def circleLabel₁ (C : (S₁ top₁).Circle) : Fin 3 :=
  label₁ (exists_dart₁ C).choose

/-- A dart on a circle has its label. -/
theorem circleLabel₀_eq {C : (S₀ top₀).Circle} {d}
    (h : frame₀.toCode.1.dartCircle top₀ d = C.1) : circleLabel₀ C = label₀ d :=
  (label₀_iff _ _).1 ((exists_dart₀ C).choose_spec.trans h.symm)

/-- A dart on a circle after the slide has its label. -/
theorem circleLabel₁_eq {C : (S₁ top₁).Circle} {d}
    (h : frame₁.toCode.1.dartCircle top₁ d = C.1) : circleLabel₁ C = label₁ d :=
  (label₁_iff _ _).1 ((exists_dart₁ C).choose_spec.trans h.symm)

/-- The circles of the last state are named by their labels. -/
noncomputable def circleEquiv₀ : (S₀ top₀).Circle ≃ Fin 3 :=
  Equiv.ofBijective circleLabel₀ ⟨fun C C' h => by
    obtain ⟨d, hd⟩ := exists_dart₀ C
    obtain ⟨d', hd'⟩ := exists_dart₀ C'
    rw [circleLabel₀_eq hd, circleLabel₀_eq hd'] at h
    exact Subtype.ext (hd.symm.trans (((label₀_iff d d').2 h).trans hd')), fun i => by
    obtain ⟨hi, ⟨d, hd⟩, -⟩ := meets i
    exact ⟨⟨frame₀.toCode.1.dartCircle top₀ d, fun e he => absurd he (oriented₀ e.1)⟩,
      (circleLabel₀_eq rfl).trans ((onStrand₀ d _ hd).trans hi)⟩⟩

/-- The circles after the slide are named by their labels. -/
noncomputable def circleEquiv₁ : (S₁ top₁).Circle ≃ Fin 3 :=
  Equiv.ofBijective circleLabel₁ ⟨fun C C' h => by
    obtain ⟨d, hd⟩ := exists_dart₁ C
    obtain ⟨d', hd'⟩ := exists_dart₁ C'
    rw [circleLabel₁_eq hd, circleLabel₁_eq hd'] at h
    exact Subtype.ext (hd.symm.trans (((label₁_iff d d').2 h).trans hd')), fun i => by
    obtain ⟨hi, -, ⟨d, hd⟩⟩ := meets i
    exact ⟨⟨frame₁.toCode.1.dartCircle top₁ d, fun e he => absurd he (oriented₁ e.1)⟩,
      (circleLabel₁_eq rfl).trans ((onStrand₁ d _ hd).trans hi)⟩⟩

section Cylinder

variable {mate : RecordMark frame₀ top₀ ⊕ RecordMark frame₁ top₁ →
    RecordMark frame₀ top₀ ⊕ RecordMark frame₁ top₁}
  (hm : IsSeamPairing (Diagram.PD.stateMate mate))

/-- A surface of the move between the last states, with no joins in the hole. -/
noncomputable abbrev cylinder : DisorientedSurface (S₀ top₀) (S₁ top₁) :=
  Diagram.PD.stateSurface hm (ActJoin code others region₀ seam₀ isRegionGluing₀ region₁ seam₁
    isRegionGluing₁ fun _ _ => False)

instance : IsEmpty (EndMark (S₀ top₀) (S₁ top₁)) :=
  ⟨fun m => m.elim (Sum.elim isEmptyElim isEmptyElim) (Sum.elim isEmptyElim isEmptyElim)⟩

instance : IsEmpty (cylinder hm).Seam := ⟨fun z => isEmptyElim z.1⟩

/-- The label of a piece of the boundary of the cylinder. -/
noncomputable def pieceLabel : BoundaryPiece (S₀ top₀) (S₁ top₁) (cylinder hm).Seam → Fin 3 :=
  Sum.elim circleEquiv₀ (Sum.elim circleEquiv₁ fun z => isEmptyElim z.1)

/-- The regions are told apart by the labels. -/
noncomputable def regionLabel : (cylinder hm).Region ≃ Fin 3 where
  toFun := Quot.lift (pieceLabel hm) (by
    rintro _ _ ((⟨x, -, -⟩ | ⟨x, -, -⟩) | ⟨a, b, ⟨p, q, hpq, hp, hq⟩, rfl, rfl⟩)
    · exact isEmptyElim x.1
    · exact isEmptyElim x.1
    rcases hpq with ⟨d, d', z, rfl, rfl, hd, hd'⟩ | ⟨x, -, -⟩ | ⟨x, y, h, -, -⟩
    · rcases d with d | l
      · rcases d' with d' | l
        · rcases a with (C | x) | a
          · rcases b with b | (C' | x)
            · cases hq
            · rcases hp with ⟨hp⟩
              rcases hq with ⟨_⟩ | ⟨hq⟩
              exact (circleLabel₀_eq hp).trans ((onStrand₀ d z hd).trans
                ((onStrand₁ d' z hd').symm.trans (circleLabel₁_eq hq).symm))
            · exact isEmptyElim x.1
          · exact isEmptyElim x.1
          · cases hp
        · exact (Fin.cast loops₁ l).elim0
      · exact (Fin.cast loops₀ l).elim0
    · rcases x with ⟨j, -⟩ | l | ⟨j, -⟩
      · exact j.elim0
      · exact l.elim0
      · exact j.elim0
    · exact h.elim)
  invFun i := (cylinder hm).regionOf (inr (inl (circleEquiv₁.symm i)))
  left_inv := Quot.ind fun p => by
    rcases p with C | C | z
    · symm
      obtain ⟨hi, ⟨d, hd⟩, ⟨d', hd'⟩⟩ := meets (circleEquiv₀ C)
      obtain ⟨e, he⟩ := exists_dart₀ C
      refine Quot.sound (.inr ⟨inl (inl C), inr (inl (circleEquiv₁.symm (circleEquiv₀ C))),
        ⟨inl (inl d), inr (inl d'), .inl ⟨_, _, endOf (circleEquiv₀ C), rfl, rfl, hd, hd'⟩,
          .inl ?_, .inr ?_⟩, rfl, rfl⟩)
      · refine ((label₀_iff d e).2 ?_).trans he
        exact (onStrand₀ d _ hd).trans (hi.trans (circleLabel₀_eq he))
      · obtain ⟨e', he'⟩ := exists_dart₁ (circleEquiv₁.symm (circleEquiv₀ C))
        refine ((label₁_iff d' e').2 ?_).trans he'
        exact (onStrand₁ d' _ hd').trans (hi.trans ((circleEquiv₁.apply_symm_apply _).symm.trans
          (circleLabel₁_eq he')))
    · exact congrArg (fun t => (cylinder hm).regionOf (inr (inl t)))
        (circleEquiv₁.symm_apply_apply C)
    · exact isEmptyElim z.1.1
  right_inv i := circleEquiv₁.apply_symm_apply i

/-- Every region is an annulus. -/
theorem euler_cylinder (r : (cylinder hm).Region) : (cylinder hm).euler r = 0 := by
  obtain ⟨i, rfl⟩ := (regionLabel hm).symm.surjective r
  have h₀ : (cylinder hm).regionOf (inl (circleEquiv₀.symm i)) = (regionLabel hm).symm i :=
    (regionLabel hm).injective ((circleEquiv₀.apply_symm_apply i).trans
      ((regionLabel hm).apply_symm_apply i).symm)
  let f : (cylinder hm).BoundaryCurve ((regionLabel hm).symm i) → Bool :=
    Quot.lift (fun p => p.1.isLeft) fun p q h => by
      rcases h with ⟨x, -, -⟩ | ⟨x, -, -⟩ <;> exact isEmptyElim x.1
  have hf : Function.Bijective f := by
    refine ⟨?_, fun b => ?_⟩
    · rintro ⟨⟨p, hp⟩⟩ ⟨⟨q, hq⟩⟩ h
      have e : pieceLabel hm p = pieceLabel hm q :=
        congrArg (regionLabel hm) (hp.trans hq.symm)
      refine congrArg (Quot.mk _) (Subtype.ext ?_)
      change p.isLeft = q.isLeft at h
      rcases p with p | p | z
      · rcases q with q | q | z
        · exact congrArg inl (circleEquiv₀.injective e)
        · exact Bool.noConfusion h
        · exact isEmptyElim z.1.1
      · rcases q with q | q | z
        · exact Bool.noConfusion h
        · exact congrArg (fun t => inr (inl t)) (circleEquiv₁.injective e)
        · exact isEmptyElim z.1.1
      · exact isEmptyElim z.1.1
    · cases b
      · exact ⟨Quot.mk _ ⟨inr (inl (circleEquiv₁.symm i)), rfl⟩, rfl⟩
      · exact ⟨Quot.mk _ ⟨inl (circleEquiv₀.symm i), h₀⟩, rfl⟩
  show (2 : ℤ) - Nat.card ((cylinder hm).BoundaryCurve ((regionLabel hm).symm i)) = 0
  rw [Nat.card_eq_of_bijective f hf]
  simp

/-- The surface has the Euler characteristic of a product. -/
theorem eulerChar_cylinder : (cylinder hm).eulerChar = 0 := by
  have : IsEmpty {m : EndMark (S₀ top₀) (S₁ top₁) // m.isEntry = true} :=
    ⟨fun m => isEmptyElim m.1⟩
  rw [DisorientedSurface.eulerChar, Nat.card_of_isEmpty]
  simp [euler_cylinder hm]

/-- Closed by discs above and below it has value one. -/
theorem value_cylinder : (((DottedDiscs.cups fun _ => 0).comp (cylinder hm)).comp
    (DottedDiscs.caps fun _ => 1)).closedWeight = 1 :=
  DottedDiscs.value_caps_eq_one _ ((regionLabel hm).trans circleEquiv₁.symm)
    (fun t => circleEquiv₁.symm_apply_apply t)
    (Nat.card_congr (circleEquiv₀.trans circleEquiv₁.symm))
    (eulerChar_cylinder hm) fun _ => rfl

end Cylinder

/-- Closed from above by dotted discs a saddle into the last state has value zero. -/
theorem value_saddle (v : frame₁.toCode.1.State) (c) (hv : v c = false)
    (hw : Function.update v c true = top₁)
    (A : DisorientedSurface DisorientedSmoothing.empty (S₁ v)) :
    ((A.comp (frame₁.toCode.1.saddleSurface frame₁.toCode.2 v top₁)).comp
      (DottedDiscs.caps fun _ => 1)).closedWeight = 0 := by
  obtain ⟨h, hne⟩ := split v c hw hv
  let P := frame₁.toCode.1
  let Y := P.saddleSurface frame₁.toCode.2 v top₁
  let src : (S₁ v).Source := ⟨c, h⟩
  let t : Bool → (S₁ top₁).Circle := fun b =>
    ⟨P.dartCircle top₁ (P.markDart frame₁.toCode.2 v ((⟨c, h⟩, false), b)).1,
      fun e he => absurd he (oriented₁ e.1)⟩
  have hreg : ∀ b, Y.regionOf (inr (inl (t b))) =
      Y.regionOf (inr (inr (Y.seamOf (inl (inl src)), b))) := fun b => by
    refine (Quot.sound (.inr ⟨inl (inr (src, b)), inr (inl (t b)),
      ⟨inl (inl (P.markDart frame₁.toCode.2 v ((⟨c, h⟩, false), b)).1),
        inr (inl (P.markDart frame₁.toCode.2 v ((⟨c, h⟩, false), b)).1),
        ⟨_, rfl, rfl⟩, .inl (Relation.EqvGen.refl _), .inr rfl⟩, rfl, rfl⟩)).symm
  refine DottedDiscs.value_caps_eq_zero A Y (t := t false) (t' := t true)
    (fun e => hne (congrArg Subtype.val e)) ?_
  rw [hreg, hreg]
  exact (Y.compOf_side _ false).trans (Y.compOf_side _ true).symm

section Null

variable {R : Type} [CommRing R] [Algebra R (ZMod 2)] {ω : Rˣ}

/-- A morphism of nothing that is the class of a combination of value zero. -/
def IsNull (x : (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶
    DisCob.of DisorientedSmoothing.empty) : Prop :=
  ∃ z, (DisCob.classFunctor R ω).map z = x ∧ ClosedValue.combinationValue z = 0

/-- Sums of null morphisms are null. -/
theorem IsNull.add {x y} (hx : IsNull (ω := ω) (R := R) x) (hy : IsNull y) : IsNull (x + y) := by
  obtain ⟨z, rfl, hz⟩ := hx
  obtain ⟨z', rfl, hz'⟩ := hy
  exact ⟨z + z', (DisCob.classFunctor R ω).map_add, by rw [map_add, hz, hz', add_zero]⟩

/-- Zero is null. -/
theorem IsNull.zero : IsNull (R := R) (ω := ω) 0 :=
  ⟨0, (DisCob.classFunctor R ω).map_zero _ _, map_zero _⟩

/-- Multiples of null morphisms are null. -/
theorem IsNull.smul {x} (k : R) (hx : IsNull (ω := ω) x) : IsNull (k • x) := by
  obtain ⟨z, rfl, hz⟩ := hx
  exact ⟨k • z, rfl, by rw [map_smul, hz, smul_zero]⟩

omit [Algebra R (ZMod 2)] in
/-- A formal multiple of a cobordism gives that multiple of its class. -/
theorem map_single {S T : DisorientedSmoothing} (k : R) (f : DisorientedCobordism S T) :
    (DisCob.classFunctor R ω).map (ClosedValue.hom (Finsupp.single f k)) =
      k • DisCob.ofCobordism f := by
  rw [← Finsupp.smul_single_one]
  rfl

/-- A unit multiple of a surface of value one is not null. -/
theorem not_isNull (k : Rˣ) {f : DisorientedCobordism DisorientedSmoothing.empty
    DisorientedSmoothing.empty} (hf : ClosedValue.cobordismValue f = 1) :
    ¬ IsNull ((k : R) • DisCob.ofCobordism f : (DisCob.of _ : DisCob R ω) ⟶ _) := by
  rintro ⟨z, hz, h0⟩
  let s : Free.of R DisorientedSmoothing.empty ⟶ Free.of R DisorientedSmoothing.empty :=
    ClosedValue.hom (Finsupp.single f (k : R))
  have hs : (DisCob.classFunctor R ω).map s = (DisCob.classFunctor R ω).map z :=
    (map_single (k : R) f).trans hz.symm
  have h1 : ClosedValue.combinationValue (s - z) = 0 := ClosedValue.combinationValue_eq_zero
    (ω := ω) ((CategoryTheory.Quotient.functor_map_eq_iff (relationRel ω) s z).1 hs)
  rw [map_sub, h0, sub_zero] at h1
  have h2 : ClosedValue.combinationValue (R := R) s = 1 :=
    (Finsupp.linearCombination_single _ _ _).trans
      ((congrArg ((k : R) • ·) hf).trans (ClosedValue.unit_smul k 1))
  exact zero_ne_one (h1.symm.trans h2)

/-- Discs below and dotted discs above, around a morphism between the last states. -/
noncomputable def close (x : stateObject R ω frame₀ top₀ ⟶ stateObject R ω frame₁ top₁) :
    (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶
      DisCob.of DisorientedSmoothing.empty :=
  DisCob.ofSurface (DottedDiscs.cups (S := S₀ top₀) fun _ => 0) ≫ x ≫
    DisCob.ofSurface (DottedDiscs.caps (S := S₁ top₁) fun _ => 1)

omit [Algebra R (ZMod 2)] in
/-- Closing a sum up gives the sum of the closed summands. -/
theorem close_sum {ι : Type} (t : Finset ι)
    (x : ι → (stateObject R ω frame₀ top₀ ⟶ stateObject R ω frame₁ top₁)) :
    close (∑ i ∈ t, x i) = ∑ i ∈ t, close (x i) := by
  simp only [close, Preadditive.comp_sum, Preadditive.sum_comp]

omit [Algebra R (ZMod 2)] in
/-- Closing up commutes with the sign. -/
theorem close_neg (x : stateObject R ω frame₀ top₀ ⟶ stateObject R ω frame₁ top₁) :
    close (-x) = (-1 : R) • close x := by
  simp [close]

/-- A saddle into the last state after one surface, closed from above, is null. -/
theorem isNull_saddle_single (v : frame₁.toCode.1.State) (c) (hv : v c = false)
    (hw : Function.update v c true = top₁) (k : R)
    (A : DisorientedSurface DisorientedSmoothing.empty (S₁ v)) :
    IsNull ((DisCob.classFunctor R ω).map (ClosedValue.hom (Finsupp.single ⟦A⟧ k)) ≫
      DisCob.ofSurface (frame₁.toCode.1.saddleSurface frame₁.toCode.2 v top₁) ≫
      DisCob.ofSurface (DottedDiscs.caps (S := S₁ top₁) fun _ => 1)) := by
  have hk : (DisCob.classFunctor R ω).map (ClosedValue.hom (Finsupp.single ⟦A⟧ k)) =
      k • DisCob.ofSurface A := map_single k (DisorientedCobordism.mk A)
  let Z := (A.comp (frame₁.toCode.1.saddleSurface frame₁.toCode.2 v top₁)).comp
    (DottedDiscs.caps fun _ => 1)
  have hZ : ClosedValue.combinationValue (R := R)
      (ClosedValue.hom (Finsupp.single (DisorientedCobordism.mk Z) 1)) = 0 :=
    (Finsupp.linearCombination_single _ _ _).trans
      ((one_smul _ _).trans (value_saddle v c hv hw A))
  refine (congrArg IsNull ?_).mpr (IsNull.smul k ⟨_, rfl, hZ⟩)
  refine (congrArg (· ≫ _) hk).trans ((Linear.smul_comp ..).trans (congrArg (k • ·) ?_))
  exact (congrArg (_ ≫ ·) (DisCob.ofCobordism_comp _ _)).trans
    ((DisCob.ofCobordism_comp _ _).trans (congrArg DisCob.ofCobordism
      (Category.assoc (obj := DisorientedSmoothing) _ _ _).symm))

/-- A saddle into the last state, closed from above, is null after anything. -/
theorem isNull_saddle (v : frame₁.toCode.1.State) (c) (hv : v c = false)
    (hw : Function.update v c true = top₁)
    (y : (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶ DisCob.of (S₁ v)) :
    IsNull (y ≫ DisCob.ofSurface (frame₁.toCode.1.saddleSurface frame₁.toCode.2 v top₁) ≫
      DisCob.ofSurface (DottedDiscs.caps (S := S₁ top₁) fun _ => 1)) := by
  obtain ⟨z, rfl⟩ := (CategoryTheory.Quotient.functor (relationRel ω)).map_surjective y
  induction z using Finsupp.induction_linear with
  | zero =>
    refine (congrArg IsNull ?_).mpr IsNull.zero
    exact (congrArg (· ≫ _) ((DisCob.classFunctor R ω).map_zero _ _)).trans Limits.zero_comp
  | add z z' hz hz' =>
    refine (congrArg IsNull ?_).mpr (hz.add hz')
    exact (congrArg (· ≫ _) (DisCob.classFunctor R ω).map_add).trans (Preadditive.add_comp ..)
  | single A k =>
    induction A using Quotient.ind with | _ A => ?_
    exact isNull_saddle_single v c hv hw k A

/-- An edge into the last state, closed from above, is null after anything. -/
theorem isNull_edge (v : frame₁.toCode.1.State)
    (x : stateObject R ω frame₀ top₀ ⟶ stateObject R ω frame₁ v) :
    IsNull (close (x ≫ frame₁.toCode.1.edgeMap frame₁.toCode.2 R ω v top₁)) := by
  let y : (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶ DisCob.of (S₁ v) :=
    DisCob.ofSurface (DottedDiscs.cups (S := S₀ top₀) fun _ => 0) ≫ x
  have e : close (x ≫ frame₁.toCode.1.edgeMap frame₁.toCode.2 R ω v top₁) =
      ∑ c, y ≫
        (if v c = false ∧ top₁ = Function.update v c true then
          ((-1 : R) ^ frame₁.toCode.1.laterDisoriented frame₁.toCode.2 v c) •
            DisCob.ofSurface (frame₁.toCode.1.saddleSurface frame₁.toCode.2 v top₁) else 0) ≫
        DisCob.ofSurface (DottedDiscs.caps (S := S₁ top₁) fun _ => 1) := by
    simp only [y, close, Diagram.PD.edgeMap, Preadditive.comp_sum, Preadditive.sum_comp,
      Category.assoc]
  rw [e]
  refine Finset.sum_induction _ IsNull (fun _ _ => IsNull.add) IsNull.zero fun c _ => ?_
  split
  · rename_i hc
    refine (congrArg IsNull ((congrArg (y ≫ ·) (Linear.smul_comp ..)).trans
      (Linear.comp_smul ..))).mpr (IsNull.smul _ (isNull_saddle v c hc.1 hc.2.symm y))
  · exact (congrArg IsNull ((congrArg (y ≫ ·) Limits.zero_comp).trans Limits.comp_zero)).mpr
      IsNull.zero

omit [Algebra R (ZMod 2)] in
/-- No edge leaves the last state. -/
theorem edgeMap_top (t : frame₀.toCode.1.State) :
    frame₀.toCode.1.edgeMap frame₀.toCode.2 R ω top₀ t = 0 :=
  Finset.sum_eq_zero fun _ _ => if_neg fun h => Bool.noConfusion h.1

/-- Both last states have height zero. -/
theorem height_top : frame₀.toCode.1.stateHeight frame₀.toCode.2 top₀ = 0 ∧
    frame₁.toCode.1.stateHeight frame₁.toCode.2 top₁ = 0 := by
  decide +kernel

/-- Closed up, the last entry of a chain map homotopic to zero is null. -/
theorem isNull_entry (φ : recordComplex R ω frame₀ ⟶ recordComplex R ω frame₁)
    (H : Homotopy 0 φ) : IsNull (close (chainEntry φ top₀ top₁)) := by
  have hentry : ∀ (i : ℤ) (ha : frame₀.toCode.1.stateHeight frame₀.toCode.2 top₀ = i)
      (hb : frame₁.toCode.1.stateHeight frame₁.toCode.2 top₁ = i),
      chainEntry φ top₀ top₁ = φ.f i ⟨top₀, ha⟩ ⟨top₁, hb⟩ := by
    rintro i rfl hb
    exact dif_pos hb
  rw [hentry 0 height_top.1 height_top.2]
  let C := frame₀.toCode.1
  let C' := frame₁.toCode.1
  have hc := H.comm 0
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 (0 + 1) from rfl),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)] at hc
  have hd : (recordComplex R ω frame₀).d 0 (0 + 1) = C.cubeDifferential frame₀.toCode.2 R ω 0 :=
    CochainComplex.of_d (C.cubeObj frame₀.toCode.2 R ω) (C.cubeDifferential frame₀.toCode.2 R ω) 0
  have hd' : (recordComplex R ω frame₁).d (-1) 0 =
      C'.cubeDifferential frame₁.toCode.2 R ω (-1) :=
    CochainComplex.of_d (C'.cubeObj frame₁.toCode.2 R ω)
      (C'.cubeDifferential frame₁.toCode.2 R ω) (-1)
  let p : stateObject R ω frame₀ top₀ ⟶ stateObject R ω frame₁ top₁ :=
    ((recordComplex R ω frame₀).d 0 (0 + 1) ≫ H.hom (0 + 1) 0)
      ⟨top₀, height_top.1⟩ ⟨top₁, height_top.2⟩
  let q : stateObject R ω frame₀ top₀ ⟶ stateObject R ω frame₁ top₁ :=
    (H.hom 0 (-1) ≫ (recordComplex R ω frame₁).d (-1) 0)
      ⟨top₀, height_top.1⟩ ⟨top₁, height_top.2⟩
  let w : stateObject R ω frame₀ top₀ ⟶ stateObject R ω frame₁ top₁ :=
    φ.f 0 ⟨top₀, height_top.1⟩ ⟨top₁, height_top.2⟩
  have he : 0 = p + q + w := congrFun (congrFun hc ⟨top₀, height_top.1⟩) ⟨top₁, height_top.2⟩
  have hp : p = 0 := by
    refine (Mat_.comp_apply _ _ _ _).trans (Finset.sum_eq_zero fun t _ => ?_)
    exact (congrArg (· ≫ _) ((congrFun (congrFun hd ⟨top₀, height_top.1⟩) t).trans
      (edgeMap_top t.1))).trans Limits.zero_comp
  have hq : IsNull (close q) := by
    refine (congrArg (IsNull ∘ close) (Mat_.comp_apply _ _ _ _)).mpr ?_
    refine (congrArg IsNull (close_sum _ _)).mpr
      (Finset.sum_induction _ IsNull (fun _ _ => IsNull.add) IsNull.zero fun v _ => ?_)
    exact (congrArg (fun d => IsNull (close (_ ≫ d)))
      (congrFun (congrFun hd' v) ⟨top₁, height_top.2⟩)).mpr (isNull_edge v.1 _)
  have hw : w = -q := by
    rw [hp, zero_add] at he
    exact eq_neg_of_add_eq_zero_right he.symm
  exact (congrArg (IsNull ∘ close) hw).mpr ((congrArg IsNull (close_neg q)).mpr (IsNull.smul _ hq))

/-- **Zero is no map of a third move**: of the closed move of three strands in one direction with
rising heights, over any ring mapping to the field with two elements. -/
theorem not_isThirdMoveMap_zero :
    ¬ IsThirdMoveMap (D := code) (T := others) (J := region₀) (ν := seam₀) (hJ := isRegionGluing₀)
      (J' := region₁) (ν' := seam₁) (hJ' := isRegionGluing₁) (1 : Equiv.Perm (Fin 3))
      true true true (0 : recordComplex R ω frame₀ ⟶ recordComplex R ω frame₁) := by
  rintro ⟨-, φ, ⟨H⟩, hφ⟩
  have hs : Triangle.IsRetractState (1 : Equiv.Perm (Fin 3)) (fun _ => true) ∧
      (fun _ => true) = Triangle.slideState (1 : Equiv.Perm (Fin 3)) fun _ => true := by
    decide +kernel
  obtain ⟨k, hk, -, _, ⟨-, -, mate, -, hm, -, rfl⟩, he⟩ :=
    (hφ top₀ top₁).exists_isUnit (fun y => y.1.elim0) hs.1 hs.2
  refine not_isNull hk.unit (f := DisorientedCobordism.mk (((DottedDiscs.cups fun _ => 0).comp
    (cylinder hm)).comp (DottedDiscs.caps fun _ => 1))) (value_cylinder hm)
      ((congrArg IsNull ?_).mp (isNull_entry φ H))
  rw [he, close, Linear.smul_comp, Linear.comp_smul]
  refine congrArg (_ • ·) ?_
  exact (congrArg (_ ≫ ·) (DisCob.ofCobordism_comp _ _)).trans
    ((DisCob.ofCobordism_comp _ _).trans (congrArg DisCob.ofCobordism
      (Category.assoc (obj := DisorientedSmoothing) _ _ _).symm))

end Null

end ClarkMorrisonWalker.NestedClosure
