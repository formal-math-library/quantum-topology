import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Slice
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Straighten

/-!
# Surfaces without critical points are modelled by coloured curves

The products of coloured curves with the interval have no critical point of the last time.
Slicing such a product at the middle gives the curve back, and a surface without critical points
straightens into the product of its slice with the interval.  So the products are a weak
equivalence onto the bordisms without critical points at every index, and a local map.

## Main definitions

* `CobordismLow.Slices.toRegular`: the products, into the bordisms without critical points.
* `CobordismLow.Slices.ofRegular`: the slices, at an index.

## Main results

* `CobordismLow.Slices.isWeakEquivalence_toRegular_app`, `isLocal_toRegular`.
-/

open CategoryTheory Simplicial Opposite Set HigherCat Canon.Bordism MonoidalCategory

noncomputable section

namespace CobordismLow.Slices

variable {m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}

/-- Products with the interval have no critical point of the last time. -/
theorem isRegular_suspFamily
    (τ : StructuredFamily (fieldStructure (colouredFrameType Directions)) m
      (fun j : Fin 1 ↦ k j.castSucc) a) :
    IsRegular (suspFamily τ : StructuredFamily (framingStructure 2) m k a).family := by
  intro p hp
  have hp' := (total_suspBordism τ.family).le hp
  intro w
  refine ⟨(0, ![0, w 1]), ?_, fun i hi ↦ ?_⟩
  · show _ ∈ verticalTangent (suspBordism τ.family : BordismFamily 2 m k a.len).total p
    rw [total_suspBordism, verticalTangent_suspPart τ.family.isBordismFamily_total hp',
      Submodule.mem_comap]
    exact (Prod.ext rfl (funext fun _ ↦ rfl) : dropVec (0, ![0, w 1]) = 0) ▸ Submodule.zero_mem _
  · obtain rfl : i = 1 := le_antisymm (Fin.le_last i) hi
    rfl

/-- The products of coloured curves with the interval, into the bordisms without critical points
of the last time. -/
def toRegular : forgetLast ⋙ Opens.fieldBord (colouredFrameType Directions) ⟶
    (regularSub (framingStructure 2)).toDiagram :=
  Local.Sub.lift suspension _ fun {d L} σ ↦
    isRegular_suspFamily (k := fun i ↦ (d.2.unop i).len) (a := L.unop) σ

/-- A product with the interval at a point, dropped and put on the middle level. -/
theorem dropPoint_levelPoint {l : ℕ} (c : Canon.TopologicalSimplex l → ℝ) (p : Point 1 l) :
    dropPoint (levelPoint c p) = p := by
  refine Prod.ext (Prod.ext rfl (funext fun j ↦ ?_)) rfl
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rfl

/-- The slice vector of the frame of a product is the tangent vector of the curve. -/
theorem sliceVector_suspFrame (x : (colouredFrameType Directions).Value) :
    sliceVector (suspFrame x) = x.1 0 := by
  have hd := sq_add_sq_pos x.2
  refine Prod.ext (funext fun q ↦ ?_) (funext fun i ↦ ?_)
  · simp [sliceVector, suspFrame]
    field_simp
    ring
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    simp [sliceVector, suspFrame]
    field_simp
    ring

/-- The last times of the frame of a product are the colour. -/
theorem suspFrame_last (x : (colouredFrameType Directions).Value) (i : Fin 2) :
    (suspFrame x i).2 1 = x.2.1 i := by
  simp [suspFrame]

/-- The slice of a product is the family of curves. -/
theorem slice_suspFamily
    (τ : StructuredFamily (fieldStructure (colouredFrameType Directions)) m
      (fun j : Fin 1 ↦ k j.castSucc) a) :
    slice (suspFamily τ : StructuredFamily (framingStructure 2) m k a) (isRegular_suspFamily τ) =
      τ := by
  have hI : initGrid (suspGrid τ.family.intervals : IntervalGrid k a.len) = τ.family.intervals :=
    funext fun j ↦ by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rfl
  have hmid : ∀ s, middle (suspGrid τ.family.intervals : IntervalGrid k a.len) s = (1 / 2 : ℝ) :=
    fun s ↦ by
      show ((unitIntervals (k 1) a.len).lo 0 s + (unitIntervals (k 1) a.len).hi _ s) / 2 = _
      simp [unitIntervals]
  refine StructuredFamily.eq_of_value_eq (BordismFamily.ext hI (funext fun β ↦ Set.ext fun p ↦ ?_))
    fun p hp hp' ↦ ?_
  · show (levelPoint (middle (suspGrid τ.family.intervals : IntervalGrid k a.len)) p).1.2 1 ∈
      Ioo (0 : ℝ) 1 ∧ dropPoint (levelPoint _ p) ∈ τ.family.part β ↔ _
    rw [dropPoint_levelPoint]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
    show middle (suspGrid τ.family.intervals : IntervalGrid k a.len) p.2 ∈ Ioo (0 : ℝ) 1
    rw [hmid]
    norm_num
  · have hq : suspBase τ.family (levelBase (isRegular_suspFamily τ) ⟨p, hp⟩) =
        (⟨p, hp'⟩ : τ.family.total) := Subtype.ext (dropPoint_levelPoint _ p)
    show (fun _ ↦ sliceVector (suspFrame (Opens.value τ
      (suspBase τ.family (levelBase (isRegular_suspFamily τ) ⟨p, hp⟩)))), _) =
        Opens.value τ ⟨p, hp'⟩
    have e := congrArg (Opens.value τ) hq
    refine Prod.ext (funext fun j ↦ ?_) (Subtype.ext ?_)
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      exact (sliceVector_suspFrame _).trans (congrArg (fun x ↦ x.1 0) e)
    · exact (funext fun i ↦ suspFrame_last _ i).trans (congrArg (fun x ↦ x.2.1) e)

/-- The product of the slice is the last stage of straightening. -/
theorem suspFamily_slice (σ : StructuredFamily (framingStructure 2) m k a)
    (h : IsRegular σ.family) :
    (suspFamily (slice σ h) : StructuredFamily (framingStructure 2) m k a) =
      straighten σ h (ContinuousMap.const _ 1) := by
  refine StructuredFamily.eq_of_vec_eq (BordismFamily.ext
    (straightGrid_eq_suspGrid σ.family.intervals).symm (funext fun β ↦ Set.ext fun p ↦ ?_))
    fun p hp hp' ↦ ?_
  · have hlp : levelPoint (middle σ.family.intervals) (dropPoint p) =
        ((p.1.1, ![p.1.2 0, middle σ.family.intervals p.2]), p.2) :=
      Prod.ext (Prod.ext rfl (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))) rfl
    rw [mem_part_straighten_one, ← hlp]
    show p.1.2 1 ∈ Ioo (0 : ℝ) 1 ∧ _ ∈ σ.family.part β ↔ _
    rw [mem_box_suspGrid]
    exact ⟨fun hb ↦ ⟨⟨hb.1, ((sliceFamily σ.family h).isBordismFamily β).mem_box _ hb.2⟩, hb.2⟩,
      fun hb ↦ ⟨hb.1.1, hb.2⟩⟩
  · set q : Point 2 a.len := ((p.1.1, ![p.1.2 0, middle σ.family.intervals p.2]), p.2)
    have hlp : levelPoint (middle σ.family.intervals) (dropPoint p) = q :=
      Prod.ext (Prod.ext rfl (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))) rfl
    have hq : q ∈ σ.family.total :=
      hlp ▸ (mem_total_sliceFamily σ.family (h := h)).1
        ((total_suspBordism (slice σ h).family).le hp).2
    rw [vec_straighten_one σ h hp' hq]
    set v := (σ.str : Framing σ.family.total).vec ⟨q, hq⟩
    have hvv : (σ.str : Framing σ.family.total).vec
        (levelBase h (suspBase (sliceFamily σ.family h) ⟨p, hp⟩)) = v :=
      congrArg _ (Subtype.ext hlp)
    show suspFrame ((fun _ ↦ sliceVector ((σ.str : Framing σ.family.total).vec
      (levelBase h (suspBase (sliceFamily σ.family h) ⟨p, hp⟩)))), ⟨fun i ↦
      ((σ.str : Framing σ.family.total).vec
        (levelBase h (suspBase (sliceFamily σ.family h) ⟨p, hp⟩)) i).2 1, _⟩) = _
    simp only [hvv]
    have hd : (v 0).2 1 ^ 2 + (v 1).2 1 ^ 2 ≠ 0 :=
      (sq_add_sq_pos ⟨fun i ↦ (v i).2 1, lastTimes_ne_zero h σ.str ⟨q, hq⟩⟩).ne'
    funext i
    rw [upperFrame_straightTime_one _ v hd]
    refine Prod.ext (funext fun j ↦ ?_) (funext (Fin.forall_fin_two.2 ⟨?_, rfl⟩))
    · fin_cases i <;> simp [suspFrame, sliceVector] <;> field_simp <;> ring
    · fin_cases i <;> simp [suspFrame, sliceVector] <;> field_simp <;> ring

/-- The slices of the bordisms without critical points at an index. -/
def ofRegular (d : Local.Index 2) : (regularSub (framingStructure 2)).toDiagram.obj d ⟶
    (Opens.fieldBord (colouredFrameType Directions)).obj (forgetLast.obj d) where
  app L := ↾fun x ↦ slice
    (x.1 : StructuredFamily (framingStructure 2) _ (fun i ↦ (d.2.unop i).len) L.unop) x.2
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x ↦ (slice_reindex
    (x.1 : StructuredFamily (framingStructure 2) _ (fun i ↦ (d.2.unop i).len) _) x.2 f.unop).symm

/-- Slicing inverts the products. -/
theorem toRegular_app_comp_ofRegular (d : Local.Index 2) :
    toRegular.app d ≫ ofRegular d = 𝟙 _ :=
  SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    slice_suspFamily (k := fun i ↦ (d.2.unop i).len) (a := L.unop) x

/-- **The products are a weak equivalence onto the bordisms without critical points of the last
time at every index.** -/
theorem isWeakEquivalence_toRegular_app (d : Local.Index 2) :
    HigherCat.IsWeakEquivalence (toRegular.app d) := by
  let X := (regularSub (framingStructure 2)).toDiagram
  let kd : Fin 2 → ℕ := fun i ↦ (d.2.unop i).len
  let H : X.obj d ⊗ Δ[1] ⟶ X.obj d :=
    { app := fun L ↦ ↾fun x ↦
        ⟨straighten (x.1.1 : StructuredFamily (framingStructure 2) _ kd L.unop) x.1.2
          (edgeParam x.2), isRegular_straighten _ x.1.2 _⟩
      naturality := fun L L' f ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
        refine Subtype.ext (Eq.trans ?_ (straighten_reindex
          (x.1.1 : StructuredFamily (framingStructure 2) _ kd L.unop) x.1.2 (edgeParam x.2)
          f.unop).symm)
        show straighten ((x.1.1 : StructuredFamily (framingStructure 2) _ kd L.unop).reindex some
          (fun _ ↦ OrderHom.id) f.unop) ((X.obj d).map f x.1).2
            (edgeParam ((Δ[1] : SSet.{0}).map f x.2)) = _
        rw [edgeParam_map] }
  refine isWeakEquivalence_of_homotopyInverse (toRegular.app d) (ofRegular d) ?_ ?_
  · exact congrArg HomotopyClass.mk (toRegular_app_comp_ofRegular d)
  · refine (HomotopyClass.mk_eq_of_homotopy (f := 𝟙 _) (g := ofRegular d ≫ toRegular.app d)
      { h := H
        h₀ := ?_
        h₁ := ?_
        rel := ?_ }).symm
    · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
      exact straighten_eq_self (x.1 : StructuredFamily (framingStructure 2) _ kd L.unop) x.2 _
        fun s ↦ edgeParam_ι₀ x s
    · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
      refine Eq.trans ?_ (suspFamily_slice
        (x.1 : StructuredFamily (framingStructure 2) _ kd L.unop) x.2).symm
      refine congrArg (straighten (x.1 : StructuredFamily (framingStructure 2) _ kd L.unop) x.2)
        (ContinuousMap.ext fun s ↦ Subtype.ext ?_)
      exact edgeParam_ι₁ x s
    · ext _ ⟨⟨_, hx⟩, _⟩
      simp at hx

/-- **The products map the coloured curves locally onto the bordisms without critical points of
the last time.** -/
theorem isLocal_toRegular : Local.IsLocal toRegular :=
  Local.isLocal_of_levelwise isWeakEquivalence_toRegular_app

end CobordismLow.Slices
