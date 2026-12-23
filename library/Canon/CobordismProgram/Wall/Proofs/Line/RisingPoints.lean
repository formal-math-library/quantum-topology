import Canon.CobordismGeneral.Slices.Proofs.Evaluation
import Canon.CobordismProgram.Wall.Proofs.Line.PlainIndex
import Canon.CobordismProgram.Wall.Proofs.Line.Point
import Canon.CobordismProgram.Wall.Proofs.Strands.Shrink
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.EdgeParam

/-!
# Framed curves increasing in time are points

Points read in one direction map to the curves increasing in time by constant curves, a levelwise
weak equivalence with the slice at the middle as inverse.  The point goes to the framed point, so
for targets with duals framed curves and those increasing in time look alike.

## Main definitions

* `CobordismProgram.Line.toRisingPlain`: points as curves increasing in time.

## Main results

* `CobordismProgram.Line.isWeakEquivalence_toRisingPlain_app`
* `CobordismProgram.Line.isWeakEquivalence_precomp_risingSub`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow (Opens.fieldBord Opens.fieldBord_map_apply)
open CobordismLow.Local (Index)
open CobordismGeneral.DimensionZero (bordDiagram)
open CobordismProgram.Strands

noncomputable section

namespace CobordismProgram.Line

/-- **Points as curves increasing in time.** -/
def toRisingPlain : plainIndex ⋙ bordDiagram ⟶ risingSub.toDiagram where
  app d :=
    { app := fun L ↦ ↾fun x ↦
        ⟨(constCurves (fun i ↦ (d.2.unop i).len) (a := L.unop) x).family,
          Curves.isIncreasing_family _⟩
      naturality := fun L L' v ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext
        (constCurves_reindex (fun i ↦ (d.2.unop i).len) (b := L.unop) x some
          (fun _ ↦ OrderHom.id) (fun _ ↦ OrderHom.id) v.unop).symm }
  naturality d d' u := SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext (by
    refine Eq.trans ?_ (Opens.fieldBord_map_apply u _).symm
    refine Eq.trans ?_ (constCurves_reindex (fun i ↦ (d.2.unop i).len) (b := L.unop) x
      (Bridge.toCanonGamma.map u.1).toFun
      (fun i ↦ (u.2.unop i).toOrderHom) (fun i ↦ ((plainIndex.map u).2.unop i).toOrderHom)
      (𝟙 L.unop)).symm
    exact congrArg (fun y ↦ (constCurves (fun i ↦ (d'.2.unop i).len) (a := L.unop) y).family)
      (CobordismLow.Opens.gammaSpace_map_apply (plainIndex.map u) x))

/-- A member increases in time. -/
theorem isIncreasing_val {d : Index 1} {L : SimplexCategoryᵒᵖ}
    (x : (risingSub.toDiagram.obj d).obj L) : IsIncreasing (a := L.unop)
      (k := fun i ↦ (d.2.unop i).len) (x.1 : StructuredFamily (fieldStructure (frameType 1 1))
        _ _ _) :=
  x.2

/-- Equal families have the same slice at the middle. -/
theorem middleSlice_congr {m : ℕ} {k : Fin 1 → ℕ} {k₀ : Fin 0 → ℕ} {a : SimplexCategory}
    {τ τ' : StructuredFamily (fieldStructure (frameType 1 1)) m k a} (e : τ = τ')
    (h : IsIncreasing τ) (h' : IsIncreasing τ') :
    middleSlice h k₀ = middleSlice h' k₀ := by
  subst e
  rfl

/-- The slices at the middle. -/
def middleHom (d : Index 1) :
    risingSub.toDiagram.obj d ⟶ (plainIndex ⋙ bordDiagram).obj d where
  app L := ↾fun x ↦ middleSlice (isIncreasing_val x)
    (fun i ↦ ((plainIndex.obj d).2.unop i).len)
  naturality L L' v := ConcreteCategory.hom_ext _ _ fun x ↦ by
    have h₁ : IsIncreasing ((x.1 : StructuredFamily (fieldStructure (frameType 1 1)) _ _
        L.unop).reindex some (fun _ ↦ OrderHom.id) v.unop) := (isIncreasing_val x).reindex _ _ _
    refine Eq.trans ?_ (middleSlice_reindex (isIncreasing_val x) v.unop h₁).symm
    exact middleSlice_congr rfl _ _

/-- Slicing constant curves gives the points back. -/
theorem toRisingPlain_middleHom (d : Index 1) : toRisingPlain.app d ≫ middleHom d = 𝟙 _ :=
  SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    middleSlice_constCurves (k := fun i ↦ (d.2.unop i).len) (a := L.unop) x

/-- Shrinking the curves increasing in time to their middle. -/
def shrinkHom (d : Index 1) :
    risingSub.toDiagram.obj d ⊗ Δ[1] ⟶ risingSub.toDiagram.obj d where
  app L := ↾fun z ↦
    ⟨(shrinkCurves (isIncreasing_val z.1) (Strands.unitGrid (fun i ↦ (d.2.unop i).len) L.unop.len)
      (edgeParam z.2)).family, Curves.isIncreasing_family _⟩
  naturality L L' v := ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext (by
    refine Eq.trans ?_ (shrinkCurves_reindex (isIncreasing_val z.1) _ (edgeParam z.2) v.unop).symm
    exact congrArg (fun w ↦ (shrinkCurves (isIncreasing_val ((risingSub.toDiagram.obj d).map v z.1))
      (Strands.unitGrid (fun i ↦ (d.2.unop i).len) L'.unop.len) w).family) (edgeParam_map v z.2))

/-- **Points are the curves increasing in time**, levelwise. -/
theorem isWeakEquivalence_toRisingPlain_app (d : Index 1) :
    HigherCat.IsWeakEquivalence (toRisingPlain.app d) := by
  refine isWeakEquivalence_of_homotopyInverse (toRisingPlain.app d) (middleHom d) ?_ ?_
  · exact congrArg HomotopyClass.mk (toRisingPlain_middleHom d)
  · refine (HomotopyClass.mk_eq_of_homotopy (f := 𝟙 _) (g := middleHom d ≫ toRisingPlain.app d)
      { h := shrinkHom d
        h₀ := ?_
        h₁ := ?_
        rel := ?_ }).symm
    · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
      exact family_shrinkCurves_zero (a := L.unop) _ _ _ fun s ↦ edgeParam_ι₀ x s
    · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
      exact family_shrinkCurves_one (a := L.unop) _ _ _ fun s ↦ edgeParam_ι₁ x s
    · ext _ ⟨⟨_, hx⟩, _⟩
      simp at hx

/-- A map out of a corepresented diagram is that of the image of the identity. -/
theorem eq_elementMap {N : ℕ} {F : CobordismLow.Local.Diagram N} {d : Index N}
    (f : CobordismLow.Local.corep d ⟶ F) :
    f = CobordismLow.Slices.elementMap ((f.app d).app (op ⦋0⦌) (𝟙 d)) := by
  refine Eq.trans ?_ (CobordismGeneral.Slices.elementMap_comp
    (F := CobordismLow.Local.corep d) (d := d) (𝟙 d) f)
  refine Eq.trans (Category.id_comp f).symm (congrArg (· ≫ f) ?_)
  ext e l p
  exact (Category.id_comp p).symm

/-- The point read in one direction is at zero. -/
theorem mem_part_plainPointHom (p : Point 0 (⦋0⦌ : SimplexCategory).len) :
    p ∈ ((plainPointHom.app (CobordismLow.objectIndex 1)).app (op ⦋0⦌)
        (𝟙 (CobordismLow.objectIndex 1)) : StructuredFamily (framingStructure 0) 1
          (fun i ↦ ((plainIndex.obj (CobordismLow.objectIndex 1)).2.unop i).len) ⦋0⦌).family.part
        (0 : Fin 1) ↔ p.1.1 = 0 := by
  let u : CobordismGeneral.DimensionZero.tupleIndex 1 ⟶
      plainIndex.obj (CobordismLow.objectIndex 1) :=
    ((𝟙 (CobordismLow.objectIndex 1) : _ ⟶ _).1, ⟨fun i ↦ i.elim0⟩)
  let z := (CobordismGeneral.DimensionZero.single (q := op ⦋0⦌)
    (CobordismGeneral.DimensionZero.zeroSect 0)).element
  change p ∈ ((bordDiagram.map u).app (op ⦋0⦌) z :
    StructuredFamily (framingStructure 0) 1 _ ⦋0⦌).family.part (0 : Fin 1) ↔ _
  rw [CobordismLow.Opens.gammaSpace_map_apply u z]
  have hl : CobordismGeneral.DimensionZero.parts z (0 : Fin 1) =
      ((CobordismGeneral.DimensionZero.single (q := op ⦋0⦌)
        (CobordismGeneral.DimensionZero.zeroSect 0)).enum 0).graph := rfl
  rw [CobordismGeneral.DimensionZero.enum_single] at hl
  have hg : ∀ q : Point 0 (⦋0⦌ : SimplexCategory).len,
      q ∈ CobordismGeneral.DimensionZero.parts z (0 : Fin 1) ↔ q.1.1 = 0 := fun q ↦ by
    rw [hl, CobordismGeneral.DimensionZero.Sect.mem_graph]
    exact eq_comm
  constructor
  · rintro ⟨-, γ, -, hp⟩
    obtain rfl : γ = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact (hg (p.1, TopologicalSimplex.map (𝟙 _) p.2)).1 hp
  · exact fun h ↦ ⟨fun i ↦ i.elim0, (0 : Fin 1), rfl,
      (hg (p.1, TopologicalSimplex.map (𝟙 _) p.2)).2 h⟩

/-- **The point goes to the framed point.** -/
theorem plainPointHom_toRisingPlain_app_id :
    ((plainPointHom ≫ toRisingPlain ≫ risingSub.ι).app (CobordismLow.objectIndex 1)).app (op ⦋0⦌)
        (𝟙 (CobordismLow.objectIndex 1)) =
      CobordismGeneral.Assembly.framesPoint 1 := by
  refine StructuredFamily.eq_of_value_eq (D := frameType 1 1) (BordismFamily.ext ?_ ?_) ?_
  · rfl
  · refine funext fun β ↦ Set.ext fun p ↦ ?_
    obtain rfl : β = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    refine (mem_part_constCurves_iff _ _).trans ?_
    exact ⟨fun ⟨ht, hp⟩ ↦ ⟨(mem_part_plainPointHom _).1 hp,
        fun i ↦ by obtain rfl := Subsingleton.elim i 0; exact ht⟩,
      fun ⟨h0, ht⟩ ↦ ⟨ht 0, (mem_part_plainPointHom _).2 h0⟩⟩
  · intro p hp hp'
    funext e
    obtain rfl : e = 0 := Subsingleton.elim (α := Fin 1) e 0
    refine (frame_constCurves _ _ ⟨p, hp⟩).trans (Prod.ext rfl (funext fun j ↦ ?_))
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) j 0
    exact (Pi.single_eq_same (M := fun _ : Fin 1 ↦ ℝ) 0 1).symm

/-- The point, read in one direction and increasing in time, is the framed point. -/
theorem plainPointHom_toRisingPlain :
    plainPointHom ≫ toRisingPlain ≫ risingSub.ι =
      CobordismLow.Slices.elementMap (CobordismGeneral.Assembly.framesPoint 1) := by
  rw [← plainPointHom_toRisingPlain_app_id]
  exact eq_elementMap _

/-- **Framed curves and those increasing in time look alike** to targets with duals. -/
theorem isWeakEquivalence_precomp_risingSub
    {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
    (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C) :
    Canon.IsWeakEquivalence (mapSpace.precomp risingSub.ι (CobordismLow.Local.model C)) := by
  have hloc := (isLocal_plainPointHom.comp (CobordismLow.Local.isLocal_of_levelwise
    isWeakEquivalence_toRisingPlain_app)).isWeakEquivalence
      (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC)
  have h := isWeakEquivalence_precomp_framesPoint hC hD
  rw [← plainPointHom_toRisingPlain, ← Category.assoc, mapSpace.precomp_comp] at h
  exact (Canon.IsWeakEquivalence.comp_iff_left hloc).1 h

end CobordismProgram.Line
