/-
The tautological cocones on the parts over the objects are colimit cocones.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.SliceValues
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.SliceUniversal
import Canon.Bridge.Proofs.FactorizationHomology.Extension.Assembly

/-!
# The colimit property of the coherent functors of chosen values

* `obj_toUnderlying`: the value of coherent functors at an object.
* `isColimitCocone_toUnderlying_of_extendsCocone`: coherent functors that extend the functor on
  disks and, at an object that is not large, a universal cocone send the tautological cocone over
  it to a colimit cocone.
* `isColimitCocone_toUnderlying`: when the chosen values are those of the functor on disks at
  the objects with the property, the coherent functors send the tautological cocone over every
  object that is not large to a colimit cocone.
* `isColimitCocone_toUnderlying_surface`: the same for surfaces and the disks.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open OperadicNerve PrTensor PrTensor.PrOp.Fam DiskFunctor LinearStructure

variable {C : Type (w + 2)} [Category.{w + 1} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type (w + 1)} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  (hinj : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Function.Injective (U.map f))
  {k : Type w} [CommRing k]

/-- The value of coherent functors at an object. -/
theorem obj_toUnderlying (Λ : LinearData k C hC) (M : C) :
    (CellMap.ofHom (underlying (PrOp.proj.{w} k)).ι).obj
        ((Λ.toUnderlying U).app (op ⦋0⦌) (underPoint hinj M)) = single (Λ.value M) := by
  rw [CellMap.obj_eq_family, CellMap.toHom_ofHom]
  exact (congrArg (fun X => PrOp.family X) (rfl : _ = PrOp.pt (Λ.value M))).trans
    (PrOp.family_vertex _)

variable {Q : Set ((OperadicNerve U hC) _⦋0⦌)} {P : C → Prop}
  {F : DiskFunctor.{w, w + 1} hC P} {L : F.LinearStructure k}
  {Large : C → Prop} (hP : ∀ D : {D : C // P D}, ¬ Large D.1)

include hinj in
/-- Coherent functors that extend the functor on disks and a universal cocone send the tautological
cocone to a colimit cocone. -/
theorem isColimitCocone_toUnderlying_of_extendsCocone (Λ : LinearData k C hC)
    (hlow : ∀ D : {D : C // P D}, Λ.ExtendsCocone (Pick.taut (L := L) (Large := Large) D (hP D)))
    (hF : F.IsStrictId) (hQ : ∀ N, pt U hC N ∈ Q ↔ P N) {M : C} (hM : ¬ Large M)
    {p : L.Pick Large M} (hp : Λ.ExtendsCocone p) (hval : Λ.value M = p.value)
    {m : (underlying (proj U hC) : SSet.{w + 2}) _⦋0⦌} (hm : m.1 = pt U hC M) :
    IsColimitCocone
      (subcomplexOverCocone (proj U hC) (fullSubcomplex _ Q) m ≫ Λ.toUnderlying U)
      ((Λ.toUnderlying U).app (op ⦋0⦌) m) := by
  have hx : SSet.ι₁ ≫ subcomplexOverCocone (proj U hC) (fullSubcomplex _ Q) m ≫
      Λ.toUnderlying U = SSet.const ((Λ.toUnderlying U).app (op ⦋0⦌) m) := by
    have e : SSet.ι₁ ≫ subcomplexOverCocone (proj U hC) (fullSubcomplex _ Q) m =
        SSet.const m := by
      unfold subcomplexOverCocone
      rw [ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const]
    rw [← Category.assoc, e, const_comp]
  have hE : (CellMap.ofHom (underlying (PrOp.proj.{w} k)).ι).obj
      ((Λ.toUnderlying U).app (op ⦋0⦌) m) = single p.value := by
    rw [← underPoint_eq hinj hm]
    exact (obj_toUnderlying hinj Λ M).trans (congrArg PrOp.Fam.single hval)
  have h₁ := CellMap.exists_const _ hx
  rw [hE] at h₁
  refine isColimitCocone_of_isUniversal _ hx h₁ hE ?_
  have e : CellMap.ofHom ((subcomplexOverCocone (proj U hC) (fullSubcomplex _ Q) m ≫
      Λ.toUnderlying U) ≫ (underlying (PrOp.proj k)).ι) = sliceData Q m Λ := by
    rw [Category.assoc, LinearData.toUnderlying_ι]
  have key : ∀ (H : CellMap k (fullOver Q m ⊗ Δ[1])) (hH : H.IsUnary)
      (h : H.comap (endAt _ 1) = CellMap.constData _ (single p.value)),
      H = sliceData Q m Λ → (H.cocone hH h).IsUniversal := by
    rintro H hH h rfl
    exact (sliceReading hinj Λ hP hlow hQ hm).isUniversal hF hM p _
      (cocone_sliceData_leg hinj Λ hQ hm hp hH h)
      (cocone_sliceData_cell hinj Λ hQ hm hp hH h)
  exact key _ _ h₁ e

variable (hL : ∀ {M N : C}, (M ⟶ N) → Large M → Large N) (pick : ∀ M, L.Pick Large M)

include hinj in
/-- The coherent functors of chosen values send the tautological cocone to a colimit cocone. -/
theorem isColimitCocone_toUnderlying
    (hpick : ∀ D : {D : C // P D}, pick D.1 = Pick.taut D (hP D)) (hF : F.IsStrictId)
    (hQ : ∀ N, pt U hC N ∈ Q ↔ P N) {M : C} (hM : ¬ Large M)
    {m : (underlying (proj U hC) : SSet.{w + 2}) _⦋0⦌} (hm : m.1 = pt U hC M) :
    IsColimitCocone
      (subcomplexOverCocone (proj U hC) (fullSubcomplex _ Q) m ≫
        (linearData hL pick).toUnderlying U)
      (((linearData hL pick).toUnderlying U).app (op ⦋0⦌) m) :=
  isColimitCocone_toUnderlying_of_extendsCocone hinj hP (linearData hL pick)
    (fun D => hpick D ▸ extendsCocone_linearData hL pick hP hpick hF D.1) hF hQ hM
    (extendsCocone_linearData hL pick hP hpick hF M) rfl hm

/-- The vertex of a surface lies over the disks exactly when it is a union of disks. -/
theorem pt_mem_disks_iff (N : Surface.{w + 1} false) :
    OperadicNerve.pt (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false) N ∈
        {S : (Mfld2Op.{w + 1} false).1 _⦋0⦌ |
          ∀ i, Surface.IsDiskUnion false ((OperadicNerve.family S).2 i)} ↔
      N.IsDiskUnion false := by
  refine (iff_of_eq (congrArg (fun S : OperadicNerve.Fam (Surface.forget.{w + 1} false)
      (Surface.continuous_comp.{w + 1} false) => ∀ i : Fin S.1, Surface.IsDiskUnion false (S.2 i))
    (OperadicNerve.family_vertex (OperadicNerve.Fam.singleObj (Surface.forget.{w + 1} false)
      (Surface.continuous_comp.{w + 1} false) N)))).trans ?_
  exact ⟨fun h => h (0 : Fin 1), fun h _ => h⟩

/-- The coherent functors of chosen values send the tautological cocone of the disks over a small
surface to a colimit cocone. -/
theorem isColimitCocone_toUnderlying_surface {F : DiskFunctor.{w, w + 1}
      (C := Surface.{w + 1} false) (Surface.continuous_comp false) (Surface.IsDiskUnion false)}
    {L : F.LinearStructure k} (hF : F.IsStrictId) (pick : ∀ M, L.Pick IsLargeSurface.{w + 1, w} M)
    (hpick : ∀ M : {M : Surface.{w + 1} false // M.IsDiskUnion false},
      pick M.1 = Pick.taut M (not_isLargeSurface_of_isDiskUnion M.2))
    (M : Surface.{w + 1} false) (hM : Small.{w} M) :
    IsColimitCocone
      (subcomplexOverCocone (Mfld2Op.{w + 1} false).2 (Disk2Op.{w + 1} false false)
          (Mfld2Op.vertex M) ≫
        (linearData (fun {_ _} => isLargeSurface_of_hom) pick).toUnderlying
          (Surface.forget.{w + 1} false))
      (((linearData (fun {_ _} => isLargeSurface_of_hom) pick).toUnderlying
          (Surface.forget.{w + 1} false)).app _ (Mfld2Op.vertex M)) :=
  isColimitCocone_toUnderlying (fun {_ _} f => Surface.injective_forget_false_map f)
    (fun D => not_isLargeSurface_of_isDiskUnion D.2) (fun {_ _} => isLargeSurface_of_hom) pick
    hpick hF pt_mem_disks_iff (not_not.2 hM) rfl

end FactorizationHomology.Bridge

end
