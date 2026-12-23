/-
Derived functors commute with obstruction classes when they lift.
-/
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SquareZero.Lifting
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SquareZero.FourTermMap

/-!
# Derived functors and obstruction classes

A functor `G` of complexes with a lift to two square-zero thickenings has, through an exact model
`Φ ⟶ G` inducing `F` on derived categories, the property that `F` carries the obstruction class of
a complex to that of its image, wherever the model computes `G`.

## Main results

* `CategoryTheory.SquareZeroThickening.Lift.map_classNatTrans`
* `CategoryTheory.SquareZeroThickening.Lift.map_obstruction`
-/

universe w₁ w₂ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Category Limits DerivedCategory

noncomputable section

namespace CategoryTheory.SquareZeroThickening

variable {B : Type u₁} [Category.{v₁} B] [Abelian B] [HasDerivedCategory.{w₁} B]
  {B' : Type u₂} [Category.{v₂} B'] [Abelian B']
  {C : Type u₃} [Category.{v₃} C] [Abelian C] [HasDerivedCategory.{w₂} C]
  {C' : Type u₄} [Category.{v₄} C'] [Abelian C']
  {𝔗 : SquareZeroThickening (CochainComplex B ℤ) B'}
  {𝔖 : SquareZeroThickening (CochainComplex C ℤ) C'}
  (L : Lift 𝔗 𝔖) (𝔠 : 𝔗.Cover) (𝔠' : 𝔖.Cover)
  {F : DerivedCategory B ⥤ DerivedCategory C} [F.CommShift ℤ]
  {Φ : CochainComplex B ℤ ⥤ CochainComplex C ℤ} [Φ.PreservesZeroMorphisms] [Φ.CommShift ℤ]
  (hΦ : CochainComplex.MapsConnectingMaps Φ) (β : Q ⋙ F ⟶ Φ ⋙ Q) [NatTrans.CommShift β ℤ]
  (hex : ∀ S : ShortComplex (CochainComplex B ℤ), S.ShortExact → (S.map Φ).ShortExact)
  (α : Φ ⟶ L.G) {N : CochainComplex B ℤ} (P : 𝔗.Presentation N)
  (hW : 𝔖.IsFlat (L.G'.obj P.W))

include hΦ hex P hW in
/-- **The class of a complex goes to that of its image.** -/
theorem Lift.map_classNatTrans :
    F.map (𝔠.classNatTrans.app N) ≫ (F.commShiftIso (2 : ℤ)).hom.app _ ≫
      (β.app (𝔗.T.obj N) ≫ Q.map (α.app (𝔗.T.obj N) ≫ L.twist.app N))⟦(2 : ℤ)⟧' =
      (β.app N ≫ Q.map (α.app N)) ≫ 𝔠'.classNatTrans.app (L.G.obj N) := by
  rw [𝔠.classNatTrans_app_eq P, assoc]
  let S := P.fourTerm
  let S' := S.map Φ (hex _ S.shortExact₁) (hex _ S.shortExact₂)
  have hS : S'.cls ≫ (Q.map (α.app (𝔗.T.obj N) ≫ L.twist.app N))⟦(2 : ℤ)⟧' =
      Q.map (α.app N) ≫ 𝔠'.classNatTrans.app (L.G.obj N) := by
    refine L.cls_comm P 𝔠' hW S' (α.app (𝔗.T.obj N)) (α.app S.G) (α.app S.F) (α.app N)
      (α.naturality S.f) ?_ (α.naturality S.g)
    refine ((congrArg (· ≫ α.app S.F) (Φ.map_comp S.p S.j).symm).trans
      (α.naturality S.mid)).trans ?_
    simp only [S, Presentation.fourTerm, CochainComplex.FourTerm.mid_ofExact]
    rfl
  have hm := CochainComplex.FourTerm.map_cls hΦ β S (hex _ S.shortExact₁) (hex _ S.shortExact₂)
  rw [Functor.map_comp]
  simp only [← assoc] at hm ⊢
  refine (congrArg (· ≫ _) hm).trans ?_
  rw [assoc, hS, assoc]

variable {Td : DerivedCategory B ⥤ DerivedCategory B} (e : Q ⋙ Td ≅ 𝔗.T ⋙ Q)
  {Td' : DerivedCategory C ⥤ DerivedCategory C} (e' : Q ⋙ Td' ≅ 𝔖.T ⋙ Q)
  (τ : Td ⋙ F ⟶ F ⋙ Td')

include hΦ hex P hW in
/-- **A functor that lifts carries obstructions to obstructions**, at the objects isomorphic to
complexes that its model computes. -/
theorem Lift.map_obstruction [IsIso (β.app N ≫ Q.map (α.app N))]
    (hτ : F.map (e.inv.app N) ≫ τ.app (Q.obj N) ≫ Td'.map (β.app N ≫ Q.map (α.app N)) =
      (β.app (𝔗.T.obj N) ≫ Q.map (α.app (𝔗.T.obj N) ≫ L.twist.app N)) ≫ e'.inv.app (L.G.obj N))
    {M : DerivedCategory B} (i : Q.obj N ≅ M) :
    F.map ((𝔠.obstruction Td e).app M) ≫ (F.commShiftIso (2 : ℤ)).hom.app (Td.obj M) ≫
      (τ.app M)⟦(2 : ℤ)⟧' = (𝔠'.obstruction Td' e').app (F.obj M) := by
  suffices h : F.map ((𝔠.obstruction Td e).app (Q.obj N)) ≫
      (F.commShiftIso (2 : ℤ)).hom.app (Td.obj (Q.obj N)) ≫ (τ.app (Q.obj N))⟦(2 : ℤ)⟧' =
        (𝔠'.obstruction Td' e').app (F.obj (Q.obj N)) by
    let η : F ⟶ F ⋙ Td' ⋙ shiftFunctor (DerivedCategory C) (2 : ℤ) :=
      Functor.whiskerRight (𝔠.obstruction Td e) F ≫
        Functor.whiskerLeft Td (F.commShiftIso (2 : ℤ)).hom ≫
          Functor.whiskerRight τ (shiftFunctor (DerivedCategory C) (2 : ℤ))
    let η' : F ⟶ F ⋙ Td' ⋙ shiftFunctor (DerivedCategory C) (2 : ℤ) :=
      Functor.whiskerLeft F (𝔠'.obstruction Td' e')
    show η.app M = η'.app M
    rw [← cancel_epi (F.map i.hom), η.naturality i.hom, η'.naturality i.hom]
    exact congrArg (· ≫ _) h
  let γ : F.obj (Q.obj N) ⟶ Q.obj (L.G.obj N) := β.app N ≫ Q.map (α.app N)
  have : IsIso γ := ‹_›
  have hn := (𝔠'.obstruction Td' e').naturality γ
  simp only [Functor.id_map, Functor.comp_map] at hn
  rw [← cancel_mono ((Td'.map γ)⟦(2 : ℤ)⟧' ), ← hn,
    𝔠'.obstruction_app Td' e' (𝔠'.presentation (L.G.obj N)), 𝔠.obstruction_app Td e P,
    ← 𝔠'.classNatTrans_app_eq (𝔠'.presentation (L.G.obj N))]
  refine Eq.trans ?_ ((congrArg (· ≫ _) (L.map_classNatTrans 𝔠 𝔠' hΦ β hex α P hW)).trans
    (assoc _ _ _))
  rw [𝔠.classNatTrans_app_eq P]
  have hc := (F.commShiftIso (2 : ℤ)).hom.naturality (e.inv.app N)
  simp only [Functor.comp_map, Functor.comp_obj] at hc
  simp only [Functor.map_comp, assoc]
  rw [reassoc_of% hc]
  simp only [← Functor.map_comp]
  refine congrArg (fun t => _ ≫ _ ≫ t) (congrArg (shiftFunctor _ (2 : ℤ)).map ?_)
  refine Eq.trans ?_ ((hτ.trans (assoc _ _ _)).trans
    (congrArg (β.app _ ≫ ·) ((congrArg (· ≫ _) (Q.map_comp _ _)).trans (assoc _ _ _))))
  simp only [γ]

end CategoryTheory.SquareZeroThickening

end
