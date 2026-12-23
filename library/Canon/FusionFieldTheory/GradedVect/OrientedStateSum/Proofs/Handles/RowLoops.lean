/-
The reading at the pins of the row of a step.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.RowReading
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.SurfaceReading

/-!
# The reading at the pins of a row

Let the resolution of a target go by weak equivalences to a model whose hub is fibrant.  One map
of the bimodule categories to the hub serves every row of a step there: when the two middle marks
of the pins are the images of one bimodule category and one further mark that of vector spaces,
the marks are read in bimodule functors, and the loops at the empty slice as the values in the
inverse of the looped target.

## Main definitions and results

* `FusionFieldTheory.Handles.rowReading`: the reading of any five marks over a hub.
* `FusionFieldTheory.Handles.exists_rowHub`: **one hub for all rows.**
* `FusionFieldTheory.Handles.exists_rowLoops`: **the reading.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace CobordismLow.DimensionTwo.DualPart TensorCat
open FusionFieldTheory.Dualizable (pt isMarked_cells arrFunctor twoPt)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.Handles

/-- A functor whose composite with an equivalence after an inverse is given, solved for. -/
theorem nonempty_iso_comp_inv {C₀ C₁ C₂ C₃ D : Type*} [Category C₀] [Category C₁] [Category C₂]
    [Category C₃] [Category D] (a : C₀ ⥤ C₁) [a.IsEquivalence] (E : C₁ ⥤ D) (L : D ⥤ C₂)
    [L.IsEquivalence] {q : C₂ ⥤ C₃} {q' : C₃ ⥤ C₂} (hq : q ⋙ q' = 𝟭 C₂) {L' : D ⥤ C₃}
    (hL' : L' ≅ L ⋙ q) (T : C₀ ⥤ C₃) (h : a ⋙ E ⋙ L' ≅ T) :
    Nonempty (E ≅ (a.inv ⋙ T) ⋙ q' ⋙ L.inv) := by
  have t : a.inv ⋙ T ≅ E ⋙ L ⋙ q :=
    Functor.isoWhiskerLeft _ h.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight a.asEquivalence.counitIso _ ≪≫ Functor.leftUnitor _ ≪≫
      Functor.isoWhiskerLeft _ hL'
  exact ⟨(Functor.rightUnitor E).symm ≪≫ Functor.isoWhiskerLeft E
      (L.asEquivalence.unitIso ≪≫ Functor.isoWhiskerRight
        ((Functor.rightUnitor L).symm ≪≫ Functor.isoWhiskerLeft L (eqToIso hq.symm)) L.inv) ≪≫
    Functor.isoWhiskerLeft E (Functor.isoWhiskerRight (Functor.associator _ _ _).symm _ ≪≫
      Functor.associator _ _ _) ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight t.symm _⟩

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {e : (A.obj (0 : ℕ)).Obj} (P : TCPresentation k A)

section Hub

variable {H : NUpleSimplicialSpace.{0} 2} (hH : IsCompleteNFoldSegal H)
  (Φ : oneHom (A.obj (1 : ℕ)) (P.obj (FinTensorCat.vect k)) (P.obj (FinTensorCat.vect k)) ⟶ H)
  (hΦ : ∀ K, IsWeakEquivalence (Φ.app K))
  {F' : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {l : F' ⟶ H.curry _⦋0⦌}
  {c₀ c : (Functor.const _).obj Δ[0] ⟶ F'} {Φ₀ : oneHom (A.obj (1 : ℕ))
    (P.obj (FinTensorCat.vect k)) (P.obj (FinTensorCat.vect k)) ⟶ H}
  (hc₀ : c₀ ≫ l = (oneHom (A.obj (1 : ℕ)) (P.obj (FinTensorCat.vect k))
    (P.obj (FinTensorCat.vect k))).objPoint
      (P.one (FinBimodCat.regular (FinTensorCat.vect k))) ≫ (curryMap Φ₀).app (op ⦋0⦌))
  {x : H.Obj} (hx : c ≫ l = H.objPoint x ≫ (curryMap (𝟙 H)).app (op ⦋0⦌))
  (e' : Bicategory.Equivalence (pt hH x) ((hubMap P hH Φ).pseudofunctor.obj
    (twoPt P (FinBimodCat.regular (FinTensorCat.vect k)))))
  (j : arrFunctor (isCompleteNFoldSegal_oneHom P (FinTensorCat.vect k) (FinTensorCat.vect k))
      (P.one (FinBimodCat.regular (FinTensorCat.vect k)))
      (P.one (FinBimodCat.regular (FinTensorCat.vect k))) ⋙
      (hubMap P hH Φ).pseudofunctor.toPrelaxFunctor.mapFunctor _ _ ⋙
      HomReading.conjFunctor e' e' ⋙ legsLoops hH hx ≅ hoCat.map (toLegsHom Φ₀ hc₀ hc₀))
  {Y : NUpleSimplicialSpace.{0} 1}
  (L : (FinBimodCat.regular (FinTensorCat.vect k) ⟶
    FinBimodCat.regular (FinTensorCat.vect k)) ⥤ hoCat Y) [L.IsEquivalence]
  (p : Y = legsHom l l) (hL : legsLabel P Φ₀ hc₀ hc₀ ≅ L ⋙ hoCat.map (eqToHom p))

section Reading

variable {pts : Option (Fin 4) → MarkedBicat (isMarked_cells hH)}
  {Q₂ : FinBimodCat k (FinTensorCat.vect k) (FinTensorCat.vect k)}
  (d : ∀ i, Bicategory.Equivalence (pts i) ((hubMap P hH Φ).pseudofunctor.obj
    (twoPt P (slabCats (FinBimodCat.regular (FinTensorCat.vect k)) Q₂ i))))

/-- Bimodule functors as 1-morphisms between five marks equivalent to their images. -/
abbrev rowImage : HomReading (slabCats (FinBimodCat.regular (FinTensorCat.vect k)) Q₂) pts :=
  ((twoReading P (slabCats (FinBimodCat.regular (FinTensorCat.vect k)) Q₂)).trans
    (HomReading.ofPseudofunctor (hubMap P hH Φ).pseudofunctor
      fun i => twoPt P (slabCats (FinBimodCat.regular (FinTensorCat.vect k)) Q₂ i))).conj d

include hΦ in
/-- The image is by equivalences. -/
theorem isEquivalence_rowImage (i i' : Option (Fin 4)) :
    ((rowImage P hH Φ d).hom i i').IsEquivalence :=
  @Functor.isEquivalence_trans _ _ _ _ _ _ _ _
    (@Functor.isEquivalence_trans _ _ _ _ _ _ _ _ inferInstance
      (isEquivalence_hubMap P hH Φ hΦ
        (twoPt P (slabCats (FinBimodCat.regular (FinTensorCat.vect k)) Q₂ i))
        (twoPt P (slabCats (FinBimodCat.regular (FinTensorCat.vect k)) Q₂ i'))))
    (HomReading.isEquivalence_conjFunctor (d i) (d i'))

/-- **The reading of five marks over a hub** in bimodule functors, given equivalences with the
images of two bimodule categories. -/
def rowReading : HomReading pts (slabCats (FinBimodCat.regular (FinTensorCat.vect k)) Q₂) :=
  haveI := isEquivalence_rowImage P hH Φ hΦ d
  (rowImage P hH Φ d).inverse

/-- The reading is by equivalences. -/
theorem isEquivalence_rowReading (i i' : Option (Fin 4)) :
    ((rowReading P hH Φ hΦ d).hom i i').IsEquivalence :=
  haveI := isEquivalence_rowImage P hH Φ hΦ d
  inferInstanceAs ((rowImage P hH Φ d).hom i i').inv.IsEquivalence

/-- A reading followed by the image is the identity. -/
theorem nonempty_rowReading_counit (i i' : Option (Fin 4)) :
    Nonempty ((rowReading P hH Φ hΦ d).hom i i' ⋙ (twoReading P _).hom i i' ⋙
      (hubMap P hH Φ).pseudofunctor.toPrelaxFunctor.mapFunctor _ _ ⋙
        HomReading.conjFunctor (d i) (d i') ≅ 𝟭 _) :=
  haveI := isEquivalence_rowImage P hH Φ hΦ d
  ⟨Functor.isoWhiskerLeft _ (Functor.associator _ _ _).symm ≪≫
    ((rowImage P hH Φ d).hom i i').asEquivalence.counitIso⟩

end Reading

/-- Five marks, the first and the last of a row at one object. -/
abbrev rowMarks (x : H.Obj) (o u v : MarkedBicat (isMarked_cells hH)) :
    Option (Fin 4) → MarkedBicat (isMarked_cells hH) := fun i => match i with
  | Option.none => o
  | Option.some 0 => pt hH x
  | Option.some 1 => u
  | Option.some 2 => v
  | Option.some 3 => pt hH x

variable {Q₂ : FinBimodCat k (FinTensorCat.vect k) (FinTensorCat.vect k)}
  {o u v : MarkedBicat (isMarked_cells hH)}
  (eo : Bicategory.Equivalence o ((hubMap P hH Φ).pseudofunctor.obj
    (twoPt P (FinBimodCat.regular (FinTensorCat.vect k)))))
  (eu : Bicategory.Equivalence u ((hubMap P hH Φ).pseudofunctor.obj (twoPt P Q₂)))
  (ev : Bicategory.Equivalence v ((hubMap P hH Φ).pseudofunctor.obj (twoPt P Q₂)))

/-- Equivalences of five marks with images, one at both ends of a row. -/
abbrev rowEquivs : ∀ i, Bicategory.Equivalence (rowMarks hH x o u v i)
    ((hubMap P hH Φ).pseudofunctor.obj
      (twoPt P (slabCats (FinBimodCat.regular (FinTensorCat.vect k)) Q₂ i))) :=
  fun i => match i with
  | Option.none => eo
  | Option.some 0 => e'
  | Option.some 1 => eu
  | Option.some 2 => ev
  | Option.some 3 => e'

include j hL in
/-- **The loops of a row**: the reading of the loops at the ends of a row, given those at the
object. -/
theorem nonempty_rowReading_loops :
    Nonempty ((rowReading P hH Φ hΦ (rowEquivs P hH Φ e' eo eu ev)).hom (some 0) (some 3) ≅
      legsLoops hH hx ⋙ hoCat.map (eqToHom p.symm) ⋙ L.inv) := by
  have hone := isCompleteNFoldSegal_oneHom P (FinTensorCat.vect k) (FinTensorCat.vect k)
  let R₃ := ((threeFunctor P (FinBimodCat.regular (FinTensorCat.vect k))
        (FinBimodCat.regular (FinTensorCat.vect k)) ⋙ arrFunctor hone _ _) ⋙
      (hubMap P hH Φ).pseudofunctor.toPrelaxFunctor.mapFunctor _ _) ⋙
    HomReading.conjFunctor e' e'
  have : R₃.IsEquivalence :=
    isEquivalence_rowImage P hH Φ hΦ (rowEquivs P hH Φ e' eo eu ev) (some 0) (some 3)
  obtain ⟨t⟩ := nonempty_comp_inv_iso (arrFunctor hH x x)
    (threeFunctor P (FinBimodCat.regular (FinTensorCat.vect k))
      (FinBimodCat.regular (FinTensorCat.vect k)))
    (arrFunctor hone _ _) ((hubMap P hH Φ).pseudofunctor.toPrelaxFunctor.mapFunctor _ _)
    (HomReading.conjFunctor e' e') R₃
    (hoCat.map (toLegsHom (𝟙 H) hx hx)) (hoCat.map (toLegsHom Φ₀ hc₀ hc₀)) rfl j
  exact nonempty_iso_comp_inv (arrFunctor hH x x) R₃.inv L
    (by rw [← hoCat.map_comp, eqToHom_trans, eqToHom_refl, hoCat.map_id]) hL _ t

end Hub

variable (hP : P.IsStrictAtUnit e)
  {F : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (kF : ∀ m K, SSet.KanComplex ((F.obj m).obj K)) (α : symmMonoidalFun.resolution A ⟶ F)
  (hα : ∀ m K, IsWeakEquivalence ((α.app m).app K))

include hP kF hα in
set_option maxHeartbeats 1000000 in
/-- **The hub of the rows**: one map to the hub and one equivalence at the ends, over which every
row is read with loops as the values in the inverse of the looped target. -/
theorem exists_rowHub (hFf : Canon.IsInjectivelyFibrant (modelHub F))
    {hH : IsCompleteNFoldSegal (modelHub F)} {x : (modelHub F).Obj}
    {c : (Functor.const _).obj Δ[0] ⟶ ((F.obj (0 : ℕ)).curry _⦋1⦌).curry _⦋0⦌}
    (hx : c ≫ surfaceEmptyLeg F = (modelHub F).objPoint x ≫
      (curryMap (𝟙 (modelHub F))).app (op ⦋0⦌))
    (p : closedCells 2 (n := 1) F = legsHom (surfaceEmptyLeg F) (surfaceEmptyLeg F)) :
    haveI := (isCompleteNFoldSegal_hub P hP kF α hα).2
    ∃ (Φ : oneHom (A.obj (1 : ℕ)) (P.obj (FinTensorCat.vect k)) (P.obj (FinTensorCat.vect k)) ⟶
        modelHub F) (hΦ : ∀ K, IsWeakEquivalence (Φ.app K))
      (e' : Bicategory.Equivalence (pt hH x) ((hubMap P hH Φ).pseudofunctor.obj
        (twoPt P (FinBimodCat.regular (FinTensorCat.vect k))))),
      ∀ {Q₂ : FinBimodCat k (FinTensorCat.vect k) (FinTensorCat.vect k)}
        {o u v : MarkedBicat (isMarked_cells hH)}
        (eo : Bicategory.Equivalence o ((hubMap P hH Φ).pseudofunctor.obj
          (twoPt P (FinBimodCat.regular (FinTensorCat.vect k)))))
        (eu : Bicategory.Equivalence u ((hubMap P hH Φ).pseudofunctor.obj (twoPt P Q₂)))
        (ev : Bicategory.Equivalence v ((hubMap P hH Φ).pseudofunctor.obj (twoPt P Q₂))),
        Nonempty ((rowReading P hH Φ hΦ (rowEquivs P hH Φ e' eo eu ev)).hom (some 0) (some 3) ≅
          legsLoops hH hx ⋙ hoCat.map (eqToHom p.symm) ⋙
            (loopedTarget P hP ⋙ hoCat.map (closedCellsMap 2 (n := 1) α)).inv) := by
  obtain ⟨Φ₀, c₀, hc₀, p', hΦ₀, hL⟩ := exists_hubLeg P hP kF α hα
  have := (isCompleteNFoldSegal_hub P hP kF α hα).2
  have cF : ∀ K, IsWeakEquivalence
      (CartesianMonoidalCategory.toUnit ((F.obj (0 : ℕ)).obj K)) := fun K =>
    IsWeakEquivalence.of_comp_left
      ((symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A _ K).comp (hα _ K))
      ((congrArg IsWeakEquivalence (CartesianMonoidalCategory.comp_toUnit _)).mpr
        (P.monoidal.1.isWeakEquivalence_toUnit_obj_zero K))
  have kU : ∀ K, SSet.KanComplex ((((F.obj (0 : ℕ)).curry _⦋1⦌).curry _⦋0⦌).obj K) :=
    fun _ => kF _ _
  have cU : ∀ K, IsWeakEquivalence (CartesianMonoidalCategory.toUnit
      ((((F.obj (0 : ℕ)).curry _⦋1⦌).curry _⦋0⦌).obj K)) :=
    fun _ => cF _
  have hone := isCompleteNFoldSegal_oneHom P (FinTensorCat.vect k) (FinTensorCat.vect k)
  obtain ⟨Φ, hΦ, e', ⟨i⟩⟩ :=
    exists_movedLoops hone hH hFf kU cU Φ₀ hΦ₀ hc₀ hx
  exact ⟨Φ, hΦ, e', fun eo eu ev => nonempty_rowReading_loops P hH Φ hΦ hc₀ hx e' i
    (loopedTarget P hP ⋙ hoCat.map (closedCellsMap 2 (n := 1) α)) p (eqToIso hL) eo eu ev⟩

include hP kF hα in
/-- **The reading at the pins of a row.** See the module's doc. -/
theorem exists_rowLoops (hFf : Canon.IsInjectivelyFibrant (modelHub F))
    {hH : IsCompleteNFoldSegal (modelHub F)} {x : (modelHub F).Obj}
    {c : (Functor.const _).obj Δ[0] ⟶ ((F.obj (0 : ℕ)).curry _⦋1⦌).curry _⦋0⦌}
    (hx : c ≫ surfaceEmptyLeg F = (modelHub F).objPoint x ≫
      (curryMap (𝟙 (modelHub F))).app (op ⦋0⦌))
    (p : closedCells 2 (n := 1) F = legsHom (surfaceEmptyLeg F) (surfaceEmptyLeg F)) :
    haveI := (isCompleteNFoldSegal_hub P hP kF α hα).2
    ∃ (Φ : oneHom (A.obj (1 : ℕ)) (P.obj (FinTensorCat.vect k)) (P.obj (FinTensorCat.vect k)) ⟶
        modelHub F),
      (∀ K, IsWeakEquivalence (Φ.app K)) ∧
      Nonempty (Bicategory.Equivalence (pt hH x) ((hubMap P hH Φ).pseudofunctor.obj
        (twoPt P (FinBimodCat.regular (FinTensorCat.vect k))))) ∧
      ∀ {R₀ : (((modelHub F).curry _⦋3⦌).obj (op Tower.bandIndex)) _⦋0⦌}
        {a b : hoCat (legsHom (surfaceEmptyLeg F) (surfaceEmptyLeg F))} {f : a ⟶ b}
        (r : Tower.StepRows hH hx R₀ f) {o : MarkedBicat (isMarked_cells hH)}
        {Q₂ : FinBimodCat k (FinTensorCat.vect k) (FinTensorCat.vect k)},
        Bicategory.Equivalence o ((hubMap P hH Φ).pseudofunctor.obj
          (twoPt P (FinBimodCat.regular (FinTensorCat.vect k)))) →
        (∀ v : Fin 4, v = 1 ∨ v = 2 → Nonempty (Bicategory.Equivalence (r.pts o (some v))
          ((hubMap P hH Φ).pseudofunctor.obj (twoPt P Q₂)))) →
        ∃ (R : HomReading (r.pts o)
            (slabCats (FinBimodCat.regular (FinTensorCat.vect k)) Q₂))
          (d : ∀ i, Bicategory.Equivalence (r.pts o i) ((hubMap P hH Φ).pseudofunctor.obj
            (twoPt P (slabCats (FinBimodCat.regular (FinTensorCat.vect k)) Q₂ i)))),
          (∀ i j, (R.hom i j).IsEquivalence) ∧
          (∀ i j, Nonempty (R.hom i j ⋙ (twoReading P _).hom i j ⋙
              (hubMap P hH Φ).pseudofunctor.toPrelaxFunctor.mapFunctor _ _ ⋙
              HomReading.conjFunctor (d i) (d j) ≅ 𝟭 _)) ∧
          Nonempty (R.hom (some 0) (some 3) ≅ legsLoops hH hx ⋙ hoCat.map (eqToHom p.symm) ⋙
            (loopedTarget P hP ⋙ hoCat.map (closedCellsMap 2 (n := 1) α)).inv) := by
  have := (isCompleteNFoldSegal_hub P hP kF α hα).2
  obtain ⟨Φ, hΦ, e', hloops⟩ := exists_rowHub P hP kF α hα hFf hx p
  refine ⟨Φ, hΦ, ⟨e'⟩, fun {R₀ a b f} r {o Q₂} eo hmid => ?_⟩
  let d : ∀ i, Bicategory.Equivalence (r.pts o i) ((hubMap P hH Φ).pseudofunctor.obj
      (twoPt P (slabCats (FinBimodCat.regular (FinTensorCat.vect k)) Q₂ i))) := fun i =>
    match i with
    | Option.none => eo
    | Option.some 0 => e'
    | Option.some 1 => (hmid 1 (Or.inl rfl)).some
    | Option.some 2 => (hmid 2 (Or.inr rfl)).some
    | Option.some 3 => e'
  exact ⟨rowReading P hH Φ hΦ d, d, isEquivalence_rowReading P hH Φ hΦ d,
    nonempty_rowReading_counit P hH Φ hΦ d,
    hloops eo (hmid 1 (Or.inl rfl)).some (hmid 2 (Or.inr rfl)).some⟩

end FusionFieldTheory.Handles
