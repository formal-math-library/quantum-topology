import Canon.Lemmas.ClassicalLanglands.KFlatFamily.Transports
import Canon.Lemmas.DerivedGeometry.SchemeLineBundles.LineSections
import Canon.Lemmas.DerivedGeometry.SchemeLineBundles.SheafConnectivity

/-!
# Line bundles on a scheme and on its stack

An invertible module on a quasi-compact separated scheme over a field of characteristic zero gives
a line bundle on the stack of the scheme, and tensor products give tensor products.

## Main results

* `DerivedGeometry.IsSheafFunctor.isPowerOf`, `isTensorOf_pair`: powers and tensor products;
* `DerivedGeometry.IsSheafFunctor.isLineBundle`: line bundles.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  InfinityCat InfinityCat.RelativeLocalization SSet

noncomputable section

namespace AlgebraicGeometry.Scheme

open DerivedGeometry (mapTarget isUniversal_mapTarget)
open Modules

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)} {X : P.FullSubcategory}

set_option backward.isDefEq.respectTransparency false in
/-- A tensor product of two complexes, as a universal map of tuples. -/
theorem KFlatTuple.exists_pair_hom {A B T : (isKFlatQuasicoherent X.obj.left).FullSubcategory}
    (e : tensorComplex A.obj B.obj ≅ T.obj) :
    ∃ f : (⟨X, 2, ![A, B]⟩ : KFlatTuple P) ⟶ ⟨X, 1, fun _ => T⟩, f.base = 𝟙 X.obj ∧
      f.index = FinPtd.fold.{u + 1} 2 ∧ ∀ j, (f.map j).IsUniversal :=
  ⟨{ base := 𝟙 X.obj
     index := FinPtd.fold.{u + 1} 2
     map := fun j => mapTarget ((ComplexMultilinearMap.toTensor fun a =>
       ((![A, B] : Fin 2 → (isKFlatQuasicoherent X.obj.left).FullSubcategory) a).obj).extendAll
         (fold_eq_some.{u} j)) e.hom }, rfl, rfl,
    fun j => isUniversal_mapTarget ((ComplexMultilinearMap.isUniversal_toTensor fun a =>
      ((![A, B] : Fin 2 → (isKFlatQuasicoherent X.obj.left).FullSubcategory) a).obj).extendAll
        (fold_eq_some.{u} j)) e⟩

variable {M : X.obj.left.Modules}

/-- The powers of a line bundle, as universal maps of tuples. -/
theorem KFlatTuple.exists_power_hom (hM : M.IsInvertible) (n : ℕ) :
    ∃ f : (⟨X, n, fun _ => lineComplex M hM⟩ : KFlatTuple P) ⟶
        ⟨X, 1, fun _ => lineComplex _ (StatementNotions.isInvertible_tensorPower hM n)⟩,
      f.base = 𝟙 X.obj ∧ f.index = FinPtd.fold.{u + 1} n ∧ ∀ j, (f.map j).IsUniversal := by
  have h : ∀ j, ∃ u : ComplexMultilinearMap (𝟙 X.obj.left)
      (fun _ : {i : Fin n // FinPtd.fold.{u + 1} n i = some j} => (lineComplex M hM).obj)
      (lineComplex _ (StatementNotions.isInvertible_tensorPower hM n)).obj, u.IsUniversal := fun j =>
    ComplexMultilinearMap.exists_isUniversal_tensorPower M n ((Fintype.card_congr
      (Equiv.subtypeUnivEquiv fun _ => congrArg some (Subsingleton.elim _ _))).trans
        (Fintype.card_fin n))
  choose u hu using h
  exact ⟨{ base := 𝟙 X.obj, index := FinPtd.fold.{u + 1} n, map := u }, rfl, rfl, hu⟩

end AlgebraicGeometry.Scheme

namespace DerivedGeometry

open Scheme (KFlatTuple lineComplex)

variable {k : Type u} [Field k] [CharZero k]
  {c : CocartesianLifts (KFlatTuple.proj (P := qcsSchemes k))} {X : (qcsSchemes k).FullSubcategory}
  {Z : Prestack k} {s : nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements ⟶
    (Prestack.dgPoints Z : SSet.{u + 1})}
  {Λ : kFlatFibre X ⟶ (Prestack.QCohTensor Z : SSet.{u + 1})} (h : IsSheafFunctor c X s Λ)
  {M : X.obj.left.Modules} (hM : M.IsInvertible)

/-- **The sheaf of a power of a line bundle is the power of its sheaf.** -/
theorem IsSheafFunctor.isPowerOf (n : ℕ) :
    InfinityCat.IsPowerOf (Prestack.qcohProj Z) n (h.sheaf (lineComplex M hM)).1
      (h.sheaf (lineComplex _ (StatementNotions.isInvertible_tensorPower hM n))).1 := by
  obtain ⟨f, hf, hi, hu⟩ := KFlatTuple.exists_power_hom (P := qcsSchemes k) hM n
  exact h.isTensorOf f hf hi hu

/-- **The sheaf of a tensor product of line bundles is the tensor product of their sheaves.** -/
theorem IsSheafFunctor.isTensorOf_pair {N T : X.obj.left.Modules} (hN : N.IsInvertible)
    (hT : T.IsInvertible) (e : Scheme.Modules.tensorObj M N ≅ T) :
    InfinityCat.IsTensorOf (Prestack.qcohProj Z)
      ![(h.sheaf (lineComplex M hM)).1, (h.sheaf (lineComplex N hN)).1]
      (h.sheaf (lineComplex T hT)).1 := by
  obtain ⟨i⟩ := Scheme.Modules.nonempty_tensorComplex_single_iso M N (add_zero (0 : ℤ))
  obtain ⟨f, hf, hi, hu⟩ := KFlatTuple.exists_pair_hom (P := qcsSchemes k) (X := X)
    (A := lineComplex M hM) (B := lineComplex N hN) (T := lineComplex T hT)
    (i ≪≫ (HomologicalComplex.single _ _ 0).mapIso e)
  refine (congrArg (fun x => InfinityCat.IsTensorOf (Prestack.qcohProj Z) x _) ?_).mp
    (h.isTensorOf f hf hi hu)
  funext i
  fin_cases i <;> rfl

/-- **A line bundle on a scheme gives a line bundle on its stack.** -/
theorem IsSheafFunctor.isLineBundle {η : (schemeOrdinaryPoints k).obj X.obj ⟶ Z.obj}
    (hη : IsUniversalMapTo IsDerivedStack η)
    (hs : AreNaturallyEquivalent (η.left : nerve _ ⟶ Z.points)
      (s ≫ (Prestack.dgPoints Z).ι ≫ fst _ _)) :
    Prestack.IsLineBundle Z (h.sheaf (lineComplex M hM)) := by
  have hc : ∀ {N : X.obj.left.Modules} (hN : N.IsInvertible),
      h.sheaf (lineComplex N hN) ∈ Prestack.connectiveSheaves Z := fun hN =>
    h.sheaf_mem_connectiveSheaves hη hs _ fun m hm =>
      HomologicalComplex.isZero_single_obj_X _ _ _ _ hm.ne'
  let d := @asIso _ _ _ _ (Scheme.Modules.dualEval M)
    (Scheme.Modules.isIso_dualEval (M := M) hM.exists_frame)
  exact ⟨hc hM, _, hc hM.dual, _,
    h.isTensorOf_pair hM hM.dual (StatementNotions.isInvertible_tensorPower hM 0) d,
    (congrArg (fun x => InfinityCat.IsTensorOf (Prestack.qcohProj Z) x _)
      (funext fun i => i.elim0)).mp (h.isPowerOf hM 0)⟩

end DerivedGeometry
