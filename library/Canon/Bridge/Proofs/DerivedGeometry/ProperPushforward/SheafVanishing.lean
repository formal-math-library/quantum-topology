import Canon.Lemmas.DerivedGeometry.ProperPushforward.Proofs.ValueAlongEdge
import Canon.Lemmas.DerivedGeometry.ProperPushforward.Proofs.ValueHomologyExact
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.LocalHomology
import Canon.Lemmas.DerivedGeometry.ProperPushforward.Proofs.CounitComposite

/-!
# Vanishing of the homology of sheaves at points

The homology in one degree of a sheaf at a dg point vanishes exactly when that of its value does.
It is invariant under isomorphisms of sheaves, vanishes along distinguished triangles as exactness
prescribes, and moves along bijective comparison maps.

## Main results

* `DerivedGeometry.Prestack.subsingleton_sheafHomologyIn_iff`: the values;
* `DerivedGeometry.Prestack.subsingleton_sheafHomologyIn_obj₁`: triangles.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite
  MonoidalCategory CartesianMonoidalCategory InfinityCat InfinityFoundations
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace CategoryTheory.Functor.IsHomological

variable {C A : Type*} [Category* C] [Category* A] [Abelian A] [HasShift C ℤ] [HasZeroObject C]
  [Preadditive C] [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]
  (F : C ⥤ A) [F.IsHomological]

/-- A homological functor that vanishes on shifts of the ends of a triangle vanishes on that of
the middle. -/
theorem isZero_shift_obj₂ {T : Triangle C} (hT : T ∈ distTriang C) (m : ℤ)
    (h₁ : IsZero (F.obj (T.obj₁⟦m⟧))) (h₃ : IsZero (F.obj (T.obj₃⟦m⟧))) :
    IsZero (F.obj (T.obj₂⟦m⟧)) :=
  (F.map_distinguished_exact _ (Triangle.shift_distinguished T hT m)).isZero_of_both_zeros
    (h₁.eq_of_src _ _) (h₃.eq_of_tgt _ _)

/-- A homological functor that vanishes on shifts of the middle and the end of a triangle vanishes
on that of the start. -/
theorem isZero_shift_obj₁ {T : Triangle C} (hT : T ∈ distTriang C) {m m' : ℤ} (hm : m' + 1 = m)
    (h₂ : IsZero (F.obj (T.obj₂⟦m⟧))) (h₃ : IsZero (F.obj (T.obj₃⟦m'⟧))) :
    IsZero (F.obj (T.obj₁⟦m⟧)) :=
  isZero_shift_obj₂ F (inv_rot_of_distTriang _ hT) m (h₃.of_iso
    (F.mapIso ((shiftFunctorAdd' C (-1) m m' (by omega)).app T.obj₃).symm)) h₂

end CategoryTheory.Functor.IsHomological

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}
  (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (n : ℤ)

/-- The module of homology at a point and that of the value have the same elements. -/
theorem nonempty_equiv_sheafHomologyIn {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR : (dgPoints.algebra Y).app _ y = algebraVertex R)
    (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    Nonempty (((sheafHomologyIn n Y).obj (HomotopyCategory.mk y, HomotopyCategory.mk F)).module ≃
      (moduleOf R ((pointValue hR).app _ F)).toDGModule.homology n) := by
  have key : ∀ (P : SemifreePair k) (M : SemifreeModule R.1.obj), P = ⟨R, M⟩ →
      Nonempty ((P.ringHomologyIn n).module ≃ M.toDGModule.homology n) := by
    rintro _ M rfl
    exact ⟨Equiv.refl _⟩
  exact key _ _ (ofVertex_qcohSingle hR F)

/-- **Vanishing of homology at a point is that of the value.** -/
theorem subsingleton_sheafHomologyIn_iff (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    Subsingleton ((sheafHomologyIn n Y).obj (HomotopyCategory.mk y, HomotopyCategory.mk F)).module ↔
      ∀ a, ((valueTuple Y F y).obj a).toDGModule.HomologyVanishes n := by
  obtain ⟨R, hR⟩ : ∃ R, (dgPoints.algebra Y).app _ y = algebraVertex R :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  obtain ⟨e⟩ := nonempty_equiv_sheafHomologyIn y n hR F
  rw [valueTuple_eq_pointValue hR, e.subsingleton_congr,
    ← DGModule.homologyVanishes_iff_subsingleton]
  exact ⟨fun h _ => h, fun h => h (⟨0, Nat.one_pos⟩ : Fin 1)⟩

/-- Vanishing of homology at a point is invariant under isomorphisms. -/
theorem subsingleton_sheafHomologyIn_of_iso
    {a b : ((SSet.truncation 2).obj (QCoh Y : SSet.{u + 1})).HomotopyCategory} (e : a ≅ b)
    (h : Subsingleton ((sheafHomologyIn n Y).obj (HomotopyCategory.mk y, a)).module) :
    Subsingleton ((sheafHomologyIn n Y).obj (HomotopyCategory.mk y, b)).module := by
  have : IsIso (Prod.mkHom (𝟙 (HomotopyCategory.mk (V := (SSet.truncation 2).obj
      (dgPoints Y : SSet.{u + 1})) y)) e.hom) := ((Iso.refl _).prod e).isIso_hom
  have hb := RingModule.bijective_map_of_isIso
    ((sheafHomologyIn n Y).map (Prod.mkHom (𝟙 (HomotopyCategory.mk (V := (SSet.truncation 2).obj
      (dgPoints Y : SSet.{u + 1})) y)) e.hom))
  exact (Equiv.ofBijective _ hb).symm.subsingleton

/-- Vanishing of homology at a point passes to retracts. -/
theorem subsingleton_sheafHomologyIn_of_retract
    {a b : ((SSet.truncation 2).obj (QCoh Y : SSet.{u + 1})).HomotopyCategory} (e : Retract b a)
    (h : Subsingleton ((sheafHomologyIn n Y).obj (HomotopyCategory.mk y, a)).module) :
    Subsingleton ((sheafHomologyIn n Y).obj (HomotopyCategory.mk y, b)).module := by
  let e' := e.map (Prod.sectR (HomotopyCategory.mk (V := (SSet.truncation 2).obj
    (dgPoints Y : SSet.{u + 1})) y) _ ⋙ sheafHomologyIn n Y)
  have hinj : Function.LeftInverse (RingModule.Hom.map e'.r) (RingModule.Hom.map e'.i) := fun m =>
    congrArg (fun t => RingModule.Hom.map t m) e'.retract
  exact @Function.Injective.subsingleton _ _ _ hinj.injective h

section Triangle

variable {y n}
  [HasShift (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) ℤ]
  [HasZeroObject (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}))]
  [Preadditive (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) n).Additive]
  [Pretriangulated (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}))]
  (φ : SuspensionIso (QCoh Y : SSet.{u + 1})
    (shiftFunctor (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) (1 : ℤ)))
  (hC : SSet.IsStableCategory (QCoh Y : SSet.{u + 1}))
  (hdist : ∀ T : Triangle (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})),
    T ∈ distTriang _ ↔ IsCofiberTriangle φ T)

omit [HasZeroObject (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}))]
  [Preadditive (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) n).Additive]
  [Pretriangulated (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}))] in
include φ hC in
/-- Vanishing in one degree is vanishing in degree zero of a shift. -/
theorem subsingleton_sheafHomologyIn_iff_isZero {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR : (dgPoints.algebra Y).app _ y = algebraVertex R) {m : ℤ} (hm : m = -n)
    (X : SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) :
    Subsingleton ((sheafHomologyIn n Y).obj (HomotopyCategory.mk y, X)).module ↔
      IsZero ((valueHomologyGroup hR).obj (X⟦m⟧)) := by
  obtain ⟨(F : (QCoh Y : SSet.{u + 1}) _⦋0⦌), rfl⟩ := HomotopyCategory.mk_surjective X
  refine (subsingleton_sheafHomologyIn_iff y n F).trans
    (Iff.trans ?_ (isZero_valueHomology_shift_iff hR φ hC _ m).symm)
  rw [valueTuple_eq_pointValue hR, hm, neg_neg]
  exact ⟨fun h => h (⟨0, Nat.one_pos⟩ : Fin 1), fun h _ => h⟩

include φ hC hdist in
/-- **The start of a triangle**: it has no homology in a degree where the middle has none and
above which the end has none. -/
theorem subsingleton_sheafHomologyIn_obj₁ {A B C : SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})}
    {f : A ⟶ B} {g : B ⟶ C} {h : C ⟶ A⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang _) {n' : ℤ} (hn' : n + 1 = n')
    (h₂ : Subsingleton ((sheafHomologyIn n Y).obj (HomotopyCategory.mk y, B)).module)
    (h₃ : Subsingleton ((sheafHomologyIn n' Y).obj (HomotopyCategory.mk y, C)).module) :
    Subsingleton ((sheafHomologyIn n Y).obj (HomotopyCategory.mk y, A)).module := by
  obtain ⟨R, hR⟩ : ∃ R, (dgPoints.algebra Y).app _ y = algebraVertex R :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  have := isHomological_valueHomology hR φ hC hdist
  rw [subsingleton_sheafHomologyIn_iff_isZero φ hC hR (m := -n) rfl] at h₂ ⊢
  rw [subsingleton_sheafHomologyIn_iff_isZero φ hC hR (m := -n') rfl] at h₃
  revert h₂ h₃
  generalize (valueHomologyGroup hR : SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}) ⥤
    AddCommGrpCat.{u}) = H at this ⊢
  exact fun h₃ h₂ => Functor.IsHomological.isZero_shift_obj₁ H hT (m := -n) (m' := -n') (by omega) h₂ h₃

include φ hC hdist in
/-- **The end of a triangle**: it has no homology in a degree where the middle has none and below
which the start has none. -/
theorem subsingleton_sheafHomologyIn_obj₃ {A B C : SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})}
    {f : A ⟶ B} {g : B ⟶ C} {h : C ⟶ A⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang _) {m : ℤ} (hm : m + 1 = n)
    (h₁ : Subsingleton ((sheafHomologyIn m Y).obj (HomotopyCategory.mk y, A)).module)
    (h₂ : Subsingleton ((sheafHomologyIn n Y).obj (HomotopyCategory.mk y, B)).module) :
    Subsingleton ((sheafHomologyIn n Y).obj (HomotopyCategory.mk y, C)).module := by
  obtain ⟨R, hR⟩ : ∃ R, (dgPoints.algebra Y).app _ y = algebraVertex R :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  have := isHomological_valueHomology hR φ hC hdist
  rw [subsingleton_sheafHomologyIn_iff_isZero φ hC hR (m := -m) rfl] at h₁
  rw [subsingleton_sheafHomologyIn_iff_isZero φ hC hR (m := -n) rfl] at h₂ ⊢
  revert h₁ h₂
  generalize (valueHomologyGroup hR : SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}) ⥤
    AddCommGrpCat.{u}) = H at this ⊢
  exact fun h₂ h₁ => Functor.IsHomological.isZero_shift_obj₂ H (rot_of_distTriang _ hT) (-n) h₂
    (h₁.of_iso (H.mapIso
      ((shiftFunctorAdd' _ 1 (-n) (-m) (by omega)).app A).symm))

include φ hC hdist in
/-- **A summand of sums**: homology vanishes at an object whose identity is a sum of maps through
objects at which it vanishes. -/
theorem subsingleton_sheafHomologyIn_of_sum {J : Type*} [Fintype J]
    {B : SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})}
    {A : J → SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})} (a : ∀ j, B ⟶ A j) (b : ∀ j, A j ⟶ B)
    (hid : ∑ j, a j ≫ b j = 𝟙 B)
    (h : ∀ j, Subsingleton ((sheafHomologyIn n Y).obj (HomotopyCategory.mk y, A j)).module) :
    Subsingleton ((sheafHomologyIn n Y).obj (HomotopyCategory.mk y, B)).module := by
  obtain ⟨R, hR⟩ : ∃ R, (dgPoints.algebra Y).app _ y = algebraVertex R :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  have := isHomological_valueHomology hR φ hC hdist
  have hiff := fun X => subsingleton_sheafHomologyIn_iff_isZero φ hC hR (m := -n) rfl X
  simp only [hiff] at h ⊢
  revert h
  generalize (valueHomologyGroup hR : SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}) ⥤
    AddCommGrpCat.{u}) = H at this ⊢
  intro h
  refine (IsZero.iff_id_eq_zero _).2 ?_
  rw [← CategoryTheory.Functor.map_id, ← CategoryTheory.Functor.map_id, ← hid,
    (CategoryTheory.shiftFunctor _ (-n)).map_sum, H.map_sum]
  exact Finset.sum_eq_zero fun j _ => by
    rw [Functor.map_comp, Functor.map_comp, (h j).eq_of_tgt (H.map _) 0, zero_comp]

end Triangle

end DerivedGeometry.Prestack

end
