import Canon.Lemmas.DerivedGeometry.DGModule.QuasiIso
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.Localization.Opposite

/-!
# Objects of the derived category of a dg algebra

Isomorphic objects of the derived category have the same homology, and the zero module is a zero
object of it.

## Main results

* `ComplementaryLemmas.isZero_localization`: localizations take zero objects to zero objects.
* `ComplementaryLemmas.homologyVanishes_of_iso`: isomorphic objects have the same vanishing homology.
* `ComplementaryLemmas.isZero_Q_iff`: the zero objects of the derived category are the acyclic modules.
-/

universe u v

open CategoryTheory DerivedGeometry Limits

namespace ComplementaryLemmas

section Localization

variable {C D : Type*} [Category* C] [Category* D] (L : C ⥤ D) (W : MorphismProperty C)
  [L.IsLocalization W]

include W in
/-- A localization takes terminal objects to terminal objects. -/
theorem nonempty_unique_to_localization {Z : C} (hZ : ∀ X, Nonempty (Unique (X ⟶ Z))) (X : D) :
    Nonempty (Unique (X ⟶ L.obj Z)) := by
  let τ : 𝟭 D ⟶ (Functor.const D).obj (L.obj Z) :=
    Localization.liftNatTrans L W L (L ⋙ (Functor.const D).obj (L.obj Z)) _ _
      { app X := L.map (hZ X).some.default
        naturality {X Y} f := by
          rw [← L.map_comp, (hZ X).some.uniq (f ≫ _)]
          exact (Category.comp_id _).symm }
  have hτ : τ.app (L.obj Z) = 𝟙 _ := by
    refine (Localization.liftNatTrans_app L W _ _ _ _ _ Z).trans ?_
    simp [← (hZ Z).some.uniq (𝟙 Z)]
  exact ⟨⟨⟨τ.app X⟩, fun g => (Category.comp_id g).symm.trans
    ((congrArg (g ≫ ·) hτ.symm).trans ((τ.naturality g).trans (Category.comp_id _)))⟩⟩

include W in
/-- A localization takes zero objects to zero objects. -/
theorem isZero_localization {Z : C} (hZ : IsZero Z) : IsZero (L.obj Z) where
  unique_from := nonempty_unique_to_localization L W hZ.unique_from
  unique_to Y :=
    have ⟨h⟩ := nonempty_unique_to_localization L.op W.op hZ.op.unique_from (.op Y)
    ⟨⟨⟨h.default.unop⟩, fun f => congrArg Quiver.Hom.unop (h.uniq f.op)⟩⟩

end Localization

section Homology

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k}

/-- There is a zero module. -/
theorem exists_isZero_dgModule (A : DGAlgCat.{u} k) : ∃ Z : DGModule A, IsZero Z :=
  ⟨{ carrier := PUnit
     deg _ := ⊥
     isInternal := ⟨fun _ _ _ => DFinsupp.ext fun _ => Subsingleton.elim _ _,
       fun _ => ⟨DirectSum.of _ 0 ⟨_, rfl⟩, rfl⟩⟩
     smul_mem _ _ := rfl
     d := 0
     d_mem _ := rfl
     d_d _ := rfl
     d_smul _ _ := rfl }, (IsZero.iff_id_eq_zero _).2 (DGModule.hom_ext fun _ => rfl)⟩

/-- The homology of dg modules in degree `n`. -/
def homologyFunctor (A : DGAlgCat.{u} k) (n : ℤ) : DGModule A ⥤ AddCommGrpCat.{u} where
  obj M := .of (M.homology n)
  map {M N} f := AddCommGrpCat.ofHom (QuotientAddGroup.map _ _
    ((f.toLinearMap.toAddMonoidHom.comp (M.cycles n).subtype).codRestrict (N.cycles n)
      fun x => DGModule.map_mem_cycles f x.2) fun _ hx => DGModule.map_mem_boundaries f hx)
  map_id M := by
    ext
    rfl
  map_comp f g := by
    ext
    rfl

/-- The homology of the objects of the derived category. -/
noncomputable def derivedHomology (A : DGAlgCat.{u} k) (n : ℤ) :
    (DGModule.quasiIsomorphisms A).Localization ⥤ AddCommGrpCat.{u} :=
  Localization.Construction.lift (homologyFunctor A n) fun M N f hf => by
    refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨?_, ?_⟩
    · refine (injective_iff_map_eq_zero _).2 fun x => ?_
      induction x using QuotientAddGroup.induction_on with | H x
      exact fun hx => (QuotientAddGroup.eq_zero_iff _).2 ((hf n).2 x.1 x.2
        ((QuotientAddGroup.eq_zero_iff
          (⟨f.toLinearMap x.1, DGModule.map_mem_cycles f x.2⟩ : N.cycles n)).1 hx))
    · intro y
      induction y using QuotientAddGroup.induction_on with | H y
      obtain ⟨x, hx, h⟩ := (hf n).1 y.1 y.2
      exact ⟨QuotientAddGroup.mk ⟨x, hx⟩, sub_eq_zero.1 ((QuotientAddGroup.eq_zero_iff _).2 h)⟩

/-- Isomorphic objects of the derived category have the same vanishing homology. -/
theorem homologyVanishes_of_iso {M N : DGModule A}
    (e : (DGModule.quasiIsomorphisms A).Q.obj M ≅ (DGModule.quasiIsomorphisms A).Q.obj N) {n : ℤ}
    (h : M.HomologyVanishes n) : N.HomologyVanishes n := by
  let e' : M.homology n ≃+ N.homology n :=
    ((derivedHomology A n).mapIso e).addCommGroupIsoToAddEquiv
  have hM (z : M.homology n) : z = 0 := by
    induction z using QuotientAddGroup.induction_on with | H z
    exact (QuotientAddGroup.eq_zero_iff _).2 (h z.2)
  exact fun x hx => (QuotientAddGroup.eq_zero_iff (⟨x, hx⟩ : N.cycles n)).1
    (e'.symm.map_eq_zero_iff.1 (hM _))

/-- A module is zero in the derived category if and only if it is acyclic. -/
theorem isZero_Q_iff {M : DGModule A} :
    IsZero ((DGModule.quasiIsomorphisms A).Q.obj M) ↔ ∀ n, M.HomologyVanishes n := by
  obtain ⟨Z, hZ⟩ := exists_isZero_dgModule A
  have hZ' (x : Z.carrier) : x = 0 :=
    congr($((IsZero.iff_id_eq_zero Z).1 hZ).toLinearMap x)
  have hQ := isZero_localization (DGModule.quasiIsomorphisms A).Q (DGModule.quasiIsomorphisms A) hZ
  refine ⟨fun h n => homologyVanishes_of_iso (hQ.iso h) fun x _ => ?_, fun h => ?_⟩
  · rw [hZ' x]
    exact zero_mem _
  · refine hQ.of_iso (Localization.Construction.wIso (0 : M ⟶ Z) fun n => ⟨fun y _ => ?_, ?_⟩)
    · refine ⟨0, zero_mem _, ?_⟩
      rw [hZ' (_ - y)]
      exact zero_mem _
    · exact fun x hx _ => h n hx

end Homology

end ComplementaryLemmas
