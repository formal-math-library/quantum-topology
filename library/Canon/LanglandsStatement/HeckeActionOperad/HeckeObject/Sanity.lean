import Canon.LanglandsStatement.HeckeActionOperad.HeckeObject
import Canon.LanglandsStatement.HeckeActionOperad.ModuleObject
import Canon.Lemmas.LanglandsStatement.HeckeStackChains

/-!
# Tests for one Hecke colour beside the module

In an operation to bundles with points the colour acts, its labels being sent to points, or is
forgotten. Counting these operations tells how many colours, clusters and labels there are, and that
the module has no points at first.

When the colour acts, the chains of modifications are the Hecke stack at `n + 1` points of the
curve, with further points at the other labels; when it is forgotten, they are bundles with points.
-/

namespace LanglandsStatement.HeckeActionOperad.HeckeObject.Sanity

universe u w

open CategoryTheory InfinityCat

/-- The colour acts by a map of its labels or is forgotten. -/
def acting {n k : ℕ} (x : Option (Fin (n + 1) → Fin k)) : heckeObject.{w} n ⟶ moduleObject k where
  points :=
    { index := fun _ => none
      label := fun _ _ h => nomatch h
      reflects := fun _ _ h => nomatch h
      isHecke_eq_false := fun _ _ h => nomatch h
      exists_eq_label := fun b => Fin.elim0 b
      before := fun b => Fin.elim0 b
      before_congr := fun b => Fin.elim0 b
      meets_of_before := fun b => Fin.elim0 b
      acyclic := fun _ h =>
        (Relation.TransGen.head'_iff.1 h).elim fun _ hs => Fin.elim0 hs.1.choose
      before_trans := fun b => Fin.elim0 b
      before_total := fun b => Fin.elim0 b }
  scalars := fun i => Fin.elim0 i
  act _ := x
  index_of_act _ _ := rfl
  cluster_of_act _ _ _ _ := trivial
  label := Fin.elim0
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total a a' _ _ h := absurd (Subsingleton.elim (α := Fin 1) a a') h

/-- An operation to bundles with points is determined by the action of the colour: there is no other
colour, and the module that it acts on has no points. -/
theorem hom_ext {n k : ℕ} {f g : heckeObject.{w} n ⟶ moduleObject k}
    (h : f.act (0 : Fin 1) = g.act (0 : Fin 1)) : f = g := by
  refine Hom.ext_of (FactorisationOperad.Hom.ext_of (funext fun a => ?_) (fun _ b => b.elim0)
    fun b => b.elim0) (funext fun i => i.elim0) (fun (a : Fin 1) => ?_) (funext fun i => i.elim0)
    fun (a : Fin 1) (a' : Fin 1) => ?_
  · exact (Option.eq_none_iff_forall_ne_some.2 fun b => b.elim0).trans
      (Option.eq_none_iff_forall_ne_some.2 fun b => b.elim0).symm
  · rwa [Subsingleton.elim a 0]
  · obtain rfl := Subsingleton.elim a a'
    exact iff_of_false (f.before_irrefl a) (g.before_irrefl a)

/-- The colour acts by one of the maps of its `n + 1` labels to the points, or it is forgotten. -/
theorem card_hom (n k : ℕ) :
    Nat.card (heckeObject.{w} n ⟶ moduleObject k) = k ^ (n + 1) + 1 := by
  have h : Function.Bijective (acting.{w} (n := n) (k := k)) :=
    ⟨fun _ _ h => congrArg (fun f : heckeObject.{w} n ⟶ moduleObject k => f.act (0 : Fin 1)) h,
      fun f => ⟨f.act (0 : Fin 1), hom_ext rfl⟩⟩
  simp [← Nat.card_eq_of_bijective _ h]

/-- The colour can act, and it modifies the bundle. -/
theorem exists_isActingHecke (n k : ℕ) :
    ∃ f : heckeObject.{w} n ⟶ moduleObject (k + 1), IsActingHecke f.act (0 : Fin 1) :=
  ⟨acting (some fun _ => 0), rfl, rfl⟩

/-- Colours with different numbers of labels differ. -/
theorem nonempty_iso_iff {n m : ℕ} : Nonempty (heckeObject.{w} n ≅ heckeObject m) ↔ n = m := by
  refine ⟨fun ⟨e⟩ => ?_, fun h => h ▸ ⟨Iso.refl _⟩⟩
  have h := Nat.card_congr (e.homCongr (Iso.refl (moduleObject 2)))
  rw [card_hom, card_hom] at h
  exact Nat.succ_injective (Nat.pow_right_injective le_rfl (Nat.succ_injective h))

section Chains

open AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsTheory.Hecke LanglandsSpectral
  SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre HeckeStackChains
open DerivedGeometry.ClassicalPrestack (fiberProductFst fiberProductSnd)

/-- **The chains by which the colour acts are the Hecke stack** at `n + 1` points of the curve, with
further points at the other labels of the module: the bundle at the start is the one before the
modification and the bundle at the end is the modified one. -/
theorem chains_of_act {k : Type u} [Field k] [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k)))
    [IsSmoothProjectiveCurve X.hom] (H : Type u) [CommRing H] [HopfAlgebra k H] {n p : ℕ}
    (f : heckeObject n ⟶ moduleObject p) {x : Fin (n + 1) → Fin p} (hf : f.act (0 : Fin 1) = some x)
    {ι : Type u} {y : ι → Fin p}
    (hx : Function.Bijective (Sum.elim y fun i : ULift.{u} (Fin (n + 1)) => x i.down)) :
    ∃ F : (curveFibre X (hopfGroup k H) ⟨heckeObject n, moduleObject p, f⟩).toBasedCategory ⥤ᵇ
        ((heckeStack X (hopfGroup k H) (ULift.{u} (Fin (n + 1)))).prod
          (pointsStack X ι)).toBasedCategory,
      F.toFunctor.IsEquivalence ∧
        F.comp ((fiberProductFst _ _).comp (heckeSource X (hopfGroup k H) _)) =
          cutFunctor (GlobalCut.start _) ∧
        F.comp ((fiberProductFst _ _).comp (heckeModified X (hopfGroup k H) _)) =
          cutFunctor (finish _) := by
  have h : IsStep (ρ := ⟨heckeObject n, moduleObject p, f⟩)
      fun i : ULift.{u} (Fin (n + 1)) => x i.down :=
    ⟨(0 : Fin 1), Set.eq_singleton_iff_unique_mem.2 ⟨⟨Option.isSome_iff_exists.2 ⟨x, hf⟩, rfl⟩,
      fun (a : Fin 1) _ => Subsingleton.elim a 0⟩, reaches_iff hf⟩
  obtain ⟨F, hF, h₁, h₂, -⟩ := exists_isEquivalence_prod (X := X) (H := H) h hx
  exact ⟨F, hF, h₁, h₂⟩

section Modifications

variable {k : Type u} [Field k] [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k)))
  [IsSmoothProjectiveCurve X.hom] (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- The Hecke stack at `n + 1` points of the curve, with further points. -/
noncomputable abbrev modifications (n : ℕ) (ι : Type u) :=
  ((heckeStack X (hopfGroup k H) (ULift.{u} (Fin (n + 1)))).prod (pointsStack X ι)).toBasedCategory

/-- The bundle before the modification. -/
noncomputable abbrev bundleBefore (n : ℕ) (ι : Type u) :
    modifications X H n ι ⥤ᵇ (bunStack X (hopfGroup k H)).toBasedCategory :=
  (fiberProductFst _ _).comp (heckeSource X (hopfGroup k H) _)

/-- The modified bundle. -/
noncomputable abbrev bundleAfter (n : ℕ) (ι : Type u) :
    modifications X H n ι ⥤ᵇ (bunStack X (hopfGroup k H)).toBasedCategory :=
  (fiberProductFst _ _).comp (heckeModified X (hopfGroup k H) _)

/-- So such a chain is a modification with further points, between its bundles at the start and at
the end. -/
theorem chains_of_act_modifications {n p : ℕ} (f : heckeObject n ⟶ moduleObject p)
    {x : Fin (n + 1) → Fin p} (hf : f.act (0 : Fin 1) = some x) {ι : Type u} {y : ι → Fin p}
    (hx : Function.Bijective (Sum.elim y fun i : ULift.{u} (Fin (n + 1)) => x i.down)) :
    ∃ F : (curveFibre X (hopfGroup k H) ⟨heckeObject n, moduleObject p, f⟩).toBasedCategory ⥤ᵇ
        modifications X H n ι,
      F.toFunctor.IsEquivalence ∧
        F.comp (bundleBefore X H n ι) = cutFunctor (GlobalCut.start _) ∧
        F.comp (bundleAfter X H n ι) = cutFunctor (finish _) :=
  chains_of_act X H f hf hx

end Modifications

/-- **The chains by which the colour is forgotten are bundles with points of the curve.** -/
theorem chains_of_forget {k : Type u} [CommRing k] (X G : Over (Spec (CommRingCat.of k)))
    [IsProper X.hom] [GrpObj G] {n p : ℕ} (f : heckeObject n ⟶ moduleObject p)
    (hf : f.act (0 : Fin 1) = none) :
    ∃ F : (curveFibre X G ⟨heckeObject n, moduleObject p, f⟩).toBasedCategory ⥤ᵇ
        ((bunStack X G).prod (pointsStack X (ULift.{u} (Fin p)))).toBasedCategory,
      F.toFunctor.IsEquivalence ∧
        F.comp (fiberProductFst _ _) = cutFunctor (GlobalCut.start _) ∧
        F.comp (fiberProductSnd _ _) = tupleFunctor X G _ :=
  exists_isEquivalence_bundles (Set.eq_empty_of_forall_notMem fun (a : Fin 1) h =>
    Option.not_isSome_iff_eq_none.2 hf (Subsingleton.elim a 0 ▸ h.1))

end Chains

end LanglandsStatement.HeckeActionOperad.HeckeObject.Sanity
