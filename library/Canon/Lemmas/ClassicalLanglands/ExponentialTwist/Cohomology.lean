import Canon.Lemmas.CategoryTheory.Triangulated.UnitDegrees
import Canon.Lemmas.ClassicalLanglands.ExponentialTwist.HorizontalSections
import Canon.Lemmas.ClassicalLanglands.ExponentialTwist.Twists
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.HolonomicDegrees
import Canon.Lemmas.LanglandsSatake.Fibre.CutInputs
import Canon.Lemmas.LanglandsSatake.HolonomicOperations
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.ProductLifts
import Canon.Lemmas.SatakeTheory.IndProper.PoincareSymmetry.Geometry

/-!
# Cohomology of complexes twisted by exponentials

The exponential of a function that is not constant has no horizontal section, so the cohomology of a
constant complex twisted by it begins one degree later.  If translations leave a complex unchanged
and move the function by one that is not constant, then the cohomology of the twisted complex begins
one degree later than it does, that is, it vanishes.

## Main results

* `SatakeTheory.isGE_push_twist_pull_point`: constant complexes.
* `SatakeTheory.isZero_push_twist_of_translation`: complexes with translations.
-/

universe w u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Pretriangulated DerivedGeometry DerivedCategory
open ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsSatake

namespace SatakeTheory

variable {k : Type u} [Field k]

attribute [local instance] sectionsAlgebra in
/-- The constants come from the point. -/
theorem notMem_range_algebraMap {Y : SmoothVariety k} {F : Γ(Y.obj.left, ⊤)}
    (hF : F ∉ Set.range (pullFunction (toPoint Y))) :
    F ∉ Set.range (algebraMap k Γ(Y.obj.left, ⊤)) := by
  rintro ⟨c, rfl⟩
  refine hF ⟨(Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c, ?_⟩
  exact congrArg (fun f => f.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c))
    (Scheme.Hom.appLE_eq_app Y.obj.hom (U := ⊤)).symm

variable [CharZero k] [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (E : ExponentialTwists P)

instance (X : SmoothVariety k) (F : Γ(X.obj.left, ⊤)) : (E.twist X F).CommShift ℤ :=
  E.commShift X F

instance (X : SmoothVariety k) (F : Γ(X.obj.left, ⊤)) : (E.twist X F).IsEquivalence := by
  have h := E.constant X 0
  rw [show pullFunction (toPoint X) 0 = 0 from map_zero _] at h
  exact (CategoryTheory.Equivalence.mk (E.twist X F) (E.twist X (-F))
    ((E.add X F (-F)).some ≪≫ eqToIso (by rw [add_neg_cancel]) ≪≫ h.some).symm
    ((E.add X (-F) F).some ≪≫ eqToIso (by rw [neg_add_cancel]) ≪≫ h.some)).isEquivalence_functor

variable [IsAlgClosed k]

include E

/-- The functions have no maps of non-positive degree to their twist. -/
theorem eq_zero_of_hom_twist {Y : SmoothVariety k} [IrreducibleSpace Y.obj.left]
    {F : Γ(Y.obj.left, ⊤)} (hF : F ∉ Set.range (pullFunction (toPoint Y))) {O : Hol.{w} Y}
    (e : O.obj ≅ (singleFunctor _ 0).obj (structureModule Y.obj)) {m : ℤ} (hm : 0 ≤ m)
    (f : O⟦m⟧ ⟶ (E.twist Y F).obj O) : f = 0 := by
  obtain ⟨e'⟩ := E.functions F O ⟨e⟩
  let t := (holonomicComplexes Y.obj).tStructure TStructure.t
  have h1 : t.IsLE O 0 := by
    rw [ObjectProperty.tStructure_isLE_iff]
    exact TStructure.t.isLE_of_iso e.symm 0
  have h2 : t.IsGE ((E.twist Y F).obj O) 0 := by
    rw [ObjectProperty.tStructure_isGE_iff]
    exact TStructure.t.isGE_of_iso e'.symm 0
  obtain rfl | hm := hm.eq_or_lt
  · have h3 (g : O ⟶ (E.twist Y F).obj O) : g = 0 := by
      obtain ⟨φ, hφ⟩ := (singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf Y.obj))
        0).map_surjective (e.inv ≫ g.hom ≫ e'.hom)
      have h4 : e.inv ≫ g.hom ≫ e'.hom = 0 := by
        rw [← hφ, eq_zero_of_hom_exponentialModule (notMem_range_algebraMap hF) φ, Functor.map_zero]
      refine ObjectProperty.hom_ext _ ?_
      rwa [Iso.inv_comp_eq, comp_zero, ← Iso.eq_comp_inv, zero_comp] at h4
    rw [← cancel_epi ((shiftFunctorZero (Hol.{w} Y) ℤ).inv.app O), comp_zero]
    exact h3 _
  · have h3 := t.isLE_shift O 0 m (-m)
    exact t.zero_of_isLE_of_isGE f (-m) 0 (by omega) h3 h2

/-- **The cohomology of a constant complex twisted by the exponential** of a function that is not
constant begins one degree later. -/
theorem isGE_push_twist_pull_point {Y : SmoothVariety k} [IrreducibleSpace Y.obj.left]
    {d : ℕ} [SmoothOfRelativeDimension d Y.obj.hom] {F : Γ(Y.obj.left, ⊤)}
    (hF : F ∉ Set.range (pullFunction (toPoint Y))) {C : Hol.{w} (point (k := k))} {b : ℤ}
    (hC : C.obj.IsGE b) :
    ((P.holPush (toPoint Y)).obj ((E.twist Y F).obj
      ((P.holPull (toPoint Y)).obj C))).obj.IsGE (b - 2 * d + 1) := by
  obtain ⟨I⟩ := nonempty_holonomicInputs P
  let p := toPoint Y
  obtain ⟨a1⟩ := nonempty_shift_pull_toPoint_adjunction_push I Y d
  have := Y.property.2.2
  have := smoothOfRelativeDimension_toPoint Y d
  have : Smooth p.hom.left := SmoothOfRelativeDimension.smooth d _
  obtain ⟨e⟩ := nonempty_shriekPullback_structureModule_iso p.hom d
  let O : Hol.{w} Y := ⟨_, holonomicComplexes_single _ isHolonomicDModule_structureModule⟩
  let U : Hol.{w} (point (k := k)) := holUnit
  have i : (I.operations.pull p).obj U ≅ O⟦(d : ℤ)⟧ :=
    (holonomicComplexes Y.obj).ι.preimageIso
      (e ≪≫ (((holonomicComplexes Y.obj).ι.commShiftIso (d : ℤ)).app O).symm)
  let t := (holonomicComplexes (point (k := k)).obj).tStructure TStructure.t
  let G : Hol.{w} (point (k := k)) ⥤ Hol.{w} (point (k := k)) :=
    P.holPull p ⋙ E.twist Y F ⋙ P.holPush p
  have ha (j : ℤ) (hj : -(-(2 * d : ℤ) + 1) < j) (f : U⟦j⟧ ⟶ G.obj U) : f = 0 :=
    eq_zero_of_shift_adjunction a1 i (eq_zero_of_hom_twist E hF (Iso.refl _) (by omega)) f
  have h := t.isGE_obj_of_forall_eq_zero (G := G) isGE_holUnit isLE_holUnit
    (fun Q _ _ hQ N => prop_holUnit_generates Q hQ N) (fun V => eq_zero_of_forall_holUnit)
    ((a1.comp (E.twist Y F).asEquivalence.symm.toAdjunction).comp (I.operations.bangAdj p)) ha
    ((ObjectProperty.tStructure_isGE_iff _ _ C b).2 hC)
  rw [ObjectProperty.tStructure_isGE_iff] at h
  rw [show b - 2 * d + 1 = -(2 * d : ℤ) + 1 + b by ring]
  exact h

/-- **If translations leave a complex unchanged** and move a function by one that is not constant,
the complex twisted by the exponential of the function has no cohomology. -/
theorem isZero_push_twist_of_translation {S L Z : SmoothVariety k} [IrreducibleSpace L.obj.left]
    {q : Z ⟶ L} {r a : Z ⟶ S}
    (hr : IsPullback (toSchemeHom r) (toSchemeHom q) (toSchemeHom (toPoint S))
      (toSchemeHom (toPoint L)))
    (ha : IsPullback (toSchemeHom a) (toSchemeHom q) (toSchemeHom (toPoint S))
      (toSchemeHom (toPoint L)))
    {K : Hol.{w} S} (e : (P.holPull a).obj K ≅ (P.holPull r).obj K) {F : Γ(S.obj.left, ⊤)}
    {z : Γ(L.obj.left, ⊤)} (hz : z ∉ Set.range (pullFunction (toPoint L)))
    (hF : pullFunction a F = pullFunction r F + pullFunction q z) :
    IsZero ((P.holPush (toPoint S)).obj ((E.twist S F).obj K)) := by
  obtain ⟨I⟩ := nonempty_holonomicInputs P
  obtain ⟨d, hd⟩ := exists_smoothOfRelativeDimension_hom L.obj
  let C := (P.holPush (toPoint S)).obj ((E.twist S F).obj K)
  -- the pull-back of the cohomology is its own twist
  obtain ⟨i⟩ : Nonempty ((P.holPull (toPoint L)).obj C ≅
      (E.twist L z).obj ((P.holPull (toPoint L)).obj C)) := by
    obtain ⟨u⟩ := I.operations.baseChange a q (toPoint S) (toPoint L) ha
    obtain ⟨v⟩ := I.operations.baseChange r q (toPoint S) (toPoint L) hr
    obtain ⟨ta⟩ := E.pull a F
    obtain ⟨tr⟩ := E.pull r F
    obtain ⟨ts⟩ := E.add Z (pullFunction r F) (pullFunction q z)
    obtain ⟨tq⟩ := E.push q z
    exact ⟨u.app _ ≪≫ (P.holPush q).mapIso (ta.app K ≪≫ (E.twist Z _).mapIso e ≪≫
      (eqToIso (congrArg (E.twist Z) hF) ≪≫ ts.symm).app _) ≪≫ tq.app _ ≪≫
      (E.twist L z).mapIso ((P.holPush q).mapIso (tr.symm.app K) ≪≫ v.symm.app _)⟩
  have : (P.holPull (toPoint L)).Faithful := by
    obtain ⟨x, -⟩ := exists_point_mem (⊤ : L.obj.left.Opens) Set.univ_nonempty
    obtain ⟨j⟩ := I.operations.nonempty_pullComp_eq x (toPoint L) (h := 𝟙 _) (hom_ext_point _ _)
    obtain ⟨i⟩ := I.operations.pull_id (point (k := k))
    have : (P.holPull (toPoint L) ⋙ P.holPull x).Faithful := Functor.Faithful.of_iso (j ≪≫ i).symm
    exact Functor.Faithful.of_comp _ (P.holPull x)
  obtain ⟨adj⟩ := nonempty_shift_pull_toPoint_adjunction_push I L d
  let t := (holonomicComplexes (point (k := k)).obj).tStructure TStructure.t
  have key (b : ℤ) (hb : t.IsGE C b) : t.IsGE C (b + 1) := by
    have h := (ObjectProperty.tStructure_isGE_iff _ _ _ _).2 (isGE_push_twist_pull_point E hz
      (d := d) ((ObjectProperty.tStructure_isGE_iff _ _ C b).1 hb))
    refine t.isGE_of_isGE_obj_obj isGE_holUnit isLE_holUnit
      (fun Q _ _ hQ N => prop_holUnit_generates Q hQ N) (fun V => eq_zero_of_forall_holUnit)
      (p := P.holPull (toPoint L)) (q := P.holPush (toPoint L)) adj ?_
    rw [show b + 1 + -(2 * d : ℤ) = b - 2 * d + 1 by ring]
    exact t.isGE_of_iso ((P.holPush (toPoint L)).mapIso i.symm) _
  obtain ⟨⟨⟨b, hb⟩, c, hc⟩, -⟩ := C.property
  have hb' : t.IsGE C b := (ObjectProperty.tStructure_isGE_iff _ _ C b).2 hb
  have hc' : t.IsLE C c := (ObjectProperty.tStructure_isLE_iff _ _ C c).2 hc
  have h (n : ℕ) : t.IsGE C (b + n) := by
    induction n with
    | zero => simpa using hb'
    | succ n hn => exact_mod_cast (add_assoc b n 1 ▸ key _ hn)
  have h1 := h (c - b + 1).toNat
  have h2 := Int.self_le_toNat (c - b + 1)
  exact t.isZero C c (b + (c - b + 1).toNat) (by omega)

end SatakeTheory
