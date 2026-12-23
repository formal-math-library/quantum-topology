import Canon.Lemmas.InfinityCat.Transport.UliftPresentable
import Canon.Lemmas.SSet.UliftWeakEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.Cone

/-!
# Totals over a cone in a larger universe

The cone on a lifted simplicial set is the lift of the cone, compatibly with the maps out of it
given by corresponding cylinders.  Lifting preserves pullbacks and weak equivalences, so the
restriction of a map over the values of a cocone to the values of its diagram is a weak
equivalence exactly when it is one after lifting.

## Main results

* `SSet.cone.uliftIso`
* `InfinityCat.isWeakEquivalence_pullback_map_base_ulift_iff`
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet

namespace SSet.cone

variable {K : SSet.{u}} {K' : SSet.{max u v}}

/-- The cone on a simplicial set isomorphic to a lift is the lift of the cone. -/
def uliftIso (e : uliftFunctor.{v}.obj K ≅ K') :
    uliftFunctor.{v}.obj (cone K) ≅ cone K' :=
  NatIso.ofComponents
    (fun m ↦ Equiv.toIso
      { toFun x := ⟨(Ulift.simplexIso.{v} ⦋1⦌).hom.app m ⟨x.down.height⟩,
          fun h ↦ e.hom.app m ⟨x.down.below h⟩⟩
        invFun y := ⟨⟨((Ulift.simplexIso.{v} ⦋1⦌).inv.app m y.height).down,
          fun h ↦ (e.inv.app m (y.below h)).down⟩⟩
        left_inv x := ULift.ext _ _ (ConeSimplex.eq_of rfl fun hx hy ↦
          congrArg ULift.down (Iso.hom_inv_id_app_apply e m ⟨x.down.below hy⟩))
        right_inv y := ConeSimplex.eq_of rfl fun hx hy ↦
          Iso.inv_hom_id_app_apply e m (y.below hy) })
    fun f ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
      refine ConeSimplex.eq_of ?_ fun _ _ ↦ ?_
      · rfl
      · exact NatTrans.naturality_apply e.hom f ⟨x.down.below _⟩

/-- The base of the lifted cone is the lifted base. -/
theorem base_uliftIso_hom (e : uliftFunctor.{v}.obj K ≅ K') :
    uliftFunctor.{v}.map (base K) ≫ (uliftIso e).hom = e.hom ≫ base K' :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ by
    refine ConeSimplex.eq_of ?_ fun _ _ ↦ ?_
    · exact stdSimplex.ext _ _ fun _ ↦ rfl
    · rfl

/-- Corresponding cylinders give corresponding maps out of the cones. -/
theorem uliftIso_hom_desc (e : uliftFunctor.{v}.obj K ≅ K') {X : SSet.{u}} {k : K ⊗ Δ[1] ⟶ X}
    {z : X _⦋0⦌} (hk : ι₁ ≫ k = const z) {k' : K' ⊗ Δ[1] ⟶ uliftFunctor.{v}.obj X}
    (hk' : ι₁ ≫ k' = const (ULift.up z))
    (hh : InfinityCat.uliftCylinder.{v} k = e.hom ▷ Δ[1] ≫ k') :
    (uliftIso e).hom ≫ desc k' (ULift.up z) hk' = uliftFunctor.{v}.map (desc k z hk) := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨x⟩ ↦ ?_
  change (if h : stdSimplex.asOrderHom x.height 0 = 0 then
      k'.app m (e.hom.app m (ULift.up (x.below h)),
        (Ulift.simplexIso.{v} ⦋1⦌).hom.app m (ULift.up x.height))
      else (uliftFunctor.{v}.obj X).map (SimplexCategory.const m.unop ⦋0⦌ 0).op (ULift.up z)) =
    (ULift.up (if h : stdSimplex.asOrderHom x.height 0 = 0 then k.app m (x.below h, x.height)
      else X.map (SimplexCategory.const m.unop ⦋0⦌ 0).op z) : ULift.{v} (X.obj m))
  by_cases h : stdSimplex.asOrderHom x.height 0 = 0
  · rw [dif_pos h, dif_pos h]
    have := ConcreteCategory.congr_hom (NatTrans.congr_app hh m)
      ((ULift.up (x.below h), (Ulift.simplexIso.{v} ⦋1⦌).hom.app m (ULift.up x.height)) :
        (uliftFunctor.{v}.obj K ⊗ Δ[1] : SSet.{max u v}).obj m)
    exact this.symm
  · rw [dif_neg h, dif_neg h]
    rfl

end SSet.cone

namespace InfinityCat

/-- A map of pullbacks is a weak equivalence exactly when it is one after lifting to a larger
universe. -/
theorem isWeakEquivalence_pullback_map_ulift_iff {K C E P : SSet.{u}} {K' C' : SSet.{max u v}}
    (e : SSet.uliftFunctor.{v}.obj K ≅ K') (φ : SSet.uliftFunctor.{v}.obj C ≅ C') (p : E ⟶ P)
    (b : K ⟶ C) (t : C ⟶ P) {b' : K' ⟶ C'} {t' : C' ⟶ SSet.uliftFunctor.{v}.obj P}
    (hb : SSet.uliftFunctor.{v}.map b ≫ φ.hom = e.hom ≫ b')
    (ht : φ.hom ≫ t' = SSet.uliftFunctor.{v}.map t) :
    HigherCat.IsWeakEquivalence (pullback.map (SSet.uliftFunctor.{v}.map p) (b' ≫ t')
        (SSet.uliftFunctor.{v}.map p) t' (𝟙 _) b' (𝟙 _) (by simp) (by simp)) ↔
      HigherCat.IsWeakEquivalence (pullback.map p (b ≫ t) p t (𝟙 _) b (𝟙 _) (by simp)
        (by simp)) := by
  let U := SSet.uliftFunctor.{v, u}
  have hbt : e.hom ≫ b' ≫ t' = U.map (b ≫ t) := by
    rw [← reassoc_of% hb, ht, Functor.map_comp]
  have hc : IsPullback (U.map (pullback.fst p t)) (U.map (pullback.snd p t) ≫ φ.hom) (U.map p) t' :=
    ((IsPullback.of_hasPullback p t).map U).of_iso (Iso.refl _) (Iso.refl _) φ (Iso.refl _)
      (by simp) (by simp) (by simp) ((Category.comp_id _).trans ht.symm)
  have hbase : IsPullback (U.map (pullback.fst p (b ≫ t)))
      (U.map (pullback.snd p (b ≫ t)) ≫ e.hom) (U.map p) (b' ≫ t') :=
    ((IsPullback.of_hasPullback p (b ≫ t)).map U).of_iso (Iso.refl _) (Iso.refl _) e
      (Iso.refl _) (by simp) (by simp) (by simp) ((Category.comp_id _).trans hbt.symm)
  let m := pullback.map p (b ≫ t) p t (𝟙 _) b (𝟙 _) (by simp) (by simp)
  let m' := pullback.map (U.map p) (b' ≫ t') (U.map p) t' (𝟙 _) b' (𝟙 _) (by simp) (by simp)
  have hm₁ : m ≫ pullback.fst p t = pullback.fst p (b ≫ t) :=
    (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  have hm₂ : m ≫ pullback.snd p t = pullback.snd p (b ≫ t) ≫ b := pullback.lift_snd _ _ _
  have hfac : hbase.isoPullback.hom ≫ m' = U.map m ≫ hc.isoPullback.hom := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, show m' ≫ pullback.fst _ _ = pullback.fst _ _ ≫ 𝟙 _ from
        pullback.lift_fst _ _ _, Category.comp_id, hbase.isoPullback_hom_fst, Category.assoc,
        hc.isoPullback_hom_fst, ← Functor.map_comp, hm₁]
    · rw [Category.assoc, show m' ≫ pullback.snd _ _ = pullback.snd _ _ ≫ b' from
        pullback.lift_snd _ _ _, reassoc_of% hbase.isoPullback_hom_snd, Category.assoc,
        hc.isoPullback_hom_snd, ← Category.assoc (U.map m), ← Functor.map_comp, hm₂,
        Functor.map_comp, Category.assoc, hb]
  have hU : HigherCat.IsWeakEquivalence (U.map m) ↔ HigherCat.IsWeakEquivalence m :=
    (Ulift.isWeakEquivalence_iff_higherCat _).symm.trans
      ((Ulift.isWeakEquivalence_map_iff.{v} m).trans (Ulift.isWeakEquivalence_iff_higherCat m))
  have hi := HigherCat.isWeakEquivalence_of_isIso hbase.isoPullback.hom
  have hi' := HigherCat.isWeakEquivalence_of_isIso hc.isoPullback.hom
  refine Iff.trans ?_ hU
  constructor
  · intro h
    exact hi'.of_comp_right (hfac ▸ hi.comp h)
  · intro h
    exact hi.of_comp_left (hfac.symm ▸ h.comp hi')

/-- The restriction to the diagram of the total over a cocone is a weak equivalence exactly when
it is one after lifting to a larger universe. -/
theorem isWeakEquivalence_pullback_map_base_ulift_iff {K E P : SSet.{u}} {K' : SSet.{max u v}}
    (e : SSet.uliftFunctor.{v}.obj K ≅ K') (p : E ⟶ P) {k : K ⊗ Δ[1] ⟶ P} {z : P _⦋0⦌}
    (hk : ι₁ ≫ k = SSet.const z) {k' : K' ⊗ Δ[1] ⟶ SSet.uliftFunctor.{v}.obj P}
    (hk' : ι₁ ≫ k' = SSet.const (ULift.up z))
    (hh : uliftCylinder.{v} k = e.hom ▷ Δ[1] ≫ k') :
    HigherCat.IsWeakEquivalence (pullback.map (SSet.uliftFunctor.{v}.map p)
        (cone.base K' ≫ cone.desc k' (ULift.up z) hk') (SSet.uliftFunctor.{v}.map p)
        (cone.desc k' (ULift.up z) hk') (𝟙 _) (cone.base K') (𝟙 _) (by simp) (by simp)) ↔
      HigherCat.IsWeakEquivalence (pullback.map p (cone.base K ≫ cone.desc k z hk) p
        (cone.desc k z hk) (𝟙 _) (cone.base K) (𝟙 _) (by simp) (by simp)) :=
  isWeakEquivalence_pullback_map_ulift_iff e (cone.uliftIso e) p (cone.base K)
    (cone.desc k z hk) (cone.base_uliftIso_hom e) (cone.uliftIso_hom_desc e hk hk' hh)

end InfinityCat
