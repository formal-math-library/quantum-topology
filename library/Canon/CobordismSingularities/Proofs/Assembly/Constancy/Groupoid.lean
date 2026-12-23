import Canon.CobordismSingularities.Proofs.Assembly.Constancy.Base
import Canon.CobordismSingularities.Proofs.Assembly.Constancy.Criterion
import Canon.CobordismSingularities.Proofs.Assembly.Constancy.Globular
import Canon.CobordismSingularities.Proofs.Assembly.Constancy.LabelSplit
import Canon.CobordismSingularities.Proofs.Assembly.Constancy.Labels

/-!
# The field theories of bordisms with singularities form an `∞`-groupoid

An object of the bordisms of a singularity datum has no singular points and takes finitely many
labels. So it is the union of objects with one label each, and those come from framed objects up
to paths. As the bordisms are globular and framed objects are sent to fully dualizable ones, the
symmetric monoidal functors out of the bordisms form an `∞`-groupoid.

## Main results

* `CobordismSingularities.Constancy.isEssentiallyConstant_symmMonoidalFun_bord`
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord
open CobordismProgram.Powers (pointedForm objectsAt)

noncomputable section

namespace CobordismSingularities.Constancy

variable {N k m m' : ℕ}

/-- A pointed map acts on the objects of bordisms with singularities by unions. -/
theorem map_pointedForm_bord (X : SingularityShape (N + 1) k)
    (u : Canon.SegalGamma.mk m ⟶ Canon.SegalGamma.mk m')
    (y : X.Tuple m (fun _ => 0) 0) :
    ((pointedForm X.bord).map
      ((u, 𝟙 _) : objectsAt (N + 1) m ⟶ objectsAt (N + 1) m')).app (op ⦋0⦌) y =
      SingularityShape.Tuple.gamma (HigherCat.Bridge.fromCanonGamma.map u).hom.toFun y := by
  show ((X.bord.map (HigherCat.Bridge.fromCanonGamma.map u)).app _ ≫
    (X.bord.obj _).map (𝟙 (op (HigherCat.zeroIndex (N + 1))))).app (op ⦋0⦌) y = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

/-- The value of a pointed map at an element other than the base point. -/
theorem fromCanonGamma_toFun_succ (u : Canon.SegalGamma.mk m ⟶ Canon.SegalGamma.mk m')
    (β : Fin m) :
    (HigherCat.Bridge.fromCanonGamma.map u).hom.toFun β.succ =
      (finSuccEquiv _).symm (u.toFun β) :=
  rfl

/-- **The field theories of bordisms with singularities form an `∞`-groupoid.** -/
theorem isEssentiallyConstant_symmMonoidalFun_bord (X : SingularityDatum (N + 1) k)
    (C : HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{0} (N + 1))
    (hC : HigherCat.IsSymmetricMonoidalComplete C) :
    HigherCat.IsEssentiallyConstant (HigherCat.symmMonoidalFun X.bord C) := by
  refine isEssentiallyConstant_of_framedObjects
    (isEssentiallyConstant_freeze_bord X.toShape) (fun x => X.baseInclusion x) (fun x => ?_) C hC
  let o : X.toShape.Tuple 1 (fun _ => 0) 0 := x
  have hs : ∀ (i : Fin k) β, o.1.2 i.succ β = ∅ := fun i =>
    eq_empty_of_pos o N.succ_pos rfl _ (Nat.succ_pos _)
  obtain ⟨q, hq⟩ := exists_regularTuple o hs
  obtain ⟨m, e, q', hI, hG, hU⟩ := exists_split_labels q
    (finite_tupleLabels q N.succ_pos rfl 0)
  obtain ⟨ε, hc, hpos, hε⟩ := exists_radial_bound o 0 fun i => hs i 0
  have hI' : q'.1.1 = o.1.1 := hI.trans (congrArg Prod.fst hq)
  have hG' : q.1.2 = o.1.2 0 := congrArg Prod.snd hq
  let y : X.toShape.Tuple m (fun _ => 0) 0 := ofRegular X.length_le X.isLink q' fun β =>
    ⟨ε, hI' ▸ hc, hI' ▸ hpos, fun z hz => hε z (hG' ▸ ((hG β ▸ hz :) : _ ∧ _).1)⟩
  let u : Canon.SegalGamma.mk m ⟶ Canon.SegalGamma.mk 1 := ⟨fun _ => some 0⟩
  refine ⟨m, u, y, congrArg SSet.π₀.mk (Eq.trans ?_ (map_pointedForm_bord X.toShape u y).symm),
    fun β => ?_⟩
  · refine Subtype.ext (Prod.ext hI'.symm (funext fun j => funext fun b => ?_))
    obtain rfl := Subsingleton.elim (α := Fin 1) b 0
    show o.1.2 j 0 = ⋃ γ, ⋃ (_ : _ = _), y.1.2 j γ
    have htrue : ∀ γ : Fin m,
        (HigherCat.Bridge.fromCanonGamma.map u).hom.toFun γ.succ = (0 : Fin 1).succ := fun γ =>
      (fromCanonGamma_toFun_succ u γ).trans (finSuccEquiv_symm_some 0)
    refine Eq.trans ?_ (Set.iUnion_congr fun γ => (iSup_pos (htrue γ)).symm)
    induction j using Fin.cases with
    | zero => exact (congrFun hG' 0).symm.trans hU.symm
    | succ i => exact (hs i 0).trans (Set.iUnion_empty).symm
  · let w : X.toShape.Tuple 1 (fun _ => 0) 0 :=
      y.gamma (HigherCat.Bridge.fromCanonGamma.map (Canon.SegalGamma.proj m β)).hom.toFun
    have hw : ∀ j, w.1.2 j 0 = y.1.2 j β := fun j => by
      have hβ : ∀ γ : Fin m, (HigherCat.Bridge.fromCanonGamma.map
          (Canon.SegalGamma.proj m β)).hom.toFun γ.succ = (0 : Fin 1).succ ↔ γ = β := fun γ => by
        rw [fromCanonGamma_toFun_succ]
        show (finSuccEquiv 1).symm (if γ = β then some 0 else none) = _ ↔ _
        split_ifs with h <;> simp [h]
      show (⋃ γ, ⋃ (_ : _ = _), y.1.2 j γ) = _
      refine Set.ext fun z => ⟨fun h => ?_, fun h =>
        Set.mem_iUnion.2 ⟨β, Set.mem_iUnion.2 ⟨(hβ β).2 rfl, h⟩⟩⟩
      obtain ⟨γ, hγ⟩ := Set.mem_iUnion.1 h
      obtain ⟨hγ', hz⟩ := Set.mem_iUnion.1 hγ
      exact (hβ γ).1 hγ' ▸ hz
    obtain ⟨q₀, hq₀⟩ := exists_π₀_mk_eq_baseInclusion X w
      (fun i b => by obtain rfl := Subsingleton.elim b 0; exact hw _)
      (e β).ofTopology (fun z hz => by
        have hz' : z ∈ q'.1.2 β := (hw 0 ▸ hz : z ∈ y.1.2 0 β)
        exact ((hG β ▸ hz' :) : _ ∧ _).2)
    exact ⟨_, q₀, (congrArg SSet.π₀.mk (map_pointedForm_bord X.toShape _ y)).trans hq₀⟩

end CobordismSingularities.Constancy
