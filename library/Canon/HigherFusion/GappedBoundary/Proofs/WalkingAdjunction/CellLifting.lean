import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PairingCore
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.RankNat
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.RelativeCellComplex
import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting

/-!
# Lifting along a regular pairing

A subcomplex with a regular pairing has the simplicial set as a relative cell complex of horns, so
a square on it with a given bottom lifts as soon as the squares on the horns over that bottom do.

## Main results

* `HigherFusion.exists_lift_of_pairing`
-/

open CategoryTheory HomotopicalAlgebra Simplicial Opposite Limits

namespace HigherFusion

universe u

variable {X E B : SSet.{u}} {A : X.Subcomplex}

/-- A square on a subcomplex with a rank function lifts when those on the cells do. -/
theorem exists_lift_of_cells {P : A.Pairing} [P.IsProper] (f : P.RankFunction ℕ) (p : E ⟶ B)
    (u : (A : SSet.{u}) ⟶ E) (v : X ⟶ B) (w : u ≫ p = A.ι ≫ v)
    (h : ∀ j (c : f.Cell j) (a : (c.horn : SSet.{u}) ⟶ E),
      a ≫ p = c.horn.ι ≫ c.map ≫ v → ∃ l, c.horn.ι ≫ l = a ∧ l ≫ p = c.map ≫ v) :
    ∃ l : X ⟶ E, A.ι ≫ l = u ∧ l ≫ p = v := by
  have step : ∀ (j : ℕ) (a : (f.filtration j : SSet.{u}) ⟶ E),
      a ≫ p = (f.filtration j).ι ≫ v →
      ∃ b : (f.filtration (Order.succ j) : SSet.{u}) ⟶ E,
        SSet.Subcomplex.homOfLE (f.filtration_monotone (Order.le_succ j)) ≫ b = a ∧
          b ≫ p = (f.filtration (Order.succ j)).ι ≫ v := fun j a ha ↦ by
    have key : ∀ k : f.Cell j, ∃ l, k.horn.ι ≫ l = k.mapHorn ≫ a ∧ l ≫ p = k.map ≫ v := fun k ↦ by
      refine h j k _ ((Category.assoc _ _ _).trans ((congrArg (k.mapHorn ≫ ·) ha).trans
        ((Category.assoc _ _ _).symm.trans ?_)))
      exact (congrArg (· ≫ v) k.mapHorn_ι).trans (Category.assoc _ _ _)
    choose l hl hl' using key
    have e : f.t j ≫ a = f.m j ≫ Sigma.desc l := Sigma.hom_ext _ _ fun k ↦
      ((k.ι_t_assoc a).trans (hl k).symm).trans
        ((congrArg (k.horn.ι ≫ ·) (Sigma.ι_desc l k)).symm.trans (k.ι_m_assoc f _).symm)
    refine ⟨(f.isPushout j).desc a (Sigma.desc l) e, (f.isPushout j).inl_desc _ _ _, ?_⟩
    refine (f.isPushout j).hom_ext ?_ (Sigma.hom_ext _ _ fun k ↦ ?_)
    · exact (((f.isPushout j).inl_desc_assoc _ _ _ p).trans ha).trans
        ((congrArg (· ≫ v) (SSet.Subcomplex.homOfLE_ι _)).symm.trans (Category.assoc _ _ _))
    · refine (((congrArg (Sigma.ι _ k ≫ ·) ((f.isPushout j).inr_desc_assoc _ _ _ p)).trans
        (Sigma.ι_desc_assoc l k p)).trans (hl' k)).trans ?_
      exact ((congrArg (· ≫ v) k.mapToSucc_ι).symm.trans (Category.assoc _ _ _)).trans
        (k.ι_b_assoc _).symm
  let c := f.relativeCellComplex
  have hbot := HasLiftingProperty.transfiniteComposition.hasLiftingPropertyFixedBot_ι_app_bot
    (p := p) (g := v) c.isColimit fun j _ a sq ↦ by
      obtain ⟨b, hb, hb'⟩ := step j a (sq.w.trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ v) (SSet.Subcomplex.homOfLE_ι
          (f.filtration_monotone (Order.le_succ j))))))
      exact CommSq.HasLift.mk' ⟨b, hb, hb'⟩
  have sq : CommSq (c.isoBot.hom ≫ u) (c.incl.app ⊥) p v := ⟨(Category.assoc _ _ _).trans
    ((congrArg (c.isoBot.hom ≫ ·) w).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ v) (((congrArg (c.isoBot.hom ≫ ·) c.fac.symm)).trans
        (c.isoBot.hom_inv_id_assoc _)))))⟩
  have := hbot _ sq
  refine ⟨sq.lift, ?_, sq.fac_right⟩
  exact ((congrArg (· ≫ sq.lift) c.fac.symm).trans (Category.assoc _ _ _)).trans
    ((congrArg (c.isoBot.inv ≫ ·) sq.fac_left).trans (c.isoBot.inv_hom_id_assoc u))

/-- A square on a subcomplex with a regular pairing lifts when those on its horns do. -/
theorem exists_lift_of_pairing (r : A.PairingCore) [r.IsRegular] (p : E ⟶ B)
    (u : (A : SSet.{u}) ⟶ E) (v : X ⟶ B) (w : u ≫ p = A.ι ≫ v)
    (h : ∀ t (a : ((SSet.horn (r.dim t + 1) (r.index t) : SSet.Subcomplex Δ[_]) : SSet.{u}) ⟶ E),
      a ≫ p = (SSet.horn (r.dim t + 1) (r.index t)).ι ≫ SSet.yonedaEquiv.symm (r.simplex t) ≫ v →
      ∃ l, (SSet.horn (r.dim t + 1) (r.index t)).ι ≫ l = a ∧
        l ≫ p = SSet.yonedaEquiv.symm (r.simplex t) ≫ v) :
    ∃ l : X ⟶ E, A.ι ≫ l = u ∧ l ≫ p = v := by
  refine exists_lift_of_cells r.pairing.rankFunction p u v w fun j c ↦ ?_
  obtain ⟨t, ht⟩ := r.equivII.surjective c.s
  have key : ∀ (d : ℕ) (x : X _⦋d + 1⦌) (i : Fin (d + 2)),
      SSet.S.mk x = SSet.S.mk (r.simplex t) → (i : ℕ) = r.index t →
      ∀ a : ((SSet.horn (d + 1) i : SSet.Subcomplex Δ[d + 1]) : SSet.{u}) ⟶ E,
        a ≫ p = (SSet.horn (d + 1) i).ι ≫ SSet.yonedaEquiv.symm x ≫ v →
        ∃ l, (SSet.horn (d + 1) i).ι ≫ l = a ∧ l ≫ p = SSet.yonedaEquiv.symm x ≫ v := by
    intro d x i hx hi
    obtain rfl : d = r.dim t := Nat.succ.inj (congrArg SSet.S.dim hx)
    obtain rfl : x = r.simplex t := (SSet.S.ext_iff _ _).1 hx
    obtain rfl : i = r.index t := Fin.ext hi
    exact h t
  refine key c.dim _ c.index ?_ ?_
  · have e : (r.pairing.p c.s).val = r.type₁ t := by rw [← ht, r.type₁_pairing]
    exact ((r.pairing.p c.s).val.toS.cast_eq_self
      (r.pairing.isUniquelyCodimOneFace c.s).dim_eq).trans (congrArg (fun y ↦ y.toS) e)
  · obtain ⟨s, hs⟩ := c
    obtain rfl : r.equivII t = s := ht
    have key' : ∀ {y z : X.S} (_ : y = z) (h₁ : SSet.S.IsUniquelyCodimOneFace (r.type₂ t).toS y)
        (h₂ : SSet.S.IsUniquelyCodimOneFace (r.type₂ t).toS z),
        (h₁.index (d := r.dim t) rfl : ℕ) = h₂.index (d := r.dim t) rfl := by
      rintro _ _ rfl _ _
      rfl
    exact (key' (congrArg (fun y ↦ y.toS) (r.type₁_pairing t).symm)
      (r.pairing.isUniquelyCodimOneFace _) (r.isUniquelyCodimOneFace t)).trans
      (r.isUniquelyCodimOneFace_index_coe t rfl)

end HigherFusion
