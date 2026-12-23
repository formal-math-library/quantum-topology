import Canon.Lemmas.DerivedGeometry.DG.GradedMultilinearRegroup
import Canon.Lemmas.DerivedGeometry.DG.Horizontal

/-!
# Horizontality and regrouping

Regrouping along horizontal maps carries the failure of horizontality of a multilinear map to
that of the regrouped map.

## Main results

* `DerivedGeometry.ConnectionTuples.horizontalDefect_regroupValue`.
* `DerivedGeometry.ConnectionTuples.horizontalDefect_eq_zero_of_regroup`: horizontality of a map
  after a family whose values are the tuples of generators.
-/

universe u

open CategoryTheory DerivedGeometry.Koszul

namespace DerivedGeometry.ConnectionTuples

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {δ : DGDerivation R} {p q : ℕ}
  {M : Fin p → ConnectionModule δ} {Y : Fin q → ConnectionModule δ} {N : DGModule R.obj}
  {D : N.carrier →+ N.carrier} {α : Fin p → Option (Fin q)} {T : Finset (Fin q)}
  {S : Finset (Fin p)} {g : (∀ j, ((Y j).toSemifree.toDGModule).Homog) → N.carrier}
  (f : ∀ j, MultilinearMap (𝟙 R.obj) (fun a => (M a).toSemifree.toDGModule) (fibre α j)
    (Y j).toSemifree.toDGModule)

/-- The defect of a regrouped map is the regrouped defect, for a family of horizontal maps. -/
theorem horizontalDefect_regroupValue (hS : IsPreimage α T S)
    (hg : IsGradedMultilinear (𝟙 R.obj) (fun j => (Y j).toSemifree.toDGModule) T N 0 0 g)
    (hf : ∀ j x, (Y j).del ((f j).toFun x) =
      ∑ a ∈ fibre α j, (f j).toFun (DGModule.slot x a ((M a).derive (x a))))
    (x : ∀ a, ((M a).toSemifree.toDGModule).Homog) :
    horizontalDefect M D S (regroupValue f g S) x =
      regroupValue f (horizontalDefect Y D T g) S x := by
  classical
  let c : ℤ := ((crossing α S fun a => (x a).degree).negOnePow : ℤ)
  let y := MultilinearMap.values f x
  have hc : ∀ a, regroupValue f g S (DGModule.slot x a ((M a).derive (x a))) =
      c • g (MultilinearMap.values f (DGModule.slot x a ((M a).derive (x a)))) := fun a => by
    refine congrArg (fun d => ((crossing α S d).negOnePow : ℤ) • _) ?_
    exact funext (degree_slot_derive x a)
  have inner : ∀ j ∈ T, g (DGModule.slot y j ((Y j).derive (y j))) =
      ∑ a ∈ fibre α j, g (MultilinearMap.values f (DGModule.slot x a ((M a).derive (x a)))) := by
    intro j hj
    let n : ℤ := (y j).degree
    let G : (Y j).toSemifree.toDGModule.deg n →+ N.carrier :=
      AddMonoidHom.mk' (fun w => g (DGModule.slot y j ⟨n, w.1, w.2⟩))
        fun w w' => hg.map_add hj y w.1 w'.1 w.2 w'.2
    have hw : ∀ a, (f j).toFun (DGModule.slot x a ((M a).derive (x a))) ∈
        (Y j).toSemifree.toDGModule.deg n := fun a => by
      have h := (f j).mem' (DGModule.slot x a ((M a).derive (x a)))
      simp only [degree_slot_derive] at h
      exact h
    have hd : (⟨(Y j).del (y j).val, (Y j).del_mem (y j).mem⟩ :
        (Y j).toSemifree.toDGModule.deg n) = ∑ a ∈ fibre α j, ⟨_, hw a⟩ :=
      Subtype.ext ((hf j x).trans
        (map_sum ((Y j).toSemifree.toDGModule.deg n).subtype
          (fun a => (⟨_, hw a⟩ : (Y j).toSemifree.toDGModule.deg n)) (fibre α j)).symm)
    refine (congrArg G hd).trans ((map_sum G _ _).trans (Finset.sum_congr rfl fun a ha => ?_))
    refine congrArg g (Eq.trans ?_ (MultilinearMap.values_slot f (mem_fibre.1 ha) x _).symm)
    refine congrArg (DGModule.slot y j) (DGModule.Homog.ext (Eq.symm ?_) rfl)
    change ∑ b ∈ fibre α j, _ = ∑ b ∈ fibre α j, _
    exact Finset.sum_congr rfl fun b _ => degree_slot_derive x a b
  simp only [horizontalDefect, regroupValue] at *
  rw [map_zsmul, smul_sub, Finset.sum_congr rfl fun a _ => hc a, Finset.sum_congr rfl inner]
  simp only [Finset.smul_sum]
  exact congrArg _ (hS.sum _).symm

/-- A map whose composite with a family of horizontal maps is horizontal is horizontal, if every
tuple of generators is a tuple of values of the family. -/
theorem horizontalDefect_eq_zero_of_regroup (hS : IsPreimage α T S)
    (hg : IsGradedMultilinear (𝟙 R.obj) (fun j => (Y j).toSemifree.toDGModule) T N 0 0 g)
    (hDmem : ∀ {n : ℤ} {u : N.carrier}, u ∈ N.deg n → D u ∈ N.deg n)
    (hDsmul : ∀ (r : R.obj.carrier) (u : N.carrier),
      D (r • u) = δ.toLinearMap r • u + r • D u)
    (hf : ∀ j x, (Y j).del ((f j).toFun x) =
      ∑ a ∈ fibre α j, (f j).toFun (DGModule.slot x a ((M a).derive (x a))))
    (hgen : ∀ b : Gens (fun j => (Y j).toSemifree) T, ∃ x, ∀ j ∈ T,
      MultilinearMap.values f x j = genTuple b j)
    (h : ∀ x, horizontalDefect M D S (regroupValue f g S) x = 0)
    (y : ∀ j, ((Y j).toSemifree.toDGModule).Homog) : horizontalDefect Y D T g y = 0 := by
  have hd := isGradedMultilinear_horizontalDefect (M := Y) (D := D) hDmem hDsmul hg
  refine hd.eq_zero (fun b => ?_) y
  obtain ⟨x, hx⟩ := hgen b
  have h' := (horizontalDefect_regroupValue f hS hg hf x).symm.trans (h x)
  rw [regroupValue, hd.congr hx] at h'
  have h'' := congrArg (((crossing α S fun a => (x a).degree).negOnePow : ℤ) • ·) h'
  simpa only [smul_smul, smul_zero, Int.negOnePow_add, ← Units.val_mul, Int.units_mul_self,
    Units.val_one, one_smul] using h''

end DerivedGeometry.ConnectionTuples
