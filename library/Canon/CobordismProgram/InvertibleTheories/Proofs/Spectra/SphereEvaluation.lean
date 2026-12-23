import Canon.Lemmas.CobordismProgram.SpectrumMaps.Evaluation
import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.GammaMapping
import Canon.Lemmas.CobordismProgram.SpectrumMaps.Invariance
import Canon.Lemmas.CobordismProgram.DeloopingSpectrum.SphereSlices
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Maps out of the spectrum of the representable Γ-space at one

The spectrum of the discrete Γ-space of pointed maps out of `⟨1⟩` has as level `n` the simplicial
sphere `S^n`: it is the free spectrum at the level `0`, the cube simplices naming its elements.
So evaluation at the identity of `⟨1⟩` is a weak equivalence from the space of maps into a spectrum
with Kan levels to the level `0`.

## Main definitions

* `CobordismProgram.representableGeneric`: the identity of `⟨1⟩`, as a simplex of the level `0`.
* `CobordismProgram.sphereSpectrumMap`: the map from the free spectrum at the level `0`.
* `CobordismProgram.evalGeneric`: evaluation at the identity.

## Main results

* `CobordismProgram.isIso_sphereSpectrumMap_app`
* `CobordismProgram.isWeakEquivalence_evalGeneric`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace CobordismProgram

open CoherentSpectrumMap FreeSpectrum Assembly

/-- The identity of `⟨1⟩`, as a simplex of the level `0`. -/
def representableGeneric (k : SimplexCategoryᵒᵖ) :
    ((representableSpectrum ((1 : ℕ) : SegalGamma)).X 0).obj k :=
  Quot.mk _ (some (CategoryStruct.id (obj := SegalGamma) (1 : ℕ)))

namespace SphereEvaluation

/-- The value at the point of `⟨1⟩`. -/
def valueAtOne (q : ℕ) (k : SimplexCategoryᵒᵖ) :
    ((representableSpectrum ((1 : ℕ) : SegalGamma)).X q).obj k →
      Fin ((show ℕ from (sphereIndex q).obj k) + 1) :=
  Quot.lift
    (fun o : Option (@Quiver.Hom SegalGamma _ (1 : ℕ) ((sphereIndex q).obj k)) =>
      o.elim 0 fun g => g.hom.toFun (1 : Fin 2))
    (by
      rintro _ _ ⟨rfl, x, rfl⟩
      rfl)

/-- The value at the point determines the simplex. -/
theorem valueAtOne_injective (q : ℕ) (k : SimplexCategoryᵒᵖ) :
    Function.Injective (valueAtOne q k) := by
  have hnone : ∀ g : @Quiver.Hom SegalGamma _ (1 : ℕ) ((sphereIndex q).obj k),
      g.hom.toFun (1 : Fin 2) = 0 →
        (Quot.mk _ (some g) : ((representableSpectrum ((1 : ℕ) : SegalGamma)).X q).obj k) =
          Quot.mk _ none := fun g hg => by
    refine Quot.sound ⟨rfl, (InducedCategory.homMk
      { toFun := fun _ => 0, map_point := rfl } : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ)),
        congrArg some (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => ?_)))⟩
    revert x
    exact Fin.forall_fin_two.2 ⟨g.hom.map_point, hg⟩
  rintro ⟨_ | g⟩ ⟨_ | g'⟩ h
  · rfl
  · exact (hnone g' h.symm).symm
  · exact hnone g h
  · refine congrArg (fun f => Quot.mk _ (some f)) (InducedCategory.hom_ext (Pointed.Hom.ext
      (funext fun x => ?_)))
    revert x
    exact Fin.forall_fin_two.2 ⟨g.hom.map_point.trans g'.hom.map_point.symm, h⟩

/-- Suspension acts on the values by the slice. -/
theorem valueAtOne_σ (q : ℕ) (k : SimplexCategoryᵒᵖ)
    (y : ((representableSpectrum ((1 : ℕ) : SegalGamma)).X q).obj k)
    (e : (Δ[1] : SSet.{0}).obj k) :
    valueAtOne (q + 1) k (((representableSpectrum ((1 : ℕ) : SegalGamma)).σ q).app k (y, e)) =
      (sliceMap q e).hom.toFun (valueAtOne q k y) := by
  obtain ⟨_ | g⟩ := y
  · exact ((sliceMap q e).hom.map_point).symm
  · rfl

/-- The step of a simplex of the interval. -/
abbrev step {k : SimplexCategoryᵒᵖ} (e : (Δ[1] : SSet.{0}).obj k) : Fin (k.unop.len + 1) :=
  HigherCat.cutIndex (SSet.stdSimplex.objEquiv e).toOrderHom 1

end SphereEvaluation

open SphereEvaluation

/-- The simplex named by a cube simplex. -/
abbrev cubeValue (q : ℕ) {k : SimplexCategoryᵒᵖ} (w : Cube.{0} 0 q k) :
    ((representableSpectrum ((1 : ℕ) : SegalGamma)).X q).obj k :=
  iterate (representableSpectrum ((1 : ℕ) : SegalGamma)) (representableGeneric k) q q.zero_le w

/-- The map from the free spectrum at the level `0`. -/
def sphereSpectrumMap :
    FreeSpectrum.obj 0 ⟶ representableSpectrum ((1 : ℕ) : SegalGamma) :=
  SSet.Spectrum.Hom.mk
    (fun q =>
      { app := fun k => ↾Quot.lift
          (fun o : Simplex.{0} 0 q k => o.elim (baseAt _ q k) fun w => cubeValue q w.1)
          (by
            rintro _ _ ⟨rfl, w, rfl, hw⟩
            exact iterate_boundary _ _ q q.zero_le w.1 hw)
        naturality := fun k l θ => ConcreteCategory.hom_ext _ _ fun z => by
          obtain ⟨_ | w⟩ := z
          · exact NatTrans.naturality_apply
              ((representableSpectrum ((1 : ℕ) : SegalGamma)).base q) θ PUnit.unit
          · exact (map_iterate _ θ (representableGeneric k) q q.zero_le w.1).symm })
    (fun _ => rfl)
    (fun q => by
      ext k ⟨z, e⟩
      obtain ⟨_ | w⟩ := z
      · exact (σ_base_apply (representableSpectrum ((1 : ℕ) : SegalGamma)) q k e).symm
      · exact iterate_snoc (representableSpectrum ((1 : ℕ) : SegalGamma)) (representableGeneric k)
          q.zero_le w.1 e)

namespace SphereEvaluation

/-- The element named by a cube simplex with one coordinate more. -/
theorem indexPair_valueAtOne_succ (q : ℕ) {k : SimplexCategoryᵒᵖ} (w : Cube.{0} 0 (q + 1) k) :
    indexPair (m := (show ℕ from (sphereIndex q).obj k)) (j := k.unop.len)
        (valueAtOne (q + 1) k (cubeValue (q + 1) w)) =
      if valueAtOne q k (cubeValue q w.init) = 0 ∨ step (w ⟨q, q.zero_le, q.lt_succ_self⟩) = 0
      then (0, 0)
      else (valueAtOne q k (cubeValue q w.init), step (w ⟨q, q.zero_le, q.lt_succ_self⟩)) :=
  (congrArg (fun y => indexPair (m := (show ℕ from (sphereIndex q).obj k)) (j := k.unop.len)
      (valueAtOne (q + 1) k y)) (iterate_succ _ _ q.zero_le w)).trans
    ((congrArg _ (valueAtOne_σ q k _ _)).trans (indexPair_sliceMap q _ _))

/-- A cube simplex off the boundary does not name the base point. -/
theorem valueAtOne_ne_zero (k : SimplexCategoryᵒᵖ) : ∀ (q : ℕ) (w : Cube.{0} 0 q k),
    ¬ IsBoundary w → valueAtOne q k (cubeValue q w) ≠ 0 := by
  intro q
  induction q with
  | zero => exact fun w _ h => absurd (congrArg Fin.val h) Nat.one_ne_zero
  | succ q ih =>
    intro w hw h
    have hi : ¬ IsBoundary w.init := fun ⟨i, hi⟩ =>
      hw ⟨⟨i.1, i.2.1, i.2.2.trans q.lt_succ_self⟩, hi⟩
    have hl : step (w ⟨q, q.zero_le, q.lt_succ_self⟩) ≠ 0 := fun hs =>
      hw ⟨_, (cutIndex_eq_zero_iff_mem_boundary _).1 hs⟩
    have hp := indexPair_valueAtOne_succ q w
    rw [if_neg (not_or.2 ⟨ih w.init hi, hl⟩)] at hp
    exact ih w.init hi ((congrArg Prod.fst hp).symm.trans
      ((indexPair_eq_zero_iff _).1.1 h))

/-- The element determines a cube simplex off the boundary. -/
theorem eq_of_valueAtOne (k : SimplexCategoryᵒᵖ) : ∀ (q : ℕ) (w w' : Cube.{0} 0 q k),
    ¬ IsBoundary w → ¬ IsBoundary w' →
      valueAtOne q k (cubeValue q w) = valueAtOne q k (cubeValue q w') → w = w' := by
  intro q
  induction q with
  | zero => exact fun w w' _ _ _ => (Cube.eq_empty w).trans (Cube.eq_empty w').symm
  | succ q ih =>
    intro w w' hw hw' h
    have key : ∀ v : Cube.{0} 0 (q + 1) k, ¬ IsBoundary v →
        ¬ IsBoundary v.init ∧ v ⟨q, q.zero_le, q.lt_succ_self⟩ ∉
          (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj k := fun v hv =>
      ⟨fun ⟨i, hi⟩ => hv ⟨⟨i.1, i.2.1, i.2.2.trans q.lt_succ_self⟩, hi⟩, fun hi => hv ⟨_, hi⟩⟩
    obtain ⟨hi, hl⟩ := key w hw
    obtain ⟨hi', hl'⟩ := key w' hw'
    have hp := (indexPair_valueAtOne_succ q w).symm.trans
      ((congrArg _ h).trans (indexPair_valueAtOne_succ q w'))
    rw [if_neg (not_or.2 ⟨valueAtOne_ne_zero k q _ hi,
        fun hs => hl ((cutIndex_eq_zero_iff_mem_boundary _).1 hs)⟩),
      if_neg (not_or.2 ⟨valueAtOne_ne_zero k q _ hi',
        fun hs => hl' ((cutIndex_eq_zero_iff_mem_boundary _).1 hs)⟩)] at hp
    have h₁ := ih _ _ hi hi' (congrArg Prod.fst hp)
    have h₂ : w ⟨q, q.zero_le, q.lt_succ_self⟩ = w' ⟨q, q.zero_le, q.lt_succ_self⟩ :=
      (indexSimplex_cutIndex_eq _ hl).symm.trans
        ((congrArg indexSimplex (congrArg Prod.snd hp)).trans (indexSimplex_cutIndex_eq _ hl'))
    funext i
    by_cases hiq : i.1 = q
    · obtain rfl : i = ⟨q, q.zero_le, q.lt_succ_self⟩ := Subtype.ext hiq
      exact h₂
    · exact congrFun h₁ ⟨i.1, i.2.1, lt_of_le_of_ne (Nat.le_of_lt_succ i.2.2) hiq⟩

/-- Every element other than the base point is named by a cube simplex. -/
theorem exists_valueAtOne_eq (k : SimplexCategoryᵒᵖ) : ∀ (q : ℕ)
    (a : Fin ((show ℕ from (sphereIndex q).obj k) + 1)), a ≠ 0 →
      ∃ w : Cube.{0} 0 q k, valueAtOne q k (cubeValue q w) = a := by
  intro q
  induction q with
  | zero =>
    intro a ha
    refine ⟨Cube.empty 0 k, ?_⟩
    revert a
    exact Fin.forall_fin_two.2 ⟨fun h => absurd rfl h, fun _ => rfl⟩
  | succ q ih =>
    intro a ha
    let a' : Fin ((show ℕ from (sphereIndex q).obj k) * k.unop.len + 1) := a
    have h₁ : (indexPair a').1 ≠ 0 := fun h => ha ((indexPair_eq_zero_iff a').1.2 h)
    have h₂ : (indexPair a').2 ≠ 0 := fun h => ha ((indexPair_eq_zero_iff a').2.2 h)
    obtain ⟨w, hw⟩ := ih (indexPair a').1 h₁
    refine ⟨Cube.snoc w (indexSimplex (indexPair a').2), indexPair_injective
      (m := (show ℕ from (sphereIndex q).obj k)) (j := k.unop.len) ?_⟩
    refine ((congrArg (fun y => indexPair (m := (show ℕ from (sphereIndex q).obj k))
      (j := k.unop.len) (valueAtOne (q + 1) k y)) (iterate_snoc _ _ q.zero_le w _)).trans
        ((congrArg _ (valueAtOne_σ q k _ _)).trans (indexPair_sliceMap q _ _))).trans ?_
    change (if valueAtOne q k (cubeValue q w) = 0 ∨ step _ = 0 then _ else
      (valueAtOne q k (cubeValue q w), step _)) = indexPair a'
    rw [hw, step, cutIndex_indexSimplex, if_neg (not_or.2 ⟨h₁, h₂⟩)]

end SphereEvaluation

/-- The free spectrum at the level `0` is the spectrum of the maps out of `⟨1⟩`. -/
theorem isIso_sphereSpectrumMap_app (q : ℕ) : IsIso (sphereSpectrumMap.app q) := by
  have : ∀ k, IsIso ((sphereSpectrumMap.app q).app k) := fun k =>
    (isIso_iff_bijective _).2 ⟨fun z z' h => ?_, fun y => ?_⟩
  · exact NatIso.isIso_of_isIso_app _
  · have hv := congrArg (valueAtOne q k) h
    have key : ∀ z : (level.{0} 0 q).obj k, z = Quot.mk _ none ∨
        ∃ w, ¬ IsBoundary w ∧ z = cell q.zero_le w := by
      rintro ⟨_ | w⟩
      · exact Or.inl rfl
      · by_cases hw : IsBoundary w.1
        · exact Or.inl (cell_eq_base q.zero_le hw)
        · exact Or.inr ⟨w.1, hw, rfl⟩
    rcases key z with rfl | ⟨w, hw, rfl⟩ <;> rcases key z' with rfl | ⟨w', hw', rfl⟩
    · rfl
    · exact absurd hv.symm (valueAtOne_ne_zero k q w' hw')
    · exact absurd hv (valueAtOne_ne_zero k q w hw)
    · rw [eq_of_valueAtOne k q w w' hw hw' hv]
  · by_cases hy : valueAtOne q k y = 0
    · exact ⟨Quot.mk _ none, valueAtOne_injective q k hy.symm⟩
    · obtain ⟨w, hw⟩ := exists_valueAtOne_eq k q _ hy
      exact ⟨cell q.zero_le w, valueAtOne_injective q k hw⟩

variable (K : SSet.Spectrum.{0})

/-- Evaluation at the identity of `⟨1⟩`. -/
def evalGeneric :
    coherentMapsSpace (representableSpectrum ((1 : ℕ) : SegalGamma)) K ⟶ K.X 0 where
  app k := ↾fun c : CoherentSpectrumMap (representableSpectrum ((1 : ℕ) : SegalGamma)) K
      (SSet.stdSimplex.obj k.unop) =>
    (c.app 0).app k (representableGeneric k, genericSimplex k)
  naturality k l θ := by
    refine ConcreteCategory.hom_ext _ _ fun c => ?_
    exact NatTrans.naturality_apply (CoherentSpectrumMap.app c 0) θ
      (((representableGeneric k, genericSimplex k)) :
        ((representableSpectrum ((1 : ℕ) : SegalGamma)).X 0 ⊗
          SSet.stdSimplex.obj k.unop : SSet.{0}).obj k)

/-- **Evaluation at the identity of `⟨1⟩` is a weak equivalence** for a target with Kan levels. -/
theorem isWeakEquivalence_evalGeneric {K : SSet.Spectrum.{0}}
    (hK : ∀ n, SSet.KanComplex (K.X n)) : IsWeakEquivalence (evalGeneric K) := by
  rw [show evalGeneric K =
    coherentMapsSpace.restriction sphereSpectrumMap K ≫ evalLevel K 0 from rfl]
  exact (coherentMapsSpace.isWeakEquivalence_restriction sphereSpectrumMap
    (fun q => have := isIso_sphereSpectrumMap_app q; isWeakEquivalence_of_isIso _) hK).comp
      (isWeakEquivalence_evalLevel hK 0)

end CobordismProgram
