import Canon.AlgebraicTopology.Spectrum.LMS.ChangeOfGroup
import Canon.Lemmas.Spectrum.CofreeIndiscreteSpectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Small examples over the trivial group

`ℝ^∞` as a universe of the trivial group, the cofree spectrum of the indiscrete two-point space over
it, and, for each based space `Z`, the prespectrum with all levels `Z` whose structure maps between
different levels are constant: a based map of `Z` is the same as a map of it along the identity.

## Main definitions

* `ComplementaryLemmas.TrivialGroup.realInfty`
* `ComplementaryLemmas.TrivialGroup.cofree`
* `ComplementaryLemmas.TrivialGroup.isolated`
* `ComplementaryLemmas.TrivialGroup.isolatedHom`
-/

open CategoryTheory CoordinateFree OnePoint Topology

noncomputable section

namespace ComplementaryLemmas.TrivialGroup

/-- A finite-dimensional inner product space has a copy in a universe that is orthogonal to a given
finite-dimensional subspace. -/
theorem exists_linearIsometry_orthogonal {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [IsUniverse U] (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (W : Submodule ℝ U) [FiniteDimensional ℝ W] :
    ∃ f : V →ₗᵢ[ℝ] U, ∀ v, f v ∈ Wᗮ := by
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  have hc : IsCompl W Wᗮ := Submodule.isCompl_orthogonal W
  have hr := Submodule.rank_sup_add_rank_inf_eq W Wᗮ
  rw [hc.sup_eq_top, hc.inf_eq_bot, rank_top, rank_bot, add_zero,
    IsUniverse.rank_eq_aleph0 (U := U)] at hr
  have hperp : (Module.finrank ℝ V : Cardinal) ≤ Module.rank ℝ Wᗮ := by
    by_contra h
    exact (Cardinal.add_lt_aleph0 (Module.rank_lt_aleph0 ℝ W)
      ((not_le.1 h).trans Cardinal.natCast_lt_aleph0)).ne hr.symm
  obtain ⟨s, hs, hli⟩ := le_rank_iff_exists_linearIndependent_finset.1 hperp
  have hS : Module.finrank ℝ (Submodule.span ℝ (s : Set Wᗮ)) = Module.finrank ℝ V := by
    rw [finrank_span_finset_eq_card hli, hs]
  let e : V ≃ₗᵢ[ℝ] Submodule.span ℝ (s : Set Wᗮ) := (stdOrthonormalBasis ℝ V).repr.trans
    ((stdOrthonormalBasis ℝ (Submodule.span ℝ (s : Set Wᗮ))).reindex (finCongr hS)).repr.symm
  exact ⟨Wᗮ.subtypeₗᵢ.comp ((Submodule.span ℝ (s : Set Wᗮ)).subtypeₗᵢ.comp e.toLinearIsometry),
    fun v => ((e v : Submodule.span ℝ (s : Set Wᗮ)) : Wᗮ).2⟩

/-- `ℝ^∞` as a universe of the trivial group. -/
def realInfty : GUniverse Unit Models.RealInfty where
  act := 1
  continuous_act _ := continuous_const
  isUniverse := Models.isUniverse_realInfty
  exists_invariant_le W hW := ⟨W, hW, fun _ _ hv => hv, le_rfl⟩
  exists_fixed := by
    refine ⟨⟨lp.single 2 0 1, Submodule.subset_span (Set.mem_range_self 0)⟩, fun h => ?_,
      fun _ => rfl⟩
    simpa using congrArg (fun v : Models.RealInfty => (v : lp (fun _ : ℕ => ℝ) 2) 0) h
  exists_copy V W hV hW _ :=
    let ⟨f, hf⟩ := @exists_linearIsometry_orthogonal _ _ _ Models.isUniverse_realInfty V _ _ hV W hW
    ⟨f, fun _ v v' h => show f v' = f v from congrArg f (Subtype.ext h), hf⟩

/-- The cofree spectrum of the indiscrete two-point space over `ℝ^∞`, with the trivial action of the
trivial group. -/
def cofree : GSpectrum realInfty where
  obj :=
    { Models.cofreePrespectrum realInfty.indexingSet with
      act := fun _ _ x => x
      continuous_act := fun _ => continuous_snd
      act_one := fun _ _ => rfl
      act_mul := fun _ _ _ _ => rfl
      act_base := fun _ _ => rfl
      structureMap_act := fun V W h g x a b hb => by
        rw [show b = a from Subtype.ext hb] }
  property := Models.isSpectrum_cofreePrespectrum _

/-- The constant map of the cofree spectrum. -/
def cofreeConst : cofree ⟶ cofree :=
  ObjectProperty.homMk ⟨Prespectrum.constHom _ _, fun _ _ _ => rfl⟩

theorem id_ne_cofreeConst : 𝟙 cofree ≠ cofreeConst := fun h =>
  have V : realInfty.indexingSet := ⟨⊥, inferInstance, fun _ _ hv => hv⟩
  Models.origin_ne_base _ V
    (congrArg (fun f : cofree ⟶ cofree => f.hom.toHom.map V (Models.origin _ V)) h)

theorem cofreeConst_comp (r : cofree ⟶ cofree) : cofreeConst ≫ r = cofreeConst :=
  ObjectProperty.hom_ext _ (GPrespectrum.Hom.ext (Prespectrum.Hom.ext
    (funext fun V => ContinuousMap.ext fun _ => r.hom.toHom.map_base V)))

/-- The constant map along an isometry. -/
def constAlong {H G₁ G₂ : Type} [Group H] [Group G₁] [TopologicalSpace G₁] [Group G₂]
    [TopologicalSpace G₂] {U U' : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup U'] [InnerProductSpace ℝ U'] {𝒰₁ : GUniverse G₁ U} {𝒰₂ : GUniverse G₂ U'}
    (β₁ : H →* G₁) (β₂ : H →* G₂) (j : U →ₗᵢ[ℝ] U') (X : GPrespectrum.{0, 0, 0} 𝒰₁)
    (Y : GPrespectrum.{0, 0, 0} 𝒰₂) : ChangeOfGroupHom β₁ β₂ j X Y where
  map _ W _ := .const _ (Y.base W)
  map_base _ _ _ _ := rfl
  map_infty _ _ _ _ := rfl
  map_right _ W W' _ hW _ _ _ _ _ := Y.structureMap_base W W' hW _
  map_left _ _ _ _ _ _ _ _ _ _ := rfl
  map_act _ _ W _ _ _ _ _ := (Y.act_base W _).symm

section Isolated

variable {Z : Type} [TopologicalSpace Z] (z : Z)

/-- The part of `W` orthogonal to `V ≥ W` is a point. -/
theorem subsingleton_inf_orthogonal {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {V W : Submodule ℝ U} (h : W ≤ V) : Subsingleton ↥(W ⊓ Vᗮ) :=
  Submodule.subsingleton_iff_eq_bot.2 <| le_bot_iff.1 <|
    (inf_le_inf_right _ h).trans (Submodule.inf_orthogonal_eq_bot V).le

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (V W : Submodule ℝ U)

/-- The map `Z ∧ S^{W-V} → Z` that is the identity of `Z` if `W ≤ V` and constant otherwise. -/
def level : C(Z × OnePoint ↥(W ⊓ Vᗮ), Z) where
  toFun p := open scoped Classical in if W ≤ V then p.2.elim z fun _ => p.1 else z
  continuous_toFun := by
    by_cases h : W ≤ V
    · have := subsingleton_inf_orthogonal h
      have : Finite (OnePoint ↥(W ⊓ Vᗮ)) := inferInstanceAs (Finite (Option _))
      simp only [h, if_true]
      refine continuous_prod_of_discrete_right.2 fun a => ?_
      induction a using OnePoint.rec with
      | infty => exact continuous_const
      | coe a => exact continuous_id
    · simp only [h, if_false]
      exact continuous_const

variable {V W}

theorem level_of_le (h : W ≤ V) (x : Z) (a : ↥(W ⊓ Vᗮ)) : level z V W (x, .some a) = x :=
  if_pos h

theorem level_of_not_le (h : ¬W ≤ V) (p) : level z V W p = z :=
  if_neg h

theorem level_congr {V' W' : Submodule ℝ U} (h : W ≤ V ↔ W' ≤ V') (x : Z) (a b) :
    level z V W (x, .some a) = level z V' W' (x, .some b) := by
  by_cases h' : W ≤ V
  · exact (level_of_le z h' x a).trans (level_of_le z (h.1 h') x b).symm
  · exact (level_of_not_le z h' _).trans (level_of_not_le z (fun h₁ => h' (h.2 h₁)) _).symm

theorem level_base (a) : level z V W (z, a) = z := by
  by_cases h : W ≤ V
  · induction a using OnePoint.rec <;> exact if_pos h
  · exact if_neg h

theorem level_infty (x : Z) : level z V W (x, ∞) = z := by
  by_cases h : W ≤ V
  · exact if_pos h
  · exact if_neg h

theorem level_trans {V₁ V₂ V₃ : Submodule ℝ U} (h₁₂ : V₁ ≤ V₂) (h₂₃ : V₂ ≤ V₃) (x : Z) (a b c) :
    level z V₂ V₃ (level z V₁ V₂ (x, .some a), .some b) = level z V₁ V₃ (x, .some c) := by
  by_cases h : V₃ ≤ V₁
  · rw [level_of_le z (h₂₃.trans h), level_of_le z (h.trans h₁₂), level_of_le z h]
  · rw [level_of_not_le z h]
    by_cases h' : V₂ ≤ V₁
    · exact level_of_not_le z (fun h₃ => h (h₃.trans h')) _
    · rw [level_of_not_le z h', level_base]

/-- The prespectrum with all levels `Z` whose structure maps between different levels are constant,
with the trivial action of the trivial group. -/
def isolated : GPrespectrum realInfty where
  space _ := Z
  base _ := z
  structureMap V W _ := level z V.1 W.1
  structureMap_base _ _ _ := level_base z
  structureMap_infty _ _ _ := level_infty z
  structureMap_self _ x := level_of_le z le_rfl x _
  structureMap_trans _ _ _ h₁₂ h₂₃ x _ _ := level_trans z h₁₂ h₂₃ x _ _ _
  act _ _ x := x
  continuous_act _ := continuous_snd
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  act_base _ _ := rfl
  structureMap_act V W h g x a b hb := by rw [show b = a from Subtype.ext hb]

variable {z}

/-- A based map of `Z`, as a map of `isolated z` along the identity. -/
def isolatedHom (f : C(Z, Z)) (hf : f z = z) :
    ChangeOfGroupHom (MonoidHom.id Unit) (MonoidHom.id Unit) LinearIsometry.id (isolated z)
      (isolated z) where
  map V W _ := f.comp (level z (V.1.map LinearIsometry.id.toLinearMap) W.1)
  map_base V W h a := (congrArg f (level_base z a)).trans hf
  map_infty V W h x := (congrArg f (level_infty z x)).trans hf
  map_right V W W' h hW x a b c _ := by
    refine Eq.trans ?_ (congrArg f (level_trans z h hW x a b c))
    by_cases h' : W'.1 ≤ W.1
    · exact (level_of_le z h' _ b).trans (congrArg f (level_of_le z h' _ b).symm)
    · exact (level_of_not_le z h' _).trans
        (hf.symm.trans (congrArg f (level_of_not_le z h' _).symm))
  map_left V V' W hV h' x c a b _ := congrArg f <|
    (congrArg (fun y => level z _ W.1 (y, OnePoint.some a)) (level_congr z
      (Submodule.map_le_map_iff_of_injective LinearIsometry.id.injective _ _).symm x c 0)).trans
      (level_trans z (Submodule.map_mono hV) h' x 0 a b)
  map_act h V W hW x a b hb := by rw [show b = a from Subtype.ext hb]; rfl

/-- At a level `V` the map along the identity is the given map. -/
theorem isolatedHom_map (f : C(Z, Z)) (hf : f z = z) (V : realInfty.indexingSet)
    (h : V.1.map LinearIsometry.id.toLinearMap ≤ V.1) (x : Z) (a) :
    (isolatedHom f hf).map V V h (x, .some a) = f x :=
  congrArg f (level_of_le z (Submodule.map_id V.1).ge x a)

end Isolated

end ComplementaryLemmas.TrivialGroup
