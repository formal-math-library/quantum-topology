import Canon.AlgebraicTopology.TQFT.Segal.Axioms
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions


noncomputable section

namespace SegalSurgeryEnds

open Set Manifold Fact.Manifold
open scoped Manifold ContDiff

local notation "𝓑" k:max =>
  ModelWithCorners.prod (𝓡 k) (𝓡∂ 1)

local instance fact_zero_lt_one : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩

local instance fact_one_lt_two : Fact ((1 : ℝ) < 2) := ⟨by norm_num⟩

local instance fact_zero_lt_two : Fact ((0 : ℝ) < 2) := ⟨by norm_num⟩

local instance subsingleton_euclideanSpace_zero : Subsingleton (EuclideanSpace ℝ (Fin 0)) := by
  have dim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)) = 0 := finrank_euclideanSpace_fin
  exact Module.finrank_zero_iff.mp dim

def bare {V K : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace K] (J : ModelWithCorners ℝ V K) : ExtraStructure.{0} J where
  Str _ := PUnit
  Preserves _ _ _ := True
  preserves_refl _ := trivial
  preserves_trans _ _ := trivial
  exists_preserves _ _ := Exists.intro PUnit.unit trivial
  eq_of_preserves_refl _ := rfl

def bareBordism (m : ℕ) : BordismStructure.{0} m where
  bulk := bare (𝓑 m)
  slice := bare (𝓡 m)
  Induces := fun _ {_M _N} [_] [_] [_] [_] [_] [_] _ _ _ =>
    True
  exists_induces _ _ _ _ _ _ _ _ _ _ _ _ _ := Exists.intro PUnit.unit trivial
  preserves_of_induces _ _ _ _ _ _ _ _ _ _ := trivial

def bareRestriction (m : ℕ) : (bareBordism m).bulk.Restriction where
  Restricts _ _ _ := True
  existsUnique_restricts _ _ _ _ := ⟨PUnit.unit, trivial, fun _ _ => rfl⟩
  restricts_comp _ _ _ _ _ _ := trivial
  restricts_diffeomorph_iff := fun _ _ _ => .rfl

def point :
    ClosedStarManifold (bareBordism 0).slice :=
  { carrier := EuclideanSpace ℝ (Fin 0), str := PUnit.unit }

theorem isSmoothEmbedding_end {lo hi : ℝ} [Fact (lo < hi)] (s : Icc lo hi)
    (hs : (chartAt (EuclideanHalfSpace 1) s).extend (𝓡∂ 1) s = 0) :
    IsSmoothEmbedding (𝓡 0) (𝓑 0) ∞ (fun x : EuclideanSpace ℝ (Fin 0) => (x, s)) := by
  have cont : Continuous (fun x : EuclideanSpace ℝ (Fin 0) => (x, s)) :=
    continuous_id.prodMk continuous_const
  refine ⟨IsImmersionOfComplement.isImmersion (F := EuclideanSpace ℝ (Fin 1)) fun x => ?_,
    isEmbedding_prodMkLeft s⟩
  refine IsImmersionAtOfComplement.mk_of_continuousAt cont.continuousAt
    (.refl ℝ (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1)))
    (chartAt _ x) (chartAt _ (x, s)) (mem_chart_source _ _) (mem_chart_source _ _)
    (IsManifold.chart_mem_maximalAtlas _) (IsManifold.chart_mem_maximalAtlas _) ?_
  exact fun _ _ => Prod.ext (Subsingleton.elim _ _) hs

theorem extend_bot {lo hi : ℝ} [order : Fact (lo < hi)] :
    (chartAt (EuclideanHalfSpace 1) (⊥ : Icc lo hi)).extend (𝓡∂ 1) ⊥ = 0 := by
  have below : ((⊥ : Icc lo hi) : ℝ) < hi := order.out
  rw [Icc_chartedSpaceChartAt_of_le_top below]
  exact IccLeftChart_extend_bot

theorem extend_top {lo hi : ℝ} [Fact (lo < hi)] :
    (chartAt (EuclideanHalfSpace 1) (⊤ : Icc lo hi)).extend (𝓡∂ 1) ⊤ = 0 := by
  rw [Icc_chartedSpaceChartAt_of_top_le (le_refl _)]
  exact IccRightChart_extend_top

def interval (lo hi : ℝ) [order : Fact (lo < hi)] :
    StarCobordism (bareBordism 0) point point where
  W := EuclideanSpace ℝ (Fin 0) × Icc lo hi
  str := PUnit.unit
  inclIn x := (x, ⊥)
  inclOut x := (x, ⊤)
  isSmoothEmbedding_inclIn := isSmoothEmbedding_end (⊥ : Icc lo hi) extend_bot
  isSmoothEmbedding_inclOut := isSmoothEmbedding_end (⊤ : Icc lo hi) extend_top
  disjoint_range := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨x', hx⟩
    have ends := congrArg (fun p : EuclideanSpace ℝ (Fin 0) × Icc lo hi => (p.2 : ℝ)) hx
    exact order.out.ne' ends
  range_union := by
    rw [boundary_product]
    ext ⟨x, t⟩
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · rcases hp with ⟨x', hx⟩ | ⟨x', hx⟩
      · exact ⟨mem_univ _, Or.inl (congrArg Prod.snd hx).symm⟩
      · exact ⟨mem_univ _, Or.inr (congrArg Prod.snd hx).symm⟩
    · rcases hp with ⟨-, ht | ht⟩
      · obtain rfl : t = ⊥ := ht
        exact Or.inl ⟨x, rfl⟩
      · obtain rfl : t = ⊤ := ht
        exact Or.inr ⟨x, rfl⟩
  induces_in := trivial
  induces_out := trivial

def inclusion {lo hi lo' hi' : ℝ} (hlo : lo' ≤ lo) (hhi : hi ≤ hi')
    (w : EuclideanSpace ℝ (Fin 0) × Icc lo hi) : EuclideanSpace ℝ (Fin 0) × Icc lo' hi' :=
  (w.1, ⟨w.2, hlo.trans w.2.2.1, w.2.2.2.trans hhi⟩)

theorem injective_mfderiv_subtypeVal {lo hi : ℝ} [Fact (lo < hi)] (s : Icc lo hi) :
    Function.Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc lo hi → ℝ) s) := by
  have unit := mfderiv_subtypeVal_Icc_one s
  have nonzero : (1 : TangentSpace (𝓡∂ 1) s) ≠ 0 := by
    intro h
    rw [h, map_zero] at unit
    exact zero_ne_one (α := ℝ) unit
  rw [injective_iff_map_eq_zero]
  intro ξ hξ
  obtain ⟨r, rfl⟩ := (finrank_eq_one_iff_of_nonzero' (1 : TangentSpace (𝓡∂ 1) s) nonzero).1
    finrank_euclideanSpace_fin ξ
  rw [map_smul, unit] at hξ
  have hr : r * (1 : ℝ) = 0 := hξ
  have hr0 : r = 0 := (mul_one r).symm.trans hr
  rw [hr0]
  exact zero_smul ℝ _

theorem inclusion_spec {a b c e : ℝ} [Fact (a < b)] [Fact (c < e)]
    (low : c ≤ a) (high : b ≤ e) :
    ContMDiff (𝓑 0) (𝓑 0) ∞ (inclusion low high) ∧
      Topology.IsClosedEmbedding (inclusion low high) ∧
      ∀ w, Function.Injective (mfderiv (𝓑 0) (𝓑 0) (inclusion low high) w) := by
  have smoothIcc : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞
      (fun s : Icc a b => (⟨s, low.trans s.2.1, s.2.2.trans high⟩ : Icc c e)) := by
    rw [contMDiff_iff_comp_subtypeVal_Icc]
    exact ⟨continuous_subtype_val.subtype_mk _, contMDiff_subtypeVal_Icc⟩
  have smooth : ContMDiff (𝓑 0) (𝓑 0) ∞ (inclusion low high) := contMDiff_id.prodMap smoothIcc
  have inj : Function.Injective (inclusion low high) := by
    intro p q hpq
    have hfst := congrArg Prod.fst hpq
    have hsnd := congrArg (fun r : EuclideanSpace ℝ (Fin 0) × Icc c e => (r.2 : ℝ)) hpq
    exact Prod.ext hfst (Subtype.ext hsnd)
  refine ⟨smooth, smooth.continuous.isClosedEmbedding inj, ?_⟩
  intro x ξ η hξη
  let g : EuclideanSpace ℝ (Fin 0) × Icc c e → EuclideanSpace ℝ (Fin 0) × ℝ :=
    Prod.map id Subtype.val
  have smoothHeight : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) 1 (Subtype.val : Icc c e → ℝ) :=
    contMDiff_subtypeVal_Icc
  have smoothG : ContMDiff (𝓑 0) ((𝓡 0).prod 𝓘(ℝ, ℝ)) 1 g :=
    contMDiff_id.prodMap smoothHeight
  have diffG : MDifferentiableAt (𝓑 0) ((𝓡 0).prod 𝓘(ℝ, ℝ)) g (inclusion low high x) :=
    (smoothG _).mdifferentiableAt one_ne_zero
  have smooth1 : ContMDiff (𝓑 0) (𝓑 0) 1 (inclusion low high) := smooth.of_le (by simp)
  have smoothVal : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) 1 (Subtype.val : Icc a b → ℝ) :=
    contMDiff_subtypeVal_Icc
  have factor : g ∘ inclusion low high = Prod.map id (Subtype.val : Icc a b → ℝ) := rfl
  have chain := mfderiv_comp x diffG ((smooth1 x).mdifferentiableAt one_ne_zero)
  rw [factor, mfderiv_prodMap mdifferentiableAt_id
    ((smoothVal x.2).mdifferentiableAt one_ne_zero)] at chain
  have heights : mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc a b → ℝ) x.2 ξ.2 =
      mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc a b → ℝ) x.2 η.2 := by
    have atξ := DFunLike.congr_fun chain ξ
    have atη := DFunLike.congr_fun chain η
    have both := atξ.trans ((congrArg (mfderiv (𝓑 0) ((𝓡 0).prod 𝓘(ℝ, ℝ)) g
      (inclusion low high x)) hξη).trans atη.symm)
    exact congrArg Prod.snd both
  exact Prod.ext (Subsingleton.elim _ _) (injective_mfderiv_subtypeVal x.2 heights)

theorem isSurgery_interval_of_nonempty_ends : (interval 0 1).IsSurgery (bareRestriction 0)
      (interval 1 2) (StarManifold.Iso.refl point.toStarManifold) (interval 0 2) ∧
    ¬ IsEmpty point.carrier ∧
    ((𝓑 0).boundary (interval 0 2).W).Nonempty := by
  obtain ⟨smooth₁, closed₁, inj₁⟩ :=
    inclusion_spec (a := 0) (b := 1) (c := 0) (e := 2) le_rfl one_le_two
  obtain ⟨smooth₂, closed₂, inj₂⟩ :=
    inclusion_spec (a := 1) (b := 2) (c := 0) (e := 2) zero_le_one le_rfl
  refine ⟨⟨inclusion le_rfl one_le_two, inclusion zero_le_one le_rfl, smooth₁, closed₁, inj₁,
    smooth₂, closed₂, inj₂, trivial, trivial, ?_, ?_, rfl, rfl, rfl⟩, ?_, ?_⟩
  · refine Set.eq_univ_iff_forall.mpr ?_
    intro w
    obtain below | above := le_total (w.2 : ℝ) 1
    · exact Or.inl ⟨(w.1, ⟨w.2, w.2.2.1, below⟩), rfl⟩
    · exact Or.inr ⟨(w.1, ⟨w.2, above, w.2.2.2⟩), rfl⟩
  · ext w
    constructor
    · rintro ⟨⟨y, rfl⟩, ⟨z, hz⟩⟩
      refine ⟨y.1, Prod.ext rfl (Subtype.ext ?_)⟩
      have h := congrArg (fun s : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 2 => (s.2 : ℝ)) hz
      change (z.2 : ℝ) = y.2 at h
      change (1 : ℝ) = y.2
      have lower : (1 : ℝ) ≤ (z.2 : ℝ) := z.2.2.1
      have upper : (y.2 : ℝ) ≤ 1 := y.2.2.2
      exact le_antisymm (lower.trans h.le) upper
    · rintro ⟨x, rfl⟩
      exact ⟨⟨_, rfl⟩, ⟨(x, ⊥), rfl⟩⟩
  · intro h
    exact h.false (0 : EuclideanSpace ℝ (Fin 0))
  · use (interval 0 2).inclIn (0 : EuclideanSpace ℝ (Fin 0))
    rw [← (interval 0 2).range_union]
    exact Set.mem_union_left _ (Set.mem_range_self _)

theorem boundary_eq_empty_of_isEmpty {m : ℕ} {S : BordismStructure.{0} m}
    {X Z : ClosedStarManifold S.slice} (C : StarCobordism S X Z)
    [IsEmpty X.carrier] [IsEmpty Z.carrier] : (𝓑 m).boundary C.W = ∅ := by
  rw [← C.range_union, Set.union_empty_iff]
  exact ⟨Set.range_eq_empty _, Set.range_eq_empty _⟩

end SegalSurgeryEnds
