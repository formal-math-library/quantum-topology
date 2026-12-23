/-
Perturbations for skein-valued counts and families without parameters.
-/
import Canon.Lemmas.BareCurves.Approached
import Canon.Lemmas.BareCurves.Domains.FamilyApproach
import Canon.Lemmas.BareCurves.Value.Basic
import Canon.Lemmas.BareCurves.Value.Weight
import Canon.Lemmas.FurtherProofs.SkeinCount.ConstantPerturbation

/-!
# Perturbations and families without parameters

A perturbation in the sense of `SkeinCount.Perturbation` is a family without parameters.  Conversely
a family of tamed structures with compact support is such a perturbation, when it is given up at the
maps that no nearly holomorphic maps approach.

## Main definitions

* `BareCurves.StaticFamily.ofPerturbation`: the perturbation as a family.
* `BareCurves.StaticFamily.restrict`: the family, given up at the maps that are not approached.
* `BareCurves.StaticFamily.toPerturbation`: the family as a perturbation.

## Main result

* `BareCurves.StaticFamily.exists_perm_restrict_eq`: isomorphic maps have the same branches.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves.StaticFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}
  {L : Set X}

/-- A perturbation as a family without parameters. -/
def ofPerturbation [T2Space X] (Λ : Perturbation σ J L) : StaticFamily σ J L where
  number := Λ.number
  number_pos := Λ.number_pos
  branch _ := Λ.branch
  comp_self _ u k p := (Λ.isTamed_branch u k p).comp_self
  contMDiff _ := Λ.contMDiff
  exists_support := by
    obtain ⟨K, hK, hKL, h⟩ := Λ.exists_support
    exact ⟨K, hK.isClosed, hKL, fun _ => h⟩
  continuity _ u P O hO hPO K _ ε hε := by
    have h : ∀ᶠ q in nearly σ J u P, ∃ π : Equiv.Perm (Fin Λ.number), ∀ k, ∀ p ∉ O, ∀ x,
        IsWithin σ J ε x (Λ.branch q.1 (π k) (q.2 p) x) (Λ.branch u k p x) :=
      (eventually_inf_principal.2 (Λ.continuity u P O hO hPO ε hε)).filter_mono
        (inf_le_inf_right _ (BareMap.exactApproach_le_approach P))
    exact (tendsto_snd.eventually h).mono fun q ⟨π, hπ⟩ => ⟨π, fun k p hp x _ => hπ k p hp x⟩

open Classical in
/-- The family `Λ` at the maps that nearly holomorphic maps approach, and `J` at the others. -/
def restrict (Λ : StaticFamily σ J L) (hJ : IsAlmostComplexStructure J) : StaticFamily σ J L where
  number := Λ.number
  number_pos := Λ.number_pos
  branch _ u := if IsApproached σ J u then Λ.branch () u else fun _ _ => J
  comp_self _ u k p x := by
    split_ifs
    exacts [Λ.comp_self () u k p x, hJ.comp_self x]
  contMDiff _ u k := by
    split_ifs
    exacts [Λ.contMDiff () u k, hJ.contMDiff.comp contMDiff_snd]
  exists_support := by
    obtain ⟨K, hK, hKL, h⟩ := Λ.exists_support
    refine ⟨K, hK, hKL, fun _ u k p x hx => ?_⟩
    split_ifs
    exacts [h () u k p x hx, rfl]
  continuity _ u P O hO hPO K hK ε hε := by
    by_cases hu : IsApproached σ J u
    · have h : ∀ᶠ q in 𝓝 () ×ˢ nearly σ J u P, IsApproached σ J q.2.1 :=
        tendsto_snd.eventually (eventually_inf_principal.2
          (.of_forall fun _ => BareMap.IsNearlyHolomorphic.isApproached))
      filter_upwards [Λ.continuity () u P O hO hPO K hK ε hε, h] with q hq hqu
      simpa only [if_pos hu, if_pos hqu] using hq
    · rw [not_neBot.1 (not_exists.1 hu P), prod_bot]
      exact eventually_bot

/-- At the maps that are approached the restriction has the branches of `Λ`. -/
theorem branch_restrict (Λ : StaticFamily σ J L) {u : BareMap L} (hu : IsApproached σ J u)
    (hJ : IsAlmostComplexStructure J) : (Λ.restrict hJ).branch () u = Λ.branch () u := if_pos hu

/-- The family `Λ` and its restriction are `J` at the same points of `X`. -/
theorem restrict_eq {Λ : StaticFamily σ J L} {x : X} (h : ∀ u k p, Λ.branch () u k p x = J x)
    (hJ : IsAlmostComplexStructure J) (u k p) : (Λ.restrict hJ).branch () u k p x = J x := by
  simp only [restrict]
  split_ifs
  exacts [h u k p, rfl]

/-- **Isomorphic maps have the same branches.** -/
theorem exists_perm_restrict_eq (Λ : StaticFamily σ J L) (hσ : σ.IsTamed J)
    (hK : ∃ K, IsCompact K ∧ Disjoint K L ∧ ∀ u k p, ∀ x ∉ K, Λ.branch () u k p x = J x)
    {u v : BareMap L} {e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier}
    (he : BorderedRiemannSurface.IsBiholomorphism e) (h : v.toFun ∘ e = u.toFun) :
    ∃ π : Equiv.Perm (Fin Λ.number), ∀ k p x,
      (Λ.restrict hσ.toIsAlmostComplexStructure).branch () v (π k) (e p) x =
        (Λ.restrict hσ.toIsAlmostComplexStructure).branch () u k p x := by
  by_cases hu : IsApproached σ J u
  · obtain ⟨K, hK, -, hΛ⟩ := hK
    obtain ⟨π, hπ⟩ := Λ.exists_perm_branch_eq (t := ()) hσ hu he h hK
    refine ⟨π, fun k p x => ?_⟩
    simp only [restrict, if_pos hu, if_pos (hu.of_isBiholomorphism he h)]
    by_cases hx : x ∈ K
    · exact hπ k p x hx
    · rw [hΛ _ _ _ x hx, hΛ _ _ _ x hx]
  · have hv : ¬ IsApproached σ J v := fun hv => hu <| hv.of_isBiholomorphism he.symm <| by
      rw [← h]
      exact funext fun p => congrArg v.toFun (e.apply_symm_apply p)
    exact ⟨1, fun k p x => by simp only [restrict, if_neg hu, if_neg hv]⟩

/-- The restriction of a small family is small. -/
theorem isSmall_restrict {Λ : StaticFamily σ J L} (hσ : σ.IsTamed J) {ε : ℝ} (h : Λ.IsSmall ε) :
    (Λ.restrict hσ.toIsAlmostComplexStructure).IsSmall ε := fun _ u k p x => by
  simp only [restrict]
  split_ifs
  exacts [h () u k p x, isWithin_self hσ ε x (J x)]

/-- Solutions are approached. -/
theorem isApproached_of_isHolomorphic {Λ : StaticFamily σ J L} (hσ : σ.IsTamed J) {u : BareMap L}
    {k : Fin Λ.number}
    (hu : u.IsHolomorphic ((Λ.restrict hσ.toIsAlmostComplexStructure).branch () u k)) :
    IsApproached σ J u := by
  by_contra h
  simp only [restrict, if_neg h] at hu
  exact h (isNearlyHolomorphic_of_isWithin hσ le_rfl (by norm_num)
    (fun p v w => by rw [zero_mul]; positivity) hu (fun p => hσ.comp_self _)
      fun p => isWithin_self hσ 0 _ _).isApproached

/-- The solutions that are approached keep their weights. -/
theorem hasWeight_restrict {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
    {o : Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
    {Λ : StaticFamily σ J (range i)} {u : BareMap (range i)} {w : ℚ}
    (h : HasWeight closes Λ () u w) (hu : IsApproached σ J u)
    (hJ : IsAlmostComplexStructure J) : HasWeight closes (Λ.restrict hJ) () u w := by
  obtain ⟨J', ε, h1, h2, h3, rfl⟩ := h
  obtain ⟨h1, O, huO, hO, h4⟩ := isFrozenNear_iff.1 h1
  refine ⟨J', ε, isFrozenNear_iff.2 ⟨?_, {v ∈ O | IsApproached σ J v}, ⟨huO, hu⟩, fun v hv P => ?_,
    fun v hv => ?_⟩, ?_, ?_, ?_⟩
  · rwa [Λ.branch_restrict hu hJ]
  · filter_upwards [hO v hv.1 P, mem_inf_of_right (mem_principal_self _)] with q hq hq'
    exact ⟨hq, hq'.isApproached⟩
  · rw [Λ.branch_restrict hu hJ, Λ.branch_restrict hv.2 hJ]
    exact h4 v hv.1
  · rwa [Λ.branch_restrict hu hJ]
  · rwa [Λ.branch_restrict hu hJ]
  · rw [Λ.branch_restrict hu hJ]
    rfl

variable [FiniteDimensional ℝ E]

/-- **A family of tamed structures with compact support** as a perturbation: it is given up at the
maps that no nearly holomorphic maps approach. -/
def toPerturbation (Λ : StaticFamily σ J L) (hσ : σ.IsTamed J)
    (ht : ∀ u k p x, ∀ v ≠ 0, 0 < σ.toFun x ![v, Λ.branch () u k p x v])
    (hK : ∃ K, IsCompact K ∧ Disjoint K L ∧ ∀ u k p, ∀ x ∉ K, Λ.branch () u k p x = J x) :
    Perturbation σ J L where
  isTamed := hσ
  number := (Λ.restrict hσ.toIsAlmostComplexStructure).number
  number_pos := (Λ.restrict hσ.toIsAlmostComplexStructure).number_pos
  branch := (Λ.restrict hσ.toIsAlmostComplexStructure).branch ()
  contMDiff := (Λ.restrict hσ.toIsAlmostComplexStructure).contMDiff ()
  isTamed_branch u k p := by
    simp only [restrict]
    split_ifs
    exacts [⟨⟨Λ.comp_self () u k p,
      (Λ.contMDiff () u k).comp (contMDiff_const.prodMk contMDiff_id)⟩, ht u k p⟩, hσ]
  exists_support := by
    obtain ⟨K, hK, hKL, hΛ⟩ := hK
    exact ⟨K, hK, hKL, fun u k p x hx => restrict_eq (fun u k p => hΛ u k p x hx) _ u k p⟩
  branch_isomorphic _ _ _ := exists_perm_restrict_eq Λ hσ hK
  continuity u P O hO hPO ε hε := by
    obtain ⟨K, hK, -, hΛ⟩ := hK
    have h1 : Tendsto (fun q => ((), q)) (u.approach P ⊓ 𝓟 {q | IsNearlyHolomorphic σ J q.1})
        (𝓝 () ×ˢ (u.approach P ⊓ 𝓟 {q | IsNearlyHolomorphic σ J q.1})) :=
      tendsto_const_nhds.prodMk tendsto_id
    refine (eventually_inf_principal.1 (h1.eventually
      ((Λ.restrict hσ.toIsAlmostComplexStructure).eventually_approach (t := ())
        hσ.toIsAlmostComplexStructure hσ u P hO hPO hK hε))).mono fun q h hq => ?_
    obtain ⟨π, hπ⟩ := h hq
    refine ⟨π, fun k p hp x => ?_⟩
    by_cases hx : x ∈ K
    · exact hπ k p hp x hx
    · rw [restrict_eq fun u k p => hΛ u k p x hx, restrict_eq fun u k p => hΛ u k p x hx]
      exact isWithin_self hσ ε x (J x)

end BareCurves.StaticFamily

end
