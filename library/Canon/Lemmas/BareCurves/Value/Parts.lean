/-
The parts of a bare map in an open and closed set and in its complement.
-/
import Canon.Lemmas.BareCurves.CloseClass
import Canon.Lemmas.BareCurves.Family
import Canon.Lemmas.BareCurves.Part
import Canon.Lemmas.FurtherProofs.OoguriVafa.HolomorphicFunction
import Canon.Lemmas.FurtherProofs.SkeinCount.BareMap
import Canon.Lemmas.FurtherProofs.SkeinCount.BareSum
import Canon.Lemmas.FurtherProofs.SkeinCount.HolomorphicMaps

/-!
# The parts of bare maps in an open and closed set

A bare map is the disjoint union of its parts in an open and closed set and in the complement.  The
bare maps near a given one consist of bare maps near its parts.

## Main definition

* `BareCurves.partIn u hU`: the part of the bare map `u` in the open and closed set `U`.

## Main results

* `BareCurves.isIsomorphic_sum_part`: a bare map is the disjoint union of its parts.
* `BareCurves.eventually_partIn`: the parts of the bare maps near a given one.
-/

open Filter Function Manifold Set SkeinCount Topology TopologicalSpace
open BorderedRiemannSurface (IsHolomorphic)
open scoped ContDiff

noncomputable section

namespace BareCurves

attribute [local instance] StatementNotions.OpenModuli.borderedRiemannSurface_opens

/-- A map of a disjoint union is holomorphic if it is so on both parts. -/
theorem isHolomorphic_sumElim {S T R : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [TopologicalSpace T]
    [ChartedSpace (EuclideanHalfSpace 2) T] [TopologicalSpace R]
    [ChartedSpace (EuclideanHalfSpace 2) R] {f : S → R} {g : T → R} (hf : IsHolomorphic f)
    (hg : IsHolomorphic g) : IsHolomorphic (Sum.elim f g) := by
  refine ⟨hf.1.sumElim hg.1, fun e he e' he' => ?_⟩
  rcases ChartedSpace.mem_atlas_sum he with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
  · exact hf.2 c hc e' he'
  · exact hg.2 c hc e' he'

/-- A map that is holomorphic on an open set is so on the open parts of its open parts. -/
theorem isHolomorphic_coe_coe {S T : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [TopologicalSpace T]
    [ChartedSpace (EuclideanHalfSpace 2) T] {A V : Opens S} {O : Opens A}
    (h : ∀ p ∈ O, p.1 ∈ V) {f : S → T} (hf : IsHolomorphic fun p : V => f p) :
    IsHolomorphic fun p : O => f p.1 := by
  let V' : Opens S := ⟨Subtype.val '' (O : Set A),
    A.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ O.isOpen⟩
  have hV (q : V') : ∃ h : q.1 ∈ A, ⟨q.1, h⟩ ∈ O := by
    obtain ⟨_, p, hp, rfl⟩ := q
    exact ⟨p.2, hp⟩
  have hA : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ fun p : O => (p.1 : S) :=
    (contMDiff_subtype_val (U := A)).comp contMDiff_subtype_val
  let d : O ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ V' :=
    { toFun p := ⟨p.1, p.1, p.2, rfl⟩
      invFun q := ⟨⟨q.1, (hV q).1⟩, (hV q).2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff _ _).1 hA
      contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff _ _).1
        ((ContMDiff.subtypeVal_comp_iff _ _).1 contMDiff_subtype_val) }
  have h1 : IsHolomorphic d := isHolomorphic_of_coe (isHolomorphic_comp_coe
    (isHolomorphic_comp_coe BorderedRiemannSurface.isBiholomorphism_refl.1 A) O)
  have h2 : V' ≤ V := by
    rintro _ ⟨p, hp, rfl⟩
    exact h p hp
  exact (isHolomorphic_of_le h2 hf).comp_diffeomorph h1

variable {X : Type} [TopologicalSpace X] {L : Set X}

/-- A bare map is the disjoint union of its parts on an open and closed subset of its domain and on
the complement. -/
theorem isIsomorphic_sum_part (u : BareMap L) {O O' : Opens u.carrier}
    (hO : IsCompl (O : Set u.carrier) O') {hc : IsClosed (O : Set u.carrier)}
    {hc' : IsClosed (O' : Set u.carrier)}
    {h : ∀ p ∈ O, p ∈ (𝓡∂ 2).boundary u.carrier → u.toFun p ∈ L}
    {h' : ∀ p ∈ O', p ∈ (𝓡∂ 2).boundary u.carrier → u.toFun p ∈ L} :
    u.IsIsomorphic ((part u O hc h).sum (part u O' hc' h')) := by
  obtain ⟨Φ, hΦ, -⟩ := Orientation.exists_diffeomorph_sum_halfSpace
    (contMDiff_subtype_val (U := O) (n := ∞)) (contMDiff_subtype_val (U := O'))
    Subtype.val_injective Subtype.val_injective (preserves_val O) (preserves_val O')
    (fun p hp => by rwa [ModelWithCorners.boundary_open] at hp)
    (fun p hp => by rwa [ModelWithCorners.boundary_open] at hp) (by simpa using hO)
  have h1 (O : Opens u.carrier) : IsHolomorphic (Subtype.val : O → u.carrier) :=
    isHolomorphic_comp_coe BorderedRiemannSurface.isBiholomorphism_refl.1 O
  have h2 : BorderedRiemannSurface.IsBiholomorphism Φ :=
    FurtherProofs.OoguriVafa.isBiholomorphism_of_isHolomorphic
      (hΦ ▸ isHolomorphic_sumElim (h1 O) (h1 O'))
  have h3 (q : O ⊕ O') : Sum.elim (fun p : O => u.toFun p) (fun p : O' => u.toFun p) q =
      u.toFun (Φ q) := by
    rw [hΦ]
    rcases q with q | q <;> rfl
  exact ⟨Φ.symm, h2.symm, funext fun p => (h3 _).trans (congrArg u.toFun (Φ.apply_symm_apply p))⟩

/-- The part of the bare map `u` in the open and closed set `U`. -/
def partIn (u : BareMap L) {U : Set X} (hU : IsClopen U) : BareMap L :=
  part u ⟨u.toFun ⁻¹' U, hU.isOpen.preimage u.continuous_toFun⟩
    (hU.isClosed.preimage u.continuous_toFun) fun _ _ hp => u.mapsTo_boundary hp

/-- A bare map is the disjoint union of its parts in an open and closed set and in the
complement. -/
theorem isIsomorphic_sum_partIn (u : BareMap L) {U : Set X} (hU : IsClopen U) :
    u.IsIsomorphic ((partIn u hU).sum (partIn u hU.compl)) :=
  isIsomorphic_sum_part u isCompl_compl

/-- The bare maps near a given one. -/
theorem hasBasis_approach (u : BareMap L) (P : Finset u.carrier) :
    (u.exactApproach P).HasBasis (fun q : Set u.carrier × Set (u.carrier × X) =>
      (IsOpen q.1 ∧ ↑P ⊆ q.1) ∧ IsOpen q.2 ∧ ∀ p, (p, u.toFun p) ∈ q.2)
      fun q => {w | BareMap.IsExactOff q.1 q.2 w.2} := by
  rw [BareMap.exactApproach, ← biInf_prod (f := fun q : Set u.carrier × Set (u.carrier × X) =>
    𝓟 {w : Σ v : BareMap L, u.carrier → v.carrier | BareMap.IsExactOff q.1 q.2 w.2})]
  refine hasBasis_biInf_principal ?_ ⟨(univ, univ), by simp⟩
  rintro ⟨W, V⟩ ⟨hW, hV⟩ ⟨W', V'⟩ ⟨hW', hV'⟩
  refine ⟨(W ∩ W', V ∩ V'), ⟨⟨hW.1.inter hW'.1, subset_inter hW.2 hW'.2⟩, hV.1.inter hV'.1,
    fun p => ⟨hV.2 p, hV'.2 p⟩⟩, fun w hw => ?_, fun w hw => ?_⟩
  · have h := BareMap.IsExactOff.mono hw inter_subset_left
    exact ⟨h.1, fun p hp => (h.2.1 p hp).1, fun q hq => (h.2.2 q hq).imp fun p hp =>
      ⟨hp.1, hp.2.1⟩⟩
  · have h := BareMap.IsExactOff.mono hw inter_subset_right
    exact ⟨h.1, fun p hp => (h.2.1 p hp).2, fun q hq => (h.2.2 q hq).imp fun p hp =>
      ⟨hp.1, hp.2.2⟩⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}

/-- The parts of a nearly holomorphic map are nearly holomorphic. -/
theorem isNearlyHolomorphic_part {L' : Set X} {u : BareMap L} {U : Opens u.carrier}
    {hU : IsClosed (U : Set u.carrier)}
    {h : ∀ p ∈ U, p ∈ (𝓡∂ 2).boundary u.carrier → u.toFun p ∈ L'} (hu : IsNearlyHolomorphic σ J u) :
    IsNearlyHolomorphic σ J (part u U hU h) := by
  refine ⟨hu.1.comp contMDiff_subtype_val, fun p => ?_⟩
  have h1 := mfderiv_part hu.1 p
  have h2 := hu.2 p.1
  rw [← h1] at h2
  exact h2

/-- The parts of a nearly holomorphic map in open and closed sets are nearly holomorphic. -/
theorem isNearlyHolomorphic_partIn {u : BareMap L} (hu : IsNearlyHolomorphic σ J u) {U : Set X}
    (hU : IsClopen U) : IsNearlyHolomorphic σ J (partIn u hU) :=
  isNearlyHolomorphic_part hu

/-- The bare maps near a given one consist of bare maps near its parts. -/
theorem eventually_partIn {u : BareMap L} {U : Set X} (hU : IsClopen U)
    {P : Finset u.carrier} {P' : Finset (partIn u hU).carrier}
    (hP : ∀ p : (partIn u hU).carrier, p ∈ P' ↔ p.1 ∈ P)
    {p : (Σ v : BareMap L, (partIn u hU).carrier → v.carrier) → Prop}
    (h : ∀ᶠ q in nearly σ J (partIn u hU) P', p q) {O : Set u.carrier} (hO : IsOpen O)
    (hPO : ↑P ⊆ O) :
    ∀ᶠ q in nearly σ J u P, ∃ ψ : (partIn u hU).carrier → (partIn q.1 hU).carrier,
      p ⟨partIn q.1 hU, ψ⟩ ∧ ∀ x : (partIn u hU).carrier, x.1 ∉ O → (ψ x).1 = q.2 x.1 := by
  obtain ⟨⟨W, V⟩, ⟨⟨hW, hPW⟩, hV, huV⟩, hWV⟩ :=
    ((hasBasis_approach (partIn u hU) P').inf_principal _).eventually_iff.1 h
  let A : Opens u.carrier := ⟨u.toFun ⁻¹' U, hU.isOpen.preimage u.continuous_toFun⟩
  have hA : IsClosed (A : Set u.carrier) := hU.isClosed.preimage u.continuous_toFun
  obtain ⟨F, hF, hPF, hAF⟩ : ∃ F : Set u.carrier, IsClosed F ∧ (∀ x ∈ P, x ∉ F) ∧
      ∀ x ∈ A, ∃ y ∈ F, y ∈ A := by
    by_cases hA' : (A : Set u.carrier).Nonempty
    · obtain ⟨x, hx⟩ := hA'
      have := u.neBot_punctured x
      obtain ⟨y, hy, hyP⟩ := (infinite_of_mem_nhds x (A.isOpen.mem_nhds hx)).exists_notMem_finset P
      exact ⟨{y}, isClosed_singleton, fun x hx h => hyP (mem_singleton_iff.1 h ▸ hx),
        fun _ _ => ⟨y, rfl, hy⟩⟩
    · exact ⟨∅, isClosed_empty, fun _ _ => notMem_empty _, fun x hx => absurd ⟨x, hx⟩ hA'⟩
  let W₁ : Set u.carrier := (O ∩ ((Subtype.val : A → u.carrier) '' W ∪ (A : Set u.carrier)ᶜ)) \ F
  let V₁ : Set (u.carrier × X) := (Prod.map (Subtype.val : A → u.carrier) id '' V) ∩ {q | q.2 ∈ U} ∪
    {q | q.1 ∉ A ∧ q.2 ∉ U}
  have hW₁ : IsOpen W₁ := (hO.inter ((A.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hW).union
    hA.isOpen_compl)).sdiff hF
  have hPW₁ : ↑P ⊆ W₁ := fun x hx => by
    refine ⟨⟨hPO hx, ?_⟩, hPF x hx⟩
    by_cases hxA : x ∈ A
    · exact .inl ⟨⟨x, hxA⟩, hPW ((hP _).2 hx), rfl⟩
    · exact .inr hxA
  have hV₁ : IsOpen V₁ := by
    refine IsOpen.union (IsOpen.inter ?_ (hU.isOpen.preimage continuous_snd)) ?_
    · exact (A.isOpen.isOpenEmbedding_subtypeVal.isOpenMap.prodMap .id) _ hV
    · exact (hA.isOpen_compl.preimage continuous_fst).inter
        (hU.compl.isOpen.preimage continuous_snd)
  have huV₁ (x : u.carrier) : (x, u.toFun x) ∈ V₁ := by
    by_cases hxA : x ∈ A
    · exact .inl ⟨⟨(⟨x, hxA⟩, u.toFun x), huV ⟨x, hxA⟩, rfl⟩, hxA⟩
    · exact .inr ⟨hxA, hxA⟩
  filter_upwards [inter_mem_inf ((hasBasis_approach u P).mem_of_mem (i := (W₁, V₁))
    ⟨⟨hW₁, hPW₁⟩, hV₁, huV₁⟩) (mem_principal_self _)] with q hq
  obtain ⟨⟨⟨O₁, hWO, hψ, hψ'⟩, h1, h2⟩, hq'⟩ := hq
  have hiff {x : u.carrier} {y : X} (h : (x, y) ∈ V₁) : y ∈ U ↔ x ∈ A := by
    rcases h with ⟨⟨⟨x', y'⟩, -, h⟩, h'⟩ | h
    · exact iff_of_true h' ((show x'.1 = x from congrArg Prod.fst h) ▸ x'.2)
    · exact iff_of_false h.2 h.1
  have hmem {x : A} {y : X} (h : (x.1, y) ∈ V₁) : (x, y) ∈ V := by
    rcases h with ⟨⟨⟨x', y'⟩, h', h⟩, -⟩ | h
    · rwa [← Subtype.ext (congrArg Prod.fst h), ← show y' = y from congrArg Prod.snd h]
    · exact absurd x.2 h.1
  have hex (x : A) : ∃ y : (partIn q.1 hU).carrier, q.1.toFun (q.2 x) ∈ U → y.1 = q.2 x := by
    by_cases h : q.1.toFun (q.2 x) ∈ U
    · exact ⟨⟨q.2 x, h⟩, fun _ => rfl⟩
    · obtain ⟨y, hy, hyA⟩ := hAF x x.2
      exact ⟨⟨q.2 y, (hiff (h1 y fun h => h.2 hy)).2 hyA⟩, fun h' => absurd h' h⟩
  choose ψ hψU using hex
  have hWW {x : A} (hx : x ∉ W) : x.1 ∉ W₁ := fun h => by
    rcases h.1.2 with ⟨x', hx', h⟩ | h
    · exact hx (Subtype.ext h ▸ hx')
    · exact h x.2
  let O₂ : Opens A := ⟨{x | x.1 ∈ O₁ ∧ q.1.toFun (q.2 x) ∈ U}, by
    have h3 := O₁.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _
      (hU.isOpen.preimage (q.1.continuous_toFun.comp hψ.continuous))
    convert h3.preimage (continuous_subtype_val (p := (· ∈ A))) using 1
    ext x
    exact ⟨fun h => ⟨⟨x, h.1⟩, h.2, rfl⟩, fun ⟨y, hy, h⟩ => by
      rw [mem_ofPred_eq, ← h]
      exact ⟨y.2, hy⟩⟩⟩
  have hval : IsOpenEmbedding (Subtype.val : (partIn q.1 hU).carrier → q.1.carrier) :=
    (hU.isOpen.preimage q.1.continuous_toFun).isOpenEmbedding_subtypeVal
  have hO₂ (p : O₂) : (ψ p.1).1 = q.2 p.1 := hψU p.1 p.2.2
  refine ⟨ψ, hWV ⟨⟨⟨O₂, fun x hx => ⟨hWO (hWW hx), (hiff (h1 _ (hWW hx))).2 x.2⟩, ?_, ?_⟩,
    fun x hx => ?_, fun y hy => ?_⟩, isNearlyHolomorphic_partIn hq' hU⟩, fun x hx =>
    hψU x ((hiff (h1 x.1 fun h => hx h.1.1)).2 x.2)⟩
  · have h3 : IsOpenEmbedding fun p : O₂ => (⟨p.1, p.2.1⟩ : O₁) :=
      .of_comp _ O₁.isOpen.isOpenEmbedding_subtypeVal
        (A.isOpen.isOpenEmbedding_subtypeVal.comp O₂.isOpen.isOpenEmbedding_subtypeVal)
    have h4 : (Subtype.val ∘ fun p : O₂ => ψ p) = (fun p : O₁ => q.2 p) ∘ fun p : O₂ =>
      (⟨p.1, p.2.1⟩ : O₁) := funext hO₂
    exact .of_comp _ hval (h4 ▸ hψ.comp h3)
  · refine isHolomorphic_of_coe (f := fun p : O₂ => ψ p) ?_
    simp only [hO₂]
    exact isHolomorphic_coe_coe (O := O₂) (f := q.2) (fun p hp => hp.1) hψ'
  · have h3 : (ψ x).1 = q.2 x.1 := hψU x ((hiff (h1 x.1 (hWW hx))).2 x.2)
    have h4 : (partIn q.1 hU).toFun (ψ x) = q.1.toFun (q.2 x.1) := congrArg q.1.toFun h3
    rw [h4]
    exact hmem (h1 _ (hWW hx))
  · by_cases h : y.1 ∈ q.2 '' W₁ᶜ
    · obtain ⟨x, hx, hxy⟩ := h
      have h3 := h1 x hx
      rw [hxy] at h3
      have hxA := (hiff h3).1 y.2
      exact ⟨⟨x, hxA⟩, by_contra fun h => hy ⟨⟨x, hxA⟩, h, Subtype.ext ((hψU ⟨x, hxA⟩
        (hxy ▸ y.2)).trans hxy)⟩, hmem h3⟩
    · obtain ⟨x, hx, h3⟩ := h2 _ h
      exact ⟨⟨x, (hiff h3).1 y.2⟩, by_contra fun h => hWW h hx, hmem h3⟩

end BareCurves
