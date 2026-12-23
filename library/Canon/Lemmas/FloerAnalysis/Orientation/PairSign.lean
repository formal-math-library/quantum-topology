/-
Orientations of operators on the strip beside a fixed one.
-/
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.BlockSignSystem
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.StripModel
import Canon.Lemmas.FloerAnalysis.Orientation.ProductSign
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.JoinedTangent

/-!
# Signs of pairs of operators

Two Cauchy-Riemann operators on the strip side by side are one operator in the sum of the fibres,
and their framings side by side frame it.  If the first operator with its framing is fixed, relative
signs and signs of transport are those of the second one.  So an orientation of the pairs is one of
the second operators.

## Main definitions

* `FloerAnalysis.Orientation.pairPotential`: two potentials side by side.
* `FloerAnalysis.Orientation.pairBorder`: two borders side by side.

## Main results

* `FloerAnalysis.Orientation.relSign_prod_right`: a framing of the first factor in front does not
  change relative signs.
* `FloerAnalysis.Orientation.transportSign_pairBorder`: nor signs of transport.
* `FloerAnalysis.Orientation.IsModelSign.pair`: an orientation of the pairs.
-/

open Set SingularInstanton HeegaardFloer FarFloer.Signs SeidelSmith
open scoped ContDiff

noncomputable section

namespace FloerAnalysis.Orientation

section Level

variable {U U' T T' : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup U'] [Module ℝ U']
  [AddCommGroup T] [Module ℝ T] [AddCommGroup T'] [Module ℝ T']
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {D : U → T}
  {U0' : Submodule ℝ U'} {T0' : Submodule ℝ T'} {Q0' : Set (U' → ℝ)} {D' : U' → T'}

/-- **A framing of the first factor in front** does not change the relative sign of two framings of
the second one. -/
theorem relSign_prod_right (hD : IsLinearMap ℝ fun u : U0 => D u)
    (hD' : IsLinearMap ℝ fun u : U0' => D' u) (h0' : (fun _ => (0 : ℝ)) ∈ Q0')
    {b : Border U T} {f g : Border U' T'} (hb : b.IsFraming D U0 T0 Q0)
    (hf : f.IsFraming D' U0' T0' Q0') (hg : g.IsFraming D' U0' T0' Q0') :
    relSign (fun p : U × U' => (D p.1, D' p.2)) (U0.prod U0' : Set (U × U')) (T0.prod T0')
        (prodForms Q0 Q0') ((inlBorder b).append (inrBorder f))
        ((inlBorder b).append (inrBorder g)) =
      relSign D' (U0' : Set U') T0' Q0' f g := by
  have hlin := isLinearMap_prod hD hD'
  have hz : (fun _ => (0 : ℝ)) ∈ prodForms Q0 Q0' := .inr ⟨_, h0', rfl⟩
  -- added unknowns and equations stand at the end
  have key {f : Border U' T'} (hf : f.IsFraming D' U0' T0' Q0') (a : ℕ) :
      relSign (fun p : U × U' => (D p.1, D' p.2)) (U0.prod U0' : Set (U × U')) (T0.prod T0')
        (prodForms Q0 Q0') ((inlBorder b).append (inrBorder (stabilise f a)))
        ((inlBorder b).append (inrBorder f)) = 1 := by
    have h1 := isFraming_prod hb hf
    have h2 := isFraming_prod hb (isFraming_stabilise h0' hf a)
    have h3 := isFraming_stabilise hz h1 a
    have e1 := FarTopology.InstantonClosed.relSign_append_assoc hlin h3
    rw [inrBorder_stabilise] at h2 ⊢
    rw [← relSign_trans hlin h2 h3 h1, relSign_stabilise hlin hz h1 a, relSign_comm hlin]
    exact (mul_one _).trans e1
  have hF := isFraming_stabilise h0' hf g.m
  have hG := isFraming_stabilise h0' hg f.m
  have e := FarTopology.InstantonClosed.relSign_append_prod hD hD' hb hb hF hG rfl
    (by rw [(stabilise_level _ _).1, (stabilise_level _ _).1, add_comm])
  rw [relSign_self hb U0.zero_mem T0.zero_mem hD.map_zero, one_mul,
    ← relSign_trans hD' hF hf hG, ← relSign_trans hD' hf hg hG, relSign_comm hD' (f := g),
    relSign_stabilise hD' h0' hf, relSign_stabilise hD' h0' hg, one_mul, mul_one] at e
  rw [← relSign_trans hlin (isFraming_prod hb hf) (isFraming_prod hb hF) (isFraming_prod hb hg),
    ← relSign_trans hlin (isFraming_prod hb hF) (isFraming_prod hb hG) (isFraming_prod hb hg),
    relSign_comm hlin, key hf, key hg, one_mul, mul_one]
  exact e

end Level

variable {d n : ℕ}

/-- Two sections side by side. -/
def joinSections (d n : ℕ) :
    ((ℝ × ℝ → Fin d → ℂ) × (ℝ × ℝ → Fin n → ℂ)) →ₗ[ℝ] (ℝ × ℝ → Fin (d + n) → ℂ) :=
  ((joinSplitting d n).inl.toLinearMap.compLeft (ℝ × ℝ)).coprod
    ((joinSplitting d n).inr.toLinearMap.compLeft (ℝ × ℝ))

/-- The two parts of a section. -/
def splitSection (d n : ℕ) :
    (ℝ × ℝ → Fin (d + n) → ℂ) →ₗ[ℝ] ((ℝ × ℝ → Fin d → ℂ) × (ℝ × ℝ → Fin n → ℂ)) :=
  ((joinSplitting d n).fst.toLinearMap.compLeft (ℝ × ℝ)).prod
    ((joinSplitting d n).snd.toLinearMap.compLeft (ℝ × ℝ))

/-- Two potentials side by side. -/
def pairPotential (S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (S : ℝ × ℝ → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) (p : ℝ × ℝ) :
    (Fin (d + n) → ℂ) →L[ℝ] (Fin (d + n) → ℂ) :=
  blockMap (joinSplitting d n) (S' p) (S p)

/-- Two borders side by side. -/
def pairBorder (f' : StripBorder d) (f : StripBorder n) : StripBorder (d + n) :=
  carryBorder (joinSections d n) (splitSection d n) ((inlBorder f').append (inrBorder f))

/-- The parts of two sections side by side. -/
theorem splitSection_joinSections (u : (ℝ × ℝ → Fin d → ℂ) × (ℝ × ℝ → Fin n → ℂ)) :
    splitSection d n (joinSections d n u) = u :=
  Prod.ext (funext fun p => by simp [splitSection, joinSections])
    (funext fun p => by simp [splitSection, joinSections])

/-- The parts of a section side by side. -/
theorem joinSections_splitSection (w : ℝ × ℝ → Fin (d + n) → ℂ) :
    joinSections d n (splitSection d n w) = w :=
  funext fun p => (joinSplitting d n).inl_add_inr (w p)

variable {S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {S : ℝ × ℝ → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)}

/-- The operator of two potentials side by side is the product of the operators. -/
theorem isStabilisedMap_pair (S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (S : ℝ × ℝ → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) :
    IsStabilisedMap (fun u : (ℝ × ℝ → Fin d → ℂ) × (ℝ × ℝ → Fin n → ℂ) =>
        (modelOperator S' u.1, modelOperator S u.2)) (modelOperator (pairPotential S' S))
      ((sectionSubmodule d).prod (sectionSubmodule n))
      ((targetSubmodule d).prod (targetSubmodule n)) (sectionSubmodule (d + n))
      (targetSubmodule (d + n)) (joinSections d n) (splitSection d n) (joinSections d n)
      (splitSection d n) := by
  have hA : ∀ p ∈ strip, Gauge.mulI (d + n) =
      blockMap (joinSplitting d n) (Gauge.mulI d) (Gauge.mulI n) :=
    fun _ _ => (blockMap_mulI _).symm
  have hmap (u) (hu : u ∈ sectionSubmodule (d + n)) :
      splitSection d n (modelOperator (pairPotential S' S) u) =
        (modelOperator S' (splitSection d n u).1, modelOperator S (splitSection d n u).2) := by
    refine Prod.ext ?_ ?_
    · exact (fieldOperator_comp (joinSplitting d n).fst
        (fun p hp v => by rw [hA p hp, fst_blockMap])
        (fun p hp v => fst_blockMap _ _ _ _) hu.1.2.1).symm
    · exact (fieldOperator_comp (joinSplitting d n).snd
        (fun p hp v => by rw [hA p hp, snd_blockMap])
        (fun p hp v => snd_blockMap _ _ _ _) hu.1.2.1).symm
  have hincl (u : (ℝ × ℝ → Fin d → ℂ) × (ℝ × ℝ → Fin n → ℂ))
      (hu : u ∈ (sectionSubmodule d).prod (sectionSubmodule n)) :
      joinSections d n u ∈ sectionSubmodule (d + n) :=
    (sectionSubmodule (d + n)).add_mem
      (comp_mem_stripSections _ (fun _ hv => (joinSplitting d n).inl_mem_realVectors hv) hu.1)
      (comp_mem_stripSections _ (fun _ hv => (joinSplitting d n).inr_mem_realVectors hv) hu.2)
  exact
    { isLinearMap := isLinearMap_fieldOperator _ _
      incl_mem := hincl
      proj_mem := fun u hu => ⟨comp_mem_stripSections _
        (fun _ hv => ((joinSplitting d n).fst_snd_mem_realVectors hv).1) hu,
        comp_mem_stripSections _
          (fun _ hv => ((joinSplitting d n).fst_snd_mem_realVectors hv).2) hu⟩
      inclTarget_mem := fun f hf => (targetSubmodule (d + n)).add_mem
        (comp_mem_stripTargets (joinSplitting d n).inl hf.1)
        (comp_mem_stripTargets (joinSplitting d n).inr hf.2)
      projTarget_mem := fun f hf => ⟨comp_mem_stripTargets (joinSplitting d n).fst hf,
        comp_mem_stripTargets (joinSplitting d n).snd hf⟩
      proj_incl := fun u _ => splitSection_joinSections u
      projTarget_incl := fun f _ => splitSection_joinSections f
      map_incl := fun u hu => by
        rw [← joinSections_splitSection (modelOperator _ (joinSections d n u)), hmap _ (hincl u hu),
          splitSection_joinSections]
      projTarget_map := hmap
      complement := fun f _ hf0 => by
        have h0 : f = 0 := by rw [← joinSections_splitSection f, hf0, map_zero]
        subst h0
        refine ⟨0, ⟨zero_mem _, map_zero _,
          (isLinearMap_fieldOperator (fun _ => Gauge.mulI (d + n)) (pairPotential S' S)).map_zero⟩,
          fun w hw => ?_⟩
        rw [← joinSections_splitSection w, hw.2.1, map_zero] }

/-- Forms of the parts are forms. -/
theorem split_mem_stripForms {l : (ℝ × ℝ → Fin d → ℂ) × (ℝ × ℝ → Fin n → ℂ) → ℝ}
    (hl : l ∈ prodForms (stripForms d) (stripForms n)) :
    (fun u => l (splitSection d n u)) ∈ stripForms (d + n) := by
  obtain ⟨_, ⟨p, ℓ, hp, rfl⟩, rfl⟩ | ⟨_, ⟨p, ℓ, hp, rfl⟩, rfl⟩ := hl
  · exact ⟨p, ℓ.comp (joinSplitting d n).fst, hp, rfl⟩
  · exact ⟨p, ℓ.comp (joinSplitting d n).snd, hp, rfl⟩

/-- Two framings side by side frame the operator of both potentials. -/
theorem isModelFraming_pairBorder {f' : StripBorder d} {f : StripBorder n}
    (hf' : IsModelFraming f' S') (hf : IsModelFraming f S) :
    IsModelFraming (pairBorder f' f) (pairPotential S' S) :=
  (isStabilisedMap_pair S' S).isFraming_transport (fun _ => split_mem_stripForms)
    (isFraming_prod (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
      (U0' := sectionSubmodule n) (T0' := targetSubmodule n) hf' hf)

/-- A framing of the first potential in front does not change relative signs. -/
theorem modelRelSign_pairBorder {f' : StripBorder d} {f g : StripBorder n}
    (hf' : IsModelFraming f' S') (hf : IsModelFraming f S) (hg : IsModelFraming g S) :
    modelRelSign (pairPotential S' S) (pairBorder f' f) (pairBorder f' g) =
      modelRelSign S f g := by
  have h := fun {f : StripBorder n} (hf : IsModelFraming f S) =>
    isFraming_prod (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
      (U0' := sectionSubmodule n) (T0' := targetSubmodule n) hf' hf
  have hl := isLinearMap_fieldOperator (fun _ => Gauge.mulI d) S'
  have hl' := isLinearMap_fieldOperator (fun _ => Gauge.mulI n) S
  refine ((isStabilisedMap_pair S' S).relSign_transport (fun _ => split_mem_stripForms)
    (isLinearMap_prod hl hl') (h hf) (h hg)).trans ?_
  exact relSign_prod_right hl hl' zero_mem_stripForms hf' hf hg

variable {a' b' : Fin d → ℝ} {a b : Fin n → ℝ}

/-- The diagonal terms split. -/
theorem diagI_append (a' : Fin d → ℝ) (a : Fin n → ℝ) :
    diagI (Fin.append a' a) = blockMap (joinSplitting d n) (diagI a') (diagI a) := by
  ext z k
  obtain ⟨v, rfl⟩ := (joinEquiv d n).surjective z
  rw [blockMap_join]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;> simp [diagI, CR.diagTerm_apply]

/-- Generic angles side by side are generic. -/
theorem IsGeneric.append (ha' : IsGeneric a') (ha : IsGeneric a) : IsGeneric (Fin.append a' a) :=
  fun k => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · simpa using ha' i
    · simpa using ha i

/-- Limits at an end side by side. -/
theorem EndLimit.pair {l' : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {l : ℝ → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)} {σ : ℤˣ} (h' : EndLimit S' l' σ)
    (h : EndLimit S l σ) :
    EndLimit (pairPotential S' S) (fun s => blockMap (joinSplitting d n) (l' s) (l s)) σ :=
  (h'.prodMk h).comp_contDiff (Φ := joinBlock d n) (joinBlock d n).contDiff

/-- Two potentials side by side are a potential. -/
theorem IsPotential.pair (hS' : IsPotential a' b' S') (hS : IsPotential a b S) :
    IsPotential (Fin.append a' a) (Fin.append b' b) (pairPotential S' S) := by
  have h0 : ContDiffOn ℝ ∞ (pairPotential S' S) strip := by
    have := (joinBlock d n).contDiff.comp_contDiffOn (hS'.contDiffOn.prodMk hS.contDiffOn)
    exact this
  have h1 := hS'.endLimit_left.pair hS.endLimit_left
  have h2 := hS'.endLimit_right.pair hS.endLimit_right
  simp only [← diagI_append] at h1 h2
  exact isPotential_of_endLimits h0 h1 h2

/-- Side by side with a fixed potential, families stay uniformly continuous. -/
theorem IsSupContinuous.pair {P : Type*} [TopologicalSpace P]
    {S : P → ℝ × ℝ → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)} {K : Set P} (h : IsSupContinuous S K)
    (S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    IsSupContinuous (fun τ => pairPotential S' (S τ)) K := by
  intro τ₀ hτ₀ ε hε
  set C := ‖(joinSplitting d n).inr‖ * ‖(joinSplitting d n).snd‖
  have hC : 0 < C + 1 := by positivity
  filter_upwards [h τ₀ hτ₀ (ε / (C + 1)) (by positivity)] with τ hτ p hp
  calc ‖pairPotential S' (S τ) p - pairPotential S' (S τ₀) p‖
      = ‖(joinSplitting d n).inr.comp ((S τ p - S τ₀ p).comp (joinSplitting d n).snd)‖ := by
        simp only [pairPotential, blockMap, add_sub_add_left_eq_sub, ContinuousLinearMap.comp_sub,
          ContinuousLinearMap.sub_comp]
    _ ≤ ‖(joinSplitting d n).inr‖ * (‖S τ p - S τ₀ p‖ * ‖(joinSplitting d n).snd‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ = C * ‖S τ p - S τ₀ p‖ := by ring
    _ ≤ (C + 1) * (ε / (C + 1)) := by
        gcongr
        · linarith
        · exact hτ p hp
    _ = ε := by field_simp

/-- **Transport side by side with a fixed operator**: the sign is the same. -/
theorem transportSign_pairBorder (ha' : IsGeneric a') (hb' : IsGeneric b') (ha : IsGeneric a)
    (hb : IsGeneric b) (hS' : IsPotential a' b' S') {f' : StripBorder d}
    (hf' : IsModelFraming f' S') {S : ℝ → ℝ × ℝ → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)}
    (hS : ∀ τ ∈ Icc (0 : ℝ) 1, IsPotential a b (S τ)) (hc : IsSupContinuous S (Icc 0 1))
    {f g : StripBorder n} (hf : IsModelFraming f (S 0)) (hg : IsModelFraming g (S 1)) {σ : ℤ}
    (hσ : TransportSign (fun τ => modelOperator (S τ)) (stripSections n) (stripTargets n)
      (stripForms n) f g σ) :
    TransportSign (fun τ => modelOperator (pairPotential S' (S τ))) (stripSections (d + n))
      (stripTargets (d + n)) (stripForms (d + n)) (pairBorder f' f) (pairBorder f' g) σ := by
  have hM := stripModel (d + n)
  have hA := ha'.append ha
  have hB := hb'.append hb
  have hp := fun τ hτ => hS'.pair (hS τ hτ)
  have hR := fun τ hτ => hM.realises _ _ _ hA hB (hp τ hτ)
  have hL := fun τ hτ => hM.isFredholm _ _ _ hA hB (hp τ hτ)
  have hLc := hM.continuousOn _ _ _ _ hA hB hp (hc.pair S')
  obtain ⟨-, N, r, w, h0, h1, hm, hfr, -, rfl⟩ := hσ
  have hr := mem_Icc_of_subdivision h0 h1 hm
  have hsub (k : Fin (N + 1)) : Icc (r k.castSucc) (r k.succ) ⊆ Icc 0 1 :=
    Icc_subset_Icc (hr _).1 (hr _).2
  have hle (k : Fin (N + 1)) : r k.castSucc ≤ r k.succ := (hm k.castSucc_lt_succ).le
  have hfr' := fun k τ hτ => isModelFraming_pairBorder hf' (hfr k τ hτ)
  refine ⟨fun τ hτ => (realisation (d + n)).isLinearOn (hR τ hτ), N, r,
    fun k => pairBorder f' (w k), h0, h1, hm, hfr',
    fun k v hv y => (realisation (d + n)).continuousOn_solve (fun τ hτ => hR τ (hsub k hτ))
      (fun τ hτ => hL τ (hsub k hτ)) (hLc.mono (hsub k)) (hfr' k) v hv y, ?_⟩
  refine congrArg₂ _ (congrArg₂ _ ?_ (Finset.prod_congr rfl fun k _ => ?_)) ?_
  · exact modelRelSign_pairBorder hf' hf (hfr 0 0 ⟨h0.le, (hr _).1⟩)
  · exact modelRelSign_pairBorder hf' (hfr k.castSucc _ ⟨hle k.castSucc, le_rfl⟩)
      (hfr k.succ _ ⟨le_rfl, hle k.succ⟩)
  · exact modelRelSign_pairBorder hf' (hfr (Fin.last N) 1 ⟨(hr _).2, h1.ge⟩) hg

/-- **Orientations side by side with a fixed operator** are orientations of the second one. -/
theorem IsModelSign.pair (ha' : IsGeneric a') (hb' : IsGeneric b') (ha : IsGeneric a)
    (hb : IsGeneric b) (hS' : IsPotential a' b' S') {f' : StripBorder d}
    (hf' : IsModelFraming f' S')
    {sgn : (ℝ × ℝ → (Fin (d + n) → ℂ) →L[ℝ] (Fin (d + n) → ℂ)) → StripBorder (d + n) → ℤ}
    (h : IsModelSign (Fin.append a' a) (Fin.append b' b) sgn) :
    IsModelSign a b fun S f => sgn (pairPotential S' S) (pairBorder f' f) where
  eq_one_or S f hS hf := h.eq_one_or _ _ (hS'.pair hS) (isModelFraming_pairBorder hf' hf)
  mul_relSign S f g hS hf hg := by
    rw [h.mul_relSign _ _ _ (hS'.pair hS) (isModelFraming_pairBorder hf' hf)
      (isModelFraming_pairBorder hf' hg), modelRelSign_pairBorder hf' hf hg]
  transport S f g σ hS hc hf hg hσ := h.transport (fun τ => pairPotential S' (S τ)) _ _ σ
    (fun τ hτ => hS'.pair (hS τ hτ)) (hc.pair S') (isModelFraming_pairBorder hf' hf)
    (isModelFraming_pairBorder hf' hg)
    (transportSign_pairBorder ha' hb' ha hb hS' hf' hS hc hf hg hσ)

end FloerAnalysis.Orientation
