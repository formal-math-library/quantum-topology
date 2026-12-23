import Canon.Bridge.Proofs.HigherBord.Smoothing.Partition
import Canon.CobordismSingularities.Structured.Proofs.Extend.Bands
import Mathlib.Analysis.Convex.PartitionOfUnity

/-!
# Smooth approximation of band maps

Families of smooth maps of open sets that are products in the bands blend, by functions of the
parameters alone, to families of the same kind.  Families of subsets of a vector space over a
finite-dimensional base, compact over compact parts of an open subset of it, carry band maps with
a continuous derivative along them.  Where the derivative along the members and the values avoid a
closed condition on the whole segment to a smooth family given near a closed part of the base,
there is a smooth family that agrees with the given one on that part and whose segment from the
old map avoids the condition everywhere.

## Main definitions

* `CobordismSingularities.Extend.BandCoords.IsBandFamily w c O P`: the families.
* `CobordismSingularities.Extend.blendSet`, `blendMap`: their blends.

## Main results

* `CobordismSingularities.Extend.isOpen_setOf_forall_over`: conditions on whole members are open.
* `CobordismSingularities.Extend.isBandFamily_blend`: blends are families of the same kind.
* `CobordismSingularities.Extend.exists_bandApproximation`: the approximation.
-/

open Set Filter Function HigherBord
open scoped ContDiff Topology

noncomputable section

namespace CobordismSingularities.Extend

variable {F V U : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup U] [NormedSpace ℝ U]

omit [NormedSpace ℝ F] [NormedSpace ℝ V] [NormedSpace ℝ U] in
/-- An open condition on the points of a family that is compact over compact sets holds for all
points over an open set of the base. -/
theorem isOpen_setOf_forall_over [LocallyCompactSpace U] {σ : F × V → U} (hσ : Continuous σ)
    {M : Set U} (hM : IsOpen M) {W : Set (F × V)}
    (hW : ∀ K ⊆ M, IsCompact K → IsCompact (W ∩ σ ⁻¹' K)) {C : Set (F × V)}
    (hC : ∀ q ∈ W, q ∈ C → C ∈ 𝓝[W] q) :
    IsOpen {u ∈ M | ∀ q ∈ W, σ q = u → q ∈ C} := by
  refine isOpen_iff_mem_nhds.2 fun u ⟨hu, hall⟩ => ?_
  obtain ⟨K, hK, huK, hKM⟩ := exists_compact_subset hM hu
  have hev : ∀ q ∈ W, q ∈ C → ∃ O, IsOpen O ∧ q ∈ O ∧ O ∩ W ⊆ C := fun q hq hqC =>
    mem_nhdsWithin.1 (hC q hq hqC)
  choose O hO hqO hOC using hev
  let C' : Set (F × V) := ⋃ q, ⋃ hq : q ∈ W, ⋃ hqC : q ∈ C, O q hq hqC
  have hC' : IsOpen C' := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    hO _ _ _
  have hbad : IsCompact ((W ∩ σ ⁻¹' K) \ C') := (hW K hKM hK).diff hC'
  have hnot : u ∉ σ '' ((W ∩ σ ⁻¹' K) \ C') := by
    rintro ⟨q, ⟨⟨hq, -⟩, hqC⟩, rfl⟩
    exact hqC (mem_iUnion.2 ⟨q, mem_iUnion.2 ⟨hq, mem_iUnion.2 ⟨hall q hq rfl, hqO _ _ _⟩⟩⟩)
  filter_upwards [mem_interior_iff_mem_nhds.1 huK,
    (hbad.image hσ).isClosed.isOpen_compl.mem_nhds hnot] with v hvK hv
  refine ⟨hKM hvK, fun q hq hqv => ?_⟩
  by_contra hqC
  refine hv ⟨q, ⟨⟨hq, show σ q ∈ K from hqv ▸ hvK⟩, fun hmem => ?_⟩, hqv⟩
  simp only [C', mem_iUnion] at hmem
  obtain ⟨q', h₁, h₂, h⟩ := hmem
  exact hqC (hOC q' h₁ h₂ ⟨h, hq⟩)

/-- A condition that holds near every point of the segment holds near it on the whole segment. -/
theorem eventually_forall_segment {X : Type*} {l : Filter X} {P : X × ℝ → Prop}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ᶠ z in l ×ˢ 𝓝 s, P z) :
    ∀ᶠ x in l, ∀ s ∈ Icc (0 : ℝ) 1, P (x, s) := by
  obtain ⟨a, ha, b, hb, hab⟩ := Filter.mem_prod_iff.1
    (isCompact_Icc.mem_prod_nhdsSet_of_forall (l := l) (s := {z | P z}) h)
  filter_upwards [ha] with x hx s hs
  exact hab (mk_mem_prod hx (subset_of_mem_nhdsSet hb hs))

/-- The value and the derivative along the member after a projection, with the complementary
projection: injective together exactly when the derivative is injective on the image. -/
def memberJet (Pr : F × V → F →L[ℝ] F) (h : F × V → F) (q : F × V) :
    F × (F →L[ℝ] F × F) :=
  (h q, ((fderiv ℝ (fun y => h (y, q.2)) q.1).comp (Pr q)).prod
    (ContinuousLinearMap.id ℝ F - Pr q))

/-- The derivative along the member of a map differentiable on the product. -/
theorem fderiv_member {h : F × V → F} {q : F × V} (hd : DifferentiableAt ℝ h q) :
    fderiv ℝ (fun y => h (y, q.2)) q.1 =
      (fderiv ℝ h q).comp (ContinuousLinearMap.inl ℝ F V) :=
  (hd.hasFDerivAt.comp q.1 ((hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1))).fderiv

/-- The jet of a smooth map is continuous along the family. -/
theorem continuousWithinAt_memberJet [FiniteDimensional ℝ F] {Pr : F × V → F →L[ℝ] F}
    {h : F × V → F} {O W : Set (F × V)} (hO : IsOpen O) (hh : ContDiffOn ℝ ∞ h O) {q : F × V}
    (hq : q ∈ O) (hPr : ContinuousWithinAt Pr W q) :
    ContinuousWithinAt (memberJet Pr h) W q := by
  have hd : ContinuousAt (fun z => (fderiv ℝ h z).comp (ContinuousLinearMap.inl ℝ F V)) q :=
    ((hh.continuousOn_fderiv_of_isOpen hO (by simp)).continuousAt (hO.mem_nhds hq)).clm_comp
      continuousAt_const
  have he : (fun z => fderiv ℝ (fun y => h (y, z.2)) z.1) =ᶠ[𝓝 q]
      fun z => (fderiv ℝ h z).comp (ContinuousLinearMap.inl ℝ F V) :=
    eventually_of_mem (hO.mem_nhds hq) fun z hz =>
      fderiv_member ((hh.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp))
  have h1 : ContinuousWithinAt
      (fun z => ((fderiv ℝ (fun y => h (y, z.2)) z.1).comp (Pr z),
        ContinuousLinearMap.id ℝ F - Pr z)) W q :=
    ((hd.congr he.symm).continuousWithinAt.clm_comp hPr).prodMk
      (continuousWithinAt_const.sub hPr)
  refine ((hh.continuousOn.continuousAt (hO.mem_nhds hq)).continuousWithinAt).prodMk ?_
  have hL : Continuous fun x : (F →L[ℝ] F) × (F →L[ℝ] F) => x.1.prod x.2 :=
    (ContinuousLinearMap.prodₗᵢ ℝ).continuous
  exact hL.continuousAt.comp_continuousWithinAt h1

variable {i : ℕ}

/-- Replacing a component is affine. -/
theorem BandCoords.replace_sum (B : BandCoords F i) (m : Fin i) (x : F) {ι : Type}
    (t : Finset ι) (c : ι → ℝ) (y : ι → F) (hc : ∑ a ∈ t, c a = 1) :
    B.replace m x (∑ a ∈ t, c a • y a) = ∑ a ∈ t, c a • B.replace m x (y a) := by
  simp only [replace, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_smul, hc, one_smul]

/-- Smooth maps of open sets that in the bands of relative width `c` change only the component
of the deeper stratum, as the map of that stratum does, which stays in its coordinates. -/
structure BandCoords.IsBandFamily (B : BandCoords F i) (w : Fin i → F × V → ℝ) (c : ℝ)
    (O : Fin (i + 1) → Set (F × V)) (P : Fin (i + 1) → F × V → F) : Prop where
  isOpen : ∀ j, IsOpen (O j)
  contDiffOn : ∀ j, ContDiffOn ℝ ∞ (P j) (O j)
  band : ∀ (m : Fin i) (j : Fin (i + 1)), j ≤ m.castSucc → ∀ q ∈ O j, q ∈ B.band w c m →
    (B.proj m q.1, q.2) ∈ O m.succ ∧ P j q = B.replace m q.1 (P m.succ (B.proj m q.1, q.2))
  support : ∀ (m : Fin i), ∀ q ∈ O m.succ, B.proj m q.1 = q.1 →
    B.proj m (P m.succ q) = P m.succ q

section Blend

variable {ι : Type} (M : Set V) (U : ι → Set V) (ρ : ι → V → ℝ)
  (O : ι → Fin (i + 1) → Set (F × V)) (P : ι → Fin (i + 1) → F × V → F)

/-- The points near whose parameters the members of a blend with non-zero weight are defined. -/
def blendSet (j : Fin (i + 1)) : Set (F × V) :=
  {z | ∃ (N : Set V) (t : Finset ι), IsOpen N ∧ z.2 ∈ N ∧ N ⊆ M ∧ (∀ a ∈ t, N ⊆ U a) ∧
    (∀ u ∈ N, (∀ a ∉ t, ρ a u = 0) ∧ ∑ a ∈ t, ρ a u = 1) ∧ ∀ a ∈ t, z ∈ O a j}

/-- The combination of maps by functions of the parameters. -/
def blendMap (j : Fin (i + 1)) (z : F × V) : F := ∑ᶠ a, ρ a z.2 • P a j z

variable {M U ρ O P}

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- A blend over parameters with finitely many weights. -/
theorem blendMap_eq_sum {N : Set V} {t : Finset ι} (hN : ∀ u ∈ N, ∀ a ∉ t, ρ a u = 0)
    {j : Fin (i + 1)} {z : F × V} (hz : z.2 ∈ N) :
    blendMap ρ P j z = ∑ a ∈ t, ρ a z.2 • P a j z :=
  finsum_eq_sum_of_support_subset _ fun a ha => by
    by_contra hat
    exact ha (by simp [hN _ hz a hat])

/-- **A blend of band families is one.** -/
theorem isBandFamily_blend (hρ : IsSmoothPartition M U ρ) {B : BandCoords F i}
    {w : Fin i → F × V → ℝ} {c : ℝ} (hP : ∀ a, B.IsBandFamily w c (O a) (P a)) :
    B.IsBandFamily w c (blendSet M U ρ O) (blendMap ρ P) where
  isOpen j := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro z ⟨N, t, hN, hzN, hNM, hNU, hsum, hzt⟩
    filter_upwards [(hN.preimage continuous_snd).mem_nhds hzN,
      (isOpen_biInter_finset fun a _ => (hP a).isOpen j).mem_nhds (mem_iInter₂.2 hzt)]
      with z' h1 h2 using ⟨N, t, hN, h1, hNM, hNU, hsum, mem_iInter₂.1 h2⟩
  contDiffOn j := by
    rintro z ⟨N, t, hN, hzN, hNM, -, hsum, hzt⟩
    refine (ContDiffAt.congr_of_eventuallyEq (ContDiffAt.sum fun a ha => ?_)
      (eventually_of_mem ((hN.preimage continuous_snd).mem_nhds hzN) fun z' hz' =>
        blendMap_eq_sum (fun u hu => (hsum u hu).1) hz')).contDiffWithinAt
    exact ((((hρ.contDiffOn a).mono hNM).contDiffAt (hN.mem_nhds hzN)).comp z contDiffAt_snd).smul
      (((hP a).contDiffOn j).contDiffAt (((hP a).isOpen j).mem_nhds (hzt a ha)))
  band m j hj z hz hb := by
    obtain ⟨N, t, hN, hzN, hNM, hNU, hsum, hzt⟩ := hz
    have hP' := fun a ha => (hP a).band m j hj z (hzt a ha) hb
    refine ⟨⟨N, t, hN, hzN, hNM, hNU, hsum, fun a ha => (hP' a ha).1⟩, ?_⟩
    rw [blendMap_eq_sum (fun u hu => (hsum u hu).1) hzN,
      blendMap_eq_sum (fun u hu => (hsum u hu).1) (show (B.proj m z.1, z.2).2 ∈ N from hzN),
      B.replace_sum m z.1 t _ _ (hsum _ hzN).2]
    exact Finset.sum_congr rfl fun a ha => by rw [(hP' a ha).2]
  support m z hz hp := by
    obtain ⟨N, t, -, hzN, -, -, hsum, hzt⟩ := hz
    rw [blendMap_eq_sum (fun u hu => (hsum u hu).1) hzN, map_sum]
    exact Finset.sum_congr rfl fun a ha => by rw [map_smul, (hP a).support m z (hzt a ha) hp]

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- A point belongs to the blend when the members over its parameter are defined at it. -/
theorem mem_blendSet (hρ : IsSmoothPartition M U ρ) {j : Fin (i + 1)} {z : F × V}
    (hz : z.2 ∈ M) (h : ∀ a, z.2 ∈ U a → z ∈ O a j) : z ∈ blendSet M U ρ O j := by
  obtain ⟨t, N, hN, hzN, hNM, hNU, hsum⟩ := hρ.exists_finset _ hz
  exact ⟨N, t, hN, hzN, hNM, hNU, hsum, fun a ha => h a (hNU a ha hzN)⟩

/-- The jet of a blend is the combination of the jets. -/
theorem memberJet_blend {B : BandCoords F i} {w : Fin i → F × V → ℝ} {c : ℝ}
    (hP : ∀ a, B.IsBandFamily w c (O a) (P a)) (Pr : F × V → F →L[ℝ] F) {N : Set V}
    {t : Finset ι} {j : Fin (i + 1)} {q : F × V} (hq : q.2 ∈ N)
    (hsum : ∀ u ∈ N, (∀ a ∉ t, ρ a u = 0) ∧ ∑ a ∈ t, ρ a u = 1) (hqt : ∀ a ∈ t, q ∈ O a j) :
    memberJet Pr (blendMap ρ P j) q = ∑ a ∈ t, ρ a q.2 • memberJet Pr (P a j) q := by
  have hfun : (fun y => blendMap ρ P j (y, q.2)) =
      fun y => ∑ a ∈ t, ρ a q.2 • P a j (y, q.2) :=
    funext fun y => blendMap_eq_sum (fun u hu => (hsum u hu).1) hq
  have hd : HasFDerivAt (fun y => blendMap ρ P j (y, q.2))
      (∑ a ∈ t, ρ a q.2 • fderiv ℝ (fun y => P a j (y, q.2)) q.1) q.1 := by
    rw [hfun]
    refine HasFDerivAt.fun_sum fun a ha => HasFDerivAt.const_smul ?_ _
    exact ((((((hP a).contDiffOn j).contDiffAt (((hP a).isOpen j).mem_nhds
      (hqt a ha))).differentiableAt (by simp)).comp q.1
        (differentiableAt_id.prodMk (differentiableAt_const q.2))).hasFDerivAt)
  refine Prod.ext ?_ (ContinuousLinearMap.ext fun v => Prod.ext ?_ ?_)
  · simp [memberJet, Prod.fst_sum, blendMap_eq_sum (fun u hu => (hsum u hu).1) hq]
  · simp [memberJet, hd.fderiv, Prod.snd_sum, Prod.fst_sum]
  · simp [memberJet, Prod.snd_sum, ← Finset.sum_smul, (hsum _ hq).2]

end Blend

/-- **Smooth band maps near a continuous one, extending a given one.** -/
theorem exists_bandApproximation [FiniteDimensional ℝ F] [FiniteDimensional ℝ V]
    (B : BandCoords F i) (w : Fin i → F × V → ℝ) (c : ℝ) {M : Set V} (hM : IsOpen M)
    (W : Fin (i + 1) → Set (F × V)) (hWM : ∀ j, ∀ q ∈ W j, q.2 ∈ M)
    (hW : ∀ j, ∀ K ⊆ M, IsCompact K → IsCompact (W j ∩ Prod.snd ⁻¹' K))
    (Pr : Fin (i + 1) → F × V → F →L[ℝ] F) (hPr : ∀ j, ContinuousOn (Pr j) (W j))
    (p : Fin (i + 1) → F × V → F × (F →L[ℝ] F × F)) (hp : ∀ j, ContinuousOn (p j) (W j))
    (hfrozen : ∀ u ∈ M, ∃ (O : Fin (i + 1) → Set (F × V)) (P : Fin (i + 1) → F × V → F),
      B.IsBandFamily w c O P ∧
        ∀ j, ∀ q ∈ W j, q.2 = u → q ∈ O j ∧ memberJet (Pr j) (P j) q = p j q)
    (Ω : Fin (i + 1) → Set ((F × V) × (F × (F →L[ℝ] F × F)))) (hΩ : ∀ j, IsOpen (Ω j))
    (hpΩ : ∀ j, ∀ q ∈ W j, (q, p j q) ∈ Ω j)
    {A : Set V} (hAM : A ⊆ M) (hA : ∃ C, IsClosed C ∧ A = C ∩ M) {O : Set V} (hO : IsOpen O)
    (hAO : A ⊆ O) {Z : Fin (i + 1) → Set (F × V)} {e : Fin (i + 1) → F × V → F}
    (he : B.IsBandFamily w c Z e) (hWZ : ∀ j, ∀ q ∈ W j, q.2 ∈ O → q ∈ Z j)
    (heΩ : ∀ j, ∀ q ∈ W j, q.2 ∈ A → ∀ s ∈ Icc (0 : ℝ) 1,
      (q, p j q + s • (memberJet (Pr j) (e j) q - p j q)) ∈ Ω j) :
    ∃ (O' : Fin (i + 1) → Set (F × V)) (G : Fin (i + 1) → F × V → F),
      B.IsBandFamily w c O' G ∧ (∀ j, W j ⊆ O' j) ∧
      (∀ j, ∀ z ∈ O' j, z.2 ∈ A → z ∈ Z j ∧ G j z = e j z) ∧
      ∀ j, ∀ q ∈ W j, ∀ τ ∈ Icc (0 : ℝ) 1,
        (q, p j q + τ • (memberJet (Pr j) (G j) q - p j q)) ∈ Ω j := by
  classical
  have := FiniteDimensional.proper ℝ V
  choose Op P hP hPp using fun a : M => hfrozen a.1 a.2
  let J : M → Fin (i + 1) → F × V → F × (F →L[ℝ] F × F) := fun a j => memberJet (Pr j) (P a j)
  let Je : Fin (i + 1) → F × V → F × (F →L[ℝ] F × F) := fun j => memberJet (Pr j) (e j)
  have hσ : Continuous fun q : F × V => q.2 := continuous_snd
  have hJ : ∀ a j, ∀ q ∈ W j, q ∈ Op a j → ContinuousWithinAt (J a j) (W j) q :=
    fun a j q hq hqO => continuousWithinAt_memberJet ((hP a).isOpen j) ((hP a).contDiffOn j) hqO
      (hPr j q hq)
  have hJe : ∀ j, ∀ q ∈ W j, q ∈ Z j → ContinuousWithinAt (Je j) (W j) q :=
    fun j q hq hqZ => continuousWithinAt_memberJet (he.isOpen j) (he.contDiffOn j) hqZ
      (hPr j q hq)
  -- the part of the base over which the given family may be used
  let C₁ : Fin (i + 1) → Set (F × V) := fun j =>
    {q | q.2 ∈ O ∧ ∀ s ∈ Icc (0 : ℝ) 1, (q, p j q + s • (Je j q - p j q)) ∈ Ω j}
  let O₁ : Set V := ⋂ j, {u ∈ M ∩ O | ∀ q ∈ W j, q.2 = u → q ∈ C₁ j}
  have hO₁ : IsOpen O₁ := isOpen_iInter_of_finite fun j =>
    isOpen_setOf_forall_over hσ (hM.inter hO)
      (fun K hK => hW j K (hK.trans inter_subset_left)) fun q hq hqC => by
      have hseg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ᶠ z : (F × V) × ℝ in 𝓝[W j] q ×ˢ 𝓝 s,
          (z.1, p j z.1 + z.2 • (Je j z.1 - p j z.1)) ∈ Ω j := by
        intro s hs
        have h1 := hJe j q hq (hWZ j q hq hqC.1)
        have h2 : Tendsto (fun z : (F × V) × ℝ => (z.1, p j z.1 + z.2 • (Je j z.1 - p j z.1)))
            (𝓝[W j] q ×ˢ 𝓝 s) (𝓝 (q, p j q + s • (Je j q - p j q))) :=
          (tendsto_fst.mono_right nhdsWithin_le_nhds).prodMk_nhds
            (((hp j q hq).tendsto.comp tendsto_fst).add
              (tendsto_snd.smul (((h1.tendsto.comp tendsto_fst)).sub
                ((hp j q hq).tendsto.comp tendsto_fst))))
        exact h2.eventually ((hΩ j).mem_nhds (hqC.2 s hs))
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((hO.preimage hσ).mem_nhds hqC.1),
        (eventually_forall_segment hseg)] with z hz1 hz2 using ⟨hz1, hz2⟩
  have hAO₁ : A ⊆ O₁ := fun u hu => mem_iInter.2 fun j => ⟨⟨hAM hu, hAO hu⟩,
    fun q hq hqu => ⟨hqu ▸ hAO hu, heΩ j q hq (hqu ▸ hu)⟩⟩
  obtain ⟨C, hC, hAC⟩ := hA
  -- the weight of the given family
  let U₂ : Bool → Set V := fun b => bif b then O₁ else M ∩ Cᶜ
  obtain ⟨ρ, hρ⟩ := exists_smoothPartition hM U₂
    (fun b => by cases b <;> simp [U₂, hO₁, hM.inter hC.isOpen_compl]) fun u hu => by
      by_cases huC : u ∈ C
      · exact mem_iUnion.2 ⟨true, hAO₁ (hAC ▸ ⟨huC, hu⟩)⟩
      · exact mem_iUnion.2 ⟨false, ⟨hu, huC⟩⟩
  let θ : V → ℝ := ρ true
  have hθ : ∀ u ∈ M, θ u ∈ Icc (0 : ℝ) 1 ∧
      ∃ N, IsOpen N ∧ u ∈ N ∧ N ⊆ M ∧ (N ⊆ O₁ ∨ ∀ v ∈ N, θ v = 0) := by
    intro u hu
    obtain ⟨t, N, hN, huN, hNM, hNt, hsum⟩ := hρ.exists_finset u hu
    obtain ⟨h0, h1⟩ := hsum u huN
    refine ⟨⟨hρ.nonneg true u, ?_⟩, N, hN, huN, hNM, ?_⟩
    · by_cases ht : true ∈ t
      · exact h1 ▸ Finset.single_le_sum (f := fun b => ρ b u) (fun b _ => hρ.nonneg b u) ht
      · exact (h0 true ht).le.trans zero_le_one
    · by_cases ht : true ∈ t
      · exact .inl (hNt true ht)
      · exact .inr fun v hv => (hsum v hv).1 true ht
  -- a tolerance
  let seg : Fin (i + 1) → F × V → ℝ → F × (F →L[ℝ] F × F) :=
    fun j q s => p j q + (s * θ q.2) • (Je j q - p j q)
  let tol : M → Set ℝ := fun u => {δ | 0 < δ ∧ ∀ j, ∀ q ∈ W j, q.2 = u →
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, dist z (seg j q s) ≤ δ → (q, z) ∈ Ω j}
  obtain ⟨δ, hδ⟩ := exists_continuous_forall_mem_convex_of_local_const (t := tol)
    (fun u => convex_iff_ordConnected.2 ⟨fun a ha b hb x hx => ⟨ha.1.trans_le hx.1,
      fun j q hq hqu s hs z hz => hb.2 j q hq hqu s hs z (hz.trans hx.2)⟩⟩) (by
      rintro ⟨u, hu⟩
      obtain ⟨-, N, hN, huN, hNM, hcase⟩ := hθ u hu
      obtain ⟨K, hK, huK, hKN⟩ := exists_compact_subset hN huN
      have hsegc : ∀ j, ContinuousOn (fun z : (F × V) × ℝ => (z.1, seg j z.1 z.2))
          ((W j ∩ Prod.snd ⁻¹' K) ×ˢ Icc 0 1) := by
        intro j
        have hpz : ContinuousOn (fun z : (F × V) × ℝ => p j z.1)
            ((W j ∩ Prod.snd ⁻¹' K) ×ˢ Icc 0 1) :=
          (hp j).comp continuous_fst.continuousOn fun z hz => hz.1.1
        rcases hcase with hcase | hcase
        · have hJ' : ContinuousOn (Je j) (W j ∩ Prod.snd ⁻¹' K) := fun q hq =>
            (hJe j q hq.1 (hWZ j q hq.1 (mem_iInter.1 (hcase (hKN hq.2)) j).1.2)).mono
              inter_subset_left
          refine continuous_fst.continuousOn.prodMk (hpz.add ((continuous_snd.continuousOn.mul
            ?_).smul ((hJ'.comp continuous_fst.continuousOn fun z hz => hz.1).sub hpz)))
          exact (hρ.contDiffOn true).continuousOn.comp (hσ.comp continuous_fst).continuousOn
            fun z hz => hNM (hKN hz.1.2)
        · refine continuous_fst.continuousOn.prodMk (hpz.congr fun z hz => ?_)
          simp [seg, hcase _ (hKN hz.1.2)]
      have hsub : ∀ j, (fun z : (F × V) × ℝ => (z.1, seg j z.1 z.2)) ''
          ((W j ∩ Prod.snd ⁻¹' K) ×ˢ Icc 0 1) ⊆ Ω j := by
        rintro j _ ⟨⟨q, s⟩, ⟨⟨hq, hqK⟩, hs⟩, rfl⟩
        rcases hcase with hcase | hcase
        · exact ((mem_iInter.1 (hcase (hKN hqK)) j).2 q hq rfl).2 _
            ⟨mul_nonneg hs.1 (hθ _ (hNM (hKN hqK))).1.1,
              mul_le_one₀ hs.2 (hθ _ (hNM (hKN hqK))).1.1 (hθ _ (hNM (hKN hqK))).1.2⟩
        · simpa [seg, hcase _ (hKN hqK)] using hpΩ j q hq
      choose ε hε hεΩ using fun j => ((hW j K (hKN.trans hNM) hK).prod
        (isCompact_Icc (a := (0 : ℝ)) (b := 1))).image_of_continuousOn (hsegc j)
          |>.exists_cthickening_subset_open (hΩ j) (hsub j)
      refine ⟨Finset.univ.inf' Finset.univ_nonempty ε, ?_⟩
      filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
        (mem_interior_iff_mem_nhds.1 huK)] with v hv
      refine ⟨(Finset.lt_inf'_iff _).2 fun j _ => hε j, fun j q hq hqv s hs z hz => ?_⟩
      refine hεΩ j (Metric.mem_cthickening_of_dist_le (q, z) (q, seg j q s) _ _
        ⟨(q, s), ⟨⟨hq, show q.2 ∈ K from hqv ▸ hv⟩, hs⟩, rfl⟩ ?_)
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      exact hz.trans (Finset.inf'_le _ (Finset.mem_univ j)))
  let δ' : V → ℝ := fun u => if h : u ∈ M then δ ⟨u, h⟩ else 0
  have hδ' : ContinuousOn δ' M := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert δ.continuous using 1
    funext u
    exact dif_pos u.2
  -- where the frozen maps may be used
  let Ua : M → Set V := fun a => ⋂ j, {u ∈ M | ∀ q ∈ W j, q.2 = u →
    q ∈ {q | q.2 ∈ M ∧ q ∈ Op a j ∧ ‖J a j q - p j q‖ < δ' q.2}}
  have hUa : ∀ a, IsOpen (Ua a) := fun a => isOpen_iInter_of_finite fun j =>
    isOpen_setOf_forall_over hσ hM (hW j) fun q hq hqC => by
      have h2 : Tendsto (fun z => δ' z.2) (𝓝[W j] q) (𝓝 (δ' q.2)) :=
        ((hδ'.continuousAt (hM.mem_nhds hqC.1)).comp
          (f := fun z : F × V => z.2) hσ.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((hM.preimage hσ).mem_nhds hqC.1),
        mem_nhdsWithin_of_mem_nhds (((hP a).isOpen j).mem_nhds hqC.2.1),
        (((hJ a j q hq hqC.2.1).tendsto.sub (hp j q hq).tendsto).norm).eventually_lt h2 hqC.2.2]
        with z h1 h3 h4 using ⟨h1, h3, h4⟩
  obtain ⟨φ, hφ⟩ := exists_smoothPartition hM Ua hUa fun u hu => by
    refine mem_iUnion.2 ⟨⟨u, hu⟩, mem_iInter.2 fun j => ⟨hu, fun q hq hqu => ?_⟩⟩
    obtain ⟨h1, h2⟩ := hPp ⟨u, hu⟩ j q hq hqu
    refine ⟨hqu ▸ hu, h1, ?_⟩
    rw [show J ⟨u, hu⟩ j q = p j q from h2, sub_self, norm_zero, hqu]
    simp only [δ', dif_pos hu]
    exact (hδ ⟨u, hu⟩).1
  -- the two candidates and their blend
  let O₂ : Bool → Fin (i + 1) → Set (F × V) := fun b => bif b then Z else blendSet M Ua φ Op
  let P₂ : Bool → Fin (i + 1) → F × V → F := fun b => bif b then e else blendMap φ P
  have hP₂ : ∀ b, B.IsBandFamily w c (O₂ b) (P₂ b) := fun b => by
    cases b
    · exact isBandFamily_blend hφ hP
    · exact he
  have hWb : ∀ j, ∀ q ∈ W j, q ∈ blendSet M Ua φ Op j := fun j q hq =>
    mem_blendSet hφ (hWM j q hq) fun a ha => ((mem_iInter.1 ha j).2 q hq rfl).2.1
  have hW₂ : ∀ j, W j ⊆ blendSet M U₂ ρ O₂ j := fun j q hq =>
    mem_blendSet hρ (hWM j q hq) fun b hb => by
      cases b
      · exact hWb j q hq
      · exact hWZ j q hq (mem_iInter.1 hb j).1.2
  refine ⟨blendSet M U₂ ρ O₂, blendMap ρ P₂, isBandFamily_blend hρ hP₂, hW₂,
    fun j z hz hzA => ?_, fun j q hq τ hτ => ?_⟩
  · obtain ⟨N, t, -, hzN, -, hNU, hsum, hzt⟩ := hz
    have hf : false ∉ t := fun h => (hNU false h hzN).2 (hAC ▸ hzA : z.2 ∈ C ∩ M).1
    obtain ⟨h0, h1⟩ := hsum _ hzN
    have ht : t = {true} := by
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun b hb => by cases b <;> simp_all⟩
      by_contra h
      rw [Finset.sum_eq_zero fun b hb => h0 b (absurd hb (by cases b <;> simp_all))] at h1
      exact zero_ne_one h1
    subst ht
    rw [Finset.sum_singleton] at h1
    refine ⟨hzt true (Finset.mem_singleton_self _), ?_⟩
    rw [blendMap_eq_sum (fun u hu => (hsum u hu).1) hzN, Finset.sum_singleton, h1, one_smul]
    rfl
  · obtain ⟨N, t, -, hqN, hNM, hNU, hsum, hqt⟩ := hW₂ j hq
    obtain ⟨N', t', -, hqN', -, hNU', hsum', hqt'⟩ := hWb j q hq
    obtain ⟨hδ0, hδΩ⟩ := hδ ⟨_, hNM hqN⟩
    refine hδΩ j q hq rfl τ hτ _ ?_
    let J₂ : Bool → F × (F →L[ℝ] F × F) := fun b => memberJet (Pr j) (P₂ b j) q
    have key : p j q + τ • (memberJet (Pr j) (blendMap ρ P₂ j) q - p j q) - seg j q τ =
        ∑ b ∈ t, (τ * ρ b q.2) • (bif b then 0 else J₂ false - p j q) := by
      have hpsum : p j q = ∑ b ∈ t, ρ b q.2 • p j q := by
        rw [← Finset.sum_smul, (hsum _ hqN).2, one_smul]
      rw [memberJet_blend hP₂ (Pr j) hqN hsum hqt]
      have hs : seg j q τ = p j q + ∑ b ∈ t, (τ * ρ b q.2) •
          (bif b then J₂ true - p j q else 0) := by
        by_cases ht : true ∈ t
        · rw [Finset.sum_eq_single_of_mem true ht fun b _ hb => by
            obtain rfl : b = false := Bool.not_eq_true b ▸ hb
            exact smul_zero _]
          rfl
        · rw [Finset.sum_eq_zero fun b hb => by
            obtain rfl : b = false := Bool.eq_false_iff.2 fun h => ht (h ▸ hb)
            exact smul_zero _]
          simp [seg, θ, (hsum _ hqN).1 true ht]
      rw [hs]
      nth_rw 2 [hpsum]
      simp only [← Finset.sum_sub_distrib, Finset.smul_sum, add_sub_add_left_eq_sub]
      refine Finset.sum_congr rfl fun b _ => ?_
      cases b <;> simp [J₂, mul_smul, smul_sub]
    have hb : ‖J₂ false - p j q‖ ≤ δ ⟨_, hNM hqN⟩ := by
      have he' : J₂ false - p j q = ∑ a ∈ t', φ a q.2 • (J a j q - p j q) := by
        simp only [J₂, P₂, cond_false, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
          (hsum' _ hqN').2, one_smul]
        rw [memberJet_blend hP (Pr j) hqN' hsum' hqt']
      rw [he']
      refine (norm_sum_le _ _).trans ?_
      calc ∑ a ∈ t', ‖φ a q.2 • (J a j q - p j q)‖
          ≤ ∑ a ∈ t', φ a q.2 * δ ⟨_, hNM hqN⟩ := Finset.sum_le_sum fun a ha => by
            rw [norm_smul, Real.norm_of_nonneg (hφ.nonneg a _)]
            refine mul_le_mul_of_nonneg_left ?_ (hφ.nonneg a _)
            have h := ((mem_iInter.1 (hNU' a ha hqN') j).2 q hq rfl).2.2
            exact (h.trans_eq (dif_pos (hNM hqN))).le
        _ = δ ⟨_, hNM hqN⟩ := by rw [← Finset.sum_mul, (hsum' _ hqN').2, one_mul]
    rw [dist_eq_norm, key]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ b ∈ t, ‖(τ * ρ b q.2) • (bif b then 0 else J₂ false - p j q)‖
        ≤ ∑ b ∈ t, ρ b q.2 * δ ⟨_, hNM hqN⟩ := Finset.sum_le_sum fun b _ => by
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hτ.1 (hρ.nonneg b _))]
          refine mul_le_mul (mul_le_of_le_one_left (hρ.nonneg b _) hτ.2) ?_ (norm_nonneg _)
            (hρ.nonneg b _)
          cases b
          · exact hb
          · simpa using hδ0.le
      _ = δ ⟨_, hNM hqN⟩ := by rw [← Finset.sum_mul, (hsum _ hqN).2, one_mul]

end CobordismSingularities.Extend
