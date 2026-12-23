/-
Squeezing a set onto a subset by compactly supported isotopies.
-/
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Squeezing onto a subset

A set `K` squeezes onto a subset `L` when, for all neighbourhoods `U` of `L` and `V` of `K \ L`,
an isotopy with compact support in `V` missing `L` carries `K` into `U`. So everything which
meets `K` only in `L` can be kept fixed, squeezes compose, and squeezes of sets which meet only in
their targets add up. A squeeze in a vector space is carried into a manifold by a parametrisation.

## Main definitions and results

* `DiscEmbedding.SqueezesOnto J K L`: the relation.
* `DiscEmbedding.SqueezesOnto.trans`, `.union`, `.biUnion`: composition and sums.
* `DiscEmbedding.SqueezesOnto.image`, `.image_of_injOn`: transport along parametrisations.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- For all neighbourhoods `U` of `L` and `V` of `K \ L` an isotopy supported in a compact part of
`V` away from `L` carries `K` into `U`. -/
def SqueezesOnto (J : ModelWithCorners ℝ EM HM) {M : Type*} [TopologicalSpace M]
    [ChartedSpace HM M] (K L : Set M) : Prop :=
  ∀ U : Set M, IsOpen U → L ⊆ U → ∀ V : Set M, IsOpen V → K \ L ⊆ V →
    ∃ ψ : ℝ → M ≃ₘ⟮J, J⟯ M, ContMDiff (𝓘(ℝ).prod J) J ∞ (fun p : ℝ × M => ψ p.1 p.2) ∧
      (∀ x, ψ 0 x = x) ∧ (∃ C, IsCompact C ∧ C ⊆ V \ L ∧ ∀ t, ∀ x ∉ C, ψ t x = x) ∧
      MapsTo (ψ 1) K U

namespace SqueezesOnto

variable {K L L' K₁ K₂ L₁ L₂ A : Set M}

/-- A set squeezes onto itself. -/
protected theorem refl (K : Set M) : SqueezesOnto J K K := fun _ _ hKU _ _ _ =>
  ⟨fun _ => Diffeomorph.refl J M ∞, contMDiff_snd, fun _ => rfl,
    ⟨∅, isCompact_empty, empty_subset _, fun _ _ _ => rfl⟩, fun _ hx => hKU hx⟩

/-- Squeezes compose. -/
protected theorem trans (h₁ : SqueezesOnto J K L) (h₂ : SqueezesOnto J L L') (hLK : L ⊆ K)
    (hL'L : L' ⊆ L) : SqueezesOnto J K L' := by
  intro U hU hL'U V hV hKV
  obtain ⟨g, hg, hg0, ⟨C₂, hC₂, hC₂V, hg2⟩, hgU⟩ :=
    h₂ U hU hL'U V hV ((sdiff_subset_sdiff_left hLK).trans hKV)
  obtain ⟨f, hf, hf0, ⟨C₁, hC₁, hC₁V, hf1⟩, hfU⟩ :=
    h₁ (g 1 ⁻¹' U) (hU.preimage (g 1).continuous) hgU V hV
      ((sdiff_subset_sdiff_right hL'L).trans hKV)
  refine ⟨fun t => (f t).trans (g t), hg.comp (contMDiff_fst.prodMk hf), fun x => ?_,
    ⟨C₁ ∪ C₂, hC₁.union hC₂, union_subset (hC₁V.trans (sdiff_subset_sdiff_right hL'L)) hC₂V,
      fun t x hx => ?_⟩, fun x hx => hfU hx⟩
  · simp [hf0, hg0]
  · simp only [mem_union, not_or] at hx
    simp [hf1 t x hx.1, hg2 t x hx.2]

/-- Squeezes of two closed sets which meet only in their targets add up. -/
theorem union (h₁ : SqueezesOnto J K₁ L₁) (h₂ : SqueezesOnto J K₂ L₂) (hL₁ : L₁ ⊆ K₁)
    (hL₂ : L₂ ⊆ K₂) (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂)
    (h12 : Disjoint (K₁ \ L₁) K₂) (h21 : Disjoint (K₂ \ L₂) K₁) :
    SqueezesOnto J (K₁ ∪ K₂) (L₁ ∪ L₂) := by
  intro U hU hLU V hV hKV
  obtain ⟨g, hg, hg0, ⟨C₂, hC₂, hC₂V, hg2⟩, hgU⟩ := h₂ U hU (subset_union_right.trans hLU)
    (V \ K₁) (hV.sdiff hK₁) fun x hx => ⟨hKV ⟨Or.inr hx.1, by
      rintro (h | h)
      · exact disjoint_left.1 h21 hx (hL₁ h)
      · exact hx.2 h⟩, disjoint_left.1 h21 hx⟩
  have hgL₁ : L₁ ⊆ g 1 ⁻¹' U := fun x hx => by
    rw [mem_preimage, hg2 1 x fun h => (hC₂V h).1.2 (hL₁ hx)]
    exact hLU (Or.inl hx)
  obtain ⟨f, hf, hf0, ⟨C₁, hC₁, hC₁V, hf1⟩, hfU⟩ := h₁ (g 1 ⁻¹' U)
    (hU.preimage (g 1).continuous) hgL₁ (V \ K₂) (hV.sdiff hK₂) fun x hx => ⟨hKV ⟨Or.inl hx.1, by
      rintro (h | h)
      · exact hx.2 h
      · exact disjoint_left.1 h12 hx (hL₂ h)⟩, disjoint_left.1 h12 hx⟩
  refine ⟨fun t => (f t).trans (g t), hg.comp (contMDiff_fst.prodMk hf), fun x => ?_,
    ⟨C₁ ∪ C₂, hC₁.union hC₂, ?_, fun t x hx => ?_⟩, ?_⟩
  · simp [hf0, hg0]
  · rintro x (hx | hx)
    · obtain ⟨⟨hxV, hxK⟩, hxL⟩ := hC₁V hx
      exact ⟨hxV, fun h => h.elim hxL fun h => hxK (hL₂ h)⟩
    · obtain ⟨⟨hxV, hxK⟩, hxL⟩ := hC₂V hx
      exact ⟨hxV, fun h => h.elim (fun h => hxK (hL₁ h)) hxL⟩
  · simp only [mem_union, not_or] at hx
    simp [hf1 t x hx.1, hg2 t x hx.2]
  · rintro x (hx | hx)
    · exact hfU hx
    · simp only [Diffeomorph.coe_trans, Function.comp_apply, hf1 1 x fun h => (hC₁V h).1.2 hx]
      exact hgU hx

/-- Squeezes of finitely many closed sets which meet only in their targets add up. -/
theorem biUnion {ι : Type*} (s : Finset ι) {K L : ι → Set M}
    (h : ∀ i ∈ s, SqueezesOnto J (K i) (L i)) (hLK : ∀ i ∈ s, L i ⊆ K i)
    (hK : ∀ i ∈ s, IsClosed (K i))
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (K i \ L i) (K j)) :
    SqueezesOnto J (⋃ i ∈ s, K i) (⋃ i ∈ s, L i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using SqueezesOnto.refl (J := J) (∅ : Set M)
  | insert a s ha ih =>
    simp only [Finset.set_biUnion_insert]
    have hs : ∀ {i}, i ∈ s → i ∈ insert a s := fun hi => Finset.mem_insert_of_mem hi
    have ha' : a ∈ insert a s := Finset.mem_insert_self a s
    refine (h a ha').union (ih (fun i hi => h i (hs hi)) (fun i hi => hLK i (hs hi))
      (fun i hi => hK i (hs hi)) fun i hi j hj => hd i (hs hi) j (hs hj)) (hLK a ha')
      (iUnion₂_mono fun i hi => hLK i (hs hi)) (hK a ha')
      (s.finite_toSet.isClosed_biUnion fun i hi => hK i (hs hi)) ?_ ?_
    · exact disjoint_iUnion₂_right.2 fun i hi =>
        hd a ha' i (hs hi) fun he => ha (he ▸ hi)
    · rw [disjoint_left]
      rintro x ⟨hx, hxL⟩ hxa
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
      exact disjoint_left.1 (hd i (hs hi) a ha' fun he => ha (he ▸ hi))
        ⟨hxi, fun h => hxL (mem_iUnion₂.2 ⟨i, hi, h⟩)⟩ hxa

/-- A squeeze of a connected set has a connected target. -/
theorem isPreconnected [T2Space M] (h : SqueezesOnto J K L) (hLK : L ⊆ K) (hL : IsCompact L)
    (hK : IsPreconnected K) : IsPreconnected L := by
  refine isPreconnected_closed_iff.2 fun A B hA hB hcov hLA hLB => ?_
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  obtain ⟨U, W, hU, hW, hAU, hBW, hUW⟩ := SeparatedNhds.of_isCompact_isCompact
    (hL.inter_right hA) (hL.inter_right hB) (disjoint_left.2 fun x hx hx' =>
      eq_empty_iff_forall_notMem.1 hne x ⟨hx.1, hx.2, hx'.2⟩)
  obtain ⟨ψ, -, -, ⟨C, -, hC, hfix⟩, hmap⟩ := h (U ∪ W) (hU.union hW)
    (fun x hx => (hcov hx).imp (fun ha => hAU ⟨hx, ha⟩) fun hb => hBW ⟨hx, hb⟩) univ isOpen_univ
    (subset_univ _)
  have hfixL : ∀ x ∈ L, x ∈ ψ 1 '' K := fun x hx =>
    ⟨x, hLK hx, hfix 1 x fun hxC => (hC hxC).2 hx⟩
  obtain ⟨a, haL, ha⟩ := hLA
  obtain ⟨b, hbL, hb⟩ := hLB
  obtain ⟨x, -, hx⟩ := (hK.image _ (ψ 1).continuous.continuousOn) U W hU hW hmap.image_subset
    ⟨a, hfixL a haL, hAU ⟨haL, ha⟩⟩ ⟨b, hfixL b hbL, hBW ⟨hbL, hb⟩⟩
  exact disjoint_left.1 hUW hx.1 hx.2

end SqueezesOnto

variable [T2Space M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {q : E' → M}

/-- A squeeze in a vector space goes into a manifold along a map which is a local diffeomorphism
near the set, injective on an open set containing the moving part, no point of which is
identified with the target. -/
theorem SqueezesOnto.image {S L : Set E'} {W₀ W : Set E'} (hW₀ : IsOpen W₀) (hW : IsOpen W)
    (hq : ∀ z ∈ W₀, IsLocalDiffeomorphAt 𝓘(ℝ, E') J ∞ q z) (hWW₀ : W ⊆ W₀)
    (hinj : InjOn q W) (hLS : L ⊆ S) (hS : S ⊆ W₀) (hSW : S \ L ⊆ W)
    (hL : ∀ z ∈ W, q z ∈ q '' L → z ∈ L) (h : SqueezesOnto 𝓘(ℝ, E') S L) :
    SqueezesOnto J (q '' S) (q '' L) := by
  intro U hU hLU V hV hKV
  have hcont : ContinuousOn q W₀ := fun z hz => (hq z hz).contMDiffAt.continuousAt.continuousWithinAt
  obtain ⟨ψ, hψ, h0, ⟨C, hC, hCV, hfix⟩, hmap⟩ := h (W₀ ∩ q ⁻¹' U)
    (hcont.isOpen_inter_preimage hW₀ hU)
    (fun z hz => ⟨hS (hLS hz), hLU (mem_image_of_mem q hz)⟩) (W ∩ q ⁻¹' V)
    ((hcont.mono hWW₀).isOpen_inter_preimage hW hV)
    fun z hz => ⟨hSW hz, hKV ⟨mem_image_of_mem q hz.1, fun h => hz.2 (hL z (hSW hz) h)⟩⟩
  have hqW : ∀ z ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, E') J ∞ q z := fun z hz => hq z (hWW₀ hz)
  have hCW : C ⊆ W := fun z hz => (hCV hz).1.1
  have hfix' : ∀ t, ∀ z ∉ C, (ψ t).symm z = z := fun t z hz => by
    conv_lhs => rw [← hfix t z hz]
    exact (ψ t).symm_apply_apply z
  have hmaps : ∀ t, MapsTo (ψ t) W W := fun t z hz => by
    by_contra hzW
    have := (ψ t).injective (hfix t (ψ t z) fun hzC => hzW (hCW hzC))
    exact hzW (this.symm ▸ hz)
  have hmaps' : ∀ t, MapsTo (ψ t).symm W W := fun t z hz => by
    by_contra hzW
    have := (ψ t).symm.injective (hfix' t ((ψ t).symm z) fun hzC => hzW (hCW hzC))
    exact hzW (this.symm ▸ hz)
  have hinv : ∀ (f g : E' → E') (_ : ∀ z, g (f z) = z) (_ : MapsTo f W W) (x : M),
      Manifold.implantOn q W g (Manifold.implantOn q W f x) = x := by
    intro f g hgf hf x
    by_cases hx : x ∈ q '' W
    · obtain ⟨z, hz, rfl⟩ := hx
      rw [Manifold.implantOn_apply hinj f hz, Manifold.implantOn_apply hinj g (hf hz), hgf]
    · rw [Manifold.implantOn_of_notMem f hx, Manifold.implantOn_of_notMem g hx]
  have hsm : ∀ f : E' → E', ContDiff ℝ ∞ f → (∀ z ∉ C, f z = z) → MapsTo f W W →
      ContMDiff J J ∞ (Manifold.implantOn q W f) := fun f hf hfC hfW =>
    (Manifold.contMDiff_implantOn (V := ℝ) hW hqW hinj hC hCW (h := fun p => f p.2)
      (hf.comp contDiff_snd) (fun _ => hfC) fun _ => hfW).comp
      ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)
  have hψd : ∀ t, ContDiff ℝ ∞ (ψ t) ∧ ContDiff ℝ ∞ (ψ t).symm := fun t =>
    ⟨(ψ t).contMDiff.contDiff, (ψ t).symm.contMDiff.contDiff⟩
  let Φ : ℝ → M ≃ₘ⟮J, J⟯ M := fun t =>
    { toFun := Manifold.implantOn q W (ψ t)
      invFun := Manifold.implantOn q W (ψ t).symm
      left_inv := hinv _ _ (ψ t).symm_apply_apply (hmaps t)
      right_inv := hinv _ _ (ψ t).apply_symm_apply (hmaps' t)
      contMDiff_toFun := hsm _ (hψd t).1 (hfix t) (hmaps t)
      contMDiff_invFun := hsm _ (hψd t).2 (hfix' t) (hmaps' t) }
  have hψc : ContDiff ℝ ∞ (fun p : ℝ × E' => ψ p.1 p.2) := by
    rw [← contMDiff_iff_contDiff, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hψ
  have happ : ∀ t x, Φ t x = Manifold.implantOn q W (ψ t) x := fun _ _ => rfl
  refine ⟨Φ, Manifold.contMDiff_implantOn hW hqW hinj hC hCW hψc hfix fun t => hmaps t,
    fun x => ?_, ⟨q '' C, hC.image_of_continuousOn ((hcont.mono hWW₀).mono hCW), ?_,
      fun t x hx => Manifold.implantOn_of_notMem_image hinj (hfix t) hx⟩, ?_⟩
  · rw [happ, show (⇑(ψ 0) : E' → E') = fun z => z from funext h0, Manifold.implantOn_id hinj]
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨(hCV hz).1.2, fun h => (hCV hz).2 (hL z (hCW hz) h)⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [happ]
    by_cases hzW : z ∈ W
    · rw [Manifold.implantOn_apply hinj _ hzW]
      exact (hmap hz).2
    · have hzL : z ∈ L := by_contra fun h => hzW (hSW ⟨hz, h⟩)
      rw [Manifold.implantOn_of_notMem_image hinj (hfix 1) ?_]
      · exact hLU (mem_image_of_mem q hzL)
      · rintro ⟨c, hc, hcz⟩
        exact (hCV hc).2 (hL c (hCW hc) ⟨z, hzL, hcz.symm⟩)

/-- A squeeze of a compact set goes along a map which is injective on it and a local
diffeomorphism near it. -/
theorem SqueezesOnto.image_of_injOn {S L : Set E'} (hS : IsCompact S) (hinj : InjOn q S)
    {W₀ : Set E'} (hW₀ : IsOpen W₀) (hSW₀ : S ⊆ W₀)
    (hq : ∀ z ∈ W₀, IsLocalDiffeomorphAt 𝓘(ℝ, E') J ∞ q z) (hLS : L ⊆ S)
    (h : SqueezesOnto 𝓘(ℝ, E') S L) : SqueezesOnto J (q '' S) (q '' L) := by
  obtain ⟨W, hW, hSW, hWinj⟩ := hinj.exists_isOpen_superset hS
    (fun z hz => (hq z (hSW₀ hz)).contMDiffAt.continuousAt) fun z hz => by
      obtain ⟨Φ, hzΦ, hΦ⟩ := hq z (hSW₀ hz)
      exact ⟨Φ.source, Φ.open_source.mem_nhds hzΦ,
        fun a ha b hb he => Φ.toPartialEquiv.injOn ha hb (by rwa [← hΦ ha, ← hΦ hb])⟩
  refine h.image hW₀ (hW.inter hW₀) hq inter_subset_right (hWinj.mono inter_subset_left) hLS hSW₀
    (fun z hz => ⟨hSW hz.1, hSW₀ hz.1⟩) ?_
  rintro z hz ⟨l, hl, he⟩
  exact hWinj hz.1 (hSW (hLS hl)) he.symm ▸ hl

end DiscEmbedding
