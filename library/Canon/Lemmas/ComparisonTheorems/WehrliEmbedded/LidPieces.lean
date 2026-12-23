/-
The components of a collar that is closed off by lids.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.CollarPush
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.CollarTopology
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Window

/-!
# Collars closed off by lids

Let a set in the solid cylinder consist of a standard collar and of disjoint lids that close it off
in a window.  Then each of its components is contractible and contains exactly one lid.

## Main results

* `ComparisonTheorems.WehrliEmbedded.HasCollar.contractibleSpace_and_existsUnique`
-/

open Set Function Metric Topology BarNatan.CylinderCobordism

namespace ComparisonTheorems.WehrliEmbedded

open FurtherNotions.AnnularCobordism

/-- Disjoint lids are cylinders up to a common level. -/
theorem exists_level_of_isLid {𝒞 : Set (Set ℂ)} (hf : 𝒞.Finite) {D : Set ℂ → Set (ℂ × ℝ)}
    (hD : ∀ K ∈ 𝒞, IsLid K 1 (D K)) : ∃ a : ℝ, -1 < a ∧ a < 0 ∧
      ∀ K ∈ 𝒞, ∀ x s, -1 < s → s ≤ a → ((x, s) ∈ D K ↔ x ∈ K) := by
  have h1 : ∀ᶠ a in 𝓝[>] (-1 : ℝ), ∀ K ∈ 𝒞, ∀ x s, -1 < s → s ≤ a → ((x, s) ∈ D K ↔ x ∈ K) := by
    refine (Filter.eventually_all_finite hf).2 fun K hK => ?_
    obtain ⟨b, hb, h⟩ := (hD K hK).exists_cylinder
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hb)] with a ha x s hs hsa
    exact h x s hs (hsa.trans (le_of_lt ha))
  have h2 : ∀ᶠ a in 𝓝[>] (-1 : ℝ), a < 0 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0))
  obtain ⟨a, h, ha, ha'⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
  exact ⟨a, ha', ha, h⟩

/-- **Collars closed off by lids.**  Let the set `A` have a standard collar, and let it consist in
the window `e`, which contains its part inside the cylinder, of the cylinders over finitely many
plane sets up to the level `-1` and of lids above.  Then each component of `A` is contractible and
contains exactly one lid. -/
theorem HasCollar.contractibleSpace_and_existsUnique {P : Set ℂ} {ε : ℝ} {A : Set (ℂ × ℝ)}
    (h : HasCollar P ε A) (hA : A ⊆ solidCylinder) (hε : 0 < ε) (hε2 : ε < 1 / 2)
    {e : ℂ × ℝ → ℂ × ℝ} (he : IsWindow (ball 0 1 ×ˢ Ioo 0 1) e)
    (hAe : A ∩ ball 0 1 ×ˢ Ioo 0 1 ⊆ range e)
    (hbox : ∀ q : ℂ × ℝ, -1 ≤ q.2 → e q ∈ closedBall (0 : ℂ) (1 - ε) ×ˢ Icc ε (1 - ε))
    {𝒞 : Set (Set ℂ)} (hf : 𝒞.Finite) {D : Set ℂ → Set (ℂ × ℝ)} (hD : ∀ K ∈ 𝒞, IsLid K 1 (D K))
    (hd : 𝒞.PairwiseDisjoint D) (hlow : ∀ z s, s ≤ -1 → (e (z, s) ∈ A ↔ z ∈ ⋃₀ 𝒞))
    (hup : ∀ q : ℂ × ℝ, -1 < q.2 → (e q ∈ A ↔ q ∈ ⋃ K ∈ 𝒞, D K)) {p : ℂ × ℝ} (hp : p ∈ A) :
    ContractibleSpace (connectedComponentIn A p) ∧
      ∃! K, K ∈ 𝒞 ∧ e '' D K ⊆ connectedComponentIn A p := by
  obtain ⟨a, ha, ha0, hDa⟩ := exists_level_of_isLid hf hD
  obtain ⟨r, H, hr, hH, -⟩ := h.exists_push hA hε le_rfl hε2
  have hre : ∀ x, (r x : ℂ × ℝ) ∈ range e := fun x => hAe ⟨(r x).2, by
    obtain ⟨h1, h2⟩ := hr x
    exact ⟨closedBall_subset_ball (by linarith) h1, by linarith [h2.1], by linarith [h2.2]⟩⟩
  -- up to the level `a` the set is a cylinder
  have hcyl : ∀ z s, s ≤ a → (e (z, s) ∈ A ↔ z ∈ ⋃₀ 𝒞) := fun z s hs => by
    rcases le_or_gt s (-1) with h1 | h1
    · exact hlow z s h1
    · rw [hup _ h1]
      simp only [mem_iUnion, mem_sUnion, exists_prop]
      exact exists_congr fun K => and_congr_right fun hK => hDa K hK z s h1 hs
  -- pushing in the window
  let c : ℝ → ℂ × ℝ → ℂ × ℝ := fun t q => (q.1, (1 - t) * q.2 + t * max q.2 a)
  have hc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q, e q ∈ A → e (c t q) ∈ A := fun t ht q hq => by
    rcases le_total q.2 a with h1 | h1
    · have h2 : (c t q).2 ≤ a := by
        simp only [c, max_eq_right h1]
        nlinarith [ht.1, ht.2]
      exact (hcyl _ _ h2).2 ((hcyl q.1 q.2 h1).1 hq)
    · have h2 : c t q = q := Prod.ext rfl (by
        simp only [c, max_eq_left h1]
        ring)
      rwa [h2]
  have hc1 : ∀ q, a ≤ (c 1 q).2 := fun q => by
    simp only [c, sub_self, zero_mul, one_mul, zero_add]
    exact le_max_right _ _
  let E := he.isOpenEmbedding.isEmbedding.toHomeomorph
  let g : A → ℂ × ℝ := fun x => E.symm ⟨r x, hre x⟩
  have hg : Continuous g := E.symm.continuous.comp (by fun_prop)
  have heg : ∀ x, e (g x) = r x := fun x => congrArg Subtype.val (E.apply_symm_apply ⟨r x, hre x⟩)
  have hcc : Continuous fun x : unitInterval × A => c x.1 (g x.2) := by
    simp only [c]
    fun_prop
  let F : C(unitInterval × A, A) := ⟨fun x => ⟨e (c x.1 (g x.2)), hc _ x.1.2 _ (by
    rw [heg]
    exact (r x.2).2)⟩, (he.contDiff.continuous.comp hcc).subtype_mk _⟩
  let f : C(A, A) := F.comp ⟨fun x => (1, x), by fun_prop⟩
  have hhom : (ContinuousMap.id A).Homotopic f := by
    refine ContinuousMap.Homotopic.trans ⟨H⟩ ⟨⟨F, fun x => Subtype.ext ?_, fun x => rfl⟩⟩
    show e (c 0 (g x)) = r x
    rw [← heg]
    congr 1
    simp [c]
  -- the lids as parts of the set
  let D' : 𝒞 → Set A := fun K => {x | (x : ℂ × ℝ) ∈ e '' D K}
  have hDA : ∀ K ∈ 𝒞, e '' D K ⊆ A := by
    rintro K hK _ ⟨q, hq, rfl⟩
    exact (hup q ((hD K hK).subset hq).1).2 (mem_biUnion hK hq)
  have hval : ∀ K : 𝒞, Subtype.val '' D' K = e '' D K := fun K => by
    rw [show D' K = Subtype.val ⁻¹' (e '' D K) from rfl, Subtype.image_preimage_coe,
      inter_eq_right.2 (hDA K K.2)]
  have hdis : Pairwise (Disjoint on D') := fun K K' hne => by
    refine disjoint_left.2 fun x ⟨q, hq, hqx⟩ ⟨q', hq', hqx'⟩ => ?_
    rw [he.injective (hqx.trans hqx'.symm)] at hq
    exact disjoint_left.1 (hd K.2 K'.2 (Subtype.val_injective.ne hne)) hq hq'
  have hcon : ∀ K, ContractibleSpace (D' K) := fun K => by
    have := (hD K K.2).contractibleSpace
    have h1 := (he.isOpenEmbedding.isEmbedding.homeomorphImage (D K)).symm
    exact ((IsEmbedding.subtypeVal.homeomorphImage (D' K)).trans
      ((Homeomorph.setCongr (hval K)).trans h1)).contractibleSpace
  have hfD : ∀ (K : 𝒞) x, f x ∈ D' K ↔ c 1 (g x) ∈ D K := fun K x => he.injective.mem_set_image
  have hcl : ∀ K, IsClosed (f ⁻¹' D' K) := fun K => by
    have h1 : f ⁻¹' D' K = (fun x => c 1 (g x)) ⁻¹' ({q : ℂ × ℝ | q.2 ≤ -1} ∪ D K) := by
      ext x
      refine (hfD K x).trans ⟨Or.inr, fun h1 => h1.resolve_left fun h2 => ?_⟩
      exact (ha.trans_le (hc1 (g x))).not_ge h2
    rw [h1]
    exact (hD K K.2).isClosed.preimage (hcc.comp (by fun_prop : Continuous fun x : A =>
      ((1 : unitInterval), x)))
  have hmem : ∀ x, ∃ K, f x ∈ D' K := fun x => by
    have h1 := (hup _ (ha.trans_le (hc1 (g x)))).1 (f x).2
    obtain ⟨K, hK, h2⟩ := mem_iUnion₂.1 h1
    exact ⟨⟨K, hK⟩, (hfD ⟨K, hK⟩ x).2 h2⟩
  have hmaps : ∀ K, MapsTo f (D' K) (D' K) := fun K x ⟨q, hq, hqx⟩ => by
    have h1 := (hD K K.2).subset hq
    have h2 : r x = x := (H.apply_one x).symm.trans (hH 1 x (hqx ▸ hbox q h1.1.le))
    have h3 : g x = q := he.injective (by rw [heg, h2, hqx])
    rw [hfD, h3]
    rcases le_total q.2 a with h4 | h4
    · have h5 : c 1 q = (q.1, a) := by simp [c, h4]
      rw [h5, hDa K K.2 _ _ ha le_rfl, ← hDa K K.2 q.1 q.2 h1.1 h4]
      exact hq
    · have h5 : c 1 q = q := by simp [c, h4]
      rwa [h5]
  rw [connectedComponentIn_eq_image hp]
  have : Finite 𝒞 := hf
  constructor
  · have := contractibleSpace_connectedComponent hdis hcon hhom hcl hmem ⟨p, hp⟩
    exact (IsEmbedding.subtypeVal.homeomorphImage
      (connectedComponent (⟨p, hp⟩ : A))).symm.contractibleSpace
  · have hsub : ∀ K : 𝒞, D' K ⊆ connectedComponent (⟨p, hp⟩ : A) ↔
        e '' D K ⊆ Subtype.val '' connectedComponent (⟨p, hp⟩ : A) := fun K => by
      rw [← hval, image_subset_image_iff Subtype.val_injective]
    obtain ⟨K, hK, hKu⟩ :=
      existsUnique_subset_connectedComponent hdis hcon hhom hcl hmem hmaps ⟨p, hp⟩
    exact ⟨K, ⟨K.2, (hsub K).1 hK⟩, fun K' hK' =>
      congrArg Subtype.val (hKu ⟨K', hK'.1⟩ ((hsub ⟨K', hK'.1⟩).2 hK'.2))⟩

end ComparisonTheorems.WehrliEmbedded
