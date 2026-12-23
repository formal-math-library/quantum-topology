/-
Surfaces in the cylinder whose components are discs, and their records.
-/
import Canon.Lemmas.Bordism.EulerContractible
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.DiscBasisValues
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.SurfaceNeck

/-!
# Surfaces made of discs

A contractible component of a surface in the solid cylinder is a disc: it has genus `0` and one
boundary circle.  So a surface all of whose components are contractible, with at most one dot on
each, is recorded by a family of disks, and every family of disks records such a surface.  A further
sphere with three dots in a ball off the surface adds one closed component to the record.

## Main results

* `ComparisonTheorems.WehrliEmbedded.exists_equiv_isDisks`,
  `ComparisonTheorems.WehrliEmbedded.exists_equiv_isDisks_of_lids`: the records are the families of disks.
* `ComparisonTheorems.WehrliEmbedded.Records.addSphere`: a further sphere.
-/

open Set Metric Function Topology BarNatan BarNatan.CylinderCobordism FurtherNotions AlgebraicTopology

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

open FurtherNotions.AnnularCobordism

variable {k : ℕ} {X Y : Smoothing k} {p : Fin k → ℂ} {γ : X.Loop → Set ℂ} {γ' : Y.Loop → Set ℂ}
  {T T' : Set ℂ} {S S' D D' : Set (ℂ × ℝ)}

/-- If there is only one circle made of the ports in `K`, then they all lie on it. -/
theorem onCircle_of_circleCount_eq_one {K : Finset (Port X Y)} (h : circleCount X Y K = 1)
    {x y : Port X Y} (hx : x ∈ K) (hy : y ∈ K) : X.OnCircle Y x y := by
  have hl : ∀ l : X.Loop ⊕ Y.Loop, Sum.inr l ∈ K → l ∈ Finset.univ.filter fun l => Sum.inr l ∈ K :=
    fun l hl => Finset.mem_filter.2 ⟨Finset.mem_univ l, hl⟩
  have hi : ∀ i : Fin k, Sum.inl i ∈ K → Finset.univ.filter (X.SameCircle Y i) ∈
      (Finset.univ.filter fun i : Fin k => Sum.inl i ∈ K).image
        fun i => Finset.univ.filter (X.SameCircle Y i) := fun i hi =>
    Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)
  unfold circleCount at h
  rcases x with i | l <;> rcases y with j | m
  · have h1 := Finset.card_le_one.1 (show _ ≤ 1 by omega) _ (hi i hx) _ (hi j hy)
    have h2 : j ∈ Finset.univ.filter (X.SameCircle Y j) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ j, ⟨0, j.pos⟩, Or.inl rfl⟩
    exact (Finset.mem_filter.1 (h1.symm.subset h2)).2
  · have h1 := Finset.card_pos.2 ⟨_, hi i hx⟩
    have h2 := Finset.card_pos.2 ⟨_, hl m hy⟩
    omega
  · have h1 := Finset.card_pos.2 ⟨_, hi j hy⟩
    have h2 := Finset.card_pos.2 ⟨_, hl l hx⟩
    omega
  · exact Finset.card_le_one.1 (show _ ≤ 1 by omega) _ (hl l hx) _ (hl m hy)

/-- **A contractible component is a disc.** -/
theorem Pieces.AreComponents.genus_eq_zero {P : Pieces X Y (pieces S)}
    (h : P.AreComponents p γ γ' D) (hp : Injective p) (hX : RecordsCurve p T X γ)
    (hY : RecordsCurve p T' Y γ') (hS : IsCobordism (range p) T T' S) (K : pieces S)
    [ContractibleSpace K] : P.genus K = 0 ∧ circleCount X Y (P.ports K) = 1 := by
  have h1 := (h.isOfType hp hX hY hS K).eulerCharacteristic_eq_of_compact.2
  rw [BordismB.eulerCharacteristic_eq_one_of_contractibleSpace] at h1
  omega

/-- **The families of disks are the records of a surface made of discs**, one for each set of its
components: these components carry one dot, the others none. -/
theorem exists_equiv_isDisks (hp : Injective p) (hX : RecordsCurve p T X γ)
    (hY : RecordsCurve p T' Y γ') (hS : IsCobordism (range p) T T' S)
    (hc : ∀ K ∈ pieces S, ContractibleSpace K) :
    ∃ φ : Set (pieces S) ≃ {C : DottedCobordism X Y // C.IsDisks}, ∀ (𝒦 : Set (pieces S))
      (D : Set (ℂ × ℝ)), (∀ K ∈ 𝒦, (D ∩ K).encard = 1) → (∀ K ∉ 𝒦, D ∩ K = ∅) →
        Records p γ γ' S D (φ 𝒦) := by
  classical
  have := ((finite_pieces_of_isNeatSurface hS.2.2.2.2.1 hS.2.2.1 hS.2.2.2.1).1).fintype
  obtain ⟨P, hP⟩ := exists_areComponents hX hY hS finite_empty
  have hdisc : ∀ K : pieces S, P.genus K = 0 ∧ circleCount X Y (P.ports K) = 1 := fun K =>
    have := hc K K.2
    hP.genus_eq_zero hp hX hY hS K
  have hport : ∀ K : pieces S, ∃ x, P.piece x = K := fun K => by
    by_contra! h
    have h1 : P.ports K = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => h x (P.mem_ports.1 hx)
    have h2 := (hdisc K).2
    rw [h1] at h2
    simp [circleCount] at h2
  -- the components with dots
  let Q : Set (pieces S) → Pieces X Y (pieces S) := fun 𝒦 =>
    { P with dots := fun K => if K ∈ 𝒦 then 1 else 0 }
  have hQd : ∀ 𝒦 K, (Q 𝒦).dots K = if K ∈ 𝒦 then 1 else 0 := fun _ _ => rfl
  have hrel : ∀ x y, P.piece x = P.piece y ↔ X.OnCircle Y x y := fun x y =>
    ⟨fun h => onCircle_of_circleCount_eq_one (hdisc _).2 (P.mem_ports.2 h) (P.mem_ports.2 rfl),
      fun h => P.record.rel_of_onCircle h⟩
  have hQ : ∀ 𝒦, (Q 𝒦).record.IsDisks := fun 𝒦 => by
    refine ⟨?_, fun y => ⟨⟨(hdisc _).1, fun z hz => (hrel y z).1 hz⟩, ?_⟩⟩
    · rw [Pieces.closed_record]
      refine Finset.sum_eq_zero fun K hK => absurd ?_ (Finset.mem_filter.1 hK).2
      exact hport K
    · show (if _ then 1 else 0) ≤ 1
      split_ifs <;> omega
  refine ⟨Equiv.ofBijective (fun 𝒦 => ⟨(Q 𝒦).record, hQ 𝒦⟩) ⟨fun 𝒦 𝒦' h => ?_, fun C => ?_⟩,
    fun 𝒦 D h1 h0 => ?_⟩
  · ext K
    obtain ⟨x, rfl⟩ := hport K
    have h1 : (if P.piece x ∈ 𝒦 then 1 else 0) = if P.piece x ∈ 𝒦' then 1 else 0 :=
      congrArg (fun C : {C : DottedCobordism X Y // C.IsDisks} => C.1.dots x) h
    by_cases h2 : P.piece x ∈ 𝒦 <;> by_cases h3 : P.piece x ∈ 𝒦' <;> simp_all
  · refine ⟨{K | ∃ x, P.piece x = K ∧ C.1.dots x = 1}, Subtype.ext (DottedCobordism.ext'
      (fun x y => ?_) (fun x => ?_) (fun x => ?_) ?_)⟩
    · exact (hrel x y).trans (rel_iff_of_isDisks C.2 x y).symm
    · exact ((hdisc _).1).trans (C.2.2 x).1.1.symm
    · refine (hQd _ _).trans ?_
      by_cases h : C.1.dots x = 1
      · rw [if_pos ⟨x, rfl, h⟩, h]
      · rw [if_neg]
        · have := (C.2.2 x).2
          omega
        · rintro ⟨y, hy, hy1⟩
          exact h ((C.1.dots_congr y x (C.1.rel_of_onCircle ((hrel y x).1 hy))).symm.trans hy1)
    · exact (hQ _).1.trans C.2.1.symm
  · refine Pieces.AreComponents.records (P := Q 𝒦) ⟨hP.portSet_subset, fun K => ⟨?_, ?_⟩⟩ hX hY hS
    · exact (hP.hasGenusAndDots K).1
    · rw [hQd]
      split_ifs with h
      · exact h1 K h
      · rw [h0 K h, encard_empty, Nat.cast_zero]

/-- **The families of disks are the records of a surface with dots on its lids.**  Let every
component of the surface be contractible and contain exactly one lid, and let some lids carry one
dot. -/
theorem exists_equiv_isDisks_of_lids (hp : Injective p) (hX : RecordsCurve p T X γ)
    (hY : RecordsCurve p T' Y γ') (hS : IsCobordism (range p) T T' S) {ι : Type*}
    {A : ι → Set (ℂ × ℝ)} (hA : ∀ i, IsPreconnected (A i)) (hAS : ∀ i, A i ⊆ S)
    (hc : ∀ K ∈ pieces S, ContractibleSpace K ∧ ∃! i, A i ⊆ K) {x : ι → ℂ × ℝ}
    (hx : ∀ i, x i ∈ A i) : ∃ σ : Set ι ≃ {C : DottedCobordism X Y // C.IsDisks},
      ∀ s, Records p γ γ' S (x '' s) (σ s) := by
  obtain ⟨φ, hφ⟩ := exists_equiv_isDisks hp hX hY hS fun K hK => (hc K hK).1
  -- the component of a lid
  let f : ι → pieces S := fun i => ⟨_, mem_image_of_mem _ (hAS i (hx i))⟩
  have hf : ∀ {i} {K : pieces S}, x i ∈ (K : Set (ℂ × ℝ)) ↔ f i = K := fun {i K} => by
    obtain ⟨_, a, -, rfl⟩ := K
    refine ⟨fun h => Subtype.ext (connectedComponentIn_eq h).symm, fun h => ?_⟩
    rw [← h]
    exact mem_connectedComponentIn (hAS i (hx i))
  have hfA : ∀ i, A i ⊆ f i := fun i => (hA i).subset_connectedComponentIn (hx i) (hAS i)
  have hbij : Bijective f := ⟨fun i j h => (hc _ (f i).2).2.unique (hfA i) (h ▸ hfA j),
    fun K => (hc K K.2).2.exists.imp fun i hi => hf.1 (hi (hx i))⟩
  refine ⟨(Equiv.Set.congr (Equiv.ofBijective f hbij)).trans φ, fun s => hφ _ _ ?_ fun K hK => ?_⟩
  · rintro _ ⟨i, hi, rfl⟩
    refine encard_eq_one.2 ⟨x i, Subset.antisymm ?_ (singleton_subset_iff.2
      ⟨mem_image_of_mem x hi, hf.2 rfl⟩)⟩
    rintro _ ⟨⟨j, -, rfl⟩, hj⟩
    exact congrArg x (hbij.1 (hf.1 hj))
  · refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨⟨i, hi, rfl⟩, hiK⟩
    exact hK ⟨i, hi, hf.1 hiK⟩

/-- **A further sphere** with `d` dots in a ball off the surface is a further closed component of
the record. -/
theorem Records.addSphere {C : DottedCobordism X Y} (h : Records p γ γ' S D C)
    (hX : RecordsCurve p T X γ) (hY : RecordsCurve p T' Y γ') (hS' : IsCobordism (range p) T T' S')
    (hDS : D' ⊆ S') {e : ℂ × ℝ → ℂ × ℝ} (he : IsOpenEmbedding e)
    (hei : range e ⊆ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1) (hs : e ⁻¹' S' = sphere)
    (hs0 : e ⁻¹' S = ∅) (hout : S \ range e = S' \ range e) (hout' : D \ range e = D' \ range e)
    {d : ℕ} (hd : (e ⁻¹' D').encard = d) : Records p γ γ' S' D' (C.addClosed 0 d) := by
  have hSe : S \ range e = S := sdiff_eq_left.2 (disjoint_left.2 fun x hx hxe => by
    obtain ⟨q, rfl⟩ := hxe
    exact (hs0 ▸ hx : q ∈ (∅ : Set (ℂ × ℝ))))
  obtain ⟨hp, hn⟩ := pieces_of_sphere hS'.2.2.1.isClosed he hs
  rw [← hout, hSe] at hp hn
  have hK : e '' sphere ∈ pieces S' := hp.ge (mem_insert _ _)
  -- the type of the sphere
  have hF : HasGenusAndDots D' (e '' sphere) 0 d := by
    obtain ⟨P, hP⟩ := exists_areComponents hX hY hS' finite_empty
    have h1 := (hP.hasGenusAndDots ⟨_, hK⟩).1
    rw [hP.genus_eq_zero_of_sphere he hK] at h1
    refine ⟨h1, ?_⟩
    have h2 : D' ∩ e '' sphere = e '' (e ⁻¹' D') := by
      rw [image_preimage_eq_inter_range]
      refine Subset.antisymm (inter_subset_inter_right _ (image_subset_range _ _)) ?_
      rintro _ ⟨hx, q, rfl⟩
      exact ⟨hx, q, hs.subset (hDS hx), rfl⟩
    rw [h2, he.injective.encard_image, hd]
  -- the other components
  have hold : ∀ K ∈ pieces S, ∀ {g n : ℕ}, HasGenusAndDots D' K g n ↔ HasGenusAndDots D K g n := by
    intro K hK g n
    have h1 : D' ∩ K = D ∩ K := by
      ext x
      refine and_congr_left fun hx => ?_
      have hxe : x ∉ range e := (hSe.ge (subset_of_mem_pieces hK hx)).2
      have := Set.ext_iff.1 hout' x
      simp only [mem_sdiff, hxe, not_false_eq_true, and_true] at this
      exact this.symm
    rw [HasGenusAndDots, h1]
    rfl
  refine ⟨fun x => ?_, fun a b => ?_⟩
  · obtain ⟨K, hK, hK', hK''⟩ := h.1 x
    exact ⟨K, hp.ge (mem_insert_of_mem _ hK), (hold K hK).2 hK', hK''⟩
  · have h1 : (C.addClosed 0 d).closed.count (a, b) =
        C.closed.count (a, b) + if (a, b) = (0, d) then 1 else 0 := Multiset.count_cons _ _ _
    have h2 : {K ∈ pieces S' | K ⊆ ball 0 1 ×ˢ Ioo 0 1 ∧ HasGenusAndDots D' K a b} =
        {K ∈ pieces S | K ⊆ ball 0 1 ×ˢ Ioo 0 1 ∧ HasGenusAndDots D K a b} ∪
          {K | K = e '' sphere ∧ (a, b) = (0, d)} := by
      ext K
      simp only [hp, mem_ofPred_eq, mem_insert_iff, mem_union]
      constructor
      · rintro ⟨rfl | hK, hi, hg⟩
        · obtain ⟨rfl, rfl⟩ := hg.unique hF
          exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl ⟨hK, hi, (hold K hK).1 hg⟩
      · rintro (⟨hK, hi, hg⟩ | ⟨rfl, hab⟩)
        · exact ⟨Or.inr hK, hi, (hold K hK).2 hg⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
          exact ⟨Or.inl rfl, (image_subset_range _ _).trans hei, hF⟩
    change ((C.addClosed 0 d).closed.count (a, b) : ℕ∞) = Set.encard {K ∈ pieces S' | _}
    rw [h1, h2, encard_union_eq, Nat.cast_add, h.2]
    · congr 1
      split_ifs with hab
      · simp [hab]
      · simp [hab]
    · exact disjoint_left.2 fun K hK hK' => hn (hK'.1 ▸ hK.1)

end ComparisonTheorems.WehrliEmbedded
