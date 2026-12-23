/-
The axioms satisfied by the net of one-sided points.
-/
import Canon.Subfactor.GeneratedAlgebra
import Mathlib.Algebra.Star.Unitary
import Canon.Lemmas.ConformalNet.PairNet
import Canon.Lemmas.VonNeumann.EllTwoStandardForm

/-!
# The axioms of the net of one-sided points

The net of one-sided points satisfies locality, strong additivity, the split property, inner
covariance and the vacuum sector axiom; it is not continuous.

## Main results

* `ConformalNet.PairNet.locality`, `strongAdditivity`, `exists_splitHom`, `innerCovariance`: the
  axioms.
* `ConformalNet.PairNet.exists_amp_double`: the two sides of a double.
* `ConformalNet.PairNet.exists_extends_mirror`: the vacuum sector axiom at an end.
-/

open GroupVonNeumann VonNeumannAlgebra Filter Topology Set
open VonNeumannAlgebra.EllTwo
open scoped InnerProductSpace

noncomputable section

namespace ConformalNet.PairNet

open scoped Classical

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

open SmallNets (reverses)

variable {I J K : Interval} {S S' T : Type}

/-! ### Two segments -/

/-- Segments without common interior points share no sites. -/
theorem disjoint_range_site (f : Interval.Emb I K) (g : Interval.Emb J K)
    (h : Disjoint (interior f.range) (interior g.range)) (q : Site K)
    (hf : q ∈ Set.range (site f)) : q ∉ Set.range (site g) := by
  obtain ⟨c, d, -, hcd, -, hr⟩ := f.range_eq_Icc
  obtain ⟨c', d', -, hcd', -, hr'⟩ := g.range_eq_Icc
  rw [hr, hr', interior_Icc, interior_Icc, Set.Ioo_disjoint_Ioo] at h
  intro hg
  obtain ⟨hq, hqd, hqc⟩ := (mem_range_site f hr q).1 hf
  obtain ⟨hq', hqd', hqc'⟩ := (mem_range_site g hr' q).1 hg
  rcases Bool.eq_false_or_eq_true q.1.2 with hb | hb
  · exact absurd h (not_le.2 (max_lt (lt_min (hq.1.trans_lt (hqd hb)) (hq.1.trans_lt (hqd' hb)))
      (lt_min (hq'.1.trans_lt (hqd hb)) (hq'.1.trans_lt (hqd' hb)))))
  · exact absurd h (not_le.2 (max_lt (lt_min ((hqc hb).trans_le hq.2) ((hqc hb).trans_le hq'.2))
      (lt_min ((hqc' hb).trans_le hq.2) ((hqc' hb).trans_le hq'.2))))

/-- Two segments that cover one cover its sites. -/
theorem mem_range_site_or (f : Interval.Emb I K) (g : Interval.Emb J K)
    (h : f.range ∪ g.range = K.carrier) (q : Site K) :
    q ∈ Set.range (site f) ∨ q ∈ Set.range (site g) := by
  obtain ⟨c, d, -, hcd, -, hr⟩ := f.range_eq_Icc
  obtain ⟨c', d', -, hcd', -, hr'⟩ := g.range_eq_Icc
  rw [hr, hr'] at h
  rw [mem_range_site f hr, mem_range_site g hr']
  obtain ⟨⟨⟨y, hy⟩, b⟩, hb, hb'⟩ := q
  dsimp only at hb hb' ⊢
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  cases b
  · have hlo : K.lo < y := hb' rfl
    obtain ⟨z, hz, hz'⟩ := exists_between (show max (max K.lo (if c < y then c else K.lo))
        (max (if c' < y then c' else K.lo) (max (if d < y then d else K.lo)
          (if d' < y then d' else K.lo))) < y by
      split_ifs <;> simp [*])
    simp only [max_lt_iff] at hz
    obtain ⟨⟨hzK, hzc⟩, hzc', hzd, hzd'⟩ := hz
    have hzm : z ∈ Set.Icc c d ∪ Set.Icc c' d' := h ▸ ⟨hzK.le, hz'.le.trans hy.2⟩
    rcases hzm with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hc : c < y := ha.trans_lt hz'
      rw [if_pos hc] at hzc
      by_cases hd : d < y
      · rw [if_pos hd] at hzd
        exact absurd hb (not_le.2 hzd)
      · exact absurd (h1 ⟨hc.le, not_lt.1 hd⟩ (by simp)).2 (by simp [not_le.2 hc])
    · have hc : c' < y := ha.trans_lt hz'
      rw [if_pos hc] at hzc'
      by_cases hd : d' < y
      · rw [if_pos hd] at hzd'
        exact absurd hb (not_le.2 hzd')
      · exact absurd (h2 ⟨hc.le, not_lt.1 hd⟩ (by simp)).2 (by simp [not_le.2 hc])
  · have hhi : y < K.hi := hb rfl
    obtain ⟨z, hz, hz'⟩ := exists_between (show y < min (min K.hi (if y < c then c else K.hi))
        (min (if y < c' then c' else K.hi) (min (if y < d then d else K.hi)
          (if y < d' then d' else K.hi))) by
      split_ifs <;> simp [*])
    simp only [lt_min_iff] at hz'
    obtain ⟨⟨hzK, hzc⟩, hzc', hzd, hzd'⟩ := hz'
    have hzm : z ∈ Set.Icc c d ∪ Set.Icc c' d' := h ▸ ⟨hy.1.trans hz.le, hzK.le⟩
    rcases hzm with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hd : y < d := hz.trans_le hb
      by_cases hc : y < c
      · rw [if_pos hc] at hzc
        exact absurd ha (not_le.2 hzc)
      · exact absurd (h1 ⟨not_lt.1 hc, hd.le⟩ fun _ => hd).1 (by simp)
    · have hd : y < d' := hz.trans_le hb
      by_cases hc : y < c'
      · rw [if_pos hc] at hzc'
        exact absurd ha (not_le.2 hzc')
      · exact absurd (h2 ⟨not_lt.1 hc, hd.le⟩ fun _ => hd).1 (by simp)

/-! ### Operators on the sets of two disjoint images -/

/-- The product of the operators of two disjoint images. -/
theorem entry_mul_of_disjoint (φ : S → T) (hφ : Function.Injective φ) (ψ : S' → T)
    (hψ : Function.Injective ψ) (h : ∀ p ∈ Set.range φ, p ∉ Set.range ψ)
    (x : GroupL2 (Finset S) →L[ℂ] GroupL2 (Finset S))
    (y : GroupL2 (Finset S') →L[ℂ] GroupL2 (Finset S')) (s t : Finset T) :
    entry (amp (split φ hφ) x * amp (split ψ hψ) y) s t =
      if ∀ p, p ∉ Set.range φ → p ∉ Set.range ψ → (p ∈ s ↔ p ∈ t) then
        entry x (pull φ hφ s) (pull φ hφ t) * entry y (pull ψ hψ s) (pull ψ hψ t) else 0 := by
  let r := split φ hφ (pull φ hφ t, ((split φ hφ).symm s).2)
  have hr : (split φ hφ).symm r = (pull φ hφ t, ((split φ hφ).symm s).2) :=
    Equiv.symm_apply_apply _ _
  have hrt : pull φ hφ r = pull φ hφ t := congrArg Prod.fst hr
  have hrs : Agree φ s r :=
    (split_symm_snd_eq_iff φ hφ s r).1 (congrArg Prod.snd hr).symm
  rw [(hasSum_entry_mul _ _ s t).unique (hasSum_single r fun r' hr' => ?_)]
  · rw [entry_amp_split, entry_amp_split, if_pos hrs, hrt]
    have hps : pull ψ hψ r = pull ψ hψ s := by
      ext p
      simpa [pull] using (hrs (ψ p) fun hp => h _ hp ⟨p, rfl⟩).symm
    rw [hps, mul_ite, mul_zero]
    refine if_congr ⟨fun hA p hp hp' => (hrs p hp).trans (hA p hp'), fun hA p hp => ?_⟩ rfl rfl
    by_cases hpφ : p ∈ Set.range φ
    · obtain ⟨a, rfl⟩ := hpφ
      simpa [pull] using Finset.ext_iff.1 hrt a
    · exact ((hrs p hpφ).symm).trans (hA p hpφ hp)
  · rw [entry_amp_split, entry_amp_split]
    split_ifs with h1 h2
    · refine absurd ((split φ hφ).symm.injective (hr ▸ Prod.ext ?_ ?_)) hr'
      · ext a
        simpa [split, pull] using h2 (φ a) (h _ ⟨a, rfl⟩)
      · exact ((split_symm_snd_eq_iff φ hφ s r').2 h1).symm
    all_goals simp

/-- Disjoint images commute. -/
theorem amp_split_commute (φ : S → T) (hφ : Function.Injective φ) (ψ : S' → T)
    (hψ : Function.Injective ψ) (h : ∀ p ∈ Set.range φ, p ∉ Set.range ψ)
    (x : GroupL2 (Finset S) →L[ℂ] GroupL2 (Finset S))
    (y : GroupL2 (Finset S') →L[ℂ] GroupL2 (Finset S')) :
    amp (split φ hφ) x * amp (split ψ hψ) y = amp (split ψ hψ) y * amp (split φ hφ) x :=
  ext_entry fun s t => by
    rw [entry_mul_of_disjoint φ hφ ψ hψ h,
      entry_mul_of_disjoint ψ hψ φ hφ fun p hp hp' => h p hp' hp, mul_comm (entry y _ _)]
    exact if_congr ⟨fun hA p a b => hA p b a, fun hA p a b => hA p b a⟩ rfl rfl

/-- Locality. -/
theorem locality (f : Interval.Emb I K) (g : Interval.Emb J K)
    (h : Disjoint (interior f.range) (interior g.range)) (x : (net.alg I).Elements)
    (y : (net.alg J).Elements) : net.map f x * net.map g y = net.map g y * net.map f x :=
  Subtype.ext (amp_split_commute _ _ _ _ (disjoint_range_site f g h) _ _)

/-! ### Strong additivity -/

/-- An operator that commutes with those of two covering images is a scalar. -/
theorem exists_eq_smul_one (φ : S → T) (hφ : Function.Injective φ) (ψ : S' → T)
    (hψ : Function.Injective ψ) (h : ∀ p, p ∈ Set.range φ ∨ p ∈ Set.range ψ)
    (R : GroupL2 (Finset T) →L[ℂ] GroupL2 (Finset T))
    (h1 : ∀ x, amp (split φ hφ) x * R = R * amp (split φ hφ) x)
    (h2 : ∀ y, amp (split ψ hψ) y * R = R * amp (split ψ hψ) y) :
    ∃ c : ℂ, R = c • 1 := by
  obtain ⟨a, ha⟩ := exists_amp_swap_eq (split φ hφ) R h1
  obtain ⟨b, hb⟩ := exists_amp_swap_eq (split ψ hψ) R h2
  have ea : ∀ s t, entry R s t = if pull φ hφ s = pull φ hφ t then
      entry a ((split φ hφ).symm s).2 ((split φ hφ).symm t).2 else 0 := fun s t => by
    rw [← ha, entry_amp]; rfl
  have eb : ∀ s t, entry R s t = if pull ψ hψ s = pull ψ hψ t then
      entry b ((split ψ hψ).symm s).2 ((split ψ hψ).symm t).2 else 0 := fun s t => by
    rw [← hb, entry_amp]; rfl
  have hout : ∀ s t, Agree φ s t → entry R s s = entry R t t := fun s t hst => by
    rw [ea, ea t, if_pos rfl, if_pos rfl, (split_symm_snd_eq_iff φ hφ s t).2 hst]
  have hout' : ∀ s t, Agree ψ s t → entry R s s = entry R t t := fun s t hst => by
    rw [eb, eb t, if_pos rfl, if_pos rfl, (split_symm_snd_eq_iff ψ hψ s t).2 hst]
  refine ⟨entry R ∅ ∅, ext_entry fun s t => ?_⟩
  rw [entry_smul, entry_one]
  by_cases hst : s = t
  · subst hst
    rw [if_pos rfl, mul_one, hout s (s.filter fun p => p ∉ Set.range φ) fun p hp =>
        ⟨fun hs => Finset.mem_filter.2 ⟨hs, hp⟩, fun hs => (Finset.mem_filter.1 hs).1⟩,
      hout' (s.filter fun p => p ∉ Set.range φ) ∅ fun p hp =>
        iff_of_false (fun hs => (Finset.mem_filter.1 hs).2 ((h p).resolve_right hp))
          (Finset.notMem_empty p)]
  · rw [if_neg hst, mul_zero]
    obtain ⟨p, hp⟩ : ∃ p, ¬ (p ∈ s ↔ p ∈ t) := by
      by_contra hcon
      push Not at hcon
      exact hst (Finset.ext hcon)
    rcases h p with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · rw [ea, if_neg fun he => hp (by simpa [pull] using Finset.ext_iff.1 he u)]
    · rw [eb, if_neg fun he => hp (by simpa [pull] using Finset.ext_iff.1 he u)]

/-- Every operator is the oriented form of one. -/
theorem exists_op_eq (f : Interval.Emb I J) (x : Space I →L[ℂ] Space I) :
    ∃ y, op f y = amp (split (site f) (site_injective f)) x := by
  refine ⟨orient (reverses f) x, ?_⟩
  rw [op]
  cases reverses f
  · rfl
  · exact congrArg (amp _) (transpose_transpose conj_conj x)

/-- Strong additivity. -/
theorem strongAdditivity (f : Interval.Emb I K) (g : Interval.Emb J K)
    (h : f.range ∪ g.range = K.carrier) :
    (net.alg K).alg.IsGeneratedBy (Set.range (fun x => (net.map f x).1) ∪
      Set.range (fun y => (net.map g y).1)) := by
  refine ⟨fun z _ => mem_allOperators z, fun Q hQ z _ => ?_⟩
  rw [← VonNeumannAlgebra.commutant_commutant Q]
  refine mem_commutant_iff.2 fun R hR => ?_
  have hcomm : ∀ w ∈ Set.range (fun x => (net.map f x).1) ∪
      Set.range (fun y => (net.map g y).1), w * R = R * w := fun w hw =>
    mem_commutant_iff.1 hR w (hQ hw)
  obtain ⟨c, hc⟩ := exists_eq_smul_one (site f) (site_injective f) (site g) (site_injective g)
    (mem_range_site_or f g h) R
    (fun x => by
      obtain ⟨y, hy⟩ := exists_op_eq f x
      rw [← hy]
      exact hcomm _ (Or.inl ⟨⟨y, mem_allOperators y⟩, rfl⟩))
    (fun x => by
      obtain ⟨y, hy⟩ := exists_op_eq g x
      rw [← hy]
      exact hcomm _ (Or.inr ⟨⟨y, mem_allOperators y⟩, rfl⟩))
  rw [hc]
  exact (smul_mul_assoc c (1 : Space K →L[ℂ] Space K) z).trans
    ((congrArg (c • ·) (one_mul z)).trans
      ((mul_smul_comm c z (1 : Space K →L[ℂ] Space K)).trans (congrArg (c • ·) (mul_one z))).symm)

/-! ### The split property -/

theorem injective_left {φ : S → T} {ψ : S' → T} (h : Function.Injective (Sum.elim φ ψ)) :
    Function.Injective φ :=
  fun _ _ e => Sum.inl_injective (h e)

theorem injective_right {φ : S → T} {ψ : S' → T} (h : Function.Injective (Sum.elim φ ψ)) :
    Function.Injective ψ :=
  fun _ _ e => Sum.inr_injective (h e)

/-- Sets of the two parts and of the rest. -/
def joinParts (φ : S → T) (ψ : S' → T) (h : Function.Injective (Sum.elim φ ψ)) :
    (Finset S × Finset S') × Finset {p : T // p ∉ Set.range (Sum.elim φ ψ)} ≃ Finset T :=
  (Finset.sumEquiv.symm.toEquiv.prodCongr (Equiv.refl _)).trans (split (Sum.elim φ ψ) h)

theorem entry_amp_joinParts (φ : S → T) (ψ : S' → T) (h : Function.Injective (Sum.elim φ ψ))
    (x : GroupL2 (Finset S × Finset S') →L[ℂ] GroupL2 (Finset S × Finset S')) (s t : Finset T) :
    entry (amp (joinParts φ ψ h) x) s t =
      if Agree (Sum.elim φ ψ) s t then
        entry x (pull φ (injective_left h) s, pull ψ (injective_right h) s)
          (pull φ (injective_left h) t, pull ψ (injective_right h) t) else 0 := by
  rw [entry_amp]
  refine if_congr (split_symm_snd_eq_iff _ h s t) ?_ rfl
  congr 1 <;> ext a <;> simp [joinParts, split, pull]

theorem entry_amp_refl {P Q : Type} (x : GroupL2 P →L[ℂ] GroupL2 P) (a b : P × Q) :
    entry (amp (Equiv.refl (P × Q)) x) a b = if a.2 = b.2 then entry x a.1 b.1 else 0 :=
  entry_amp _ x a b

/-- Operators on a tensor product, as operators on `ℓ²` of the product. -/
def unsplit (P Q : Type) :
    (HilbertTensor (GroupL2 P) (GroupL2 Q) →L[ℂ] HilbertTensor (GroupL2 P) (GroupL2 Q)) →⋆ₐ[ℂ]
      (GroupL2 (P × Q) →L[ℂ] GroupL2 (P × Q)) :=
  ((splitting (Equiv.refl (P × Q))).conjStarAlgEquiv : _ →⋆ₐ[ℂ] _)

/-- The second factor of a product acts by the exchanged amplification. -/
theorem unsplit_rightAmp {P Q : Type} (y : GroupL2 Q →L[ℂ] GroupL2 Q) :
    unsplit P Q (rightAmp y) =
      amp ((Equiv.prodComm Q P).trans (Equiv.refl (P × Q))) y := ext_entry fun a b => by
  obtain ⟨p, q⟩ := a
  obtain ⟨p', q'⟩ := b
  rw [entry_amp]
  show ⟪delta (Equiv.refl (P × Q) (p, q)), splitting (Equiv.refl (P × Q)) (rightAmp y
      ((splitting (Equiv.refl (P × Q))).symm (delta (Equiv.refl (P × Q) (p', q')))))⟫_ℂ = _
  rw [← pairing_delta (Equiv.refl _) p' q', ← splitting_tensorVector,
    LinearIsometryEquiv.symm_apply_apply, rightAmp_tensorVector, splitting_tensorVector,
    ← pairing_delta (Equiv.refl _) p q, inner_pairing, orthonormal_iff_ite.1 orthonormal_delta]
  simp [entry]

/-- Operators on the product of two sets of sites, on all sites. -/
def joinHom (φ : S → T) (ψ : S' → T) (h : Function.Injective (Sum.elim φ ψ)) :
    (HilbertTensor (GroupL2 (Finset S)) (GroupL2 (Finset S')) →L[ℂ]
      HilbertTensor (GroupL2 (Finset S)) (GroupL2 (Finset S'))) →⋆ₐ[ℂ]
      (GroupL2 (Finset T) →L[ℂ] GroupL2 (Finset T)) :=
  (amp (joinParts φ ψ h)).comp (unsplit (Finset S) (Finset S'))

theorem tendsto_entry_unsplit {P Q : Type} {M : VonNeumannAlgebra (HilbertTensor (GroupL2 P) (GroupL2 Q))}
    (a b : P × Q) (z : M.toStarSubalgebra) :
    Tendsto (fun y : M.toStarSubalgebra => entry (unsplit P Q y.1) a b) (comap toWOT (𝓝 (toWOT z)))
      (𝓝 (entry (unsplit P Q z.1) a b)) := by
  have hk : ∀ T, entry (unsplit P Q T) a b =
      ⟪(splitting (Equiv.refl (P × Q))).symm (delta a),
        T ((splitting (Equiv.refl (P × Q))).symm (delta b))⟫_ℂ := fun T => by
    rw [← (splitting (Equiv.refl (P × Q))).inner_map_map, LinearIsometryEquiv.apply_symm_apply]
    rfl
  simp only [hk]
  exact ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1
    (tendsto_comap (f := toWOT)) _ _

theorem isNormalMap_joinHom (φ : S → T) (ψ : S' → T) (h : Function.Injective (Sum.elim φ ψ))
    (M : VonNeumannAlgebra (HilbertTensor (GroupL2 (Finset S)) (GroupL2 (Finset S')))) :
    IsNormalMap fun z : M.toStarSubalgebra => joinHom φ ψ h z.1 := by
  refine isNormalMap_of_entry _ (fun z => NonUnitalStarAlgHom.norm_apply_le (joinHom φ ψ h) z.1)
    fun s t z => ?_
  simp only [joinHom, StarAlgHom.comp_apply, entry_amp_joinParts]
  split_ifs
  exacts [tendsto_entry_unsplit _ _ z, tendsto_const_nhds]

/-- The product of two sets of sites, on all sites. -/
def splitHom (φ : S → T) (ψ : S' → T) (h : Function.Injective (Sum.elim φ ψ)) :
    NormalStarAlgHom
      (spatialTensor (allOperators (GroupL2 (Finset S))) (allOperators (GroupL2 (Finset S'))))
      (allOperators (GroupL2 (Finset T))) where
  toStarAlgHom := ((joinHom φ ψ h).comp (spatialTensor (allOperators (GroupL2 (Finset S)))
      (allOperators (GroupL2 (Finset S')))).toStarSubalgebra.subtype).codRestrict _
    fun _ => mem_allOperators _
  isNormal := isNormalMap_joinHom φ ψ h _

theorem splitHom_leftFactor (φ : S → T) (ψ : S' → T) (h : Function.Injective (Sum.elim φ ψ))
    (x : (allOperators (GroupL2 (Finset S))).toStarSubalgebra) :
    (splitHom φ ψ h (leftFactor _ x)).1 = amp (split φ (injective_left h)) x.1 := by
  show amp (joinParts φ ψ h) (amp (Equiv.refl _) x.1) = _
  refine ext_entry fun s t => ?_
  rw [entry_amp_joinParts, entry_amp_refl, entry_amp_split]
  have key : Agree (Sum.elim φ ψ) s t ∧ pull ψ (injective_right h) s = pull ψ (injective_right h) t ↔
      Agree φ s t := by
    have hh := agree_comp_iff (Sum.inl : S → S ⊕ S') (Sum.elim φ ψ) h s t
    rw [Sum.elim_comp_inl] at hh
    rw [hh]
    refine and_congr_right fun _ => ⟨fun he p hp => ?_, fun hA => ?_⟩
    · cases p with
      | inl a => exact absurd ⟨a, rfl⟩ hp
      | inr a => simpa [pull] using Finset.ext_iff.1 he a
    · ext a
      simpa [pull] using hA (Sum.inr a) (by simp)
  by_cases c : Agree φ s t
  · rw [if_pos c, if_pos (key.2 c).1, if_pos (key.2 c).2]
  · rw [if_neg c]
    split_ifs with a b
    exacts [absurd (key.1 ⟨a, b⟩) c, rfl, rfl]

theorem splitHom_rightFactor (φ : S → T) (ψ : S' → T) (h : Function.Injective (Sum.elim φ ψ))
    (y : (allOperators (GroupL2 (Finset S'))).toStarSubalgebra) :
    (splitHom φ ψ h (rightFactor _ y)).1 = amp (split ψ (injective_right h)) y.1 := by
  show amp (joinParts φ ψ h)
    (unsplit (Finset S) (Finset S') (rightAmp y.1)) = _
  rw [unsplit_rightAmp]
  refine ext_entry fun s t => ?_
  rw [entry_amp_joinParts, entry_amp, entry_amp_split]
  have key : Agree (Sum.elim φ ψ) s t ∧ pull φ (injective_left h) s = pull φ (injective_left h) t ↔
      Agree ψ s t := by
    have hh := agree_comp_iff (Sum.inr : S' → S ⊕ S') (Sum.elim φ ψ) h s t
    rw [Sum.elim_comp_inr] at hh
    rw [hh]
    refine and_congr_right fun _ => ⟨fun he p hp => ?_, fun hA => ?_⟩
    · cases p with
      | inr a => exact absurd ⟨a, rfl⟩ hp
      | inl a => simpa [pull] using Finset.ext_iff.1 he a
    · ext a
      simpa [pull] using hA (Sum.inl a) (by simp)
  by_cases c : Agree ψ s t
  · rw [if_pos c, if_pos (key.2 c).1]
    exact if_pos (key.2 c).2
  · rw [if_neg c]
    split_ifs with a b
    exacts [absurd (key.1 ⟨a, b⟩) c, rfl, rfl]

/-- The split property. -/
theorem exists_splitHom (f : Interval.Emb I K) (g : Interval.Emb J K) (hf : f.IsPreserving)
    (hg : g.IsPreserving) (h : Disjoint f.range g.range) :
    ∃ Φ : NormalStarAlgHom (spatialTensor (net.alg I).alg (net.alg J).alg) (net.alg K).alg,
      (∀ x, Φ (leftFactor _ x) = net.map f x) ∧ ∀ y, Φ (rightFactor _ y) = net.map g y := by
  have hinj : Function.Injective (Sum.elim (site f) (site g)) :=
    (site_injective f).sumElim (site_injective g) fun a b e =>
      disjoint_range_site f g (h.mono interior_subset interior_subset) _ ⟨a, rfl⟩ ⟨b, e.symm⟩
  refine ⟨splitHom _ _ hinj, fun x => Subtype.ext ?_, fun y => Subtype.ext ?_⟩
  · refine (splitHom_leftFactor (site f) (site g) hinj x).trans ?_
    show _ = amp _ (orient (reverses f) x.1)
    rw [SmallNets.reverses_eq_false hf]
    rfl
  · refine (splitHom_rightFactor (site f) (site g) hinj y).trans ?_
    show _ = amp _ (orient (reverses g) y.1)
    rw [SmallNets.reverses_eq_false hg]
    rfl

/-! ### Inner covariance -/

/-- A bijection of sites acts by a permutation of the configurations. -/
theorem exists_unitary_op_eq (f : Interval.Emb I I) (hp : f.IsPreserving)
    (hb : Function.Bijective (site f)) :
    ∃ U : Space I →L[ℂ] Space I, star U * U = 1 ∧ U * star U = 1 ∧
      ∀ x, op f x = U * x * star U := by
  let σ : Finset (Site I) ≃ Finset (Site I) := (Equiv.ofBijective _ hb).finsetCongr
  let U : Space I →L[ℂ] Space I := (lpReindex σ : _ →L[ℂ] _)
  have hU : star U = ((lpReindex σ).symm : _ →L[ℂ] _) := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact LinearIsometryEquiv.adjoint_eq_symm _
  refine ⟨U, hU ▸ ContinuousLinearMap.ext fun v => (lpReindex σ).symm_apply_apply v,
    hU ▸ ContinuousLinearMap.ext fun v => (lpReindex σ).apply_symm_apply v, fun x => ?_⟩
  refine ext_entry fun s t => ?_
  have hs : ∀ u, σ.symm u = pull (site f) (site_injective f) u := fun u => by
    refine (σ.symm_apply_eq).2 ?_
    ext p
    obtain ⟨a, rfl⟩ := hb.2 p
    simp [σ, pull]
  have hd : ∀ u, (lpReindex σ).symm (delta u) = delta (σ.symm u) := fun u => by
    refine (lpReindex σ).injective ?_
    rw [LinearIsometryEquiv.apply_symm_apply, lpReindex_delta, σ.apply_symm_apply]
  have hA : Agree (site f) s t := fun p hp => absurd (hb.2 p) hp
  rw [entry_op, if_pos hA, entry_orient, SmallNets.reverses_eq_false hp, hU, ← hs, ← hs]
  show _ = ⟪delta s, lpReindex σ (x ((lpReindex σ).symm (delta t)))⟫_ℂ
  rw [← (lpReindex σ).symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply, hd, hd]
  rfl

/-- Inner covariance. -/
theorem innerCovariance (f : Interval.Emb I I) (hr : f.range = I.carrier)
    (hfix : ∃ ε > (0 : ℝ), ∀ x : I.carrier,
      (x : ℝ) < I.lo + ε ∨ I.hi - ε < (x : ℝ) → f x = x) :
    ∃ u ∈ unitary (net.alg I).Elements, ∀ x, net.map f x = u * x * star u := by
  obtain ⟨ε, hε, hfix⟩ := hfix
  have hlo := hfix ⟨I.lo, I.lo_mem⟩ (Or.inl (lt_add_of_pos_right _ hε))
  have hhi := hfix ⟨I.hi, I.hi_mem⟩ (Or.inr (sub_lt_self _ hε))
  have hp : f.IsPreserving := f.isPreserving_or_strictAnti.resolve_right fun ha => by
    have h' := ha (Interval.Emb.lo_lt_hi I)
    rw [hlo, hhi] at h'
    exact lt_asymm h' (Interval.Emb.lo_lt_hi I)
  have hb : Function.Bijective (site f) := ⟨site_injective f, fun q =>
    (mem_range_site f (c := I.lo) (d := I.hi) hr q).2 ⟨q.1.1.2, q.2.1, q.2.2⟩⟩
  obtain ⟨U, h1, h2, h3⟩ := exists_unitary_op_eq f hp hb
  exact ⟨⟨U, mem_allOperators U⟩, Unitary.mem_iff.2 ⟨Subtype.ext h1, Subtype.ext h2⟩,
    fun x => Subtype.ext (h3 x.1)⟩

/-! ### The double -/

/-- Sets of sites of the two halves of a double are sets of its sites. -/
theorem exists_doubleEquiv {J D : Interval} (σ τ : Interval.Emb J D)
    (hd : Disjoint (interior σ.range) (interior τ.range)) (hc : σ.range ∪ τ.range = D.carrier) :
    ∃ e : Finset (Site J) × Finset (Site J) ≃ Finset (Site D),
      (∀ u, pull (site σ) (site_injective σ) (e u) = u.1) ∧
        (∀ u, pull (site τ) (site_injective τ) (e u) = u.2) ∧
        (∀ u v, Agree (site σ) (e u) (e v) ↔ u.2 = v.2) ∧
        ∀ u v, Agree (site τ) (e u) (e v) ↔ u.1 = v.1 := by
  have hb : Function.Bijective (Sum.elim (site σ) (site τ)) :=
    ⟨(site_injective σ).sumElim (site_injective τ) fun a b e =>
      disjoint_range_site σ τ hd _ ⟨a, rfl⟩ ⟨b, e.symm⟩, fun q =>
      (mem_range_site_or σ τ hc q).elim (fun ⟨a, ha⟩ => ⟨Sum.inl a, ha⟩)
        fun ⟨a, ha⟩ => ⟨Sum.inr a, ha⟩⟩
  let e : Finset (Site J) × Finset (Site J) ≃ Finset (Site D) :=
    Finset.sumEquiv.symm.toEquiv.trans (Equiv.ofBijective _ hb).finsetCongr
  have hmem : ∀ u z, Sum.elim (site σ) (site τ) z ∈ e u ↔ z ∈ u.1.disjSum u.2 := fun u z =>
    Finset.mem_map' _
  have h1 : ∀ u a, site σ a ∈ e u ↔ a ∈ u.1 := fun u a =>
    (hmem u (Sum.inl a)).trans Finset.inl_mem_disjSum
  have h2 : ∀ u a, site τ a ∈ e u ↔ a ∈ u.2 := fun u a =>
    (hmem u (Sum.inr a)).trans Finset.inr_mem_disjSum
  refine ⟨e, fun u => ?_, fun u => ?_, fun u v => ?_, fun u v => ?_⟩
  · ext a; simp [pull, h1]
  · ext a; simp [pull, h2]
  · constructor
    · intro h
      ext a
      simpa [h2] using h (site τ a) fun hm => disjoint_range_site σ τ hd _ hm ⟨a, rfl⟩
    · intro h p hp
      obtain ⟨a, rfl⟩ := (mem_range_site_or σ τ hc p).resolve_left hp
      rw [h2, h2, h]
  · constructor
    · intro h
      ext a
      simpa [h1] using h (site σ a) fun hm => disjoint_range_site σ τ hd _ ⟨a, rfl⟩ hm
    · intro h p hp
      obtain ⟨a, rfl⟩ := (mem_range_site_or σ τ hc p).resolve_right hp
      rw [h1, h1, h]

/-- The two halves of a double act from the two sides on the square of the sites of an interval
that contains one of them. -/
theorem exists_amp_double {I J D : Interval} (j : Interval.Emb J I) (σ τ : Interval.Emb J D)
    (hj : j.IsPreserving) (hσ : σ.IsPreserving) (hτ : ¬ τ.IsPreserving)
    (hd : Disjoint (interior σ.range) (interior τ.range)) (hc : σ.range ∪ τ.range = D.carrier) :
    ∃ (R : Type) (e : Finset (Site D) × R ≃ Finset (Site I) × Finset (Site I)), ∀ x,
      amp e (op σ x) = amp (Equiv.refl _) (op j x) ∧
        amp e (op τ x) = amp (Equiv.prodComm _ _) (transpose (conj _) (op j x)) := by
  obtain ⟨eD, hp1, hp2, hA1, hA2⟩ := exists_doubleEquiv σ τ hd hc
  let ej := split (site j) (site_injective j)
  refine ⟨_, (eD.symm.prodCongr (Equiv.refl _)).trans
    ((Equiv.prodProdProdComm _ _ _ _).trans (ej.prodCongr ej)), fun x => ⟨?_, ?_⟩⟩ <;>
    refine ext_entry fun a b => ?_
  all_goals
    obtain ⟨a, a'⟩ := a
    obtain ⟨b, b'⟩ := b
    have hs : ∀ u v : Finset (Site I), u = v ↔
        (ej.symm u).1 = (ej.symm v).1 ∧ (ej.symm u).2 = (ej.symm v).2 := fun u v => by
      rw [← Prod.ext_iff, ej.symm.injective.eq_iff]
    have hag : ∀ u v : Finset (Site I), Agree (site j) u v ↔ (ej.symm u).2 = (ej.symm v).2 :=
      fun u v => (split_symm_snd_eq_iff _ _ u v).symm
    have hpl : ∀ u : Finset (Site I), pull (site j) (site_injective j) u = (ej.symm u).1 :=
      fun u => rfl
  · rw [entry_amp, entry_amp_refl, entry_op, entry_op, entry_orient, entry_orient,
      SmallNets.reverses_eq_false hσ, SmallNets.reverses_eq_false hj]
    simp [hp1, hA1, hag, hpl, hs a' b', ← ite_and, and_comm, and_left_comm]
  · rw [entry_amp, entry_amp, entry_transpose, entry_op, entry_op, entry_orient, entry_orient,
      SmallNets.reverses_eq_true hτ, SmallNets.reverses_eq_false hj]
    simp [hp2, hA2, hag, hpl, hs a b, ← ite_and, eq_comm, and_comm, and_assoc]

/-- The two actions of an interval that shares an end with `I` extend to its double at that end. -/
theorem exists_extends_mirror {I J D : Interval} (j : Interval.Emb J I)
    (σ τ : Interval.Emb J D) (c : ℝ) (hj : j.IsPreserving) (hσc : ∀ x, (σ x : ℝ) = x)
    (hτc : ∀ x, (τ x : ℝ) = 2 * c - x) (hc : c = J.lo ∨ c = J.hi)
    (hlo : D.lo = min J.lo (2 * c - J.hi)) (hhi : D.hi = max J.hi (2 * c - J.lo)) :
    ∃ (S : StandardForm (net.alg I).alg)
      (Φ : (net.alg D).Elements →⋆ₐ[ℂ] (S.space →L[ℂ] S.space)),
      IsNormalMap (fun z => Φ z) ∧ (∀ x, Φ (net.map σ x) = S.rep (net.map j x)) ∧
        ∀ x, Φ (net.map τ x) = (S.right (net.map j x)).unop := by
  have hσ : σ.IsPreserving := fun a b h => by
    rw [← Subtype.coe_lt_coe, hσc, hσc]
    exact h
  have hτ : ¬ τ.IsPreserving := (Interval.Emb.not_isPreserving_iff τ).2 fun a b h => by
    rw [← Subtype.coe_lt_coe, hτc, hτc]
    exact sub_lt_sub_left (Subtype.coe_lt_coe.2 h) _
  have hrσ : σ.range = Icc J.lo J.hi := by
    ext t
    exact ⟨fun ⟨x, hx⟩ => ((hσc x).symm.trans hx) ▸ x.2, fun ht => ⟨⟨t, ht⟩, hσc _⟩⟩
  have hrτ : τ.range = Icc (2 * c - J.hi) (2 * c - J.lo) := by
    ext t
    refine ⟨fun ⟨x, hx⟩ => ?_, fun ht => ⟨⟨2 * c - t, ?_⟩, ?_⟩⟩
    · rw [← hx]
      exact ⟨by simp only [hτc]; linarith [x.2.2], by simp only [hτc]; linarith [x.2.1]⟩
    · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · simp [hτc]
  obtain ⟨R, e, he⟩ := exists_amp_double j σ τ hj hσ hτ
    (by
      rw [hrσ, hrτ, interior_Icc, interior_Icc, Set.Ioo_disjoint_Ioo]
      rcases hc with rfl | rfl
      · exact le_max_of_le_left (min_le_of_right_le (by linarith))
      · exact le_max_of_le_right (min_le_of_left_le (by linarith)))
    (by
      rw [hrσ, hrτ, Interval.carrier, hlo, hhi, Icc_union_Icc']
      · rcases hc with rfl | rfl <;> linarith [J.lt]
      · rcases hc with rfl | rfl <;> linarith [J.lt])
  refine ⟨EllTwo.standard (Finset (Site I)),
    (amp e).comp (net.alg D).alg.toStarSubalgebra.subtype, isNormalMap_amp e _,
    fun x => (he x.1).1, fun x => (he x.1).2⟩

end ConformalNet.PairNet
