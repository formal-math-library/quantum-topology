import Canon.CobordismLow.DimensionOne.Proofs.Circles.Pullback
import Canon.CobordismLow.DimensionOne.Proofs.Circles.Regular

/-!
# Validity of cuts near a parameter

Validity of a cut set is checked parameter by parameter and so is kept by pullbacks along
continuous maps.  When a cut set valid at a parameter misses all intervals there, it is valid at
all nearby parameters: a nearby compact piece without a cut would, by local connectedness of the
members and compactness between the first and the last interval, give one at the parameter.

A cut set is valid only on families without level pieces: nonempty compact pieces of constant time.

## Main definitions

* `CobordismLow.DimensionOne.IsValidAt`: validity at one parameter.
* `CobordismLow.DimensionOne.HasNoLevelPiece`: families without level pieces.

## Main results

* `CobordismLow.DimensionOne.IsValidAt.eventually`: openness of validity.
* `CobordismLow.DimensionOne.IsValid.hasNoLevelPiece`.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism
open scoped Topology

namespace CobordismLow.DimensionOne

variable {m : ℕ} {k : Fin 1 → ℕ} {a b : SimplexCategory}

/-- A cut set is valid at a parameter: each cut is an interval of the grid or misses it, is
regular, and every nonempty compact piece of the member meets one. -/
structure IsValidAt (S : CutSet) (σ : BordismFamily 1 m k a.len)
    (s : Canon.TopologicalSimplex a.len) : Prop where
  eq_or_disjoint : ∀ J ∈ S.cuts, ∀ j, J = ((σ.intervals 0).lo j s, (σ.intervals 0).hi j s) ∨
    Disjoint (Icc J.1 J.2) (Icc ((σ.intervals 0).lo j s) ((σ.intervals 0).hi j s))
  regular : ∀ J ∈ S.cuts, ∀ t ∈ Icc J.1 J.2, IsRegularTime σ s t
  meets : ∀ U : Set (Canon.Bordism.Ambient 1), IsOpen U → IsCompact (U ∩ memberAt σ s) →
    (U ∩ memberAt σ s).Nonempty → ∃ J ∈ S.cuts, ∃ e ∈ U ∩ memberAt σ s, e.2 0 ∈ Icc J.1 J.2

/-- Validity is validity at every parameter. -/
theorem isValid_iff_forall_isValidAt {S : CutSet} {σ : BordismFamily 1 m k a.len} :
    IsValid S σ ↔ ∀ s, IsValidAt S σ s :=
  ⟨fun h s => ⟨fun J hJ => h.eq_or_disjoint J hJ s, fun J hJ => h.regular J hJ s, h.meets s⟩,
    fun h => ⟨fun J hJ s => (h s).eq_or_disjoint J hJ, fun J hJ s => (h s).regular J hJ,
      fun s => (h s).meets⟩⟩

/-- The members of a pullback are members of the family. -/
theorem memberAt_pullFamily {a b : ℕ}
    (u : C(Canon.TopologicalSimplex a, Canon.TopologicalSimplex b))
    (σ : BordismFamily 1 m k b) (s : Canon.TopologicalSimplex a) :
    memberAt (pullFamily u σ) s = memberAt σ (u s) :=
  fibre_total_pullFamily u σ s

/-- Validity at a parameter of a pullback is validity at its image. -/
theorem isValidAt_pullFamily_iff {S : CutSet}
    (u : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex b.len))
    {σ : BordismFamily 1 m k b.len} {s : Canon.TopologicalSimplex a.len} :
    IsValidAt S (pullFamily u σ) s ↔ IsValidAt S σ (u s) := by
  have hm := memberAt_pullFamily u σ s
  have ht : ∀ e, verticalTangent (pullFamily u σ).total (e, s) =
      verticalTangent σ.total (e, u s) := fun e => by
    simp only [verticalTangent, fibre_total_pullFamily]
  have hr : ∀ t, IsRegularTime (pullFamily u σ) s t ↔ IsRegularTime σ (u s) t := fun t => by
    simp only [IsRegularTime, hm, ht]
  exact ⟨fun h => ⟨h.eq_or_disjoint, fun J hJ t ht => (hr t).1 (h.regular J hJ t ht),
    fun U hU => by simpa only [hm] using h.meets U hU⟩, fun h => ⟨h.eq_or_disjoint,
      fun J hJ t ht => (hr t).2 (h.regular J hJ t ht),
      fun U hU => by simpa only [hm] using h.meets U hU⟩⟩

/-- A cut set valid on a family is valid on its pullbacks. -/
theorem IsValid.pull {S : CutSet} {σ : BordismFamily 1 m k b.len} (h : IsValid S σ)
    (u : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex b.len)) :
    IsValid S (pullFamily u σ) :=
  isValid_iff_forall_isValidAt.2 fun s =>
    (isValidAt_pullFamily_iff u).2 (isValid_iff_forall_isValidAt.1 h (u s))

variable {σ : BordismFamily 1 m k a.len}

/-- Near a parameter the members have no critical time in a closed interval without one there. -/
theorem eventually_isRegularTime {s₀ : Canon.TopologicalSimplex a.len}
    {K : Set ℝ} (hK : IsClosed K) (h : ∀ t ∈ K, IsRegularTime σ s₀ t) :
    ∀ᶠ s in 𝓝 s₀, ∀ t ∈ K, IsRegularTime σ s t := by
  have hc : IsCompact (Prod.snd '' (criticalPoints σ ∩ {p | p.1.2 0 ∈ K})) :=
    ((isCompact_criticalPoints σ).inter_right
      (hK.preimage (continuous_time.comp continuous_fst))).image continuous_snd
  refine (hc.isClosed.isOpen_compl.eventually_mem fun hs₀ => ?_).mono fun s hs t ht =>
    (isRegularTime_iff σ).2 fun p hp hps hpt => hs ⟨p, ⟨hp, show p.1.2 0 ∈ K by rwa [hpt]⟩, hps⟩
  obtain ⟨p, ⟨hp, hpK⟩, rfl⟩ := hs₀
  exact (isRegularTime_iff σ).1 (h _ hpK) p hp rfl rfl

/-- An open condition on closed intervals: being disjoint. -/
theorem eventually_disjoint_Icc {P : Type*} [TopologicalSpace P] {c d : P → ℝ} (hc : Continuous c)
    (hd : Continuous d) {x y : ℝ} {p : P} (hxy : x ≤ y) (hcd : c p ≤ d p)
    (h : Disjoint (Icc x y) (Icc (c p) (d p))) :
    ∀ᶠ q in 𝓝 p, Disjoint (Icc x y) (Icc (c q) (d q)) := by
  have : y < c p ∨ d p < x := by
    by_contra hn
    obtain ⟨h₁, h₂⟩ := not_or.1 hn
    exact disjoint_left.1 h ⟨le_max_left x (c p), max_le hxy (not_lt.1 h₁)⟩
      ⟨le_max_right x (c p), max_le (not_lt.1 h₂) hcd⟩
  rcases this with h' | h'
  · exact (hc.continuousAt.eventually (lt_mem_nhds h')).mono fun q hq =>
      disjoint_left.2 fun t ht ht' => (hq.trans_le (ht'.1.trans ht.2)).false
  · exact (hd.continuousAt.eventually (gt_mem_nhds h')).mono fun q hq =>
      disjoint_left.2 fun t ht ht' => (hq.trans_le (ht.1.trans ht'.2)).false

/-- Every compact piece of the member through the point meets one of the cuts. -/
def MeetsCuts (S : CutSet) (σ : BordismFamily 1 m k a.len) (q : Point 1 a.len) : Prop :=
  ∀ U, IsOpen U → IsCompact (U ∩ memberAt σ q.2) → q.1 ∈ U →
    ∃ J ∈ S.cuts, ∃ e ∈ U ∩ memberAt σ q.2, e.2 0 ∈ Icc J.1 J.2

/-- Near a point of the member at a parameter of validity every compact piece meets a cut. -/
theorem IsValidAt.eventually_meetsCuts {S : CutSet} {s₀ : Canon.TopologicalSimplex a.len}
    (h : IsValidAt S σ s₀) {e₀ : Canon.Bordism.Ambient 1} (he₀ : e₀ ∈ memberAt σ s₀) :
    ∀ᶠ q in 𝓝 ((e₀, s₀) : Point 1 a.len), q ∈ σ.total → MeetsCuts S σ q := by
  obtain ⟨N, hN, hfam⟩ := σ.isBordismFamily_total.exists_chart
  let M := memberAt σ s₀
  let P : Canon.Bordism.Ambient 1 → Prop := fun e =>
    ∀ᶠ q in 𝓝 ((e, s₀) : Point 1 a.len), q ∈ σ.total → MeetsCuts S σ q
  have hline : Continuous fun x : Canon.Bordism.Ambient 1 => ((x, s₀) : Point 1 a.len) :=
    Continuous.prodMk_left s₀
  -- points outside the window, and points over the inside of a cut
  have hout : ∀ e, e.2 0 ∉ Icc ((σ.intervals 0).hi 0 s₀) ((σ.intervals 0).lo (Fin.last _) s₀) →
      P e := fun e he => by
    have ho : IsOpen ({q | q.1.2 0 < (σ.intervals 0).hi 0 q.2 ∨
        (σ.intervals 0).lo (Fin.last _) q.2 < q.1.2 0} : Set (Point 1 a.len)) :=
      (isOpen_lt (continuous_time.comp continuous_fst)
        (((σ.intervals 0).continuous_hi 0).comp continuous_snd)).union
        (isOpen_lt (((σ.intervals 0).continuous_lo _).comp continuous_snd)
          (continuous_time.comp continuous_fst))
    refine (ho.eventually_mem (show ((e, s₀) : Point 1 a.len) ∈ _ from ?_)).mono
      fun q hq hqT U hU hc hqU => ?_
    · rcases not_and_or.1 he with h | h
      exacts [Or.inl (not_le.1 h), Or.inr (not_le.1 h)]
    · have := time_mem_Ioo_of_isCompact_piece σ hU hc ⟨hqU, hqT⟩
      rcases hq with hq | hq
      exacts [absurd this.1 hq.not_gt, absurd this.2 hq.not_gt]
  have hin : ∀ J ∈ S.cuts, ∀ e, e.2 0 ∈ Ioo J.1 J.2 → P e := fun J hJ e he =>
    ((isOpen_Ioo.preimage (continuous_time.comp continuous_fst)).eventually_mem
      (show ((e, s₀) : Point 1 a.len) ∈ _ from he)).mono
        fun q hq hqT U _ _ hqU => ⟨J, hJ, q.1, ⟨hqU, hqT⟩, Ioo_subset_Icc_self hq⟩
  -- near each point of the member the property is constant on the member
  have hconst : ∀ e ∈ M, ∃ O, IsOpen O ∧ e ∈ O ∧ ∀ x ∈ O ∩ M, ∀ y ∈ O ∩ M, P y → P x := by
    intro e he
    obtain ⟨W, hW, heW, hjoin⟩ := exists_nhds_joined σ (p := (e, s₀)) he
    refine ⟨_, hW.preimage hline, heW, fun x hx y hy hPy => ?_⟩
    obtain ⟨V, hV, hVo, hyV⟩ := eventually_nhds_iff.1 hPy
    have hnb : V ∩ W ∈ 𝓝 ((y, s₀) : Point 1 a.len) := (hVo.inter hW).mem_nhds ⟨hyV, hy.1⟩
    filter_upwards [hW.eventually_mem (show ((x, s₀) : Point 1 a.len) ∈ W from hx.1),
      (continuous_snd.continuousAt (x := ((x, s₀) : Point 1 a.len))).eventually
        (eventually_mem_set.2 (hfam.image_snd_mem_nhds hN (p := (y, s₀)) hy.2 hnb))]
      with q hqW hqs hqT U hU hc hqU
    obtain ⟨q', ⟨⟨hq'V, hq'W⟩, hq'T⟩, hq's⟩ := hqs
    obtain ⟨C, hC, hCM, hqC, hq'C⟩ := hjoin q hqW hqT q' hq'W hq'T hq's
    have hsub := subset_piece σ hU hc hC hCM ⟨q.1, hqC, hqU⟩
    obtain ⟨J, hJ, z, hz, hzJ⟩ := hV q' hq'V hq'T U hU (by rwa [hq's]) (hsub hq'C).1
    exact ⟨J, hJ, z, by rwa [hq's] at hz, hzJ⟩
  -- so the points without the property form a compact piece
  let A : Set (Canon.Bordism.Ambient 1) := {e | e ∈ M ∧ ¬ P e}
  let Ubad := interior {x | x ∈ M → ¬ P x}
  let Ugood := interior {x | x ∈ M → P x}
  have hA : Ubad ∩ M = A := by
    refine Subset.antisymm
      (fun x hx => ⟨hx.2, interior_subset (s := {x | x ∈ M → ¬ P x}) hx.1 hx.2⟩)
      fun x hx => ⟨?_, hx.1⟩
    obtain ⟨O, hO, hxO, hOc⟩ := hconst x hx.1
    exact mem_interior.2 ⟨O, fun y hy hyM hPy => hx.2 (hOc x ⟨hxO, hx.1⟩ y ⟨hy, hyM⟩ hPy), hO,
      hxO⟩
  have hwin : IsCompact {x | ((x, s₀) : Point 1 a.len) ∈ window σ} := by
    have := ((isCompact_window σ).inter_right
      ((isClosed_singleton (x := s₀)).preimage continuous_snd)).image continuous_fst
    convert this using 1
    ext x
    exact ⟨fun hx => ⟨(x, s₀), ⟨hx, rfl⟩, rfl⟩, fun ⟨p, ⟨hp, hps⟩, hpx⟩ => by
      change (x, s₀) ∈ window σ
      rw [← show p = (x, s₀) from Prod.ext hpx hps]
      exact hp⟩
  have hcA : IsCompact A := by
    have : A = {x | ((x, s₀) : Point 1 a.len) ∈ window σ} ∩ Ugoodᶜ := by
      refine Subset.antisymm (fun x hx => ⟨⟨hx.1, not_not.1 fun h => hx.2 (hout x h)⟩,
        fun h => hx.2 (interior_subset (s := {x | x ∈ M → P x}) h hx.1)⟩) fun x hx => ?_
      refine ⟨hx.1.1, fun hP => hx.2 ?_⟩
      obtain ⟨O, hO, hxO, hOc⟩ := hconst x hx.1.1
      exact mem_interior.2 ⟨O, fun y hy hyM => hOc y ⟨hy, hyM⟩ x ⟨hxO, hx.1.1⟩ hP, hO, hxO⟩
    rw [this]
    exact hwin.inter_right isOpen_interior.isClosed_compl
  by_contra hn
  obtain ⟨J, hJ, e, he, heJ⟩ := h.meets Ubad isOpen_interior (by rw [hA]; exact hcA)
    ⟨e₀, by rw [hA]; exact ⟨he₀, hn⟩⟩
  have hev := ((continuous_id.prodMk continuous_const).tendsto (e.2 0)).eventually
    (eventually_exists_time σ (p := (e, s₀)) he.2 (h.regular J hJ _ heJ e he.2 rfl)
      ((isOpen_interior.preimage continuous_fst).mem_nhds he.1))
  have hcl : e.2 0 ∈ closure (Ioo J.1 J.2) := by rwa [closure_Ioo (S.lt J hJ).ne]
  obtain ⟨t, ⟨q, hqU, hqT, hqt, hqs⟩, htJ⟩ :=
    ((mem_closure_iff_frequently.1 hcl).and_eventually hev).exists.imp fun _ h => And.symm h
  have hqM : q.1 ∈ M := by
    change (q.1, s₀) ∈ σ.total
    rw [← show q.2 = s₀ from hqs]
    exact hqT
  exact interior_subset (s := {x | x ∈ M → ¬ P x}) hqU hqM
    (hin J hJ q.1 (show q.1.2 0 ∈ _ from hqt.symm ▸ htJ))

/-- A cut set valid at a parameter and missing all intervals there is valid near it. -/
theorem IsValidAt.eventually {S : CutSet}
    {s₀ : Canon.TopologicalSimplex a.len} (h : IsValidAt S σ s₀)
    (hd : ∀ J ∈ S.cuts, ∀ j,
      Disjoint (Icc J.1 J.2) (Icc ((σ.intervals 0).lo j s₀) ((σ.intervals 0).hi j s₀))) :
    ∀ᶠ s in 𝓝 s₀, IsValidAt S σ s := by
  have h₁ : ∀ᶠ s in 𝓝 s₀, ∀ J ∈ S.cuts, ∀ j,
      Disjoint (Icc J.1 J.2) (Icc ((σ.intervals 0).lo j s) ((σ.intervals 0).hi j s)) :=
    (S.cuts.finite_toSet.eventually_all).2 fun J hJ => eventually_all.2 fun j =>
      eventually_disjoint_Icc ((σ.intervals 0).continuous_lo j) ((σ.intervals 0).continuous_hi j)
        (S.lt J hJ).le ((σ.intervals 0).lo_lt_hi j s₀).le (hd J hJ j)
  have h₂ : ∀ᶠ s in 𝓝 s₀, ∀ J ∈ S.cuts, ∀ t ∈ Icc J.1 J.2, IsRegularTime σ s t :=
    (S.cuts.finite_toSet.eventually_all).2 fun J hJ =>
      eventually_isRegularTime isClosed_Icc (h.regular J hJ)
  let G : Set (Point 1 a.len) := interior {q | q ∈ σ.total → MeetsCuts S σ q}
  have hc : IsCompact (Prod.snd '' (window σ ∩ Gᶜ)) :=
    ((isCompact_window σ).inter_right isOpen_interior.isClosed_compl).image continuous_snd
  have h₃ : ∀ᶠ s in 𝓝 s₀, s ∉ Prod.snd '' (window σ ∩ Gᶜ) := by
    refine hc.isClosed.isOpen_compl.eventually_mem ?_
    rintro ⟨⟨e, s⟩, ⟨hw, hG⟩, rfl⟩
    exact hG (mem_interior_iff_mem_nhds.2 (h.eventually_meetsCuts hw.1))
  filter_upwards [h₁, h₂, h₃] with s hs₁ hs₂ hs₃
  refine ⟨fun J hJ j => Or.inr (hs₁ J hJ j), hs₂, fun U hU hcU hne => ?_⟩
  obtain ⟨e, he⟩ := hne
  have hw : ((e, s) : Point 1 a.len) ∈ window σ :=
    ⟨he.2, Ioo_subset_Icc_self (time_mem_Ioo_of_isCompact_piece σ hU hcU he)⟩
  have hG : ((e, s) : Point 1 a.len) ∈ G := not_not.1 fun hG => hs₃ ⟨(e, s), ⟨hw, hG⟩, rfl⟩
  exact interior_subset (s := {q | q ∈ σ.total → MeetsCuts S σ q}) hG he.2 U hU
    hcU he.1

/-- A family has no level piece when no nonempty compact piece of a member has constant time. -/
def HasNoLevelPiece {m l : ℕ} {k : Fin 1 → ℕ} (σ : BordismFamily 1 m k l) : Prop :=
  ∀ s, ∀ U : Set (Canon.Bordism.Ambient 1), IsOpen U → IsCompact (U ∩ memberAt σ s) →
    ∀ t : ℝ, (∀ e ∈ U ∩ memberAt σ s, e.2 0 = t) → U ∩ memberAt σ s = ∅

/-- Reindexing creates no level piece. -/
theorem HasNoLevelPiece.reindex {m' : ℕ} {k' : Fin 1 → ℕ} {σ : BordismFamily 1 m k b.len}
    (h : HasNoLevelPiece σ) (φ : Fin m → Option (Fin m'))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    HasNoLevelPiece (σ.reindex φ g f) := by
  intro s U hU hc t ht
  obtain ⟨V, hV, hVU⟩ := exists_isOpen_inter_memberAt_reindex σ φ g f s hU
  rw [← hVU] at hc ht ⊢
  exact h _ V hV hc t ht

/-- Pullbacks create no level piece. -/
theorem HasNoLevelPiece.pull {σ : BordismFamily 1 m k b.len} (h : HasNoLevelPiece σ)
    (u : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex b.len)) :
    HasNoLevelPiece (pullFamily u σ) := fun s U hU => by
  simpa only [memberAt_pullFamily] using h (u s) U hU

/-- A family with a valid cut set has no level piece. -/
theorem IsValid.hasNoLevelPiece {S : CutSet} (h : IsValid S σ) : HasNoLevelPiece σ := by
  intro s U hU hc t ht
  by_contra hne
  obtain ⟨J, hJ, e, he, heJ⟩ := h.meets s U hU hc (nonempty_iff_ne_empty.2 hne)
  exact (mem_criticalPoints_of_isMinMax σ hU he
    (Or.inl fun x hx => by rw [ht x hx, ht e he])).2 (h.regular J hJ s _ heJ e he.2 rfl)

end CobordismLow.DimensionOne
