/-
Placed patterns of least weight and, among these, of least energy.
-/
import Canon.Bridge.Proofs.SmithConjecture.Engine.Minimal
import Mathlib.Topology.Order.Compact

/-!
# Least placed patterns

A pattern is determined up to renumbering along the edges by the ranks of its points and arcs, so
there are only finitely many of a given weight. For each of them some weak places have least
energy, since the barrier keeps the places away from the ends of the edges. So a class of patterns
whose least members are reduced, connected, acyclic and have boundary has a placed member of
least weight and energy.

## Main definitions

* `SmithConjecture.Engine.code`: a pattern up to renumbering.
* `SmithConjecture.Engine.IsLeastPlaced`: least weight and energy in a class.

## Main results

* `SmithConjecture.Engine.exists_minimal_weakPlacing`: places of least energy.
* `SmithConjecture.Engine.exists_isLeastPlaced`: least placed patterns exist.
-/

open Finset

noncomputable section

namespace SmithConjecture.Engine

open Canon Canon.TetraComplex

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P Q : K.Pattern}
  {x z : Finset V × ℤ}

/-- The number of points below a given one on its edge. -/
def rank (P : K.Pattern) (x : Finset V × ℤ) : ℕ := {z ∈ P.pts | z.1 = x.1 ∧ z.2 < x.2}.card

/-- A rank is less than the weight. -/
theorem rank_lt_weight (hx : x ∈ P.pts) : rank P x < P.weight :=
  Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => (Finset.mem_filter.1 (h hx)).2.2.false⟩

/-- Ranks grow along an edge. -/
theorem rank_lt_rank_iff (hx : x ∈ P.pts) (hz : z ∈ P.pts) (he : x.1 = z.1) :
    rank P x < rank P z ↔ x.2 < z.2 := by
  have mono : ∀ {p q : Finset V × ℤ}, p ∈ P.pts → p.1 = q.1 → p.2 < q.2 → rank P p < rank P q := by
    intro p q hp e l
    refine Finset.card_lt_card ⟨fun w hw => ?_, fun h =>
      (Finset.mem_filter.1 (h (Finset.mem_filter.2 ⟨hp, e, l⟩))).2.2.false⟩
    obtain ⟨hw, hwe, hwl⟩ := Finset.mem_filter.1 hw
    exact Finset.mem_filter.2 ⟨hw, hwe.trans e, hwl.trans l⟩
  refine ⟨fun h => ?_, mono hx he⟩
  rcases lt_trichotomy x.2 z.2 with hl | hl | hl
  · exact hl
  · exact absurd h (by rw [Prod.ext he hl]; exact lt_irrefl _)
  · exact absurd h (mono hz he.symm hl).not_gt

/-- A point renumbered by its rank. -/
def ranked (P : K.Pattern) (x : Finset V × ℤ) : Finset V × ℤ := (x.1, rank P x)

/-- Renumbering is injective on the points. -/
theorem ranked_injOn : Set.InjOn (ranked P) P.pts := by
  intro x hx z hz h
  obtain ⟨he, hr⟩ := Prod.ext_iff.1 h
  change x.1 = z.1 at he
  have hr' : rank P x = rank P z := Nat.cast_inj.1 hr
  rcases lt_trichotomy x.2 z.2 with hl | hl | hl
  · exact absurd ((rank_lt_rank_iff hx hz he).2 hl) hr'.not_lt
  · exact Prod.ext he hl
  · exact absurd ((rank_lt_rank_iff hz hx he.symm).2 hl) hr'.not_gt

/-- A pattern up to renumbering: its ranked points and its arcs between them. -/
def code (P : K.Pattern) :
    Finset (Finset V × ℤ) × Finset (Finset V × (Finset V × ℤ) × Finset V × ℤ) :=
  (P.pts.image (ranked P),
    P.incidences.image fun q => (q.1, ranked P q.2, ranked P (P.partner q.1 q.2)))

/-- The patterns of a given weight have only finitely many codes. -/
theorem finite_codes (n : ℕ) : {c | ∃ P : K.Pattern, P.weight = n ∧ code P = c}.Finite := by
  let box := K.edges ×ˢ Finset.Icc (0 : ℤ) n
  refine (box.powerset ×ˢ (K.triangles ×ˢ box ×ˢ box).powerset).finite_toSet.subset ?_
  rintro _ ⟨P, rfl, rfl⟩
  have hbox : ∀ x ∈ P.pts, ranked P x ∈ box := fun x hx => Finset.mem_product.2
    ⟨P.mem_edges x hx, Finset.mem_Icc.2 ⟨Int.natCast_nonneg _,
      Int.ofNat_le.2 (rank_lt_weight hx).le⟩⟩
  refine Finset.mem_product.2 ⟨Finset.mem_powerset.2 (Finset.image_subset_iff.2 hbox),
    Finset.mem_powerset.2 (Finset.image_subset_iff.2 fun q hq => ?_)⟩
  have hi := Pattern.mem_incidences.1 hq
  exact Finset.mem_product.2 ⟨hi.1, Finset.mem_product.2 ⟨hbox _ hi.2.1, hbox _ hi.partner.2.1⟩⟩

/-- Patterns of one code have the same places and energies. -/
theorem exists_transport (h : code P = code Q) {v : Finset V × ℤ → ℝ} (hv : IsWeakPlacing Q v) :
    ∃ u, IsWeakPlacing P u ∧ energy P u = energy Q v ∧ (IsPlacing Q v → IsPlacing P u) := by
  classical
  obtain ⟨hp, ha⟩ := Prod.ext_iff.1 h
  have hex : ∀ x ∈ P.pts, ∃ y ∈ Q.pts, ranked Q y = ranked P x := fun x hx =>
    Finset.mem_image.1 (show ranked P x ∈ (code Q).1 from hp ▸ Finset.mem_image_of_mem _ hx)
  choose! φ hφ hφr using hex
  have hfst : ∀ x ∈ P.pts, (φ x).1 = x.1 := fun x hx => (Prod.ext_iff.1 (hφr x hx)).1
  have hlt : ∀ x ∈ P.pts, ∀ z ∈ P.pts, x.1 = z.1 → x.2 < z.2 → (φ x).2 < (φ z).2 := by
    intro x hx z hz he hl
    refine (rank_lt_rank_iff (hφ x hx) (hφ z hz) (by rw [hfst x hx, hfst z hz, he])).1 ?_
    rw [show rank Q (φ x) = rank P x from Nat.cast_inj.1 (Prod.ext_iff.1 (hφr x hx)).2,
      show rank Q (φ z) = rank P z from Nat.cast_inj.1 (Prod.ext_iff.1 (hφr z hz)).2]
    exact (rank_lt_rank_iff hx hz he).2 hl
  have hinj : Set.InjOn φ P.pts := fun x hx z hz e =>
    ranked_injOn hx hz (by rw [← hφr x hx, ← hφr z hz, e])
  have hsurj : ∀ y ∈ Q.pts, ∃ x ∈ P.pts, φ x = y := fun y hy => by
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.1
      (show ranked Q y ∈ (code P).1 from hp ▸ Finset.mem_image_of_mem _ hy)
    exact ⟨x, hx, ranked_injOn (hφ x hx) hy ((hφr x hx).trans hxy)⟩
  have hpartner : ∀ q ∈ P.incidences,
      (q.1, φ q.2) ∈ Q.incidences ∧ φ (P.partner q.1 q.2) = Q.partner q.1 (φ q.2) := by
    intro q hq
    have hi := Pattern.mem_incidences.1 hq
    have hQ : Q.IsIncidence q.1 (φ q.2) := ⟨hi.1, hφ _ hi.2.1, (hfst _ hi.2.1).symm ▸ hi.2.2⟩
    refine ⟨Pattern.mem_incidences.2 hQ, ?_⟩
    obtain ⟨w, hw, e⟩ := Finset.mem_image.1
      (show (q.1, ranked P q.2, ranked P (P.partner q.1 q.2)) ∈ (code Q).2 from
        ha ▸ Finset.mem_image_of_mem _ hq)
    obtain ⟨e₁, e₂, e₃⟩ : w.1 = q.1 ∧ ranked Q w.2 = ranked P q.2 ∧
        ranked Q (Q.partner w.1 w.2) = ranked P (P.partner q.1 q.2) := by simpa using e
    have hwi := Pattern.mem_incidences.1 hw
    have ew : w.2 = φ q.2 := ranked_injOn hwi.2.1 (hφ _ hi.2.1) (e₂.trans (hφr _ hi.2.1).symm)
    rw [e₁, ew] at e₃
    exact ranked_injOn (hφ _ hi.partner.2.1) hQ.partner.2.1
      ((hφr _ hi.partner.2.1).trans e₃.symm)
  refine ⟨fun x => v (φ x), ⟨fun x hx => hv.pos _ (hφ x hx), fun x hx => hv.lt_one _ (hφ x hx),
    fun x hx z hz he hl => hv.mono _ (hφ x hx) _ (hφ z hz) (by rw [hfst x hx, hfst z hz, he])
      (hlt x hx z hz he hl)⟩, ?_, fun hv' => ⟨fun x hx => hv.pos _ (hφ x hx),
    fun x hx => hv.lt_one _ (hφ x hx), fun x hx z hz he hl => hv'.strictMono _ (hφ x hx) _
      (hφ z hz) (by rw [hfst x hx, hfst z hz, he]) (hlt x hx z hz he hl)⟩⟩
  unfold energy
  refine congrArg₂ (· + ·) (congrArg (· / 2) ?_) ?_
  · refine Finset.sum_bij (fun q _ => (q.1, φ q.2)) (fun q hq => (hpartner q hq).1) ?_ ?_ ?_
    · intro q hq q' hq' e
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      exact Prod.ext e₁ (hinj (Pattern.mem_incidences.1 hq).2.1
        (Pattern.mem_incidences.1 hq').2.1 e₂)
    · intro w hw
      have hwi := Pattern.mem_incidences.1 hw
      obtain ⟨x, hx, hxw⟩ := hsurj w.2 hwi.2.1
      exact ⟨(w.1, x), Pattern.mem_incidences.2 ⟨hwi.1, hx, by rw [← hfst x hx, hxw]; exact hwi.2.2⟩,
        by rw [hxw]⟩
    · intro q hq
      have hi := Pattern.mem_incidences.1 hq
      show chordLength _ _ _ = chordLength _ _ _
      rw [← (hpartner q hq).2, hfst _ hi.2.1, hfst _ hi.partner.2.1]
  · exact Finset.sum_bij (fun x _ => φ x) hφ hinj (fun y hy => (hsurj y hy).imp fun x h =>
      ⟨h.1, h.2⟩) fun x _ => rfl

/-- Places by ranks. -/
theorem exists_isPlacing (P : K.Pattern) : ∃ u, IsPlacing P u := by
  have hn : ∀ x ∈ P.pts, (rank P x : ℝ) + 1 < P.weight + 1 := fun x hx =>
    add_lt_add_left (Nat.cast_lt.2 (rank_lt_weight hx)) 1
  refine ⟨fun x => (rank P x + 1) / (P.weight + 1), fun x _ => by positivity,
    fun x hx => (div_lt_one (by positivity)).2 (hn x hx), fun x hx z hz he hl => ?_⟩
  have : (rank P x : ℝ) < rank P z := Nat.cast_lt.2 ((rank_lt_rank_iff hx hz he).2 hl)
  gcongr

/-- The lengths are not negative. -/
theorem sum_barrier_le_energy (P : K.Pattern) (u : Finset V × ℤ → ℝ) :
    ∑ x ∈ P.pts, barrier (u x) ≤ energy P u :=
  le_add_of_nonneg_left (div_nonneg (Finset.sum_nonneg fun _ _ => chordLength_nonneg _ _ _)
    two_pos.le)

/-- A coordinate depends continuously on the place. -/
theorem continuous_location (e : Finset V) (v : V) : Continuous fun t => location e t v := by
  unfold location
  split_ifs <;> fun_prop

/-- **Places of least energy** exist for every pattern. -/
theorem exists_minimal_weakPlacing (P : K.Pattern) :
    ∃ u, IsWeakPlacing P u ∧ ∀ v, IsWeakPlacing P v → energy P u ≤ energy P v := by
  classical
  obtain ⟨u₀, hu₀⟩ := exists_isPlacing P
  set ε := 1 / (|energy P u₀| + 4)
  have hden : 0 < |energy P u₀| + 4 := by positivity
  have hε : 0 < ε := div_pos one_pos hden
  have hε4 : ε ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (le_add_of_nonneg_left (abs_nonneg _))
  have far : ∀ v, IsWeakPlacing P v → energy P v ≤ energy P u₀ →
      ∀ x ∈ P.pts, v x ∈ Set.Icc ε (1 - ε) := by
    intro v hv hle x hx
    have hb : ∀ z ∈ P.pts, 0 ≤ 1 / v z ∧ 0 ≤ 1 / (1 - v z) := fun z hz =>
      ⟨(one_div_pos.2 (hv.pos z hz)).le, (one_div_pos.2 (sub_pos.2 (hv.lt_one z hz))).le⟩
    have hx' : barrier (v x) ≤ |energy P u₀| + 4 := by
      have h₁ : barrier (v x) ≤ ∑ z ∈ P.pts, barrier (v z) :=
        Finset.single_le_sum (fun z hz => add_nonneg (hb z hz).1 (hb z hz).2) hx
      linarith [sum_barrier_le_energy P v, le_abs_self (energy P u₀)]
    rw [barrier] at hx'
    constructor
    · exact (one_div_le hden (hv.pos x hx)).2 (by linarith [(hb x hx).2])
    · have := (one_div_le hden (sub_pos.2 (hv.lt_one x hx))).2 (by linarith [(hb x hx).1])
      linarith
  let ext' : (P.pts → ℝ) → Finset V × ℤ → ℝ := fun w x =>
    if h : x ∈ P.pts then w ⟨x, h⟩ else 1 / 2
  have hext : ∀ w (x : P.pts), ext' w x = w x := fun w x => dif_pos x.2
  let D : Set (P.pts → ℝ) := (Set.univ.pi fun _ => Set.Icc ε (1 - ε)) ∩
    {w | ∀ x z : P.pts, x.1.1 = z.1.1 → x.1.2 < z.1.2 → w x ≤ w z}
  have hweak : ∀ w ∈ D, IsWeakPlacing P (ext' w) := by
    intro w hw
    have hb : ∀ x (hx : x ∈ P.pts), w ⟨x, hx⟩ ∈ Set.Icc ε (1 - ε) :=
      fun x hx => hw.1 ⟨x, hx⟩ trivial
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx z hz he hl => ?_⟩
    · rw [hext w ⟨x, hx⟩]
      linarith [(hb x hx).1]
    · rw [hext w ⟨x, hx⟩]
      linarith [(hb x hx).2]
    · rw [hext w ⟨x, hx⟩, hext w ⟨z, hz⟩]
      exact hw.2 ⟨x, hx⟩ ⟨z, hz⟩ he hl
  have hD : IsCompact D := by
    refine (isCompact_univ_pi fun _ => isCompact_Icc).inter_right ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun z => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_le (continuous_apply x) (continuous_apply z)
  have hcoord : ∀ x, Continuous fun w => ext' w x := by
    intro x
    by_cases h : x ∈ P.pts
    · simpa only [ext', dif_pos h] using continuous_apply (⟨x, h⟩ : P.pts)
    · simpa only [ext', dif_neg h] using continuous_const
  have hcont : ContinuousOn (fun w => energy P (ext' w)) D := by
    unfold energy
    refine ContinuousOn.add (Continuous.continuousOn ?_) (continuousOn_finsetSum _ fun x hx => ?_)
    · refine (continuous_finsetSum _ fun q _ => ?_).div_const _
      exact Real.continuous_sqrt.comp ((continuous_finsetSum _ fun v _ =>
        (((continuous_location _ v).comp (hcoord _)).sub
          ((continuous_location _ v).comp (hcoord _))).pow 2).div_const _)
    · unfold barrier
      refine ContinuousOn.add ?_ ?_
      · exact continuousOn_const.div (hcoord x).continuousOn fun w hw =>
          ((hweak w hw).pos x hx).ne'
      · exact continuousOn_const.div (continuousOn_const.sub (hcoord x).continuousOn) fun w hw =>
          (sub_pos.2 ((hweak w hw).lt_one x hx)).ne'
  have restrict : ∀ v, IsWeakPlacing P v → (∀ x ∈ P.pts, v x ∈ Set.Icc ε (1 - ε)) →
      (fun x : P.pts => v x) ∈ D ∧ energy P (ext' fun x => v x) = energy P v := by
    intro v hv hI
    refine ⟨⟨fun x _ => hI x x.2, fun x z he hl => hv.mono x x.2 z z.2 he hl⟩, ?_⟩
    have hback : ∀ x ∈ P.pts, ext' (fun y => v y) x = v x := fun x hx => dif_pos hx
    unfold energy
    refine congrArg₂ (· + ·) (congrArg (· / 2) ?_) ?_
    · exact Finset.sum_congr rfl fun q hq => chordAt_congr
        (hback _ (Pattern.mem_incidences.1 hq).2.1)
        (hback _ (Pattern.mem_incidences.1 hq).partner.2.1)
    · exact Finset.sum_congr rfl fun x hx => by rw [hback x hx]
  have r₀ := restrict u₀ hu₀.weak (far u₀ hu₀.weak le_rfl)
  obtain ⟨w, hw, hmin⟩ := hD.exists_isMinOn ⟨_, r₀.1⟩ hcont
  refine ⟨ext' w, hweak w hw, fun v hv => ?_⟩
  rcases le_total (energy P u₀) (energy P v) with h | h
  · exact ((isMinOn_iff.1 hmin _ r₀.1).trans_eq r₀.2).trans h
  · have rv := restrict v hv (far v hv h)
    exact (isMinOn_iff.1 hmin _ rv.1).trans_eq rv.2

/-- A placed member of a class of least weight and, at that weight, of least energy. -/
structure IsLeastPlaced (C : K.Pattern → Prop) (P : K.Pattern) (u : Finset V × ℤ → ℝ) : Prop where
  mem : C P
  placing : IsPlacing P u
  weight_le : ∀ Q, C Q → P.weight ≤ Q.weight
  energy_le : ∀ Q v, C Q → IsPlacing Q v → Q.weight = P.weight → energy P u ≤ energy Q v

/-- At a least placed pattern the first variation vanishes. -/
theorem IsLeastPlaced.gradient_eq_zero {C : K.Pattern → Prop} {u : Finset V × ℤ → ℝ}
    (h : IsLeastPlaced C P u) (hR : HasNoReturn P) (hx : x ∈ P.pts) : gradient P u x = 0 :=
  h.placing.gradient_eq_zero hR (fun v hv => h.energy_le P v h.mem hv rfl) hx

/-- Least placed patterns exist in a class whose members of least weight have no common places at
a minimum. -/
theorem exists_isLeastPlaced_of_noTies {C : K.Pattern → Prop} (hne : ∃ P, C P)
    (hC : ∀ P, C P → (∀ Q, C Q → P.weight ≤ Q.weight) → ∀ u, IsWeakPlacing P u →
      (∀ v, IsWeakPlacing P v → energy P u ≤ energy P v) → IsPlacing P u) :
    ∃ P u, IsLeastPlaced C P u := by
  classical
  obtain ⟨n, ⟨P₀, hP₀, rfl⟩, hn⟩ : ∃ n, (∃ P, C P ∧ P.weight = n) ∧
      ∀ Q, C Q → n ≤ Q.weight := by
    have hex : ∃ n, ∃ P, C P ∧ P.weight = n := let ⟨P, hP⟩ := hne; ⟨_, P, hP, rfl⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun Q hQ => Nat.find_min' hex ⟨Q, hQ, rfl⟩⟩
  let S := {c | ∃ P : K.Pattern, C P ∧ P.weight = P₀.weight ∧ code P = c}
  have hS : S.Finite := (finite_codes P₀.weight).subset fun c ⟨P, _, hw, hc⟩ => ⟨P, hw, hc⟩
  have hpick : ∀ c ∈ S, ∃ (P : K.Pattern) (u : Finset V × ℤ → ℝ),
      (C P ∧ P.weight = P₀.weight ∧ code P = c) ∧ IsWeakPlacing P u ∧
        ∀ v, IsWeakPlacing P v → energy P u ≤ energy P v := fun c ⟨P, hP⟩ =>
    let ⟨u, hu⟩ := exists_minimal_weakPlacing P
    ⟨P, u, hP, hu⟩
  have : Nonempty K.Pattern := ⟨P₀⟩
  choose! R u hR hu hmin using hpick
  obtain ⟨c, hc, hbest⟩ := Set.exists_min_image S (fun c => energy (R c) (u c)) hS
    ⟨code P₀, P₀, hP₀, rfl, rfl⟩
  have hall : ∀ Q v, C Q → Q.weight = P₀.weight → IsWeakPlacing Q v →
      energy (R c) (u c) ≤ energy Q v := by
    intro Q v hQ hw hv
    obtain ⟨v', hv', he, -⟩ := exists_transport (hR _ ⟨Q, hQ, hw, rfl⟩).2.2 hv
    exact ((hbest _ ⟨Q, hQ, hw, rfl⟩).trans (hmin _ ⟨Q, hQ, hw, rfl⟩ v' hv')).trans_eq he
  obtain ⟨hcC, hcw, -⟩ := hR c hc
  exact ⟨R c, u c, hcC, hC _ hcC (fun Q hQ => hcw.trans_le (hn Q hQ)) _ (hu c hc) (hmin c hc),
    fun Q hQ => hcw.trans_le (hn Q hQ),
    fun Q v hQ hv hw => hall Q v hQ (hw.trans hcw) hv.weak⟩

/-- **Least placed patterns exist** in a class whose members of least weight are reduced,
connected and acyclic and have boundary. -/
theorem exists_isLeastPlaced {C : K.Pattern → Prop} (hK : K.IsPseudoManifold) (hne : ∃ P, C P)
    (hC : ∀ P, C P → (∀ Q, C Q → P.weight ≤ Q.weight) → P.IsReduced ∧ P.IsConnected ∧
      P.IsAcyclic ∧ ∃ F x, P.IsIncidence F x ∧ (K.tetsAt F).card = 1) :
    ∃ P u, IsLeastPlaced C P u :=
  exists_isLeastPlaced_of_noTies hne fun P hP hw _ hu hmin =>
    let ⟨hR, hc, ha, hb⟩ := hC P hP hw
    hu.isPlacing_of_minimal hK hR hc ha hb hmin

end SmithConjecture.Engine
