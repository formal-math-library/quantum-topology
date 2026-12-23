/-
The straight ribbons along a framed link of a vector space, cut by a closed region.
-/
import Canon.Bridge.Proofs.Skein.BandLink
import Canon.Lemmas.Skein.Relative.FamilyCut
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.CyclicPieces

/-!
# Ribbons of framed links

In a vector space a framed link bounds straight ribbons `core + t ε framing`; for small `ε` they
form a family of bands, whose link is isotopic to the given one.  If the link is made of pieces
and some pieces cross the frontier of a closed set once each, the parts of the ribbons on the two
sides are relative framed links.

## Main definitions and results

* `Canon.FramedLink.ribbon`: the straight ribbons of half width `ε`.
* `Canon.FramedLink.exists_pos_forall_ribbon`: small ribbons are bands along the link.
* `Canon.FramedLink.bandSet_ribbon`: their points depend only on the support.
* `Canon.IsPieceFamily.exists_pos_forall_isFamilyCrossing`: the crossings of the ribbons of
  pieces with a frontier.
* `Canon.IsPieceFamily.exists_pos_forall_isRelLink_inter`: the cut ribbons of pieces.
* `Canon.IsPieceFamily.exists_pos_forall_ribbon_union`: ribbons of moving pieces beside a fixed
  link, with their cuts.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The point at height `t` of the straight segment of half width `ε` at a framed point. -/
def ribbonPoint (ε : ℝ) (z : TangentBundle 𝓘(ℝ, E) E) (t : ℝ) : E :=
  z.proj + (ε * t) • (show E from z.2)

/-- The middle point of a segment is its framed point. -/
theorem ribbonPoint_zero (ε : ℝ) (z : TangentBundle 𝓘(ℝ, E) E) : ribbonPoint ε z 0 = z.proj := by
  show z.proj + (ε * 0) • (show E from z.2) = z.proj
  rw [mul_zero, zero_smul, add_zero]

namespace FramedLink

/-- The straight ribbons of half width `ε` along a framed link of a vector space. -/
def ribbon (L : FramedLink 𝓘(ℝ, E) E) (ε : ℝ) (i : Fin L.numComponents) (p : ℝ × ℝ) : E :=
  ribbonPoint ε (L.band i p.1) p.2

/-- The points of the ribbons depend only on the support. -/
theorem bandSet_ribbon (L : FramedLink 𝓘(ℝ, E) E) (ε : ℝ) :
    _root_.Skein.bandSet (L.ribbon ε) = image2 (ribbonPoint ε) L.support (Icc (-1) 1) := by
  ext y
  constructor
  · rintro ⟨i, a, t, ht, rfl⟩
    exact ⟨_, mem_iUnion.2 ⟨i, a, rfl⟩, t, abs_le.1 ht, rfl⟩
  · rintro ⟨z, hz, t, ht, rfl⟩
    obtain ⟨i, a, rfl⟩ := mem_iUnion.1 hz
    exact ⟨i, a, t, abs_le.2 ht, rfl⟩

/-- Small ribbons form a family of bands, whose link is isotopic to the given one. -/
theorem exists_pos_forall_ribbon (L : FramedLink 𝓘(ℝ, E) E) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ hb : _root_.Skein.IsBandFamily 𝓘(ℝ, E) (L.ribbon ε),
        (_root_.Skein.OtherBridge.bandLink hb.isBandGerm).IsIsotopic L := by
  let v : Fin L.numComponents → ℝ → E := fun i t => (L.band i t).2
  have hc : ∀ i, ContDiff ℝ ∞ (L.curve i) := fun i =>
    contMDiff_iff_contDiff.1 (L.isFramedLinkBand.contMDiff_proj i)
  have hv : ∀ i, ContDiff ℝ ∞ (v i) := fun i => contMDiff_iff_contDiff.1
    ((contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E)).comp (L.isFramedLinkBand.smooth i))
  have hd : ∀ i a (p : ℝ × ℝ), fderiv ℝ (L.ribbon 1 i) (a, 0) p =
      p.1 • deriv (L.curve i) a + p.2 • v i a := by
    intro i a p
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => L.curve i q.1 + (1 * q.2) • v i q.1) _ (a, 0) :=
      (HasFDerivAt.comp (g := L.curve i) ((a, 0) : ℝ × ℝ)
          ((hc i).differentiable (by simp) a).hasFDerivAt hasFDerivAt_fst).add
        ((hasFDerivAt_snd.const_mul (1 : ℝ)).smul
          (HasFDerivAt.comp (g := v i) ((a, 0) : ℝ × ℝ)
            ((hv i).differentiable (by simp) a).hasFDerivAt hasFDerivAt_fst))
    rw [show L.ribbon 1 i = fun q : ℝ × ℝ => L.curve i q.1 + (1 * q.2) • v i q.1 from rfl,
      h1.fderiv]
    simp [fderiv_eq_smul_deriv]
  have hgerm : _root_.Skein.IsBandGerm 𝓘(ℝ, E) (L.ribbon 1) := by
    refine _root_.Skein.isBandGerm_iff_fderiv.2 ⟨fun i => ((hc i).comp contDiff_fst).add
      ((contDiff_const.mul contDiff_snd).smul ((hv i).comp contDiff_fst)), fun i a t => ?_,
      fun i a => ?_, fun i j a a' e => L.isFramedLinkBand.injective i j a a' ?_⟩
    · exact congrArg (ribbonPoint 1 · t) (L.isFramedLinkBand.periodic i a)
    · have hind := L.isFramedLinkBand.independent i a
      have hvel : (curveVelocity 𝓘(ℝ, E) (fun u => (L.band i u).proj) a : E) =
          deriv (L.curve i) a := by
        show (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (L.curve i) a : ℝ →L[ℝ] E) 1 = _
        rw [mfderiv_eq_fderiv]
        rfl
      rw [LinearIndependent.pair_iff] at hind
      rw [injective_iff_map_eq_zero]
      intro p hp
      rw [hd] at hp
      exact Prod.ext_iff.2 (hind p.1 p.2 (hvel ▸ hp))
    · simpa only [ribbon, ribbonPoint_zero] using e
  obtain ⟨ε₀, hε₀, hfam⟩ := _root_.Skein.exists_pos_forall_isBandFamily_thinBand
    (Φ := fun _ => L.ribbon 1) (fun i => (hgerm.1 i).comp contDiff_snd.contMDiff) fun _ _ => hgerm
  refine ⟨ε₀, hε₀, fun ε hε hle => ?_⟩
  have hthin : _root_.Skein.thinBand ε (L.ribbon 1) = L.ribbon ε := by
    funext i p
    rw [_root_.Skein.thinBand_apply]
    simp [ribbon, ribbonPoint]
  have hb : _root_.Skein.IsBandFamily 𝓘(ℝ, E) (L.ribbon ε) :=
    hthin ▸ hfam 0 (left_mem_Icc.2 zero_le_one) ε hε hle
  refine ⟨hb, ?_⟩
  have h1 := _root_.Skein.OtherBridge.isIsotopic_bandLink_thinBand hgerm hε
    (hfam 0 (left_mem_Icc.2 zero_le_one) ε hε hle).isBandGerm
  simp only [hthin] at h1
  refine h1.trans _ _ _ (.rel _ _ (IsotopyStep.of_band_eq (Equiv.refl _) (fun _ => false)
    fun i t => ?_))
  refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
  · exact (ribbonPoint_zero 1 (L.band i t)).symm
  · show v i t = mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (L.ribbon 1 i) (t, 0) ((0 : ℝ), (1 : ℝ))
    rw [mfderiv_eq_fderiv]
    exact (show v i t = (0 : ℝ) • deriv (L.curve i) t + (1 : ℝ) • v i t by simp).trans
      (hd i t (0, 1)).symm

end FramedLink

namespace IsPieceFamily

variable {ι : Type*} {succ : Equiv.Perm ι} {P : ι → ℝ × ℝ → TangentBundle 𝓘(ℝ, E) E}

/-- The loop at a time split into a whole number of pieces and a time of the piece. -/
theorem loop_div_apply [Finite ι] (r : ι) (s : ℝ) (j : ℤ) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    loop succ P r (s, ((j : ℝ) + u) / minimalPeriod succ r) = P ((succ ^ j) r) (s, u) := by
  have hk : (minimalPeriod succ r : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (minimalPeriod_pos succ r).ne'
  simp only [loop, mul_div_cancel₀ _ hk, Int.fract_intCast_add, Int.fract_eq_self.2 hu,
    Int.floor_intCast_add, Int.floor_eq_zero_iff.2 hu, add_zero]

omit [NormedSpace ℝ E] in
/-- A connected path away from the frontier stays on one side of a closed set. -/
theorem mem_iff_mem_of_mapsTo_compl_frontier {N : Set E} (hN : IsClosed N) {S : Set ℝ}
    (hS : IsPreconnected S) {f : ℝ → E} (hf : ContinuousOn f S)
    (hmaps : MapsTo f S (frontier N)ᶜ) {a c : ℝ} (ha : a ∈ S) (hc : c ∈ S) :
    f a ∈ N ↔ f c ∈ N := by
  have hsub : f '' S ⊆ interior N ∪ Nᶜ := by
    rintro _ ⟨p, hp, rfl⟩
    by_cases hpN : f p ∈ N
    · exact Or.inl (by_contra fun hi => hmaps hp ⟨subset_closure hpN, hi⟩)
    · exact Or.inr hpN
  rcases (hS.image _ hf).subset_or_subset isOpen_interior hN.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) hsub with h | h
  · exact iff_of_true (interior_subset (h ⟨a, ha, rfl⟩)) (interior_subset (h ⟨c, hc, rfl⟩))
  · exact iff_of_false (h ⟨a, ha, rfl⟩) (h ⟨c, hc, rfl⟩)

variable [Finite ι]

/-- **Crossings of the ribbons of pieces.**  For a small width the ribbons along the loops of the
pieces are bands, every line across them is one across a piece, and if the pieces `p x` meet the
frontier of a closed set `N` once each, at the times `τ x t` over the heights `t`, changing sides,
and the other pieces avoid it, the bands cross this frontier at these times, read affinely on
their loops. -/
theorem exists_pos_forall_isFamilyCrossing (h : IsPieceFamily succ P) (s : ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → E), _root_.Skein.IsBandFamily 𝓘(ℝ, E) b ∧
        _root_.Skein.bandSet b = image2 (ribbonPoint ε)
          (⋃ q, (fun u => P q (s, u)) '' Icc 0 1) (Icc (-1) 1) ∧
        (∀ i a, ∃ q, ∃ u ∈ Ico (0 : ℝ) 1, ∀ t, b i (a, t) = ribbonPoint ε (P q (s, u)) t) ∧
        (∀ q, ∀ u ∈ Icc (0 : ℝ) 1, ∃ i a, ∀ t, b i (a, t) = ribbonPoint ε (P q (s, u)) t) ∧
        ∀ (N : Set E), IsClosed N → ∀ (k : ℕ) (p : Fin k → ι) (τ : Fin k → ℝ → ℝ)
          (σ : Fin k → ℝ), Injective p → (∀ x, σ x = 1 ∨ σ x = -1) →
          (∀ x, ContDiffOn ℝ ∞ (τ x) (Icc (-1) 1) ∧ MapsTo (τ x) (Icc (-1) 1) (Ioo 0 1)) →
          (∀ q, ∀ u ∈ Ico (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
            (ribbonPoint ε (P q (s, u)) t ∈ frontier N ↔ ∃ x, p x = q ∧ u = τ x t)) →
          (∀ x, ((P (p x) (s, 0)).proj ∈ N ↔ σ x = 1) ∧
            ((P (p x) (s, 1)).proj ∈ N ↔ σ x = -1)) →
          ∃ (comp : Fin k → Fin n) (j : Fin k → ℤ) (K : Fin n → ℝ), (∀ i, 0 < K i) ∧
            _root_.Skein.IsFamilyCrossing b N comp
              (fun x t => (j x + τ x t) / K (comp x)) σ ∧
            ∀ x (u : ℝ), u ∈ Ico (0 : ℝ) 1 → ∀ (m : ℤ) t,
              b (comp x) ((j x + u) / K (comp x) + m, t) = ribbonPoint ε (P (p x) (s, u)) t := by
  obtain ⟨n, r, hcyc, hfl, hsupp⟩ := h.exists_representatives
  let L' : FramedLink 𝓘(ℝ, E) E := ⟨n, fun i t => loop succ P (r i) (s, t), hfl s⟩
  obtain ⟨ε₀, hε₀, hfam⟩ := L'.exists_pos_forall_ribbon
  refine ⟨ε₀, hε₀, fun ε hε hle => ?_⟩
  obtain ⟨hb, -⟩ := hfam ε hε hle
  refine ⟨n, L'.ribbon ε, hb, ?_, fun i a => ⟨(succ ^ ⌊(minimalPeriod succ (r i) : ℝ) * a⌋) (r i),
    Int.fract ((minimalPeriod succ (r i) : ℝ) * a),
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, fun t => rfl⟩, fun q u hu => ?_,
    fun N hN k p τ σ hp hσ hτ hfr hside => ?_⟩
  · rw [FramedLink.bandSet_ribbon, show L'.support = _ from hsupp s]
  · obtain ⟨i, a, e⟩ := mem_iUnion.1 (show P q (s, u) ∈ L'.support from
      (hsupp s).ge (mem_iUnion.2 ⟨q, u, hu, rfl⟩))
    exact ⟨i, a, fun t => congrArg (ribbonPoint ε · t) e⟩
  have hpc : ∀ x, ∃ (i : Fin n) (j : ℤ), (succ ^ j) (r i) = p x := by
    intro x
    have hm : P (p x) (s, 0) ∈ L'.support :=
      (hsupp s).ge <| mem_iUnion.2 ⟨p x, 0, left_mem_Icc.2 zero_le_one, rfl⟩
    obtain ⟨i, a, ha⟩ := mem_iUnion.1 hm
    exact ⟨i, _, (h.injective s _ _ _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ _
      ⟨le_rfl, zero_lt_one⟩ (congrArg (·.proj) ha)).1⟩
  choose comp j hj using hpc
  let K : Fin n → ℝ := fun i => (minimalPeriod succ (r i) : ℝ)
  have hK : ∀ i, 0 < K i := fun i => Nat.cast_pos.2 (minimalPeriod_pos succ (r i))
  let κ : Fin k → ℝ → ℝ := fun x t => (j x + τ x t) / K (comp x)
  have hmem : ∀ x, ∀ t ∈ Icc (-1 : ℝ) 1, τ x t ∈ Ico (0 : ℝ) 1 := fun x t ht =>
    Ioo_subset_Ico_self ((hτ x).2 ht)
  have hrib : ∀ x (u : ℝ), u ∈ Ico (0 : ℝ) 1 → ∀ (m : ℤ) t,
      L'.ribbon ε (comp x) ((j x + u) / K (comp x) + m, t) = ribbonPoint ε (P (p x) (s, u)) t := by
    intro x u hu m t
    show ribbonPoint ε (loop succ P (r (comp x)) (s, _)) t = _
    have e := (periodic_loop (succ := succ) (P := P) (r (comp x)) s).int_mul m
      ((j x + u) / K (comp x))
    rw [mul_one] at e
    rw [e, loop_div_apply _ s _ hu, hj]
  have hcross : _root_.Skein.IsFamilyCrossing (L'.ribbon ε) N comp κ σ := by
    refine ⟨hN, hσ, fun x => (contDiffOn_const.add (hτ x).1).div_const _, fun i a t ht => ?_,
      fun x y hxy t ht m e => ?_, fun x => ?_⟩
    · have htI : t ∈ Icc (-1 : ℝ) 1 := abs_le.1 ht
      set J := ⌊K i * a⌋
      have hfrac : Int.fract (K i * a) ∈ Ico (0 : ℝ) 1 :=
        ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      constructor
      · intro hf
        obtain ⟨x, hx, hu⟩ := (hfr _ _ hfrac t htI).1 hf
        have hcx : comp x = i := hcyc _ _
          ((Equiv.Perm.sameCycle_zpow_left (n := j x)).1 (by
            rw [hj x, hx]
            exact Equiv.Perm.sameCycle_zpow_left.2 (Equiv.Perm.SameCycle.refl _ _)))
        refine ⟨x, hcx, ?_⟩
        subst hcx
        have hdvd : (minimalPeriod succ (r (comp x)) : ℤ) ∣ J - j x := by
          refine (MulAction.zpow_smul_eq_iff_minimalPeriod_dvd (a := succ)
            (b := r (comp x))).1 ?_
          have e1 : (succ ^ (j x)) (r (comp x)) = (succ ^ J) (r (comp x)) := (hj x).trans hx
          rw [Equiv.Perm.smul_def, sub_eq_neg_add, zpow_add, Equiv.Perm.mul_apply, ← e1,
            ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
            Equiv.Perm.one_apply]
        obtain ⟨m, hm⟩ := hdvd
        refine ⟨m, ?_⟩
        have hm' : (J : ℝ) - j x = K (comp x) * m := by
          simp only [K]
          exact_mod_cast hm
        have hu' : K (comp x) * a - J = τ x t := hu
        simp only [κ]
        rw [div_add' _ _ _ (hK _).ne', eq_div_iff (hK _).ne']
        linarith
      · rintro ⟨x, rfl, m, rfl⟩
        rw [hrib x _ (hmem x t htI)]
        exact (hfr _ _ (hmem x t htI) t htI).2 ⟨x, rfl, rfl⟩
    · have h1 := hrib x _ (hmem x t ht) 0 0
      have h2 := hrib y _ (hmem y t ht) m 0
      rw [Int.cast_zero, add_zero] at h1
      simp only [κ] at e
      rw [← hxy] at h2 e
      rw [← e, h1, ribbonPoint_zero, ribbonPoint_zero] at h2
      exact hp (h.injective s _ _ _ (hmem x t ht) _ (hmem y t ht) h2).1
    · obtain ⟨hτ0, hτ1⟩ := (hτ x).2 (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num)
      set u₀ := τ x 0
      set f : ℝ → E := fun u => (P (p x) (s, u)).proj
      have hf : ContinuousOn f (Icc 0 1) :=
        (FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E) : E → Type _)).comp_continuousOn
          ((h.smooth (p x)).continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
            fun u hu => ⟨trivial, by linarith [hu.1], by linarith [hu.2]⟩)
      have havoid : ∀ u ∈ Icc (0 : ℝ) 1, u ≠ u₀ → f u ∉ frontier N := by
        intro u hu hne hfu
        rcases hu.2.lt_or_eq with hlt | rfl
        · obtain ⟨z, hz, e⟩ := (hfr (p x) u ⟨hu.1, hlt⟩ 0 (by norm_num)).1
            (by rwa [ribbonPoint_zero])
          exact hne (e.trans (congrArg (τ · 0) (hp hz)))
        · have hn := h.next (p x) s 0 (by norm_num)
          rw [add_zero] at hn
          obtain ⟨z, -, e⟩ := (hfr (succ (p x)) 0 ⟨le_rfl, zero_lt_one⟩ 0 (by norm_num)).1
            (by rwa [ribbonPoint_zero, ← hn])
          exact ((hτ z).2 (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num)).1.ne e
      have hbefore : ∀ u ∈ Ico 0 u₀, (f u ∈ N ↔ σ x = 1) := fun u hu =>
        (mem_iff_mem_of_mapsTo_compl_frontier hN isPreconnected_Ico
          (hf.mono fun v hv => ⟨hv.1, hv.2.le.trans hτ1.le⟩)
          (fun v hv => havoid v ⟨hv.1, hv.2.le.trans hτ1.le⟩ hv.2.ne) hu
          (left_mem_Ico.2 hτ0)).trans (hside x).1
      have hafter : ∀ u ∈ Ioc u₀ 1, (f u ∈ N ↔ σ x = -1) := fun u hu =>
        (mem_iff_mem_of_mapsTo_compl_frontier hN isPreconnected_Ioc
          (hf.mono fun v hv => ⟨hτ0.le.trans hv.1.le, hv.2⟩)
          (fun v hv => havoid v ⟨hτ0.le.trans hv.1.le, hv.2⟩ hv.1.ne') hu
          (right_mem_Ioc.2 hτ1)).trans (hside x).2
      have hval : ∀ v, u₀ + v ∈ Ico (0 : ℝ) 1 →
          L'.ribbon ε (comp x) (κ x 0 + v / K (comp x), 0) = f (u₀ + v) := by
        intro v hv
        have e := hrib x _ hv 0 0
        rw [Int.cast_zero, add_zero] at e
        rw [show κ x 0 + v / K (comp x) = (j x + (u₀ + v)) / K (comp x) by
          simp only [κ, u₀]; ring, e]
        exact ribbonPoint_zero ε _
      have hK' := hK (comp x)
      filter_upwards [Ioo_mem_nhdsGT (div_pos (lt_min hτ0 (sub_pos.2 hτ1)) hK')] with u hu
      have hu' : 0 < K (comp x) * u ∧ K (comp x) * u < min u₀ (1 - u₀) :=
        ⟨mul_pos hK' hu.1, by rw [mul_comm]; exact (lt_div_iff₀ hK').1 hu.2⟩
      have hlo := lt_min_iff.1 hu'.2
      have hplus : L'.ribbon ε (comp x) (κ x 0 + u, 0) = f (u₀ + K (comp x) * u) := by
        have e := hval (K (comp x) * u) ⟨by linarith, by linarith⟩
        rwa [mul_div_cancel_left₀ _ hK'.ne'] at e
      have hminus : L'.ribbon ε (comp x) (κ x 0 - u, 0) = f (u₀ - K (comp x) * u) := by
        have e := hval (-(K (comp x) * u)) ⟨by linarith, by linarith⟩
        rwa [neg_div, mul_div_cancel_left₀ _ hK'.ne', ← sub_eq_add_neg, ← sub_eq_add_neg] at e
      have ha := hafter (u₀ + K (comp x) * u) ⟨by linarith, by linarith⟩
      have hbf := hbefore (u₀ - K (comp x) * u) ⟨by linarith, by linarith⟩
      rcases hσ x with hx | hx
      · rw [hx, one_mul, hplus, hminus, ha, hbf, hx]
        norm_num
      · rw [hx, neg_one_mul, sub_neg_eq_add, ← sub_eq_add_neg, hplus, hminus, ha, hbf, hx]
        norm_num
  exact ⟨comp, j, K, hK, hcross, hrib⟩

/-- **Cut ribbons of pieces.**  For a small width, if the pieces `p x` meet the frontier of a
closed set `N` once each, at the times `τ x t` over the heights `t`, changing sides, and the
other pieces avoid it, the parts of the ribbons in `N` and in the closure of its complement are
relative framed links ending at the intervals, which are directed by the sides. -/
theorem exists_pos_forall_isRelLink_inter (h : IsPieceFamily succ P) (s : ℝ)
    {L : FramedLink 𝓘(ℝ, E) E} (hL : L.support = ⋃ q, (fun u => P q (s, u)) '' Icc 0 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∀ (N : Set E), IsClosed N → ∀ (k : ℕ) (p : Fin k → ι) (τ : Fin k → ℝ → ℝ) (σ : Fin k → ℝ)
        (ξ : Fin k → ℝ → E), Injective p →
        (∀ x, σ x = 1 ∨ σ x = -1) →
        (∀ x, ContDiffOn ℝ ∞ (τ x) (Icc (-1) 1) ∧ MapsTo (τ x) (Icc (-1) 1) (Ioo 0 1)) →
        (∀ q, ∀ u ∈ Ico (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
          (ribbonPoint ε (P q (s, u)) t ∈ frontier N ↔ ∃ x, p x = q ∧ u = τ x t)) →
        (∀ x, ((P (p x) (s, 0)).proj ∈ N ↔ σ x = 1) ∧
          ((P (p x) (s, 1)).proj ∈ N ↔ σ x = -1)) →
        (∀ x, ∀ t ∈ Icc (-1 : ℝ) 1,
          ξ x t = ribbonPoint ε (P (p x) (s, τ x (σ x * t))) (σ x * t)) →
        _root_.Skein.Directed.IsRelLink 𝓘(ℝ, E) N ξ (_root_.Skein.bandSet (L.ribbon ε) ∩ N) ∧
        _root_.Skein.Directed.IsRelLink 𝓘(ℝ, E) (closure Nᶜ) (fun x t => ξ x (-t))
          (_root_.Skein.bandSet (L.ribbon ε) ∩ closure Nᶜ) := by
  obtain ⟨ε₀, hε₀, hcut⟩ := h.exists_pos_forall_isFamilyCrossing s
  refine ⟨ε₀, hε₀, fun ε hε hle N hN k p τ σ ξ hp hσ hτ hfr hside hξ => ?_⟩
  obtain ⟨n, b, hb, hset, -, -, hcr⟩ := hcut ε hε hle
  obtain ⟨comp, j, K, -, hcross, hrib⟩ := hcr N hN k p τ σ hp hσ hτ hfr hside
  rw [FramedLink.bandSet_ribbon, hL, ← hset]
  have hmem : ∀ x, ∀ t ∈ Icc (-1 : ℝ) 1, τ x t ∈ Ico (0 : ℝ) 1 := fun x t ht =>
    Ioo_subset_Ico_self ((hτ x).2 ht)
  have hval : ∀ x, ∀ t ∈ Icc (-1 : ℝ) 1,
      ribbonPoint ε (P (p x) (s, τ x t)) t = b (comp x) ((j x + τ x t) / K (comp x), t) :=
    fun x t ht => by
      have e := hrib x _ (hmem x t ht) 0 t
      rw [Int.cast_zero, add_zero] at e
      exact e.symm
  have hsig : ∀ x, ∀ t ∈ Icc (-1 : ℝ) 1, σ x * t ∈ Icc (-1 : ℝ) 1 := fun x t ht => by
    rcases hσ x with hx | hx <;> rw [hx] <;> constructor <;> linarith [ht.1, ht.2]
  refine ⟨hcross.isRelLink_inter hb fun x t ht => ?_,
    (hcross.compl hb).isRelLink_inter hb fun x t ht => ?_⟩
  · rw [hξ x t ht, hval x _ (hsig x t ht)]
  · show ξ x (-t) = _
    rw [hξ x (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩, mul_neg, ← neg_mul]
    refine hval x _ ?_
    have := hsig x t ht
    rw [neg_mul]
    exact ⟨by linarith [this.2], by linarith [this.1]⟩

omit [Finite ι] in
/-- The components of a link avoided by the pieces join them as pieces which succeed
themselves. -/
theorem sum_link (h : IsPieceFamily succ P) (M : FramedLink 𝓘(ℝ, E) E)
    (hd : ∀ p s, ∀ u ∈ Ico (0 : ℝ) 1, (P p (s, u)).proj ∉ M.image) :
    IsPieceFamily (Equiv.Perm.sumCongr succ (1 : Equiv.Perm (Fin M.numComponents)))
      (Sum.elim P fun j x => M.band j x.2) where
  smooth := by
    rintro (p | j)
    · exact h.smooth p
    · exact ((M.isFramedLinkBand.smooth j).comp contDiff_snd.contMDiff).contMDiffOn
  next := by
    rintro (p | j) s u hu
    · exact h.next p s u hu
    · show M.band j (1 + u) = M.band j u
      rw [add_comm]
      exact M.isFramedLinkBand.periodic j u
  independent := by
    rintro (p | j) s u hu
    · exact h.independent p s u hu
    · exact M.isFramedLinkBand.independent j u
  injective := by
    rintro s (p | i) (q | j) u hu v hv e
    · obtain ⟨rfl, rfl⟩ := h.injective s p q u hu v hv e
      exact ⟨rfl, rfl⟩
    · exact absurd (e ▸ M.proj_band_mem_image j v) (hd p s u hu)
    · exact absurd (e.symm ▸ M.proj_band_mem_image i u) (hd q s v hv)
    · obtain ⟨rfl, m, hm⟩ := M.isFramedLinkBand.injective i j u v e
      refine ⟨rfl, ?_⟩
      have h1 : ((-1 : ℤ) : ℝ) < m ∧ (m : ℝ) < ((1 : ℤ) : ℝ) := by
        push_cast
        constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
      rw [Int.cast_lt, Int.cast_lt] at h1
      rw [hm, show m = 0 by omega, Int.cast_zero, add_zero]

omit [Finite ι] in
/-- The framed points of pieces together with those of a link. -/
theorem iUnion_sum_link (M : FramedLink 𝓘(ℝ, E) E) (s : ℝ) :
    ⋃ q : ι ⊕ Fin M.numComponents,
        (fun u => Sum.elim P (fun j x => M.band j x.2) q (s, u)) '' Icc (0 : ℝ) 1 =
      (⋃ p, (fun u => P p (s, u)) '' Icc (0 : ℝ) 1) ∪ M.support := by
  rw [iUnion_sum]
  refine congrArg _ (iUnion_congr fun j => subset_antisymm (image_subset_range _ _) ?_)
  rintro _ ⟨t, rfl⟩
  refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
  show M.band j (Int.fract t) = M.band j t
  simpa using (M.isFramedLinkBand.periodic j).sub_int_mul_eq (x := t) ⌊t⌋

/-- **Ribbons of moving pieces beside a fixed link, cut.**  For a small width the ribbons of the
pieces at the parameter `0` and of the link `M` form a family of bands, whose link is isotopic to
every link through the pieces at the parameter `1` and `M`, and whose parts on the two sides of a
closed set are relative framed links as soon as the pieces cross its frontier once each and `M`
avoids it. -/
theorem exists_pos_forall_ribbon_union (h : IsPieceFamily succ P) (M : FramedLink 𝓘(ℝ, E) E)
    (hd : ∀ p s, ∀ u ∈ Ico (0 : ℝ) 1, (P p (s, u)).proj ∉ M.image) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → E) (hb : _root_.Skein.IsBandFamily 𝓘(ℝ, E) b),
        _root_.Skein.bandSet b = image2 (ribbonPoint ε)
          ((⋃ p, (fun u => P p (0, u)) '' Icc 0 1) ∪ M.support) (Icc (-1) 1) ∧
        (∀ L : FramedLink 𝓘(ℝ, E) E,
          L.support = (⋃ p, (fun u => P p (1, u)) '' Icc 0 1) ∪ M.support →
            (_root_.Skein.OtherBridge.bandLink hb.isBandGerm).IsIsotopic L) ∧
        ∀ (N : Set E), IsClosed N → ∀ (k : ℕ) (p : Fin k → ι) (τ : Fin k → ℝ → ℝ)
          (σ : Fin k → ℝ) (ξ : Fin k → ℝ → E), Injective p →
          (∀ x, σ x = 1 ∨ σ x = -1) →
          (∀ x, ContDiffOn ℝ ∞ (τ x) (Icc (-1) 1) ∧ MapsTo (τ x) (Icc (-1) 1) (Ioo 0 1)) →
          (∀ q, ∀ u ∈ Ico (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
            (ribbonPoint ε (P q (0, u)) t ∈ frontier N ↔ ∃ x, p x = q ∧ u = τ x t)) →
          (∀ z ∈ M.support, ∀ t ∈ Icc (-1 : ℝ) 1, ribbonPoint ε z t ∉ frontier N) →
          (∀ x, ((P (p x) (0, 0)).proj ∈ N ↔ σ x = 1) ∧
            ((P (p x) (0, 1)).proj ∈ N ↔ σ x = -1)) →
          (∀ x, ∀ t ∈ Icc (-1 : ℝ) 1,
            ξ x t = ribbonPoint ε (P (p x) (0, τ x (σ x * t))) (σ x * t)) →
          _root_.Skein.Directed.IsRelLink 𝓘(ℝ, E) N ξ (_root_.Skein.bandSet b ∩ N) ∧
          _root_.Skein.Directed.IsRelLink 𝓘(ℝ, E) (closure Nᶜ) (fun x t => ξ x (-t))
            (_root_.Skein.bandSet b ∩ closure Nᶜ) := by
  have hQ := h.sum_link M hd
  obtain ⟨L₀, hL₀⟩ := hQ.exists_framedLink 0
  obtain ⟨δ₁, hδ₁, hfam⟩ := L₀.exists_pos_forall_ribbon
  obtain ⟨δ₂, hδ₂, hcut⟩ := hQ.exists_pos_forall_isRelLink_inter 0 hL₀
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ε hε hle => ?_⟩
  obtain ⟨hb, hiso⟩ := hfam ε hε (hle.trans (min_le_left _ _))
  refine ⟨_, L₀.ribbon ε, hb, ?_, fun L hL => ?_, fun N hN k p τ σ ξ hp hσ hτ hfr hM hside hξ => ?_⟩
  · rw [FramedLink.bandSet_ribbon, hL₀, iUnion_sum_link]
  · exact hiso.trans _ _ _ (hQ.isIsotopic hL₀ (hL.trans (iUnion_sum_link M 1).symm))
  · refine hcut ε hε (hle.trans (min_le_right _ _)) N hN k (Sum.inl ∘ p) τ σ ξ
      (Sum.inl_injective.comp hp) hσ hτ ?_ hside hξ
    rintro (q | j) u hu t ht
    · exact (hfr q u hu t ht).trans (exists_congr fun x =>
        and_congr_left' (Sum.inl_injective.eq_iff (a := p x) (b := q)).symm)
    · exact iff_of_false (hM _ (mem_iUnion.2 ⟨j, u, rfl⟩) t ht) (by simp)

end IsPieceFamily

end Canon
