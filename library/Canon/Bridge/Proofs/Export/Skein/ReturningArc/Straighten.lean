/-
Diagrams with one band that nothing crosses, changed.
-/
import Canon.Lemmas.Skein.BandGerm
import Canon.Lemmas.Skein.TangleDiagram.Fibres
import Canon.Lemmas.Skein.TangleParamOpens
import Canon.Lemmas.Skein.TangleStack
import Canon.Lemmas.Skein.TangleUnstack
import Canon.Lemmas.Skein.Wall.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Changing a band that nothing crosses

A band that no band crosses, itself included, may be changed over its shadow without touching the
others as long as its ends stay within its old ends, and in this way its heights are made linear.

## Main statements

* `Export.isTangleParam_update`: a tangle with one band changed.
* `Export.exists_straightened`: the heights of one band are made linear by an isotopy.
-/

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff

namespace Export

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {X : Set S}
  {L : Type*} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- A point of a band of a diagram lies over the shadow of its core. -/
theorem exists_shadow_eq (h : Skein.IsDiagramPosition I X c a) {p : S × ℝ}
    (hp : p ∈ Skein.bandSystemSet c a) :
    ∃ κ, ∃ t ∈ Skein.coreDomain n m κ, Skein.coreShadow c a κ t = p.1 :=
  let ⟨κ, t, ht, hz, _⟩ := h.mem_bandSystemSet_iff.1 (show (p.1, p.2) ∈ _ from hp)
  ⟨κ, t, ht, hz⟩

/-- Two points of the ends of a tangle with the same height over one component of the end locus
are equal. -/
theorem eq_of_end_mem (h : Skein.IsTangleParam I X c a) {j j' : Fin m} {t t' : ℝ}
    (ht : t = 0 ∨ t = 1) (ht' : t' = 0 ∨ t' = 1) {s s' : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1)
    (hs' : s' ∈ Icc (-1 : ℝ) 1)
    (hX : connectedComponentIn X (a j (t, s)).1 = connectedComponentIn X (a j' (t', s')).1)
    (hh : (a j (t, s)).2 = (a j' (t', s')).2) : a j (t, s) = a j' (t', s') := by
  have hm : ∀ {t : ℝ} {s : ℝ}, t = 0 ∨ t = 1 → s ∈ Icc (-1 : ℝ) 1 → (t, s) ∈ Skein.bandRect :=
    fun ht hs => ⟨by rcases ht with rfl | rfl <;> simp, hs⟩
  exact h.2.2.2 _ (.inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ (hm ht hs)⟩)) _
    (.inr (mem_iUnion.2 ⟨j', mem_image_of_mem _ (hm ht' hs')⟩))
    ((h.1.2.2.2.2.1 j _ (hm ht hs)).2 ht) ((h.1.2.2.2.2.1 j' _ (hm ht' hs')).2 ht') hX hh

/-- A boundary tangle with one band changed into a band disjoint from the others, with ends
inside the old ends. -/
theorem isTangleParam_update (h : Skein.IsTangleParam I X c a) {P : ℝ × ℝ → S × ℝ} {i : Fin m}
    (hP : Skein.IsTangleParam I X (fun k : Fin 0 => k.elim0) fun _ : Fin 1 => P)
    (hc : ∀ p ∈ Skein.bandRect, P p ∉ Skein.bandSet c)
    (ha : ∀ j, j ≠ i → ∀ p ∈ Skein.bandRect, ∀ q ∈ Skein.bandRect, P p ≠ a j q)
    (hends : ∀ t : ℝ, t = 0 ∨ t = 1 → ∀ s ∈ Icc (-1 : ℝ) 1, ∃ s' ∈ Icc (-1 : ℝ) 1,
      P (t, s) = a i (t, s')) :
    Skein.IsTangleParam I X c (update a i P) := by
  obtain ⟨⟨b1, hsm, hder, hinj, hbd, hdis⟩, hv, hmono, hheight⟩ := h
  obtain ⟨⟨-, psm, pder, pinj, pbd, -⟩, pv, pmono, -⟩ := hP
  refine ⟨⟨b1, fun j => ?_, fun j => ?_, fun j j' p hp q hq e => ?_, fun j => ?_, ?_⟩,
    fun j => ?_, fun j => ?_, fun p hp q hq hpb hqb hX hh => ?_⟩
  · rcases eq_or_ne j i with rfl | hj <;> [rw [update_self]; rw [update_of_ne hj]]
    exacts [psm 0, hsm j]
  · rcases eq_or_ne j i with rfl | hj <;> [rw [update_self]; rw [update_of_ne hj]]
    exacts [pder 0, hder j]
  · rcases eq_or_ne j i with hj | hj <;> rcases eq_or_ne j' i with hj' | hj'
    · subst hj hj'
      rw [update_self] at e
      exact ⟨rfl, (pinj 0 0 p hp q hq e).2⟩
    · subst hj
      rw [update_self, update_of_ne hj'] at e
      exact absurd e (ha j' hj' p hp q hq)
    · subst hj'
      rw [update_self, update_of_ne hj] at e
      exact absurd e.symm (ha j hj q hq p hp)
    · rw [update_of_ne hj, update_of_ne hj'] at e
      exact hinj j j' p hp q hq e
  · rcases eq_or_ne j i with rfl | hj <;> [rw [update_self]; rw [update_of_ne hj]]
    exacts [pbd 0, hbd j]
  · refine Set.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨j, hj'⟩ := mem_iUnion.1 hx'
    rcases eq_or_ne j i with rfl | hj
    · rw [update_self] at hj'
      obtain ⟨p, hp, rfl⟩ := hj'
      exact hc p hp hx
    · rw [update_of_ne hj] at hj'
      exact Set.disjoint_left.1 hdis hx (mem_iUnion.2 ⟨j, hj'⟩)
  · rcases eq_or_ne j i with rfl | hj <;> [rw [update_self]; rw [update_of_ne hj]]
    exacts [pv 0, hv j]
  · rcases eq_or_ne j i with rfl | hj <;> [rw [update_self]; rw [update_of_ne hj]]
    exacts [pmono 0, hmono j]
  · have old : ∀ x ∈ Skein.bandSystemSet c (update a i P),
        x ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) → x ∈ Skein.bandSystemSet c a := by
      rintro x (hx | hx) hxb
      · exact .inl hx
      · obtain ⟨j, hj'⟩ := mem_iUnion.1 hx
        rcases eq_or_ne j i with rfl | hj
        · rw [update_self] at hj'
          obtain ⟨⟨t, s⟩, hts, rfl⟩ := hj'
          obtain ⟨s', hs', e⟩ := hends t ((pbd 0 _ hts).1 hxb) s hts.2
          exact e ▸ .inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ ⟨hts.1, hs'⟩⟩)
        · rw [update_of_ne hj] at hj'
          exact .inr (mem_iUnion.2 ⟨j, hj'⟩)
    exact hheight p (old p hp hpb) q (old q hq hqb) hpb hqb hX hh

/-- A vertical band over an immersed arc, with heights strictly increasing across it and ends
inside those of a band of a tangle, is a boundary tangle. -/
theorem isTangleParam_single (h : Skein.IsTangleParam I X c a) {P : ℝ × ℝ → S × ℝ} {i : Fin m}
    {x : ℝ → S} (hx : ContMDiffOn 𝓘(ℝ) I ∞ x (Icc 0 1))
    (hxi : InjOn x (Icc 0 1)) (hxb : ∀ t ∈ Icc (0 : ℝ) 1, (x t ∈ I.boundary S ↔ t = 0 ∨ t = 1))
    (hxv : ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ) I x (Icc 0 1) t (1 : ℝ) ≠ 0)
    {G : ℝ × ℝ → ℝ} (hG : ContDiffOn ℝ ∞ G Skein.bandRect)
    (hG' : ∀ p ∈ Skein.bandRect, 0 < fderivWithin ℝ G Skein.bandRect p (0, 1))
    (hP : ∀ p ∈ Skein.bandRect, P p = (x p.1, G p))
    (hends : ∀ t : ℝ, t = 0 ∨ t = 1 → ∀ s ∈ Icc (-1 : ℝ) 1, ∃ s' ∈ Icc (-1 : ℝ) 1,
      P (t, s) = a i (t, s')) :
    Skein.IsTangleParam I X (fun k : Fin 0 => k.elim0) fun _ : Fin 1 => P := by
  have hmono : ∀ t ∈ Icc (0 : ℝ) 1, StrictMonoOn (fun s => G (t, s)) (Icc (-1) 1) := fun t ht => by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (hG.continuousOn.comp (by fun_prop) fun s hs => ⟨ht, hs⟩) fun s hs => ?_
    rw [interior_Icc] at hs
    have hd := ((hG.differentiableOn (by simp)) (t, s)
      ⟨ht, Ioo_subset_Icc_self hs⟩).hasFDerivWithinAt.comp_hasDerivWithinAt s
        (((hasDerivAt_const s t).prodMk (hasDerivAt_id s)).hasDerivWithinAt
          (s := Icc (-1 : ℝ) 1)) fun w hw => ⟨ht, hw⟩
    have hd' : HasDerivAt (fun s => G (t, s)) (fderivWithin ℝ G Skein.bandRect (t, s) (0, 1)) s :=
      hd.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    rw [hd'.deriv]
    exact hG' _ ⟨ht, Ioo_subset_Icc_self hs⟩
  have hsmx : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (fun p : ℝ × ℝ => x p.1) Skein.bandRect :=
    hx.comp (contMDiff_iff_contDiff.2 contDiff_fst).contMDiffOn fun p hp => hp.1
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ)) ∞ P Skein.bandRect :=
    (hsmx.prodMk hG.contMDiffOn).congr hP
  refine ⟨⟨⟨fun k => k.elim0, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0,
    fun k => k.elim0⟩, fun _ => hsm, fun _ p hp => ?_, fun _ _ p hp q hq e => ?_,
    fun _ p hp => ?_, ?_⟩, fun _ t ht s hs => ?_, fun _ t ht => ?_, ?_⟩
  · have hu := Skein.TangleStack.uniqueMDiffOn_bandRect p hp
    have h1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => x q.1) Skein.bandRect p
        ((mfderivWithin 𝓘(ℝ) I x (Icc 0 1) p.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) :=
      HasMFDerivWithinAt.comp (f := Prod.fst) (g := x) p
        (((hx p.1 hp.1).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt)
        (hasFDerivAt_fst.hasMFDerivAt.hasMFDerivWithinAt) fun q hq => hq.1
    have h2 := ((hG.differentiableOn (by simp)) p hp).hasFDerivWithinAt.hasMFDerivWithinAt
    rw [mfderivWithin_congr hP (hP p hp), (h1.prodMk h2).mfderivWithin hu]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨u, w⟩ := v
    have e1 : mfderivWithin 𝓘(ℝ) I x (Icc 0 1) p.1 u = 0 := congrArg Prod.fst hv
    have e2 : fderivWithin ℝ G Skein.bandRect p (u, w) = 0 := congrArg Prod.snd hv
    have hu0 : u = 0 := by
      have e' : mfderivWithin 𝓘(ℝ) I x (Icc 0 1) p.1 u =
          (u : ℝ) • mfderivWithin 𝓘(ℝ) I x (Icc 0 1) p.1 (1 : ℝ) := by
        conv_lhs => rw [show (u : ℝ) = (u : ℝ) • (1 : ℝ) from (mul_one u).symm]
        exact map_smul _ u (1 : ℝ)
      exact (smul_eq_zero.1 (e'.symm.trans e1)).resolve_right (hxv p.1 hp.1)
    subst hu0
    have e3 : w * fderivWithin ℝ G Skein.bandRect p (0, 1) = 0 := by
      rw [← smul_eq_mul, ← map_smul]
      simpa using e2
    exact Prod.ext rfl (show w = (0 : ℝ) from (mul_eq_zero.1 e3).resolve_right (hG' p hp).ne')
  · dsimp only at e
    rw [hP p hp, hP q hq] at e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have ht := hxi hp.1 hq.1 e1
    refine ⟨Subsingleton.elim _ _, Prod.ext ht ((hmono p.1 hp.1).injOn hp.2 hq.2 ?_)⟩
    show G (p.1, p.2) = G (p.1, q.2)
    exact e2.trans (congrArg G (Prod.ext ht.symm rfl))
  · dsimp only
    rw [Skein.TangleStack.mem_boundary_prod_real_iff, hP p hp]
    exact hxb p.1 hp.1
  · exact Set.disjoint_left.2 fun y ⟨k, _⟩ _ => k.elim0
  · obtain ⟨s', hs', e⟩ := hends t ht s hs
    obtain ⟨s₀, hs₀, e₀⟩ := hends t ht 0 (by simp)
    dsimp only
    rw [e, e₀]
    refine ⟨(h.2.1 i t ht s' hs').1, ?_⟩
    rw [(h.2.1 i t ht s' hs').2, (h.2.1 i t ht s₀ hs₀).2]
  · intro s hs s' hs' hlt
    have ht' : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    simp only [hP _ (show (t, s) ∈ Skein.bandRect from ⟨ht', hs⟩),
      hP _ (show (t, s') ∈ Skein.bandRect from ⟨ht', hs'⟩)]
    exact hmono t ht' hs hs' hlt
  · intro y hy y' hy' hyb hyb' hX hh
    have old : ∀ y ∈ Skein.bandSystemSet (fun k : Fin 0 => k.elim0) (fun _ : Fin 1 => P),
        y ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) →
        ∃ t : ℝ, (t = 0 ∨ t = 1) ∧ ∃ s ∈ Icc (-1 : ℝ) 1, y = a i (t, s) := by
      rintro y (⟨k, _⟩ | hy) hyb
      · exact k.elim0
      · obtain ⟨_, ⟨t, s⟩, hts, rfl⟩ := mem_iUnion.1 hy
        dsimp only at hyb
        rw [Skein.TangleStack.mem_boundary_prod_real_iff, hP _ hts, hxb t hts.1] at hyb
        obtain ⟨s', hs', e⟩ := hends t hyb s hts.2
        exact ⟨t, hyb, s', hs', e⟩
    obtain ⟨t, ht, s, hs, rfl⟩ := old y hy hyb
    obtain ⟨t', ht', s', hs', rfl⟩ := old y' hy' hyb'
    exact eq_of_end_mem h ht ht' hs hs' hX hh

/-- The heights of a vertical band increase across it. -/
theorem fderivWithin_snd_pos (h : Skein.IsTangleParam I X c a) {i : Fin m} {x : ℝ → S}
    (hx : ∀ p ∈ Skein.bandRect, (a i p).1 = x p.1) :
    ∀ p ∈ Skein.bandRect,
      0 < fderivWithin ℝ (fun q => (a i q).2) Skein.bandRect p (0, 1) := by
  set G := fun q => (a i q).2
  have hG : ContDiffOn ℝ ∞ G Skein.bandRect :=
    contMDiffOn_iff_contDiffOn.1 (contMDiff_snd.comp_contMDiffOn (h.1.2.1 i))
  have hR : UniqueDiffOn ℝ Skein.bandRect :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))
  have hconn : IsPreconnected Skein.bandRect := isPreconnected_Icc.prod isPreconnected_Icc
  have hcont : ContinuousOn (fun p => fderivWithin ℝ G Skein.bandRect p (0, 1)) Skein.bandRect :=
    (hG.continuousOn_fderivWithin hR (by simp)).clm_apply continuousOn_const
  have hd : ∀ p ∈ Skein.bandRect, HasDerivWithinAt (fun s => G (p.1, s))
      (fderivWithin ℝ G Skein.bandRect p (0, 1)) (Icc (-1) 1) p.2 := fun p hp =>
    ((hG.differentiableOn (by simp)) p hp).hasFDerivWithinAt.comp_hasDerivWithinAt p.2
      (((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)).hasDerivWithinAt)
      fun w (hw : w ∈ Icc (-1 : ℝ) 1) => (⟨hp.1, hw⟩ : (p.1, w) ∈ Skein.bandRect)
  have hne : ∀ p ∈ Skein.bandRect, fderivWithin ℝ G Skein.bandRect p (0, 1) ≠ 0 := by
    rintro ⟨t, s⟩ hp h0
    have hL := ((h.1.2.1 i).mdifferentiableOn (by simp) (t, s) hp).hasMFDerivWithinAt
    have hι : HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) (fun w : ℝ => (t, w)) (Icc (-1) 1) s
        (ContinuousLinearMap.toSpanSingleton ℝ ((0 : ℝ), (1 : ℝ))) :=
      ((hasDerivAt_const s t).prodMk (hasDerivAt_id s)).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
    have h1 := HasMFDerivWithinAt.comp (f := fun w : ℝ => (t, w)) (g := a i) s hL hι
      fun w hw => ⟨hp.1, hw⟩
    have h2 : HasMFDerivWithinAt 𝓘(ℝ) (I.prod 𝓘(ℝ)) (fun w => (x t, G (t, w))) (Icc (-1) 1) s
        ((0 : ℝ →L[ℝ] E).prod (ContinuousLinearMap.toSpanSingleton ℝ
          (fderivWithin ℝ G Skein.bandRect (t, s) (0, 1)))) :=
      (hasMFDerivWithinAt_const _ _ _).prodMk
        (hd (t, s) hp).hasFDerivWithinAt.hasMFDerivWithinAt
    have he : ∀ w ∈ Icc (-1 : ℝ) 1, (x t, G (t, w)) = (a i ∘ fun w : ℝ => (t, w)) w := fun w hw =>
      Prod.ext (hx (t, w) ⟨hp.1, hw⟩).symm rfl
    have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Icc (-1 : ℝ) 1) s :=
      (uniqueDiffOn_Icc (by norm_num) s hp.2).uniqueMDiffWithinAt
    have key := ((h1.congr_mono he (he s hp.2) subset_rfl).mfderivWithin hu).symm.trans
      (h2.mfderivWithin hu)
    have key' := congrFun (congrArg DFunLike.coe key) (1 : ℝ)
    have hv : mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ)) (a i) Skein.bandRect (t, s)
        ((0 : ℝ), (1 : ℝ)) = 0 := by
      refine Eq.trans ?_ (key'.trans (Prod.ext rfl (show (1 : ℝ) • _ = (0 : ℝ) by
        rw [h0, smul_zero])))
      exact congrArg _ (show ((0 : ℝ), (1 : ℝ)) = (1 : ℝ) • ((0 : ℝ), (1 : ℝ)) from
        (one_smul ℝ _).symm)
    exact one_ne_zero (congrArg Prod.snd ((injective_iff_map_eq_zero _).1
      (h.1.2.2.1 i (t, s) hp) _ hv))
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ Skein.bandRect := ⟨by simp, by simp⟩
  have hpos : 0 < fderivWithin ℝ G Skein.bandRect (0, 0) (0, 1) := by
    refine lt_of_le_of_ne ?_ (hne _ h00).symm
    rw [← (hd (0, 0) h00).derivWithin (uniqueDiffOn_Icc (by norm_num) 0 (by simp))]
    exact ((h.2.2.1 i 0 (by simp)).monotoneOn).derivWithin_nonneg
  intro p hp
  by_contra hle
  obtain ⟨q, hq, hq0⟩ := hconn.intermediate_value hp h00 hcont ⟨not_lt.1 hle, hpos.le⟩
  exact hne q hq hq0

/-- **Straightening.**  The heights of a band that no band crosses are made linear by an isotopy,
for every small width. -/
theorem exists_straightened (h : Skein.IsDiagramPosition I X c a) (i : Fin m)
    (hinj : ∀ κ, ∀ t ∈ Skein.coreDomain n m κ, ∀ t' ∈ Icc (0 : ℝ) 1,
      Skein.coreShadow c a κ t = Skein.coreShadow c a (.inr i) t' → κ = .inr i ∧ t = t') {x : ℝ → S} (hxdef : x = fun t => (a i (t, 0)).1) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w : ℝ, 0 < w → w ≤ w₀ → ∀ P : ℝ × ℝ → S × ℝ,
      (∀ p ∈ Skein.bandRect, P p =
        (x p.1, (a i (0, 0)).2 + p.1 * ((a i (1, 0)).2 - (a i (0, 0)).2) + w * p.2)) →
      ∀ (σ : Fin m → Bool → L) (T : Skein.StatedTangle I X L),
        T.1 = (Skein.bandSystemSet c a, Skein.bandEnds a σ) →
        (∀ t : ℝ, t = 0 ∨ t = 1 → ∀ s ∈ Icc (-1 : ℝ) 1, ∃ s' ∈ Icc (-1 : ℝ) 1,
          P (t, s) = a i (t, s')) ∧
        ∃ (hP : Skein.IsTangleParam I X c (update a i P)),
          T.IsotopicB (Skein.StatedTangle.ofParam hP σ) := by
  subst hxdef
  set x := fun t => (a i (t, 0)).1
  set h₀ := (a i (0, 0)).2
  set h₁ := (a i (1, 0)).2
  set G := fun q => (a i q).2 with hGdef
  have hv : ∀ p ∈ Skein.bandRect, (a i p).1 = x p.1 := fun p hp => h.2.2.1 i p hp
  have hG : ContDiffOn ℝ ∞ G Skein.bandRect :=
    contMDiffOn_iff_contDiffOn.1 (contMDiff_snd.comp_contMDiffOn (h.1.1.2.1 i))
  have hpos := fderivWithin_snd_pos h.1 hv
  have hcore : ContMDiffOn 𝓘(ℝ) (I.prod 𝓘(ℝ)) ∞ (fun t => a i (t, 0)) (Icc 0 1) :=
    (h.1.1.2.1 i).comp (contMDiff_iff_contDiff.2 (by fun_prop :
      ContDiff ℝ ∞ fun t : ℝ => (t, (0 : ℝ)))).contMDiffOn fun t ht => ⟨ht, by simp⟩
  have hx : ContMDiffOn 𝓘(ℝ) I ∞ x (Icc 0 1) := contMDiff_fst.comp_contMDiffOn hcore
  have hxi : InjOn x (Icc 0 1) := fun t ht t' ht' e => (hinj (.inr i) t ht t' ht' e).2
  have hxb : ∀ t ∈ Icc (0 : ℝ) 1, (x t ∈ I.boundary S ↔ t = 0 ∨ t = 1) := fun t ht =>
    (Skein.TangleStack.mem_boundary_prod_real_iff (p := a i (t, 0))).symm.trans
      (h.1.1.2.2.2.2.1 i (t, 0) ⟨ht, by simp⟩)
  have hxv : ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ) I x (Icc 0 1) t (1 : ℝ) ≠ 0 :=
    fun t ht => h.2.2.2.1 (.inr i) t ht
  have hstrict : ∀ t : ℝ, t = 0 ∨ t = 1 → StrictMonoOn (fun s => G (t, s)) (Icc (-1) 1) :=
    fun t ht => h.1.2.2.1 i t ht
  -- the width
  obtain ⟨w₀, hw₀, hroom⟩ : ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ t : ℝ, t = 0 ∨ t = 1 →
      G (t, -1) ≤ G (t, 0) - w₀ ∧ G (t, 0) + w₀ ≤ G (t, 1) := by
    have hlt : ∀ t : ℝ, t = 0 ∨ t = 1 → G (t, -1) < G (t, 0) ∧ G (t, 0) < G (t, 1) :=
      fun t ht => ⟨hstrict t ht (by simp) (by simp) (by norm_num),
        hstrict t ht (by simp) (by simp) (by norm_num)⟩
    have l0 := hlt 0 (.inl rfl)
    have l1 := hlt 1 (.inr rfl)
    refine ⟨min (min (G (0, 0) - G (0, -1)) (G (0, 1) - G (0, 0)))
      (min (G (1, 0) - G (1, -1)) (G (1, 1) - G (1, 0))), by simp [l0, l1], fun t ht => ?_⟩
    rcases ht with rfl | rfl <;> constructor <;>
      linarith [min_le_left (min (G (0, 0) - G (0, -1)) (G (0, 1) - G (0, 0)))
          (min (G (1, 0) - G (1, -1)) (G (1, 1) - G (1, 0))),
        min_le_right (min (G (0, 0) - G (0, -1)) (G (0, 1) - G (0, 0)))
          (min (G (1, 0) - G (1, -1)) (G (1, 1) - G (1, 0))),
        min_le_left (G (0, 0) - G (0, -1)) (G (0, 1) - G (0, 0)),
        min_le_right (G (0, 0) - G (0, -1)) (G (0, 1) - G (0, 0)),
        min_le_left (G (1, 0) - G (1, -1)) (G (1, 1) - G (1, 0)),
        min_le_right (G (1, 0) - G (1, -1)) (G (1, 1) - G (1, 0))]
  refine ⟨w₀, hw₀, fun w hw hww P hP σ T hT => ?_⟩
  set ℓ := fun q : ℝ × ℝ => h₀ + q.1 * (h₁ - h₀) + w * q.2 with hℓ
  set Q : ℝ → ℝ × ℝ → S × ℝ := fun u q =>
    (x q.1, (1 - Real.smoothTransition u) * G q + Real.smoothTransition u * ℓ q) with hQ
  have hmem : ∀ t : ℝ, t = 0 ∨ t = 1 → ∀ s ∈ Icc (-1 : ℝ) 1,
      ℓ (t, s) ∈ Icc (G (t, -1)) (G (t, 1)) := fun t ht s hs => by
    have hl : ℓ (t, s) = G (t, 0) + w * s := by
      rcases ht with rfl | rfl <;> simp [hℓ, h₀, h₁, hGdef]
    rw [hl]
    have h1 : |w * s| ≤ w₀ := by
      rw [abs_mul, abs_of_pos hw]
      exact (mul_le_mul hww (abs_le.2 hs) (abs_nonneg _) hw₀.le).trans_eq (mul_one _)
    obtain ⟨h1, h1'⟩ := abs_le.1 h1
    constructor <;> linarith [(hroom t ht).1, (hroom t ht).2]
  have hQends : ∀ u, ∀ t : ℝ, t = 0 ∨ t = 1 → ∀ s ∈ Icc (-1 : ℝ) 1,
      ∃ s' ∈ Icc (-1 : ℝ) 1, Q u (t, s) = a i (t, s') := fun u t ht s hs => by
    have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    have hGs : G (t, s) ∈ Icc (G (t, -1)) (G (t, 1)) :=
      ⟨(hstrict t ht).monotoneOn (by simp) hs hs.1, (hstrict t ht).monotoneOn hs (by simp) hs.2⟩
    obtain ⟨s', hs', e⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
      (hG.continuousOn.comp (by fun_prop) fun w hw => ⟨htI, hw⟩ :
        ContinuousOn (fun w => G (t, w)) (Icc (-1) 1))
      ((convex_Icc (G (t, -1)) (G (t, 1))) hGs (hmem t ht s hs)
        (sub_nonneg.2 (Real.smoothTransition.le_one u)) (Real.smoothTransition.nonneg u) (by ring))
    exact ⟨s', hs', Prod.ext (hv (t, s') ⟨htI, hs'⟩).symm
      (by simpa [hQ, smul_eq_mul] using e.symm)⟩
  have hQparam : ∀ u, Skein.IsTangleParam I X c (update a i (Q u)) := fun u => by
    set r := Real.smoothTransition u
    have hℓd : ∀ p, HasFDerivAt ℓ
        ((h₁ - h₀) • ContinuousLinearMap.fst ℝ ℝ ℝ + w • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      fun p => ((hasFDerivAt_fst.mul_const (h₁ - h₀)).const_add h₀).add
        (hasFDerivAt_snd.const_mul w)
    have hR : UniqueDiffOn ℝ Skein.bandRect :=
      (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))
    refine isTangleParam_update h.1 (isTangleParam_single h.1 hx hxi hxb hxv
      (G := fun q => (1 - r) * G q + r * ℓ q)
      ((contDiffOn_const.mul hG).add (by fun_prop)) (fun p hp => ?_) (fun p _ => rfl) (hQends u))
      (fun p hp hpc => ?_) (fun j hj p hp q hq e => ?_) (hQends u)
    · have hd : HasFDerivWithinAt (fun q => (1 - r) * G q + r * ℓ q) _ Skein.bandRect p :=
        (((hG.differentiableOn (by simp)) p hp).hasFDerivWithinAt.const_mul (1 - r)).add
        ((hℓd p).hasFDerivWithinAt.const_mul r)
      rw [hd.fderivWithin (hR p hp)]
      have hr0 := Real.smoothTransition.nonneg u
      have hr1 := Real.smoothTransition.le_one u
      have hg := hpos p hp
      simp
      rcases hr0.eq_or_lt with hr | hr
      · nlinarith
      · have := mul_pos hr hw
        nlinarith [mul_nonneg (sub_nonneg.2 hr1) hg.le]
    · obtain ⟨k, s, t, ht, e⟩ := hpc
      have e1 : (c k (s, t)).1 = x p.1 := by
        have e' := congrArg Prod.fst e
        exact e'
      obtain ⟨κ, t', ht', -⟩ := exists_shadow_eq h (.inl ⟨k, s, t, ht, rfl⟩ :
        c k (s, t) ∈ Skein.bandSystemSet c a)
      have hs : Int.fract s ∈ Skein.coreDomain n m (.inl k) :=
        ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩
      have hper : (c k (Int.fract s, 0)).1 = (c k (s, 0)).1 := by
        have hp' : Function.Periodic (fun s => (c k (s, 0)).1) 1 := fun s =>
          congrArg Prod.fst (h.1.1.1.2.1 k s 0)
        rw [Int.fract]
        simpa using hp'.sub_int_mul_eq (x := s) ⌊s⌋
      exact Sum.inl_ne_inr (hinj (.inl k) _ hs p.1 hp.1
        (hper.trans ((h.2.1 k s t (abs_le.1 ht)).symm.trans e1))).1
    · have e1 : (a j q).1 = x p.1 := by
        have e' := congrArg Prod.fst e.symm
        exact e'
      exact hj (Sum.inr.inj (hinj (.inr j) q.1 hq.1 p.1 hp.1
        ((h.2.2.1 j q hq).symm.trans e1)).1)
  have hQ1 : ∀ p ∈ Skein.bandRect, Q 1 p = P p := fun p hp => by
    rw [hP p hp]
    simp [hQ, hℓ, Real.smoothTransition.one_of_one_le le_rfl]
  have hQ0 : ∀ p ∈ Skein.bandRect, Q 0 p = a i p := fun p hp =>
    Prod.ext (hv p hp).symm (by simp [hQ, hGdef, Real.smoothTransition.zero_of_nonpos le_rfl])
  have hcongr : ∀ {b b' : Fin m → ℝ × ℝ → S × ℝ}, (∀ j, EqOn (b j) (b' j) Skein.bandRect) →
      (Skein.bandSystemSet c b, Skein.bandEnds b σ) =
        (Skein.bandSystemSet c b', Skein.bandEnds b' σ) := fun {b b'} e =>
    Prod.ext (congrArg (Skein.bandSet c ∪ ·) (iUnion_congr fun j => (e j).image_eq))
      (funext fun l => Set.ext fun y => exists_congr fun j => exists_congr fun s =>
        and_congr_right fun hs => by rw [e j ⟨by simp, hs⟩, e j ⟨by simp, hs⟩])
  have hPparam : Skein.IsTangleParam I X c (update a i P) := by
    refine (hQparam 1).congr_arcs fun j => ?_
    rcases eq_or_ne j i with rfl | hj
    · simp only [update_self]
      exact fun p hp => (hQ1 p hp).symm
    · simp only [update_of_ne hj]
      intro p _
      trivial
  refine ⟨fun t ht s hs => ?_, hPparam, n, m, fun _ => c, fun u => update a i (Q u), σ,
    ⟨fun k => ?_, fun j => ?_⟩, fun u _ => hQparam u, hT.trans (hcongr fun j => ?_),
    hcongr fun j => ?_⟩
  · obtain ⟨s', hs', e⟩ := hQends 1 t ht s hs
    exact ⟨s', hs', (hQ1 (t, s) ⟨by rcases ht with rfl | rfl <;> simp, hs⟩) ▸ e⟩
  · exact (h.1.1.1.1 k).comp (contMDiff_iff_contDiff.2 contDiff_snd)
  · rcases eq_or_ne j i with rfl | hj
    · simp only [update_self]
      refine ((hx.comp (contMDiff_iff_contDiff.2 (by fun_prop : ContDiff ℝ ∞
        fun p : ℝ × ℝ × ℝ => p.2.1)).contMDiffOn fun p hp => hp.2.1).prodMk ?_)
      refine contMDiffOn_iff_contDiffOn.2 (ContDiffOn.add (ContDiffOn.mul ?_ ?_) ?_)
      · exact (contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).contDiffOn
      · exact hG.comp contDiff_snd.contDiffOn fun p hp => hp.2
      · exact ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
          (by fun_prop)).contDiffOn
    · simp only [update_of_ne hj]
      exact (h.1.1.2.1 j).comp (contMDiff_iff_contDiff.2 contDiff_snd).contMDiffOn fun p hp => hp.2
  · rcases eq_or_ne j i with rfl | hj
    · simp only [update_self]
      exact fun p hp => (hQ0 p hp).symm
    · simp only [update_of_ne hj]
      intro p _
      rfl
  · rcases eq_or_ne j i with rfl | hj
    · simp only [update_self]
      exact fun p hp => (hQ1 p hp).symm
    · simp only [update_of_ne hj]
      intro p _
      rfl

end Export

end
