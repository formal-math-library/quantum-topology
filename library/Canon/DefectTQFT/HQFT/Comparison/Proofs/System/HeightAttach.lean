/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Delta.CollarTwice
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.JoinOriented
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Bordism.Cut
import Canon.Lemmas.Bordism.EndsEmbedding
import Canon.Lemmas.Bordism.Lagrangian

/-!
# A system under a height put on the incoming end of a bordism

A system on the part of the product with the line under a height on the incoming end is put into
the collar, and a system of the bordism is slid above it.  When the top faces are those of the
incoming end, with opposite signs, the joined system is glued and oriented, and has the bottom
faces at the incoming end in place of the old ones.

## Main definitions

* `FieldTheoryResults.RimSystem.slideHeight`: the height of a point of the collar while sliding.
* `FieldTheoryResults.RimSystem.IsUnderHeight`: systems under a height that fit a system of the bordism.

## Main results

* `FieldTheoryResults.RimSystem.exists_collarSlide`: the slide.
* `FieldTheoryResults.RimSystem.IsUnderHeight.exists_attach`: the joined system.
-/

open Set Function Topology AlgebraicTopology Module
open DefectTQFT DefectTQFT.TetraSystem
open FieldTheoryResults.Orbifold (faceMapping freeFaces)
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FieldTheoryResults.RimSystem

variable {Y₀ Y₁ : BordismB.ClosedOrientedManifold 2} (V : BordismB Y₀ Y₁)

/-- The height of a point of the collar at the time `t` of sliding above `h`: below `M` it moves up,
from the end to `h`, and above `M` it stays. -/
def slideHeight (M : ℝ) (h : Y₀.carrier → ℝ) (t : ℝ) (p : EuclideanHalfSpace 1 × Y₀.carrier) :
    ℝ :=
  Manifold.halfLineCoord p.1 + t * h p.2 * max 0 (1 - Manifold.halfLineCoord p.1 / M)

/-- The slide is increasing in the height. -/
theorem slideHeight_strictMono {M b t : ℝ} (hb₀ : 0 ≤ b) (hb : b < M) (ht₀ : 0 ≤ t) (ht : t ≤ 1)
    {s s' : ℝ} (hs : s < s') :
    s + t * b * max 0 (1 - s / M) < s' + t * b * max 0 (1 - s' / M) := by
  have hM : 0 < M := hb₀.trans_lt hb
  have hd : max 0 (1 - s / M) ≤ max 0 (1 - s' / M) + (s' - s) / M := by
    have h₁ := le_max_right 0 (1 - s' / M)
    have h₂ := le_max_left 0 (1 - s' / M)
    have h₃ : 0 ≤ (s' - s) / M := (div_pos (sub_pos.2 hs) hM).le
    have h₄ : (s' - s) / M = s' / M - s / M := sub_div _ _ _
    exact max_le (by linarith) (by linarith)
  have hlt : t * b * ((s' - s) / M) < s' - s := by
    rw [mul_div_assoc', div_lt_iff₀ hM]
    have : t * b < M := (mul_le_of_le_one_left hb₀ ht).trans_lt hb
    nlinarith [sub_pos.2 hs]
  nlinarith [mul_le_mul_of_nonneg_left hd (mul_nonneg ht₀ hb₀)]

/-- **The slide of a bordism above a height on the incoming end.** -/
theorem exists_collarSlide {h : Y₀.carrier → ℝ} (hc : Continuous h) (h0 : ∀ y, 0 ≤ h y) :
    ∃ (M : ℝ) (H : C(I × V.carrier, V.carrier)), 0 < M ∧ (∀ y, h y < M) ∧
      (∀ t, Injective fun w => H (t, w)) ∧ (∀ w, H (0, w) = w) ∧
      (∀ t w, (∀ p, V.inCollar p = w → M ≤ Manifold.halfLineCoord p.1) → H (t, w) = w) ∧
      ∀ (t : I) p, H (t, V.inCollar p) =
        V.inCollar (Manifold.halfLineMk (slideHeight M h t p), p.2) := by
  classical
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ y, h y < M := by
    obtain ⟨C, hC⟩ := (isCompact_range hc).bddAbove
    refine ⟨max C 0 + 1, by linarith [le_max_right C 0], fun y => ?_⟩
    linarith [hC (mem_range_self y), le_max_left C 0]
  have hc' : IsOpenEmbedding V.inCollar := V.isOpenEmbedding_inCollar
  have hfix : ∀ (t : ℝ) p, M ≤ Manifold.halfLineCoord p.1 →
      slideHeight M h t p = Manifold.halfLineCoord p.1 := fun t p hp => by
    rw [slideHeight, max_eq_left (sub_nonpos.2 ((one_le_div hM0).2 hp)), mul_zero, add_zero]
  let g : I × V.carrier → V.carrier := fun z =>
    if hz : ∃ p, V.inCollar p = z.2 then
      V.inCollar (Manifold.halfLineMk (slideHeight M h z.1 hz.choose), hz.choose.2)
    else z.2
  have hg : ∀ (t : I) p, g (t, V.inCollar p) =
      V.inCollar (Manifold.halfLineMk (slideHeight M h t p), p.2) := fun t p => by
    have hz : ∃ q, V.inCollar q = V.inCollar p := ⟨p, rfl⟩
    simp only [g, dif_pos hz]
    rw [V.injective_inCollar hz.choose_spec]
  have hid : ∀ (t : I) w, (∀ p, V.inCollar p = w → M ≤ Manifold.halfLineCoord p.1) →
      g (t, w) = w := fun t w hw => by
    by_cases hz : ∃ p, V.inCollar p = w
    · obtain ⟨p, rfl⟩ := hz
      rw [hg, hfix _ _ (hw p rfl), Manifold.halfLineMk_coord]
    · exact dif_neg hz
  set K : Set V.carrier := V.inCollar '' {p | Manifold.halfLineCoord p.1 ≤ M}
  have hK : IsClosed K := by
    have e : K = V.inCollar ''
        ((Manifold.halfLineMk '' Icc 0 M) ×ˢ (univ : Set Y₀.carrier)) := by
      refine congrArg (V.inCollar '' ·) (Set.ext fun p => ⟨fun hp => ⟨?_, mem_univ _⟩, ?_⟩)
      · exact ⟨_, ⟨Manifold.halfLineCoord_nonneg _, hp⟩, Manifold.halfLineMk_coord _⟩
      · rintro ⟨⟨s, hs, hsp⟩, -⟩
        show Manifold.halfLineCoord p.1 ≤ M
        rw [← hsp, Manifold.halfLineCoord_mk_of_nonneg hs.1]
        exact hs.2
    rw [e]
    exact (((isCompact_Icc.image Manifold.continuous_halfLineMk).prod isCompact_univ).image
      hc'.continuous).isClosed
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun ⟨t, w⟩ => by
    by_cases hw : ∃ p, V.inCollar p = w
    · obtain ⟨p, rfl⟩ := hw
      refine ((IsOpenEmbedding.id (X := I)).prodMap hc').continuousAt_iff (x := (t, p)) |>.1 ?_
      have e : g ∘ Prod.map id V.inCollar = fun z : I × (EuclideanHalfSpace 1 × Y₀.carrier) =>
          V.inCollar (Manifold.halfLineMk (slideHeight M h z.1 z.2), z.2.2) :=
        funext fun z => hg z.1 z.2
      rw [e]
      have hs := Manifold.continuous_halfLineCoord
      have hh : Continuous fun z : I × (EuclideanHalfSpace 1 × Y₀.carrier) =>
          slideHeight M h z.1 z.2 := by
        unfold slideHeight
        fun_prop
      exact (hc'.continuous.comp ((Manifold.continuous_halfLineMk.comp hh).prodMk
        (continuous_snd.comp continuous_snd))).continuousAt
    · have hwK : (t, w) ∈ ((Prod.snd : I × V.carrier → V.carrier) ⁻¹' Kᶜ) := by
        rintro ⟨p, -, hp⟩
        exact hw ⟨p, hp⟩
      refine continuousAt_snd.congr ?_
      filter_upwards [(hK.isOpen_compl.preimage continuous_snd).mem_nhds hwK] with z hz
      exact (hid z.1 z.2 fun p hp => le_of_not_ge fun hle => hz ⟨p, hle, hp⟩).symm
  refine ⟨M, ⟨g, hgc⟩, hM0, hM, fun t w w' e => ?_, fun w => ?_, hid, hg⟩
  · by_cases hw : ∃ p, V.inCollar p = w <;> by_cases hw' : ∃ p, V.inCollar p = w'
    · obtain ⟨p, rfl⟩ := hw
      obtain ⟨p', rfl⟩ := hw'
      change g (t, V.inCollar p) = g (t, V.inCollar p') at e
      rw [hg, hg] at e
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (V.injective_inCollar e)
      have e₃ := congrArg Manifold.halfLineCoord e₁
      have nn : ∀ q : EuclideanHalfSpace 1 × Y₀.carrier, 0 ≤ slideHeight M h t q := fun q =>
        add_nonneg (Manifold.halfLineCoord_nonneg _)
          (mul_nonneg (mul_nonneg t.2.1 (h0 _)) (le_max_left _ _))
      rw [Manifold.halfLineCoord_mk_of_nonneg (nn p),
        Manifold.halfLineCoord_mk_of_nonneg (nn p'), slideHeight, slideHeight,
        show p.2 = p'.2 from e₂] at e₃
      refine congrArg V.inCollar (Prod.ext ?_ e₂)
      rw [← Manifold.halfLineMk_coord p.1, ← Manifold.halfLineMk_coord p'.1]
      refine congrArg _ ?_
      rcases lt_trichotomy (Manifold.halfLineCoord p.1) (Manifold.halfLineCoord p'.1) with
        hlt | he | hlt
      · exact absurd e₃ (slideHeight_strictMono (h0 _) (hM _) t.2.1 t.2.2 hlt).ne
      · exact he
      · exact absurd e₃ (slideHeight_strictMono (h0 _) (hM _) t.2.1 t.2.2 hlt).ne'
    · obtain ⟨p, rfl⟩ := hw
      change g (t, V.inCollar p) = g (t, w') at e
      rw [hg, hid t w' fun q hq => absurd ⟨q, hq⟩ hw'] at e
      exact absurd ⟨_, e⟩ hw'
    · obtain ⟨p', rfl⟩ := hw'
      change g (t, w) = g (t, V.inCollar p') at e
      rw [hg, hid t w fun q hq => absurd ⟨q, hq⟩ hw] at e
      exact absurd ⟨_, e.symm⟩ hw
    · change g (t, w) = g (t, w') at e
      rwa [hid t w fun q hq => absurd ⟨q, hq⟩ hw,
        hid t w' fun q hq => absurd ⟨q, hq⟩ hw'] at e
  · by_cases hw : ∃ p, V.inCollar p = w
    · obtain ⟨p, rfl⟩ := hw
      show g (0, V.inCollar p) = _
      rw [hg, slideHeight, Set.Icc.coe_zero, zero_mul, zero_mul, add_zero,
        Manifold.halfLineMk_coord]
    · exact dif_neg hw

variable {V}

/-- A system under a height on the incoming end whose top faces are free faces of a system of
the bordism, with opposite signs. -/
structure IsUnderHeight {Z : Type} [TopologicalSpace Z] {BZ : Set Z} (A : TetraSystem Z BZ)
    (j : C(Z, Y₀.carrier × ℝ)) (h : Y₀.carrier → ℝ)
    (T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)) : Prop where
  isGlued : A.IsGlued
  injective : Injective j
  continuous : Continuous h
  nonneg : ∀ y, 0 ≤ h y
  range_eq : range j = {z | 0 ≤ z.2 ∧ z.2 ≤ h z.1}
  mem_ends : ∀ w, w ∈ BZ ↔ (j w).2 = 0 ∨ (j w).2 = h (j w).1
  /-- A free face is at the bottom or at the top. -/
  bottom_or_top : ∀ a, A.mate a = none → (∀ q, (j (faceMapping A a q)).2 = 0) ∨
    ∀ q, (j (faceMapping A a q)).2 = h (j (faceMapping A a q)).1
  /-- The height is positive over the open free faces. -/
  pos : ∀ a, A.mate a = none → ∀ q : stdSimplex ℝ (Fin 3), (∀ l, q l ≠ 0) →
    0 < h (j (faceMapping A a q)).1
  /-- The top faces are free faces of the bordism, with opposite signs. -/
  exists_eq : ∀ a, A.mate a = none → (∀ q, (j (faceMapping A a q)).2 =
      h (j (faceMapping A a q)).1) →
    ∃ b, T.mate b = none ∧ (∀ q, faceMapping T b q = V.inEnd (j (faceMapping A a q)).1) ∧
      A.outgoing a = !T.outgoing b
  /-- The top faces cover the end. -/
  cover : ∀ y, ∃ a q, A.mate a = none ∧ (∀ q', (j (faceMapping A a q')).2 =
      h (j (faceMapping A a q')).1) ∧ (j (faceMapping A a q)).1 = y

/-- **The system under the height joined to the system of the bordism.** -/
theorem IsUnderHeight.exists_attach {Z : Type} [TopologicalSpace Z] {BZ : Set Z}
    {A : TetraSystem Z BZ} {j : C(Z, Y₀.carrier × ℝ)} {h : Y₀.carrier → ℝ}
    {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} (hA : IsUnderHeight A j h T)
    (hT : T.IsGlued) (hor : T.IsOriented V.orientation)
    (hends : ∀ f ∈ freeFaces T, (∀ q, f q ∈ range V.inEnd) ∨ ∀ q, f q ∈ range V.outEnd) :
    ∃ U : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier), U.IsGlued ∧
      U.IsOriented V.orientation ∧
      (∀ a, A.mate a = none → (∀ q, (j (faceMapping A a q)).2 = 0) → ∃ b, U.mate b = none ∧
        (∀ q, faceMapping U b q = V.inEnd (j (faceMapping A a q)).1) ∧
          U.outgoing b = A.outgoing a) ∧
      freeFaces U = {f | ∃ a, A.mate a = none ∧ (∀ q, (j (faceMapping A a q)).2 = 0) ∧
          f = fun q => V.inEnd (j (faceMapping A a q)).1} ∪
        {f ∈ freeFaces T | ∀ q, f q ∈ range V.outEnd} := by
  classical
  obtain ⟨M, H, hM0, hM, hinj, hH0, hid, hH⟩ := exists_collarSlide V hA.continuous hA.nonneg
  let i₁ : C(Z, V.carrier) := ⟨fun w => V.inCollar (Manifold.halfLineMk (j w).2, (j w).1),
    V.isOpenEmbedding_inCollar.continuous.comp ((Manifold.continuous_halfLineMk.comp
      (continuous_snd.comp j.continuous)).prodMk (continuous_fst.comp j.continuous))⟩
  let i₂ : C(V.carrier, V.carrier) := ⟨fun w => H (1, w), by fun_prop⟩
  have hnn : ∀ w, 0 ≤ (j w).2 ∧ (j w).2 ≤ h (j w).1 := fun w =>
    hA.range_eq.subset (mem_range_self w)
  have hi₁ : Injective i₁ := fun w w' e => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (V.injective_inCollar e)
    have e₃ := congrArg Manifold.halfLineCoord e₁
    rw [Manifold.halfLineCoord_mk_of_nonneg (hnn w).1,
      Manifold.halfLineCoord_mk_of_nonneg (hnn w').1] at e₃
    exact hA.injective (Prod.ext e₂ e₃)
  have hsl : ∀ p, h p.2 ≤ slideHeight M h ((1 : I) : ℝ) p ∧
      (slideHeight M h ((1 : I) : ℝ) p = h p.2 → Manifold.halfLineCoord p.1 = 0) := fun p => by
    have key : h p.2 = (0 : ℝ) + 1 * h p.2 * max 0 (1 - 0 / M) := by simp
    have e : slideHeight M h ((1 : I) : ℝ) p = Manifold.halfLineCoord p.1 +
        1 * h p.2 * max 0 (1 - Manifold.halfLineCoord p.1 / M) := rfl
    rcases (Manifold.halfLineCoord_nonneg p.1).eq_or_lt with he | hlt
    · exact ⟨(key.trans (by rw [e, ← he])).le, fun _ => he.symm⟩
    · have := slideHeight_strictMono (hA.nonneg p.2) (hM _) zero_le_one le_rfl hlt
      rw [← key, ← e] at this
      exact ⟨this.le, fun e' => absurd e' this.ne'⟩
  -- a point in both parts
  have hboth : ∀ w z, i₁ w = i₂ z → (j w).2 = h (j w).1 ∧ z = V.inEnd (j w).1 := by
    intro w z e
    by_cases hz : ∃ p, V.inCollar p = z
    · obtain ⟨p, rfl⟩ := hz
      change V.inCollar _ = H (1, V.inCollar p) at e
      rw [hH] at e
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (V.injective_inCollar e)
      change (j w).1 = p.2 at e₂
      obtain ⟨hle, heq⟩ := hsl p
      have e₃ := congrArg Manifold.halfLineCoord e₁
      rw [Manifold.halfLineCoord_mk_of_nonneg (hnn w).1,
        Manifold.halfLineCoord_mk_of_nonneg ((hA.nonneg _).trans hle)] at e₃
      have hs : (j w).2 = h (j w).1 := le_antisymm (hnn w).2 (by rw [e₃, e₂]; exact hle)
      refine ⟨hs, congrArg V.inCollar (Prod.ext ?_ e₂.symm)⟩
      rw [← Manifold.halfLineMk_coord p.1, heq (by rw [← e₃, hs, e₂])]
    · change V.inCollar _ = H (1, z) at e
      rw [hid 1 z fun q hq => absurd ⟨q, hq⟩ hz] at e
      exact absurd ⟨_, e⟩ hz
  have hglue : ∀ w, (j w).2 = h (j w).1 → i₁ w = i₂ (V.inEnd (j w).1) := fun w e => by
    show _ = H (1, V.inCollar _)
    rw [hH]
    refine congrArg V.inCollar (Prod.ext (congrArg Manifold.halfLineMk ?_) rfl)
    simp [slideHeight, Manifold.halfLineCoord_mk_of_nonneg le_rfl, e]
  -- the free faces
  have hopen : ∀ q : stdSimplex ℝ (Fin 3), ∀ j₀ : Fin 4, (∀ l, q l ≠ 0) →
      (Finset.univ.filter fun i => stdSimplex.map j₀.succAbove q i = 0).card ≤ 1 :=
    fun q j₀ hq => Finset.card_le_one.2 fun i hi i' hi' => by
      have key : ∀ i, stdSimplex.map j₀.succAbove q i = 0 → i = j₀ := fun i hi => by
        by_contra hne
        obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hne
        exact hq l ((stdSimplex.map_succAbove_apply _ q l).symm.trans hi)
      exact (key i (Finset.mem_filter.1 hi).2).trans (key i' (Finset.mem_filter.1 hi').2).symm
  have hmid : ∀ l, (stdSimplex.barycenter : stdSimplex ℝ (Fin 3)) l ≠ 0 :=
    FieldTheoryResults.DeltaSurface.barycenter_ne_zero
  have hnot : ∀ a, A.mate a = none → (∀ q, (j (faceMapping A a q)).2 = 0) →
      ¬∀ q, (j (faceMapping A a q)).2 = h (j (faceMapping A a q)).1 := fun a ha hb ht =>
    (hA.pos a ha _ hmid).ne ((hb stdSimplex.barycenter).symm.trans (ht stdSimplex.barycenter))
  have hmatch : ∀ a b, IsMatched A T i₁ i₂ a b →
      (∀ q, (j (faceMapping A a q)).2 = h (j (faceMapping A a q)).1) ∧
        ∀ q, faceMapping T b q = V.inEnd (j (faceMapping A a q)).1 := fun a b hab =>
    ⟨fun q => (hboth _ _ (hab.2.2 q)).1, fun q => (hboth _ _ (hab.2.2 q)).2⟩
  have hmatched : ∀ a, A.mate a = none →
      (∀ q, (j (faceMapping A a q)).2 = h (j (faceMapping A a q)).1) →
      ∃ b, IsMatched A T i₁ i₂ a b ∧ A.outgoing a = !T.outgoing b := fun a ha ht => by
    obtain ⟨b, hb, he, ho⟩ := hA.exists_eq a ha ht
    exact ⟨b, ⟨ha, hb, fun q => by rw [he]; exact hglue _ (ht q)⟩, ho⟩
  -- an incoming face of the bordism is matched
  have hin : ∀ b, T.mate b = none → ∀ q : stdSimplex ℝ (Fin 3), (∀ l, q l ≠ 0) →
      ∀ y, faceMapping T b q = V.inEnd y → ∃ a, IsMatched A T i₁ i₂ a b ∧ 0 < h y := by
    intro b hb q hq y hy
    obtain ⟨a, q', ha, ht, hay⟩ := hA.cover y
    obtain ⟨b', hab, -⟩ := hmatched a ha ht
    have e : T.cell b.1 (stdSimplex.map b.2.succAbove q) =
        T.cell b'.1 (stdSimplex.map b'.2.succAbove q') :=
      hy.trans (by rw [← hay]; exact ((hmatch a b' hab).2 q').symm)
    rcases T.cell_injective _ _ _ _ (hopen q _ hq) e with ⟨e₁, e₂⟩ | ⟨l, l', hm, hl, -, -⟩
    · have e₃ : b'.2 = b.2 := by
        by_contra hne
        obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hne
        have := stdSimplex.map_succAbove_apply_self b'.2 q'
        rw [← e₂, ← hl, stdSimplex.map_succAbove_apply] at this
        exact hq l this
      obtain rfl : b = b' := Prod.ext e₁ e₃.symm
      have hqq : q' = q := stdSimplex.ext (funext fun l =>
        (stdSimplex.map_succAbove_apply b.2 q' l).symm.trans
          ((congrArg (fun z : stdSimplex ℝ (Fin 4) => z (b.2.succAbove l)) e₂.symm).trans
            (stdSimplex.map_succAbove_apply b.2 q l)))
      subst hqq
      exact ⟨a, hab, hay ▸ hA.pos a ha q' hq⟩
    · obtain rfl : l = b.2 := by
        by_contra hne
        obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hne
        exact hq r ((stdSimplex.map_succAbove_apply _ q r).symm.trans hl)
      rw [hb] at hm
      cases hm
  have hseam : IsSeam A T i₁ i₂ := by
    refine isSeam_of_isGlued hi₁ (hinj 1) (fun w => ?_) (fun a b hab => ?_)
      (fun w z e => ?_) hA.isGlued hT
    · by_cases hw : ∀ p, V.inCollar p = w → M ≤ Manifold.halfLineCoord p.1
      · exact .inr ⟨w, hid 1 w hw⟩
      push Not at hw
      obtain ⟨p, rfl, hp⟩ := hw
      rcases le_total (Manifold.halfLineCoord p.1) (h p.2) with hle | hle
      · obtain ⟨z, hz⟩ : (p.2, Manifold.halfLineCoord p.1) ∈ range j :=
          hA.range_eq.symm ▸ ⟨Manifold.halfLineCoord_nonneg _, hle⟩
        exact .inl ⟨z, congrArg V.inCollar (Prod.ext ((congrArg (fun z => Manifold.halfLineMk z.2)
          hz).trans (Manifold.halfLineMk_coord _)) (congrArg Prod.fst hz :))⟩
      · set s := (Manifold.halfLineCoord p.1 - h p.2) / (1 - h p.2 / M) with hs
        have hden : 0 < 1 - h p.2 / M := sub_pos.2 ((div_lt_one hM0).2 (hM _))
        have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.2 hle) hden.le
        have hsM : s < M := by
          rw [hs, div_lt_iff₀ hden, mul_sub, mul_one, mul_div_cancel₀ _ hM0.ne']
          linarith
        refine .inr ⟨V.inCollar (Manifold.halfLineMk s, p.2), ?_⟩
        show H (1, _) = _
        rw [hH]
        refine congrArg V.inCollar (Prod.ext ?_ rfl)
        conv_rhs => rw [← Manifold.halfLineMk_coord p.1]
        refine congrArg Manifold.halfLineMk ?_
        show Manifold.halfLineCoord (Manifold.halfLineMk s) + ((1 : I) : ℝ) * h p.2 *
          max 0 (1 - Manifold.halfLineCoord (Manifold.halfLineMk s) / M) = _
        rw [Manifold.halfLineCoord_mk_of_nonneg hs0, Set.Icc.coe_one, one_mul,
          max_eq_right (sub_nonneg.2 ((div_le_one hM0).2 hsM.le))]
        have e : s * (1 - h p.2 / M) = Manifold.halfLineCoord p.1 - h p.2 :=
          div_mul_cancel₀ _ hden.ne'
        linear_combination e
    · obtain ⟨b', hab', ho⟩ := hmatched a hab.1 (hmatch a b hab).1
      obtain rfl : b = b' := eq_of_faceMapping_eq hab.2.1
        (((hmatch a b hab).2 _).trans ((hmatch a b' hab').2 _).symm)
      exact ho
    · obtain ⟨hs, -⟩ := hboth w z e
      obtain ⟨a, q, ha, ht, hy⟩ := hA.cover (j w).1
      obtain ⟨b, hab, -⟩ := hmatched a ha ht
      exact ⟨a, b, q, hab, hA.injective (Prod.ext hy (by rw [ht q, hy, hs]))⟩
  have hbd : ∀ w, w ∈ (𝓡∂ (2 + 1)).boundary V.carrier ↔
      w ∈ range V.inEnd ∨ w ∈ range V.outEnd := fun w => by
    rw [← V.range_sumElim_ends, Set.Sum.elim_range, mem_union]
  have hdisj : ∀ p w, V.inCollar p = w → w ∉ range V.outEnd := by
    rintro p w rfl ⟨y, hy⟩
    exact disjoint_left.1 V.disjoint_range (mem_range_self p) ⟨_, hy⟩
  have hout : ∀ w ∈ range V.outEnd, i₂ w = w := fun w hw =>
    hid 1 w fun p hp => absurd hw (hdisj p w hp)
  have houtb : ∀ b, T.mate b = none → (∀ q, faceMapping T b q ∈ range V.outEnd) →
      ∀ a, ¬IsMatched A T i₁ i₂ a b := fun b _ ho a hab =>
    hdisj _ _ ((hmatch a b hab).2 stdSimplex.barycenter).symm (ho _)
  have hB₁ : ∀ t y, (Finset.univ.filter fun i => y i = 0).card ≤ 1 →
      (i₁ (A.cell t y) ∈ (𝓡∂ (2 + 1)).boundary V.carrier ↔
        ∃ l, y l = 0 ∧ A.mate (t, l) = none ∧ ∀ b, ¬IsMatched A T i₁ i₂ (t, l) b) := by
    intro t y hy
    have hzero : i₁ (A.cell t y) ∈ (𝓡∂ (2 + 1)).boundary V.carrier ↔ (j (A.cell t y)).2 = 0 := by
      rw [hbd]
      refine ⟨?_, fun e => .inl ⟨(j (A.cell t y)).1, ?_⟩⟩
      · rintro (⟨z, hz⟩ | hz)
        · have := congrArg (fun p : EuclideanHalfSpace 1 × Y₀.carrier =>
            Manifold.halfLineCoord p.1) (V.injective_inCollar hz)
          simpa [Manifold.halfLineCoord_mk_of_nonneg (hnn (A.cell t y)).1,
            Manifold.halfLineCoord_mk_of_nonneg le_rfl] using this.symm
        · exact absurd hz (hdisj _ _ rfl)
      · show V.inCollar _ = V.inCollar _
        rw [e]
    rw [hzero]
    constructor
    · intro e
      obtain ⟨l, hl, hn⟩ := (A.mem_boundary t y hy).1 ((hA.mem_ends _).2 (.inl e))
      obtain ⟨q, rfl⟩ := stdSimplex.exists_map_succAbove_eq l y hl
      refine ⟨l, hl, hn, fun b hab => ?_⟩
      have := hA.pos _ hn q (FieldTheoryResults.DeltaSurface.ne_zero_of_open_face hy)
      exact this.ne (e.symm.trans ((hmatch _ b hab).1 q))
    · rintro ⟨l, hl, hn, hno⟩
      obtain ⟨q, rfl⟩ := stdSimplex.exists_map_succAbove_eq l y hl
      rcases hA.bottom_or_top _ hn with hb | ht
      · exact hb q
      · obtain ⟨b, hab, -⟩ := hmatched _ hn ht
        exact absurd hab (hno b)
  have hB₂ : ∀ t y, (Finset.univ.filter fun i => y i = 0).card ≤ 1 →
      (i₂ (T.cell t y) ∈ (𝓡∂ (2 + 1)).boundary V.carrier ↔
        ∃ l, y l = 0 ∧ T.mate (t, l) = none ∧ ∀ a, ¬IsMatched A T i₁ i₂ a (t, l)) := by
    intro t y hy
    constructor
    · intro e
      have hz : T.cell t y ∈ (𝓡∂ (2 + 1)).boundary V.carrier := by
        rcases (hbd _).1 e with ⟨z, hz⟩ | hz
        · by_cases hp : ∃ p, V.inCollar p = T.cell t y
          · obtain ⟨p, hp⟩ := hp
            change V.inCollar _ = H (1, T.cell t y) at hz
            rw [← hp, hH] at hz
            obtain ⟨e₁, -⟩ := Prod.ext_iff.1 (V.injective_inCollar hz)
            have e₃ := congrArg Manifold.halfLineCoord e₁
            have hle := (hA.nonneg p.2).trans (hsl p).1
            rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl,
              Manifold.halfLineCoord_mk_of_nonneg hle] at e₃
            have hp0 : Manifold.halfLineCoord p.1 = 0 :=
              (hsl p).2 (le_antisymm (e₃ ▸ hA.nonneg p.2) (hsl p).1)
            refine (hbd _).2 (.inl ⟨p.2, Eq.trans ?_ hp⟩)
            show V.inCollar (Manifold.halfLineMk 0, p.2) = _
            rw [← hp0, Manifold.halfLineMk_coord]
          · change _ = H (1, T.cell t y) at hz
            rw [hid 1 _ fun q hq => absurd ⟨q, hq⟩ hp] at hz
            exact absurd ⟨_, hz⟩ hp
        · obtain ⟨z, hz'⟩ := hz
          refine (hbd _).2 (.inr ⟨z, hinj 1 ?_⟩)
          exact (hout _ (mem_range_self z)).trans hz'
      obtain ⟨l, hl, hn⟩ := (T.mem_boundary t y hy).1 hz
      obtain ⟨q, rfl⟩ := stdSimplex.exists_map_succAbove_eq l y hl
      have hq := FieldTheoryResults.DeltaSurface.ne_zero_of_open_face hy
      refine ⟨l, hl, hn, ?_⟩
      rcases hends _ ⟨(t, l), hn, rfl⟩ with hi | ho
      · exfalso
        obtain ⟨y', hy'⟩ := hi q
        obtain ⟨a, -, hpos⟩ := hin (t, l) hn q hq y' hy'.symm
        have hy'' : T.cell t (stdSimplex.map l.succAbove q) = V.inEnd y' := hy'.symm
        rw [hy''] at e
        rcases (hbd _).1 e with ⟨z, hz'⟩ | hz'
        · change V.inCollar _ = H (1, V.inCollar _) at hz'
          rw [hH] at hz'
          have e₃ := congrArg (fun p : EuclideanHalfSpace 1 × Y₀.carrier =>
            Manifold.halfLineCoord p.1) (V.injective_inCollar hz')
          simp [slideHeight, Manifold.halfLineCoord_mk_of_nonneg le_rfl] at e₃
          linarith [hA.nonneg y']
        · change H (1, V.inCollar _) ∈ _ at hz'
          rw [hH] at hz'
          exact hdisj _ _ rfl hz'
      · exact houtb _ hn ho
    · rintro ⟨l, hl, hn, hno⟩
      obtain ⟨q, rfl⟩ := stdSimplex.exists_map_succAbove_eq l y hl
      have hq := FieldTheoryResults.DeltaSurface.ne_zero_of_open_face hy
      rcases hends _ ⟨(t, l), hn, rfl⟩ with hi | ho
      · obtain ⟨y', hy'⟩ := hi q
        obtain ⟨a, ha, -⟩ := hin (t, l) hn q hq y' hy'.symm
        exact absurd ha (hno a)
      · have e : i₂ (faceMapping T (t, l) q) = faceMapping T (t, l) q := hout _ (ho q)
        show i₂ (faceMapping T (t, l) q) ∈ _
        rw [e]
        exact (hbd _).2 (.inr (ho q))
  obtain ⟨U, e, hP₁, hP₂, hU, -, -, -, hfree⟩ := hseam.exists_join _ hB₁ hB₂
  have hbottom : ∀ a, (∀ q, (j (faceMapping A a q)).2 = 0) →
      ∀ q, i₁ (faceMapping A a q) = V.inEnd (j (faceMapping A a q)).1 := fun a hb q => by
    show V.inCollar _ = V.inCollar _
    rw [hb q]
  have hset : freeFaces U = {f | ∃ a, A.mate a = none ∧ (∀ q, (j (faceMapping A a q)).2 = 0) ∧
      f = fun q => V.inEnd (j (faceMapping A a q)).1} ∪
      {f ∈ freeFaces T | ∀ q, f q ∈ range V.outEnd} := by
    rw [hfree]
    refine congrArg₂ (· ∪ ·) (Set.ext fun f => ⟨?_, ?_⟩) (Set.ext fun f => ⟨?_, ?_⟩)
    · rintro ⟨a, ha, hno, rfl⟩
      rcases hA.bottom_or_top a ha with hb | ht
      · exact ⟨a, ha, hb, funext (hbottom a hb)⟩
      · obtain ⟨b, hab, -⟩ := hmatched a ha ht
        exact absurd hab (hno b)
    · rintro ⟨a, ha, hb, rfl⟩
      exact ⟨a, ha, fun b hab => hnot a ha hb (hmatch a b hab).1,
        (funext (hbottom a hb)).symm⟩
    · rintro ⟨b, hb, hno, rfl⟩
      rcases hends _ ⟨b, hb, rfl⟩ with hi | ho
      · obtain ⟨y, hy⟩ := hi stdSimplex.barycenter
        obtain ⟨a, ha, -⟩ := hin b hb _ hmid y hy.symm
        exact absurd ha (hno a)
      · have e : i₂ ∘ faceMapping T b = faceMapping T b := funext fun q => hout _ (ho q)
        rw [e]
        exact ⟨⟨b, hb, rfl⟩, ho⟩
    · rintro ⟨⟨b, hb, rfl⟩, ho⟩
      exact ⟨b, hb, houtb b hb ho, funext fun q => (hout _ (ho q)).symm⟩
  refine ⟨U, hU, ?_, fun a ha hb => ?_, hset⟩
  · -- one point in each piece of the interior
    have hchain : U.chain = singularChainPush 3 i₁ A.chain + singularChainPush 3 i₂ T.chain := by
      simp only [TetraSystem.chain, map_sum, singularChainPush_single_ofMap]
      rw [← e.sum_comp, Fintype.sum_sum_type]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun t _ => ?_)
        (Finset.sum_congr rfl fun t _ => ?_)
      · have hp := hP₁.positive_eq t
        have hc : U.cell (e (.inl t)) = i₁.comp (A.cell t) :=
          ContinuousMap.ext fun y => hP₁.cell_eq t y
        simp only [comp_apply] at hp
        rw [hp, hc]
      · have hp := hP₂.positive_eq t
        have hc : U.cell (e (.inr t)) = i₂.comp (T.cell t) :=
          ContinuousMap.ext fun y => hP₂.cell_eq t y
        simp only [comp_apply] at hp
        rw [hp, hc]
    have hTbd := (Manifold.isFundamentalCycle_iff.1 hor).2.1
    have hUbd := U.boundary_chain_mem ((𝓡∂ (2 + 1)).isClosed_boundary (by simp : (∞ : ℕ∞ω) ≠ 0))
    refine Manifold.isFundamentalCycle_iff.2 ⟨finrank_euclideanSpace_fin, hUbd, fun x hx => ?_⟩
    have hfar : ∀ x₀, (𝓡∂ (2 + 1)).IsInteriorPoint x₀ →
        (∀ p, V.inCollar p = x₀ → M ≤ Manifold.halfLineCoord p.1) →
        Manifold.IsLocalCycleAt V.orientation U.chain x₀ := by
      intro x₀ hx₀ hfix
      refine ((Manifold.isFundamentalCycle_iff.1 hor).2.2 x₀ hx₀).of_homologousRel ?_
      have key := singularChainBoundary_prismOperator_succ H 2 T.chain
      rw [show homotopySlice H 0 = ContinuousMap.id V.carrier from ContinuousMap.ext hH0,
        show homotopySlice H 1 = i₂ from rfl,
        show singularChainPush 3 (ContinuousMap.id V.carrier) T.chain = T.chain by
          simp [TetraSystem.chain, map_sum, singularChainPush_single_ofMap]] at key
      have hP : prismOperator H 2 (singularChainBoundary V.carrier 3 T.chain) ∈
          singularChainsIn V.carrier {x₀}ᶜ 3 := by
        refine prismOperator_mem_singularChainsIn (S := ({x₀}ᶜ : Set V.carrier))
          (T := ({x₀}ᶜ : Set V.carrier)) _ _
          (fun w hw t hwt => ?_) (singularChainsIn_mono (fun w hw hwx => ?_) 2 hTbd)
        · exact hw (hinj t ((show H (t, w) = x₀ from hwt).trans (hid t x₀ hfix).symm))
        · rw [show w = x₀ from hwx] at hw
          rw [← (𝓡∂ (2 + 1)).compl_interior] at hw
          exact hw hx₀
      refine ⟨prismOperator H 3 T.chain,
        singularChainPush 3 i₁ A.chain + prismOperator H 2 (singularChainBoundary V.carrier 3
          T.chain), Submodule.add_mem _
        (singularChainPush_mem_singularChainsIn_of_forall (T := ({x₀}ᶜ : Set V.carrier)) 3 i₁
          (fun w hw => ?_) _) hP, ?_⟩
      · change V.inCollar _ = x₀ at hw
        have := hfix _ hw
        rw [Manifold.halfLineCoord_mk_of_nonneg (hnn w).1] at this
        linarith [(hnn w).2, hM (j w).1]
      · rw [hchain]
        refine key.trans ?_
        abel
    by_cases hp : ∃ p, V.inCollar p = x
    swap
    · exact hfar x hx fun q hq => absurd ⟨q, hq⟩ hp
    obtain ⟨⟨s, y⟩, rfl⟩ := hp
    have : LocallyConnectedSpace Y₀.carrier :=
      ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
    set Ω : Set V.carrier := V.inCollar ''
      {p | 0 < Manifold.halfLineCoord p.1 ∧ p.2 ∈ connectedComponent y}
    have hΩi : ∀ z ∈ Ω, (𝓡∂ (2 + 1)).IsInteriorPoint z := by
      rintro _ ⟨p, hp, rfl⟩
      by_contra hni
      have hb : V.inCollar p ∈ (𝓡∂ (2 + 1)).boundary V.carrier := by
        rwa [← (𝓡∂ (2 + 1)).compl_interior]
      rcases (hbd _).1 hb with ⟨z, hz⟩ | hz
      · have := congrArg (fun p : EuclideanHalfSpace 1 × Y₀.carrier =>
          Manifold.halfLineCoord p.1) (V.injective_inCollar hz)
        simp [Manifold.halfLineCoord_mk_of_nonneg le_rfl] at this
        linarith [hp.1]
      · exact hdisj p _ rfl hz
    have hΩo : IsOpen Ω := V.isOpenEmbedding_inCollar.isOpenMap _
      ((isOpen_lt continuous_const (Manifold.continuous_halfLineCoord.comp continuous_fst)).inter
        (isOpen_connectedComponent.preimage continuous_snd))
    have hΩc : IsPreconnected Ω := by
      have e : Ω = (fun z : ℝ × Y₀.carrier => V.inCollar (Manifold.halfLineMk z.1, z.2)) ''
          (Ioi 0 ×ˢ connectedComponent y) := by
        refine Set.ext fun z => ⟨?_, ?_⟩
        · rintro ⟨p, hp, rfl⟩
          exact ⟨(Manifold.halfLineCoord p.1, p.2), ⟨hp.1, hp.2⟩,
            congrArg V.inCollar (Prod.ext (Manifold.halfLineMk_coord _) rfl)⟩
        · rintro ⟨z, hz, rfl⟩
          exact ⟨_, ⟨by rw [Manifold.halfLineCoord_mk_of_nonneg hz.1.le]; exact hz.1, hz.2⟩, rfl⟩
      rw [e]
      exact (isPreconnected_Ioi.prod isPreconnected_connectedComponent).image _
        (V.isOpenEmbedding_inCollar.continuous.comp ((Manifold.continuous_halfLineMk.comp
          continuous_fst).prodMk continuous_snd)).continuousOn
    have hxΩ : V.inCollar (s, y) ∈ Ω := by
      refine ⟨(s, y), ⟨(Manifold.halfLineCoord_nonneg s).lt_of_ne fun e => ?_,
        mem_connectedComponent⟩, rfl⟩
      have hb : V.inCollar (s, y) ∈ (𝓡∂ (2 + 1)).boundary V.carrier :=
        (hbd _).2 (.inl ⟨y, by rw [← Manifold.halfLineMk_coord s, ← e]; rfl⟩)
      rw [← (𝓡∂ (2 + 1)).compl_interior] at hb
      exact hb hx
    have h₁ : V.inCollar (Manifold.halfLineMk (M + 1), y) ∈ Ω :=
      ⟨_, ⟨by rw [Manifold.halfLineCoord_mk_of_nonneg (by linarith)]; linarith,
        mem_connectedComponent⟩, rfl⟩
    refine Manifold.IsLocalCycleAt.of_isPreconnected finrank_euclideanSpace_fin hΩo hΩc hΩi
      (singularChainsIn_mono (fun w hw hwΩ => ?_) 2 hUbd) h₁ hxΩ
      (hfar _ (hΩi _ h₁) fun q hq => ?_)
    · rw [← (𝓡∂ (2 + 1)).compl_interior] at hw
      exact hw (hΩi w hwΩ)
    · rw [V.injective_inCollar hq, Manifold.halfLineCoord_mk_of_nonneg (by linarith)]
      linarith
  · obtain ⟨b, hb', hbe⟩ : (fun q => V.inEnd (j (faceMapping A a q)).1) ∈ freeFaces U :=
      hset ▸ .inl ⟨a, ha, hb, rfl⟩
    have hfa : ∀ q, faceMapping U (e (.inl a.1), a.2) q = i₁ (faceMapping A a q) :=
      fun q => hP₁.cell_eq a.1 _
    obtain rfl : b = (e (.inl a.1), a.2) := eq_of_faceMapping_eq hb'
      ((congrFun hbe _).trans ((hfa _).trans (hbottom a hb _)).symm)
    refine ⟨_, hb', fun q => congrFun hbe q, ?_⟩
    have hp := hP₁.positive_eq a.1
    simp only [comp_apply] at hp
    show (U.positive (e (.inl a.1)) == DualModel.isUpper a.2) = _
    rw [hp]
    rfl

end FieldTheoryResults.RimSystem

end
