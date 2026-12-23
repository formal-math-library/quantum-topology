/-
The lift between the doubles of two sheets cut along the same circle.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.Regluing
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CutIso
import Canon.Lemmas.DefectTQFT.FRS.FoldedData

/-!
# Doubles of sheets cut along a circle

Two sheets cut along the same circle with the same fields are isomorphic, and the lift to their
doubles carries the caps to the caps, commutes with the gluing maps and, if gluing cobordisms
exist, carries the rays at the marked points.

## Main results

* `DefectTQFT.FRS.CircleCut.exists_lift`: the lift.
-/

open CategoryTheory Set DGGPR
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {f : ℝ × ℝ × ℝ → X.carrier} {ε : ℝ} {i j i' j' : C} {φ : bulkFields k A i j}
  {φ' : bulkFields k A i' j'}

namespace CircleCut

variable {Y Y' : CircleCut X f ε i j i' j' φ φ'} {θ : 𝟭 C ≅ 𝟭 C} {e : i ≅ i'ᘁ} {e' : j ≅ j'ᘁ}
  {D : Double X} {Yd : Double Y.sheet} {Yd' : Double Y'.sheet} {P : ArcPairs Yd.surface}
  {P' : ArcPairs Yd'.surface} {glue : Yd.surface.surface.carrier → D.surface.surface.carrier}
  {glue' : Yd'.surface.surface.carrier → D.surface.surface.carrier}

/-- **The lift between two cuts along a circle.** -/
theorem exists_lift (hf : IsCircleCollar X f ε) (hH : Y.IsFoldedData θ e e' D Yd P glue)
    (hH' : Y'.IsFoldedData θ e e' D Yd' P' glue') {N : DecoratedCobordism Yd.surface D.surface}
    {N' : DecoratedCobordism Yd'.surface D.surface} (hN : IsFoldedCobordism P glue N)
    (hN' : IsFoldedCobordism P' glue' N') :
    ∃ (g₀ : WorldSheet.Iso Y.sheet Y'.sheet)
      (g : Yd.surface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Yd'.surface.surface.carrier)
      (hn : P.num = P'.num), Yd.IsLift Yd' g₀ g ∧
      (∀ l b, ∀ p ∈ hemisphere b, g (P.cap l b p) = P'.cap (Fin.cast hn l) b p) ∧
      (∀ l, Arrow.mk (P'.coupon (Fin.cast hn l)) = Arrow.mk (P.coupon l)) ∧
      EqOn (glue' ∘ g) glue P.openCapsᶜ ∧
      MappingCylinder.SameRays (MarkedPoint.map g '' Yd.surface.marks) Yd'.surface.marks := by
  obtain ⟨g₀, hrest₀, hcap₀⟩ := CircleCut.exists_iso hf Y Y'
  obtain ⟨g, hg, -⟩ := Double.existsUnique_isLift Yd Yd' g₀
  obtain ⟨r, hr, hsqrt, happ, -⟩ := hg.exists_incl_apply
  obtain ⟨h2, hc, hq0, hq1, hgc, hgl⟩ := hH
  obtain ⟨h2', hc', hq0', hq1', hgc', hgl'⟩ := hH'
  have hε := hf.width.1
  have hhs : ∀ b, hemisphere b ⊆ sphereCap ε b := fun b p hp =>
    ⟨hp.1, lt_of_lt_of_le (neg_neg_of_pos hε) hp.2⟩
  have hflip : ∀ b, ∀ p ∈ hemisphere b, ((p.1, -p.2.1, p.2.2) : ℝ × ℝ × ℝ) ∈ hemisphere b := by
    intro b p hp
    have h1 : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1 := hp.1
    exact ⟨show p.1 ^ 2 + (-p.2.1) ^ 2 + p.2.2 ^ 2 = 1 by rwa [neg_sq], hp.2⟩
  have hn : P.num = P'.num := h2.trans h2'.symm
  -- caps go to caps
  have hcap : ∀ l b, ∀ p ∈ hemisphere b, g (P.cap l b p) = P'.cap (Fin.cast hn l) b p := by
    intro l b p hp
    obtain ⟨l, rfl⟩ : ∃ l' : Fin 2, Fin.cast h2.symm l' = l := ⟨Fin.cast h2 l, by simp⟩
    obtain ⟨e₀, e₁⟩ := hc b p hp
    obtain ⟨e₀', e₁'⟩ := hc' b p hp
    refine Yd'.injective_incl ?_
    rw [show Fin.cast hn (Fin.cast h2.symm l) = Fin.cast h2'.symm l from Fin.ext rfl, happ]
    obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
    · rw [e₀, e₀', ← hcap₀ b p (hhs b hp), hsqrt]
    · rw [e₁, e₁', ← hcap₀ b _ (hhs b (hflip b p hp)), hsqrt]
      exact Prod.ext rfl (mul_neg _ _)
  have hcoupon : ∀ l, Arrow.mk (P'.coupon (Fin.cast hn l)) = Arrow.mk (P.coupon l) := by
    intro l
    obtain ⟨l, rfl⟩ : ∃ l' : Fin 2, Fin.cast h2.symm l' = l := ⟨Fin.cast h2 l, by simp⟩
    rw [show Fin.cast hn (Fin.cast h2.symm l) = Fin.cast h2'.symm l from Fin.ext rfl]
    obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
    exacts [hq0'.trans hq0.symm, hq1'.trans hq1.symm]
  -- the points over the rest are off the caps
  have hoff : ∀ {s} {x}, x ∉ f '' equator → (Yd.incl s).1 = Y.rest x → s ∉ P.closedCaps := by
    intro s x hx hsx hmem
    obtain ⟨l, b, p, hp, rfl⟩ : ∃ l b p, p ∈ hemisphere b ∧ P.cap l b p = s := by
      simpa [ArcPairs.closedCaps] using hmem
    obtain ⟨l, rfl⟩ : ∃ l' : Fin 2, Fin.cast h2.symm l' = l := ⟨Fin.cast h2 l, by simp⟩
    obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
    · rw [(hc b p hp).1] at hsx
      exact absurd ((Y.overlap x hx b p (hhs b hp)).1 hsx.symm).1 (not_lt.2 hp.2)
    · rw [(hc b p hp).2] at hsx
      exact absurd ((Y.overlap x hx b _ (hhs b (hflip b p hp))).1 hsx.symm).1 (not_lt.2 hp.2)
  have hoff' : ∀ {s} {x}, x ∉ f '' equator → (Yd.incl s).1 = Y.rest x → s ∈ P.openCapsᶜ :=
    fun hx hsx h => hoff hx hsx (P.openCaps_subset_closedCaps h)
  -- near the circle the caps are the rest
  have hband : ∀ {b : Bool} {p : ℝ × ℝ × ℝ}, p ∈ sphereCap ε b → side b * p.2.2 < 0 →
      ∃ x ∉ f '' equator, Y.cap b p = Y.rest x := by
    intro b p hp hneg
    have hann : p ∈ equatorialAnnulus ε := ⟨hp.1, by
      have h1 := hp.2
      cases b <;> simp [side, abs_lt] at h1 hneg ⊢ <;> constructor <;> linarith⟩
    have hx : f p ∉ f '' equator := by
      rintro ⟨q, hq, e⟩
      obtain rfl := hf.injOn ⟨hq.1, by rw [hq.2, abs_zero]; exact hε⟩ hann e
      rw [hq.2, mul_zero] at hneg
      exact lt_irrefl _ hneg
    exact ⟨f p, hx, ((Y.overlap _ hx b p hp).2 ⟨hneg, rfl⟩).symm⟩
  let R : Set Yd.surface.surface.carrier := {s | ∃ x ∉ f '' equator, (Yd.incl s).1 = Y.rest x}
  have hclosure : P.openCapsᶜ ⊆ closure R := by
    intro s hs
    rcases Y.cover (Yd.incl s).1 with ⟨x, hx, hsx⟩ | ⟨b, p, hp, hsp⟩
    · exact subset_closure ⟨x, hx, hsx.symm⟩
    by_cases hneg : side b * p.2.2 < 0
    · obtain ⟨x, hx, e⟩ := hband hp hneg
      exact subset_closure ⟨x, hx, hsp.symm.trans e⟩
    have hph : p ∈ hemisphere b := ⟨hp.1, not_lt.1 hneg⟩
    obtain ⟨σ, hσ, hsσ⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧
        Yd.incl s = (Y.cap b p, σ * Real.sqrt (Yd.height (Y.cap b p))) := by
      rcases Yd.snd_eq_or s with h | h
      · exact ⟨1, one_pow 2, Prod.ext hsp.symm (by rw [h, ← hsp, one_mul])⟩
      · exact ⟨-1, by norm_num, Prod.ext hsp.symm (by rw [h, ← hsp, neg_one_mul])⟩
    have hz : p.2.2 = 0 := by
      by_contra hz
      refine hs ?_
      simp only [ArcPairs.openCaps, mem_iUnion, mem_image, mem_ofPred_eq]
      obtain rfl | rfl := sq_eq_one_iff.1 hσ
      · exact ⟨_, b, p, ⟨hph, hz⟩, Yd.injective_incl ((hc b p hph).1.trans (by
          rw [hsσ, one_mul]))⟩
      · exact ⟨_, b, (p.1, -p.2.1, p.2.2), ⟨hflip b p hph, hz⟩, Yd.injective_incl
          ((hc b _ (hflip b p hph)).2.trans (by rw [hsσ, neg_one_mul, neg_neg]))⟩
    let q : ℝ → ℝ × ℝ × ℝ := fun t =>
      (Real.sqrt (1 - t ^ 2) * p.1, Real.sqrt (1 - t ^ 2) * p.2.1, -side b * t)
    have hq0 : q 0 = p := Prod.ext (by simp [q]) (Prod.ext (by simp [q]) (by simp [q, hz]))
    have hb2 : side b * side b = 1 := by cases b <;> norm_num [side]
    refine Yd.mem_closure_of_path (γ := Y.cap b ∘ q) hσ
      (by simpa only [Function.comp_apply, hq0] using hsσ) ?_ ?_
    · obtain ⟨O, hO, hOsub, hO'⟩ := Y.cap_smooth b
      refine ((hO'.continuousOn.continuousAt (hO.mem_nhds (hOsub ?_)))).comp
        (by fun_prop : Continuous q).continuousAt
      rw [hq0]
      exact hp
    · filter_upwards [Ioo_mem_nhdsGT hε] with t ht s' hs'
      have hp1 : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1 := hp.1
      have hneg' : side b * (q t).2.2 = -t := by
        show side b * (-side b * t) = -t
        rw [← mul_assoc, mul_neg, hb2, neg_one_mul]
      have hqt : q t ∈ sphereCap ε b := by
        refine ⟨?_, by rw [hneg']; linarith [ht.2]⟩
        show (Real.sqrt (1 - t ^ 2) * p.1) ^ 2 + (Real.sqrt (1 - t ^ 2) * p.2.1) ^ 2 +
          (-side b * t) ^ 2 = 1
        rw [mul_pow, mul_pow, mul_pow, neg_sq, sq (side b), hb2,
          Real.sq_sqrt (by nlinarith [ht.1, ht.2, hf.width.2])]
        rw [hz] at hp1
        nlinarith
      obtain ⟨x, hx, e⟩ := hband hqt (by rw [hneg']; linarith [ht.1])
      exact ⟨x, hx, hs'.trans e⟩
  have hsign : ∀ s, SignType.sign (Yd'.incl (g s)).2 = SignType.sign (Yd.incl s).2 := fun s => by
    rw [happ, sign_mul, sign_pos (hr _), one_mul]
  have hglue : EqOn (glue' ∘ g) glue P.openCapsᶜ := by
    refine EqOn.of_subset_closure (s := R) ?_ ?_ hgc ?_ hclosure
    · rintro s ⟨x, hx, hsx⟩
      have hs := hoff' hx hsx
      have hgs : g s ∉ P'.openCaps := fun h => hs ((apply_mem_openCaps_iff hn hcap s).1 h)
      obtain ⟨e₁, e₂⟩ := hgl s hs x hx hsx
      obtain ⟨e₁', e₂'⟩ := hgl' (g s) hgs x hx (by rw [happ, hsx]; exact hrest₀ x hx)
      exact D.eq_of_fst_of_sign (e₁'.trans e₁.symm) (e₂'.trans ((hsign s).trans e₂.symm))
    · exact hgc'.comp g.continuous.continuousOn fun s hs h =>
        hs ((apply_mem_openCaps_iff hn hcap s).1 h)
    · rintro s ⟨x, hx, hsx⟩
      exact hoff' hx hsx
  refine ⟨g₀, g, hn, hg, hcap, hcoupon, hglue, Double.sameRays_of_rays hg ?_⟩
  intro b m hm q hq hb hpos hqm
  obtain ⟨b, rfl⟩ := Y.bulkEquiv.surjective b
  rcases b with c | b'
  · have hx : X.bulkPt c ∉ f '' equator := hf.bulk_notMem c
    have hmx : (Yd.incl m.pt).1 = Y.rest (X.bulkPt c) := hb.trans (Y.bulk_old c).1
    obtain ⟨e₁, e₂⟩ := hgl m.pt (hoff' hx hmx) _ hx hmx
    obtain ⟨p, hp, hppt, -⟩ := D.marks_bulk c true
    refine exists_pos_smul_of_glue hn hcap hN hN' hglue hm (hoff hx hmx) hq hqm hp
      (D.eq_of_fst_of_sign ?_ ?_)
    · rw [hppt, e₁]
    · rw [hppt, e₂, sign_pos hpos]
      simpa using sign_pos (Real.sqrt_pos.2 (D.height_bulkPt_pos c))
  · have hpole : pole b' ∈ hemisphere b' := by
      refine ⟨?_, ?_⟩ <;> cases b' <;> simp [pole, roundSphere]
    refine exists_pos_smul_of_pole hn hcap hm (i := Fin.cast h2.symm 0) (b := b') ?_ hq hqm
    refine Yd.injective_incl ((Prod.ext (hb.trans (Y.bulk_new b').1) ?_).trans
      (hc b' _ hpole).1.symm)
    have hb' := hb.trans (Y.bulk_new b').1
    rcases Yd.snd_eq_or m.pt with h | h
    · exact h.trans (by rw [hb'])
    · linarith [Real.sqrt_nonneg (Yd.height (Yd.incl m.pt).1)]

end CircleCut

end DefectTQFT.FRS

end
