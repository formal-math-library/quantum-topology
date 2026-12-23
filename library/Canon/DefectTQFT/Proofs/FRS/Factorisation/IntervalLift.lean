/-
The lift between the doubles of two sheets cut along the same interval.
-/
import Canon.Lemmas.DefectTQFT.FRS.FoldedData
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.IntervalCutIso
import Canon.DefectTQFT.Proofs.FRS.Factorisation.Regluing

/-!
# Doubles of sheets cut along an interval

Two sheets cut along the same interval with the same fields are isomorphic, and the lift to their
doubles carries the caps to the caps, commutes with the gluing maps and, if gluing cobordisms
exist, carries the rays at the marked points.

## Main results

* `DefectTQFT.FRS.IntervalCut.exists_lift`: the lift.
-/

open CategoryTheory Set DGGPR
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {f : ℝ × ℝ → X.carrier} {ε : ℝ} {M M₁ : Mod C A} {U U' : C} {ψ : boundaryFields k M M₁ U}
  {ψ' : boundaryFields k M₁ M U'}

namespace IntervalCut

variable {Y Y' : IntervalCut X f ε M M₁ U U' ψ ψ'} {θ : 𝟭 C ≅ 𝟭 C} {e : U ≅ U'ᘁ}
  {D : Double X} {Yd : Double Y.sheet} {Yd' : Double Y'.sheet} {P : ArcPairs Yd.surface}
  {P' : ArcPairs Yd'.surface} {glue : Yd.surface.surface.carrier → D.surface.surface.carrier}
  {glue' : Yd'.surface.surface.carrier → D.surface.surface.carrier}

/-- **The lift between two cuts along an interval.** -/
theorem exists_lift (hf : IsIntervalCollar X f ε M M₁) (hH : Y.IsFoldedData θ e D Yd P glue)
    (hH' : Y'.IsFoldedData θ e D Yd' P' glue') {N : DecoratedCobordism Yd.surface D.surface}
    {N' : DecoratedCobordism Yd'.surface D.surface} (hN : IsFoldedCobordism P glue N)
    (hN' : IsFoldedCobordism P' glue' N') :
    ∃ (g₀ : WorldSheet.Iso Y.sheet Y'.sheet)
      (g : Yd.surface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Yd'.surface.surface.carrier)
      (hn : P.num = P'.num), Yd.IsLift Yd' g₀ g ∧
      (∀ l b, ∀ p ∈ hemisphere b, g (P.cap l b p) = P'.cap (Fin.cast hn l) b p) ∧
      (∀ l, Arrow.mk (P'.coupon (Fin.cast hn l)) = Arrow.mk (P.coupon l)) ∧
      EqOn (glue' ∘ g) glue P.openCapsᶜ ∧
      MappingCylinder.SameRays (MarkedPoint.map g '' Yd.surface.marks) Yd'.surface.marks := by
  obtain ⟨g₀, hrest₀, hcap₀⟩ := IntervalCut.exists_iso hf Y Y'
  obtain ⟨g, hg, -⟩ := Double.existsUnique_isLift Yd Yd' g₀
  obtain ⟨r, hr, hsqrt, happ, -⟩ := hg.exists_incl_apply
  obtain ⟨h1, hc, hq0, hgc, hgl⟩ := hH
  obtain ⟨h1', hc', hq0', hgc', hgl'⟩ := hH'
  have hε := hf.width.1
  have hproj : ∀ b, ∀ p ∈ hemisphere b, ((p.1, p.2.2) : ℝ × ℝ) ∈ discCap ε b := fun b p hp => by
    have h : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1 := hp.1
    exact ⟨show p.1 ^ 2 + p.2.2 ^ 2 ≤ 1 by nlinarith [sq_nonneg p.2.1],
      lt_of_lt_of_le (neg_neg_of_pos hε) hp.2⟩
  have hn : P.num = P'.num := h1.trans h1'.symm
  have hidx : ∀ l : Fin P.num, l = Fin.cast h1.symm 0 := fun l => by
    obtain ⟨l, rfl⟩ : ∃ l' : Fin 1, Fin.cast h1.symm l' = l := ⟨Fin.cast h1 l, by simp⟩
    exact congrArg _ (Subsingleton.elim l 0)
  -- caps go to caps
  have hcap : ∀ l b, ∀ p ∈ hemisphere b, g (P.cap l b p) = P'.cap (Fin.cast hn l) b p := by
    intro l b p hp
    obtain rfl := hidx l
    refine Yd'.injective_incl ?_
    rw [show Fin.cast hn (Fin.cast h1.symm 0) = Fin.cast h1'.symm 0 from Fin.ext rfl, happ,
      hc b p hp, hc' b p hp, ← hcap₀ b _ (hproj b p hp), hsqrt]
    exact Prod.ext rfl (mul_left_comm _ _ _)
  have hcoupon : ∀ l, Arrow.mk (P'.coupon (Fin.cast hn l)) = Arrow.mk (P.coupon l) := by
    intro l
    obtain rfl := hidx l
    exact (congrArg (fun i => Arrow.mk (P'.coupon i))
      (show Fin.cast hn (Fin.cast h1.symm 0) = Fin.cast h1'.symm 0 from Fin.ext rfl)).trans
        (hq0'.trans hq0.symm)
  -- the points over the rest are off the caps
  have hoff : ∀ {s} {x}, x ∉ f '' chord → (Yd.incl s).1 = Y.rest x → s ∉ P.closedCaps := by
    intro s x hx hsx hmem
    obtain ⟨l, b, p, hp, rfl⟩ : ∃ l b p, p ∈ hemisphere b ∧ P.cap l b p = s := by
      simpa [ArcPairs.closedCaps] using hmem
    obtain rfl := hidx l
    rw [hc b p hp] at hsx
    exact absurd ((Y.overlap x hx b _ (hproj b p hp)).1 hsx.symm).1 (not_lt.2 hp.2)
  have hoff' : ∀ {s} {x}, x ∉ f '' chord → (Yd.incl s).1 = Y.rest x → s ∈ P.openCapsᶜ :=
    fun hx hsx h => hoff hx hsx (P.openCaps_subset_closedCaps h)
  -- near the interval the half-discs are the rest
  have hband : ∀ {b : Bool} {p : ℝ × ℝ}, p ∈ discCap ε b → side b * p.2 < 0 →
      ∃ x ∉ f '' chord, Y.cap b p = Y.rest x := by
    intro b p hp hneg
    have hstrip : p ∈ discStrip ε := ⟨hp.1, by
      have h := hp.2
      cases b <;> simp [side, abs_lt] at h hneg ⊢ <;> constructor <;> linarith⟩
    have hx : f p ∉ f '' chord := by
      rintro ⟨q, hq, e⟩
      obtain rfl := hf.injOn ⟨hq.1, by rw [hq.2, abs_zero]; exact hε⟩ hstrip e
      rw [hq.2, mul_zero] at hneg
      exact lt_irrefl _ hneg
    exact ⟨f p, hx, ((Y.overlap _ hx b p hp).2 ⟨hneg, rfl⟩).symm⟩
  let R : Set Yd.surface.surface.carrier := {s | ∃ x ∉ f '' chord, (Yd.incl s).1 = Y.rest x}
  have hclosure : P.openCapsᶜ ⊆ closure R := by
    intro s hs
    rcases Y.cover (Yd.incl s).1 with ⟨x, hx, hsx⟩ | ⟨b, p, hp, hsp⟩
    · exact subset_closure ⟨x, hx, hsx.symm⟩
    by_cases hneg : side b * p.2 < 0
    · obtain ⟨x, hx, e⟩ := hband hp hneg
      exact subset_closure ⟨x, hx, hsp.symm.trans e⟩
    obtain ⟨σ, hσ, hsσ⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧
        Yd.incl s = (Y.cap b p, σ * Real.sqrt (Yd.height (Y.cap b p))) := by
      rcases Yd.snd_eq_or s with h | h
      · exact ⟨1, one_pow 2, Prod.ext hsp.symm (by rw [h, ← hsp, one_mul])⟩
      · exact ⟨-1, by norm_num, Prod.ext hsp.symm (by rw [h, ← hsp, neg_one_mul])⟩
    have hdisc : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := hp.1
    set y : ℝ := σ * Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2) with hy
    have hy2 : y ^ 2 = 1 - p.1 ^ 2 - p.2 ^ 2 := by
      rw [hy, mul_pow, hσ, one_mul, Real.sq_sqrt (by linarith)]
    have hph : ((p.1, y, p.2) : ℝ × ℝ × ℝ) ∈ hemisphere b :=
      ⟨show p.1 ^ 2 + y ^ 2 + p.2 ^ 2 = 1 by rw [hy2]; ring, not_lt.1 hneg⟩
    have hsy : Real.sign y * Real.sqrt (Yd.height (Y.cap b p)) =
        σ * Real.sqrt (Yd.height (Y.cap b p)) := by
      rcases eq_or_lt_of_le hdisc with he | hlt
      · have h0 : Yd.height (Y.cap b p) = 0 :=
          (Yd.isBoundaryDefining.eq_zero_iff _).2 (((Y.cap_positive b p hp).1).2 he)
        rw [h0, Real.sqrt_zero, mul_zero, mul_zero]
      · have hpos : 0 < Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2) := Real.sqrt_pos.2 (by linarith)
        obtain rfl | rfl := sq_eq_one_iff.1 hσ
        · rw [hy, one_mul, Real.sign_of_pos hpos]
        · rw [hy, neg_one_mul, Real.sign_of_neg (neg_neg_of_pos hpos)]
    have hcapt : P.cap (Fin.cast h1.symm 0) b (p.1, y, p.2) = s :=
      Yd.injective_incl <| by
        rw [hc b _ hph, hsσ]
        exact Prod.ext rfl hsy
    have hz : p.2 = 0 := by
      by_contra hz
      refine hs ?_
      simp only [ArcPairs.openCaps, mem_iUnion, mem_image, mem_ofPred_eq]
      exact ⟨_, b, _, ⟨hph, hz⟩, hcapt⟩
    let q : ℝ → ℝ × ℝ := fun t => (Real.sqrt (1 - t ^ 2) * p.1, -side b * t)
    have hq0 : q 0 = p := Prod.ext (by simp [q]) (by simp [q, hz])
    have hb2 : side b * side b = 1 := by cases b <;> norm_num [side]
    have hq2 : ∀ t, side b * (q t).2 = -t := fun t => by
      show side b * (-side b * t) = -t
      rw [← mul_assoc, mul_neg, hb2, neg_one_mul]
    have hqm : ∀ t ∈ Ioo (-ε) ε, q t ∈ discCap ε b := fun t ht => by
      refine ⟨?_, by rw [hq2]; linarith [ht.2]⟩
      show (Real.sqrt (1 - t ^ 2) * p.1) ^ 2 + (-side b * t) ^ 2 ≤ 1
      rw [mul_pow, mul_pow, neg_sq, sq (side b), hb2,
        Real.sq_sqrt (by nlinarith [ht.1, ht.2, hf.width.2])]
      rw [hz] at hdisc
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2, hf.width.2]
      have hp1 : p.1 ^ 2 ≤ 1 := by simpa using hdisc
      nlinarith [mul_nonneg (sub_nonneg.2 ht2) (sub_nonneg.2 hp1)]
    refine Yd.mem_closure_of_path (γ := Y.cap b ∘ q) hσ
      (by simpa only [Function.comp_apply, hq0] using hsσ) ?_ ?_
    · exact ((Y.cap_smooth b).continuousOn.comp (by fun_prop : Continuous q).continuousOn
        hqm).continuousAt (Ioo_mem_nhds (neg_neg_of_pos hε) hε)
    · filter_upwards [Ioo_mem_nhdsGT hε] with t ht s' hs'
      obtain ⟨x, hx, e⟩ := hband (hqm t ⟨by linarith [ht.1], ht.2⟩)
        (by rw [hq2]; linarith [ht.1])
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
  obtain ⟨c, rfl⟩ := Y.bulkEquiv.surjective b
  have hx : X.bulkPt c ∉ f '' chord := hf.bulk_notMem c
  have hmx : (Yd.incl m.pt).1 = Y.rest (X.bulkPt c) := hb.trans (Y.bulk_old c).1
  obtain ⟨e₁, e₂⟩ := hgl m.pt (hoff' hx hmx) _ hx hmx
  obtain ⟨p, hp, hppt, -⟩ := D.marks_bulk c true
  refine exists_pos_smul_of_glue hn hcap hN hN' hglue hm (hoff hx hmx) hq hqm hp
    (D.eq_of_fst_of_sign ?_ ?_)
  · rw [hppt, e₁]
  · rw [hppt, e₂, sign_pos hpos]
    simpa using sign_pos (Real.sqrt_pos.2 (D.height_bulkPt_pos c))

end IntervalCut

end DefectTQFT.FRS

end
