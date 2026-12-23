/-
Periodic classes with all jumps in the model of a handleslide.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisation
import Canon.Lemmas.FloerAnalysis.HS.ClassTransfer
import Canon.Lemmas.FloerAnalysis.HS.SlideModelFiltering
import Canon.Lemmas.FloerAnalysis.HS.SlidePantsClasses
import Canon.Lemmas.FloerAnalysis.IND.DiagramIndexFormula
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.Lemmas.FloerAnalysis.HS.SlidePeriodicClasses.Basic

/-!
# The classes of the second and third family of a handleslide

In the model every band holds a periodic domain of index zero between its two graphs, and the
pants hold two, one jumping across the kept circles and one across the slid circle, the old one
and the first kept one.  The jumps of these domains are triangular with entries of absolute value
one, so for either family every vector of jumps is that of a periodic domain of index zero, and
every such domain is the domain of a class from any generator to itself.

## Main results

* `FloerAnalysis.HS.SlideModel.fill_subset`: the domains on the pants lie in the pants.
* `FloerAnalysis.HS.SlideModel.hasPrescribedJumps`: the classes, as the passage of classes along
  triangles asks.
-/

noncomputable section

open Set HeegaardFloer Function
open scoped Manifold ContDiff

namespace FloerAnalysis.HS

/-- A disc whose diameter contains that of a closed disc contains it. -/
theorem roundForm_nonpos_of_subset {a b c d : ℝ} (hab : a ≤ b) (hca : c ≤ a) (hbd : b ≤ d) {z : ℂ}
    (h : roundForm a b z ≤ 0) : roundForm c d z ≤ 0 := by
  rw [roundForm_eq] at h ⊢
  have h1 : a ≤ z.re := by nlinarith [sq_nonneg z.im]
  have h2 : z.re ≤ b := by nlinarith [sq_nonneg z.im]
  nlinarith

namespace SlideModel

variable {M : MultiDiagram 4} (h : SlideModel M)

/-- **The domains on the pants lie in the pants**, when the holes lie inside the old and the kept
circles, the first one inside the slid circle too, and the outer circle round all. -/
theorem fill_subset {p : PantsShape}
    (hout : ∀ c : Fin 3 ⊕ Fin 2 ⊕ Unit,
      p.outLeft ≤ h.leftEnd (pantsIndex h.kept h.slid c).1 (pantsIndex h.kept h.slid c).2 ∧
      h.rightEnd (pantsIndex h.kept h.slid c).1 (pantsIndex h.kept h.slid c).2 ≤ p.outRight)
    (hold : ∀ a, a = 1 ∨ a = 3 →
      h.leftEnd a h.slid ≤ p.oldLeft ∧ p.oldRight ≤ h.rightEnd a h.slid)
    (hslid : h.leftEnd 2 h.slid ≤ p.oldLeft)
    (hkept : ∀ a, a ≠ 0 → h.leftEnd a h.kept ≤ p.keptLeft ∧ p.keptRight ≤ h.rightEnd a h.kept) :
    h.fill ⊆ p.pants := by
  intro z hz
  simp only [fill, form, mem_ofPred_eq] at hz
  obtain ⟨hin, hno, hnk⟩ := hz
  have o1 := hold 1 (Or.inl rfl)
  obtain ⟨-, m23, m34, m45, m56⟩ := h.mark_lt
  have hr2 : p.oldRight ≤ h.rightEnd 2 h.slid := by
    linarith [(h.right_old 1 (Or.inl rfl)).2, h.mark_slid.2.2, o1.2]
  refine ⟨?_, le_of_not_gt fun hn => ?_, le_of_not_gt fun hn => ?_⟩
  · rcases hin with hs | ho
    · exact roundForm_nonpos_of_subset (h.left_lt_right (Sum.inr (Sum.inr ()))).le
        (hout (Sum.inr (Sum.inr ()))).1 (hout (Sum.inr (Sum.inr ()))).2 hs
    · exact roundForm_nonpos_of_subset (h.left_lt_right (Sum.inr (Sum.inl 0))).le
        (hout (Sum.inr (Sum.inl 0))).1 (hout (Sum.inr (Sum.inl 0))).2 ho
  · have hn1 := roundForm_neg_of_subset p.old_lt.le o1.1 o1.2 hn
    have hn2 := roundForm_neg_of_subset p.old_lt.le hslid hr2 hn
    exact hno.elim (fun e => absurd e (not_le.2 hn1)) fun e => absurd e (not_le.2 hn2)
  · have hk : ∀ a : Fin 4, a ≠ 0 →
        roundForm (h.leftEnd a h.kept) (h.rightEnd a h.kept) z < 0 := fun a ha =>
      roundForm_neg_of_subset p.kept_lt.le (hkept a ha).1 (hkept a ha).2 hn
    exact hnk.elim (fun e => absurd e (not_le.2 (hk 1 (by decide))))
      fun e => absurd e (not_le.2 (hk 2 (by decide)))

/-- **All vectors of jumps.**  For either family every vector is that of the jumps of a null
domain. -/
theorem exists_isNullDomain_all (θ : M.Generator 1 2) (hfill : h.fill ⊆ h.window)
    (hw : ∀ m, M.w m ∉ h.chart '' h.window ∧ ∀ l, M.w m ∉ h.band l '' bandStrip)
    (hsine : ∀ l, ∃ φ : ℝ, ∀ t, (h.height l 0 t < h.height l 1 t ↔ 0 < Real.sin (t - φ)) ∧
      (h.height l 0 t = h.height l 1 t ↔ Real.sin (t - φ) = 0)) (n : Fin M.d → ℤ) :
    (∃ f m, IsNullDomain (M.curve 1) (M.curve 2) (range M.w) θ.1 f n m) ∧
      ∃ f n', IsNullDomain (M.curve 1) (M.curve 2) (range M.w) θ.1 f n' n := by
  classical
  have hcomb : ∀ {f g : M.Surface → ℤ} {n m n' m' : Fin M.d → ℤ},
      IsNullDomain (M.curve 1) (M.curve 2) (range M.w) θ.1 f n m →
      IsNullDomain (M.curve 1) (M.curve 2) (range M.w) θ.1 g n' m' → ∀ u v : ℤ,
      IsNullDomain (M.curve 1) (M.curve 2) (range M.w) θ.1 (u • f + v • g) (u • n + v • n')
        (u • m + v • m') :=
    fun hf hg => hf.combination (M.isCurveFamily_curve 1) (M.isCurveFamily_curve 2)
      (crosses_curve (by decide)) (modelPair M).contMDiff_lower (modelPair M).contMDiff_upper hg
  obtain ⟨nK, mK, hnK, hmK, hK⟩ := h.exists_isNullDomain_kept θ hfill hw
  obtain ⟨nS, mS, hnS, hmS, hS⟩ := h.exists_isNullDomain_slid θ hfill hw
  obtain ⟨aK, haK, rfl⟩ := eq_single_of_or (Or.inl rfl) hnK
  obtain ⟨bK, hbK, rfl⟩ := eq_single_of_or (Or.inr rfl) hmK
  obtain ⟨bS, hbS, rfl⟩ := eq_single_of_or (Or.inl rfl) hmS
  have hnSk : nS h.kept = 1 ∨ nS h.kept = -1 := by
    simpa [h.kept_ne, or_comm] using hnS h.kept
  have hnSs : nS h.slid = 1 ∨ nS h.slid = -1 := by
    simpa [h.kept_ne.symm, or_comm] using hnS h.slid
  have hnS0 : ∀ k, k ≠ h.kept → k ≠ h.slid → nS k = 0 := fun k h1 h2 => by
    simpa [h1, h2] using hnS k
  have hband : ∀ l : {l : Fin M.d // l ≠ h.kept ∧ l ≠ h.slid}, ∃ (f : M.Surface → ℤ) (a b : ℤ),
      (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧ IsNullDomain (M.curve 1) (M.curve 2) (range M.w)
        θ.1 f (Pi.single l.1 a) (Pi.single l.1 b) := by
    intro l
    obtain ⟨φ, hφ⟩ := hsine l
    obtain ⟨n, m, hn, hm, hnull⟩ :=
      h.exists_isNullDomain_band θ hw l (fun t => (hφ t).1) fun t => (hφ t).2
    obtain ⟨a, ha, rfl⟩ := eq_single_of_or (Or.inl rfl) hn
    obtain ⟨b, hb, rfl⟩ := eq_single_of_or (Or.inr rfl) hm
    exact ⟨h.bandDomain l, a, b, ha, hb, hnull⟩
  have hsq : ∀ {a : ℤ}, a = 1 ∨ a = -1 → a * a = 1 := by
    rintro a (rfl | rfl) <;> rfl
  have hunit : ∀ {i : Fin M.d} {a : ℤ} (c : ℤ), a = 1 ∨ a = -1 →
      (c * a) • (Pi.single i a : Fin M.d → ℤ) + (0 : ℤ) • (Pi.single i a : Fin M.d → ℤ) =
        Pi.single i c := fun {i a} c ha => by
    rw [zero_smul, add_zero, ← Pi.single_smul', smul_eq_mul, mul_assoc, hsq ha, mul_one]
  constructor
  · refine forall_of_single (P := fun n => ∃ f m,
      IsNullDomain (M.curve 1) (M.curve 2) (range M.w) θ.1 f n m)
      ⟨_, _, by simpa using hcomb hK hK 0 0⟩
      (fun ⟨f, m, hf⟩ ⟨g, m', hg⟩ u v => ⟨_, _, hcomb hf hg u v⟩) (fun i c => ?_) n
    by_cases hik : i = h.kept
    · subst hik
      have e := hcomb hK hK (c * aK) 0
      rw [hunit c haK] at e
      exact ⟨_, _, e⟩
    by_cases his : i = h.slid
    · subst his
      have e := hcomb hS hK (c * nS h.slid) (-(c * nS h.slid * nS h.kept * aK))
      have he : (c * nS h.slid) • nS + (-(c * nS h.slid * nS h.kept * aK)) •
          (Pi.single h.kept aK : Fin M.d → ℤ) = Pi.single h.slid c := by
        ext k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hk : k = h.kept
        · subst hk
          simp [h.kept_ne, mul_assoc, hsq haK]
        by_cases hk' : k = h.slid
        · subst hk'
          simp [hk, mul_assoc, hsq hnSs]
        · simp [hk, hk', hnS0 k hk hk']
      rw [he] at e
      exact ⟨_, _, e⟩
    obtain ⟨f, a, b, ha, -, hf⟩ := hband ⟨i, hik, his⟩
    have e := hcomb hf hf (c * a) 0
    rw [hunit c ha] at e
    exact ⟨_, _, e⟩
  · refine forall_of_single (P := fun n => ∃ f n',
      IsNullDomain (M.curve 1) (M.curve 2) (range M.w) θ.1 f n' n)
      ⟨_, _, by simpa using hcomb hK hK 0 0⟩
      (fun ⟨f, m, hf⟩ ⟨g, m', hg⟩ u v => ⟨_, _, hcomb hf hg u v⟩) (fun i c => ?_) n
    by_cases hik : i = h.kept
    · subst hik
      have e := hcomb hK hK (c * bK) 0
      rw [hunit c hbK] at e
      exact ⟨_, _, e⟩
    by_cases his : i = h.slid
    · subst his
      have e := hcomb hS hS (c * bS) 0
      rw [hunit c hbS] at e
      exact ⟨_, _, e⟩
    obtain ⟨f, a, b, -, hb, hf⟩ := hband ⟨i, hik, his⟩
    have e := hcomb hf hf (c * b) 0
    rw [hunit c hb] at e
    exact ⟨_, _, e⟩

/-- **Classes with all jumps.**  If the basepoints are outside the window and the bands, the
holes inside the circles as in the filtering and the two graphs of every band change their order
as a sine does, then every generator of the pair `(1, 2)` has periodic classes of index zero with
all jumps. -/
theorem hasPrescribedJumps {p : PantsShape} (hp : p.pants ⊆ h.window)
    (hout : ∀ c : Fin 3 ⊕ Fin 2 ⊕ Unit,
      p.outLeft ≤ h.leftEnd (pantsIndex h.kept h.slid c).1 (pantsIndex h.kept h.slid c).2 ∧
      h.rightEnd (pantsIndex h.kept h.slid c).1 (pantsIndex h.kept h.slid c).2 ≤ p.outRight)
    (hold : ∀ a, a = 1 ∨ a = 3 →
      h.leftEnd a h.slid ≤ p.oldLeft ∧ p.oldRight ≤ h.rightEnd a h.slid)
    (hslid : h.leftEnd 2 h.slid ≤ p.oldLeft)
    (hkept : ∀ a, a ≠ 0 → h.leftEnd a h.kept ≤ p.keptLeft ∧ p.keptRight ≤ h.rightEnd a h.kept)
    (hw : ∀ m, M.w m ∉ h.chart '' h.window ∧ ∀ l, M.w m ∉ h.band l '' bandStrip)
    (hsine : ∀ l, ∃ φ : ℝ, ∀ t, (h.height l 0 t < h.height l 1 t ↔ 0 < Real.sin (t - φ)) ∧
      (h.height l 0 t = h.height l 1 t ↔ Real.sin (t - φ) = 0))
    (θ : M.Generator 1 2) : HasPrescribedJumps M θ := by
  have hd : 2 ≤ (modelPair M).d := by
    have : Fintype.card (Fin M.d) > 1 := Fintype.one_lt_card_iff.2 ⟨_, _, h.kept_ne⟩
    rw [Fintype.card_fin] at this
    exact this
  have key : ∀ {f : M.Surface → ℤ} {n m : Fin M.d → ℤ},
      IsNullDomain (M.curve 1) (M.curve 2) (range M.w) θ.1 f n m →
      ∃ φ : WhitneyClass (torus (range ∘ M.curve 1)) (torus (range ∘ M.curve 2)) θ.1 θ.1,
        IsDomain (range ∘ M.curve 1) (range ∘ M.curve 2) φ f ∧
          IsMaslovIndex (range ∘ M.curve 1) (range ∘ M.curve 2) φ 0 ∧ ∀ i, f (M.w i) = 0 := by
    intro f n m hf
    obtain ⟨φ, hφ⟩ := PointedDiagram.exists_isDomain_of_isPeriodicDomain (D := modelPair M) hd θ
      hf.isPeriodicDomain
    obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex
      (M.isCurveFamily_curve 1) (M.isCurveFamily_curve 2) (crosses_curve (by decide)) φ
    refine ⟨φ, hφ, ?_, fun i => hf.isPeriodicDomain.2.1 _ (mem_range_self i)⟩
    have e := PointedDiagram.maslovIndex_eq_measures (D := modelPair M) θ θ hμ hφ
    have h0 : μ = 0 := by
      have : (μ : ℚ) = 0 := by
        rw [e, add_assoc, ← two_mul]
        exact hf.index_eq_zero
      exact_mod_cast this
    rw [h0] at hμ
    exact hμ
  have hfill := (h.fill_subset hout hold hslid hkept).trans hp
  refine ⟨fun n => ?_, fun n => ?_⟩
  · obtain ⟨f, m, hf⟩ := (h.exists_isNullDomain_all θ hfill hw hsine n).1
    obtain ⟨φ, h1, h2, h3⟩ := key hf
    exact ⟨φ, f, h1, h2, h3, hf.jump_first⟩
  · obtain ⟨f, m, hf⟩ := (h.exists_isNullDomain_all θ hfill hw hsine n).2
    obtain ⟨φ, h1, h2, h3⟩ := key hf
    exact ⟨φ, f, h1, h2, h3, hf.jump_second⟩

end SlideModel

end FloerAnalysis.HS
