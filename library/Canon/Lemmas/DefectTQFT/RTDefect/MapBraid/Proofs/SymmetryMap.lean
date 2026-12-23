/-
Symmetries of a decorated sphere come from its self-homeomorphisms.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.Proofs.Approximation
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.Proofs.WallIsotopy
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.RibbonIsotopy
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.RibbonLabels

/-!
# Symmetries come from maps

Every symmetry of a decorated sphere with punctures is the ribbon braid of a map of the decorated
sphere to itself.

## Main results

* `DefectTQFT.RTDefect.IsSymmetry.exists_map`: this map as a homeomorphism.
* `DefectTQFT.RTDefect.IsSymmetry.exists_iso`: as an isomorphism of the decorated sphere.
-/

open CategoryTheory Set ComplementaryLemmas.RTDefect
open scoped OnePoint
open Braid (BraidGroup)

noncomputable section

universe v

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} {d : SphereDrawing P E}
  {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ}

/-- There are finitely many points on the rims of small discs around the punctures that mark the
walls and the regions between them. -/
theorem IsRadialChart.exists_marks {h : IsEquator d left right back}
    {c : d.sphere.Space ≃ₜ OnePoint ℂ} {t : Puncture d.marks → ℤ → ℝ} {ε : ℝ}
    (hc : IsRadialChart h c t ε) (ρ : ℝ) :
    let rim (q : Puncture d.marks) (φ : ℝ) : OnePoint ℂ :=
      ((place q + ρ * Complex.exp (sideAngle q.1 φ * Complex.I) : ℂ) : OnePoint ℂ)
    ∃ M : Set (OnePoint ℂ), M.Finite ∧ (∀ x ∈ M, ∃ q φ, x = rim q φ) ∧
      (∀ (q : Puncture d.marks) m, 0 < (d.around q.1 q.2).length → rim q (t q m) ∈ M) ∧
      ∀ (q : Puncture d.marks) m, ∃ φ,
        (0 < (d.around q.1 q.2).length → t q (m - 1) < φ ∧ φ < t q m) ∧ rim q φ ∈ M := by
  intro rim
  let mid (q : Puncture d.marks) (m : ℤ) : ℝ :=
    if 0 < (d.around q.1 q.2).length then (t q (m - 1) + t q m) / 2 else 0
  have hper {q : Puncture d.marks} {f : ℤ → ℝ} (hT : 0 < (d.around q.1 q.2).length)
      (hf : ∀ m, f (m + (d.around q.1 q.2).length) = f m + 2 * Real.pi) :
      (range fun m => rim q (f m)).Finite := by
    rw [← Function.Periodic.image_Ioc (c := ((d.around q.1 q.2).length : ℤ)) (fun m => ?_)
      (by exact_mod_cast hT) 0]
    · exact (finite_Ioc _ _).image _
    · refine congrArg (fun z : ℂ => ((place q + ρ * z : ℂ) : OnePoint ℂ))
        (Complex.exp_eq_exp_iff_exists_int.2 ⟨if q.1 then 1 else -1, ?_⟩)
      rw [hf]
      cases q.1 <;> simp [sideAngle] <;> ring
  refine ⟨⋃ q, range (fun m => rim q (mid q m)) ∪
    ⋃ _ : 0 < (d.around q.1 q.2).length, range fun m => rim q (t q m), ?_, fun x hx => ?_,
    fun q m hT => mem_iUnion.2 ⟨q, .inr (mem_iUnion.2 ⟨hT, m, rfl⟩)⟩,
    fun q m => ⟨mid q m, fun hT => ?_, mem_iUnion.2 ⟨q, .inl ⟨m, rfl⟩⟩⟩⟩
  · refine finite_iUnion fun q => ?_
    by_cases hT : 0 < (d.around q.1 q.2).length
    · have := (hc.angles q hT).add
      refine (hper hT fun m => ?_).union (finite_iUnion fun _ => hper hT this)
      simp only [mid, if_pos hT, add_sub_right_comm, this]
      ring
    · simp [hT, mid]
  · obtain ⟨q, ⟨m, rfl⟩ | hx⟩ := mem_iUnion.1 hx
    · exact ⟨q, _, rfl⟩
    · obtain ⟨-, m, rfl⟩ := mem_iUnion.1 hx
      exact ⟨q, _, rfl⟩
  · have := (hc.angles q hT).strictMono (by omega : m - 1 < m)
    simp only [mid, if_pos hT]
    constructor <;> linarith

/-- **Symmetries come from maps** of the decorated sphere that are isotopic to the identity. -/
theorem IsSymmetry.exists_map {β : BraidGroup (size d.marks)} {π : Equiv.Perm (Puncture d.marks)}
    {r : Puncture d.marks → ℤ} (hs : IsSymmetry d.around back d.sphere d.strand β π r)
    (hr : ∀ b i, ∃ ρ, (d.strand b i).IsTurn (r ⟨b, i⟩) ρ) (h : IsEquator d left right back)
    (hN : 0 < size d.marks) :
    ∃ f ∈ decoratedGroup d.sphere, Homeomorph.IsotopicThrough ⊤ 1 f ∧ HasRibbonBraid h f β π r := by
  obtain ⟨c, t, ε, hc⟩ := exists_isRadialChart h hN
  obtain ⟨F, ψ, g, η, hF⟩ := hc.exists_isRibbonMap hN hs.1 r
  obtain ⟨M, hM, hMr, hMt, hMm⟩ := hc.exists_marks (ε / 3)
  have hε : 0 < ε / 3 := by linarith [hc.pos]
  have hn {x φ : ℝ} (hx : 0 < x) : ‖(x : ℂ) * Complex.exp (φ * Complex.I)‖ = x := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hx.le]
  obtain ⟨H, hH, hH₀, hfix, hplace, hW, hR⟩ := hF.exists_isotopy hc hs hM
    (fun x hx => let ⟨q, φ, hx⟩ := hMr x hx; ⟨q, _, (hn hε).le, hx⟩) fun q m hT ρ hρ hx => by
      obtain ⟨q', φ, h'⟩ := hMr _ hx
      have he (q : Puncture d.marks) (w : ℂ) :
          ((place q + w : ℂ) : OnePoint ℂ) = punctureDisc (1 / 8) q (8 * w) := by
        rw [punctureDisc, ← mul_assoc]
        norm_num
      have h8 {x φ : ℝ} (h₀ : 0 < x) (h₁ : x ≤ ε / 3) :
          ‖8 * ((x : ℂ) * Complex.exp (φ * Complex.I))‖ < 3 := by
        rw [norm_mul, hn h₀, Complex.norm_ofNat]
        linarith [hc.le]
      simp only [he] at h'
      obtain rfl := eq_of_punctureDisc_eq ⟨by norm_num, le_rfl⟩ (h8 hρ.1 hρ.2.le)
        (h8 hε le_rfl) h'
      have h₁ := congrArg norm (mul_left_cancel₀ (by norm_num)
        ((isOpenEmbedding_punctureDisc (by norm_num) q).injective h'))
      rw [hn hρ.1, hn hε] at h₁
      exact hρ.2.ne h₁
  have hf := hF.mem_decoratedGroup hc (fun q => ⟨(hs.1 q).1, (hs.1 q).2.1⟩) hr (hplace 1) hR
    (fun q m => (hMm q m).imp fun φ hφ => ⟨hφ.1, hfix 1 _ hφ.2⟩) hW
  exact ⟨_, hf, hF.hasRibbonBraid hc hs.1 hH hH₀ hplace (fun s q m hT => hfix s _ (hMt q m hT))
    hR (fun x => c.apply_symm_apply _) hf.1⟩

/-- **Symmetries come from isomorphisms** of the decorated sphere. -/
theorem IsSymmetry.exists_iso {β : BraidGroup (size d.marks)} {π : Equiv.Perm (Puncture d.marks)}
    {r : Puncture d.marks → ℤ} (hs : IsSymmetry d.around back d.sphere d.strand β π r)
    (hr : ∀ b i, ∃ ρ, (d.strand b i).IsTurn (r ⟨b, i⟩) ρ) (h : IsEquator d left right back)
    (hN : 0 < size d.marks) : ∃ f : d.sphere.Iso d.sphere, HasRibbonBraid h f.toHomeomorph β π r :=
  let ⟨_, hf, hf', H⟩ := hs.exists_map hr h hN
  H.exists_iso hf hf'

end DefectTQFT.RTDefect

end
