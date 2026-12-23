/-
Lemmas only: the lenses of a band pair join its generators with odd counts of discs.
-/
import Canon.Lemmas.FloerAnalysis.HS.NiceCounts
import Canon.Lemmas.FloerAnalysis.ISO.BandPairTop
import Canon.Lemmas.FloerAnalysis.MINUS.Degeneration.Pairs

/-!
# Discs in the lenses of a band pair

From every choice of crossings with the first corner in a band to the one with the other corner
there a class has one lens as its domain.  At a path that counts as in a nice diagram, for points
that meet every region, one exponent of the discs between the two has an odd number of discs.
So a function of the generators that agrees along such discs takes everywhere its value at the
top, and a class into the top that avoids the basepoints has no non-negative domain of index one.

## Main results

* `FarFloer.Signs.Degeneration.exists_odd_lens_discs`: the discs.
* `FarFloer.Signs.Degeneration.eq_top_of_edges`: the propagation from the top.
* `FarFloer.Signs.Degeneration.not_nonneg_into_top`: nothing enters the top.
-/

open Set Function HeegaardFloer Manifold3
open FloerAnalysis FloerAnalysis.Isotopy
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs.Degeneration

/-- A function of choices that agrees along the single changes from the first corner to the
second takes everywhere its value at the first corners. -/
theorem eq_top_of_edges {ι α : Type*} [Fintype ι] [DecidableEq ι] {c : (ι → Bool) → α}
    (h : ∀ x i, x i = true → c x = c (update x i false)) (x : ι → Bool) :
    c x = c fun _ => true := by
  suffices key : ∀ s : Finset ι, c (fun i => if i ∈ s then false else true) = c fun _ => true by
    rw [← key (Finset.univ.filter fun i => x i = false)]
    refine congrArg c (funext fun i => ?_)
    cases hx : x i <;> simp [hx]
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [← ih, h (fun i => if i ∈ s then false else true) a (if_neg ha)]
    refine congrArg c (funext fun i => ?_)
    by_cases hi : i = a
    · subst hi; simp
    · simp [hi]

variable {D : PointedDiagram}

/-- **A class into the top** of index one that avoids the basepoints is negative somewhere. -/
theorem not_nonneg_into_top (R : PairRealisation D) {x : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1
      (R.generator fun _ => true).1} {f : D.Surface → ℤ}
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    (hw : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ) :
    ∃ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f p < 0 := by
  obtain ⟨b, rfl⟩ := R.bijective_generator.surjective x
  have hsum := R.index_of_isWFree hμ hw
  obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, 0 < choiceDiff b (fun _ => true) i := by
    by_contra! h
    linarith [Finset.sum_nonpos h]
  cases hb : b i <;> simp [choiceDiff, hb] at hi

/-- A lens is the domain of a class of index one between neighbouring choices. -/
theorem exists_lens_class {G : Fin D.d → ℝ × ℝ → D.Surface} (h : IsBandPair D G)
    {R : PairRealisation D}
    (hR : ∀ c, (R.table.crossing c : D.Surface) = G c.1 (cornerAngle c.2, 0) ∧
      R.table.region c = bandLenses (G c.1) c.2)
    {x : Fin D.d → Bool} {i : Fin D.d} (hx : x i = true) :
    ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (R.generator x).1 (R.generator (update x i false)).1) (f : D.Surface → ℤ),
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
        IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
        ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p := by
  classical
  set v : Fin D.d × Bool → ℤ := Pi.single (i, true) 1 with hv
  have hval : ∀ k, pairValue v k = if k = i then 1 else 0 := fun k => by
    by_cases hk : k = i
    · subst hk; simp [pairValue, hv]
    · simp [pairValue, hv, hk]
  obtain ⟨φ, hφ⟩ := h.exists_isDomain_spread hR x (update x i false) (v := v)
    (fun k => by
      by_cases hk : k = i
      · subst hk; simp [hval, choiceDiff, hx]
      · simp [hval, hk, choiceDiff])
    fun k => Or.inr (by simp [hv])
  refine ⟨φ, _, hφ, ?_, (hφ.isWFree_iff D.w_notMem).2 (R.spread_w v), fun p _ => ?_⟩
  · obtain ⟨μ, hμ, -⟩ := TR.existsUnique_isMaslovIndex φ
    obtain rfl : μ = 1 := by rw [R.index_eq hφ hμ]; simp [hval]
    exact hμ
  · unfold RegionTable.spread
    split_ifs with hp
    · simp only [hv, Pi.single_apply]; split_ifs <;> simp
    · exact le_rfl

/-- **The discs in a lens.**  Where the non-negative classes of index one that avoid the
basepoints count as polygons, one exponent at points that meet every region has an odd number of
discs between neighbouring choices. -/
theorem exists_odd_lens_discs {G : Fin D.d → ℝ × ℝ → D.Surface} (h : IsBandPair D G)
    {R : PairRealisation D}
    (hR : ∀ c, (R.table.crossing c : D.Surface) = G c.1 (cornerAngle c.2, 0) ∧
      R.table.region c = bandLenses (G c.1) c.2)
    {J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    (hodd : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      ∀ f, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
        (∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p) →
        Odd (⋃ (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
            (_ : IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f),
          unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) x.1 y.1 ψ).ncard)
    {l : ℕ} {w : Fin l → D.Surface}
    (hmeets : MeetsEveryRegion (range ∘ D.lower) (range ∘ D.upper) (range w))
    (hS : FloerAnalysis.Degeneration.SquareInputs D.lower D.upper w J)
    (hnn : ∀ {x y : D.Generator} {φ : FloerAnalysis.Degeneration.Cls D.lower D.upper x y},
      (FloerAnalysis.Degeneration.Orbits D.lower D.upper J φ).Nonempty →
      ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∀ n,
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q φ n → 0 ≤ n)
    {x : Fin D.d → Bool} {i : Fin D.d} (hx : x i = true) :
    ∃ k, Odd (Nat.card {t : FloerAnalysis.Degeneration.Disc D.lower D.upper J (R.generator x)
      (R.generator (update x i false)) //
        FloerAnalysis.Degeneration.exponent D.lower D.upper w t.1.1 = k}) := by
  classical
  obtain ⟨φ, f, hf, hμ, hfree, hf0⟩ := exists_lens_class h hR hx
  refine ⟨FloerAnalysis.Degeneration.exponent D.lower D.upper w φ, ?_⟩
  convert hodd _ _ φ hfree hμ f hf hf0 using 1
  rw [← Nat.card_coe_set_eq]
  -- the classes of that exponent with discs have the domain of the lens
  have hdom : ∀ ψ : FloerAnalysis.Degeneration.Cls D.lower D.upper (R.generator x)
      (R.generator (update x i false)),
      (FloerAnalysis.Degeneration.Orbits D.lower D.upper J ψ).Nonempty →
      FloerAnalysis.Degeneration.exponent D.lower D.upper w ψ =
        FloerAnalysis.Degeneration.exponent D.lower D.upper w φ →
      IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f := fun ψ hne he => by
    obtain ⟨g, hg⟩ := exists_isDomain ψ
    have hg0 : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ g p := fun p hp =>
      hnn hne p hp _ ((hg p hp _).2 rfl)
    have heq : ∀ j, g (w j) = f (w j) := fun j => by
      have h1 := FloerAnalysis.Degeneration.exponent_apply hS.off ((hg _ (hS.off j) _).2 rfl)
      have h2 := FloerAnalysis.Degeneration.exponent_apply hS.off ((hf _ (hS.off j) _).2 rfl)
      have h3 := hg0 _ (hS.off j); have h4 := hf0 _ (hS.off j)
      rw [he, h2] at h1
      omega
    intro p hp n
    rw [hg p hp n]
    suffices hgf : g p = f p by rw [hgf]
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hmeets p (by
      simpa [offCurves, curveUnion, iUnion_union_distrib] using hp)
    have hj' : w j ∈ connectedComponentIn
        (curveUnion (range ∘ D.lower) ∪ curveUnion (range ∘ D.upper))ᶜ p := by
      simpa [curveUnion, iUnion_union_distrib] using hj
    rw [← hg.eq_of_mem_connectedComponentIn (fun k => (D.isClosed_circles k).1)
        (fun k => (D.isClosed_circles k).2) hp hj', heq,
      hf.eq_of_mem_connectedComponentIn (fun k => (D.isClosed_circles k).1)
        (fun k => (D.isClosed_circles k).2) hp hj']
  have hexp : ∀ ψ : FloerAnalysis.Degeneration.Cls D.lower D.upper (R.generator x)
      (R.generator (update x i false)), IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f →
      FloerAnalysis.Degeneration.exponent D.lower D.upper w ψ =
        FloerAnalysis.Degeneration.exponent D.lower D.upper w φ := fun ψ hψ =>
    Finsupp.ext fun j => by
      rw [FloerAnalysis.Degeneration.exponent_apply hS.off ((hψ _ (hS.off j) _).2 rfl),
        FloerAnalysis.Degeneration.exponent_apply hS.off ((hf _ (hS.off j) _).2 rfl)]
  have hindex : ∀ ψ : FloerAnalysis.Degeneration.Cls D.lower D.upper (R.generator x)
      (R.generator (update x i false)), IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 1 := fun ψ hψ => by
    obtain ⟨μ, hμ', -⟩ := TR.existsUnique_isMaslovIndex ψ
    have h1 := (D.maslovIndex_eq_measures _ _ hμ hf).trans
      (D.maslovIndex_eq_measures _ _ hμ' hψ).symm
    rwa [show μ = (1 : ℤ) by exact_mod_cast h1.symm] at hμ'
  refine Nat.card_congr (Equiv.ofBijective
    (fun t => ⟨t.1.2.1, mem_iUnion₂.2 ⟨_, hdom _ ⟨_, t.1.2.2⟩ t.2, t.1.2.2⟩⟩) ⟨?_, ?_⟩)
  · rintro ⟨⟨⟨ψ, hψ⟩, O⟩, ht⟩ ⟨⟨⟨ψ', hψ'⟩, O'⟩, ht'⟩ he
    have hOO : O.1 = O'.1 := congrArg Subtype.val he
    obtain rfl : ψ = ψ' := eq_of_mem_unparametrizedModuli O.2 (hOO ▸ O'.2)
    obtain rfl : O = O' := Subtype.ext hOO
    rfl
  · rintro ⟨O, hO⟩
    obtain ⟨ψ, hψ, hOψ⟩ := mem_iUnion₂.1 hO
    exact ⟨⟨⟨⟨ψ, hindex ψ hψ⟩, ⟨O, hOψ⟩⟩, hexp ψ hψ⟩, rfl⟩

end FarFloer.Signs.Degeneration

end
