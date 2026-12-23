/-
Networks whose ribbons over a part of the sheet run along curves of the plane.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.IntervalSquash.Shown
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Glue
import Canon.Lemmas.DefectTQFT.Manifold.SameArc

/-!
# Networks shown by plane curves

Over a part `S` of the sheet let the ribbons of a network be in the slice, framed upwards, and
run along curves of the plane under a parametrisation of `S`, in their direction and with their
colours, and let its coupons there be rectangles of the plane.  Then its figures are shown over
`S` by these curves and rectangles.  A piece of a ribbon with the image of an arc of such a curve
and the same start runs along it.

## Main definitions

* `DefectTQFT.FRS.Network.RunsAlong N r s Φ γ t`: the ribbon runs along the curve at these times.

## Main results

* `DefectTQFT.FRS.Network.exists_runsAlong_of_image_eq`: from equal images.
* `DefectTQFT.FRS.Network.isShownOver_of_runsAlong`: the figures are shown over `S`.
* `DefectTQFT.FRS.bandLines_eq_curveLines`, `DefectTQFT.FRS.sep_iUnion_curveLines`: such curves.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

section Lines

variable {C : Type u}

/-- The part of a family of oriented lines over a set is that family at fewer times. -/
theorem sep_iUnion_curveLines {ι : Type*} (γ : ι → ℝ → ℝ × ℝ) (I : ι → Set ℝ) (col : ι → C)
    (W : Set (ℝ × ℝ)) :
    {e ∈ ⋃ i, curveLines (γ i) (I i) (col i) | e.1 ∈ W} =
      ⋃ i, curveLines (γ i) (I i ∩ γ i ⁻¹' W) (col i) := by
  refine Set.ext fun e => ⟨?_, ?_⟩
  · rintro ⟨he, hW⟩
    obtain ⟨i, s, hs, a, ha, rfl⟩ := mem_iUnion.1 he
    exact mem_iUnion.2 ⟨i, s, ⟨hs, hW⟩, a, ha, rfl⟩
  · intro he
    obtain ⟨i, s, hs, a, ha, rfl⟩ := mem_iUnion.1 he
    exact ⟨mem_iUnion.2 ⟨i, s, hs.1, a, ha, rfl⟩, hs.2⟩

/-- The curves of the modules in a band: `M` down at a quarter, `N` up at three quarters. -/
def moduleCurve (b : Bool) (s : ℝ) : ℝ × ℝ :=
  if b then (3 / 4, s) else (1 / 4, -s)

theorem deriv_moduleCurve (b : Bool) (s : ℝ) : deriv (moduleCurve b) s = (0, side b) := by
  cases b
  · exact (((hasDerivAt_const s (1 / 4 : ℝ)).prodMk (hasDerivAt_id s).neg).congr_deriv
      (by simp [side])).deriv
  · exact (((hasDerivAt_const s (3 / 4 : ℝ)).prodMk (hasDerivAt_id s)).congr_deriv
      (by simp [side])).deriv

/-- The lines of the modules in a band are oriented lines of two curves. -/
theorem bandLines_eq_curveLines (M N : C) (a : ℝ) :
    bandLines M N a = ⋃ b, curveLines (moduleCurve b)
      {s | |(moduleCurve b s).2 - 1 / 2| ≤ a ∧ ((moduleCurve b s).2 ≤ 0 ∨ 1 ≤ (moduleCurve b s).2)}
      (bif b then N else M) := by
  refine Set.ext fun e => ⟨?_, ?_⟩
  · rintro ⟨⟨h0, h⟩, hv⟩
    obtain ⟨⟨u, v⟩, ⟨d₁, d⟩, Z⟩ := e
    simp only at h0 h hv
    subst h0
    rcases h with ⟨rfl, hd, rfl⟩ | ⟨rfl, hd, rfl⟩
    · refine mem_iUnion.2 ⟨false, -v, by simpa [moduleCurve] using hv, -d, neg_pos.2 hd, ?_⟩
      simp [deriv_moduleCurve, moduleCurve, side]
    · refine mem_iUnion.2 ⟨true, v, by simpa [moduleCurve] using hv, d, hd, ?_⟩
      simp [deriv_moduleCurve, moduleCurve, side]
  · intro he
    obtain ⟨b, s, hs, a', ha', rfl⟩ := mem_iUnion.1 he
    cases b <;> simp [bandLines, moduleLines, deriv_moduleCurve, moduleCurve, side, ha'] at hs ⊢ <;>
      exact hs

end Lines

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

namespace Network

variable (N : Network X)

/-- The ribbon `r` at the time `s` is in the slice, framed upwards, at the point of the curve `γ`
at the time `t` under `Φ`, with a positive multiple of its velocity. -/
def RunsAlong (r : Fin N.graph.ribbons) (s : ℝ) (Φ : ℝ × ℝ → X.carrier) (γ : ℝ → ℝ × ℝ) (t : ℝ) :
    Prop :=
  N.strand r s = (Φ (γ t), 0) ∧ N.framing r s = (0, 1) ∧
    ∃ x > (0 : ℝ), curveVelocity (N.strand r) s =
      x • ((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ (γ t) (deriv γ t), 0) :
        EuclideanSpace ℝ (Fin 2) × ℝ)

variable {N}

/-- **Pieces with one image and one start.**  A piece of a ribbon in the slice with the image of an
injective regular arc of a plane curve under `Φ` and the same start runs along it. -/
theorem exists_runsAlong_of_image_eq {Φ : ℝ × ℝ → X.carrier} {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hΦ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ Φ O)
    (hΦd : ∀ p ∈ O, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ p))
    (r : Fin N.graph.ribbons) {a b : ℝ} (hab : a < b) (hI : Icc a b ⊆ Icc 0 1)
    (hslice : ∀ s ∈ Icc a b, (N.strand r s).2 = 0 ∧ N.framing r s = (0, 1))
    {γ : ℝ → ℝ × ℝ} {c d : ℝ} (hcd : c < d) (hγO : MapsTo γ (Icc c d) O)
    (hγ : ∀ t ∈ Icc c d, DifferentiableAt ℝ γ t ∧ deriv γ t ≠ 0)
    (hinj : InjOn (Φ ∘ γ) (Icc c d))
    (himg : (fun s => (N.strand r s).1) '' Icc a b = (Φ ∘ γ) '' Icc c d)
    (hstart : (N.strand r a).1 = Φ (γ c)) :
    (∀ s ∈ Icc a b, ∃ t ∈ Icc c d, N.RunsAlong r s Φ γ t) ∧
      ∀ t ∈ Icc c d, ∃ s ∈ Icc a b, N.RunsAlong r s Φ γ t := by
  set g : ℝ → X.carrier := fun s => (N.strand r s).1
  have hstr : ∀ s ∈ Icc a b, MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) g (Icc a b) s := fun s hs =>
    (((contMDiff_fst.contMDiffOn (s := univ)).comp (N.strand_contMDiffOn r) fun _ _ =>
      mem_univ _).mono hI s hs).mdifferentiableWithinAt (by simp)
  have hu : ∀ s ∈ Icc a b, UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc a b) s := fun s hs =>
    ((uniqueDiffOn_Icc hab) s hs).uniqueMDiffWithinAt
  have hvel : ∀ s ∈ Icc a b, curveVelocity (N.strand r) s =
      ((mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) g (Icc a b) s (1 : ℝ), 0) :
        EuclideanSpace ℝ (Fin 2) × ℝ) := fun s hs => by
    have h1 : MDifferentiableWithinAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (N.strand r) (Icc 0 1) s :=
      ((N.strand_contMDiffOn r) s (hI hs)).mdifferentiableWithinAt (by simp)
    have h2 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun s => (g s, (0 : ℝ)))
        (Icc a b) s ((mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) g (Icc a b) s).prod 0) :=
      (hstr s hs).hasMFDerivWithinAt.prodMk (hasMFDerivWithinAt_const _ _ _)
    have e : mfderivWithin 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (N.strand r) (Icc a b) s =
        (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) g (Icc a b) s).prod 0 :=
      (HasMFDerivWithinAt.congr_of_eventuallyEq (f₁ := N.strand r) h2
        (eventually_nhdsWithin_of_forall fun u hu =>
        Prod.ext rfl (hslice u hu).1) (Prod.ext rfl (hslice s hs).1)).mfderivWithin (hu s hs)
    show mfderivWithin 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (N.strand r) (Icc 0 1) s (1 : ℝ) = _
    rw [← mfderivWithin_subset hI (hu s hs) h1, e]
    rfl
  have hγd : ∀ t ∈ Icc c d, HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (Φ ∘ γ) (Icc c d) t
      ((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ (γ t)).comp (fderiv ℝ γ t)) := fun t ht =>
    ((((hΦ _ (hγO ht)).contMDiffAt (hO.mem_nhds (hγO ht))).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp t (hγ t ht).1.hasFDerivAt.hasMFDerivAt).hasMFDerivWithinAt
  have hh : ∀ t ∈ Icc c d, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (Φ ∘ γ) (Icc c d) t (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ (γ t) (deriv γ t) := fun t ht => by
    rw [(hγd t ht).mfderivWithin ((uniqueDiffOn_Icc hcd) t ht).uniqueMDiffWithinAt]
    exact congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ (γ t)) (fderiv_apply_one_eq_deriv (f := γ) :)
  have hne : ∀ s ∈ Icc a b,
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) g (Icc a b) s (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) ≠ 0 :=
    fun s hs h0 => (N.framing_independent r s (hI hs)).ne_zero 0 (by
      show curveVelocity (N.strand r) s = 0
      rw [hvel s hs]
      exact Prod.ext h0 rfl)
  have hne' : ∀ t ∈ Icc c d, (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (Φ ∘ γ) (Icc c d) t (1 : ℝ) :
      EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun t ht h0 => (hγ t ht).2
    (hΦd _ (hγO ht) (((hh t ht).symm.trans h0).trans (map_zero _).symm))
  have hgi : InjOn g (Icc a b) := fun s hs s' hs' e =>
    (N.strand_injective r r s (hI hs) s' (hI hs')
      (Prod.ext e ((hslice s hs).1.trans (hslice s' hs').1.symm))).2
  have key : ∀ s ∈ Icc a b, ∃ t ∈ Icc c d, Φ (γ t) = g s ∧ N.RunsAlong r s Φ γ t := fun s hs => by
    obtain ⟨t, ht, he, x, hx, hv⟩ := Manifold.exists_pos_smul_of_image_eq hab hcd.le hstr hne hgi
      (fun t ht => (hγd t ht).mdifferentiableWithinAt) hne' hinj himg hstart hs
    refine ⟨t, ht, he, Prod.ext he.symm (hslice s hs).1, (hslice s hs).2, x, hx, ?_⟩
    rw [hvel s hs]
    exact Prod.ext (hv.trans (congrArg (x • ·) (hh t ht))) (mul_zero x).symm
  refine ⟨fun s hs => (key s hs).imp fun t h => ⟨h.1, h.2.2⟩, fun t ht => ?_⟩
  obtain ⟨s, hs, e⟩ := himg.superset (mem_image_of_mem _ ht)
  obtain ⟨t', ht', he, h⟩ := key s hs
  exact ⟨s, hs, hinj ht' ht (he.trans e) ▸ h⟩

/-- **A network shown by plane curves.**  If over `S` the ribbons run along the curves `γ i` at
the times `I i`, with their colours, and the coupons are rectangles, the figures are shown over
`S` by these curves and rectangles. -/
theorem isShownOver_of_runsAlong {S : Set X.carrier} {Φ : ℝ × ℝ → X.carrier} {h : X.carrier → ℝ}
    {ι : Type*} {γ : ι → ℝ → ℝ × ℝ} {I : ι → Set ℝ} {col : ι → C}
    {B : Set ((unitSquare → ℝ × ℝ) × Arrow C)}
    (hstrand : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 ∈ S →
      (N.strand r s).2 ^ 2 < h (N.strand r s).1 →
      ∃ i, ∃ t ∈ I i, N.colouring.ribbon r = col i ∧ N.RunsAlong r s Φ (γ i) t)
    (hcurve : ∀ i, ∀ t ∈ I i, Φ (γ i t) ∈ S ∧ 0 < h (Φ (γ i t)) ∧
      ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, N.colouring.ribbon r = col i ∧ N.RunsAlong r s Φ (γ i) t)
    (hplaque : ∀ c, (∀ q ∈ unitSquare, N.plaque c q ∉ S) ∨ (∀ q ∈ unitSquare, N.plaque c q ∈ S) ∧
      ∃ β ∈ B, β.2 = Arrow.mk (N.colouring.coupon c) ∧
        IsSameCoupon (fun q => Φ (β.1 q)) fun q : unitSquare => N.plaque c q)
    (hrect : ∀ β ∈ B, ∃ c, β.2 = Arrow.mk (N.colouring.coupon c) ∧
      (∀ q ∈ unitSquare, N.plaque c q ∈ S) ∧
        IsSameCoupon (fun q => Φ (β.1 q)) fun q : unitSquare => N.plaque c q) :
    IsShownOver S (N.strandFigure h, N.couponFigure) Φ (⋃ i, curveLines (γ i) (I i) (col i))
      B := by
  have hlift : ∀ {u u' : unitSquare → X.carrier}, IsSameCoupon u u' →
      IsSameCoupon (fun q => (u q, (0 : ℝ))) fun q => (u' q, (0 : ℝ)) :=
    fun ⟨ρ, hρ, hr⟩ => ⟨ρ, fun q => Prod.ext (hρ q) rfl, hr⟩
  have hfst : ∀ {u : unitSquare → X.carrier} {x : unitSquare → X.carrier × ℝ},
      IsSameCoupon (fun q => (u q, (0 : ℝ))) x → ∀ q, ∃ q', (x q).1 = u q' :=
    fun ⟨ρ, hρ, _⟩ q => ⟨ρ q, congrArg Prod.fst (hρ q)⟩
  let L : ι → ℝ → ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun i t =>
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ (γ i t)
  refine ⟨Set.ext fun z => ⟨?_, ?_⟩, Set.ext fun x => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨⟨r, s, hs, ht, a, ha, b, hb, c, rfl⟩, hS⟩
    obtain ⟨i, t, ht', hcol, he, hf, y, hy, hv⟩ := hstrand r s hs hS ht
    refine ⟨(γ i t, (a * y) • deriv (γ i) t, col i),
      mem_iUnion.2 ⟨i, t, ht', a * y, mul_pos ha hy, rfl⟩, b, hb, c / a, ?_⟩
    refine (congrArg (fun Y => (⟨_, _, _, Y⟩ : Σ x : X.carrier × ℝ, TangentSpace _ x ×
      TangentSpace _ x × C)) hcol).trans (figurePoint_ext he ?_ ?_)
    · rw [hv, smul_smul]
      exact Prod.ext ((L i t).map_smul (a * y) (deriv (γ i) t)).symm (mul_zero _)
    · rw [hv, hf, smul_smul]
      refine Prod.ext ?_ (by simp)
      show b • (0 : EuclideanSpace ℝ (Fin 2)) + (c * y) • L i t (deriv (γ i) t) =
        (c / a) • L i t ((a * y) • deriv (γ i) t)
      rw [smul_zero, zero_add, map_smul, smul_smul, ← _root_.mul_assoc, div_mul_cancel₀ _ ha.ne']
  · rintro ⟨e, he, β, hβ, c, rfl⟩
    obtain ⟨i, t, ht, a, ha, rfl⟩ := mem_iUnion.1 he
    obtain ⟨hS, hpos, r, s, hs, hcol, hpt, hf, y, hy, hv⟩ := hcurve i t ht
    refine ⟨⟨r, s, hs, ?_, a / y, div_pos ha hy, β, hβ, c * a / y, ?_⟩, hS⟩
    · rw [hpt]
      simpa using hpos
    · refine ((congrArg (fun Y => (⟨_, _, _, Y⟩ : Σ x : X.carrier × ℝ, TangentSpace _ x ×
        TangentSpace _ x × C)) hcol).trans (figurePoint_ext hpt ?_ ?_)).symm
      · rw [hv, smul_smul, div_mul_cancel₀ _ hy.ne']
        exact Prod.ext ((L i t).map_smul a (deriv (γ i) t)).symm (mul_zero _)
      · rw [hv, hf, smul_smul, div_mul_cancel₀ _ hy.ne']
        refine Prod.ext ?_ (by simp)
        show β • (0 : EuclideanSpace ℝ (Fin 2)) + (c * a) • L i t (deriv (γ i) t) =
          c • L i t (a • deriv (γ i) t)
        rw [smul_zero, zero_add, map_smul, smul_smul]
  · rintro ⟨⟨c, hc, hsame⟩, hS⟩
    rcases hplaque c with hout | ⟨-, β, hβ, harr, hβs⟩
    · obtain ⟨q', e⟩ := hfst hsame ⟨(0, 0), by simp [unitSquare]⟩
      exact absurd (e ▸ hS _) (hout q' q'.2)
    · exact ⟨β, hβ, hc.trans harr.symm, (hlift hβs).trans hsame⟩
  · rintro ⟨β, hβ, harr, hsame⟩
    obtain ⟨c, hc, hin, hs⟩ := hrect β hβ
    have h' := (hlift hs).symm.trans hsame
    exact ⟨⟨c, harr.trans hc, h'⟩, fun q =>
      let ⟨q', e⟩ := hfst h' q; e ▸ hin q' q'.2⟩
  · rintro x ⟨c, -, hsame⟩
    rcases hplaque c with hout | ⟨hin, -⟩
    · exact Or.inr fun q => let ⟨q', e⟩ := hfst hsame q; e ▸ hout q' q'.2
    · exact Or.inl fun q => let ⟨q', e⟩ := hfst hsame q; e ▸ hin q' q'.2

end Network

end DefectTQFT.FRS

end
