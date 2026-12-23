/-
The dots of all strands are jointly injective two below the lines.
-/
import Canon.Bridge.Proofs.LevineZemke.CodeKernel
import Canon.Bridge.Proofs.LevineZemke.SplitPullback
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.RecordCounts
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.Rows
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.ShellKernel
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.SplitComponents
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.StrandTransport
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.TopLine
import Canon.Lemmas.Manifold.SmoothIsotopyRefl

/-!
# Dots on the rows of cables

Let every component of the drawn link of a cable have a flat stretch.  A dot there is, up to a
scalar that is not zero, a split of a small circle followed by its reverse, and on homology this
acts as a multiple of the dot of the component.  So a class of the cable killed by the dots of
all strands is torsion where the dots on the code of the record are injective, and then it is
zero.  For `J(2, -3)` and the unknot, with framing `-1`, this holds two below the lines.

## Main results

* `Lasagna.Theory.IsKhRTwo.eq_zero_of_strandDot`: from the code of a record.
* `Lasagna.Theory.IsKhRTwo.eq_zero_of_strandDot_doubleTwist`: `J(2, -3)`.
* `Lasagna.Theory.IsKhRTwo.eq_zero_of_strandDot_unknot`: the unknot.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set Function KhovanovB

noncomputable section

namespace Lasagna

attribute [local instance] optionOrder

variable {F : Type} [Field F] [CharZero F] {A : Theory.{0} F 2}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube L}
  {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)}

/-- **Dots on all strands are jointly injective in a row** of a cable, if the dots at the arcs of
the code of every record of the cable are injective in the bidegree of the row over the rational
numbers. -/
theorem Theory.IsKhRTwo.eq_zero_of_strandDot (hA : A.IsKhRTwo) (hx : A.IsDot x)
    {k : (Fin 1 → ℕ) × (Fin 1 → ℕ)} {j : ℤ}
    (hcode : ∀ (X : DrawnRecord) (e : Fin X.frame.n ≃ Strand k)
      (Ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (K' : SphereLink),
      Manifold.IsSmoothlyIsotopicRefl Ξ → (cable T k).IsMappedTo Ξ K' →
      IsVerticalMirror K' X.link →
      (∀ a t, X.link.mirror.toSphere a t = Ξ (strandCurve T (e a) t)) →
      ∀ d N : ℤ, d = ((Finset.univ.filter fun c =>
          X.diagram.toCode.1.sign X.diagram.toCode.2 c = -1).card : ℤ) →
        N = -j - ((X.diagram.numNegative : ℤ) - X.diagram.numPositive) -
          ((Finset.univ.filter fun c =>
            X.diagram.toCode.1.sign X.diagram.toCode.2 c = 1).card : ℤ) +
          2 * ((Finset.univ.filter fun c =>
            X.diagram.toCode.1.sign X.diagram.toCode.2 c = -1).card : ℤ) →
      ∀ z ∈ bracketPiece ℚ X.diagram.toCode.1 d N, differential ℚ X.diagram.toCode.1 z = 0 →
        (∀ a : X.diagram.toCode.1.Edge, ∃ u ∈ bracketPiece ℚ X.diagram.toCode.1 (d - 1) (N - 2),
          differential ℚ X.diagram.toCode.1 u = basepointMap ℚ X.diagram.toCode.1 a z) →
        ∃ u ∈ bracketPiece ℚ X.diagram.toCode.1 (d - 1) N,
          differential ℚ X.diagram.toCode.1 u = z)
    {u : ⨁ d, A.space (cable T k) d} (hu : u ∈ A.cableRow T k j)
    (hdot : ∀ a : Strand k, A.strandDot T a x u = 0) : u = 0 := by
  classical
  obtain ⟨v, rfl⟩ := hu
  -- a record with a flat stretch on every component
  obtain ⟨X₀, e₀, Ξ₀, K₀, hΞ₀, hmap₀, hmir₀, hcurve₀⟩ := exists_record_carried_cable T k
  obtain ⟨X, Ξ₁, K', σ, hΞ₁, hmap₁, hmir, hcurve₁, hflat⟩ := Saddle.exists_flat_strands X₀ hmir₀
  let Ξ := Ξ₀.trans Ξ₁
  let e : Fin X.frame.n ≃ Strand k := σ.symm.trans e₀
  have hΞ : Manifold.IsSmoothlyIsotopicRefl Ξ := hΞ₀.trans hΞ₁
  have htan : ∀ v, tangentMap (𝓡 3) (𝓡 3) Ξ v =
      tangentMap (𝓡 3) (𝓡 3) Ξ₁ (tangentMap (𝓡 3) (𝓡 3) Ξ₀ v) := fun v =>
    tangentMap_comp_at v (Ξ₁.mdifferentiable (by simp) _) (Ξ₀.mdifferentiable (by simp) _)
  have hmap : (cable T k).IsMappedTo Ξ K' := by
    constructor
    · rw [← hmap₁.1, ← hmap₀.1, image_image]
      exact image_congr fun v _ => htan v
    · rw [← hmap₁.2, ← hmap₀.2, image_image]
      exact image_congr fun v _ => htan v
  have hcurve : ∀ a t, X.link.mirror.toSphere a t = Ξ (strandCurve T (e a) t) := fun a t => by
    obtain ⟨a, rfl⟩ := σ.surjective a
    rw [hcurve₁, hcurve₀]
    simp [Ξ, e]
  have hor := preserves_of_isotopicRefl hΞ
  let τ := fun d => (A.transport Ξ hor (cable T k) K' hmap d).toLinearMap
  -- the splits at the stretches
  have hsplit : ∀ i : Fin X.frame.n, ∃ (Y : DrawnRecord) (L' : SphereLink)
      (S : Knot.LinkCobordism X.link Y.link) (E : Diagram (fun _ : Unit => K') L')
      (E' : Diagram (fun _ : Unit => L') K') (g : SaddleGraph (Fin X.frame.n) (Fin Y.frame.n))
      (c : ℤ), IsVerticalMirror L' Y.link ∧ E.IsShellOf S ∧ E'.IsShellOf S.reverse ∧ c ≠ 0 ∧
        Knot.HasPullback ClarkMorrisonWalker.comparison X.frame Y.frame S g ∧
        g.pullback 1 = c • MvPolynomial.X i ∧
        A.totalMap E' (A.totalMap E (DirectSum.of (fun q => A.space K' q) (0, j) (τ _ v))) = 0 := by
    intro i
    obtain ⟨_, δ, hδ, hflat⟩ := hflat i
    obtain ⟨U, P, h, hU, hsq, hP, hinj, hd, hax, hlev, s, hs⟩ :=
      Saddle.exists_flat_stretch X.frame.isProjectionOf hmir hδ hflat
    obtain ⟨Y, M, L', S, E₀, D₁, D₂, C, F₀, c, hL', ht, hMt, hmove, hEc, hc₁, hrib, hbot, hχ,
      hS₁, hS₂, hCb, hCc, hCn, hF₀, ⟨t, ht0, hcentre⟩, hc0, hcomp⟩ :=
      hA.exists_dotMap_eq_smul_comp hx hmir hU hsq hP hinj hd hax hlev
    obtain ⟨D, y₀, hD, hy₀⟩ := Saddle.exists_split_radiusSaddle hmove
      (fun w h1 h2 => hsq ⟨abs_le.1 (h1.trans one_le_two), abs_le.1 (h2.trans (by norm_num))⟩)
      hEc hc₁ hS₁
    obtain ⟨kf, l, hk, hkl, hfree, hcon, hconl⟩ :=
      Saddle.exists_split_components hmir hL' ht hsq hP hinj hax hlev hMt hEc hc₁ hS₁ ⟨s, hs⟩
    obtain ⟨g, cg, hcg, hpull, hone⟩ := Knot.exists_pullback_eq_smul_X_of_split hrib hbot
      (Diagram.IsShellOf.hasRibbonHeight_reverse hD hy₀)
      (Diagram.IsShellOf.meetsBottom_reverse hD hy₀) hχ hk hkl
      (Y.frame.strand_ne_of_forall_sameParam hfree) hcon hconl
    refine ⟨Y, L', S, D₁, D₂, g, cg, hL', hS₁, hS₂, hcg, hpull, hone, ?_⟩
    have key := LinearMap.congr_fun (A.dotMap_comp_transport (e i) hΞ hor hmap C
      (r := 1 / 4) (by constructor <;> norm_num) hCb hCc hCn hF₀
      ⟨t, ht0, s, by rw [hcentre, hs, hcurve i s]⟩ x)
      (DirectSum.lof F _ (fun d => A.space (cable T k) d) (0, j) v)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hdot (e i), map_zero, DirectSum.lmap_lof,
      hcomp, LinearMap.smul_apply, LinearMap.comp_apply] at key
    exact (smul_eq_zero.1 key).resolve_left hc0
  choose Y L' S E E' g c hL' hE hE' hc hpull hone hzero using hsplit
  let so : StateOrders := fun Z => LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _)
  have hw := hA.eq_zero_of_shells so hmir Y L' hL' S E E' hE hE' (p := (0, j))
    (fun y hy hy' => ClarkMorrisonWalker.exists_smul_eq_zero_of_pullbacks (F := X.frame) hy
      (fun i => ⟨_, (Y i).frame, S i, g i, c i, _, _, hc i, hpull i, hone i,
        DrawnRecord.isIntegralValue_value so (S i),
        DrawnRecord.isIntegralValue_value so (S i).reverse, hy' i⟩)
      fun z hz hdz hdots => ClarkMorrisonWalker.exists_smul_mem_range_of_componentPoints X.frame
        rfl rfl (hcode X e Ξ K' hΞ hmap hmir hcurve _ _ rfl rfl) hz hdz hdots)
    hzero
  rw [(A.transport Ξ hor (cable T k) K' hmap (0, j)).map_eq_zero_iff.1 hw, map_zero]

/-- The two numbers of strands of a cable of class `±1` differ by one. -/
theorem exists_strands_of_class {α : Fin 1 → ℤ} (hα : α 0 = 1 ∨ α 0 = -1) (k : Multiplicity α) :
    ∃ r : ℕ, cableSize k.1 = 2 * r + 1 ∧
      (k.1.1 0 = r ∧ k.1.2 0 = r + 1 ∨ k.1.1 0 = r + 1 ∧ k.1.2 0 = r) := by
  have h := k.2 0
  simp only [cableSize]
  rcases hα with hα | hα
  · exact ⟨k.1.2 0, by omega, Or.inr ⟨by omega, rfl⟩⟩
  · exact ⟨k.1.1 0, by omega, Or.inl ⟨rfl, by omega⟩⟩

/-- **Dots on the cables of `J(2, -3)`** with framing `-1` are jointly injective two below the
lines. -/
theorem Theory.IsKhRTwo.eq_zero_of_strandDot_doubleTwist (hA : A.IsKhRTwo) (hx : A.IsDot x)
    (hK : Knot.IsDoubleTwist 2 (-3) L) (hT : (T.corePair 0).sphereLinkingNumber 0 1 = -1)
    {α : Fin 1 → ℤ} (hα : α 0 = 1 ∨ α 0 = -1) (k : Multiplicity α)
    {u : ⨁ d, A.space (cable T k.1) d} (hu : u ∈ A.cableRow T k.1 (cableSize k.1 + 3 - 2))
    (hdot : ∀ a : Strand k.1, A.strandDot T a x u = 0) : u = 0 := by
  obtain ⟨r, hr, hk⟩ := exists_strands_of_class hα k
  refine hA.eq_zero_of_strandDot hx
    (fun X e Ξ K' hΞ hmap hmir hcurve d N hd hN z hz hdz hdots => ?_) hu hdot
  obtain ⟨o, hP, hw⟩ := Kirby.ExoticTrace.exists_isDiagramOfSphere_kinkedMirror hK 6
  have hwr := numNegative_sub_numPositive_of_carried e hΞ hmap hmir hcurve hk hP
    (by rw [hw]; norm_num) hT
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 2 := ⟨N - 2, by ring⟩
  simp only [add_sub_cancel_right] at hdots
  exact exists_differential_eq_of_basepointMap_record_doubleTwist e hΞ hmap hmir hcurve hk ℚ hK
    hT id X.diagram.toCode.1.edgeComponent_surjective hd (by omega) hz hdz hdots

/-- **Dots on the cables of the unknot** with framing `-1` are jointly injective two below the
lines. -/
theorem Theory.IsKhRTwo.eq_zero_of_strandDot_unknot (hA : A.IsKhRTwo) (hx : A.IsDot x)
    (hL : L.IsotopicB Knot.unknot.toSphere) (hT : (T.corePair 0).sphereLinkingNumber 0 1 = -1)
    {α : Fin 1 → ℤ} (hα : α 0 = 1 ∨ α 0 = -1) (k : Multiplicity α)
    {u : ⨁ d, A.space (cable T k.1) d} (hu : u ∈ A.cableRow T k.1 (cableSize k.1 + 1 - 2))
    (hdot : ∀ a : Strand k.1, A.strandDot T a x u = 0) : u = 0 := by
  obtain ⟨r, hr, hk⟩ := exists_strands_of_class hα k
  refine hA.eq_zero_of_strandDot hx
    (fun X e Ξ K' hΞ hmap hmir hcurve d N hd hN z hz hdz hdots => ?_) hu hdot
  obtain ⟨o, hP, hw⟩ := Kirby.ExoticTrace.exists_isDiagramOfSphere_kinkCode hL
  have hwr := numNegative_sub_numPositive_of_carried e hΞ hmap hmir hcurve hk hP hw hT
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 2 := ⟨N - 2, by ring⟩
  simp only [add_sub_cancel_right] at hdots
  exact exists_differential_eq_of_basepointMap_record_unknot e hΞ hmap hmir hcurve hk ℚ hL
    hT id X.diagram.toCode.1.edgeComponent_surjective hd (by omega) hz hdz hdots

end Lasagna

end
