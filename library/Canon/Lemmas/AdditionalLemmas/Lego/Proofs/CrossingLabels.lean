/-
Labels of curves of a torus with two punctures which cross once.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.NearLabels
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.TorusCurves
import Canon.Lemmas.Links2.Proofs.Surface.MeetsOnce
import Canon.Surface.ConjugacyProblem.Proofs.Filled.Relative
import Canon.Surface.Wajnryb.Proofs.ChainsSmoothing

/-!
# Labels of curves which cross once

On a torus with two punctures two curves which cross once leave a disc with the punctures in it.
Off the two curves and off any compact set there is a curve round this disc, so two curves with a
label which both miss the crossing pair lie near a third one, and the product of the labels over a
curve near the pair depends on the pair alone.

## Main definitions

* `AdditionalLemmas.Lego.puncturedTorus P`: the torus without the points of `P`.

## Main results

* `AdditionalLemmas.Lego.exists_ring`: the curve round the disc.
* `AdditionalLemmas.Lego.exists_disjoint_of_near`: curves near a crossing pair can be moved off it.
* `AdditionalLemmas.Lego.nearLabel_mul_eq`: the label of a crossing pair.
-/

noncomputable section

open Metric Set Surface Topology SimpleGraph
open BordismPresentation.CurveComplex BordismPresentation.FlagWalks Published2.Links.TwoComplex
open Canon (SimpleClosedCurve ManifoldOrientation)
open scoped Manifold ContDiff

namespace AdditionalLemmas.Lego

/-- The torus without finitely many points. -/
abbrev puncturedTorus (P : Finset (standard 1)) : TopologicalSpace.Opens (standard 1) :=
  ⟨(↑P)ᶜ, P.finite_toSet.isClosed.isOpen_compl⟩

variable {P : Finset (standard 1)}

/-- **A ring round two curves which cross once.**  Off two curves of a torus with two punctures
which cross once and off a compact set there is an essential curve. -/
theorem exists_ring (hP : P.card = 2) {x z : SimpleClosedCurve (𝓡 2) (puncturedTorus P)}
    (hxz : x.MeetsOnce z) {K : Set (puncturedTorus P)} (hK : IsCompact K)
    (hKx : Disjoint K (x.range ∪ z.range)) :
    ∃ W : Set (puncturedTorus P),
      IsEssentialCurve W ∧ Disjoint W (x.range ∪ z.range) ∧ Disjoint W K := by
  have hS : IsOfType (standard 1) 1 0 0 := isOfType_standard_iff.2 rfl
  have := hS.compactSpace
  have hv : IsOpenEmbedding (Subtype.val : puncturedTorus P → standard 1) :=
    (puncturedTorus P).isOpen.isOpenEmbedding_subtypeVal
  have hxz' := (Published2.Links.MeetsOnce.crossOnce_of_isTransverse hxz.1 hxz.2).image hv
  let c : ℕ → Set (standard 1) := fun i => if i = 1 then Subtype.val '' x.range else
    Subtype.val '' z.range
  have hc : IsCurveChain fun i : Fin 2 => c (i + 1) := by
    refine ⟨fun i => ?_, fun i j hij => ?_, fun i j hij => absurd j.isLt (by omega)⟩
    · fin_cases i
      exacts [x.isSimpleClosedCurve_range.image hv.isEmbedding,
        z.isSimpleClosedCurve_range.image hv.isEmbedding]
    · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
      exact hxz'
  obtain ⟨e⟩ := IsCurveChain.nonempty_homeomorph_compl (g := 1) ⟨standardOrientation 1, hS⟩
    le_rfl hc
  set A : Set (standard 1) := ⋃ i ∈ Finset.Icc 1 (2 * 1), c i with hAdef
  have hA : A = Subtype.val '' (x.range ∪ z.range) := by
    rw [image_union, hAdef, show Finset.Icc 1 (2 * 1) = {1, 2} from rfl, Finset.set_biUnion_insert,
      Finset.set_biUnion_singleton]
    rfl
  have hAo : IsOpen Aᶜ := by
    rw [hA]
    exact ((x.isCompact_range.union z.isCompact_range).image hv.continuous).isClosed.isOpen_compl
  let φ : ℂ → standard 1 := fun u => e u
  have hφ : IsOpenEmbedding φ := hAo.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  have hφr : range φ = Aᶜ := by
    rw [show φ = Subtype.val ∘ e from rfl, e.surjective.range_comp, Subtype.range_val]
  -- a large disc of the plane
  have hK' : IsCompact (Subtype.val '' K ∪ ↑P) :=
    (hK.image hv.continuous).union P.finite_toSet.isCompact
  have hKA : Subtype.val '' K ∪ ↑P ⊆ range φ := by
    rw [hφr, hA, subset_compl_iff_disjoint_right, disjoint_union_left,
      disjoint_image_iff Subtype.val_injective]
    refine ⟨hKx, disjoint_left.2 ?_⟩
    rintro _ hyP ⟨y, -, rfl⟩
    exact y.2 hyP
  obtain ⟨R, hR, hKR⟩ := ((hφ.isEmbedding.isInducing.isCompact_preimage_iff hKA).2
    hK').isBounded.subset_ball_lt 0 0
  have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  let ψ : ℂ → standard 1 := fun u => φ (R * u)
  have hψ : IsOpenEmbedding ψ := hφ.comp (Homeomorph.mulLeft₀ (R : ℂ) hR').isOpenEmbedding
  have hKψ : Subtype.val '' K ∪ ↑P ⊆ ψ '' ball 0 1 := fun y hy => by
    obtain ⟨u, rfl⟩ := hKA hy
    have hu := mem_ball_zero_iff.1 (hKR hy)
    refine ⟨u / R, ?_, congrArg φ (mul_div_cancel₀ u hR')⟩
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_lt_one hR]
    exact hu
  refine ⟨_, isEssentialCurve_edge hS hP hψ (subset_union_right.trans hKψ), ?_, ?_⟩
  · refine disjoint_left.2 fun y ⟨u, _, hu⟩ hy => ?_
    have : (y : standard 1) ∈ Aᶜ := hφr ▸ hu ▸ mem_range_self (R * u : ℂ)
    exact this (hA ▸ mem_image_of_mem _ hy)
  · refine disjoint_left.2 fun y ⟨u, hu1, hu⟩ hy => ?_
    obtain ⟨v, hv1, hv⟩ := hKψ (.inl (mem_image_of_mem _ hy))
    exact disjoint_left.1 sphere_disjoint_ball hu1 (hψ.injective (hv.trans hu.symm) ▸ hv1)

/-- Curves which cross once are in minimal position. -/
theorem isMinimalWith_of_meetsOnce {F : Type} [TopologicalSpace F] [T2Space F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] [ConnectedSpace F]
    (o : ManifoldOrientation (𝓡 2) F) {x z : SimpleClosedCurve (𝓡 2) F} (h : x.MeetsOnce z) :
    x.IsMinimalWith z ∧ z.IsMinimalWith x := by
  obtain ⟨E, _, p, hp, hps, _, _⟩ := exists_covering (F := F)
  refine (SimpleClosedCurve.isMinimalWith_or_exists_return o h.1 hp hps).resolve_right ?_
  rintro ⟨β, A, φ₀, φ₁, u, v, hβ, hA, hφ, hφ', -, hu, hv⟩
  obtain ⟨q, hq⟩ := ncard_eq_one.1 h.2
  have key : ∀ {φ w}, A w = β φ → z φ = q := fun {φ w} e =>
    mem_singleton_iff.1 (hq ▸ ⟨⟨w, by rw [← hβ, ← e, hA]⟩, φ, rfl⟩)
  obtain ⟨n, hn⟩ := z.injective_mod φ₀ φ₁ ((key hu).trans (key hv).symm)
  have h1 : (0 : ℝ) < n ∧ (n : ℝ) < 1 := ⟨by linarith, by linarith⟩
  have h2 : (0 : ℤ) < n := by exact_mod_cast h1.1
  have h3 : n < (1 : ℤ) := by exact_mod_cast h1.2
  omega

variable [CompactSpace (standard 1)] [ConnectedSpace (puncturedTorus P)]

/-- **Curves near two curves which cross once.**  A curve whose class is near two curves which
cross once is isotopic to a curve off both. -/
theorem exists_disjoint_of_near {x z : SimpleClosedCurve (𝓡 2) (puncturedTorus P)}
    (hxz : x.MeetsOnce z) (hx : IsEssentialCurve x.range) (hz : IsEssentialCurve z.range)
    {C : {C : Set (puncturedTorus P) // IsEssentialCurve C}}
    (hCx : Near (curveGraph (puncturedTorus P)) (classOf C) (classOf ⟨x.range, hx⟩))
    (hCz : Near (curveGraph (puncturedTorus P)) (classOf C) (classOf ⟨z.range, hz⟩)) :
    ∃ D : {C : Set (puncturedTorus P) // IsEssentialCurve C}, classOf D = classOf C ∧
      Disjoint D.1 (x.range ∪ z.range) := by
  let o : ManifoldOrientation (𝓡 2) (puncturedTorus P) :=
    Manifold.Orientation.toOther ((standardOrientation 1).restrictOpens (puncturedTorus P))
  obtain ⟨c, -, -, hc, hCc, -⟩ := exists_push o C.2 isOpen_univ (subset_univ _)
    (Fin.elim0 (α := SimpleClosedCurve (𝓡 2) (puncturedTorus P)))
  let d : Bool → SimpleClosedCurve (𝓡 2) (puncturedTorus P) := fun i => bif i then x else z
  have hd : SimpleClosedCurve.IsMinimalFamily d := by
    have hm := isMinimalWith_of_meetsOnce o hxz
    refine ⟨?_, ?_, ?_⟩
    · rintro (_ | _) (_ | _) h
      exacts [absurd rfl h, hxz.1.symm, hxz.1, absurd rfl h]
    · rintro (_ | _) (_ | _) h
      exacts [absurd rfl h, hm.2, hm.1, absurd rfl h]
    · rintro (_ | _) (_ | _) (_ | _) h h' h'' <;> contradiction
  obtain ⟨a, ha, hac, hmin⟩ := NormalSurfaces.Conjugacy.exists_homotopic_isMinimalWith o hd
    (c.not_loopHomotopic_const_of_not_boundsDisk o hc.2.1)
  obtain ⟨hae, hca⟩ := isEssentialCurve_of_isHomotopicTo o hc hac
  have hCa := hCc.trans hca
  have key : ∀ i (hi : IsEssentialCurve (d i).range),
      Near (curveGraph (puncturedTorus P)) (classOf C) (classOf ⟨(d i).range, hi⟩) →
        Disjoint a.range (d i).range := fun i hi hn => by
    by_contra h
    obtain ⟨ψ, hψ, hoff⟩ := exists_avoiding_of_near C.2 hn ⟨hi, rfl⟩ hCa
    exact not_isMinimalWith o (ha.transverse i) h hψ hoff (hmin i)
  exact ⟨⟨a.range, hae⟩, (EssentialCurveClass.mk_eq_mk_iff hae C.2).2 hCa.symm,
    disjoint_union_right.2 ⟨key true hx hCx, key false hz hCz⟩⟩

/-- **The label of two curves which cross once**: the product of the labels over a third curve does
not depend on the third one. -/
theorem nearLabel_mul_eq (hP : P.card = 2) {Γ : Type*} [Group Γ]
    {L : {C : Set (puncturedTorus P) // IsEssentialCurve C} →
      {C : Set (puncturedTorus P) // IsEssentialCurve C} → Γ}
    (hL : IsCocycle (curveComplex (puncturedTorus P)) L)
    {x z : SimpleClosedCurve (𝓡 2) (puncturedTorus P)} (hxz : x.MeetsOnce z)
    {X Z C D : {C : Set (puncturedTorus P) // IsEssentialCurve C}} (hX : X.1 = x.range)
    (hZ : Z.1 = z.range) (hXC : Near (curveGraph (puncturedTorus P)) (classOf X) (classOf C))
    (hCZ : Near (curveGraph (puncturedTorus P)) (classOf C) (classOf Z))
    (hXD : Near (curveGraph (puncturedTorus P)) (classOf X) (classOf D))
    (hDZ : Near (curveGraph (puncturedTorus P)) (classOf D) (classOf Z)) :
    nearLabel L X C * nearLabel L C Z = nearLabel L X D * nearLabel L D Z := by
  obtain ⟨X, hXe⟩ := X
  obtain ⟨Z, hZe⟩ := Z
  dsimp only at hX hZ
  subst hX hZ
  obtain ⟨c, hcC, hc⟩ := exists_disjoint_of_near hxz hXe hZe hXC.symm hCZ
  obtain ⟨d, hdD, hd⟩ := exists_disjoint_of_near hxz hXe hZe hXD.symm hDZ
  obtain ⟨W, hW, hWxz, hWcd⟩ := exists_ring hP hxz (K := c.1 ∪ d.1)
    (c.2.1.isCompact.union d.2.1.isCompact) (hc.union_left hd)
  have hn : ∀ {A B : {C : Set (puncturedTorus P) // IsEssentialCurve C}}, Disjoint A.1 B.1 →
      Near (curveGraph (puncturedTorus P)) (classOf A) (classOf B) := fun h =>
    near_classOf (literalGraph_adj_of_disjoint h)
  have hXW := hn (A := ⟨x.range, hXe⟩) (B := ⟨W, hW⟩) (disjoint_union_right.1 hWxz).1.symm
  have hWZ := hn (A := ⟨W, hW⟩) (B := ⟨z.range, hZe⟩) (disjoint_union_right.1 hWxz).2
  rw [nearLabel_mul_congr hL hXC hCZ hXW hWZ (hcC ▸ hn (disjoint_union_right.1 hWcd).1.symm),
    nearLabel_mul_congr hL hXD hDZ hXW hWZ (hdD ▸ hn (disjoint_union_right.1 hWcd).2.symm)]

end AdditionalLemmas.Lego
