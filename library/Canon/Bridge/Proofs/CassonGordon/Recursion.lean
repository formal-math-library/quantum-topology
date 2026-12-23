/-
Spheres in the manifold of a weakly reducible splitting that is not reducible bound balls.
-/
import Canon.Bridge.Proofs.CassonGordon.Band
import Canon.Bridge.Proofs.CassonGordon.Collar
import Canon.Bridge.Proofs.CassonGordon.CutAndPaste
import Canon.Bridge.Proofs.CassonGordon.LayerBalls
import Canon.Bridge.Proofs.CassonGordon.Pairs
import Canon.Bridge.Proofs.CassonGordon.Spheres
import Canon.Bridge.Proofs.Waldhausen.Induction
import Canon.Bridge.Proofs.Waldhausen.SphereScars

/-!
# Balls in the layers below a minimal pair

An induction on the weight of the surface shows that a layer with free groups below, compressible
above, is reduced, has a complete system, or has only spheres that bound balls, when the spheres
of its two parts do.  For a minimal pair without inessential rims the surface cut along both
systems has only sphere components that bound balls, unless the layer reduces; so the spheres of
thin collars of it bound balls, the piece above it has no pair, the piece below it is a layer of
smaller weight, and spheres crossing it are cut along it.

## Main results

* `CassonGordon.resolvesBalls`
* `CassonGordon.ballsIn_univ_of_isWeaklyReducible`
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise Manifold3.Sweep WaldhausenSphere
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N] {h f₀ : N → ℝ}

/-- A layer with free groups below that is compressible above, whose first boundary injects and in
whose parts spheres bound balls, reduces, has a complete system, or has spheres bounding balls. -/
def ResolvesBalls (f₀ h : N → ℝ) : Prop :=
  IsLayer f₀ h (fun _ => 1) →
    (∀ x : {x // h x ≤ 0}, IsFreeGroup (FundamentalGroup {x // h x ≤ 0} x)) →
    InjectsIn f₀ (lower f₀ h) → InjectsIn f₀ {x | 0 ≤ f₀ x} →
    BallsIn {x | f₀ x < 0 ∧ 0 < h x} → BallsIn {x | h x < 0} →
    (∃ a : Band h, a.IsEssential ∧ a.IsNullIn (lower f₀ h)) →
    ReducesIn f₀ h ∨ HasCompleteSystem f₀ h ∨ BallsIn {x | f₀ x < 0}

/-- The surface cut along a minimal pair with essential rims has a thin band in which spheres
bound balls, unless the layer reduces. -/
theorem reducesIn_or_exists_band (o : Manifold.Orientation (𝓡 3) N)
    (hl : IsLayer f₀ h fun _ => 1) {P : SystemPair f₀ h} (C : PairCut P)
    (hE₁ : EssentialRims P.left) (hE₂ : EssentialRims P.right)
    (hA : BallsIn {x | f₀ x < 0 ∧ 0 < h x}) (hB : BallsIn {x | h x < 0}) :
    ReducesIn f₀ h ∨ ∃ δ > 0, BallsIn {x | |C.g x| < δ} := by
  refine or_iff_not_imp_left.2 fun hno =>
    exists_ballsIn_band o C.isCut_left'.contMDiff C.isCut_left'.regular fun x hx hsph => ?_
  rcases boundsSmoothBallIn_or_exists_caps hl C hA hB hx hsph with hb | ⟨⟨i, b, hi⟩, j, c, hj⟩
  · exact hb
  obtain ⟨φ⟩ := hsph
  obtain ⟨β, hβ, hβA, hβB⟩ := exists_band_of_mixed_sphere hl.contMDiff hl.regular P.left P.right
    C.disjoint_slabs C.isCut_left'.contMDiff C.isCut_left'.regular C.zeros_eq hx φ hi hj
    (hE₁ i) (hE₂ j)
  refine absurd ⟨β, hβ, hβA.mono ?_, hβB⟩ hno
  rintro y ⟨hy | hy, hy0⟩
  · exact ⟨le_of_not_gt fun hlt => (hl.pos_of_nonneg₀ y hlt.le).ne' hy, hy0⟩
  · exact ⟨(P.left_subset hy : f₀ y < 0).le, hy0⟩

/-- A minimal pair with essential rims whose first cut is compressible above reduces the layer or
makes its spheres bound balls, given the layers of smaller weight. -/
theorem reducesIn_or_ballsIn_of_cut (o : Manifold.Orientation (𝓡 3) N)
    (hl : IsLayer f₀ h fun _ => 1)
    (hfree : ∀ x : {x // h x ≤ 0}, IsFreeGroup (FundamentalGroup {x // h x ≤ 0} x))
    (h0 : InjectsIn f₀ (lower f₀ h)) (hout : InjectsIn f₀ {x | 0 ≤ f₀ x})
    (hA : BallsIn {x | f₀ x < 0 ∧ 0 < h x}) (hB : BallsIn {x | h x < 0})
    {P : SystemPair f₀ h} (hP : P.IsMinimal) (C : PairCut P) (hE₁ : EssentialRims P.left)
    (hE₂ : EssentialRims P.right) (a₁ : Band C.g₁) (ha₁ : a₁.IsEssential)
    (ha₁n : a₁.IsNullIn (lower f₀ C.g₁))
    (ih : ∀ f₁ h₁ : N → ℝ, (DiscSystem.empty h₁).weight < (DiscSystem.empty h).weight →
      ResolvesBalls f₁ h₁) :
    ReducesIn f₀ h ∨ BallsIn {x | f₀ x < 0} := by
  obtain ⟨e, he, hen, hec⟩ := P.exists_essential_rimBand hl.contMDiff hl.regular
  rcases C.reducesIn_or_essential hl e he hen hec with hred | ⟨e₁, he₁, he₁n, -⟩
  · exact Or.inl hred
  rcases reducesIn_or_essential_left hl C with hred | ⟨e₂, he₂, he₂n⟩
  · exact Or.inl hred
  obtain ⟨hf, hg⟩ := C.injectsIn_body_cut o hl hP h0 a₁ ha₁ ha₁n e₁ he₁ he₁n
  have habove := C.injectsIn_nonneg hl hf hg hout
  by_cases hbelow : InjectsIn C.g {x | C.g x ≤ 0}
  swap
  · exact Or.inl (C.reducesIn_of_resolves o hl hP hfree (fun f₁ h₁ _ => resolves o f₁ h₁)
      habove hbelow)
  rcases reducesIn_or_exists_band o hl C hE₁ hE₂ hA hB with hred | ⟨δ, hδ, hband⟩
  · exact Or.inl hred
  have hgc := C.isCut_left'.contMDiff.continuous
  -- the collar of the piece above
  obtain ⟨η₁, hη₁, hcol₁⟩ := exists_ballsIn_collar C.right' C.isCut_left.contMDiff.continuous.neg
    C.isCut_right' hδ (hband.mono fun x hx => by simpa using hx)
  obtain ⟨Ca, hCa⟩ := C.right'.exists_collar_le C.isCut_left.contMDiff.neg
    (regular_neg C.isCut_left.regular) C.isCut_right' hl.contMDiff₀.neg (regular_neg hl.regular₀)
    (f₂ := fun x => -f₀ x)
    (fun x hx => neg_pos.2 (not_le.1 fun hle => by linarith [(C.pos_of_nonneg hl hle).1])) hη₁
  obtain ⟨hbA, hbB⟩ := C.exists_bands_collar Ca a₁ ha₁ ha₁n e₁ he₁ he₁n
  have hupper : BallsIn {x | f₀ x < 0 ∧ 0 < C.g x} := by
    refine ballsIn_body (C.isLayer_collar Ca) (C.not_hasPair_collar Ca o hl hP) hbA hbB
      (hA.mono fun x hx => ⟨hx.1, C.isCut_left.pos_of_pos ?_⟩) (hcol₁.mono fun x hx => ?_)
    · have : 0 < -(-C.g₁ x + Ca.ε) := hx.2
      linarith [Ca.pos]
    · have : -(-C.g₁ x + Ca.ε) < 0 := hx.1
      exact ⟨neg_neg_of_pos hx.2, by linarith⟩
  -- the piece below
  obtain ⟨η₂, hη₂, hcol₂⟩ :=
    exists_ballsIn_collar C.left' C.isCut_right.contMDiff.continuous.neg C.isCut_left' hδ hband
  obtain ⟨Cb, hCb⟩ := C.left'.exists_collar_le C.isCut_right.contMDiff.neg
    (regular_neg C.isCut_right.regular) C.isCut_left' contMDiff_const
    (fun _ hx => absurd hx one_ne_zero) (f₂ := fun _ => 1) (fun _ _ => one_pos) hη₂
  have hlow : ReducesIn C.g Cb.fn ∨ HasCompleteSystem C.g Cb.fn ∨ BallsIn {x | C.g x < 0} := by
    refine ih _ _ (C.weight_collarLeft Cb ▸ P.right_lt) Cb.isLayer
      (C.isFreeGroup_collarLeft hl hfree Cb) Cb.injectsIn habove (hcol₂.mono fun x hx => ?_)
      (hB.mono fun x hx => ?_) ?_
    · have : 0 < -C.g₂ x + Cb.ε := hx.2
      exact ⟨hx.1, by linarith⟩
    · have : -C.g₂ x + Cb.ε < 0 := hx
      exact neg_pos.1 (C.isCut_right.pos_of_pos (by linarith [Cb.pos]))
    · obtain ⟨e', he'⟩ := Cb.exists_lowers e₂
      refine ⟨e', (Cb.isEssential_iff C.isCut_right.contMDiff.continuous.neg he').1 he₂, ?_⟩
      rw [Cb.isNullIn_lower_iff he', C.left'_discs]
      exact he₂n.mono subset_union_right
  rcases hlow with hres | hres | hlowB
  · exact Or.inl (C.reducesIn_of_lower o hl hP Cb (Or.inl hres))
  · exact Or.inl (C.reducesIn_of_lower o hl hP Cb (Or.inr hres))
  -- cut along the wall between them
  refine Or.inr fun Z hZ hZU => ?_
  have hin : ∀ x, C.g x ≤ 0 → f₀ x < 0 := fun x hx =>
    not_le.1 fun hle => (C.pos_of_nonneg hl hle).2.not_ge hx
  have hS : {x | x ∈ {x | f₀ x < 0} ∧ C.g x = 0} = {x | C.g x = 0} :=
    Set.ext fun x => ⟨fun hx => hx.2, fun hx => ⟨hin x (le_of_eq hx), hx⟩⟩
  refine boundsSmoothBallIn_of_cut (U := {x | f₀ x < 0}) (A := {x | f₀ x < 0 ∧ 0 < C.g x})
    (B := {x | C.g x < 0}) (V := {x | f₀ x < 0}) (W := univ) (φ := C.g)
    (isOpen_lt hl.contMDiff₀.continuous continuous_const)
    ((isOpen_lt hl.contMDiff₀.continuous continuous_const).inter (isOpen_lt continuous_const hgc))
    (isOpen_lt hgc continuous_const) (isOpen_lt hl.contMDiff₀.continuous continuous_const)
    (disjoint_left.2 fun x hx (hx' : C.g x < 0) => hx.2.not_gt hx')
    C.isCut_left'.contMDiff.contMDiffOn (fun x _ hx => C.isCut_left'.regular x hx) ?_
    (fun x hx => ⟨fun hx' => hx'.2, fun hx' => ⟨hx, hx'⟩⟩) (fun x _ => Iff.rfl) isOpen_univ
    ?_ ?_ hupper hlowB hZ hZU (subset_univ _)
  · ext x
    constructor
    · intro hx
      rcases lt_trichotomy (C.g x) 0 with h' | h' | h'
      exacts [Or.inl (Or.inr h'), Or.inr ⟨hx, h'⟩, Or.inl (Or.inl ⟨hx, h'⟩)]
    · rintro ((hx | hx) | hx)
      exacts [hx.1, hin x (le_of_lt hx), hx.1]
  all_goals rw [hS, inter_univ]
  · refine (habove.mono ?_).fillable
    rintro x (hx | hx)
    exacts [hx.2.le, hx.ge]
  · refine (hbelow.mono ?_).fillable
    rintro x (hx | hx)
    exacts [le_of_lt (show C.g x < 0 from hx), hx.le]

/-- **The induction on the weight.** -/
theorem resolvesBalls (o : Manifold.Orientation (𝓡 3) N) (f₀ h : N → ℝ) : ResolvesBalls f₀ h := by
  induction hn : (DiscSystem.empty h).weight using Nat.strong_induction_on generalizing f₀ h with
  | _ n ih =>
  intro hl hfree h0 hout hA hB ha
  by_cases hpair : Nonempty (SystemPair f₀ h)
  swap
  · -- without a pair a sphere moves into a part
    obtain ⟨a, hae, han⟩ := ha
    obtain ⟨d, hde, hdn⟩ := exists_band_of_free_nonpos o hl.contMDiff hl.regular hfree
      ⟨a.loop, hae⟩
    refine Or.inr (Or.inr ((ballsIn_body hl
      (fun hp => hpair (SystemPair.nonempty_of_hasPair hl hp)) ⟨a, hae, han⟩
      ⟨d, hde, hdn.mono fun x hx => ⟨hx, zero_le_one⟩⟩ hA
      (hB.mono fun x hx => hx.1)).mono fun x hx => ⟨hx, one_pos⟩))
  obtain ⟨P, hP, hPd, hE₁, hE₂⟩ := exists_minimal_essential hl hpair
  by_cases hex : ∃ (τ : Fin P.left.card → ℝ) (hτ : ∀ i, 0 < τ i)
      (hle : ∀ i, τ i ≤ P.left.height i) (g₁ : N → ℝ),
      (P.left.withHeights τ hτ hle).IsCut g₁ ∧
        ∃ a₁ : Band g₁, a₁.IsEssential ∧ a₁.IsNullIn (lower f₀ g₁)
  swap
  · exact Or.inr (Or.inl (P.hasCompleteSystem_of_not_exists_band hl hex))
  obtain ⟨τ, hτ, hle, g₁, hg₁, a₁, ha₁, ha₁n⟩ := hex
  obtain ⟨C, rfl⟩ := (P.thinLeft τ hτ hle).exists_pairCut hl.contMDiff hl.regular
    (hPd.mono_left (P.left.slabs_withHeights_subset (hle := hle))) hg₁
  exact (reducesIn_or_ballsIn_of_cut o hl hfree h0 hout hA hB (hP.thinLeft τ hτ hle) C hE₁ hE₂
    a₁ ha₁ ha₁n fun f₁ h₁ hw => ih _ (hn ▸ hw) f₁ h₁ rfl).imp_right Or.inr

/-- **The spheres of a weakly reducible free splitting that is not reducible bound balls**, when
those of its two sides do. -/
theorem ballsIn_univ_of_isWeaklyReducible (o : Manifold.Orientation (𝓡 3) N)
    (hh : IsFreeSplitting h) (hw : IsWeaklyReducible h) (hr : ¬IsReducible h)
    (hA : BallsIn {x | 0 < h x}) (hB : BallsIn {x | h x < 0}) : BallsIn (univ : Set N) := by
  set f₀ : N → ℝ := fun _ => -1
  have hl : IsLayer f₀ h fun _ => 1 :=
    ⟨contMDiff_const, hh.contMDiff, contMDiff_const, fun x hx => by norm_num [f₀] at hx, hh.regular,
      fun x hx => by norm_num at hx, fun x hx => by norm_num [f₀] at hx, fun _ _ => one_pos⟩
  have hf₀ : ∀ A : Set N, InjectsIn f₀ A := fun A F γ _ _ _ => by
    have h1 : f₀ (γ 1).1 = 0 := (γ 1).2
    norm_num [f₀] at h1
  have hno : ¬ReducesIn f₀ h := fun ⟨a, ha, haA, haB⟩ =>
    hr ⟨a, ha, haA.mono fun x hx => hx.2, haB⟩
  obtain ⟨P, hP, hPd, hE₁, hE₂⟩ := exists_minimal_essential hl
    (SystemPair.nonempty_of_hasPair hl (hasPair_const_iff.2 hw))
  obtain ⟨g₁, hg₁⟩ := P.left.exists_isCut hh.contMDiff hh.regular
  obtain ⟨C, rfl⟩ := P.exists_pairCut hh.contMDiff hh.regular hPd hg₁
  obtain ⟨e, he, hen, hec⟩ := P.exists_essential_rimBand hh.contMDiff hh.regular
  rcases C.reducesIn_or_essential hl e he hen hec with hred | ⟨e₁, he₁, -, -⟩
  · exact absurd hred hno
  obtain ⟨a₁, ha₁, ha₁n⟩ := exists_band_of_free o.toOther C.isCut_left.contMDiff
    C.isCut_left.regular
    (P.left.isFreeGroup_of_isCut hh.contMDiff hh.regular hh.isFreeGroup_nonneg C.isCut_left)
    ⟨e₁.loop, he₁⟩
  refine ((reducesIn_or_ballsIn_of_cut o hl hh.isFreeGroup_nonpos (hf₀ _) (hf₀ _)
    (hA.mono fun x hx => hx.2) hB hP C hE₁ hE₂ a₁ ha₁
    (ha₁n.mono fun x hx => ⟨by norm_num [f₀], hx⟩) fun f₁ h₁ _ =>
      resolvesBalls o f₁ h₁).resolve_left hno).mono fun x _ => by norm_num [f₀]

end CassonGordon
