import Canon.Lemmas.BordismPresentation.StringNet.Surgery.StarShrink
import Canon.Lemmas.BordismPresentation.StringNet.Value.Congr
import Canon.Lemmas.BordismPresentation.StringNet.Value.Exists
import Canon.Lemmas.BordismPresentation.StringNet.Value.Unique

/-!
# Values in a disc and in a rectangle in it

Lines in general position cut a piece out of the square, four of them a parallelogram. If two
graphs agree outside a compact set inside the piece and every value of the first in the piece is
one of the second, the same holds in the square.

## Main results

* `BordismPresentation.StringNets.hasValue_transfer_of_cut`: one cut.
* `BordismPresentation.StringNets.exists_generic_cuts`: any number of cuts.
* `BordismPresentation.StringNets.exists_generic_parallelogram`, `exists_generic_rectangle`:
  parallelograms and rectangles.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold ComplexConjugate

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U₁ U₂ : Set S}
  {h : ℂ → S} {Q : Set ℂ} {n : ℂ} {b : ℝ}

/-- A value of both graphs makes every value of the first a value of the second. -/
theorem hasValue_transfer (hC : IsUnitCentral C) (G : ColouredGraph C σ U₁)
    (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q) {G' : GraphData C S} {L : List (Leg C)}
    {y : 𝟙_ C ⟶ legsObj L} (hv : HasValue G.toGraphData h Q L y) (hv' : HasValue G' h Q L y)
    {L' : List (Leg C)} {c : 𝟙_ C ⟶ legsObj L'} (hc : HasValue G.toGraphData h Q L' c) :
    HasValue G' h Q L' c :=
  (turned_of_hasValue hC G hd hQ hv hc).hasValue hv'

/-- **One cut**: if the graphs agree on the upper side and the values of the first on the lower
side are values of the second, the values on the piece are. -/
theorem hasValue_transfer_of_cut (hC : IsUnitCentral C) (G : ColouredGraph C σ U₁)
    (G' : ColouredGraph C σ U₂) (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q) (hn : n ≠ 0)
    (hl : ∃ m ∈ interior Q, (conj n * m).re = b)
    (hfr : ∀ z ∈ frontier Q, h z ∈ G.support → (conj n * z).re ≠ b)
    (hlo : IsTransverse G.toGraphData h (Q ∩ lowerSide n b))
    (hup : IsTransverse G.toGraphData h (Q ∩ upperSide n b)) {K : Set S} (hK : IsClosed K)
    (ha : G.toGraphData.AgreeOutside G'.toGraphData K)
    (hdis : Disjoint (h '' (Q ∩ upperSide n b)) K)
    (hlow : ∀ L c, HasValue G.toGraphData h (Q ∩ lowerSide n b) L c →
      HasValue G'.toGraphData h (Q ∩ lowerSide n b) L c)
    {L : List (Leg C)} {c : 𝟙_ C ⟶ legsObj L} (hc : HasValue G.toGraphData h Q L c) :
    HasValue G'.toGraphData h Q L c := by
  obtain ⟨L₁, c₁, h₁⟩ := exists_hasValue G hd (hQ.inter_lowerSide n b) hlo
  obtain ⟨L₂, c₂, h₂⟩ := exists_hasValue G hd (hQ.inter_upperSide n b) hup
  obtain ⟨V, X, W, a₁, a₂, hcut, t₁, t₂, hv⟩ :=
    exists_cut G hd hQ hn hl hfr (x₁ := ⟨L₁, c₁⟩) (x₂ := ⟨L₂, c₂⟩) h₁ h₂
  exact hasValue_transfer hC G hd hQ hv (hcut.hasValue_glue
    (hlow _ _ (t₁.hasValue h₁))
    (hasValue_of_agreeOutside hK ha (t₂.hasValue h₂) (hQ.inter_upperSide n b) hdis)) hc

/-- A real affine function of the plane is a line function with a constant. -/
theorem exists_normal (l : ℂ →ᵃ[ℝ] ℝ) :
    ∃ n : ℂ, (∀ z, (conj n * z).re = l z - l 0) ∧ (l.linear ≠ 0 → n ≠ 0) := by
  refine ⟨⟨l.linear 1, l.linear Complex.I⟩, fun z => ?_, fun hl e => hl ?_⟩
  · have e : l z = l.linear z + l 0 := by
      have := l.map_vadd 0 z
      rwa [vadd_eq_add, vadd_eq_add, add_zero] at this
    have e' : l.linear z = z.re * l.linear 1 + z.im * l.linear Complex.I := by
      rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
      congr 1
      simp [Complex.real_smul, Complex.re_add_im]
    rw [e, add_sub_cancel_right, e']
    simp [Complex.mul_re]
    ring
  · refine LinearMap.ext fun z => ?_
    have h1 : l.linear 1 = 0 := congrArg Complex.re e
    have h2 : l.linear Complex.I = 0 := congrArg Complex.im e
    rw [show z = z.re • (1 : ℂ) + z.im • Complex.I by simp [Complex.real_smul, Complex.re_add_im],
      map_add, map_smul, map_smul, h1, h2]
    simp

/-- **Cuts in general position.** Lines that miss finitely many points, with no two of them
through a common point of the graph, cut the square down to a piece that the graph meets in
general position, and values in it decide the values in the square for graphs that agree outside
it. -/
theorem exists_generic_cuts (hC : IsUnitCentral C) (G : ColouredGraph C σ U₁)
    (hd : IsEmbeddedDisc σ U h) {L₀ : List (Leg C)}
    (H : HasLegs G.toGraphData h unitSquare L₀) :
    ∃ Z : Set ℂ, Z.Finite ∧ ∀ ls : List (ℂ →ᵃ[ℝ] ℝ),
      (∀ l ∈ ls, l.linear ≠ 0 ∧ ∀ z ∈ Z, l z ≠ 0) →
      (∀ l ∈ ls, ∃ m ∈ openUnitSquare, l m = 0 ∧ ∀ l' ∈ ls, l' ≠ l → l' m < 0) →
      ls.Pairwise (fun l l' => l ≠ l' ∧
        ∀ z ∈ unitSquare, l z = 0 → l' z = 0 → h z ∉ G.support) →
      IsTransverse G.toGraphData h (unitSquare ∩ {z | ∀ l ∈ ls, l z ≤ 0}) ∧
      ∀ (G' : ColouredGraph C σ U₂) (K : Set ℂ), IsCompact K → K ⊆ unitSquare →
        (∀ z ∈ K, ∀ l ∈ ls, l z < 0) →
        G.toGraphData.AgreeOutside G'.toGraphData (h '' K) →
        (∀ L c, HasValue G.toGraphData h (unitSquare ∩ {z | ∀ l ∈ ls, l z ≤ 0}) L c →
          HasValue G'.toGraphData h (unitSquare ∩ {z | ∀ l ∈ ls, l z ≤ 0}) L c) →
        ∀ L c, HasValue G.toGraphData h unitSquare L c →
          HasValue G'.toGraphData h unitSquare L c := by
  obtain ⟨B₀, hB₀, hsides⟩ := exists_badPoints G hd
  have ht₀ := isTransverse_of_hasLegs G hd isPiece_unitSquare ⟨_, squareCentre_mem_interior⟩ H
  refine ⟨B₀ ∪ {z ∈ frontier unitSquare | h z ∈ G.support},
    hB₀.union (finite_frontier_support G hd isPiece_unitSquare ht₀), fun ls => ?_⟩
  induction ls with
  | nil =>
    intro _ _ _
    exact ⟨by simpa using ht₀, fun G' K _ _ _ _ hR => by simpa using hR⟩
  | cons l ls ih =>
    intro hZ hl hpair
    obtain ⟨hpair₀, hpair'⟩ := List.pairwise_cons.1 hpair
    obtain ⟨ht, htransfer⟩ := ih (fun l' hl' => hZ l' (List.mem_cons_of_mem _ hl'))
      (fun l' hl' => (hl l' (List.mem_cons_of_mem _ hl')).imp fun m hm =>
        ⟨hm.1, hm.2.1, fun l'' hl'' => hm.2.2 l'' (List.mem_cons_of_mem _ hl'')⟩) hpair'
    obtain ⟨hl0, hlZ⟩ := hZ l List.mem_cons_self
    obtain ⟨m, hmo, hlm, hm⟩ := hl l List.mem_cons_self
    obtain ⟨n, hn, hn0⟩ := exists_normal l
    set Q := unitSquare ∩ {z | ∀ l' ∈ ls, l' z ≤ 0} with hQdef
    have hQ : IsPiece Q := by
      refine ⟨isPiece_unitSquare.isClosed.inter ?_, isPiece_unitSquare.convex.inter ?_,
        inter_subset_left⟩
      · simp only [ofPred_forall]
        exact isClosed_biInter fun l' _ =>
          isClosed_le l'.continuous_of_finiteDimensional continuous_const
      · simp only [ofPred_forall]
        exact convex_iInter₂ fun l' _ => (convex_Iic (0 : ℝ)).affine_preimage l'
    have hint : ∀ z ∈ openUnitSquare, (∀ l' ∈ ls, l' z < 0) → z ∈ interior Q := fun z hz hlt => by
      refine mem_interior_iff_mem_nhds.2 ?_
      filter_upwards [isOpen_openUnitSquare.mem_nhds hz, (eventually_all_finite ls.finite_toSet).2
        fun l' hl' => l'.continuous_of_finiteDimensional.continuousAt.eventually
          (eventually_lt_nhds (hlt l' hl'))] with w hw hw'
      exact ⟨openUnitSquare_subset hw, fun l' hl' => (hw' l' hl').le⟩
    have hline : ∀ z, (conj n * z).re = -l 0 ↔ l z = 0 := fun z => by
      rw [hn]
      constructor <;> intro e <;> linarith
    have hlo : Q ∩ lowerSide n (-l 0) = unitSquare ∩ {z | ∀ l' ∈ l :: ls, l' z ≤ 0} := by
      ext z
      simp [hQdef, lowerSide, hn]
      tauto
    have hmi : ∃ m ∈ interior Q, (conj n * m).re = -l 0 :=
      ⟨m, hint m hmo fun l' hl' => hm l' (List.mem_cons_of_mem _ hl') (hpair₀ l' hl').1.symm,
        (hline m).2 hlm⟩
    have hfr : ∀ z ∈ frontier Q, h z ∈ G.support → (conj n * z).re ≠ -l 0 := by
      intro z hz hzs hzl
      rw [hline] at hzl
      by_cases hzf : z ∈ frontier unitSquare
      · exact hlZ z (.inr ⟨hzf, hzs⟩) hzl
      obtain ⟨hzq, hzls⟩ := hQ.frontier_subset hz
      have hzo : z ∈ openUnitSquare := by
        by_contra hzo
        exact hzf ⟨subset_closure hzq, interior_unitSquare ▸ hzo⟩
      obtain ⟨l', hl', hl'z⟩ : ∃ l' ∈ ls, ¬ l' z < 0 := by
        by_contra hne
        push Not at hne
        exact hz.2 (hint z hzo hne)
      exact (hpair₀ l' hl').2 z hzq hzl (le_antisymm (hzls l' hl') (not_lt.1 hl'z)) hzs
    obtain ⟨tlo, tup⟩ := hsides Q hQ ht n (-l 0) (hn0 hl0) hmi
      (fun z hz e => hlZ z (.inl hz) ((hline z).1 e)) hfr
    rw [← hlo]
    refine ⟨tlo, fun G' K hKc hKs hK ha hR => htransfer G' K hKc hKs
      (fun z hz l' hl' => hK z hz l' (List.mem_cons_of_mem _ hl')) ha fun L c hc => ?_⟩
    refine hasValue_transfer_of_cut hC G G' hd hQ (hn0 hl0) hmi hfr tlo tup
      (hKc.image_of_continuousOn ((continuousOn_disc hd).mono hKs)).isClosed ha ?_ hR hc
    rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    obtain rfl := hd.injOn (hKs hw) (hQ.subset hz.1) hwz
    have h1 : -l 0 ≤ (conj n * w).re := hz.2
    rw [hn] at h1
    linarith [hK w hw l List.mem_cons_self]

/-- **A parallelogram in general position.** In affine coordinates all but finitely many values of
the four sides give a parallelogram with no corner on the graph that the graph meets in general
position, and values in it decide the values in the square. -/
theorem exists_generic_parallelogram (hC : IsUnitCentral C) (G : ColouredGraph C σ U₁)
    (hd : IsEmbeddedDisc σ U h) {L₀ : List (Leg C)}
    (H : HasLegs G.toGraphData h unitSquare L₀) (A : ℂ ≃ᵃ[ℝ] ℂ) :
    ∃ B : Set ℝ, B.Finite ∧ ∀ x₀ x₁ y₀ y₁ : ℝ, x₀ ∉ B → x₁ ∉ B → y₀ ∉ B → y₁ ∉ B →
      x₀ < x₁ → y₀ < y₁ → A '' (Icc x₀ x₁ ×ℂ Icc y₀ y₁) ⊆ openUnitSquare →
      (∀ x ∈ ({x₀, x₁} : Set ℝ), ∀ y ∈ ({y₀, y₁} : Set ℝ), h (A ⟨x, y⟩) ∉ G.support) →
      IsTransverse G.toGraphData h (A '' (Icc x₀ x₁ ×ℂ Icc y₀ y₁)) ∧
      ∀ (G' : ColouredGraph C σ U₂) (K : Set ℂ), IsCompact K → K ⊆ Ioo x₀ x₁ ×ℂ Ioo y₀ y₁ →
        G.toGraphData.AgreeOutside G'.toGraphData (h '' (A '' K)) →
        (∀ L c, HasValue G.toGraphData h (A '' (Icc x₀ x₁ ×ℂ Icc y₀ y₁)) L c →
          HasValue G'.toGraphData h (A '' (Icc x₀ x₁ ×ℂ Icc y₀ y₁)) L c) →
        ∀ L c, HasValue G.toGraphData h unitSquare L c →
          HasValue G'.toGraphData h unitSquare L c := by
  obtain ⟨Z, hZ, hgen⟩ := exists_generic_cuts (U₂ := U₂) hC G hd H
  refine ⟨Complex.re '' (A.symm '' Z) ∪ Complex.im '' (A.symm '' Z),
    ((hZ.image _).image _).union ((hZ.image _).image _), ?_⟩
  intro x₀ x₁ y₀ y₁ hx₀ hx₁ hy₀ hy₁ hx hy hsub hcor
  let X : ℂ →ᵃ[ℝ] ℝ := Complex.reLm.toAffineMap.comp (A.symm : ℂ →ᵃ[ℝ] ℂ)
  let Y : ℂ →ᵃ[ℝ] ℝ := Complex.imLm.toAffineMap.comp (A.symm : ℂ →ᵃ[ℝ] ℂ)
  let l₁ : ℂ →ᵃ[ℝ] ℝ := AffineMap.const ℝ ℂ x₀ - X
  let l₂ : ℂ →ᵃ[ℝ] ℝ := X - AffineMap.const ℝ ℂ x₁
  let l₃ : ℂ →ᵃ[ℝ] ℝ := AffineMap.const ℝ ℂ y₀ - Y
  let l₄ : ℂ →ᵃ[ℝ] ℝ := Y - AffineMap.const ℝ ℂ y₁
  have hl : ∀ w, l₁ (A w) = x₀ - w.re ∧ l₂ (A w) = w.re - x₁ ∧ l₃ (A w) = y₀ - w.im ∧
      l₄ (A w) = w.im - y₁ := fun w => by simp [l₁, l₂, l₃, l₄, X, Y]
  have hmem : ∀ w, (∀ l ∈ [l₁, l₂, l₃, l₄], l (A w) ≤ 0) ↔ w ∈ Icc x₀ x₁ ×ℂ Icc y₀ y₁ := fun w => by
    simp [hl w, Complex.mem_reProdIm, and_assoc]
  have hR : unitSquare ∩ {z | ∀ l ∈ [l₁, l₂, l₃, l₄], l z ≤ 0} =
      A '' (Icc x₀ x₁ ×ℂ Icc y₀ y₁) := by
    ext z
    obtain ⟨w, rfl⟩ := A.surjective z
    exact ⟨fun h => mem_image_of_mem A ((hmem w).1 h.2), fun h =>
      ⟨openUnitSquare_subset (hsub h), (hmem w).2 (A.injective.mem_set_image.1 h)⟩⟩
  have hmid : ∀ {a b : ℝ}, a < b → (a + b) / 2 ∈ Ioo a b := fun {a b} h =>
    ⟨by linarith, by linarith⟩
  obtain ⟨hmx, hmx'⟩ := hmid hx
  obtain ⟨hmy, hmy'⟩ := hmid hy
  have hat : ∀ {x y}, x ∈ Icc x₀ x₁ → y ∈ Icc y₀ y₁ → A ⟨x, y⟩ ∈ openUnitSquare := fun hx hy =>
    hsub (mem_image_of_mem A ⟨hx, hy⟩)
  rw [← hR]
  refine (hgen [l₁, l₂, l₃, l₄] (fun l hl' => ?_) (fun l hl' => ?_) ?_).imp id
    fun htr G' K hKc hK ha hval => htr G' (A '' K)
      (hKc.image (A : ℂ →ᵃ[ℝ] ℂ).continuous_of_finiteDimensional) ?_ ?_ ha hval
  · simp only [mem_union, mem_image, not_or, not_exists, not_and] at hx₀ hx₁ hy₀ hy₁
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
    have hne : ∀ z ∈ Z, l₁ z ≠ 0 ∧ l₂ z ≠ 0 ∧ l₃ z ≠ 0 ∧ l₄ z ≠ 0 := fun z hz => by
      obtain ⟨w, rfl⟩ := A.surjective z
      obtain ⟨e1, e2, e3, e4⟩ := hl w
      have hw : ∃ x ∈ Z, A.symm x = w := ⟨_, hz, A.symm_apply_apply w⟩
      exact ⟨fun e => hx₀.1 w hw (by linarith),
        fun e => hx₁.1 w hw (by linarith),
        fun e => hy₀.2 w hw (by linarith),
        fun e => hy₁.2 w hw (by linarith)⟩
    refine ⟨fun e => ?_, fun z hz => ?_⟩
    · -- a line function takes two values
      have hconst : ∀ u u', l (A u) = l (A u') := fun u u' => by
        have := l.map_vadd (A u') (A u - A u')
        rwa [vadd_eq_add, vadd_eq_add, sub_add_cancel, e, LinearMap.zero_apply, zero_add] at this
      have h1 := hconst ⟨x₀, y₀⟩ ⟨x₁, y₁⟩
      obtain ⟨a1, a2, a3, a4⟩ := hl ⟨x₀, y₀⟩
      obtain ⟨b1, b2, b3, b4⟩ := hl ⟨x₁, y₁⟩
      rcases hl' with rfl | rfl | rfl | rfl <;> simp only at a1 a2 a3 a4 b1 b2 b3 b4 <;> linarith
    · obtain ⟨n1, n2, n3, n4⟩ := hne z hz
      rcases hl' with rfl | rfl | rfl | rfl <;> assumption
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
    have hval : ∀ w : ℂ, A w ∈ openUnitSquare → l (A w) = 0 →
        (∀ l' ∈ [l₁, l₂, l₃, l₄], l' ≠ l → l' (A w) < 0) →
        ∃ m ∈ openUnitSquare, l m = 0 ∧ ∀ l' ∈ [l₁, l₂, l₃, l₄], l' ≠ l → l' m < 0 :=
      fun w hw h0 hlt => ⟨A w, hw, h0, hlt⟩
    rcases hl' with rfl | rfl | rfl | rfl
    on_goal 1 =>
      refine hval ⟨x₀, (y₀ + y₁) / 2⟩ (hat ⟨le_rfl, hx.le⟩ ⟨hmy.le, hmy'.le⟩)
        (by rw [(hl _).1]; simp) fun l' hl' hne => ?_
    on_goal 2 =>
      refine hval ⟨x₁, (y₀ + y₁) / 2⟩ (hat ⟨hx.le, le_rfl⟩ ⟨hmy.le, hmy'.le⟩)
        (by rw [(hl _).2.1]; simp) fun l' hl' hne => ?_
    on_goal 3 =>
      refine hval ⟨(x₀ + x₁) / 2, y₀⟩ (hat ⟨hmx.le, hmx'.le⟩ ⟨le_rfl, hy.le⟩)
        (by rw [(hl _).2.2.1]; simp) fun l' hl' hne => ?_
    on_goal 4 =>
      refine hval ⟨(x₀ + x₁) / 2, y₁⟩ (hat ⟨hmx.le, hmx'.le⟩ ⟨hy.le, le_rfl⟩)
        (by rw [(hl _).2.2.2]; simp) fun l' hl' hne => ?_
    all_goals
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
      rcases hl' with rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hne | (simp only [hl]; linarith)
  · have hfun : ∀ {l l' : ℂ →ᵃ[ℝ] ℝ} (w : ℂ), l (A w) ≠ l' (A w) → l ≠ l' := fun w hw e =>
      hw (e ▸ rfl)
    have hcorner : ∀ {l l' : ℂ →ᵃ[ℝ] ℝ}, (∀ w : ℂ, l (A w) = 0 → l' (A w) = 0 →
        ∃ x ∈ ({x₀, x₁} : Set ℝ), ∃ y ∈ ({y₀, y₁} : Set ℝ), w = ⟨x, y⟩) →
        ∀ z ∈ unitSquare, l z = 0 → l' z = 0 → h z ∉ G.support := fun H z _ h1 h2 => by
      obtain ⟨w, rfl⟩ := A.surjective z
      obtain ⟨x, hx, y, hy, rfl⟩ := H w h1 h2
      exact hcor x hx y hy
    let c : ℂ := ⟨(x₀ + x₁) / 2, y₀⟩
    let d : ℂ := ⟨x₀, (y₀ + y₁) / 2⟩
    let d' : ℂ := ⟨x₁, (y₀ + y₁) / 2⟩
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
    refine ⟨⟨⟨hfun d ?_, ?_⟩, ⟨hfun d ?_, hcorner fun w h1 h2 => ⟨x₀, .inl rfl, y₀, .inl rfl, ?_⟩⟩,
        hfun d ?_, hcorner fun w h1 h2 => ⟨x₀, .inl rfl, y₁, .inr rfl, ?_⟩⟩,
      ⟨⟨hfun c ?_, hcorner fun w h1 h2 => ⟨x₁, .inr rfl, y₀, .inl rfl, ?_⟩⟩,
        hfun d' ?_, hcorner fun w h1 h2 => ⟨x₁, .inr rfl, y₁, .inr rfl, ?_⟩⟩,
      hfun c ?_, ?_⟩
    all_goals first
      | (simp only [hl, c, d, d']; intro e; linarith)
      | (obtain ⟨e1, e2, e3, e4⟩ := hl w
         exact Complex.ext (by simp only; linarith) (by simp only; linarith))
      | (intro z _ h1 h2
         obtain ⟨w, rfl⟩ := A.surjective z
         simp only [hl] at h1 h2
         linarith)
  · rintro _ ⟨w, hw, rfl⟩
    exact openUnitSquare_subset (hat (Ioo_subset_Icc_self (hK hw).1)
      (Ioo_subset_Icc_self (hK hw).2))
  · rintro _ ⟨w, hw, rfl⟩ l hl'
    obtain ⟨⟨w1, w2⟩, w3, w4⟩ := hK hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
    obtain ⟨e1, e2, e3, e4⟩ := hl w
    rcases hl' with rfl | rfl | rfl | rfl <;> linarith

/-- **A rectangle in general position.** All but finitely many values of the four sides give a
rectangle with no corner on the graph that the graph meets in general position, and values in it
decide the values in the square. -/
theorem exists_generic_rectangle (hC : IsUnitCentral C) (G : ColouredGraph C σ U₁)
    (hd : IsEmbeddedDisc σ U h) {L₀ : List (Leg C)}
    (H : HasLegs G.toGraphData h unitSquare L₀) :
    ∃ B : Set ℝ, B.Finite ∧ ∀ x₀ x₁ y₀ y₁ : ℝ, x₀ ∉ B → x₁ ∉ B → y₀ ∉ B → y₁ ∉ B →
      0 < x₀ → x₀ < x₁ → x₁ < 1 → 0 < y₀ → y₀ < y₁ → y₁ < 1 →
      (∀ x ∈ ({x₀, x₁} : Set ℝ), ∀ y ∈ ({y₀, y₁} : Set ℝ), h ⟨x, y⟩ ∉ G.support) →
      IsTransverse G.toGraphData h (Icc x₀ x₁ ×ℂ Icc y₀ y₁) ∧
      ∀ (G' : ColouredGraph C σ U₂) (K : Set ℂ), IsCompact K → K ⊆ Ioo x₀ x₁ ×ℂ Ioo y₀ y₁ →
        G.toGraphData.AgreeOutside G'.toGraphData (h '' K) →
        (∀ L c, HasValue G.toGraphData h (Icc x₀ x₁ ×ℂ Icc y₀ y₁) L c →
          HasValue G'.toGraphData h (Icc x₀ x₁ ×ℂ Icc y₀ y₁) L c) →
        ∀ L c, HasValue G.toGraphData h unitSquare L c →
          HasValue G'.toGraphData h unitSquare L c := by
  obtain ⟨B, hB, hgen⟩ := exists_generic_parallelogram (U₂ := U₂) hC G hd H (AffineEquiv.refl ℝ ℂ)
  refine ⟨B, hB, fun x₀ x₁ y₀ y₁ h1 h2 h3 h4 a₀ a₁ a₂ b₀ b₁ b₂ hcor => ?_⟩
  simpa using hgen x₀ x₁ y₀ y₁ h1 h2 h3 h4 a₁ b₁ (fun z hz => by
    simp only [AffineEquiv.coe_refl, image_id', id_eq] at hz ⊢
    exact ⟨⟨a₀.trans_le hz.1.1, hz.1.2.trans_lt a₂⟩, b₀.trans_le hz.2.1, hz.2.2.trans_lt b₂⟩)
    (by simpa using hcor)

end BordismPresentation.StringNets
