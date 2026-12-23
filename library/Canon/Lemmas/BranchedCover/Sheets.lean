/-
The sheets of a double branched covering over pieces of the base, and their change across the
branch set.
-/
import Canon.Lemmas.BranchedCover.FlatChartLift
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Sheets over simply connected pieces

Over a simply connected piece of the base that misses the branch set a double branched covering
has two sheets, and sections over it that agree in one point are equal.  Around the branch set
the sheets change: of two sections over the upper and over the lower half of a small circle that
agree at one of the two common points, the values at the other common point differ.  Over a flat
chart the preimage of a round piece is round, as doubling the angle keeps the distance to the
axis.

## Main results

* `BranchedCover.exists_sheets_of_map`, `BranchedCover.exists_sheets`: the two sheets.
* `BranchedCover.sections_eqOn`: sections that agree in one point.
* `BranchedCover.FlatChart.sheet_change`: the change of the sheets across the branch set.
* `BranchedCover.FlatChart.exists_lift_polarDouble`: the round preimage.
-/

open Set Topology Manifold3

noncomputable section

namespace BranchedCover

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] {p : M → X} {B : Set X}

/-- A map of a simply connected, locally path-connected space off the branch set has two
lifts: two continuous maps over it with different values, which take all values over it. -/
theorem exists_sheets_of_map (h : IsDoubleBranchedCover p B) {A : Type*} [TopologicalSpace A]
    [SimplyConnectedSpace A] [LocallyPathConnectedSpace A] (f : C(A, X)) (hf : ∀ a, f a ∉ B) :
    ∃ s : Fin 2 → C(A, M), (∀ i x, p (s i x) = f x) ∧ (∀ x, s 0 x ≠ s 1 x) ∧
      ∀ y x, p y = f x → ∃ i, s i x = y := by
  classical
  have cov : IsCoveringMapOn p Bᶜ := fun x hx => (h.1 x hx).to_isEvenlyCovered_preimage
  obtain ⟨a⟩ : Nonempty A := inferInstance
  have hcard : Nat.card (p ⁻¹' {f a}) = Nat.card (Fin 2) := (h.1 _ (hf a)).natCard_fiber
  obtain ⟨⟨e⟩⟩ : Nonempty (Nonempty (p ⁻¹' {f a} ≃ Fin 2)) := by
    have : Finite (p ⁻¹' {f a}) := Nat.finite_of_card_ne_zero (by rw [hcard]; simp)
    exact ⟨⟨(Finite.equivFin _).trans (finCongr (by simpa using hcard))⟩⟩
  have hex : ∀ i : Fin 2, ∃! F : C(A, M), F a = (e.symm i : M) ∧ p ∘ F = f := fun i =>
    cov.existsUnique_continuousMap_lifts f (e.symm i).2 hf
  choose s hs huniq using hex
  have hp : ∀ i x, p (s i x) = f x := fun i x => congrFun (hs i).2 x
  -- two lifts equal in one point are equal
  have heq : ∀ i j x, s i x = s j x → i = j := by
    intro i j x hx
    have hq : IsCoveringMap (Bᶜ.restrictPreimage p) := isCoveringMap_restrictPreimage h
    have h1 := hq.eq_of_comp_eq
      (g₁ := fun z => (⟨s i z, by rw [mem_preimage, hp]; exact hf z⟩ : p ⁻¹' Bᶜ))
      (g₂ := fun z => ⟨s j z, by rw [mem_preimage, hp]; exact hf z⟩)
      ((s i).continuous.subtype_mk fun z => by rw [mem_preimage, hp]; exact hf z)
      ((s j).continuous.subtype_mk fun z => by rw [mem_preimage, hp]; exact hf z)
      (funext fun z => Subtype.ext ((hp i z).trans (hp j z).symm)) x (Subtype.ext hx)
    have h2 : s i a = s j a := congrArg Subtype.val (congrFun h1 a)
    rw [(hs i).1, (hs j).1] at h2
    exact e.symm.injective (Subtype.ext h2)
  refine ⟨s, hp, fun x hx => Fin.zero_ne_one (heq _ _ x hx), fun y x hy => ?_⟩
  by_contra hne
  push Not at hne
  have h3 : Nat.card (p ⁻¹' {f x}) = 2 := by simpa using (h.1 _ (hf x)).natCard_fiber
  have : Finite (p ⁻¹' {f x}) := Nat.finite_of_card_ne_zero (by omega)
  let g : Option (Fin 2) → p ⁻¹' {f x} := fun o =>
    o.elim ⟨y, hy⟩ fun i => ⟨s i x, hp i _⟩
  have hg : Function.Injective g := by
    rintro (_ | i) (_ | j) hij
    · rfl
    · exact absurd (congrArg Subtype.val hij).symm (hne j)
    · exact absurd (congrArg Subtype.val hij) (hne i)
    · exact congrArg some (heq i j _ (congrArg Subtype.val hij))
  have h4 := Nat.card_le_card_of_injective g hg
  rw [h3, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin] at h4
  omega

/-- Over a simply connected, locally path-connected piece of the base off the branch set there
are two sheets: two continuous sections with different values, which take all values over the
piece. -/
theorem exists_sheets (h : IsDoubleBranchedCover p B) (S : Set X) [SimplyConnectedSpace S]
    [LocallyPathConnectedSpace S] (hS : Disjoint S B) :
    ∃ s : Fin 2 → C(S, M), (∀ i x, p (s i x) = (x : X)) ∧ (∀ x, s 0 x ≠ s 1 x) ∧
      ∀ y, ∀ hy : p y ∈ S, ∃ i, s i ⟨p y, hy⟩ = y := by
  obtain ⟨s, hp, hne, hall⟩ := exists_sheets_of_map h ⟨Subtype.val, continuous_subtype_val⟩
    fun x : S => disjoint_left.1 hS x.2
  exact ⟨s, hp, hne, fun y hy => hall y ⟨p y, hy⟩ rfl⟩

/-- Two continuous sections over a preconnected set off the branch set which agree in one point
agree everywhere. -/
theorem sections_eqOn (h : IsDoubleBranchedCover p B) {S : Set X} (hS : IsPreconnected S)
    (hSB : Disjoint S B) {σ τ : X → M} (hσ : ContinuousOn σ S) (hτ : ContinuousOn τ S)
    (hσp : ∀ x ∈ S, p (σ x) = x) (hτp : ∀ x ∈ S, p (τ x) = x) {a : X} (ha : a ∈ S)
    (he : σ a = τ a) : EqOn σ τ S := by
  have hB : ∀ x ∈ S, x ∈ Bᶜ := fun x hx hxB => disjoint_left.1 hSB hx hxB
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS
  have h1 := (isCoveringMap_restrictPreimage h).eq_of_comp_eq
    (g₁ := fun z : S => (⟨σ z, by rw [mem_preimage, hσp _ z.2]; exact hB _ z.2⟩ : p ⁻¹' Bᶜ))
    (g₂ := fun z : S => ⟨τ z, by rw [mem_preimage, hτp _ z.2]; exact hB _ z.2⟩)
    (hσ.domRestrict.subtype_mk fun z => by
      show p (σ z) ∈ Bᶜ
      rw [hσp _ z.2]; exact hB _ z.2)
    (hτ.domRestrict.subtype_mk fun z => by
      show p (τ z) ∈ Bᶜ
      rw [hτp _ z.2]; exact hB _ z.2)
    (funext fun z => Subtype.ext ((hσp _ z.2).trans (hτp _ z.2).symm)) ⟨a, ha⟩ (Subtype.ext he)
  exact fun x hx => congrArg Subtype.val (congrFun h1 ⟨x, hx⟩)

/-- The point of a flat chart over the angle `θ` of its unit circle. -/
theorem FlatChart.continuous_arc (c : FlatChart X B) :
    Continuous fun θ : ℝ => (c.circlePt θ : X) :=
  continuous_subtype_val.comp c.continuous_circlePt

/-- **The sheets change across the branch set.**  Of two sections, one over the upper and one
over the lower half of the unit circle of a flat chart, the values at the angles `0` and `π`
agree at exactly one of the two. -/
theorem FlatChart.sheet_change (h : IsDoubleBranchedCover p B) (c : FlatChart X B)
    {σ τ : X → M} (hσ : ContinuousOn σ ((fun θ => (c.circlePt θ : X)) '' Icc 0 Real.pi))
    (hτ : ContinuousOn τ ((fun θ => (c.circlePt θ : X)) '' Icc (-Real.pi) 0))
    (hσp : ∀ θ ∈ Icc 0 Real.pi, p (σ (c.circlePt θ)) = c.circlePt θ)
    (hτp : ∀ θ ∈ Icc (-Real.pi) 0, p (τ (c.circlePt θ)) = c.circlePt θ) :
    σ (c.circlePt 0) = τ (c.circlePt 0) ↔ σ (c.circlePt Real.pi) ≠ τ (c.circlePt Real.pi) := by
  obtain ⟨c', hs, hc'⟩ := c.exists_lift h
  -- the complex coordinate of a lift, divided by the half angle, is a sign and so is constant
  have key : ∀ (φ : X → M) (a b : ℝ), a ≤ b →
      ContinuousOn φ ((fun θ => (c.circlePt θ : X)) '' Icc a b) →
      (∀ θ ∈ Icc a b, p (φ (c.circlePt θ)) = c.circlePt θ) →
      ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ θ ∈ Icc a b, ∃ hm : φ (c.circlePt θ) ∈ c'.source,
        c'.toHomeomorph ⟨φ (c.circlePt θ), hm⟩ = (ε * Complex.exp ((θ / 2 : ℝ) * Complex.I), 0) := by
    intro φ a b hab hφ hφp
    have hm : ∀ θ : Icc a b, φ (c.circlePt θ) ∈ c'.source := fun θ => by
      rw [hs, mem_preimage, hφp θ θ.2]
      exact (c.toHomeomorph.symm _).2
    let g : Icc a b → ℂ := fun θ => (c'.toHomeomorph ⟨φ (c.circlePt θ), hm θ⟩).1 *
      Complex.exp (-((θ : ℝ) / 2 : ℝ) * Complex.I)
    have hg : Continuous g := by
      refine (continuous_fst.comp (c'.toHomeomorph.continuous.comp ?_)).mul (by fun_prop)
      refine Continuous.subtype_mk ?_ _
      exact hφ.comp_continuous (c.continuous_arc.comp continuous_subtype_val)
        fun θ => mem_image_of_mem _ θ.2
    have hval : ∀ θ : Icc a b, (c'.toHomeomorph ⟨φ (c.circlePt θ), hm θ⟩).1 ^ 2 =
        Complex.exp ((θ : ℝ) * Complex.I) ∧ (c'.toHomeomorph ⟨φ (c.circlePt θ), hm θ⟩).2 = 0 := by
      intro θ
      have hy : p (φ (c.circlePt θ)) ∈ c.source := by
        rw [hφp θ θ.2]
        exact (c.toHomeomorph.symm _).2
      have h1 := hc' _ (hm θ) hy
      have h2 : c.toHomeomorph ⟨p (φ (c.circlePt θ)), hy⟩ =
          (Complex.exp ((θ : ℝ) * Complex.I), 0) := by
        rw [show (⟨p (φ (c.circlePt θ)), hy⟩ : c.source) =
          c.toHomeomorph.symm (Complex.exp ((θ : ℝ) * Complex.I), 0) from Subtype.ext (hφp θ θ.2),
          Homeomorph.apply_symm_apply]
      rw [h2] at h1
      exact ⟨(congrArg Prod.fst h1).symm, (congrArg Prod.snd h1).symm⟩
    have hsq : ∀ θ, g θ = 1 ∨ g θ = -1 := fun θ => by
      refine sq_eq_one_iff.1 ?_
      show (_ * _) ^ 2 = (1 : ℂ)
      rw [mul_pow, (hval θ).1, ← Complex.exp_nat_mul, ← Complex.exp_add]
      rw [← Complex.exp_zero]
      congr 1
      push_cast
      ring
    have : PreconnectedSpace (Icc a b) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
    have hmaps : MapsTo g univ ({1, -1} : Set ℂ) := fun θ _ => hsq θ
    have hconst : ∀ θ, g θ = g ⟨a, left_mem_Icc.2 hab⟩ := fun θ =>
      isPreconnected_univ.constant_of_mapsTo ((Set.toFinite _).isDiscrete) hg.continuousOn hmaps
        (mem_univ _) (mem_univ _)
    refine ⟨g ⟨a, left_mem_Icc.2 hab⟩, hsq _, fun θ hθ => ⟨hm ⟨θ, hθ⟩, ?_⟩⟩
    refine Prod.ext ?_ (hval ⟨θ, hθ⟩).2
    rw [← hconst ⟨θ, hθ⟩]
    show _ = _ * _ * _
    rw [mul_assoc, ← Complex.exp_add]
    norm_num
  obtain ⟨ε, hε, hεv⟩ := key σ 0 Real.pi Real.pi_pos.le hσ hσp
  obtain ⟨δ, hδ, hδv⟩ := key τ (-Real.pi) 0 (by linarith [Real.pi_pos]) hτ hτp
  obtain ⟨m₁, e₁⟩ := hεv 0 (left_mem_Icc.2 Real.pi_pos.le)
  obtain ⟨m₂, e₂⟩ := hδv 0 (right_mem_Icc.2 (by linarith [Real.pi_pos]))
  obtain ⟨m₃, e₃⟩ := hεv Real.pi (right_mem_Icc.2 Real.pi_pos.le)
  obtain ⟨m₄, e₄⟩ := hδv (-Real.pi) (left_mem_Icc.2 (by linarith [Real.pi_pos]))
  have hpi : c.circlePt (-Real.pi) = c.circlePt Real.pi := by
    refine Subtype.ext ?_
    simp only [FlatChart.circlePt]
    rw [show ((-Real.pi : ℝ) : ℂ) * Complex.I = -(Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have hI : Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) = Complex.I := by
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have hI' : Complex.exp ((-Real.pi / 2 : ℝ) * Complex.I) = -Complex.I := by
    rw [show ((-Real.pi / 2 : ℝ) : ℂ) * Complex.I = -((Real.pi / 2 : ℂ) * Complex.I) by
      push_cast; ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  have h0 : σ (c.circlePt 0) = τ (c.circlePt 0) ↔ ε = δ := by
    constructor
    · intro heq
      have h1 : (⟨σ (c.circlePt 0), m₁⟩ : c'.source) = ⟨τ (c.circlePt 0), m₂⟩ := Subtype.ext heq
      rw [h1, e₂] at e₁
      simpa using (congrArg Prod.fst e₁).symm
    · intro heq
      rw [heq, ← e₂] at e₁
      exact congrArg Subtype.val (c'.toHomeomorph.injective e₁)
  have hπ : σ (c.circlePt Real.pi) = τ (c.circlePt Real.pi) ↔ ε = -δ := by
    have m₄' : τ (c.circlePt Real.pi) ∈ c'.source := hpi ▸ m₄
    have e₄' : c'.toHomeomorph ⟨τ (c.circlePt Real.pi), m₄'⟩ = (δ * -Complex.I, 0) := by
      rw [← hI', ← e₄]
      congr 1
      exact Subtype.ext (congrArg (fun x : ↥Bᶜ => τ (x : X)) hpi.symm)
    rw [hI] at e₃
    constructor
    · intro heq
      have h1 : (⟨σ (c.circlePt Real.pi), m₃⟩ : c'.source) = ⟨τ (c.circlePt Real.pi), m₄'⟩ :=
        Subtype.ext heq
      rw [h1, e₄'] at e₃
      have h2 := congrArg Prod.fst e₃
      exact mul_right_cancel₀ Complex.I_ne_zero (by linear_combination -h2)
    · intro heq
      rw [heq, show (-δ * Complex.I, (0 : ℝ)) = (δ * -Complex.I, 0) by ring_nf, ← e₄'] at e₃
      exact congrArg Subtype.val (c'.toHomeomorph.injective e₃)
  rw [h0, ne_eq, hπ]
  rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> norm_num

/-- **Round pieces lift to round pieces.**  Over a flat chart the covering is, in suitable
coordinates, the map that doubles the angle and keeps the distance to the axis. -/
theorem FlatChart.exists_lift_polarDouble (h : IsDoubleBranchedCover p B) (c : FlatChart X B) :
    ∃ ν : ℂ × ℝ → M, IsOpenEmbedding ν ∧ range ν = p ⁻¹' c.source ∧
      ∀ q, p (ν q) = (c.toHomeomorph.symm (polarDouble q.1, q.2) : X) := by
  obtain ⟨c', hs, hc'⟩ := c.exists_lift h
  let Q : ℂ × ℝ ≃ₜ ℂ × ℝ := sqrtScale.prodCongr (Homeomorph.refl ℝ)
  refine ⟨fun q => (c'.toHomeomorph.symm (Q q) : M), ?_, ?_, fun q => ?_⟩
  · exact c'.isOpen_source.isOpenEmbedding_subtypeVal.comp
      (c'.toHomeomorph.symm.isOpenEmbedding.comp Q.isOpenEmbedding)
  · rw [← hs]
    ext y
    constructor
    · rintro ⟨q, rfl⟩
      exact (c'.toHomeomorph.symm (Q q)).2
    · exact fun hy => ⟨Q.symm (c'.toHomeomorph ⟨y, hy⟩), by simp⟩
  · have hy : p (c'.toHomeomorph.symm (Q q) : M) ∈ c.source :=
      hs.le (c'.toHomeomorph.symm (Q q)).2
    have h1 := hc' _ (c'.toHomeomorph.symm (Q q)).2 hy
    rw [Subtype.coe_eta, Homeomorph.apply_symm_apply] at h1
    have h2 : ((Q q).1 ^ 2, (Q q).2) = (polarDouble q.1, q.2) := by
      rw [polarDouble_eq_sq]
      rfl
    rw [h2] at h1
    have h3 := congrArg Subtype.val (congrArg c.toHomeomorph.symm h1)
    rw [Homeomorph.symm_apply_apply] at h3
    exact h3

end BranchedCover
