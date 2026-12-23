import Canon.CobordismProgram.CalabiYau
import Canon.Lemmas.Bordism.Higher.BoxImage
import Canon.Lemmas.CobordismProgram.CalabiYau.EmptinessLift
import Mathlib.Topology.Order.IntermediateValue

/-!
# The middle of a cut circle

A circle of a round disc of tilt `c` meets the times `(t₀, t₁)` in the points `w` of the plane
with `c · w = t₀` and `|w|² = -t₁`: two of them when `t₀² < -|c|² t₁`, one when there is
equality.  The middle of a cut is submersive over its box, so over the whole box there are two.

## Main results

* `CobordismProgram.IsCircleCut.middle_two_points`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord Bundle Topology

noncomputable section

namespace CobordismProgram

variable {c : Fin 2 → ℝ} {t₀ q : ℝ}

/-- A line at distance less than the radius from the centre meets a circle in exactly two
points. -/
theorem exists_two_solutions (h : t₀ ^ 2 < (c 0 ^ 2 + c 1 ^ 2) * q) :
    ∃ w w' : Fin 2 → ℝ, w ≠ w' ∧ ∀ u : Fin 2 → ℝ,
      (c 0 * u 0 + c 1 * u 1 = t₀ ∧ u 0 ^ 2 + u 1 ^ 2 = q) ↔ u = w ∨ u = w' := by
  obtain ⟨r, hr⟩ : ∃ r, Real.sqrt ((c 0 ^ 2 + c 1 ^ 2) * q - t₀ ^ 2) = r := ⟨_, rfl⟩
  have hr2 : r ^ 2 = (c 0 ^ 2 + c 1 ^ 2) * q - t₀ ^ 2 := hr ▸ Real.sq_sqrt (by linarith)
  have hr0 : 0 < r := hr ▸ Real.sqrt_pos.2 (by linarith)
  have hD : c 0 ^ 2 + c 1 ^ 2 ≠ 0 := fun e => by
    rw [e, zero_mul] at h
    nlinarith [sq_nonneg t₀]
  refine ⟨![(t₀ * c 0 - r * c 1) / (c 0 ^ 2 + c 1 ^ 2), (t₀ * c 1 + r * c 0) / (c 0 ^ 2 + c 1 ^ 2)],
    ![(t₀ * c 0 + r * c 1) / (c 0 ^ 2 + c 1 ^ 2), (t₀ * c 1 - r * c 0) / (c 0 ^ 2 + c 1 ^ 2)],
    fun e => ?_, fun u => ⟨fun ⟨h₁, h₂⟩ => ?_, ?_⟩⟩
  · have e₀ := congrFun e 0
    have e₁ := congrFun e 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e₀ e₁
    field_simp at e₀ e₁
    refine hD ?_
    have h₀ : r * c 1 = 0 := by linarith
    have h₁ : r * c 0 = 0 := by linarith
    rw [(mul_eq_zero.1 h₀).resolve_left hr0.ne', (mul_eq_zero.1 h₁).resolve_left hr0.ne']
    ring
  · have hk : (c 0 * u 1 - c 1 * u 0) ^ 2 = r ^ 2 := by
      rw [hr2, ← h₁, ← h₂]
      ring
    refine (sq_eq_sq_iff_eq_or_eq_neg.1 hk).imp (fun hr' => ?_) fun hr' => ?_ <;>
      refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      rw [eq_div_iff hD]
    · linear_combination c 0 * h₁ - c 1 * hr'
    · linear_combination c 1 * h₁ + c 0 * hr'
    · linear_combination c 0 * h₁ - c 1 * hr'
    · linear_combination c 1 * h₁ + c 0 * hr'
  · rintro (rfl | rfl) <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      constructor <;> field_simp <;>
      first | ring1 | linear_combination (c 0 ^ 2 + c 1 ^ 2) * hr2

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {k : (roundDiscs E : SSet.{0}) _⦋0⦌}
  {T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌}

/-- Over every pair of times in the middle of a cut lie exactly two points of the circle. -/
theorem IsCircleCut.middle_two_points (h : IsCircleCut E k T)
    {t : Fin 2 → ℝ} {s : ExtSimplex 0}
    (ht : (t, s) ∈ boxFamily (((((oneDimensional E).obj (1 : ℕ)).map
      (Quiver.Hom.op (fun _ => SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 :
        zeroIndex 1 ⟶ fun _ => ⦋2⦌))).app _ T).1.1.1)) :
    ∃ y y' : ℕ → ℝ, y ≠ y' ∧ ∀ z : ℕ → ℝ,
      (z, t, s) ∈ GraphInf.support (EuclideanSpace ℝ (Fin 2)) E
        (((((oneDimensional E).obj (1 : ℕ)).map
          (Quiver.Hom.op (fun _ => SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 :
            zeroIndex 1 ⟶ fun _ => ⦋2⦌))).app _ T).1.1.2 (0 : Fin 1)) ↔ z = y ∨ z = y' := by
  have hne := h.exists_equator
  obtain ⟨hcomp, -⟩ := h
  let M := (((oneDimensional E).obj (1 : ℕ)).map
    (Quiver.Hom.op (fun _ => SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 :
      zeroIndex 1 ⟶ fun _ => ⦋2⦌))).app _ T
  let B := boxFamily M.1.1.1
  obtain ⟨v, c, x, b, ⟨N, -, hv⟩, hc, -, hiff⟩ := k.2.2 s
  rw [discFace_app E 0] at hcomp
  -- the outer ends of the intervals of the cut
  have hbox : ∀ u : Fin 2 → ℝ, (u, s) ∈ B →
      (-4 < u 0 ∧ u 0 < 4) ∧ -4 < u 1 ∧ u 1 < -2 := fun u hu => by
    have ha₀ : (T.1.1.1 0).a 0 s = -4 := (congrArg (fun p : StableStrTuple _ E 2 2 1 _ 0 =>
      (p.1.1 0).a 0 s) (congrArg Subtype.val hcomp)).trans (k.2.1 0 0 s).1
    have hb₀ : (T.1.1.1 0).b 2 s = 4 := (congrArg (fun p : StableStrTuple _ E 2 2 1 _ 0 =>
      (p.1.1 0).b 1 s) (congrArg Subtype.val hcomp)).trans (k.2.1 0 1 s).2
    have ha₁ : (T.1.1.1 1).a 0 s = -4 := (congrArg (fun p : StableStrTuple _ E 2 2 1 _ 0 =>
      (p.1.1 1).a 0 s) (congrArg Subtype.val hcomp)).trans (k.2.1 1 0 s).1
    have hb₁ : (T.1.1.1 1).b 0 s = -2 := (congrArg (fun p : StableStrTuple _ E 2 2 1 _ 0 =>
      (p.1.1 1).b 0 s) (congrArg Subtype.val hcomp)).trans (k.2.1 1 0 s).2
    exact ⟨⟨ha₀.symm.trans_lt (((T.1.1.1 0).a_mono 0 1 (by decide) s).trans_lt (hu 0).1),
      (hu 0).2.trans_le (((T.1.1.1 0).b_mono 1 2 (by decide) s).trans hb₀.le)⟩,
      ha₁.symm.trans_lt (hu 1).1, (hu 1).2.trans_eq hb₁⟩
  -- the points of the middle
  have hmem : ∀ (z : ℕ → ℝ) (u : Fin 2 → ℝ),
      (z, u, s) ∈ GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (M.1.1.2 (0 : Fin 1)) ↔
        (u, s) ∈ B ∧ ∃ w : Fin 2 → ℝ, z = w 0 • v 0 + w 1 • v 1 ∧
          c 0 * w 0 + c 1 * w 1 = u 0 ∧ w 0 ^ 2 + w 1 ^ 2 = -u 1 := fun z u => by
    have hG := congrArg (fun p : StableStrTuple (EuclideanSpace ℝ (Fin 2)) E 2 2 1 _ 0 =>
      p.1.2 (0 : Fin 1)) (congrArg Subtype.val hcomp)
    constructor
    · rintro ⟨g, ⟨hg, hgB⟩, e⟩
      have e' : g.1.1.2 = (u, s) := congrArg Prod.snd e
      replace hgB : (u, s) ∈ B := e' ▸ (hgB : g.1.1.2 ∈ B)
      refine ⟨hgB, ?_⟩
      obtain ⟨⟨h₀, h₀'⟩, h₁, h₁'⟩ := hbox u hgB
      have hfull := (Set.ext_iff.1 hG g).1 ⟨hg, by
        show g.1.1.2 ∈ boxFamily _
        rw [e']
        exact Fin.forall_fin_two.2
          ⟨⟨((T.1.1.1 0).a_mono 0 1 (by decide) s).trans_lt (hgB 0).1,
            (hgB 0).2.trans_le ((T.1.1.1 0).b_mono 1 2 (by decide) s)⟩, hgB 1⟩⟩
      obtain ⟨β, hk⟩ := Set.mem_iUnion.1 hfull.1
      obtain ⟨-, hk⟩ := Set.mem_iUnion.1 hk
      obtain rfl : β = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      obtain ⟨w, a, -, rfl⟩ := (hiff g (congrArg Prod.snd e')).1 hk
      exact ⟨w, (congrArg Prod.fst e).symm, congrFun (congrArg Prod.fst e') 0,
        neg_eq_iff_eq_neg.1 (congrFun (congrArg Prod.fst e') 1)⟩
    · rintro ⟨hu, w, rfl, hw₀, hw₁⟩
      obtain ⟨⟨h₀, h₀'⟩, h₁, h₁'⟩ := hbox u hu
      have e : ![c 0 * w 0 + c 1 * w 1, -(w 0 ^ 2 + w 1 ^ 2)] = u :=
        funext (Fin.forall_fin_two.2 ⟨hw₀, by simp [hw₁]⟩)
      let g := roundPoint E v c x b s w 0
      have hk : g ∈ k.1.1.1.2 (0 : Fin 1) := (hiff g rfl).2 ⟨w, 0, by linarith, rfl⟩
      have hT := (Set.ext_iff.1 hG g).2 ⟨Set.mem_iUnion.2 ⟨(0 : Fin 1),
        Set.mem_iUnion.2 ⟨rfl, hk⟩⟩, Fin.forall_fin_two.2
          ⟨⟨(k.2.1 0 0 s).1.trans_lt (by simpa [g, roundPoint, hw₀] using h₀),
            lt_of_lt_of_eq (b := (4 : ℝ)) (by simpa [g, roundPoint, hw₀] using h₀')
              (k.2.1 0 1 s).2.symm⟩,
            ⟨(k.2.1 1 0 s).1.trans_lt (by simpa [g, roundPoint, hw₁] using h₁),
            lt_of_lt_of_eq (b := (-2 : ℝ)) (by simpa [g, roundPoint, hw₁] using h₁')
              (k.2.1 1 0 s).2.symm⟩⟩⟩
      refine ⟨g, ⟨hT.1, ?_⟩, Prod.ext rfl (Prod.ext e rfl)⟩
      show (![c 0 * w 0 + c 1 * w 1, -(w 0 ^ 2 + w 1 ^ 2)], s) ∈ B
      rw [e]
      exact hu
  let f : (Fin 2 → ℝ) → ℝ := fun u => (c 0 ^ 2 + c 1 ^ 2) * -u 1 - u 0 ^ 2
  -- a point of the middle is no tangency
  have hpos : ∀ (u : Fin 2 → ℝ) (w : Fin 2 → ℝ), (u, s) ∈ B →
      c 0 * w 0 + c 1 * w 1 = u 0 → w 0 ^ 2 + w 1 ^ 2 = -u 1 → 0 < f u := by
    intro u w hu hw₀ hw₁
    have hf : ∀ (u' w' : Fin 2 → ℝ), c 0 * w' 0 + c 1 * w' 1 = u' 0 →
        w' 0 ^ 2 + w' 1 ^ 2 = -u' 1 → 0 ≤ f u' := fun u' w' e₀ e₁ => by
      show 0 ≤ (c 0 ^ 2 + c 1 ^ 2) * -u' 1 - u' 0 ^ 2
      rw [← e₀, ← e₁]
      nlinarith [sq_nonneg (c 0 * w' 1 - c 1 * w' 0)]
    refine (hf u w hw₀ hw₁).lt_of_ne fun h0 => ?_
    obtain ⟨⟨r, hr⟩, -⟩ := M.1.2
    obtain ⟨σ, hσI, hσG⟩ := hr (0 : Fin 1)
    obtain ⟨g, hg, he⟩ := (hmem _ u).2 ⟨hu, w, rfl, hw₀, hw₁⟩
    rw [← hσG] at hg
    obtain ⟨y, rfl⟩ := hg
    have ey : y.1.1.2 = (u, s) := congrArg Prod.snd he
    have hn := σ.toPBordSimplex.image_upperCoords_mem_nhds 0 (0 : Fin 1) (x := y.1.1) y.2.1
      (by rw [hσI, ey]; exact (hu 0).1.le) (by rw [hσI, ey]; exact (hu 0).2.le)
    let δ : ℝ → ({j : Fin 2 // 0 ≤ j} → ℝ) × ExtSimplex 0 := fun e =>
      upperCoords 0 (![u 0 + (if 0 ≤ u 0 then e else -e), u 1], s)
    have hδ : Continuous δ := by
      refine (continuous_upperCoords 0).comp (Continuous.prodMk (continuous_pi
        (Fin.forall_fin_two.2 ⟨?_, continuous_const⟩)) continuous_const)
      show Continuous fun e => u 0 + (if 0 ≤ u 0 then e else -e)
      split <;> fun_prop
    have hev : ∀ᶠ e in 𝓝 (0 : ℝ), δ e ∈
        (fun x : HigherBord.Total r 2 0 => upperCoords 0 x.2) '' σ.M := by
      refine hδ.continuousAt.preimage_mem_nhds ?_
      have : δ 0 = upperCoords 0 y.1.1.2 := by
        refine Eq.trans ?_ (congrArg (upperCoords 0) ey.symm)
        exact Prod.ext (funext fun j => by
          obtain ⟨j, -⟩ := j
          fin_cases j <;> simp [δ, upperCoords]) rfl
      rw [this]
      exact hn
    obtain ⟨e, ⟨x', hx', hxe⟩, he0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ e in 𝓝[>] (0 : ℝ), e ∈ Set.Ioi 0)).exists
    have hs' : x'.2.2 = s := congrArg Prod.snd hxe
    have hu' : ∀ j : Fin 2, x'.2.1 j = ![u 0 + (if 0 ≤ u 0 then e else -e), u 1] j := fun j =>
      congrFun (congrArg Prod.fst hxe) ⟨j, Fin.zero_le _⟩
    have hx'' : (HigherBord.extendZero r x'.1, x'.2.1, s) ∈
        GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (M.1.1.2 (0 : Fin 1)) := by
      rw [← hσG, ← hs']
      exact ⟨_, ⟨⟨(x', 0), hx', Submodule.zero_mem _⟩, rfl⟩, rfl⟩
    obtain ⟨-, w', -, e₀, e₁⟩ := (hmem _ _).1 hx''
    have := hf _ w' e₀ e₁
    simp only [f, hu', Matrix.cons_val_zero, Matrix.cons_val_one] at this
    have he0' : 0 < e := he0
    simp only [f] at h0
    split_ifs at this with hs <;> nlinarith
  -- so there are two points over every pair of times
  obtain ⟨⟨z₀, u₀, s₀⟩, hz₀, -⟩ := hne
  obtain rfl : s = s₀ := Subsingleton.elim _ _
  obtain ⟨hu₀, w₀, -, e₀, e₁⟩ := (hmem z₀ u₀).1 hz₀
  have h₀ := hpos u₀ w₀ hu₀ e₀ e₁
  have key : 0 < f t := by
    refine lt_of_not_ge fun hle => ?_
    let γ : ℝ → Fin 2 → ℝ := fun θ => (1 - θ) • u₀ + θ • t
    have hγc : Continuous fun θ => f (γ θ) := by
      simp only [f, γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop
    obtain ⟨θ, hθ, hθ0⟩ := intermediate_value_Icc' zero_le_one hγc.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (f (γ 1)) (f (γ 0)) by simpa [γ] using ⟨hle, h₀.le⟩)
    have hθB : (γ θ, s) ∈ B := fun i => by
      have a := hu₀ i
      have b := ht i
      exact (convex_Ioo _ _) (x := u₀ i) ⟨a.1, a.2⟩ (y := t i) ⟨b.1, b.2⟩ (sub_nonneg.2 hθ.2) hθ.1
        (sub_add_cancel _ _)
    have hD : c 0 ^ 2 + c 1 ^ 2 ≠ 0 := fun e => by
      simp only [f, e] at h₀
      nlinarith [sq_nonneg (u₀ 0)]
    refine (hpos (γ θ) ![γ θ 0 * c 0 / (c 0 ^ 2 + c 1 ^ 2), γ θ 0 * c 1 / (c 0 ^ 2 + c 1 ^ 2)]
      hθB ?_ ?_).ne' hθ0
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp
    · have h0 : (c 0 ^ 2 + c 1 ^ 2) * -γ θ 1 - γ θ 0 ^ 2 = 0 := hθ0
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp
      nlinarith
  obtain ⟨w, w', hww, hsol⟩ := exists_two_solutions (c := c) (t₀ := t 0) (q := -t 1)
    (by simp only [f] at key; linarith)
  have hinj : ∀ a a' : Fin 2 → ℝ, a 0 • v 0 + a 1 • v 1 = a' 0 • v 0 + a' 1 • v 1 → a = a' := by
    intro a a' he
    have hs : ∀ (a : Fin 2 → ℝ) (i : Fin 2),
        ∑ n ∈ Finset.range N, (a 0 • v 0 + a 1 • v 1) n * v i n = a i := fun a i => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
        Finset.sum_add_distrib, ← Finset.mul_sum, hv]
      fin_cases i <;> simp
    refine funext fun i => (hs a i).symm.trans (Eq.trans ?_ (hs a' i))
    rw [he]
  refine ⟨w 0 • v 0 + w 1 • v 1, w' 0 • v 0 + w' 1 • v 1, fun e => hww (hinj _ _ e),
    fun z => (hmem z t).trans ⟨?_, ?_⟩⟩
  · rintro ⟨-, a, rfl, ha⟩
    rcases (hsol a).1 ha with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl]
  · rintro (rfl | rfl)
    · exact ⟨ht, w, rfl, (hsol w).2 (Or.inl rfl)⟩
    · exact ⟨ht, w', rfl, (hsol w').2 (Or.inr rfl)⟩

end CobordismProgram
