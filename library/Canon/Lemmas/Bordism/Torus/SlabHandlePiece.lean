/-
The handle piece of a cut slab.
-/
import Canon.Lemmas.Bordism.Torus.GraphChart
import Canon.Lemmas.Bordism.Torus.ProductPullback
import Canon.Lemmas.Bordism.Torus.SlabModel
import Canon.Lemmas.HigherCat.TwoFold.Rules

/-!
# The handle piece of a cut slab

Where the two functions are, in a scaled graph chart, `c + κ G` and `τ + a² Q` for a function `G`
whose cells with `Q` on Euclidean space have invertible values, the restriction to the chart has
an invertible value.

## Main definitions

* `HigherBord.HasInvertibleHandles C Z`: for every non-degenerate diagonal quadratic form there is
  such a function `G`.

## Main results

* `HigherBord.StructuredSubset.invVert_restrict_of_handle`: the handle piece.
-/

open Bundle Set Function Filter Metric CategoryTheory Simplicial Opposite HigherCat
  HigherCat.TwoFold
open scoped ContDiff Topology

namespace HigherBord

/-- A sum of multiples of squares of coordinates is smooth. -/
theorem contDiff_sum_mul_sq {n : ℕ} (w : Fin n → ℝ) :
    ContDiff ℝ ∞ fun u : EuclideanSpace ℝ (Fin n) => ∑ i, w i * u i ^ 2 := by
  fun_prop

/-- Euclidean space is a submanifold of itself. -/
theorem isSubmanifold_univ_euclidean (n : ℕ) :
    IsSubmanifold n (univ : Set (EuclideanSpace ℝ (Fin n))) :=
  fun x _ => ⟨0, fun _ => 0, by simp,
    contDiff_const, fun y => ⟨0, Subsingleton.elim _ _⟩, univ, isOpen_univ, mem_univ _,
    by ext e; simp⟩

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {n : ℕ} (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1))
  (Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj)

/-- For every quadratic form `Q` with signs `w` there is a function `G` with compact region, with
`0` inside it and submersive together with `Q` near its zeros, such that the value of `Z` at the
cell of `(G, Q)` is an invertible 2-morphism for every structure on Euclidean space. -/
def HasInvertibleHandles : Prop :=
  ∀ w : Fin n → ℝ, (∀ i, w i = 1 ∨ w i = -1) →
    ∃ (G : EuclideanSpace ℝ (Fin n) → ℝ) (hG : ContDiff ℝ ∞ G),
      (∀ u, -3 < G u) ∧ G 0 < 0 ∧ IsCompact {u | |∑ i, w i * u i ^ 2| ≤ 1 ∧ G u ≤ 1} ∧
      (∀ u, |∑ i, w i * u i ^ 2| ≤ 1 → |G u| ≤ 1 / 4 →
        Surjective ((fderiv ℝ G u).prod (fderiv ℝ (fun v => ∑ i, w i * v i ^ 2) u))) ∧
      ∀ N : StructuredSubset F E n (EuclideanSpace ℝ (Fin n)), N.carrier = univ →
        ∀ h : N.Fits (pairMap G fun u => ∑ i, w i * u i ^ 2)
          (Cuts.around (Cuts.two (-9 / 2) 0 (by norm_num)) (Cuts.two (-3 / 4) (3 / 4) (by norm_num))
            (show (0 : ℝ) < 1 / 4 by norm_num)),
          InvVert C Z (N.cell _ (contDiff_pairMap hG (contDiff_sum_mul_sq w)) _ h)

variable {C Z} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The handle piece.**  With `σ u = param (a u)`, on an open set `O` of a ball of scaled
coordinates the first function is `c + κ G` and `t` is `t p + a² Q`, and the region `|Q| ≤ 1`,
`G ≤ 1/8` lies in `O`: then the restriction to the part of the chart over `O` has an invertible
value. -/
theorem StructuredSubset.invVert_restrict_of_handle (hC : IsSymmetricMonoidalComplete C)
    (N : StructuredSubset F E n V) {p : V} (D : GraphChart n N.carrier p) {s t : V → ℝ}
    (hs : ContDiff ℝ ∞ s) (ht : ContDiff ℝ ∞ t) {Q G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hQ : ContDiff ℝ ∞ Q) (hG : ContDiff ℝ ∞ G)
    (hQh : ∀ (a : ℝ) (u : EuclideanSpace ℝ (Fin n)), Q (a • u) = a ^ 2 * Q u)
    (hGb : ∀ u, -3 < G u) (hR : IsCompact {u | |Q u| ≤ 1 ∧ G u ≤ 1})
    (hsub : ∀ u, |Q u| ≤ 1 → |G u| ≤ 1 / 4 → Surjective ((fderiv ℝ G u).prod (fderiv ℝ Q u)))
    (hH : ∀ N₀ : StructuredSubset F E n (EuclideanSpace ℝ (Fin n)), N₀.carrier = univ →
      ∀ h : N₀.Fits (pairMap G Q) (Cuts.around (Cuts.two (-9 / 2) 0 (by norm_num))
        (Cuts.two (-3 / 4) (3 / 4) (by norm_num)) (show (0 : ℝ) < 1 / 4 by norm_num)),
        InvVert C Z (N₀.cell _ (contDiff_pairMap hG hQ) _ h))
    (htQ : ∀ u ∈ ball 0 D.radius, t (D.param u) = t p + Q u)
    {a κ x c h r : ℝ} (ha : 0 < a) (hκ : 0 < κ) (hr : 0 < r) (hrh : r < h)
    (hrκ : r ≤ κ / 8) (hha : h + r ≤ a ^ 2) (hxc : x ≤ c) (hττ : t p - h ≤ t p + h)
    (hκG : ∀ u, |Q u| ≤ 1 → G u ≤ 1 → x + r < c + κ * G u)
    {O : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O)
    (hOs : ∀ u ∈ O, s (D.param (a • u)) = c + κ * G u)
    {ρ : ℝ} (hρ : 0 < ρ) (hρa : a * ρ < D.radius) (hOρ : ∀ u ∈ O, ‖u‖ ≤ ρ)
    (hRO : ∀ u, |Q u| ≤ 1 → G u ≤ 1 / 8 → u ∈ O)
    {U : Set V} (hU : IsOpen U)
    (hUeq : U = D.nhd ∩ (fun v => a⁻¹ • D.proj (v - p)) ⁻¹' O)
    (hfit : (N.restrict U hU).Fits (pairMap s t)
      (Cuts.around (Cuts.two x c hxc) (Cuts.two (t p - h) (t p + h) hττ) hr)) :
    InvVert C Z ((N.restrict U hU).cell _ (contDiff_pairMap hs ht) _ hfit) := by
  set σ : EuclideanSpace ℝ (Fin n) → V := fun u => D.param (a • u) with hσ
  set g : V → EuclideanSpace ℝ (Fin n) := fun v => a⁻¹ • D.proj (v - p) with hg
  have hσd : ContDiff ℝ ∞ σ := D.contDiff_param.comp (contDiff_id.const_smul a)
  have hgd : ContDiff ℝ ∞ g := (D.proj.contDiff.comp (contDiff_id.sub contDiff_const)).const_smul _
  have hgσ : ∀ u, g (σ u) = u := fun u => by
    simp only [g, σ, D.proj_param, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  let B : Set (EuclideanSpace ℝ (Fin n)) := {u | a • u ∈ ball 0 D.radius}
  have hB : IsOpen B := isOpen_ball.preimage (continuous_const_smul a)
  have hσB : MapsTo σ (univ ∩ B) N.carrier := fun u hu => (D.param_mem hu.2).1
  have hρB : ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ ≤ ρ → u ∈ B := fun u hu =>
    mem_ball_zero_iff.2 (by
      rw [norm_smul, Real.norm_of_nonneg ha.le]
      exact (mul_le_mul_of_nonneg_left hu ha.le).trans_lt hρa)
  -- the retraction into the domain of the chart
  let ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun u => (ρ / max ρ ‖u‖) • u
  have hmax : ∀ u : EuclideanSpace ℝ (Fin n), 0 < max ρ ‖u‖ := fun u => lt_max_of_lt_left hρ
  have hψc : Continuous ψ :=
    (continuous_const.div (continuous_const.max continuous_norm) fun u => (hmax u).ne').smul
      continuous_id
  have hψB : ∀ u ∈ (univ : Set (EuclideanSpace ℝ (Fin n))), ψ u ∈ univ ∩ B := fun u _ => by
    refine ⟨mem_univ _, hρB _ ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (div_pos hρ (hmax u)).le, div_mul_eq_mul_div,
      div_le_iff₀ (hmax u)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hρ.le
  have huniv := isSubmanifold_univ_euclidean n
  let N₀ : StructuredSubset F E n (EuclideanSpace ℝ (Fin n)) :=
    N.pullChart huniv hσd hgd hB hσB (fun u _ => hgσ u) hψc hψB fun u _ => SetLike.ext fun v =>
      iff_of_true (mem_tangentSpace_univ _ v) (mem_tangentSpace_univ u v)
  have hN₀ : N₀.carrier = univ := rfl
  obtain ⟨h₀, h₁, he⟩ := N₀.exists_piZero_mk_cell_scaled_eq hN₀ hQ hG hQh hGb hR hsub
    (τ := t p) ha hκ hr hrh (hrκ.trans (by linarith)) hha hxc hττ hκG
  set f₁ : EuclideanSpace ℝ (Fin n) → Fin (1 + 1) → ℝ :=
    pairMap (fun u => c + κ * G u) fun u => t p + a ^ 2 * Q u with hf₁
  set I := Cuts.around (Cuts.two x c hxc) (Cuts.two (t p - h) (t p + h) hττ) hr
  have hbox : ∀ u ∈ N₀.carrier, I.InBox (f₁ u) → u ∈ {u | |Q u| ≤ 1 ∧ G u ≤ 1 / 8} := by
    intro u _ hb
    obtain ⟨⟨-, h₁'⟩, h₂, h₃⟩ := Cuts.inBox_around_iff.1 hb
    replace h₁' : c + κ * G u < c + r := h₁'
    replace h₂ : t p - h - r < t p + a ^ 2 * Q u := h₂
    replace h₃ : t p + a ^ 2 * Q u < t p + h + r := h₃
    refine ⟨abs_le.2 ⟨?_, ?_⟩, ?_⟩
    · exact le_of_mul_le_mul_left (by linarith) (pow_pos ha 2)
    · exact le_of_mul_le_mul_left (by linarith) (pow_pos ha 2)
    · exact le_of_mul_le_mul_left (by linarith) hκ
  have hK : IsClosed {u | |Q u| ≤ 1 ∧ G u ≤ 1 / 8} :=
    (isClosed_le hQ.continuous.abs continuous_const).inter
        (isClosed_le hG.continuous continuous_const)
  have hKO : {u | |Q u| ≤ 1 ∧ G u ≤ 1 / 8} ⊆ O := fun u hu => hRO u hu.1 hu.2
  have hT : (N₀.restrict O hO).Fits f₁ I := h₁.restrict hO hK hKO hbox
  have hOB : ∀ u ∈ O, u ∈ B := fun u hu => hρB u (hOρ u hu)
  subst hUeq
  have e : SSet.π₀.mk ((N₀.restrict O hO).cell f₁
      (contDiff_pairMap (contDiff_const.add (contDiff_const.mul hG))
        (contDiff_const.add (contDiff_const.mul hQ))) I hT) =
      SSet.π₀.mk ((N.restrict _ hU).cell _ (contDiff_pairMap hs ht) I hfit) := by
    refine N.piZero_mk_cell_restrict_pullChart huniv hσd hgd hB hσB (fun u _ => hgσ u) hψc hψB _
      hO (fun u hu => ?_) hU ?_ ?_ ?_ _ _ ?_ hfit hT
    · show (ρ / max ρ ‖u‖) • u = u
      rw [max_eq_left (hOρ u hu.2), div_self hρ.ne', one_smul]
    · exact fun u hu => ⟨hσB ⟨hu.1, hOB u hu.2⟩, (D.param_mem (hOB u hu.2)).2,
        show g (σ u) ∈ O by rw [hgσ]; exact hu.2⟩
    · exact fun v hv => ⟨mem_univ _, hv.2.2⟩
    · intro v hv
      show D.param (a • g v) = v
      rw [show a • g v = D.proj (v - p) by simp [g, smul_smul, ha.ne'],
        (D.param_proj hv.1 hv.2.1).2]
    · intro u hu
      refine funext (Fin.forall_fin_two.2 ⟨hOs u hu.2, ?_⟩)
      show t (D.param (a • u)) = t p + a ^ 2 * Q u
      rw [htQ _ (hOB u hu.2), hQh]
  rw [← invVert_congr hC e, cell_restrict N₀ _ hO h₁ hT fun u hu hb => hKO (hbox u hu hb),
    ← invVert_congr hC he]
  exact hH N₀ hN₀ h₀

end HigherBord
