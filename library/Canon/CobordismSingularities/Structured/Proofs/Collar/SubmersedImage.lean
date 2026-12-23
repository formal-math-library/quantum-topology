import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold
import Canon.Other.Proofs.Lemmas.HigherCategory.Tangle.AffineImage
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Images of fibrewise submanifolds under maps of constant rank

A linear map takes fibrewise submanifolds onto a fibrewise submanifold when it has one rank on
all their tangent spaces and near one point over each point of the image it is open onto the
image: near such a point the image is the graph of the map after a section, which by the rank does
not depend on the coordinates along the fibre.

## Main results

* `CobordismSingularities.Collar.isFibrewiseSubmanifold_of_graph`: sets given by sections.
* `CobordismSingularities.Collar.exists_graph_lift_image`: the graph of the image near a point
  and its lift.
* `CobordismSingularities.Collar.isFibrewiseSubmanifold_image`: the image.
-/

open Set Filter Module Canon Canon.Bordism
open scoped Topology ContDiff

noncomputable section

namespace CobordismSingularities.Collar

universe u

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {P : Type*} [TopologicalSpace P]
  {d e : ℕ}

/-- Near a point a set is given by a section of a projection onto a subspace of dimension `e`. -/
def HasSectionAt (e : ℕ) (G : Set (F × P)) (g : F × P) : Prop :=
  ∃ (T : Submodule ℝ F) (π : F →L[ℝ] T) (O : Set (T × P)) (W : Set (F × P)) (σ : T × P → F),
    finrank ℝ T = e ∧ (∀ x : T, π x = x) ∧ IsOpen O ∧ IsOpen W ∧ g ∈ W ∧
      IsSmoothAlongFibres σ O ∧ (∀ x ∈ O, (σ x, x.2) ∈ G ∧ π (σ x) = x.1) ∧
        ∀ q ∈ W, q ∈ G → (π q.1, q.2) ∈ O ∧ σ (π q.1, q.2) = q.1

/-- A set given near each of its points by a section is a fibrewise submanifold. -/
theorem isFibrewiseSubmanifold_of_graph {G : Set (F × P)}
    (h : ∀ g ∈ G, HasSectionAt e G g) : IsFibrewiseSubmanifold e G := by
  intro g hg
  obtain ⟨T, π, O, W, σ, hdim, hπ, hO, hW, hgW, hσ, hval, huniq⟩ := h g hg
  have hsec : ∀ x ∈ O, π (σ x) = x.1 := fun x hx ↦ (hval x hx).2
  obtain ⟨hs, hs'⟩ := isSmoothAlongFibres_graphChart (hπ := hπ) (hO := hO) (hσ := hσ)
    (hsec := hsec)
  exact ⟨(graphChart T π hπ O hO σ hσ hsec).restrOpen W hW, T,
    ⟨(huniq _ hgW hg).1, hgW⟩, hdim, fun _ _ ↦ rfl, hs.mono inter_subset_left,
    hs'.mono inter_subset_left, fun q hq ↦ Iff.trans ⟨fun hqS ↦ (huniq q hq.2 hqS).2,
      fun hq' ↦ (Prod.ext hq'.symm rfl : q = (σ (π q.1, q.2), q.2)) ▸ (hval _ hq.1).1⟩
      (graphChart_mem_iff (hπ := hπ) (hO := hO) (hσ := hσ) (hsec := hsec) hq.1).symm⟩

/-- The tangent space of a member of a family in a chart. -/
abbrev fibreSpan (S : Set (E × P)) (q : E × P) : Submodule ℝ E :=
  Submodule.span ℝ (tangentConeAt ℝ {x | (x, q.2) ∈ S} q.1)

/-- **The graph of an image of constant rank.** A linear map which has on the tangent spaces of
`S` rank at most `e`, and rank `e` at a point near which it is open onto the set `G` containing the
image, makes `G` the graph of a section near the image of the point, lifting continuously to `S`. -/
theorem exists_graph_lift_image {S : Set (E × P)} (hS : IsFibrewiseSubmanifold d S) (A : E →L[ℝ] F)
    {G : Set (F × P)} (hsub : ∀ x ∈ S, (A x.1, x.2) ∈ G)
    (hle : ∀ x ∈ S, finrank ℝ ((fibreSpan S x).map A.toLinearMap) ≤ e) {q : E × P} (hq : q ∈ S)
    (heq : finrank ℝ ((fibreSpan S q).map A.toLinearMap) = e)
    (hopen : ∀ U ∈ 𝓝 q, (fun x : E × P ↦ (A x.1, x.2)) '' (U ∩ S) ∈ 𝓝[G] (A q.1, q.2)) :
    HasSectionAt e G (A q.1, q.2) ∧ ∃ (W : Set (F × P)) (s : F × P → E), IsOpen W ∧
      (A q.1, q.2) ∈ W ∧ ContinuousOn s W ∧
        ∀ y ∈ W, (s y, y.2) ∈ S ∧ (y ∈ G → A (s y) = y.1) := by
  set Im := (fibreSpan S q).map A.toLinearMap
  obtain ⟨π₁, hπ₁⟩ := Im.subtype.exists_leftInverse_of_injective Im.ker_subtype
  let P₁ : F →L[ℝ] Im := π₁.toContinuousLinearMap
  have hP₁ : ∀ x : Im, P₁ x = x := fun x ↦ DFunLike.congr_fun hπ₁ x
  let τ : E →L[ℝ] Im := P₁.comp A
  have honto : ∀ w : Im, ∃ v ∈ fibreSpan S q, τ v = w := fun w ↦ by
    obtain ⟨v, hv, hvw⟩ := w.2
    exact ⟨v, hv, by show P₁ (A v) = w; rw [show A v = w from hvw]; exact hP₁ w⟩
  obtain ⟨T, π, O₀, W, σ, -, hπ, hπτ, hO₀, hW, hqW, hσ₀, hval₀, huniq⟩ :=
    hS.exists_graph_preserving_map hq τ honto
  obtain ⟨j₀, hj⟩ := (τ.toLinearMap.comp T.subtype).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 fun w ↦ (honto w).elim fun v hv ↦
      ⟨π v, (hπτ v).trans hv.2⟩)
  let j : Im →L[ℝ] T := j₀.toContinuousLinearMap
  have hτj : ∀ w, τ (j w : E) = w := fun w ↦ DFunLike.congr_fun hj w
  have hτσ : ∀ x ∈ O₀, τ (σ x) = τ (x.1 : E) := fun x hx ↦ by
    rw [← hπτ (σ x), (hval₀ x hx).2]
  -- the values of the section in the domain of uniqueness
  set O : Set (T × P) := O₀ ∩ (fun x ↦ (σ x, x.2)) ⁻¹' W
  have hO : IsOpen O :=
    (hσ₀.continuousOn.prodMk continuous_snd.continuousOn).isOpen_inter_preimage hO₀ hW
  have hσ : IsSmoothAlongFibres σ O := hσ₀.mono inter_subset_left
  obtain ⟨hqO₀, hqσ⟩ := huniq q hqW hq
  set t₀ : T := π q.1
  have htO : (t₀, q.2) ∈ O := ⟨hqO₀, by show (σ (π q.1, q.2), q.2) ∈ W; rwa [hqσ]⟩
  obtain ⟨ε, hε, V, hV, hqV, hball⟩ : ∃ ε > (0 : ℝ), ∃ V : Set P, IsOpen V ∧ q.2 ∈ V ∧
      Metric.ball t₀ ε ×ˢ V ⊆ O := by
    obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 (hO.mem_nhds htO)
    obtain ⟨ε, hε, hεu⟩ := Metric.mem_nhds_iff.1 hu
    obtain ⟨V, hVv, hV, hqV⟩ := mem_nhds_iff.1 hv
    exact ⟨ε, hε, V, hV, hqV, (prod_mono hεu hVv).trans huv⟩
  -- along the kernel the image does not move
  have hconst : ∀ a b : T, a ∈ Metric.ball t₀ ε → b ∈ Metric.ball t₀ ε →
      τ (a : E) = τ (b : E) → ∀ s ∈ V, A (σ (a, s)) = A (σ (b, s)) := by
    intro a b ha hb hab s hs
    set v := b - a
    have hv : τ (v : E) = 0 := by
      show τ ((b - a : T) : E) = 0
      rw [Submodule.coe_sub, map_sub, hab, sub_self]
    have hderiv : ∀ r ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun r : ℝ ↦ A (σ (a + r • v, s))) 0 r := fun r hr ↦ by
      have hmem : a + r • v ∈ Metric.ball t₀ ε :=
        (convex_ball t₀ ε).add_smul_sub_mem ha hb hr
      have hx : (a + r • v, s) ∈ O := hball ⟨hmem, hs⟩
      obtain ⟨hxS, hxπ⟩ := hval₀ _ hx.1
      have hD : fibreDeriv σ (a + r • v, s) v ∈ fibreSpan S (σ (a + r • v, s), s) := by
        rw [fibreSpan, span_tangentConeAt_of_graph π hπ hO₀ hW hσ₀ hval₀ huniq hx.2 hxS]
        exact ⟨v, by rw [hxπ]; rfl⟩
      have hzero : A (fibreDeriv σ (a + r • v, s) v) = 0 := by
        set M := (fibreSpan S (σ (a + r • v, s), s)).map A.toLinearMap
        have hsec : ∀ w, τ (fibreDeriv σ (a + r • v, s) w) = τ (w : E) := fun w ↦
          hσ.fibreDeriv_section hO τ (ι := τ.comp T.subtypeL) (fun x hx' ↦ hτσ x hx'.1) hx w
        have hsurj : Function.Surjective (P₁.toLinearMap.comp M.subtype) := fun w ↦ by
          refine ⟨⟨A (fibreDeriv σ (a + r • v, s) (j w)), _, ?_, rfl⟩, (hsec _).trans (hτj w)⟩
          rw [fibreSpan, span_tangentConeAt_of_graph π hπ hO₀ hW hσ₀ hval₀ huniq hx.2 hxS]
          exact ⟨j w, by rw [hxπ]; rfl⟩
        have hdim : finrank ℝ M = finrank ℝ Im :=
          le_antisymm ((hle _ hxS).trans heq.ge) (LinearMap.finrank_le_finrank_of_surjective hsurj)
        have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2 hsurj
        have h0 : (⟨_, _, hD, rfl⟩ : M) = 0 := hinj <| by
          show P₁ (A (fibreDeriv σ (a + r • v, s) v)) = P₁.toLinearMap.comp M.subtype 0
          rw [map_zero]
          exact (hsec v).trans hv
        exact congrArg Subtype.val h0
      have hline : HasDerivAt (fun r : ℝ ↦ a + r • v) v r := by
        simpa using ((hasDerivAt_id r).smul_const v).const_add a
      have h := A.hasFDerivAt.comp_hasDerivAt r
        ((hσ.hasFDerivAt (q := (a + r • v, s)) hx).comp_hasDerivAt r hline)
      rwa [hzero] at h
    have h := constant_of_has_deriv_right_zero
      (fun r hr ↦ (hderiv r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hderiv r (Ico_subset_Icc_self hr)).hasDerivWithinAt) 1
      (right_mem_Icc.2 zero_le_one)
    simpa [v] using h.symm
  -- the section of the projection of the image
  set c₀ : T := t₀ - j (τ (t₀ : E))
  let back : T → T := fun t ↦ c₀ + j (τ (t : E))
  have hτback : ∀ t : T, τ (back t : E) = τ (t : E) := fun t ↦ by
    show τ ((t₀ - j (τ (t₀ : E)) + j (τ (t : E)) : T) : E) = _
    simp [map_add, map_sub, hτj]
  set O' : Set (Im × P) := {x | (j x.1 + c₀, x.2) ∈ Metric.ball t₀ ε ×ˢ V}
  have hO' : IsOpen O' := (Metric.isOpen_ball.prod hV).preimage
    (((j.continuous.comp continuous_fst).add continuous_const).prodMk continuous_snd)
  let σ' : Im × P → F := fun x ↦ A (σ (j x.1 + c₀, x.2))
  have hσ' : IsSmoothAlongFibres σ' O' := by
    have h := ((hσ.comp_left A).comp_add c₀).comp_right (r := j)
      (hO.preimage ((continuous_fst.add continuous_const).prodMk continuous_snd))
    exact h.mono fun x hx ↦ hball hx
  set U : Set (E × P) := W ∩ {x | π x.1 ∈ Metric.ball t₀ ε ∧ back (π x.1) ∈ Metric.ball t₀ ε ∧
    x.2 ∈ V}
  have hback : Continuous back :=
    continuous_const.add (j.continuous.comp (τ.continuous.comp continuous_subtype_val))
  have hU : U ∈ 𝓝 q := (hW.inter (((Metric.isOpen_ball.preimage
    (π.continuous.comp continuous_fst)).inter (((Metric.isOpen_ball.preimage
      (hback.comp (π.continuous.comp continuous_fst)))).inter (hV.preimage continuous_snd)))))
    |>.mem_nhds ⟨hqW, Metric.mem_ball_self hε, by simp [back, c₀, Metric.mem_ball, hε, t₀], hqV⟩
  obtain ⟨W₁, hW₁, hgW₁, hW₁G⟩ := mem_nhdsWithin.1 (hopen U hU)
  have huniq' : ∀ g ∈ W₁, g ∈ G → (P₁ g.1, g.2) ∈ O' ∧ σ' (P₁ g.1, g.2) = g.1 := fun g hg hgG ↦ by
    obtain ⟨x, ⟨⟨hxW, hxπ, hxb, hxV⟩, hxS⟩, rfl⟩ := hW₁G ⟨hg, hgG⟩
    obtain ⟨-, hxσ⟩ := huniq x hxW hxS
    have he : j (P₁ (A x.1)) + c₀ = back (π x.1) := by
      show j (τ x.1) + c₀ = c₀ + j (τ (π x.1 : E))
      rw [hπτ, add_comm]
    refine ⟨?_, ?_⟩
    · show (j (P₁ (A x.1)) + c₀, x.2) ∈ Metric.ball t₀ ε ×ˢ V
      rw [he]
      exact ⟨hxb, hxV⟩
    · show A (σ (j (P₁ (A x.1)) + c₀, x.2)) = A x.1
      rw [he, hconst _ _ hxb hxπ (hτback _) _ hxV, hxσ]
  refine ⟨⟨Im, P₁, O', W₁, σ', heq, hP₁, hO', hW₁, hgW₁, hσ', fun x hx ↦ ?_, huniq'⟩,
    W₁ ∩ (fun y ↦ (P₁ y.1, y.2)) ⁻¹' O', fun y ↦ σ (j (P₁ y.1) + c₀, y.2),
    hW₁.inter (hO'.preimage ((P₁.continuous.comp continuous_fst).prodMk continuous_snd)),
    ⟨hgW₁, (huniq' _ hgW₁ (hsub q hq)).1⟩, ?_, fun y hy ↦
      ⟨(hval₀ _ (hball hy.2).1).1, fun hyG ↦ (huniq' y hy.1 hyG).2⟩⟩
  · obtain ⟨hxS, -⟩ := hval₀ _ (hball hx).1
    refine ⟨hsub _ hxS, ?_⟩
    show τ (σ (j x.1 + c₀, x.2)) = x.1
    rw [hτσ _ (hball hx).1]
    simp [c₀, hτj]
  · exact hσ.continuousOn.comp ((((j.continuous.comp (P₁.continuous.comp continuous_fst)).add
      continuous_const).prodMk continuous_snd).continuousOn) fun y hy ↦ hball hy.2

/-- **Images of constant rank.** Fibrewise submanifolds, on whose tangent spaces a linear map
has rank at most `e`, map into `G`, and over each point of `G` the map has rank `e` and is open
onto `G` at one point.  Then `G` is a fibrewise submanifold of dimension `e`. -/
theorem isFibrewiseSubmanifold_image {ι : Type*} {S : ι → Set (E × P)} {d : ι → ℕ}
    (hS : ∀ i, IsFibrewiseSubmanifold (d i) (S i)) (A : E →L[ℝ] F) {G : Set (F × P)}
    (hsub : ∀ i, ∀ x ∈ S i, (A x.1, x.2) ∈ G)
    (hle : ∀ i, ∀ x ∈ S i, finrank ℝ ((fibreSpan (S i) x).map A.toLinearMap) ≤ e)
    (hopen : ∀ g ∈ G, ∃ i, ∃ q ∈ S i, (A q.1, q.2) = g ∧
      finrank ℝ ((fibreSpan (S i) q).map A.toLinearMap) = e ∧
        ∀ U ∈ 𝓝 q, (fun x : E × P ↦ (A x.1, x.2)) '' (U ∩ S i) ∈ 𝓝[G] g) :
    IsFibrewiseSubmanifold e G :=
  isFibrewiseSubmanifold_of_graph fun g hg ↦ by
    obtain ⟨i, q, hq, rfl, heq, hU⟩ := hopen g hg
    exact (exists_graph_lift_image (hS i) A (hsub i) (hle i) hq heq hU).1

end CobordismSingularities.Collar
