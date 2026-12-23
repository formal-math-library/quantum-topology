/-
The scalar by which a braid acts under a further pair is that by which it acts.
-/
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Cup.Commute
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Cup.Tails

/-!
# Braids under a further pair

A braid of a cable that keeps off the arc of the cup of a further pair, joined by the still new
strands, is a braid of the larger cable.  The map of the cup is injective and commutes with them,
so where the larger braid acts by a scalar, the braid acts by the same scalar.

## Main results

* `Lasagna.Theory.classMap_eq_smul_of_addPair`.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set

noncomputable section

namespace Lasagna

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- Strands moving as a braid that acts by a scalar in every bidegree give the scalar. -/
theorem Theory.totalMap_strands_eq_smul (A : Theory.{v} R N) {T : Knot.Tube L}
    {γ : Strand k → ℝ → ℂ} (h : IsBraidPath (1 : CablePerm k) γ)
    {E : Diagram (fun _ : Unit => cable T k) (cable T k)}
    (hb : ∀ x, (E.ball ()).toFun x = (1 / 2 : ℝ) • x)
    (hS : E.surface.HasShape T (Shape.strands k γ (Icc (1 / 2) 1))) {s : R}
    (hs : ∀ d, A.classMap T (Path.Homotopic.Quotient.mk h.toPath) d = s • LinearMap.id) :
    A.totalMap E = s • LinearMap.id := by
  refine DirectSum.linearMap_ext R fun d => LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, A.totalMap_strands_apply h hb hS, hs,
    LinearMap.smul_apply, LinearMap.id_apply]
  exact map_smul (DirectSum.lof R (ℤ × ℤ) (fun p => A.space (cable T k) p) d) s x

open Cup in
/-- **A braid acts as it does under a further pair** whose cup it keeps off. -/
theorem Theory.classMap_eq_smul_of_addPair (A : Theory.{v} R N) (T : Knot.Tube L) {i : Fin m}
    {a : Strand k} (ha : a.1 = i) {g : Strand k → ℝ → ℂ}
    {g' : Strand (addPair k i) → ℝ → ℂ} (h : IsBraidPath (1 : CablePerm k) g)
    (h' : IsBraidPath (1 : CablePerm (addPair k i)) g') (hold : ∀ b, g' (Strand.old i b) = g b)
    (hnew : ∀ c, ∀ r ∈ Icc (1 / 2 : ℝ) 1,
      g' (Strand.born k i c) r = (Strand.born k i c).point)
    (havoid : ∀ b, b.1 = i → ∀ r ∈ Icc (1 / 2 : ℝ) 1, g b r ∉ cupArc k i '' Icc 0 Real.pi)
    {s : R} (hs : ∀ d, A.classMap T (Path.Homotopic.Quotient.mk h'.toPath) d = s • LinearMap.id)
    (d : ℤ × ℤ) :
    A.classMap T (Path.Homotopic.Quotient.mk h.toPath) d = s • LinearMap.id := by
  subst ha
  -- the time that stands still at both ends
  set φ : ℝ → ℝ := fun r => 1 / 2 + Real.smoothTransition (5 * (r - 3 / 5)) / 2
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.add ((Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))).div_const 2)
  have hmem : ∀ r, φ r ∈ Icc (1 / 2 : ℝ) 1 := fun r => by
    constructor <;> simp only [φ] <;>
      linarith [Real.smoothTransition.nonneg (5 * (r - 3 / 5)),
        Real.smoothTransition.le_one (5 * (r - 3 / 5))]
  have hφlow : ∀ r : ℝ, r ≤ 3 / 5 → φ r = 1 / 2 := fun r hr => by
    simp only [φ, Real.smoothTransition.zero_of_nonpos (show 5 * (r - 3 / 5) ≤ 0 by linarith),
      zero_div, add_zero]
  have hφhigh : ∀ r : ℝ, 4 / 5 ≤ r → φ r = 1 := fun r hr => by
    simp only [φ, Real.smoothTransition.one_of_one_le (show 1 ≤ 5 * (r - 3 / 5) by linarith)]
    norm_num
  obtain ⟨hg, hgq⟩ := h.mk_comp_time hφ hmem (hφlow _ (by norm_num)) (hφhigh _ (by norm_num))
  obtain ⟨hg', hgq'⟩ := h'.mk_comp_time hφ hmem (hφlow _ (by norm_num)) (hφhigh _ (by norm_num))
  set w : Strand k → ℝ → ℂ := fun b r => g b (φ r) with hwdef
  have hlow : ∀ b, ∀ r : ℝ, r ≤ 3 / 5 → w b r = b.point := fun b r hr => by
    simp only [hwdef, hφlow r hr, (h.2.1 b).1]
  have hhigh : ∀ b, ∀ r : ℝ, 4 / 5 ≤ r → w b r = b.point := fun b r hr => by
    simp only [hwdef, hφhigh r hr, (h.2.1 b).2, CablePerm.onStrands_one]
  have hconf : ∀ r, (fun b => w b r) ∈ strandConfigurations k := fun r =>
    h.mem_strandConfigurations (hmem r)
  -- the window
  obtain ⟨β, hβ, hre, σ, hσ, hstep, hzero⟩ := exists_separation a
  obtain ⟨δ, hδ, hδβ, hwin⟩ := exists_window a
    (G := ⋃ b ∈ {b : Strand k | b.1 = a.1}, g b '' Icc (1 / 2) 1)
    ((Set.toFinite _).isCompact_biUnion fun b _ =>
      isCompact_Icc.image (h.1 b).continuous).isClosed
    (fun t ht hmem' => by
      simp only [mem_iUnion, mem_image] at hmem'
      obtain ⟨b, hb, r, hr, e⟩ := hmem'
      refine havoid b hb r hr ?_
      rw [e, ← strandPoint_image a]
      exact mem_image_of_mem _ ht) hβ.1
  have hoff : ∀ b, b.1 = a.1 → ∀ r, w b r ∉ window a δ := fun b hb r hw =>
    hwin _ hw (mem_iUnion₂.2 ⟨b, hb, φ r, hmem r, rfl⟩)
  have hp : ∀ b : Strand k, b.1 = a.1 → b.point ∉ window a δ := fun b hb => by
    rw [← hlow b 0 (by norm_num)]
    exact hoff b hb 0
  have hc : IsBraidPath (1 : CablePerm k) (Shape.constPath k) :=
    isBraidPath_of_mem (fun _ => contDiff_const)
      (fun b => ⟨rfl, by rw [CablePerm.onStrands_one]; rfl⟩)
      fun r _ => ⟨fun b => norm_point_lt_one b, fun _ _ hi e => Strand.point_injective hi e⟩
  -- the classes with tails
  have hone : tailAt a δ 1 = tail a δ := tailAt_one a δ
  have h1 := isBraidPath_extendPaths a hδ hβ hδβ hg (fun b hb r _ => hoff b hb r) (τ := 1)
    ⟨zero_le_one, le_rfl⟩
  have h0 := isBraidPath_extendPaths a hδ hβ hδβ hc (fun b hb r _ => hp b hb) (τ := 1)
    ⟨zero_le_one, le_rfl⟩
  have hstill : ∀ (v : Strand k → ℝ → ℂ) (b : Strand (addPair k a.1)),
      (∀ c, b ≠ Strand.old a.1 c) → ∀ r, extendPaths a v (tailAt a δ 0 (startSlope β) 0)
        (tailAt a δ 0 1 Real.pi) b r = b.point := fun v b hb r => by
    obtain ⟨e1, e2⟩ := strandPoint_ends a
    rcases Strand.old_or_new k a.1 b with ⟨c, rfl⟩ | hn
    · exact absurd rfl (hb c)
    rcases (ends_new a b).2 hn with rfl | rfl
    · rw [(extendPaths_spec a v _ _).2.1, tailAt_zero, e1]
    · rw [(extendPaths_spec a v _ _).2.2, tailAt_zero, e2]
  have q1 : ∀ d, A.classMap T (Path.Homotopic.Quotient.mk h1.toPath) d = s • LinearMap.id := by
    intro d
    rw [mk_extendPaths_eq a hδ hβ hδβ hg (fun b hb r _ => hoff b hb r), ← hs d, ← hgq']
    refine congrArg (fun q => A.classMap T (Path.Homotopic.Quotient.mk q) d)
      (Path.ext (funext fun u => Subtype.ext (funext fun b => ?_)))
    show extendPaths a w _ _ b _ = g' b (φ _)
    rcases Strand.old_or_born b with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · rw [(extendPaths_spec a w _ _).1, hold]
    · rw [hstill w _ (fun c' e => Strand.old_ne_born c' _ e.symm), hnew c _ (hmem _)]
  have q0 : ∀ d, A.classMap T (Path.Homotopic.Quotient.mk h0.toPath) d =
      (1 : R) • LinearMap.id := by
    intro d
    rw [mk_extendPaths_eq a hδ hβ hδβ hc (fun b hb r _ => hp b hb), one_smul,
      ← Theory.classMap_refl (A := A) (T := T) (k := addPair k a.1) d]
    refine congrArg (fun q => A.classMap T (Path.Homotopic.Quotient.mk q) d)
      (Path.ext (funext fun u => Subtype.ext (funext fun b => ?_)))
    show extendPaths a (Shape.constPath k) _ _ b _ =
      ((1 : CablePerm (addPair k a.1)).onStrands b).point
    rw [CablePerm.onStrands_one]
    rcases Strand.old_or_born b with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · rw [(extendPaths_spec a _ _ _).1, Strand.point_old]; rfl
    · exact hstill _ _ (fun c' e => Strand.old_ne_born c' _ e.symm) _
  -- the diagrams
  obtain ⟨D, hDb, hD⟩ := exists_cupDiagram a hβ hre T
  obtain ⟨E, hEb, hE⟩ := Shape.exists_strandDiagram T ⟨by norm_num, by norm_num⟩ w hg.1
    (Equiv.refl _) (fun _ => ⟨rfl, rfl⟩) (fun b => (hg.2.1 b).1)
    (fun b => (hg.2.1 b).2.trans (congrArg _ (CablePerm.onStrands_one b))) hg.2.2.2
  obtain ⟨E₁, hE₁b, hE₁⟩ := Shape.exists_strandDiagram T ⟨by norm_num, by norm_num⟩ _ h1.1
    (Equiv.refl _) (fun _ => ⟨rfl, rfl⟩) (fun b => (h1.2.1 b).1)
    (fun b => (h1.2.1 b).2.trans (congrArg _ (CablePerm.onStrands_one b))) h1.2.2.2
  obtain ⟨E₀, hE₀b, hE₀⟩ := Shape.exists_strandDiagram T ⟨by norm_num, by norm_num⟩ _ h0.1
    (Equiv.refl _) (fun _ => ⟨rfl, rfl⟩) (fun b => (h0.2.1 b).1)
    (fun b => (h0.2.1 b).2.trans (congrArg _ (CablePerm.onStrands_one b))) h0.2.2.2
  have e₁ := A.totalMap_strands_eq_smul h1 hE₁b hE₁ q1
  have e₀ := A.totalMap_strands_eq_smul h0 hE₀b hE₀ q0
  rw [hone] at hE₁ hE₀
  have key := totalMap_cup_comm a hδ hβ hδβ hre A hg.1 hlow hhigh hconf hoff hDb hD hEb hE
    hE₀b hE₀ hE₁b hE₁
  rw [e₀, e₁, one_smul, LinearMap.id_comp] at key
  refine LinearMap.ext fun x =>
    DirectSum.of_injective (β := fun p => A.space (cable T k) p) d ?_
  rw [← hgq, ← A.totalMap_strands_apply hg hEb hE]
  refine injective_totalMap_cup a hβ hre A hσ hstep hzero hDb hD ?_
  have := LinearMap.congr_fun key (DirectSum.of (fun p => A.space (cable T k) p) d x)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at this ⊢
  simp only [← DirectSum.lof_eq_of R] at this ⊢
  rw [this, map_smul, map_smul]

end Lasagna

end
