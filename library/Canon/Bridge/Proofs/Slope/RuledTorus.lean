/-
The boundary torus, ruled by the boundary circles of a surface.
-/
import Canon.Bridge.Proofs.Slope.CableSurface.Straighten

/-!
# A ruling of the boundary torus

The boundary circles of a two-sided surface with a boundary slope on a torus lift to the horizontal
lines at the integers in some covering of the torus by the plane, and a collar of the surface
follows the vertical lines there, upwards or downwards along each circle.

## Main results

* `Canon.exists_ruling`
-/

noncomputable section

open Set Topology
open scoped unitInterval Real
open Canon.TorusExamples (expPair continuous_expPair)

namespace Canon

/-- The line as the interval `(-1, 1)`, with `t / (4 + |t|)` for `t`. -/
private theorem exists_homeomorph_Ioo :
    ∃ φ : ℝ ≃ₜ Ioo (-1 : ℝ) 1, ∀ t, (φ t : ℝ) = t / (4 + |t|) := by
  have h : ∀ x : ℝ, (orderIsoIooNegOneOne ℝ x : ℝ) = x / (1 + |x|) := fun x => by
    simp [orderIsoIooNegOneOne, codRestrict]
  refine ⟨(Homeomorph.mulLeft₀ (1 / 4 : ℝ) (by norm_num)).trans
    (orderIsoIooNegOneOne ℝ).toHomeomorph, fun t => (h (1 / 4 * t)).trans ?_⟩
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
    div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- **A ruling of the boundary torus.**  A plane covers the torus such that the boundary of the
surface lies under the horizontal lines at the integers, and a collar `c` of the surface follows
the vertical lines there in the direction `s`. -/
theorem exists_ruling {M : Type*} [TopologicalSpace M] {T : Torus → M} (hT : IsEmbedding T)
    (hM : manifoldBoundary 3 M = range T) {S : Set M} {r : ℚ} (hSc : IsClosed S)
    (hS : IsTopologicalManifoldWithBoundary 2 S) (hne : (T ⁻¹' S).Nonempty)
    (hrep : ∀ x ∈ T ⁻¹' S,
      (Slope.ofRat (r : OnePoint ℚ)).IsRepresentedBy (connectedComponentIn (T ⁻¹' S) x))
    (h2 : IsTwoSided S) :
    ∃ (c : S × ℝ → M) (G : C(ℝ × ℝ, Torus)) (s : Torus → ℝ),
      IsOpenEmbedding c ∧ (∀ x, c (x, 0) = x) ∧
      (∀ p, T (G p) ∈ S ↔ ∃ k : ℤ, p.2 = k) ∧
      (∀ p q, G p = G q → ∃ m : ℤ, q.2 = p.2 + m) ∧
      (∀ β : C(I, Torus), ∃ ω : C(I, ℝ × ℝ), ∀ t, G (ω t) = β t) ∧
      ContinuousOn s (T ⁻¹' S) ∧ (∀ y ∈ T ⁻¹' S, s y = 1 ∨ s y = -1) ∧
      ∀ p (hp : T (G p) ∈ S) (t : ℝ), |t| ≤ 1 →
        c (⟨T (G p), hp⟩, t) = T (G (p.1, p.2 + s (G p) * (t / (4 + |t|)))) := by
  obtain ⟨w, hw, hw0⟩ := h2
  obtain ⟨φ, hφ⟩ := exists_homeomorph_Ioo
  obtain ⟨n, hn, hcard, hstr⟩ := CableSurface.exists_straightened_torus_trace hT hM hSc hS hne hrep
    hw hw0 (β := fun u => r * u) (by fun_prop) (fun u => by ring)
  obtain ⟨ψ, sp, -, hψ, hsp, habs, hcol⟩ := hstr (1 / 4) (by norm_num) (by norm_num)
  set h : ℝ := 2 * π / n with hh
  have hpos : 0 < h := by positivity
  let G : C(ℝ × ℝ, Torus) := ⟨fun p => ψ.symm (expPair (p.1, r * p.1 + h * p.2)),
    ψ.symm.continuous.comp (continuous_expPair.comp (by fun_prop))⟩
  have hψG : ∀ p, ψ (G p) = expPair (p.1, r * p.1 + h * p.2) := fun p => ψ.apply_symm_apply _
  refine ⟨fun z => w (z.1, φ z.2), G, fun y => sp (ψ y) / h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hw.comp (IsOpenEmbedding.id.prodMap φ.isOpenEmbedding)
  · intro x
    rw [← hw0 x]
    exact congrArg (fun t => w (x, t)) (Subtype.ext (by simp [hφ]))
  · intro p
    have h1 := hψ (p.1, r * p.1 + h * p.2)
    rw [← hψG, ψ.injective.mem_set_image] at h1
    refine h1.trans (exists_congr fun k => ?_)
    show r * p.1 + h * p.2 = r * p.1 + k * h ↔ _
    rw [add_right_inj, mul_comm, mul_left_inj' hpos.ne']
  · intro p q hpq
    have h1 := (hψG p).symm.trans ((congrArg ψ hpq).trans (hψG q))
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h1).symm
    obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h1).symm
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hnh : 2 * π = n * h := by rw [hh, mul_div_cancel₀ _ hn0]
    have hrn : (r : ℝ) * n = r.num * Nat.card (ConnectedComponents (T ⁻¹' S)) := by
      have hrq : (r : ℝ) * r.den = r.num := by exact_mod_cast r.mul_den_eq_num
      rw [hcard, Nat.cast_mul, ← mul_assoc, hrq]
    refine ⟨l * n - m * (r.num * Nat.card (ConnectedComponents (T ⁻¹' S))),
      mul_left_cancel₀ hpos.ne' ?_⟩
    replace hm : q.1 = p.1 + m * (2 * π) := hm
    replace hl : r * q.1 + h * q.2 = r * p.1 + h * p.2 + l * (2 * π) := hl
    push_cast
    rw [← hrn]
    linear_combination hl - r * hm + (l - r * m) * hnh
  · intro β
    obtain ⟨a, ha⟩ := Circle.exp_surjective (ψ (β 0)).1
    obtain ⟨b, hb⟩ := Circle.exp_surjective (ψ (β 0)).2
    obtain ⟨θ₁, h1, -⟩ := Circle.isCoveringMap_exp.exists_path_lifts
      ⟨fun t => (ψ (β t)).1, by fun_prop⟩ a ha.symm
    obtain ⟨θ₂, h2, -⟩ := Circle.isCoveringMap_exp.exists_path_lifts
      ⟨fun t => (ψ (β t)).2, by fun_prop⟩ b hb.symm
    refine ⟨⟨fun t => (θ₁ t, (θ₂ t - r * θ₁ t) / h), by fun_prop⟩, fun t => ψ.injective ?_⟩
    rw [hψG]
    refine Prod.ext (congrFun h1 t) (Eq.trans ?_ (congrFun h2 t))
    show Circle.exp (r * θ₁ t + h * ((θ₂ t - r * θ₁ t) / h)) = Circle.exp (θ₂ t)
    rw [mul_div_cancel₀ _ hpos.ne', add_sub_cancel]
  · exact (hsp.comp ψ.continuous.continuousOn (mapsTo_image ψ _)).div_const h
  · intro y hy
    rcases eq_or_eq_neg_of_abs_eq (habs _ (mem_image_of_mem ψ hy)) with e | e
    · exact Or.inl (show sp (ψ y) / h = 1 by rw [e, div_self hpos.ne'])
    · exact Or.inr (show sp (ψ y) / h = -1 by rw [e, neg_div, div_self hpos.ne'])
  · intro p hp t ht
    have h1 : |(φ t : ℝ)| ≤ 1 / 4 := by
      rw [hφ, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 + |t|),
        div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [abs_nonneg t]
    obtain ⟨z, hz, hψz⟩ := hcol (G p) hp (φ t) h1
    refine hz.symm.trans (congrArg T (ψ.injective ?_))
    have e : (ψ (G p)).2 = Circle.exp (r * p.1 + h * p.2) := congrArg Prod.snd (hψG p)
    have e' : (ψ (G p)).1 = Circle.exp p.1 := congrArg Prod.fst (hψG p)
    refine hψz.trans (Eq.trans (Prod.ext e' ?_) (hψG _).symm)
    show (ψ (G p)).2 * Circle.exp (sp (ψ (G p)) * φ t) =
      Circle.exp (r * p.1 + h * (p.2 + sp (ψ (G p)) / h * (t / (4 + |t|))))
    rw [e, ← Circle.exp_add, hφ, mul_add h, ← mul_assoc h, mul_div_cancel₀ _ hpos.ne', add_assoc]

end Canon
