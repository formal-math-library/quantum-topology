/-
The boundary pair of a fibred solid torus is the slope along which it is sewn in.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.Model
import Canon.Lemmas.MarkedSurface.TorusLoop.Classify
import Canon.Lemmas.Surface.Circle
import Canon.Lemmas.Topology.TorusLoop
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Boundary pairs of fibred solid tori as filling slopes

A Seifert fibred space is built from a circle bundle over a surface with boundary: a solid torus is
sewn into each boundary torus so that the boundary of its meridian disc becomes the curve
`α d + β f`, where `d` is the boundary of a section and `f` is a fibre.  For a solid torus fibred
with the type `(p, α)` the pair `(α, β)` can be given by equations between winding numbers.  Here
these are compared with the curves themselves.

## Main result

* `Checks.BoundaryPair.exists_winding_iff`: the equations hold exactly when the boundary of the
  meridian disc is homotopic on the boundary torus to `α d + β f`.
-/

open Set Manifold3 Torus Function

noncomputable section

namespace Checks.BoundaryPair

/-- The class of the product of powers of two loops on the torus. -/
theorem loopClass_zpow_mul_zpow (c h : C(Circle, Circle × Circle)) (m n : ℤ) :
    loopClass (c ^ m * h ^ n) = m • loopClass c + n • loopClass h := by
  ext i
  fin_cases i
  · exact Circle.degree_zpow_mul_zpow (ContinuousMap.fst.comp c) (ContinuousMap.fst.comp h) m n
  · exact Circle.degree_zpow_mul_zpow (ContinuousMap.snd.comp c) (ContinuousMap.snd.comp h) m n

/-- Two loops on the torus are freely homotopic exactly when they have the same class. -/
theorem homotopic_iff_loopClass_eq {c c' : C(Circle, Circle × Circle)} :
    c.Homotopic c' ↔ loopClass c = loopClass c' :=
  ⟨loopClass_eq_of_homotopic, homotopic_of_loopClass_eq⟩

/-- For coprime exponents the power loop runs once along its image. -/
theorem powerLoop_injective {a b : ℤ} (h : IsCoprime a b) : Injective (powerLoop a b) :=
  fun s t hst => by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hst
    refine div_eq_one.1 (eq_one_of_zpow_eq_one h ?_ ?_)
    · rw [div_zpow, div_eq_one]
      exact h₁
    · rw [div_zpow, div_eq_one]
      exact h₂

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M}
  {F : Metric.closedBall (0 : ℂ) 1 × Circle → M} {p α : ℤ}

/-- The boundary torus of a parametrised solid torus. -/
def torusPoint (F : Metric.closedBall (0 : ℂ) 1 × Circle → M) (x : Circle × Circle) : M :=
  F (⟨(x.1 : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe x.1).le⟩, x.2)

omit [TopologicalSpace M] in
/-- The boundary torus of an embedded solid torus is embedded. -/
theorem torusPoint_injective (hF : Injective F) : Injective (torusPoint F) := fun x y hxy => by
  have h := hF hxy
  exact Prod.ext (Circle.ext (congrArg (fun q => (q.1 : ℂ)) h)) (Prod.ext_iff.1 h).2

variable (hfib : Setoid.comap F S.fibres = fibredSolidTorus p α)
  (hrange : ∀ x y, S.fibres x y → x ∈ range F → y ∈ range F)

include hfib hrange

/-- The points on the fibre of a point of the boundary torus are its translates by `(θ ^ p, θ ^ α)`,
`θ` in the circle. -/
theorem fibres_torusPoint_iff {m : M} {x : Circle × Circle} :
    S.fibres m (torusPoint F x) ↔ ∃ θ, torusPoint F (powerLoop p α θ * x) = m := by
  have h : ∀ y z, S.fibres (F y) (F z) ↔ fibredSolidTorus p α y z := fun y z => by
    rw [← hfib]
    rfl
  constructor
  · intro hm
    obtain ⟨y, rfl⟩ := hrange _ _ (S.fibres.symm' hm) ⟨_, rfl⟩
    obtain ⟨θ, h₁, h₂⟩ := (h _ _).1 (S.fibres.symm' hm)
    exact ⟨θ, congrArg F (Prod.ext (Subtype.ext h₁.symm) h₂.symm)⟩
  · rintro ⟨θ, rfl⟩
    exact S.fibres.symm' ((h _ _).2 ⟨θ, rfl, rfl⟩)

/-- A loop that runs once along a fibre of the boundary torus has the class `± (p, α)`. -/
theorem loopClass_fibre (hF : Injective F) (hpα : IsCoprime p α) {f : C(Circle, Circle × Circle)}
    (hf : Injective f) (hS : range (torusPoint F ∘ f) ∈ S.fibres.classes) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ loopClass f = ![s * p, s * α] := by
  obtain ⟨m, hm⟩ := hS
  have h1 : torusPoint F (f 1) ∈ {x | S.fibres x m} :=
    hm ▸ mem_range_self (f := torusPoint F ∘ f) 1
  let g : C(Circle, Circle × Circle) :=
    powerLoop p α ^ (1 : ℤ) * ContinuousMap.const Circle (f 1) ^ (1 : ℤ)
  have hg : ∀ θ, g θ = powerLoop p α θ * f 1 := fun θ => by simp [g]
  have hgf : range g = range f := by
    refine (torusPoint_injective hF).image_injective ?_
    rw [← range_comp, ← range_comp, hm]
    refine Set.ext fun m' => Iff.trans ?_
      ((fibres_torusPoint_iff hfib hrange).symm.trans ⟨fun h => S.fibres.trans' h h1,
        fun h => S.fibres.trans' h (S.fibres.symm' h1)⟩)
    simp [hg]
  have hgi : Injective g := fun s t hst =>
    powerLoop_injective hpα (mul_right_cancel ((hg s).symm.trans (hst.trans (hg t))))
  have hgc : loopClass g = ![p, α] := by
    rw [loopClass_zpow_mul_zpow, loopClass_powerLoop, loopClass_const]
    simp
  rcases loopClass_eq_or_eq_neg_of_range_eq hgi hf hgf with h | h
  · exact ⟨1, Or.inl rfl, by simp [h, hgc]⟩
  · exact ⟨-1, Or.inr rfl, by simp [h, hgc]⟩

/-- **Boundary pairs are filling slopes.**  Let the solid torus `F` be fibred with the type
`(p, α)`.  A curve of the class `(a, d)` that runs once around the trace of `σ` on the boundary
torus, and a sign `s` for the fibres, of the class `s (p, α)`, solve the equations
`α (a, d) + β s (p, α) = (1, 0)` exactly when there are a curve `Q` that runs once around the trace
of `σ` and a curve `H` that runs once along a fibre such that the boundary of the meridian disc is
homotopic to `α Q + β H`. -/
theorem exists_winding_iff (hF : Injective F) (hpα : IsCoprime p α) {σ : Set M} {β δ : ℤ} :
    (∃ (c : C(Circle, Circle × Circle)) (a d s : ℤ), Injective c ∧
      range (fun t => torusPoint F (c t)) = σ ∩ range (torusPoint F) ∧
      c.Homotopic (powerLoop a d) ∧ (s = 1 ∨ s = -1) ∧ a * (s * α) - d * (s * p) = δ ∧
      α * a + β * (s * p) = 1 ∧ α * d + β * (s * α) = 0) ↔
    ∃ Q H : C(Circle, Circle × Circle), Injective Q ∧ Injective H ∧
      range (torusPoint F ∘ Q) = σ ∩ range (torusPoint F) ∧
      range (torusPoint F ∘ H) ∈ S.fibres.classes ∧
      loopClass Q 0 * loopClass H 1 - loopClass Q 1 * loopClass H 0 = δ ∧
      loopFst.Homotopic (Q ^ α * H ^ β) := by
  constructor
  · rintro ⟨c, a, d, s, hc, hr, hh, hs, h₁, h₂, h₃⟩
    have hcc : loopClass c = ![a, d] :=
      (homotopic_iff_loopClass_eq.1 hh).trans (loopClass_powerLoop a d)
    refine ⟨c, powerLoop (s * p) (s * α), hc, powerLoop_injective ?_, hr, ?_, ?_, ?_⟩
    · rcases hs with rfl | rfl
      · simpa using hpα
      · simpa using hpα.neg_neg
    · refine ⟨torusPoint F 1, Set.ext fun m =>
        Iff.trans ?_ (fibres_torusPoint_iff hfib hrange).symm⟩
      rcases hs with rfl | rfl
      · simp
      · refine ⟨?_, ?_⟩
        · rintro ⟨θ, rfl⟩
          exact ⟨θ⁻¹, by simp [powerLoop_apply]⟩
        · rintro ⟨θ, rfl⟩
          exact ⟨θ⁻¹, by simp [powerLoop_apply]⟩
    · rw [hcc, loopClass_powerLoop]
      exact h₁
    · refine homotopic_iff_loopClass_eq.2 ?_
      rw [loopClass_loopFst, loopClass_zpow_mul_zpow, hcc, loopClass_powerLoop]
      ext i
      fin_cases i
      · simpa using h₂.symm
      · simpa using h₃.symm
  · rintro ⟨c, f, hc, hf, hr, hS, h, hm⟩
    obtain ⟨s, hs, hfc⟩ := loopClass_fibre hfib hrange hF hpα hf hS
    have hm' := loopClass_eq_of_homotopic hm
    rw [loopClass_loopFst, loopClass_zpow_mul_zpow, hfc] at hm'
    rw [hfc] at h
    refine ⟨c, loopClass c 0, loopClass c 1, s, hc, hr, homotopic_iff_loopClass_eq.2
      (.trans ?_ (loopClass_powerLoop _ _).symm), hs, h, ?_, ?_⟩
    · ext i
      fin_cases i <;> rfl
    · simpa using (congrFun hm' 0).symm
    · simpa using (congrFun hm' 1).symm

end Checks.BoundaryPair
