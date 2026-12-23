/-
The completeness equations of two generators of the group of each cusp torus.
-/
import Canon.Lemmas.Checks.CuspLoop.TorusGenerators
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.KnotResurgence.CuspCurve

/-!
# The completeness equations of two generators

Let two elements generate the fundamental group of each cusp torus of an ideal triangulation.  Each
of them is the class of a simple closed curve, since its winding numbers are coprime, and so it is
represented by a normal loop.  The shapes are complete exactly when they solve the edge equations
and these loops have holonomy one.

## Main results

* `TuraevViro.GluedTetrahedra.isCompleteShape_iff_two_generators`: the completeness equations for
  two generators of each group.
* `Checks.CompletenessEquations.exists_runsAlong`: a normal loop in the class of a generator.

## See more

* J. Purcell, *Hyperbolic Knot Theory*, 4.3
-/

noncomputable section

open Function TuraevViro TuraevViro.GluedTetrahedra UpperHalfSpace SpineCalculus
open SpineCalculus.Peripheral FundamentalGroup

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

namespace Checks.CompletenessEquations

/-- Each element of the fundamental group is the class of a closed curve. -/
theorem exists_curve {X : Type*} [TopologicalSpace X] {x : X} (g : FundamentalGroup X x) :
    ∃ μ : C(Circle, X), RepresentsLoop g μ := by
  induction g using Quotient.inductionOn with | h p =>
  obtain ⟨c, hc⟩ := Published3.exists_circlePath_eq (γ := p.toContinuousMap)
    (p.source.trans p.target.symm)
  exact ⟨c, representsLoop_fromPath p c fun s => congrArg (fun f : C(unitInterval, X) => f s) hc⟩

/-- The curve on the torus that winds `m` times along the first and `n` times along the second
factor. -/
def windingCurve (m n : ℤ) : C(Circle, Circle × Circle) :=
  (⟨fun θ : Circle => θ ^ m, continuous_zpow m⟩ : C(Circle, Circle)).prodMk
    ⟨fun θ : Circle => θ ^ n, continuous_zpow n⟩

/-- For coprime winding numbers the curve is simple. -/
theorem injective_windingCurve {m n : ℤ} (h : IsCoprime m n) : Injective (windingCurve m n) := by
  obtain ⟨a, b, hab⟩ := h
  intro θ θ' e
  have e1 : θ ^ m = θ' ^ m := congrArg Prod.fst e
  have e2 : θ ^ n = θ' ^ n := congrArg Prod.snd e
  rw [← zpow_one θ, ← zpow_one θ', ← hab, zpow_add, zpow_add, mul_comm a, mul_comm b, zpow_mul,
    zpow_mul, zpow_mul, zpow_mul, e1, e2]

/-- The winding numbers of one of two generators of the group of a torus are coprime. -/
theorem isCoprime_degree {X : Type*} [TopologicalSpace X] (H : X ≃ₜ Circle × Circle) {x : X}
    {g g' : FundamentalGroup X x} (hg : Subgroup.closure {g, g'} = ⊤) {ν : C(Circle, X)}
    (hν : RepresentsLoop g ν) :
    IsCoprime (Circle.degree ((ContinuousMap.fst.comp (H : C(X, Circle × Circle))).comp ν))
      (Circle.degree ((ContinuousMap.snd.comp (H : C(X, Circle × Circle))).comp ν)) := by
  let π₁ : C(X, Circle) := ContinuousMap.fst.comp (H : C(X, Circle × Circle))
  let π₂ : C(X, Circle) := ContinuousMap.snd.comp (H : C(X, Circle × Circle))
  let D := (Bruschlinsky.loopDegree x π₁).prod (Bruschlinsky.loopDegree x π₂)
  have := H.symm.surjective.pathConnectedSpace H.symm.continuous
  have hD (v : ℤ × ℤ) : ∃ a b : ℤ, a * (D g).1.toAdd + b * (D g').1.toAdd = v.1 ∧
      a * (D g).2.toAdd + b * (D g').2.toAdd = v.2 := by
    obtain ⟨w, hw⟩ := exists_representsLoop x
      ((H.symm : C(Circle × Circle, X)).comp (windingCurve v.1 v.2))
    have h1 : D w ∈ Subgroup.closure {D g, D g'} := by
      rw [← Set.image_pair, ← MonoidHom.map_closure, hg]
      exact ⟨w, Subgroup.mem_top w, rfl⟩
    obtain ⟨a, b, h2⟩ := Subgroup.mem_closure_pair.1 h1
    refine ⟨a, b, ?_, ?_⟩
    · have h3 := congrArg (fun v => Multiplicative.toAdd v.1) h2
      refine (by simpa using h3 : _ = (D w).1.toAdd).trans ((toAdd_loopDegree hw π₁).trans
        (Eq.trans (congrArg Circle.degree ?_) (Circle.degree_zpow v.1)))
      ext θ
      simp [π₁, windingCurve]
    · have h3 := congrArg (fun v => Multiplicative.toAdd v.2) h2
      refine (by simpa using h3 : _ = (D w).2.toAdd).trans ((toAdd_loopDegree hw π₂).trans
        (Eq.trans (congrArg Circle.degree ?_) (Circle.degree_zpow v.2)))
      ext θ
      simp [π₂, windingCurve]
  rw [← toAdd_loopDegree hν, ← toAdd_loopDegree hν]
  change IsCoprime (D g).1.toAdd (D g).2.toAdd
  obtain ⟨a, b, h1, h2⟩ := hD (1, 0)
  obtain ⟨c, d, -, h4⟩ := hD (0, 1)
  exact ⟨(a * d - b * c) * (D g').2.toAdd, -((a * d - b * c) * (D g').1.toAdd), by
    linear_combination (c * (D g).2.toAdd + d * (D g').2.toAdd) * h1 + h4 -
      (c * (D g).1.toAdd + d * (D g').1.toAdd) * h2⟩

/-- Each of two generators of the group of a cusp torus is the class of a normal loop. -/
theorem exists_runsAlong (hT : T.IsTorusCusped) {h : T.Cusp} {x : T.cuspTorus h}
    {g g' : FundamentalGroup (T.cuspTorus h) x} (hg : Subgroup.closure {g, g'} = ⊤) :
    ∃ L : T.CuspLoop, RunsAlong L g := by
  let H := (nonempty_homeomorph_cuspTorus hT h).some
  obtain ⟨ν, hν⟩ := exists_curve g
  have hmn := isCoprime_degree H hg hν
  set m := Circle.degree
    ((ContinuousMap.fst.comp (H : C(T.cuspTorus h, Circle × Circle))).comp ν) with hm
  set n := Circle.degree
    ((ContinuousMap.snd.comp (H : C(T.cuspTorus h, Circle × Circle))).comp ν) with hn
  let μ : C(Circle, T.cuspTorus h) := (H.symm : C(Circle × Circle, _)).comp (windingCurve m n)
  have hμν : μ.Homotopic ν := by
    obtain ⟨F⟩ := homotopic_prodMk (w := (H : C(T.cuspTorus h, Circle × Circle)).comp ν)
      (hm.symm.trans (Circle.degree_zpow m).symm) (hn.symm.trans (Circle.degree_zpow n).symm)
    exact ContinuousMap.Homotopic.symm ⟨⟨⟨fun p => H.symm (F p), by fun_prop⟩,
      fun θ => by simp, fun θ => by simp [μ, windingCurve]⟩⟩
  obtain ⟨L, hL⟩ := exists_cuspLoop_represents hT
    (μ := (⟨Subtype.val, continuous_subtype_val⟩ : C(T.cuspTorus h, M)).comp μ)
    (Subtype.val_injective.comp (H.symm.injective.comp (injective_windingCurve hmn)))
    (fun θ => ⟨h, (μ θ).2⟩) (by
      rintro ⟨b, ⟨F⟩⟩
      have hS (p : unitInterval × Circle) : F p ∈ T.truncationSurface :=
        iUnion_cuspTorus hT.1.1 ▸ Set.mem_iUnion.2 (F.prop p.1 p.2)
      have hdeg (π : C(T.cuspTorus h, Circle)) : Circle.degree (π.comp μ) = 0 := by
        obtain ⟨ℓ, h1, -⟩ := exists_coordinate_cusp hT h π
        refine (Circle.degree_eq_of_homotopic (g := ContinuousMap.const Circle
          (ℓ ⟨F (1, 1), hS (1, 1)⟩)) ⟨⟨⟨fun p => ℓ ⟨F p, hS p⟩, by fun_prop⟩,
            fun θ => ?_, fun θ => ?_⟩⟩).trans (Circle.degree_const _)
        · have e : F (0, θ) = μ θ := F.apply_zero θ
          exact (congrArg ℓ (Subtype.ext e)).trans (h1 (μ θ) (e.subst (hS (0, θ))))
        · exact congrArg ℓ (Subtype.ext ((F.apply_one θ).trans (F.apply_one 1).symm))
      have h1 := hdeg (ContinuousMap.fst.comp (H : C(T.cuspTorus h, Circle × Circle)))
      have h2 := hdeg (ContinuousMap.snd.comp (H : C(T.cuspTorus h, Circle × Circle)))
      rw [show (ContinuousMap.fst.comp (H : C(T.cuspTorus h, Circle × Circle))).comp μ =
        ⟨fun θ : Circle => θ ^ m, continuous_zpow m⟩ by ext; simp [μ, windingCurve],
        Circle.degree_zpow] at h1
      rw [show (ContinuousMap.snd.comp (H : C(T.cuspTorus h, Circle × Circle))).comp μ =
        ⟨fun θ : Circle => θ ^ n, continuous_zpow n⟩ by ext; simp [μ, windingCurve],
        Circle.degree_zpow] at h2
      rw [h1, h2] at hmn
      exact not_isCoprime_zero_zero hmn)
  obtain ⟨F⟩ := hμν
  exact ⟨L, ν, hν, hL.of_homotopicWith ⟨⟨⟨⟨fun p => (F p : M), by fun_prop⟩, fun θ => by simp,
    fun θ => by simp⟩, fun t θ => ⟨h, (F (t, θ)).2⟩⟩⟩⟩

end Checks.CompletenessEquations

open Checks.CompletenessEquations

/-- **The completeness equations of two generators.**  Let `α` and `β` generate the fundamental
group of each cusp torus.  They are classes of normal loops, and for any such loops the shapes are
complete exactly when they are nondegenerate, solve the edge equations and give both loops holonomy
one at each cusp. -/
theorem TuraevViro.GluedTetrahedra.isCompleteShape_iff_two_generators (hT : T.IsTorusCusped)
    (x : ∀ h, T.cuspTorus h) (α β : ∀ h, FundamentalGroup (T.cuspTorus h) (x h))
    (hαβ : ∀ h, Subgroup.closure {α h, β h} = ⊤) :
    (∃ A B : T.Cusp → T.CuspLoop, ∀ h, RunsAlong (A h) (α h) ∧ RunsAlong (B h) (β h)) ∧
    ∀ A B : T.Cusp → T.CuspLoop, (∀ h, RunsAlong (A h) (α h) ∧ RunsAlong (B h) (β h)) →
      ∀ z : T.Tet → ℂ, T.IsCompleteShape z ↔ (∀ t, z t ≠ 0 ∧ z t ≠ 1) ∧
        (∀ e, ∏ t, ∏ j, edgeParameters (z t) j ^ T.edgeCount e t j = 1) ∧
          ∀ h, (A h).holonomy z = 1 ∧ (B h).holonomy z = 1 := by
  refine ⟨?_, fun A B hAB z => ?_⟩
  · choose A hA using fun h => exists_runsAlong hT (hαβ h)
    choose B hB using fun h => exists_runsAlong hT (g' := α h) (by rw [Set.pair_comm, hαβ h])
    exact ⟨A, B, fun h => ⟨hA h, hB h⟩⟩
  · rw [isCompleteShape_iff_generators hT (ι := fun _ => Fin 2) (fun h => ![A h, B h]) x
      (fun h => ![α h, β h]) (fun h i => ?_) fun h => by simpa [Set.pair_comm (α h)] using hαβ h]
    · simp [Fin.forall_fin_two]
    · fin_cases i
      exacts [(hAB h).1, (hAB h).2]

end
