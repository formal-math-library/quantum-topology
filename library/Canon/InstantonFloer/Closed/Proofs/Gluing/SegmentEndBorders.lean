/-
Borders of the parameter glued with borders of one equation.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.PairBorder
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ParameterOrientation
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.SignAlgebra

/-!
# The border of a glued end of a segment

Glued behind a border with one equation, the border of the parameter of an exceptional solution
is the border of the parameter with that equation moved, and glued before it the same with two
equations exchanged, which reverses the orientation.  Such borders frame as soon as their
equation does not vanish on the kernel, and their sign is that of its value on the vector of sign
one.

## Main results

* `FarTopology.InstantonClosed.gluedBorder_parameterBorder`: the border before.
* `FarTopology.InstantonClosed.relSign_gluedBorder_parameterBorder`: the border after.
* `FarTopology.InstantonClosed.isPathFraming_parameterBorder_of_ne`: framings by other equations.
* `FarTopology.InstantonClosed.IsParameterSign.sign_apply`: the value on the vector of sign one.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border relSign)

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- **The border of an exceptional solution glued after one equation** is the border of the
parameter with the equation moved. -/
theorem gluedBorder_parameterBorder {bA : Border (PairPath M) (PairPath M)} (hm : bA.m = 0)
    (hn : bA.n = 1) (col : PairPath M) (c : ℝ) (i : Fin bA.n) :
    gluedBorder (parameterBorder (n := 0) col (fun _ i => i.elim0) Fin.elim0) bA (0, c) =
      parameterBorder col (fun u (_ : Fin 1) => bA.Q (shift (-c) u) i) 0 := by
  obtain ⟨m, n, ψ, Q, N⟩ := bA
  change m = 0 at hm
  change n = 1 at hn
  subst hm hn
  change Fin 1 at i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  simp only [gluedBorder, transport_shift_zero]
  simp only [parameterBorder, Border.transport, Border.append]
  congr 3
  · funext j
    fin_cases j <;> rfl
  · refine Prod.ext (funext fun u => funext fun j => ?_) (Matrix.ext fun j l => ?_)
    · fin_cases j <;> rfl
    · fin_cases j <;> fin_cases l <;> rfl

/-- **The border of an exceptional solution glued before one equation** frames with the border of
the parameter with the equation moved, of the opposite orientation. -/
theorem relSign_gluedBorder_parameterBorder {D : PairPath M → PairPath M}
    (hD : IsLinearMap ℝ fun u : orientationSubmodule e => D u)
    {bA : Border (PairPath M) (PairPath M)} (hm : bA.m = 0) (hn : bA.n = 1) (col : PairPath M)
    (c : ℝ) (i : Fin bA.n)
    (h : (gluedBorder bA (parameterBorder (n := 0) col (fun _ i => i.elim0) Fin.elim0)
      (c, 0)).IsFraming D (orientationSubmodule e) (orientationSubmodule e) (evalForms M)) :
    (parameterBorder col (fun u (_ : Fin 1) => bA.Q (shift (-c) u) i) 0).IsFraming D
        (orientationSubmodule e) (orientationSubmodule e) (evalForms M) ∧
      relSign D (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
        (parameterBorder col (fun u (_ : Fin 1) => bA.Q (shift (-c) u) i) 0)
        (gluedBorder bA (parameterBorder (n := 0) col (fun _ i => i.elim0) Fin.elim0) (c, 0)) =
          -1 := by
  rw [← gluedBorder_parameterBorder hm hn col c i]
  refine (FloerAnalysis.Orientation.relSign_append_comm hD h).imp id fun h' => h'.trans ?_
  show (-1 : ℤ) ^ (2 * bA.m + 1 * bA.n) = -1
  simp [hm, hn]

variable {L : ℝ → Pair M → Pair M} {col : PairPath M} {τ : ℝ} {v : PairPath M}

/-- **A border of the parameter with one equation not vanishing on the kernel frames**, where one
does. -/
theorem isPathFraming_parameterBorder_of_ne {Q Q' : PairPath M → Fin 1 → ℝ} {m m' : Fin 1 → ℝ}
    (hlin : IsLinearMap ℝ fun u : orientationSubmodule e => pathOperator L (fun _ => 0) u)
    (hb : IsPathFraming e L (parameterBorder col Q m)) (hv : v ∈ orientationSubmodule e)
    (hk : pathOperator L (fun _ => 0) v + τ • col = 0) (hne : Q v 0 + m 0 * τ ≠ 0)
    (hQ' : (fun u => Q' u 0) ∈ evalForms M) (hne' : Q' v 0 + m' 0 * τ ≠ 0) :
    IsPathFraming e L (parameterBorder col Q' m') := by
  obtain ⟨hψ, hQ, hadd, hsmul, hex⟩ := hb.2
  set D := pathOperator L fun _ => 0
  have hl := isLinearMap_evalForms (orientationSubmodule e) hQ'
  have hQadd : ∀ u ∈ orientationSubmodule e, ∀ w ∈ orientationSubmodule e,
      Q' (u + w) 0 = Q' u 0 + Q' w 0 := fun u hu w hw => hl.map_add ⟨u, hu⟩ ⟨w, hw⟩
  have hQsmul : ∀ (c : ℝ), ∀ u ∈ orientationSubmodule e, Q' (c • u) 0 = c * Q' u 0 :=
    fun c u hu => hl.map_smul c ⟨u, hu⟩
  have hzero : (fun _ : PairPath M => (0 : ℝ)) ∈ evalForms M := hQ (0 : Fin 2)
  have hDadd : ∀ u ∈ orientationSubmodule e, ∀ w ∈ orientationSubmodule e,
      D (u + w) = D u + D w := fun u hu w hw => hlin.map_add ⟨u, hu⟩ ⟨w, hw⟩
  have hDsmul : ∀ (c : ℝ), ∀ u ∈ orientationSubmodule e, D (c • u) = c • D u :=
    fun c u hu => hlin.map_smul c ⟨u, hu⟩
  refine ⟨hb.1, hψ, fun i => ?_, fun u hu w hw => funext fun i => ?_,
    fun c u hu => funext fun i => ?_, fun f hf y => ?_⟩
  · change Fin 2 at i
    fin_cases i
    exacts [hzero, hQ']
  · change Fin 2 at i
    fin_cases i
    exacts [(add_zero 0).symm, hQadd u hu w hw]
  · change Fin 2 at i
    fin_cases i
    exacts [(smul_zero c).symm, hQsmul c u hu]
  change Fin 2 → ℝ at y
  -- any solution and the multiple of the kernel vector
  obtain ⟨⟨u₀, p₀⟩, ⟨hu₀, he₀⟩, -⟩ := hex f hf ![y 0, 0]
  change Fin 2 → ℝ at p₀
  have he₀' := (extend_parameterBorder_apply D col Q m u₀ p₀).symm.trans he₀
  have h₀D : D u₀ + p₀ 1 • col = f := congrArg Prod.fst he₀'
  have h₀0 : p₀ 0 = y 0 := congrFun (congrArg Prod.snd he₀') (0 : Fin 2)
  set a := (y 1 - Q' u₀ 0 - m' 0 * p₀ 1) / (Q' v 0 + m' 0 * τ)
  have ha : a * (Q' v 0 + m' 0 * τ) = y 1 - Q' u₀ 0 - m' 0 * p₀ 1 := div_mul_cancel₀ _ hne'
  have hu : u₀ + a • v ∈ orientationSubmodule e :=
    add_mem hu₀ (Submodule.smul_mem _ a hv)
  refine ⟨(u₀ + a • v, ![p₀ 0, p₀ 1 + a * τ]), ⟨hu, ?_⟩, ?_⟩
  · refine (extend_parameterBorder_apply D col Q' m' _ _).trans (Prod.ext ?_ (funext fun i => ?_))
    · show D (u₀ + a • v) + (p₀ 1 + a * τ) • col = f
      rw [hDadd _ hu₀ _ (Submodule.smul_mem _ a hv), hDsmul a v hv, ← h₀D,
        show D u₀ + a • D v + (p₀ 1 + a * τ) • col = D u₀ + p₀ 1 • col + a • (D v + τ • col) by
          module, hk, smul_zero, add_zero]
    · change Fin 2 at i
      fin_cases i
      · exact h₀0
      · show Q' (u₀ + a • v) 0 + m' 0 * (p₀ 1 + a * τ) = y 1
        rw [hQadd _ hu₀ _ (Submodule.smul_mem _ a hv), hQsmul a v hv]
        linear_combination ha
  · rintro ⟨w, p⟩ ⟨hw, hwe⟩
    change Fin 2 → ℝ at p
    have hwe' := (extend_parameterBorder_apply D col Q' m' w p).symm.trans hwe
    have hwD : D w + p 1 • col = f := congrArg Prod.fst hwe'
    have hw0 : p 0 = y 0 := congrFun (congrArg Prod.snd hwe') (0 : Fin 2)
    have hw1 : Q' w 0 + m' 0 * p 1 = y 1 := congrFun (congrArg Prod.snd hwe') (1 : Fin 2)
    -- the difference to the first solution is a multiple of the kernel vector
    have hd : w - u₀ ∈ orientationSubmodule e := sub_mem hw hu₀
    set b := (Q (w - u₀) 0 + m 0 * (p 1 - p₀ 1)) / (Q v 0 + m 0 * τ)
    have hb' : b * (Q v 0 + m 0 * τ) = Q (w - u₀) 0 + m 0 * (p 1 - p₀ 1) :=
      div_mul_cancel₀ _ hne
    have hDd : D (w - u₀) + (p 1 - p₀ 1) • col = 0 := by
      have h : D (w - u₀) = D w - D u₀ := hlin.map_sub ⟨w, hw⟩ ⟨u₀, hu₀⟩
      rw [h, sub_smul, show D w - D u₀ + (p 1 • col - p₀ 1 • col) =
        D w + p 1 • col - (D u₀ + p₀ 1 • col) by abel, hwD, h₀D, sub_self]
    have key : w - u₀ = b • v ∧ p 1 - p₀ 1 = b * τ := by
      have h1 : ∀ (z : PairPath M) (t : ℝ), z ∈ orientationSubmodule e → D z + t • col = 0 →
          Q z 0 + m 0 * t = 0 → z = 0 ∧ t = 0 := fun z t hz hzD hzQ => by
        have h := (hex 0 (zero_mem _) 0).unique (y₁ := (z, ![0, t])) (y₂ := (0, 0))
          ⟨hz, (extend_parameterBorder_apply D col Q m z _).trans (Prod.ext hzD
            (funext fun i => by
              change Fin 2 at i
              fin_cases i
              exacts [rfl, hzQ]))⟩
          ⟨zero_mem _, (extend_parameterBorder_apply D col Q m 0 0).trans (Prod.ext
            (by simpa using hlin.map_zero) (funext fun i => by
              change Fin 2 at i
              fin_cases i
              · rfl
              · have hz0 : Q 0 0 = 0 := congrFun (hb.2.Q_zero (zero_mem _)) (1 : Fin 2)
                show Q 0 0 + m 0 * (0 : ℝ) = 0
                rw [hz0, mul_zero, add_zero]))⟩
        exact ⟨congrArg Prod.fst h, congrFun (congrArg Prod.snd h) (1 : Fin 2)⟩
      obtain ⟨hz, ht⟩ := h1 (w - u₀ + (-b) • v) (p 1 - p₀ 1 + -b * τ)
        (add_mem hd (Submodule.smul_mem _ _ hv))
        (by rw [hDadd _ hd _ (Submodule.smul_mem _ _ hv), hDsmul _ v hv,
          show D (w - u₀) + (-b) • D v + (p 1 - p₀ 1 + -b * τ) • col =
            D (w - u₀) + (p 1 - p₀ 1) • col + (-b) • (D v + τ • col) by module,
          hDd, hk, smul_zero, add_zero])
        (by
          have h := congrFun (hadd _ hd _ (Submodule.smul_mem _ (-b) hv)) (1 : Fin 2)
          have h' := congrFun (hsmul (-b) v hv) (1 : Fin 2)
          change Q (w - u₀ + (-b) • v) 0 = Q (w - u₀) 0 + Q ((-b) • v) 0 at h
          change Q ((-b) • v) 0 = -b * Q v 0 at h'
          rw [h, h']
          linear_combination -hb')
      exact ⟨by rwa [neg_smul, ← sub_eq_add_neg, sub_eq_zero] at hz, by linarith⟩
    obtain ⟨hwv, hpt⟩ := key
    have hw' : w = u₀ + b • v := by rw [← hwv, add_sub_cancel]
    have hab : b = a := by
      rw [hw', hQadd _ hu₀ _ (Submodule.smul_mem _ b hv), hQsmul b v hv,
        show p 1 = p₀ 1 + b * τ by linarith] at hw1
      refine mul_right_cancel₀ hne' ?_
      rw [ha]
      linear_combination hw1
    refine Prod.ext (by rw [hw', hab]) (funext fun i => ?_)
    change Fin 2 at i
    fin_cases i
    · exact hw0.trans h₀0.symm
    · show p 1 = p₀ 1 + a * τ
      rw [← hab]
      linarith

variable {fα fβ : Border (PairPath M) (PairPath M)}

/-- **The value on the vector of sign one**: the sign of a border of the parameter with one
equation is that of the value of the equation there. -/
theorem IsParameterSign.sign_apply (hs : IsParameterSign e L col fα fβ τ v 1)
    (h : IsSwitchable e L fα fβ) (hv : v ∈ orientationSubmodule e)
    (hk : pathOperator L (fun _ => 0) v + τ • col = 0) {Q' : PairPath M → Fin 1 → ℝ}
    {m' : Fin 1 → ℝ} (hb' : IsPathFraming e L (parameterBorder col Q' m')) {ρ : ℤ}
    (hρ : IsPathSign e L (parameterBorder col Q' m') fα fβ ρ) :
    ρ = 1 ∧ 0 < Q' v 0 + m' 0 * τ ∨ ρ = -1 ∧ Q' v 0 + m' 0 * τ < 0 := by
  obtain ⟨Q, m, hb, hpos, hp⟩ := hs
  have hu := h.isUnit_of_isPathSign hb' hρ
  have key := h.eq_relSign_mul hb hb' hp hρ
  rw [relSign_parameterBorder h.linear hv hk hb'.2 hb.2 hpos.ne', mul_one] at key
  rcases lt_trichotomy (Q' v 0 + m' 0 * τ) 0 with hQ | hQ | hQ
  · exact .inr ⟨by rw [key, sign_neg (div_neg_of_neg_of_pos hQ hpos)]; rfl, hQ⟩
  · rw [hQ, zero_div, sign_zero] at key
    simp [key] at hu
  · exact .inl ⟨by rw [key, sign_pos (div_pos hQ hpos)]; rfl, hQ⟩

end FarTopology.InstantonClosed

end
