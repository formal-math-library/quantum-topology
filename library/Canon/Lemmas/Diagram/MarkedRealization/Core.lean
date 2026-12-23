/-
The cores of a framed link of a marked diagram on a surface.
-/
import Canon.Lemmas.Diagram.MarkedChart
import Canon.Lemmas.Diagram.MarkedImage
import Canon.Lemmas.Diagram.MarkedRealization.Lift
import Canon.Lemmas.Diagram.MarkedRealization.Shadow
import Canon.Lemmas.Diagram.MarkedShadow.Chart
import Canon.Lemmas.Manifold.CurveCrossings

/-!
# Lifting the curves of a marked diagram

Let `p : M → F` be a smooth `I`-bundle with zero section `sec` over a surface, with oriented
total space, and `D` a marked diagram on `F`.  This file lifts the curves of `D` to pairwise
disjoint embedded closed curves in the interior of `M` of which `D` is a marked shadow
(`Diagram.MarkedDiagram.exists_cores`): away from the vertices the lifts run in the zero
section, and near a vertex the two branches are raised to opposite heights in a fibre chart
around the fibre over the vertex.  The height of the branch through the parameter point
`(i, s)` is the determinant, in the base chart, of the half-branch through `(i, s)` which bounds
the marked corner and the half-branch of the other branch which bounds it; so the two heights
are opposite and nonzero, and the marked corner decides which branch is the upper one.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Diagram

namespace MarkedDiagram

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {n : ℕ}

/-- The half-branch which bounds the marked corner is the same for two parameters of the same
point of a circle. -/
theorem cornerBranch_eq_of_sameParam (D : MarkedDiagram J F n) {i j : Fin n} {s t : ℝ}
    (h : SameParam i j s t) :
    (fun τ : ℝ => D i (s + D.aheadSign i s * τ)) = fun τ => D j (t + D.aheadSign j t * τ) := by
  funext τ
  rw [D.aheadSign_eq_of_sameParam h]
  obtain ⟨rfl, m, hm⟩ := h
  have h2 := D.apply_sub_int_mul i (s + D.aheadSign i t * τ) m
  rw [← h2]
  congr 1
  linarith

/-- At a vertex of a marked diagram the determinant of the two marked directions, read in smooth
local coordinates, does not vanish. -/
theorem planeDet_markedDir_ne_zero (D : MarkedDiagram J F n)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    (he : ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ e.symm e.target) {i j : Fin n}
    {s t : ℝ} (h : D i s = D j t) (hne : ¬ SameParam i j s t) (hs : D i s ∈ e.source) :
    planeDet (D.markedDir e i s) (D.markedDir e j t) ≠ 0 := by
  have hsign : ∀ (k : Fin n) (u : ℝ), D.aheadSign k u ≠ 0 := by
    intro k u
    unfold aheadSign
    split_ifs <;> norm_num
  exact planeDet_ne_zero_of_linearIndependent (linearIndependent_smul_smul
    (D.linearIndependent_deriv_chart he he' h hne hs) (hsign i s) (hsign j t))

variable [IsManifold J ∞ F]

/-- **The cores of a framed link of a marked diagram.**  In an oriented smooth `I`-bundle with
zero section over a Hausdorff surface, the curves of a marked diagram `D` lift to smooth closed
curves `c i` in the interior of the total space, pairwise disjoint and embedded, of which `D` is
a marked shadow: at every vertex the branch which is the upper one in the fibre passes over the
other one for the marked corner. -/
theorem exists_cores [T2Space F] (hE : Module.finrank ℝ E = 3) (hE' : Module.finrank ℝ E' = 2)
    (o : Manifold.Orientation I M) {p : M → F} {sec : F → M}
    (hps : Manifold.IsIBundleWithZeroSection I J p sec) (D : MarkedDiagram J F n) :
    ∃ c : Fin n → ℝ → M, (∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (c i)) ∧
      (∀ i, Function.Periodic (c i) (2 * Real.pi)) ∧ (∀ i s, I.IsInteriorPoint (c i s)) ∧
      (∀ i j s t, c i s = c j t → SameParam i j s t) ∧ D.IsMarkedShadow o p c := by
  have hfib : Skein.Fibred.IsFibred o p :=
    Skein.Fibred.isFibred_of_isIBundleWithZeroSection hE hE' hps o
  have hsec := hps.isSectioned
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  -- a fibre chart around the fibre over every interior point of the surface
  have hchart : ∀ x : {x : F // J.IsInteriorPoint x},
      ∃ e ψ, Skein.Fibred.IsFibreChart o p e ψ ∧ x.1 ∈ e.source := by
    intro x
    obtain ⟨e, ψ, h, hxe⟩ := hfib (sec x.1) (hsec.isInteriorPoint_section x.2)
    rw [hsec.proj_section] at hxe
    exact ⟨e, ψ, h, hxe⟩
  choose ce cψ hce using hchart
  set e₀ : Fin n → ℝ → OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)) :=
    fun k u => ce ⟨D k u, D.interior' k u⟩ with he₀
  set ψ₀ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3) → M :=
    fun k u => cψ ⟨D k u, D.interior' k u⟩ with hψ₀
  have he₀eq : ∀ {k l : Fin n} {u v : ℝ}, D k u = D l v → e₀ k u = e₀ l v := fun h =>
    congrArg ce (Subtype.ext h)
  have hψ₀eq : ∀ {k l : Fin n} {u v : ℝ}, D k u = D l v → ψ₀ k u = ψ₀ l v := fun h =>
    congrArg cψ (Subtype.ext h)
  -- the height of a branch at a vertex
  have hη : ∀ (k : Fin n) (u : ℝ), ∃ η : ℝ, ∀ l v, D k u = D l v → ¬ SameParam k l u v →
      η = planeDet (deriv (fun τ => e₀ k u (D k (u + D.aheadSign k u * τ))) 0)
        (deriv (fun τ => e₀ k u (D l (v + D.aheadSign l v * τ))) 0) := by
    intro k u
    by_cases hv : ∃ l v, D k u = D l v ∧ ¬ SameParam k l u v
    · obtain ⟨l₀, v₀, h0, hn0⟩ := hv
      refine ⟨planeDet (deriv (fun τ => e₀ k u (D k (u + D.aheadSign k u * τ))) 0)
        (deriv (fun τ => e₀ k u (D l₀ (v₀ + D.aheadSign l₀ v₀ * τ))) 0), fun l v hlv hn => ?_⟩
      have hsame : SameParam l₀ l v₀ v := by
        rcases D.no_triple h0.symm hlv with h1 | h1 | h1
        · exact absurd h1.symm hn0
        · exact absurd h1 hn
        · exact h1
      have hbr : (fun τ => e₀ k u (D l₀ (v₀ + D.aheadSign l₀ v₀ * τ))) =
          fun τ => e₀ k u (D l (v + D.aheadSign l v * τ)) := by
        funext τ
        rw [congrFun (D.cornerBranch_eq_of_sameParam hsame) τ]
      rw [hbr]
    · exact ⟨0, fun l v hlv hn => absurd ⟨l, v, hlv, hn⟩ hv⟩
  choose η hη using hη
  -- the parameters of the vertices on each circle
  set Q : Fin n → Set ℝ := fun k =>
    {q | q ∈ Ico 0 (2 * Real.pi) ∧ ∃ l v, D k q = D l v ∧ ¬ SameParam k l q v} with hQ
  have hQfin : ∀ k, (Q k).Finite := by
    intro k
    have hfin := Manifold.finite_crossingParams hpi (n := ∞) (by simp) D.toFun D.contMDiff'
      D.periodic' D.mfderiv_ne_zero' (fun i j s t h hn => D.transversal' i j s t h hn)
    exact hfin.preimage (f := fun q : ℝ => (k, q)) (Prod.mk_right_injective k).injOn
  have hQcos : ∀ k, ∀ q ∈ Q k, ∀ q' ∈ Q k, q' ≠ q → Real.cos (q' - q) ≠ 1 := by
    intro k q hq q' hq' hne hcos
    obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).1 hcos
    have h1 := hq.1.1
    have h2 := hq.1.2
    have h3 := hq'.1.1
    have h4 := hq'.1.2
    have hm1 : (m : ℝ) < 1 := by nlinarith
    have hm2 : (-1 : ℝ) < m := by nlinarith
    have hm0 : m = 0 := by
      have h5 : m < 1 := by exact_mod_cast hm1
      have h6 : -1 < m := by exact_mod_cast hm2
      omega
    rw [hm0] at hm
    apply hne
    simp at hm
    linarith
  have hlift := fun k => Skein.Fibred.exists_contMDiff_lift_fibreRaise hsec (D.contMDiff' k)
    (D.periodic' k) (D.interior' k) (e₀ k) (ψ₀ k) (η k) (hQfin k) (hQcos k)
    (fun q _ => hce ⟨D k q, D.interior' k q⟩)
  choose c hc hper hint hpc hraise using hlift
  -- near a parameter of a vertex the lift is the raised zero section
  have claim : ∀ k u l v, D k u = D l v → ¬ SameParam k l u v →
      ∀ᶠ u' in 𝓝 u, c k u' = Skein.Fibred.fibreRaise (ψ₀ k u) (sec (D k u'))
        (planeDet (deriv (fun τ => e₀ k u (D k (u + D.aheadSign k u * τ))) 0)
          (deriv (fun τ => e₀ k u (D l (v + D.aheadSign l v * τ))) 0)) := by
    intro k u l v hkl hn
    set q : ℝ := toIcoMod hpi 0 u with hq
    set m : ℤ := toIcoDiv hpi 0 u with hm
    have hu : q + m * (2 * Real.pi) = u := by
      have := toIcoMod_add_toIcoDiv_zsmul hpi 0 u
      rwa [zsmul_eq_mul] at this
    have hsame : SameParam k k q u := ⟨rfl, -m, by push_cast; linarith⟩
    have hDq : D k q = D k u := by
      have := D.apply_sub_int_mul k u m
      rw [← this]
      congr 1
      linarith
    have hqmem : q ∈ Q k := by
      refine ⟨?_, l, v, hDq.trans hkl, fun h => hn (hsame.symm.trans h)⟩
      have := toIcoMod_mem_Ico hpi 0 u
      rwa [zero_add] at this
    have key := hraise k q hqmem m
    rw [hu] at key
    have hηq := hη k q l v (hDq.trans hkl) (fun h => hn (hsame.symm.trans h))
    have hbr : (fun τ => e₀ k q (D k (q + D.aheadSign k q * τ))) =
        fun τ => e₀ k u (D k (u + D.aheadSign k u * τ)) := by
      funext τ
      rw [he₀eq hDq, congrFun (D.cornerBranch_eq_of_sameParam hsame) τ]
    rw [hbr, he₀eq hDq] at hηq
    rw [hψ₀eq hDq, hηq] at key
    exact key
  -- in the fibre chart at a vertex the upper branch passes over the other one
  have hvert : ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
      ∃ e ψ, Skein.Fibred.IsFibreChart o p e ψ ∧ D i s ∈ e.source ∧
        0 < planeDet (D.markedDir e i s) (D.markedDir e j t) *
          (Skein.Fibred.chartHeight ψ (c i s) - Skein.Fibred.chartHeight ψ (c j t)) := by
    intro i j s t h hn
    have hfc := (hce ⟨D i s, D.interior' i s⟩).1
    have hsrc : D i s ∈ (e₀ i s).source := (hce ⟨D i s, D.interior' i s⟩).2
    refine ⟨e₀ i s, ψ₀ i s, hfc, hsrc, ?_⟩
    have h1 := (claim i s j t h hn).self_of_nhds
    have h2 := (claim j t i s h.symm (fun hh => hn hh.symm)).self_of_nhds
    rw [hψ₀eq h.symm, he₀eq h.symm, planeDet_swap, ← h] at h2
    rw [D.deriv_chart_aheadSign, D.deriv_chart_aheadSign] at h1 h2
    have hd := D.planeDet_markedDir_ne_zero (hfc.contMDiffOn_chart hsec)
      (hfc.contMDiff_symm hsec.contMDiff_proj).contMDiffOn h hn hsrc
    have hsecr : sec (D i s) ∈ range (ψ₀ i s) :=
      hfc.mem_range _ (hsec.isInteriorPoint_section (D.interior' i s))
        (by rw [hsec.proj_section]; exact hsrc)
    rw [h1, h2, hfc.chartHeight_fibreRaise hsecr, hfc.chartHeight_fibreRaise hsecr]
    have hpos : 0 < planeDet (D.markedDir (e₀ i s) i s) (D.markedDir (e₀ i s) j t) *
        planeDet (D.markedDir (e₀ i s) i s) (D.markedDir (e₀ i s) j t) := mul_self_pos.2 hd
    linarith
  refine ⟨c, hc, hper, hint, fun i j s t heq => ?_,
    isMarkedShadow_of_forall_exists_chart hc hint hpc hvert⟩
  by_contra hn
  have hD : D i s = D j t := by rw [← hpc i s, ← hpc j t, heq]
  obtain ⟨e, ψ, -, -, hpos⟩ := hvert i j s t hD hn
  rw [heq, sub_self, mul_zero] at hpos
  exact lt_irrefl 0 hpos

end MarkedDiagram

end Diagram
