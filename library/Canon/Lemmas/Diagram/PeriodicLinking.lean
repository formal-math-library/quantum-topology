/-
The total winding of a periodic diagram about the centre and the parity of its invariant circles.
-/
import Canon.Lemmas.Analysis.SimpleCurveWinding
import Canon.Lemmas.Diagram.PeriodicSheets
import Canon.Lemmas.Diagram.Raw.Drawing.Periods

/-!
# The winding of a periodic diagram about the centre

The total cut number of the quotient of a periodic diagram is the total winding about the centre
of the components with crossings of the diagram above.  A component without crossings winds once
when the rotation carries it to itself and not at all when the rotation moves it.

* `Diagram.PD.CyclicCover.sum_proj`: sums over the darts above of functions read below.
* `Diagram.PD.CyclicCover.odd_cutTotal_add_fixedLoops`: an odd total winding gives an odd total cut
  number together with the invariant components without crossings.
-/

namespace Diagram

namespace PD

namespace CyclicCover

/-- A sum over the darts of a function read downstairs is `p` times the sum downstairs. -/
theorem sum_proj {P P' : PD} {p : ℕ} (C : CyclicCover P P' p) (hp : p.Prime) {M : Type*}
    [AddCommMonoid M] (f : P'.Dart → M) : ∑ d, f (C.proj d) = p • ∑ d', f d' := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← C.sum_crossing hp fun c' => ∑ i, f (c', i)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_congr rfl fun i _ => congrArg f (C.proj_eq c i)]
  exact Equiv.sum_comp (Equiv.addLeft (C.proj (c, 0)).2) fun i => f (C.crossing c, i)

variable {k k' p : ℕ} {R : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)}
  {π : Equiv.Perm (Fin k)} {φ : Fin k → ℝ → ℝ} {D : PlaneDiagram k} {D' : PlaneDiagram k'}
  {P P' : PD} {o : P.Orientation} {o' : P'.Orientation} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ} {comp' : P'.Dart → Fin k'} {par' : P'.Dart → ℝ} (C : CyclicCover P P' p)

/-- **An odd total winding about the centre gives an odd total cut number.**  The symmetry `R`
acts on the components by `π` and on the parameters by `φ`; `w` are the winding numbers of the
components about the origin. -/
theorem odd_cutTotal_add_fixedLoops (hp : p.Prime) (h : P.IsMarking o D comp par)
    (h' : P'.IsMarking o' D' comp' par') (ho : ∀ d, o'.out (C.proj d) = o.out d)
    (hR : ∀ x, planeToComplex (R x) =
      Complex.exp (2 * Real.pi * Complex.I / p) * planeToComplex x)
    (hD : ∀ i t, R (D i t) = D (π i) (φ i t)) (hφ : ∀ i, Continuous (φ i))
    (hloops : C.fixedLoops =
      Nat.card {i : {i : Fin k // ∀ t, D i t ∉ D.crossings} // π i.1 = i.1})
    (κ : Fin k → Fin k') (ψ : Fin k → ℝ → ℝ) (hψ : ∀ i, Differentiable ℝ (ψ i))
    (hψ' : ∀ i, Continuous (deriv (ψ i))) (hψmono : ∀ i, StrictMono (ψ i))
    (hpow : ∀ i t, planeToComplex (D' (κ i) (ψ i t)) = planeToComplex (D i t) ^ p)
    (hcross : ∀ i t, D' (κ i) (ψ i t) ∈ D'.crossings ↔ D i t ∈ D.crossings)
    (h0 : ∀ i t, D i t ≠ 0) (h0' : ∀ i t, D' i t ≠ 0)
    (hproj : ∀ d, SameParam (κ (comp d)) (comp' (C.proj d)) (ψ (comp d) (par d))
      (par' (C.proj d)))
    (A' : P'.toRaw.ComplexDrawing o'.toRaw k')
    (hA' : ∀ i t, A'.curve i t = planeToComplex (D' i t)) (hAc : A'.comp = comp')
    (hAp : A'.par = par') {u : P'.Dart → ℤ}
    (hlog : ∀ d, o'.out d = true →
      A'.arcIntegral d 0 = Complex.log (A'.point (P'.edge d)) - Complex.log (A'.point d) +
        u d * (2 * Real.pi * Complex.I))
    (w : Fin k → ℤ)
    (hw : ∀ i, ∫ t in (0 : ℝ)..2 * Real.pi,
      planeToComplex (deriv (D i) t) / planeToComplex (D i t) = w i * (2 * Real.pi * Complex.I))
    (hodd : Odd (∑ i, w i)) :
    Odd ((∑ d, if o'.out d = true then u d else 0) + C.fixedLoops) := by
  classical
  obtain ⟨A, hAcurve, hAv, hAc₀, hAp₀⟩ := (IsMarking.toRaw h).exists_complexDrawing
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hc0 : ∀ i t, planeToComplex (D i t) ≠ 0 := fun i t e =>
    h0 i t (planeToComplex_injective (e.trans (map_zero _).symm))
  -- the total cut number is the winding of the components with crossings
  have hlogs : (∑ d, if o'.out d = true then
      Complex.log (A'.point (P'.edge d)) - Complex.log (A'.point d) else 0) = 0 := by
    have e1 : (∑ d, if o'.out d = true then Complex.log (A'.point (P'.edge d)) else 0) =
        ∑ d, if o'.out d = true then 0 else Complex.log (A'.point d) := by
      rw [← Equiv.sum_comp P'.edgePerm]
      refine Finset.sum_congr rfl fun d _ => ?_
      change (if o'.out (P'.edge d) = true then
        Complex.log (A'.point (P'.edge (P'.edge d))) else 0) = _
      rw [o'.out_edge, P'.edge_edge]
      cases o'.out d <;> simp
    have e2 : ∀ c, (∑ i : ZMod 4,
        if o'.out (c, i) = true then -Complex.log (A'.point (c, i))
          else Complex.log (A'.point (c, i))) = 0 := fun c => by
      have hopp : ∀ i, o'.out (c, i + 2) = !o'.out (c, i) := fun i => o'.out_opp (c, i)
      have e : ∀ i, A'.point (c, i) = A'.point (c, 0) := A'.point_eq c
      simp only [e]
      have key : ∀ (g : ZMod 4 → Bool) (x : ℂ), (∀ i, g (i + 2) = !g i) →
          (∑ i, if g i = true then -x else x) = 0 := by
        intro g x hg
        have h2 : g 2 = !g 0 := hg 0
        have h3 : g 3 = !g 1 := hg 1
        rw [show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} from rfl,
          Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton, h2, h3]
        cases g 0 <;> cases g 1 <;> simp
      exact key (fun i => o'.out (c, i)) _ hopp
    calc (∑ d, if o'.out d = true then
          Complex.log (A'.point (P'.edge d)) - Complex.log (A'.point d) else 0)
        = (∑ d, if o'.out d = true then Complex.log (A'.point (P'.edge d)) else 0) +
            ∑ d, if o'.out d = true then -Complex.log (A'.point d) else 0 := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun d _ => by split_ifs <;> simp [sub_eq_add_neg]
      _ = ∑ d, if o'.out d = true then -Complex.log (A'.point d) else Complex.log (A'.point d) := by
          rw [e1, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun d _ => by split_ifs <;> simp
      _ = 0 := by
          rw [Fintype.sum_prod_type]
          exact Finset.sum_eq_zero fun c _ => e2 c
  have hI : (∑ d, if o'.out d = true then A'.arcIntegral d 0 else 0) =
      ∑ d, if o.out d = true then A.arcIntegral d 0 else 0 := by
    refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero : (p : ℂ) ≠ 0) ?_
    rw [← nsmul_eq_mul, ← C.sum_proj hp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [ho]
    split_ifs with hd
    · exact C.arcIntegral_proj h h' ho κ ψ hψ hψ' hψmono hpow hcross h0 h0' hproj A hAcurve hAc₀
        hAp₀ A' hA' hAc hAp hd
    · rw [mul_zero]
  have hcomp : (∑ d, if o.out d = true then A.arcIntegral d 0 else 0) =
      ∑ i, if ∀ t, D i t ∉ D.crossings then 0 else (w i : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [show (∑ d, if o.out d = true then A.arcIntegral d 0 else 0) =
      ∑ d, ∑ i, if o.out d = true ∧ A.comp d = i then A.arcIntegral d 0 else 0 from
        Finset.sum_congr rfl fun d _ => by
          by_cases hd : o.out d = true <;> simp [hd],
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hfree
    · refine Finset.sum_eq_zero fun d _ => if_neg fun ⟨_, hd⟩ => hfree (par d) ?_
      rw [hAc₀] at hd
      exact hd ▸ h.mem_crossings d
    · obtain ⟨t, ht⟩ : ∃ t, D i t ∈ D.crossings := by simpa using hfree
      obtain ⟨d, hd⟩ := h.exists_comp_eq ht
      rw [← hw i]
      have key := A.sum_integral_arcs (i := i) ⟨d, by rw [hAc₀]; exact hd⟩
        (g := fun t => A.velocity i t / A.curve i t)
        ((A.continuous_velocity i).div (A.continuous_curve i)
          fun t => by rw [hAcurve]; exact hc0 i t)
        (fun t => by simp only [A.periodic i t, A.periodic_velocity i t])
      simp only [hAcurve, hAv] at key
      rw [← key]
      refine Finset.sum_congr rfl fun d _ => ?_
      refine ite_congr rfl (fun hd => ?_) fun _ => rfl
      unfold RawPD.ComplexDrawing.arcIntegral
      rw [hd.2]
      simp only [hAcurve, hAv, sub_zero]
  have htotal : (∑ d, if o'.out d = true then u d else 0) =
      ∑ i, if ∀ t, D i t ∉ D.crossings then 0 else w i := by
    have e : ((∑ d, if o'.out d = true then u d else 0 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) =
        ((∑ i, if ∀ t, D i t ∉ D.crossings then 0 else w i : ℤ) : ℂ) *
          (2 * Real.pi * Complex.I) := by
      push_cast
      rw [Finset.sum_mul, Finset.sum_mul]
      simp only [ite_mul, zero_mul]
      have hS : (∑ d, if o'.out d = true then (u d : ℂ) * (2 * Real.pi * Complex.I) else 0) =
          ∑ d, if o'.out d = true then A'.arcIntegral d 0 else 0 := by
        conv_lhs => rw [← zero_add (∑ d, _), ← hlogs]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d _ => ?_
        split_ifs with hd
        · rw [hlog d hd]
        · simp [hlogs]
      rw [← hcomp, ← hI, ← hS]
    exact_mod_cast mul_right_cancel₀ hpi e
  -- the components without crossings
  have hfreew : ∀ i, (∀ t, D i t ∉ D.crossings) →
      (w i : ZMod 2) = if π i = i then 1 else 0 := by
    intro i hfree
    have hz : ∀ t, HasDerivAt (fun t => planeToComplex (D i t)) (planeToComplex (deriv (D i) t))
        t := fun t => planeToComplex.hasFDerivAt.comp_hasDerivAt t
      ((D.contDiff i).differentiable (by simp) t).hasDerivAt
    have hz' : Continuous fun t => planeToComplex (deriv (D i) t) :=
      planeToComplex.continuous.comp ((D.contDiff i).continuous_deriv (by simp))
    have hper : Function.Periodic (fun t => planeToComplex (D i t)) (2 * Real.pi) := fun t =>
      congrArg planeToComplex (D.periodic i t)
    have hsimple : ∀ j s t, D j s = D i t → SameParam j i s t := fun j s t e => by
      by_contra hne
      exact hfree t (e ▸ D.mem_crossings e hne)
    split_ifs with hfix
    · have h1 := WindingIntegral.ne_zero_of_rotation_eq hz hz' (hc0 i) hper (hw i) hp.two_le
        (hφ i) fun t => by
          show _ * planeToComplex (D i t) = planeToComplex (D i (φ i t))
          rw [← hR, hD, hfix]
      have h2 := WindingIntegral.abs_le_one_of_injective hz hz' (hc0 i) hper (hw i) fun s t e => by
        obtain ⟨-, m, hm⟩ := hsimple i s t (planeToComplex_injective e)
        exact ⟨m, by linarith⟩
      obtain ⟨e, e'⟩ := abs_le.1 h2
      rcases (show w i = 1 ∨ w i = -1 by omega) with e | e <;> rw [e]
      · exact Int.cast_one
      · decide
    · by_contra hne
      obtain ⟨s, t, e⟩ := WindingIntegral.exists_rotation_eq hz hz' (hc0 i) hper (hw i)
        (fun e => hne (by rw [e]; exact Int.cast_zero))
        (ζ := Complex.exp (2 * Real.pi * Complex.I / p)) hp.ne_zero
        (Complex.isPrimitiveRoot_exp p hp.ne_zero).pow_eq_one
      rw [← hR, hD] at e
      exact hfix (hsimple _ _ _ (planeToComplex_injective e)).1
  have hfixed : (C.fixedLoops : ZMod 2) =
      ∑ i, if ∀ t, D i t ∉ D.crossings then (w i : ZMod 2) else 0 := by
    rw [hloops, Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun i => ∀ t, D i t ∉ D.crossings) fun i => π i = i), Nat.card_eq_fintype_card,
      Fintype.card_subtype, Finset.natCast_card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hfree : ∀ t, D i t ∉ D.crossings
    · simp [hfree, hfreew i hfree]
    · simp [hfree]
  rw [← ZMod.intCast_eq_one_iff_odd] at hodd ⊢
  rw [← hodd, htotal]
  push_cast
  rw [hfixed, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

end CyclicCover

end PD

end Diagram
