/-
Domains of discs on a surface to whose families of curves a pair is appended.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.AppendedPair
import Canon.Lemmas.FloerApplications.ContactIndependence.BorderDomains
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SeveralVariables

/-!
# Domains and appended pairs of curves

Let the families of curves of a surface be those of another surface, carried holomorphically, with a
pair of curves appended that meet once, in `c`.  A disc whose boundary is that of a disc of the
first surface, carried and with `c` added, has on the carried part the domain of that disc, up to a
constant.

## Main results

* `Supplements.ContactIndependence.IsAppendedPair.exists_domain_eq_add`: the domains.
-/

open scoped Manifold ContDiff Topology
open Set Metric Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Stab

noncomputable section

namespace Supplements.ContactIndependence

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] {d : ℕ}
  {e : OpenPartialHomeomorph S S'} {W : Set S'} {c : S'} {a b : Fin d → Circle → S}

/-- The carried curves and one more curve off the carried part are a family. -/
theorem isCurveFamily_cons (he : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source)
    (hes : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target) (ha : IsCurveFamily a)
    (has : ∀ k, range (a k) ⊆ e.source) {n : ℕ} {a' : Fin n → Circle → S'} (ha' : IsCurveFamily a')
    {i : Fin n} (hd : Disjoint e.target (range (a' i))) :
    IsCurveFamily (Fin.cons (a' i) fun k => e ∘ a k : Fin (d + 1) → Circle → S') where
  injective k := by
    refine Fin.cases (ha'.injective i) (fun k s t h => ?_) k
    exact ha.injective k (e.injOn (has k (mem_range_self s)) (has k (mem_range_self t)) h)
  disjoint := by
    have h0 : ∀ k, Disjoint (range (e ∘ a k)) (range (a' i)) := fun k =>
      hd.mono_left (by
        rintro _ ⟨s, rfl⟩
        exact e.map_source (has k (mem_range_self s)))
    intro k l hkl
    induction k using Fin.cases with
    | zero =>
      induction l using Fin.cases with
      | zero => exact absurd rfl hkl
      | succ l => exact (h0 l).symm
    | succ k =>
      induction l using Fin.cases with
      | zero => exact h0 k
      | succ l =>
        refine disjoint_left.2 ?_
        rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
        exact disjoint_left.1 (ha.disjoint fun h => hkl (congrArg Fin.succ h)) (mem_range_self s)
          (e.injOn (has l (mem_range_self t)) (has k (mem_range_self s)) ht ▸ mem_range_self t)
  contMDiff k := by
    refine Fin.cases (ha'.contMDiff i) (fun k => ?_) k
    exact ((StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn e.open_source he).of_le
      (by simp)).comp_contMDiff (ha.contMDiff k) fun t => has k (mem_range_self _)
  velocity_ne_zero k := by
    refine Fin.cases (ha'.velocity_ne_zero i) (fun k s => ?_) k
    have hs := has k (mem_range_self s)
    refine (velocity_comp (ha.continuous k) ((he _ hs).mdifferentiableAt
      (e.open_source.mem_nhds hs)) (ha.velocity_ne_zero k s)).trans_ne
        (mul_ne_zero (fun h0 => ?_) (ha.velocity_ne_zero k s))
    exact one_ne_zero (α := ℂ) (OpenPartialHomeomorph.MDifferentiable.mfderiv_injective ⟨he, hes⟩ hs
      (h0.trans (map_zero _).symm))

variable [Nonempty S] [Nonempty S'] {A B : Set S'} {b : Fin d → Circle → S}
  {a' b' : Fin (d + 1) → Circle → S'} {x y : SymmetricProductSpace S d}
  {x' y' : SymmetricProductSpace S' (d + 1)} {f f₀ : S → ℤ} {g : S' → ℤ} {n : ℤ}

/-- **Domains and appended pairs.**  A disc whose boundary is that of another one, carried and with
the crossing added, has on the carried part the domain of that one, up to a constant. -/
theorem IsAppendedPair.exists_domain_eq_add [PreconnectedSpace S]
    (h : IsAppendedPair e W A B c a b a' b') (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b) (ha' : IsCurveFamily a') (hb' : IsCurveFamily b')
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' (d + 1))}
    (hv : IsWhitneyDisk (torus (range ∘ a')) (torus (range ∘ b')) x' y' v)
    (huv : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → v z = gluePoint e (u z, c))
    (hf : IsDomain (range ∘ a) (range ∘ b) (Quot.mk _ ⟨u, hu⟩) f)
    (hg : IsDomain (range ∘ a') (range ∘ b') (Quot.mk _ ⟨v, hv⟩) g)
    (hf₀ : ∀ p ∈ offCurves (range ∘ a) (range ∘ b), ∀ᶠ z in 𝓝 p, f₀ z = f₀ p)
    (hfg : ∀ p ∈ e.source, p ∈ offCurves (range ∘ a) (range ∘ b) → g (e p) = f₀ p + n) :
    ∃ m : ℤ, ∀ p ∈ offCurves (range ∘ a) (range ∘ b), f₀ p = f p + m := by
  obtain ⟨i, hi⟩ : A ∈ range (range ∘ a') := h.lower_eq ▸ mem_insert _ _
  obtain ⟨j, hj⟩ : B ∈ range (range ∘ b') := h.upper_eq ▸ mem_insert _ _
  have he := h.contMDiffOn.mdifferentiableOn (by simp)
  have hes := h.contMDiffOn_symm.mdifferentiableOn (by simp)
  have hA : Disjoint e.target (range (a' i)) := h.disjoint.mono_right (hi.le.trans h.lower_new)
  have hB : Disjoint e.target (range (b' j)) := h.disjoint.mono_right (hj.le.trans h.upper_new)
  -- the families with the carried curves
  have hcons : ∀ {a : Fin d → Circle → S} {a' : Fin (d + 1) → Circle → S'} {A : Set S'}
      {i : Fin (d + 1)}, range (a' i) = A →
      (range ∘ (Fin.cons (a' i) fun k => e ∘ a k : Fin (d + 1) → Circle → S')) =
        Fin.cons A fun k => e '' range (a k) := fun {a a' A i} hi => funext fun k =>
    Fin.cases hi (fun k => range_comp e (a k)) k
  have hsets : ∀ {a : Fin d → Circle → S} {a' : Fin (d + 1) → Circle → S'} {A : Set S'}
      {i : Fin (d + 1)}, IsCurveFamily a' → range (a' i) = A →
      range (range ∘ a') = insert A (range fun k => e '' range (a k)) →
      torus (range ∘ a') =
          torus (range ∘ (Fin.cons (a' i) fun k => e ∘ a k : Fin (d + 1) → Circle → S')) ∧
        curveUnion (range ∘ a') =
          curveUnion (range ∘ (Fin.cons (a' i) fun k => e ∘ a k : Fin (d + 1) → Circle → S')) :=
    fun ha' hi h => by
      rw [hcons hi]
      refine ⟨torus_eq_cons ha' h, ?_⟩
      rw [curveUnion, curveUnion, ← sUnion_range, ← sUnion_range, h, Fin.range_cons]
  obtain ⟨hta, hca⟩ := hsets ha' hi h.lower_eq
  obtain ⟨htb, hcb⟩ := hsets hb' hj h.upper_eq
  have hc : c ∈ A ∧ c ∈ B := (Set.mem_inter_iff _ _ _).1 (h.inter_eq ▸ mem_singleton c)
  refine ContactIndependence.exists_domain_eq_add he ha hb hab
    (isCurveFamily_cons he hes ha h.lower_source ha' hA)
    (isCurveFamily_cons he hes hb h.upper_source hb' hB) h.lower_source h.upper_source hA hB
    (hi.ge hc.1) (hj.ge hc.2) hu (hta ▸ htb ▸ hv) huv hf (fun q hq => ?_) hf₀ hfg
  have hq' : q ∈ offCurves (range ∘ a') (range ∘ b') := by
    rwa [offCurves, hca, hcb]
  obtain ⟨h1, h2⟩ := notMem_of_mem_offCurves hq'
  exact ⟨hasWindingAt_of_isDomain hv hg h1 h2, hg.eventually_eq ha' hb' hq'⟩

end Supplements.ContactIndependence

end
