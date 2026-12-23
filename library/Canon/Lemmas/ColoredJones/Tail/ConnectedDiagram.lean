/-
A diagram of a link that is not split is connected.
-/
import Canon.Diagram.Reduced
import Canon.Knot.SplitLink
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Knot.Isotopy
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Diagrams of links that are not split

A diagram in several pieces shows two groups of components whose shadows do not meet.  Lifting one
group by a large vertical translation is an isotopy, and afterwards a ball contains this group and
misses the other one, so the link is split.

* `Diagram.PlaneDiagram.IsProjectionOf.isSplitLink`: a link whose shadow has no crossing between
  two groups of components is split.
* `Diagram.PD.IsDiagramOf.isConnected_of_not_isSplitLink`: a diagram of a link that is not split,
  with at least one component, is connected.

Lemma-level file: no notion of the library is defined here.
-/

open scoped Manifold ContDiff

namespace Diagram

variable {k : ℕ}

/-- If no crossing of the vertical projection of a link joins a component in `S` to a component
outside, and neither group is empty, the link is split: the components in `S` are lifted until a
ball separates the groups. -/
theorem PlaneDiagram.IsProjectionOf.isSplitLink {D : PlaneDiagram k}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hD : D.IsProjectionOf L) {S : Set (Fin k)} (hS : S.Nonempty) (hS' : Sᶜ.Nonempty)
    (h : ∀ i ∈ S, ∀ j ∉ S, ∀ s t, D i s ≠ D j t) : L.IsSplitLink := by
  classical
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ i t, ‖L i t‖ ≤ R := by
    have hex : ∀ i, ∃ R : ℝ, ∀ t, ‖L i t‖ ≤ R := fun i => by
      obtain ⟨R, hR⟩ := (Function.Periodic.compact_of_continuous (L.periodic i)
        Real.two_pi_pos.ne' (L.contMDiff i).continuous).isBounded.exists_norm_le
      exact ⟨R, fun t => hR _ ⟨t, rfl⟩⟩
    choose R hR using hex
    exact ⟨∑ i, max (R i) 0, fun i t => ((hR i t).trans (le_max_left _ _)).trans
      (Finset.single_le_sum (f := fun i => max (R i) 0) (fun i _ => le_max_right _ _)
        (Finset.mem_univ i))⟩
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR hS.some 0)
  let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 (3 * R + 3)
  have he : ‖e‖ = 3 * R + 3 := by
    simp only [e, PiLp.norm_single, Real.norm_eq_abs]
    exact abs_of_nonneg (by linarith)
  let v : Fin k → EuclideanSpace ℝ (Fin 3) := fun i => if i ∈ S then e else 0
  have hproj : ∀ (u : ℝ) (i : Fin k) (t : ℝ), vertProj (L i t + u • v i) = D i t := fun u i t => by
    rw [hD.1]
    by_cases hi : i ∈ S <;> simp [vertProj, v, e, hi]
  let F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k := fun u =>
    { toFun := fun i t => L i t + u • v i
      contMDiff' := fun i =>
        contMDiff_iff_contDiff.2 ((contMDiff_iff_contDiff.1 (L.contMDiff i)).add contDiff_const)
      periodic' := fun i t => by simp only [L.periodic i t]
      mfderiv_ne_zero' := fun i t => by
        have h1 := L.mfderiv_ne_zero i t
        rw [mfderiv_eq_fderiv] at h1 ⊢
        rwa [fderiv_add_const]
      injective' := fun i j s t hst => by
        have hP : D i s = D j t := by rw [← hproj u i s, ← hproj u j t]; exact congrArg vertProj hst
        have hv : v i = v j := by
          by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
          · simp [v, hi, hj]
          · exact absurd hP (h i hi j hj s t)
          · exact absurd hP.symm (h j hj i hi t s)
          · simp [v, hi, hj]
        rw [hv] at hst
        exact L.injective' i j s t (add_right_cancel hst) }
  have hF0 : F 0 = L := Knot.Link.ext fun i t => by simp [F]
  have hiso : L.IsotopicB (F 1) := by
    refine ⟨F, fun i => ?_, hF0, rfl⟩
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => L i p.2 + p.1 • v i :=
      ((contMDiff_iff_contDiff.1 (L.contMDiff i)).comp contDiff_snd).add
        (contDiff_fst.smul contDiff_const)
    have h3 := contMDiff_iff_contDiff.2 h2
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h3
  refine ⟨F 1, e, R + 1, S, hiso, hS, hS', fun i hi t => ?_, fun i hi t => ?_⟩
  · have : F 1 i t = L i t + e := by simp [F, v, hi]
    rw [this, dist_eq_norm, add_sub_cancel_right]
    linarith [hR i t]
  · have : F 1 i t = L i t := by simp [F, v, hi]
    rw [this, dist_eq_norm, norm_sub_rev]
    linarith [norm_sub_norm_le e (L i t), hR i t]

namespace PD

variable {P : PD} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ}

/-- In a marked code that is not connected the components of the plane diagram fall into two
groups, neither empty, without a crossing between them. -/
theorem IsMarking.exists_separated_of_not_isConnected (h : P.IsMarking o D comp par) (hk : 1 ≤ k)
    (hc : ¬ P.IsConnected) :
    ∃ S : Set (Fin k), S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ i ∈ S, ∀ j ∉ S, ∀ s t, D i s ≠ D j t := by
  classical
  -- a component without crossings
  by_cases hfree : ∃ i, ∀ t, D i t ∉ D.crossings
  · obtain ⟨i, hi⟩ := hfree
    refine ⟨{i}, ⟨i, rfl⟩, ?_, fun a ha j hj s t hst => ?_⟩
    · by_contra hall
      have hall' : ∀ j, j = i := fun j => by_contra fun hj => hall ⟨j, hj⟩
      refine hc (Or.inl ⟨Nat.eq_zero_of_not_pos fun hpos => ?_, ?_⟩)
      · exact hi (par (⟨0, hpos⟩, 0)) (hall' (comp (⟨0, hpos⟩, 0)) ▸ h.mem_crossings (⟨0, hpos⟩, 0))
      · rw [h.2.2.2.2.2.2]
        have : Nonempty {a : Fin k // ∀ t, D a t ∉ D.crossings} := ⟨⟨i, hi⟩⟩
        have : Subsingleton {a : Fin k // ∀ t, D a t ∉ D.crossings} :=
          ⟨fun a b => Subtype.ext ((hall' _).trans (hall' _).symm)⟩
        exact Nat.card_unique
    · obtain rfl : a = i := ha
      exact hi s ⟨a, j, s, t, rfl, hst.symm, fun hsp => hj hsp.1.symm⟩
  -- every component passes a crossing
  obtain ⟨G, hG⟩ : ∃ G, G =
      SimpleGraph.fromRel fun c c' : P.Crossing => ∃ i, (P.edge (c, i)).1 = c' := ⟨_, rfl⟩
  have hdart : ∀ i : Fin k, ∃ d, comp d = i := fun i => by
    have hex : ∃ t, D i t ∈ D.crossings := by_contra fun hn => hfree ⟨i, not_exists.1 hn⟩
    obtain ⟨t, ht⟩ := hex
    exact h.exists_comp_eq ht
  have hreach : ∀ d d' : P.Dart, comp d = comp d' → G.Reachable d.1 d'.1 := by
    intro d d' hdd
    refine (StateCircles.circleSetoid_le (α := P.edge) (τ := P.opp) (r := Setoid.comap Prod.fst G.reachableSetoid)
      (fun x => ?_) (fun x => SimpleGraph.Reachable.refl x.1)) (h.rel_of_comp_eq hdd)
    by_cases hx : x.1 = (P.edge x).1
    · show G.Reachable x.1 (P.edge x).1
      rw [← hx]
    · refine SimpleGraph.Adj.reachable ?_
      rw [hG, SimpleGraph.fromRel_adj]
      exact ⟨hx, Or.inl ⟨x.2, rfl⟩⟩
  have hloops : P.loops = 0 := by
    rw [h.2.2.2.2.2.2]
    have : IsEmpty {a : Fin k // ∀ t, D a t ∉ D.crossings} := ⟨fun a => hfree ⟨a.1, a.2⟩⟩
    exact Nat.card_of_isEmpty
  have hnG : ¬ G.Connected := fun hG' => hc (Or.inr ⟨hloops, hG ▸ hG'⟩)
  have hne : Nonempty P.Crossing := ⟨(hdart ⟨0, hk⟩).choose.1⟩
  obtain ⟨c₀, c₁, hnr⟩ : ∃ c₀ c₁, ¬ G.Reachable c₀ c₁ := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    exact hnG ⟨hcon⟩
  have key : ∀ d, (∃ d', comp d' = comp d ∧ G.Reachable c₀ d'.1) ↔ G.Reachable c₀ d.1 :=
    fun d => ⟨fun ⟨d', hd', hr⟩ => hr.trans (hreach d' d hd'), fun hr => ⟨d, rfl, hr⟩⟩
  refine ⟨{i | ∃ d, comp d = i ∧ G.Reachable c₀ d.1}, ⟨comp (c₀, 0), (c₀, 0), rfl,
    SimpleGraph.Reachable.refl c₀⟩, ⟨comp (c₁, 0), fun hm => hnr ((key (c₁, 0)).1 hm)⟩,
    fun i hi j hj s t hst => ?_⟩
  have hne' : i ≠ j := fun hij => hj (hij ▸ hi)
  obtain ⟨c, -, hc'⟩ := h.2.2.2.2.1.surjOn
    (show D i s ∈ D.crossings from ⟨i, j, s, t, rfl, hst.symm, fun hsp => hne' hsp.1⟩)
  have hmem : ∀ a u, D a u = D i s → (a = comp (c, 0) ∨ a = comp (c, 1)) := fun a u hau =>
    (D.sameParam_or_sameParam (h.2.1 c).1 (hau.trans hc'.symm) (h.2.1 c).2).imp
      (fun h1 => h1.1) (fun h1 => h1.1)
  have hiff : ∀ a u, D a u = D i s →
      ((∃ d, comp d = a ∧ G.Reachable c₀ d.1) ↔ G.Reachable c₀ c) := fun a u hau => by
    rcases hmem a u hau with rfl | rfl
    exacts [key (c, 0), key (c, 1)]
  exact hj ((hiff j t hst.symm).2 ((hiff i s rfl).1 hi))

/-- **A diagram of a link that is not split is connected**, the link having at least one
component. -/
theorem IsDiagramOf.isConnected_of_not_isSplitLink
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (h : P.IsDiagramOf o L) (hk : 1 ≤ k) (hns : ¬ L.IsSplitLink) : P.IsConnected := by
  by_contra hc
  obtain ⟨D, ⟨comp, par, hm⟩, L', hL', hD⟩ := h
  obtain ⟨S, hS, hS', hsep⟩ := hm.exists_separated_of_not_isConnected hk hc
  obtain ⟨L'', p, r, S', hiso, hrest⟩ := hD.isSplitLink hS hS' hsep
  exact hns ⟨L'', p, r, S', hL'.trans hiso, hrest⟩

end PD

end Diagram
