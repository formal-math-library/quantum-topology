/-
Every family of surfaces with multiplicities has a surface with its class.
-/
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.EmbeddedContact.DisjointUnion
import Canon.Lemmas.EmbeddedContact.Index.Copy
import Canon.Lemmas.EmbeddedContact.Representative.Family
import Canon.Lemmas.EmbeddedContact.Representative.SameClass
import Canon.Lemmas.EmbeddedContact.SheetedEnd.EndWindings
import Canon.Lemmas.Manifold.Orientation.Basic

/-!
# Surfaces with the class of a family

The disjoint union of the surfaces of a family, each taken as often as its multiplicity says, has
the class and the ends of the family.  So the class of a current is that of one surface.

## Main result

* `EmbeddedContact.exists_hasFamilyClass`
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology Set Filter Manifold3

noncomputable section

namespace EmbeddedContact

/-- The orientation of a disjoint union of Riemann surfaces. -/
theorem complexOrientation_sum {D D' : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]
    [IsManifold 𝓘(ℂ) ω D] [TopologicalSpace D'] [ChartedSpace ℂ D'] [IsManifold 𝓘(ℂ) ω D'] :
    complexOrientation (D ⊕ D') = (complexOrientation D).sum (complexOrientation D') := by
  refine Manifold.Orientation.ext fun x => ?_
  rcases x with x | x
  all_goals exact (complexOrientation_toFun _).trans (complexOrientation_toFun x).symm

/-- A sum over the ends of one sign of a disjoint union. -/
theorem sum_disjSum_single {D D' X : Type*} (S : Finset D) (S' : Finset D') (σ : D → ℤˣ)
    (σ' : D' → ℤˣ) (C : D → X) (C' : D' → X) (k : D → ℕ) (k' : D' → ℕ) (s : ℤˣ) :
    ∑ z ∈ S.disjSum S' with Sum.elim σ σ' z = s,
        Finsupp.single (Sum.elim C C' z) (Sum.elim k k' z) =
      ∑ z ∈ S with σ z = s, Finsupp.single (C z) (k z) +
        ∑ z ∈ S' with σ' z = s, Finsupp.single (C' z) (k' z) := by
  rw [Finset.sum_filter, Finset.sum_disjSum, Finset.sum_filter, Finset.sum_filter]
  rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x}
  {u v : Parametrisation M} {P N P' N' : Set M →₀ ℕ} {L : Set M}

/-- The ends of a disjoint union. -/
theorem Parametrisation.HasEnds.sum (hu : u.HasEnds α P N) (hv : v.HasEnds α P' N') :
    (u.sum v).HasEnds α (P + P') (N + N') := by
  obtain ⟨σ, C, k, h, rfl, rfl⟩ := hu
  obtain ⟨σ', C', k', h', rfl, rfl⟩ := hv
  refine ⟨Sum.elim σ σ', Sum.elim C C', Sum.elim k k', ?_, (sum_disjSum_single ..).symm,
    (sum_disjSum_single ..).symm⟩
  rintro (z | z) hz
  · exact (h z (Finset.inl_mem_disjSum.1 hz)).inl
  · exact (h' z (Finset.inr_mem_disjSum.1 hz)).inr

/-- The collapse of a disjoint union. -/
theorem collapse_sum {M : Type*} {L : Set M} {u v : Parametrisation M} :
    collapse L (u.sum v) = Sum.elim (collapse L u) (collapse L v) := by
  classical
  funext z
  rcases z with z | z
  · simp only [Sum.elim_inl, collapse]
    exact dite_congr (propext (and_congr_left' Parametrisation.inl_mem_interior)) (fun _ => rfl)
      fun _ => rfl
  · simp only [Sum.elim_inr, collapse]
    exact dite_congr (propext (and_congr_left' Parametrisation.inr_mem_interior)) (fun _ => rfl)
      fun _ => rfl

/-- The surface with no points. -/
def emptySurface (M : Type*) : Parametrisation M where
  Domain := Empty
  chartedSpace := ChartedSpace.empty ℂ Empty
  punctures := ∅
  map := Empty.elim

/-- **Every family of surfaces with multiplicities has a surface with its class** and its ends. -/
theorem exists_hasFamilyClass [T2Space M] (hα : IsContactForm o α) {K : Type*} [Fintype K]
    {v : K → Parametrisation M} {P N : K → Set M →₀ ℕ} (d : K → ℕ) (hL : IsClosed L)
    (hv : ∀ k, IsFramedSurface α ψ (v k)) (hE : ∀ k, (v k).HasEnds α (P k) (N k))
    (hPL : ∀ k, ∀ C ∈ (P k).support ∪ (N k).support, C ⊆ L) :
    ∃ u, IsFramedSurface α ψ u ∧ HasFamilyClass L u v d ∧
      u.HasEnds α (∑ k, d k • P k) (∑ k, d k • N k) := by
  have hk (k : K) : ∃ (_ : IsManifold 𝓘(ℂ) ω (v k).Domain) (g : C((v k).Domain, OnePoint ↥Lᶜ))
      (w : singularChain (v k).Domain 2), ⇑g = collapse L (v k) ∧
        Manifold.IsFundamentalCycle (complexOrientation (v k).Domain) w := by
    obtain ⟨h1, h2, h3, h4, h6⟩ := hv k
    obtain ⟨h5, _, g, _, w, _, _, hg, _, hw, _⟩ := hasSameClass_of_homotopy hL (u := v k)
      (f := (v k).map) (F := fun x => ((v k).map x.2).2)
      (h4.continuousOn.snd.comp continuousOn_snd fun x hx => hx.2) (fun _ _ => rfl) (fun _ _ => rfl)
      fun p hp O hO => by
        obtain ⟨σ, C, m, hC, -⟩ := h6 p hp
        exact (hC.tendsToEnd hα).near (nhdsSet_mono
          (hPL k C (Finsupp.support_add ((hE k).mem_support hp hC))) hO)
    exact ⟨h5, g, w, hg, hw⟩
  choose hm g w hg hw using hk
  have key (s : Multiset K) : ∃ u, IsFramedSurface α ψ u ∧
      u.HasEnds α (s.map P).sum (s.map N).sum ∧ ∃ (_ : IsManifold 𝓘(ℂ) ω u.Domain)
        (f : C(u.Domain, OnePoint ↥Lᶜ)) (z : singularChain u.Domain 2), ⇑f = collapse L u ∧
          Manifold.IsFundamentalCycle (complexOrientation u.Domain) z ∧
          singularChainTransport f 2 z =
            (s.map fun k => singularChainTransport (g k) 2 (w k)).sum := by
    induction s using Multiset.induction_on with
    | empty =>
      have : IsEmpty (emptySurface M).Domain := inferInstanceAs (IsEmpty Empty)
      have h1 : IsManifold 𝓘(ℂ) ω (emptySurface M).Domain := inferInstance
      have h2 : CompactSpace (emptySurface M).Domain := inferInstance
      have h3 : T2Space (emptySurface M).Domain := inferInstance
      refine ⟨emptySurface M, ⟨h1, h2, h3, fun z => isEmptyElim z, fun z => isEmptyElim z⟩,
        ⟨isEmptyElim, isEmptyElim, isEmptyElim, fun z => isEmptyElim z, rfl, rfl⟩, h1,
          ⟨isEmptyElim, continuous_of_const isEmptyElim⟩, 0, funext isEmptyElim,
            ⟨Complex.finrank_real_complex, by simp, fun z => isEmptyElim z⟩, by simp⟩
    | cons k s h =>
      obtain ⟨u, hu, hPN, h1, f, z, hf, hz, hc⟩ := h
      let F : C((v k).Domain ⊕ u.Domain, OnePoint ↥Lᶜ) :=
        ⟨Sum.elim (g k) f, (g k).continuous.sumElim f.continuous⟩
      let c : singularChain ((v k).Domain ⊕ u.Domain) 2 :=
        singularChainPush 2 ContinuousMap.sumInl (w k) + singularChainPush 2 ContinuousMap.sumInr z
      have h2 : Manifold.IsFundamentalCycle (complexOrientation ((v k).Domain ⊕ u.Domain)) c := by
        rw [complexOrientation_sum]
        exact (hw k).sum hz
      have h3 : singularChainTransport F 2 c = ((k ::ₘ s).map fun k =>
          singularChainTransport (g k) 2 (w k)).sum := by
        rw [Multiset.map_cons, Multiset.sum_cons, map_add, ← hc]
        exact congrArg₂ (· + ·) (singularChainTransport_push ..) (singularChainTransport_push ..)
      refine ⟨(v k).sum u, (hv k).sum hu, ?_, inferInstanceAs (IsManifold 𝓘(ℂ) ω
        ((v k).Domain ⊕ u.Domain)), F, c, (congrArg₂ Sum.elim (hg k) hf).trans collapse_sum.symm,
          h2, h3⟩
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons]
      exact (hE k).sum hPN
  obtain ⟨u, hu, hPN, h1, f, z, hf, hz, hc⟩ := key (∑ k, d k • {k})
  have hsum {A : Type _} [AddCommMonoid A] (p : K → A) :
      ((∑ k, d k • {k} : Multiset K).map p).sum = ∑ k, d k • p k := by
    have h := map_sum (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom p))
      (fun k => d k • ({k} : Multiset K)) Finset.univ
    exact h.trans (Finset.sum_congr rfl fun k _ => by simp [map_nsmul])
  rw [hsum, hsum] at hPN
  rw [hsum] at hc
  exact ⟨u, hu, ⟨h1, hm, f, g, z, w, 0, hf, hg, hz, hw, by rw [hc, sub_self, map_zero]⟩, hPN⟩

end EmbeddedContact
