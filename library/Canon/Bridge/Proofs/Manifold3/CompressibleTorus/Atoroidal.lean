/-
Domains bounded by tori in a closed irreducible 3-manifold without incompressible tori.
-/
import Canon.Bridge.Proofs.Manifold3.CompressibleTorus.Filling
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.Manifold3.DehnFilling
import Mathlib.Topology.MetricSpace.Kuratowski
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Tori in manifolds without incompressible tori

In a closed irreducible 3-manifold in which no collared torus is injective on fundamental groups,
as is the case without a free abelian subgroup of rank two, a connected domain bounded by
bicollared tori has a torus whose outer side fills to the manifold, or the manifold is a Dehn
filling of it along an embedding homotopic to the inclusion. The manifold may live in any universe:
it is homeomorphic to a set of bounded sequences.

## Main results

* `Manifold3.CompressibleTorus.not_injective_map_torus`
* `Manifold3.CompressibleTorus.exists_isDehnFillingVia_of_forall_not_injective`
-/

noncomputable section

open Set Metric Topology Function
open Canon (SolidTorus IsTube)

universe u

namespace Manifold3.CompressibleTorus

/-- Without a free abelian subgroup of rank two in the fundamental group no map of the torus is
injective on fundamental groups. -/
theorem not_injective_map_torus {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] {x : X}
    (hab : ¬ ∃ f : Multiplicative (ℤ × ℤ) →* FundamentalGroup X x, Injective f)
    (f : C(Canon.Torus, X)) (p : Canon.Torus) : ¬ Injective (FundamentalGroup.map f p) := fun h =>
  hab ⟨((FundamentalGroup.fundamentalGroupMulEquivOfPath
      (PathConnectedSpace.somePath (f p) x)).toMonoidHom.comp (FundamentalGroup.map f p)).comp
    ((MulEquiv.prodMultiplicative ℤ ℤ).trans
      (FundamentalGroup.torusEquiv p.1 p.2).symm).toMonoidHom,
    fun _ _ hab => ((MulEquiv.prodMultiplicative ℤ ℤ).trans
      (FundamentalGroup.torusEquiv p.1 p.2).symm).injective (h
        ((FundamentalGroup.fundamentalGroupMulEquivOfPath
          (PathConnectedSpace.somePath (f p) x)).injective hab))⟩

/-- A compact Hausdorff second countable space is homeomorphic to one in the first universe. -/
theorem exists_homeomorph_small (X : Type u) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [SecondCountableTopology X] :
    ∃ S : Set (BoundedContinuousFunction ℕ ℝ), Nonempty (S ≃ₜ X) := by
  obtain ⟨f, hf⟩ := TopologicalSpace.exists_embedding_l_infty X
  exact ⟨range f, ⟨hf.toHomeomorph.symm⟩⟩

/-- A Dehn filling carried along homeomorphisms of both spaces. -/
theorem isDehnFillingVia_transport {κ : Type*} [Finite κ] {N N' A B : Type*} [TopologicalSpace N]
    [TopologicalSpace N'] [TopologicalSpace A] [TopologicalSpace B] (h : A ≃ₜ B) (r : N' ≃ₜ N)
    {j : N → A} {T : κ → Set N} {c : κ → Circle → N} (hf : Manifold3.IsDehnFillingVia j T c) :
    Manifold3.IsDehnFillingVia (h ∘ j ∘ r) (fun i => r ⁻¹' T i) fun i u => r.symm (c i u) := by
  obtain ⟨g, hg⟩ := hf
  refine ⟨fun i => h ∘ g i, ?_⟩
  have h2 := (hg.of_homeomorph r.symm).of_homeomorph_right h
  simp only [Homeomorph.symm_symm, Homeomorph.image_symm] at h2
  exact h2

/-- **Tori in manifolds without incompressible tori.** In a closed connected irreducible 3-manifold
in which no collared torus is injective on fundamental groups, a connected closed domain bounded by
bicollared tori has a torus whose outer side fills to the manifold with one solid torus, or an
embedding of it homotopic to its inclusion exhibits the manifold as a Dehn filling of it. -/
theorem exists_isDehnFillingVia_of_forall_not_injective {M : Type u} [TopologicalSpace M]
    [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (hirr : Manifold3.IsIrreducible M)
    (hnt : ∀ (c : Canon.Torus × ℝ → M) (hc : IsOpenEmbedding c), ¬ Injective (FundamentalGroup.map
      (⟨fun p => c (p, 0), hc.continuous.comp (by fun_prop)⟩ : C(Canon.Torus, M)) (1, 1)))
    {ι : Type*} [Finite ι] {C : Set M} (hC : IsClosed C) (hCc : IsPreconnected C)
    (hne : C.Nonempty) {e : ι → Circle × Circle × ℝ → M} (he : ∀ i, IsOpenEmbedding (e i))
    (hside : ∀ i p, e i p ∈ C ↔ p.2.2 ≤ 0)
    (hdis : Pairwise fun i k => Disjoint (range fun q : Circle × Circle => e i (q.1, q.2, 0))
      (range fun q : Circle × Circle => e k (q.1, q.2, 0)))
    (hfr : frontier C ⊆ ⋃ i, range fun q : Circle × Circle => e i (q.1, q.2, 0)) :
    (∃ (i : ι) (V : Set M) (j : C(V, M)) (c : Circle → V), IsClosed V ∧
      frontier V ⊆ range (fun q : Circle × Circle => e i (q.1, q.2, 0)) ∧
      (∀ p, e i p ∈ V ↔ 0 ≤ p.2.2) ∧
      Manifold3.IsDehnFillingVia j
        (fun _ : Unit => Subtype.val ⁻¹' range fun q : Circle × Circle => e i (q.1, q.2, 0))
        (fun _ => c)) ∨
    ∃ (j : C(C, M)) (c : ι → Circle → C),
      (⟨Subtype.val, continuous_subtype_val⟩ : C(C, M)).Homotopic j ∧
      Manifold3.IsDehnFillingVia j
        (fun i => Subtype.val ⁻¹' range fun q : Circle × Circle => e i (q.1, q.2, 0)) c := by
  obtain ⟨S, ⟨h⟩⟩ := exists_homeomorph_small M
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) S :=
    { atlas := range fun y : S =>
        h.toOpenPartialHomeomorph.trans (chartAt (EuclideanSpace ℝ (Fin 3)) (h y))
      chartAt := fun y =>
        h.toOpenPartialHomeomorph.trans (chartAt (EuclideanSpace ℝ (Fin 3)) (h y))
      mem_chart_source := fun y => by simp
      chart_mem_atlas := fun y => mem_range_self y }
  have : CompactSpace S := h.symm.compactSpace
  have : ConnectedSpace M := ‹_›
  have : PreconnectedSpace S :=
    ⟨by simpa using (isPreconnected_univ (α := M)).image h.symm h.symm.continuous.continuousOn⟩
  have : SecondCountableTopology S := h.secondCountableTopology
  have hS : Manifold3.IsIrreducible S := fun c hc => by
    obtain ⟨b, hb, hbo, hbS⟩ := hirr (h ∘ c) (h.isOpenEmbedding.comp hc)
    refine ⟨h.symm ∘ b, h.symm.isEmbedding.comp hb, ?_, ?_⟩
    · rw [image_comp]
      exact h.symm.isOpenMap _ hbo
    · rw [image_comp, hbS, ← range_comp]
      simp [Function.comp_def]
  let e' : ι → Canon.Torus × ℝ → S := fun i p => h.symm (e i (p.1.1, p.1.2, p.2))
  let lev : ι → Set M := fun i => range fun q : Circle × Circle => e i (q.1, q.2, 0)
  have hlev : ∀ i, (range fun x => e' i (x, 0)) = h ⁻¹' lev i := fun i => by
    rw [← Homeomorph.image_symm, ← range_comp]
    rfl
  have key := exists_isDehnFillingVia hS (C := h ⁻¹' C) ?_ (hC.preimage h.continuous) ?_
    (hne.preimage h.surjective) (e := e')
    (fun i => h.symm.isOpenEmbedding.comp
      ((he i).comp (Homeomorph.prodAssoc Circle Circle ℝ).isOpenEmbedding))
    (fun i p => by simp [e', hside])
    (fun i k hik => by
      simp only [hlev]
      exact (hdis hik).preimage h) ?_
  rotate_left
  · intro c hc
    refine ⟨(1, 1), fun hinj => hnt (h ∘ c) (h.isOpenEmbedding.comp hc) ?_⟩
    have hcomp := (FundamentalGroup.map_homeomorph_bijective h (c ((1, 1), 0))).injective.comp hinj
    exact fun a b hab => hcomp (((FundamentalGroup.map_comp_apply (h : C(S, M))
      ⟨fun q => c (q, 0), hc.continuous.comp (by fun_prop)⟩ (1, 1) a).symm.trans hab).trans
        (FundamentalGroup.map_comp_apply (h : C(S, M))
          ⟨fun q => c (q, 0), hc.continuous.comp (by fun_prop)⟩ (1, 1) b))
  · rw [← Homeomorph.image_symm]
    exact hCc.image _ h.symm.continuous.continuousOn
  · rw [← h.preimage_frontier]
    refine (preimage_mono hfr).trans (preimage_iUnion.subset.trans (subset_of_eq ?_))
    exact iUnion_congr fun i => (hlev i).symm
  let r : C ≃ₜ (h ⁻¹' C : Set S) := (h.symm.image C).trans
    (Homeomorph.setCongr (congrFun h.image_symm C))
  have hr : ∀ y : C, h (r y) = y := fun y => h.apply_symm_apply _
  let hm : C(S, M) := ⟨h, h.continuous⟩
  let rm : C(C, (h ⁻¹' C : Set S)) := ⟨r, r.continuous⟩
  have hincl : (hm.comp (⟨Subtype.val, continuous_subtype_val⟩ : C((h ⁻¹' C : Set S), S))).comp rm =
      ⟨Subtype.val, continuous_subtype_val⟩ := ContinuousMap.ext hr
  rcases key with ⟨i, V, j, c, hV, hVfr, hVs, hfill⟩ | ⟨j, c, hj, hfill⟩
  · let V' : Set M := h '' V
    have hpre : h ⁻¹' V' = V := preimage_image_eq _ h.injective
    let rV : V' ≃ₜ V := (h.image V).symm
    have hrV : ∀ y : V', h (rV y) = y := fun y =>
      congrArg Subtype.val ((h.image V).apply_symm_apply y)
    refine Or.inl ⟨i, V', (hm.comp j).comp ⟨rV, rV.continuous⟩, fun u => rV.symm (c u),
      h.isClosed_image.2 hV, ?_, fun p => ?_, ?_⟩
    · rw [← h.image_frontier]
      refine (image_mono hVfr).trans ?_
      rw [hlev, image_preimage_eq _ h.surjective]
    · have h2 := hVs ((p.1, p.2.1), p.2.2)
      rwa [← hpre, mem_preimage, h.apply_symm_apply] at h2
    · have hT : (Subtype.val ⁻¹' lev i : Set V') =
          rV ⁻¹' (Subtype.val ⁻¹' range fun x => e' i (x, 0)) := by
        rw [hlev]
        ext y
        show (y : M) ∈ lev i ↔ h (rV y) ∈ lev i
        rw [hrV]
      show Manifold3.IsDehnFillingVia (h ∘ j ∘ rV) (fun _ : Unit => (Subtype.val ⁻¹' lev i : Set V'))
        (fun _ u => rV.symm (c u))
      rw [hT]
      exact isDehnFillingVia_transport h rV hfill
  · refine Or.inr ⟨(hm.comp j).comp rm, fun i u => r.symm (c i u), ?_, ?_⟩
    · have := ((ContinuousMap.Homotopic.refl hm).comp hj).comp (.refl rm)
      rwa [hincl] at this
    have hT : (fun i => (Subtype.val ⁻¹' lev i : Set C)) =
        fun i => r ⁻¹' (Subtype.val ⁻¹' range fun x => e' i (x, 0)) := by
      funext i
      rw [hlev]
      ext y
      show (y : M) ∈ lev i ↔ h (r y) ∈ lev i
      rw [hr]
    show Manifold3.IsDehnFillingVia (h ∘ j ∘ r) (fun i => (Subtype.val ⁻¹' lev i : Set C))
      fun i u => r.symm (c i u)
    rw [hT]
    exact isDehnFillingVia_transport h r hfill

end Manifold3.CompressibleTorus
