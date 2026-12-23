import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.FinalFamily
import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.Slice
import Canon.CobordismProgram.Submanifolds.Proofs.LocalFamily
import Canon.CobordismSingularities.Structured.Proofs.Collar.SubmersedImage

/-!
# Families of submanifolds over spaces with a final topology

Let `B` carry the final topology of maps `q i : Q i → B`.  Members over `B` which form continuous
families of submanifolds over all `Q i` form one over `B`: near a point its submanifolds are the
graphs of maps, determined by the submanifolds, whose derivatives are continuous over `B` because
they are so over all `Q i`.

## Main results

* `CobordismProgram.Topological.IsFinalFamily.isFamilyOn`: descent of families.
-/

open Set Filter Canon.Bordism CobordismProgram.Submanifolds
open CobordismSingularities.Collar (isFibrewiseSubmanifold_of_graph)
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Topological

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*}
  {Q : ι → Type*} [∀ i, TopologicalSpace (Q i)]
  {B : Type*} [TopologicalSpace B] {q : ∀ i, Q i → B} {D : FieldKind E} {d : ℕ} {v : B → Member D}
  {W : Set (E × B)}

/-- The points with values in a closed set are closed in the domain of a family. -/
theorem isOpen_diff_of_isFamilyOn {P : Type*} [TopologicalSpace P] {w : P → Member D}
    {W : Set (E × P)} (hw : IsFamilyOn D d W w) (hW : IsOpen W) {C : Set D.Value}
    (hC : IsClosed C) : IsOpen (W \ {p | ∃ h : p ∈ familyGraph w, fieldValue w ⟨p, h⟩ ∈ C}) := by
  set A : Set (E × P) := {p | ∃ h : p ∈ familyGraph w, fieldValue w ⟨p, h⟩ ∈ C}
  have h : W \ A = W \ closure (A ∩ W) := by
    refine Subset.antisymm (fun p hp ↦ ⟨hp.1, fun hpc ↦ hp.2 ?_⟩) fun p hp ↦
      ⟨hp.1, fun hpA ↦ hp.2 (subset_closure ⟨hpA, hp.1⟩)⟩
    have hpw := hw.isClosed p (closure_mono (fun q hq ↦ ⟨hq.1.1, hq.2⟩ :
      A ∩ W ⊆ familyGraph w ∩ W) hpc) hp.1
    refine ⟨hpw, (hC.preimage hw.continuous_value).closure_subset (a := ⟨p, hpw, hp.1⟩)
      (closure_subtype.2 (closure_mono ?_ hpc))⟩
    exact fun q hq ↦ ⟨⟨q, hq.1.1, hq.2⟩, hq.1.2, rfl⟩
  rw [h]
  exact hW.sdiff isClosed_closure

/-- **Descent of families.** Members over a space with a final topology form a family when they do
so over all sources. -/
theorem IsFinalFamily.isFamilyOn (h : IsFinalFamily q) (hW : IsOpen W)
    (hv : ∀ i, IsFamilyOn D d ((fun p : E × Q i ↦ (p.1, q i p.2)) ⁻¹' W) (v ∘ q i)) :
    IsFamilyOn D d W v := by
  have hm : ∀ i, Continuous fun p : E × Q i ↦ (p.1, q i p.2) := fun i ↦
    continuous_fst.prodMk ((h.continuous i).comp continuous_snd)
  have hop : ∀ {C : Set D.Value}, IsClosed C →
      IsOpen (W \ {p | ∃ h : p ∈ familyGraph v, fieldValue v ⟨p, h⟩ ∈ C}) := fun hC ↦
    h.isOpen_prod fun i ↦ isOpen_diff_of_isFamilyOn (hv i) (hW.preimage (hm i)) hC
  refine ⟨isFibrewiseSubmanifold_of_graph fun p hp ↦ ?_, fun p hp hpW ↦ ?_, ?_, fun p hpW ↦ ?_⟩
  · obtain ⟨e₀, b₀⟩ := p
    obtain ⟨i, x₀, rfl⟩ := h.exists_eq b₀
    obtain ⟨T, π, hT, hπ, hinj⟩ := exists_coordinate (hv i).isSubmanifold (p := (e₀, x₀)) hp
    set S : Set (E × B) := familyGraph v ∩ W
    -- the point is a graph point
    obtain ⟨N, N', g, hN, -, hpN, -, -, huniq⟩ :=
      exists_graph (hv i).isSubmanifold hT π (p := (e₀, x₀)) hp hinj
    obtain ⟨K, hK, hKN, hKc⟩ := local_compact_nhds (((hN.inter (hW.preimage (hm i))).preimage
      (Continuous.prodMk_left x₀)).mem_nhds ⟨hpN, hp.2⟩)
    have hpt : IsGraphPoint π K (slice S (q i x₀)) (π e₀) e₀ :=
      ⟨mem_interior_iff_mem_nhds.2 hK, hp, rfl, hinj, fun w hw hwS hwx ↦
        (huniq (w, x₀) ⟨hwS, (hKN hw).1⟩).2.symm.trans
          ((congrArg (fun x ↦ g (x, x₀)) hwx).trans (huniq (e₀, x₀) ⟨hp, hpN⟩).2)⟩
    obtain ⟨O₀, g₀, hO₀, hxO₀, -, hg₀⟩ := hpt.exists_graph (hv i).isSubmanifold hT
      (fun p hp hpW ↦ ⟨(hv i).isClosed p hp hpW, hpW⟩) hKc (s₀ := x₀) fun e he ↦ (hKN he).2
    obtain ⟨V, hV, hVO, hVc⟩ :=
      local_compact_nhds ((hO₀.preimage (Continuous.prodMk_left x₀)).mem_nhds hxO₀)
    -- there are graph points over a compact set and an open set of parameters
    let O : Set B := {b | (∀ e ∈ K, (e, b) ∈ W) ∧ ∀ x ∈ V, ∃ w, IsGraphPoint π K (slice S b) x w}
    have hO : IsOpen O := h.isOpen _ fun j ↦ isOpen_setOf_isGraphPoint (hv j).isSubmanifold hT
      (hW.preimage (hm j)) (fun p hp hpW ↦ ⟨(hv j).isClosed p hp hpW, hpW⟩) hKc hVc
    have hbO : q i x₀ ∈ O := ⟨fun e he ↦ (hKN he).2, fun x hx ↦ ⟨_, hg₀ (x, x₀) (hVO hx)⟩⟩
    let H : T × B → E := fun y ↦ Classical.epsilon fun w ↦ IsGraphPoint π K (slice S y.2) y.1 w
    have hH : ∀ y : T × B, y.1 ∈ V → y.2 ∈ O → IsGraphPoint π K (slice S y.2) y.1 (H y) :=
      fun y hy hyO ↦ Classical.epsilon_spec (hyO.2 y.1 hy)
    -- they depend smoothly on the point of the compact set
    have hHj : ∀ j, IsSmoothAlongFibres (fun y : T × Q j ↦ H (y.1, q j y.2))
        (interior V ×ˢ (q j ⁻¹' O)) := fun j ↦ isSmoothAlongFibres_of_local fun y hy ↦ by
      obtain ⟨O', g', hO', hyO', hg', hgp⟩ := (hH (y.1, q j y.2) (interior_subset hy.1)
        hy.2).exists_graph (hv j).isSubmanifold hT
          (fun p hp hpW ↦ ⟨(hv j).isClosed p hp hpW, hpW⟩) hKc (s₀ := y.2) hy.2.1
      have hU : IsOpen (interior V ×ˢ (q j ⁻¹' O)) :=
        isOpen_interior.prod (hO.preimage (h.continuous j))
      refine ⟨O' ∩ interior V ×ˢ (q j ⁻¹' O), g', hO'.inter hU, ⟨hyO', hy⟩,
        ⟨fun z hz ↦ hg'.1 z hz.1, fun k ↦ (hg'.2 k).mono inter_subset_left⟩, fun z hz ↦ ?_⟩
      have hz' := hH (z.1, q j z.2) (interior_subset hz.2.1) hz.2.2
      exact (hgp z hz.1).eq _ (interior_subset hz'.mem_interior) hz'.mem hz'.apply_eq
    have hHs : IsSmoothAlongFibres H (interior V ×ˢ O) := by
      refine ⟨fun y hy ↦ ?_, fun k ↦ ?_⟩
      · obtain ⟨j, x, hx⟩ := h.exists_eq y.2
        have := (hHj j).1 (y.1, x) ⟨hy.1, by rw [mem_preimage, hx]; exact hy.2⟩
        simpa only [hx] using this
      · have := isOpen_interior (s := V).isLocallyClosed.locallyCompactSpace
        have hc : Continuous fun y : interior V × O ↦
            iteratedFDeriv ℝ k (fun x ↦ H (x, y.2)) y.1 :=
          (h.restrict (.inr hO)).continuous_prod fun j ↦ by
            refine ((hHj j).2 k).comp_continuous
              (f := fun y : interior V × ↥(q j ⁻¹' O) ↦ ((y.1 : T), (y.2 : Q j))) ?_ ?_
            · fun_prop
            · exact fun y ↦ ⟨y.1.2, y.2.2⟩
        rw [continuousOn_iff_continuous_domRestrict]
        exact hc.comp (f := fun y : ↥(interior V ×ˢ O) ↦
          ((⟨y.1.1, y.2.1⟩ : interior V), (⟨y.1.2, y.2.2⟩ : O))) (by fun_prop)
    refine ⟨T, π, interior V ×ˢ O, {y | y.1 ∈ interior K ∧ π y.1 ∈ interior V ∧ y.2 ∈ O}, H, hT, hπ,
      isOpen_interior.prod hO, ?_, ⟨mem_interior_iff_mem_nhds.2 hK, mem_interior_iff_mem_nhds.2 hV,
        hbO⟩, hHs, fun y hy ↦ ?_, fun y hy hyS ↦ ⟨hy.2, ?_⟩⟩
    · exact (isOpen_interior.preimage continuous_fst).inter
        ((isOpen_interior.preimage (π.continuous.comp continuous_fst)).inter
          (hO.preimage continuous_snd))
    · have := hH y (interior_subset hy.1) hy.2
      exact ⟨this.mem, this.apply_eq⟩
    · exact ((hH (π y.1, y.2) (interior_subset hy.2.1) hy.2.2).eq y.1 (interior_subset hy.1) hyS
        rfl).symm
  · by_contra hpv
    obtain ⟨p', hp', hp''⟩ := mem_closure_iff.1 hp _ (hop isClosed_univ) ⟨hpW, fun h ↦ hpv h.1⟩
    exact hp'.2 ⟨hp''.1, trivial⟩
  · refine continuous_iff_isClosed.2 fun C hC ↦ isOpen_compl_iff.1 ?_
    convert (hop hC).preimage continuous_subtype_val using 1
    ext p
    exact ⟨fun hp ↦ ⟨p.2.2, fun h ↦ hp h.2⟩, fun hp h ↦ hp.2 ⟨p.2.1, h⟩⟩
  · obtain ⟨⟨e, b⟩, hp⟩ := p
    obtain ⟨i, x, rfl⟩ := h.exists_eq b
    exact (hv i).isAdmissible ⟨(e, x), hp⟩ hpW

end CobordismProgram.Topological
