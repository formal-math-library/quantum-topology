/-
Every class of positive degree is carried away from finitely many points.
-/
import Canon.Lemmas.CassonGordon.Gadget.PantsSheets
import Canon.Lemmas.Duality.Oriented.SelfPairing

/-!
# Classes away from finitely many points

In a compact manifold a cocycle of positive degree is, up to a coboundary, zero on coordinate
balls round finitely many given points, so every class has compact support away from them.

## Main results

* `AlgebraicTopology.classesIn_compl_finite_eq_top`.
-/

open Set Metric Topology

noncomputable section

namespace AlgebraicTopology

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]

/-- **Classes live away from finitely many points.** -/
theorem classesIn_compl_finite_eq_top (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E M] {F : Set M} (hF : F.Finite) (k : ℕ) :
    classesIn Fᶜ (k + 1) = ⊤ := by
  classical
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨φ, hφ, rfl⟩ := exists_cocycleClass_eq z
  have : Finite F := hF
  obtain ⟨V, hV, hdisj⟩ := hF.t2_separation
  let e : F → OpenPartialHomeomorph M E := fun x =>
    (chartAt E (x : M)).restrOpen (V x) (hV x).2
  have hx : ∀ x : F, (x : M) ∈ (e x).source := fun x => ⟨mem_chart_source E (x : M), (hV x).1⟩
  have hr : ∀ x : F, ∃ r > 0, ball (e x x) r ⊆ (e x).target := fun x =>
    Metric.isOpen_iff.1 (e x).open_target _ ((e x).map_source (hx x))
  choose r hr0 hrt using hr
  let s : F → Set M := fun x => (e x).symm '' ball (e x x) (r x)
  have hsV : ∀ x, s x ⊆ V x := fun x => by
    rintro _ ⟨w, hw, rfl⟩
    exact ((e x).map_target (hrt x hw)).2
  have hso : ∀ x, IsOpen (s x) := fun x =>
    (e x).isOpen_image_symm_of_subset_target isOpen_ball (hrt x)
  have hsd : Pairwise (Function.onFun Disjoint s) := fun x y hne =>
    (hdisj x.2 y.2 fun h => hne (Subtype.ext h)).mono (hsV x) (hsV y)
  have h0 := mem_singularCocycles_iff.1 hφ
  obtain ⟨c, hc⟩ := exists_primitive_iUnion (s := s) hso hsd
    (by rw [h0]; exact isVanishingOn_zero _ _) fun x => by
    have : ContractibleSpace (ball (e x x) (r x)) :=
      (convex_ball _ _).contractibleSpace ⟨e x x, mem_ball_self (hr0 x)⟩
    have : ContractibleSpace (s x) :=
      ((e x).symm.homeomorphOfImageSubsetSource (hrt x) (t := s x) rfl).symm.contractibleSpace
    exact exists_primitive_of_contractibleSpace (by rw [h0]; exact isVanishingOn_zero _ _)
  have hsupp : φ - singularCoboundary ℚ M ℚ k c ∈ compactSupportCocycles Fᶜ (k + 1) := by
    refine ⟨⟨(⋃ x, s x)ᶜ, (isOpen_iUnion hso).isClosed_compl.isCompact,
      fun p hp hpF => hp (mem_iUnion.2 ⟨⟨p, hpF⟩, e ⟨p, hpF⟩ p, mem_ball_self (hr0 _),
        (e ⟨p, hpF⟩).left_inv (hx ⟨p, hpF⟩)⟩),
      by rwa [compl_compl]⟩, ?_⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, singularCoboundary_sq_apply, h0, sub_zero]
  convert mk_mem_classesIn hsupp using 1
  refine (Submodule.Quotient.eq _).2 ?_
  change φ - (φ - singularCoboundary ℚ M ℚ k c) ∈ singularCoboundariesB ℚ M ℚ (k + 1)
  rw [sub_sub_cancel]
  exact mem_singularCoboundaries_succ_iff.2 ⟨c, rfl⟩

end AlgebraicTopology

end
