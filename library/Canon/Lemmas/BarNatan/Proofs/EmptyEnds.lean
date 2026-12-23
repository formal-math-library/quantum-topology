/-
The endomorphisms of the empty smoothing.
-/
import Canon.Lemmas.BarNatan.CylinderSphereModels
import Canon.Lemmas.BarNatan.DiskCob3.Smooth
import Canon.Lemmas.BarNatan.DiskCob3l.Forget
import Canon.Lemmas.BarNatan.DiskCob3l.NoEnds
import Canon.Lemmas.BarNatan.DiskCob3l.Sphere
import Canon.Lemmas.BarNatan.DiskCob3l.StrandFunction
import Canon.Lemmas.BarNatan.Generation.Proofs.FirstBirth
import Canon.Lemmas.BarNatan.MarkedComponent.BirthFactor
import Canon.Lemmas.BarNatan.Proofs.AbstractDiscs

/-!
# The endomorphisms of the empty smoothing

Modulo the local relations every closed surface in the cylinder is a multiple of the empty surface
plus a cobordism that begins with the birth of a circle.  So forgetting how surfaces lie in the
cylinder is bijective on the endomorphisms of the empty smoothing as soon as it is bijective on the
morphisms between smoothings with at most one circle that are not both empty.

## Main results

* `BarNatan.DiskCob3l.homMk_torus`: a torus is twice the empty cobordism.
* `BarNatan.DiskCob3l.bijective_map_of_curve_eq_empty`: the endomorphisms of the empty smoothing.
* `BarNatan.DiskCob3l.bijective_forget_zero_map`: all smoothings without boundary points.
-/

open Set Metric CategoryTheory

namespace BarNatan

open SphereModels (torus bounds_of_mem_torus torus_subset isCompact_torus nonempty_homeomorph_torus)

namespace DiskCob3

variable {B : Set ℂ} {S : DiskCob3 B}

theorem eq_empty_of_curve_eq_empty (hS : S.curve = ∅) : B = ∅ := by
  refine eq_empty_of_forall_notMem fun b hb => ?_
  exact (hS.subset ((S.mem_curve_of_norm_eq_one (mem_sphere_zero_iff_norm.1 (S.subset_sphere hb))).2
    hb)).elim

/-- A torus is a cobordism from the empty smoothing to itself. -/
theorem isCobordism_torus (hS : S.curve = ∅) : IsCobordism S S torus := by
  have hB := eq_empty_of_curve_eq_empty hS
  refine IsCobordism.of_radial isCompact_torus.isClosed
    (torus_subset.trans (prod_mono ball_subset_closedBall Ioo_subset_Icc_self))
    ⟨1 / 4, by norm_num, fun z t ht _ => ?_⟩ ⟨1 / 4, by norm_num, fun z t _ ht => ?_⟩
    ⟨3 / 4, by norm_num, fun z t hz _ _ _ => ?_⟩ fun p hp hp' =>
      hasFlatChartAt_of_isNeatSurface SphereModels.isCobordism_torus.2.2.2.2.1 hp hp'
  · rw [hS]
    exact iff_of_false (fun h => by linarith [(bounds_of_mem_torus h).2.2.2]) (notMem_empty z)
  · rw [hS]
    exact iff_of_false (fun h => by linarith [(bounds_of_mem_torus h).2.2.1]) (notMem_empty z)
  · subst hB
    refine iff_of_false (fun h => by linarith [(bounds_of_mem_torus h).2.1]) fun h => ?_
    exact ((mem_rays_iff (norm_pos_iff.1 (by linarith))).1 h).elim

end DiskCob3

open DiskCob3

namespace DiskCob3l

/-- **A torus is twice the empty cobordism.** -/
theorem homMk_torus {B : Set ℂ} {S : DiskCob3 B} (hS : S.curve = ∅) :
    homMk torus (isCobordism_torus hS) = (2 : ℤ) • 𝟙 ((proj B).obj S) := by
  have h0 : EmbeddedCob3.curtain S.curve = ∅ := by rw [hS, EmbeddedCob3.curtain, empty_prod]
  obtain ⟨f⟩ := nonempty_homeomorph_torus
  have h1 : 𝟙 ((proj B).obj S) = homMk _ (isCobordism_curtain S) :=
    ((proj B).map_id S).symm.trans (congrArg (proj B).map (id_eq_homMk S))
  rw [homMk_eq_two_nsmul (isCobordism_torus hS) (isCobordism_curtain S) (h0 ▸ empty_subset _)
    ((Homeomorph.setCongr (by rw [h0, sdiff_empty])).trans f.symm), h1, two_zsmul, two_nsmul]

/-- **The endomorphisms of the empty smoothing**: forgetting how surfaces lie in the cylinder is
bijective on them if it is bijective on the morphisms between smoothings with at most one circle
that are not both empty. -/
theorem bijective_map_of_curve_eq_empty
    (h : ∀ S T : DiskCob3 (circlePoints 0), HasAtMostOneCircle S → HasAtMostOneCircle T →
      ¬(S.curve = ∅ ∧ T.curve = ∅) →
        Function.Bijective ((forget 0).map : ((proj _).obj S ⟶ (proj _).obj T) → _))
    {S : DiskCob3 (circlePoints 0)} (hS : S.curve = ∅) :
    Function.Bijective ((forget 0).map : ((proj _).obj S ⟶ (proj _).obj S) → _) := by
  have hB : (circlePoints 0).Finite := S.finite
  have hS₀ : S.IsCircleFree :=
    ⟨∅, finite_empty, pairwiseDisjoint_empty, by rw [sUnion_empty, hS], fun _ h => h.elim⟩
  have hr := isReading_type S
  have : IsEmpty S.type.Loop := hS₀.isEmpty_loop hr
  have h1 : ∀ {U D}, AddsDisc S U D → HasAtMostOneCircle U := fun hU => .inr ⟨S, _, hS, hU⟩
  have hne : ∀ {U D}, AddsDisc S U D → U.curve ≠ ∅ := fun {U D} hU h0 => by
    obtain ⟨g, rfl⟩ := hU.isDisc
    have h2 := hU.curve_eq.symm.trans h0
    rw [← g.image_frontier, frontier_closedBall _ one_ne_zero] at h2
    exact h2.subset (.inr (mem_image_of_mem g (mem_sphere_zero_iff_norm.2 norm_one)))
  have hbirth : ∀ {U D} (hU : AddsDisc S U D),
      (forget 0).map ((proj _).map hU.birth) ≫ (forgetObjIso (hU.isReading hr)).hom =
        (forgetObjIso hr).hom ≫ Cob3l.homMk (Cobordism.gather ∅ 0) := fun hU => by
    refine (forget_map_comp_forgetObjIso_hom hr (hU.isReading hr) hU.isCobordism_birth).trans ?_
    exact congrArg (fun X => (forgetObjIso hr).hom ≫ Cob3l.homMk X)
      (((homMk_eq_discs hB _).1 (hU.birth_eq_discs hS₀)).underlying_eq _ _ _)
  have hdeath : ∀ {U D} (hU : AddsDisc S U D),
      (forget 0).map ((proj _).map hU.death) ≫ (forgetObjIso hr).hom =
        (forgetObjIso (hU.isReading hr)).hom ≫ Cob3l.homMk (Cobordism.gather ∅ 0) := fun hU => by
    refine (forget_map_comp_forgetObjIso_hom (hU.isReading hr) hr hU.isCobordism_death).trans ?_
    exact congrArg (fun X => (forgetObjIso (hU.isReading hr)).hom ≫ Cob3l.homMk X)
      (((homMk_eq_discs hB _).1 (hU.death_eq_discs hS₀)).underlying_eq _ _ _)
  obtain ⟨U, D, hU, -⟩ := exists_addsDisc_nhds (S := S) Filter.univ_mem (mem_ball_self one_pos)
    (hS ▸ notMem_empty 0)
  set b := (proj _).map hU.birth
  -- all births of a circle are equal up to isomorphism
  have hmove : ∀ {U' D'} (hU' : AddsDisc S U' D'), ∃ α, (proj _).map hU'.birth = b ≫ α :=
    fun {U' D'} hU' => by
    obtain ⟨α, hα⟩ := (h U U' (h1 hU) (h1 hU') fun h => hne hU h.1).2
      ((forgetObjIso (hU.isReading hr)).hom ≫ (forgetObjIso (hU'.isReading hr)).inv)
    refine ⟨α, (h S U' (.inl hS) (h1 hU') fun h => hne hU' h.2).1 ?_⟩
    rw [Functor.map_comp, hα, ← Category.assoc, hbirth hU, ← hbirth hU', Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  have hgen : ∀ f : S ⟶ S, (proj _).map f = 𝟙 _ ∨ ∃ y, (proj _).map f = b ≫ y := fun f => by
    rcases exists_eq_birth_comp hS f with ⟨U', D', hU', y, rfl⟩ | ⟨-, rfl⟩
    · obtain ⟨α, hα⟩ := hmove hU'
      exact .inr ⟨α ≫ (proj _).map y, by rw [Functor.map_comp, hα, Category.assoc]⟩
    · exact .inl ((proj _).map_id S)
  obtain ⟨t, ht⟩ : ∃ t, b ≫ t = (2 : ℤ) • 𝟙 _ := by
    rcases hgen (DiskCob3.homMk _ (isCobordism_torus hS)) with h2 | ⟨y, hy⟩
    · have h3 := h2.symm.trans (homMk_torus hS)
      rw [two_zsmul, left_eq_add] at h3
      exact ⟨0, by rw [h3, smul_zero, Limits.comp_zero]⟩
    · exact ⟨y, hy.symm.trans (homMk_torus hS)⟩
  refine Cob3l.bijective_map_end (forget 0) (forgetObjIso hr) (forgetObjIso (hU.isReading hr))
    (hbirth hU) (hdeath hU) hU.birth_comp_death ht (fun x => ?_)
    (h U S (h1 hU) (.inl hS) fun h => hne hU h.1)
  induction mem_closure_homMk x using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨C, hC, rfl⟩ := hx
    rcases hgen (DiskCob3.homMk C hC) with h2 | ⟨y, hy⟩
    · exact ⟨1, 0, by rw [one_smul, Limits.comp_zero, add_zero]; exact h2⟩
    · exact ⟨0, y, by rw [zero_smul, zero_add]; exact hy⟩
  | zero => exact ⟨0, 0, by simp⟩
  | add x x' _ _ hx hx' =>
    obtain ⟨n, y, rfl⟩ := hx
    obtain ⟨n', y', rfl⟩ := hx'
    exact ⟨n + n', y + y', by rw [Preadditive.comp_add, add_smul, add_add_add_comm]⟩
  | neg x _ hx =>
    obtain ⟨n, y, rfl⟩ := hx
    exact ⟨-n, -y, by rw [Preadditive.comp_neg, neg_smul, neg_add]⟩

/-- **Smoothings without boundary points**: forgetting how surfaces lie in the cylinder is bijective
on the morphisms between them if it is bijective on the morphisms between smoothings with at most
one circle that are not both empty. -/
theorem bijective_forget_zero_map
    (h : ∀ S T : DiskCob3 (circlePoints 0), HasAtMostOneCircle S → HasAtMostOneCircle T →
      ¬(S.curve = ∅ ∧ T.curve = ∅) →
        Function.Bijective ((forget 0).map : ((proj _).obj S ⟶ (proj _).obj T) → _))
    (S T : DiskCob3 (circlePoints 0)) :
    Function.Bijective ((forget 0).map : ((proj _).obj S ⟶ (proj _).obj T) → _) := by
  refine bijective_map_of_hasAtMostOneCircle (forget 0) (range_eq_empty _) (fun S T hS hT => ?_) S T
  by_cases h0 : S.curve = ∅ ∧ T.curve = ∅
  · obtain rfl : S = T := Subtype.ext (h0.1.trans h0.2.symm)
    exact bijective_map_of_curve_eq_empty h h0.1
  · exact h S T hS hT h0

end DiskCob3l

end BarNatan
