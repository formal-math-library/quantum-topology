/-
The cobordism between two smoothings that consists of discs.
-/
import Canon.Lemmas.BarNatan.DiskCob3.Birth
import Canon.Lemmas.BarNatan.DiskCob3.Rigid
import Canon.Lemmas.BarNatan.DiskCob3.SaddleDisc
import Canon.Lemmas.BarNatan.Proofs.DiscLemma
import Canon.Lemmas.BarNatan.Proofs.DiscsExist
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Value

/-!
# The cobordism that consists of discs

Between any two smoothings there is exactly one cobordism all of whose components are discs.

## Main definitions and results

* `BarNatan.DiskCob3.discs`: the cobordism that consists of discs.
* `BarNatan.DiskCob3.homMk_eq_discs`: it is the only one.
* `BarNatan.DiskCob3.id_eq_discs`: it is the identity of a smoothing without circles.
* `BarNatan.DiskCob3.discs_comp_traceIso_hom`, `BarNatan.DiskCob3.discs_comp_birth`: an isotopy of
  the plane or the birth of a circle may follow it.
-/

open Set Metric Topology CategoryTheory
open FurtherNotions (pieces pieces_union pieces_image pieces_of_isConnected)

noncomputable section

namespace BarNatan.DiskCob3

open CylinderCobordism (solidCylinder)
open EmbeddedCob3 (stack curtain)

/-- All components of the set are discs. -/
def IsDiscs (C : Set (ℂ × ℝ)) : Prop :=
  ∀ P ∈ pieces C, Nonempty (P ≃ₜ closedBall (0 : ℂ) 1)

section IsDiscs

variable {C C' : Set (ℂ × ℝ)}

theorem IsDiscs.image (h : IsDiscs C) (G : (ℂ × ℝ) ≃ₜ (ℂ × ℝ)) : IsDiscs (G '' C) := by
  rintro P hP
  rw [pieces_image] at hP
  obtain ⟨Q, hQ, rfl⟩ := hP
  obtain ⟨e⟩ := h Q hQ
  exact ⟨(G.image Q).symm.trans e⟩

theorem IsDiscs.of_isotopic (h : IsDiscs C) (hC : Isotopic C C') : IsDiscs C' := by
  obtain ⟨G, -, rfl⟩ := isotopic_iff.1 hC
  exact h.image G

/-- A set homeomorphic to a disc is one disc. -/
theorem IsDiscs.of_homeomorph (e : C ≃ₜ closedBall (0 : ℂ) 1) : IsDiscs C := by
  have := isConnected_iff_connectedSpace.1
    ((convex_closedBall (0 : ℂ) 1).isConnected (nonempty_closedBall.2 zero_le_one))
  rw [IsDiscs, pieces_of_isConnected (isConnected_iff_connectedSpace.2
    (e.symm.surjective.connectedSpace e.symm.continuous))]
  rintro P rfl
  exact ⟨e⟩

theorem IsDiscs.union (h : IsDiscs C) (h' : IsDiscs C') (hC : IsClosed C) (hC' : IsClosed C')
    (hd : Disjoint C C') : IsDiscs (C ∪ C') := by
  rintro P hP
  rw [pieces_union hC hC' hd] at hP
  exact hP.elim (h P) (h' P)

end IsDiscs

variable {B : Set ℂ} (hB : B.Finite) {S S' T T' : DiskCob3 B} {C : Set (ℂ × ℝ)}

include hB in
theorem exists_isDiscs (S S' : DiskCob3 B) : ∃ C, IsCobordism S S' C ∧ IsDiscs C := by
  obtain ⟨C, hC, h⟩ := exists_discs hB S S'
  refine ⟨C, hC, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact h p hp

/-- The cobordism that consists of discs. -/
def discs (S S' : DiskCob3 B) : S ⟶ S' :=
  homMk _ (exists_isDiscs hB S S').choose_spec.1

/-- **Only one cobordism consists of discs.** -/
theorem homMk_eq_discs (hC : IsCobordism S S' C) : homMk C hC = discs hB S S' ↔ IsDiscs C := by
  have h1 := (exists_isDiscs hB S S').choose_spec
  refine ⟨fun h => h1.2.of_isotopic (homMk_eq_homMk.1 h).symm, fun h => homMk_eq_homMk.2 ?_⟩
  exact isotopic_of_discs hB hC h1.1 (fun p hp => h _ ⟨p, hp, rfl⟩) fun p hp => h1.2 _ ⟨p, hp, rfl⟩

theorem reverse_discs (S S' : DiskCob3 B) : reverse (discs hB S S') = discs hB S' S := by
  obtain ⟨C, hC, h⟩ := exists_isDiscs hB S S'
  rw [← (homMk_eq_discs hB hC).2 h, reverse_homMk, homMk_eq_discs]
  rw [← flip.image_symm]
  exact h.image flip.symm

theorem discs_comp_traceIso_hom {g : ℂ ≃ₜ ℂ} (hT : Carries g T T') :
    discs hB S T ≫ (traceIso hT).hom = discs hB S T' := by
  obtain ⟨C, hC, h⟩ := exists_isDiscs hB S T
  have h1 : move (Carries.refl S) hT (discs hB S T) = discs hB S T ≫ (traceIso hT).hom := by
    rw [← traceIso_hom_comp_move (Carries.refl S) hT, traceIso_hom, move_refl, Category.id_comp]
  rw [← h1, ← (homMk_eq_discs hB hC).2 h,
    (isTrack_track (Carries.refl S).isInner hT.isInner).move_homMk, homMk_eq_discs]
  exact h.image _

/-- The wall over the boundary of a disc, closed by the disc, is a disc. -/
theorem AddsDisc.nonempty_bowl_homeomorph {D : Set ℂ} (h : AddsDisc T T' D) :
    Nonempty (↥(frontier D ×ˢ Icc (0 : ℝ) (1 / 2) ∪ D ×ˢ {1 / 2}) ≃ₜ closedBall (0 : ℂ) 1) := by
  obtain ⟨g, hg⟩ := h.isDisc
  have hgD : ∀ z, z ∈ D ↔ ‖g.symm z‖ ≤ 1 := fun z => by
    rw [← hg, g.image_eq_preimage_symm, mem_preimage, mem_closedBall_zero_iff]
  have hgF : ∀ z, z ∈ frontier D ↔ ‖g.symm z‖ = 1 := fun z => by
    rw [← hg, ← g.image_frontier, frontier_closedBall _ one_ne_zero, g.image_eq_preimage_symm,
      mem_preimage, mem_sphere_zero_iff_norm]
  let G : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) :=
    (g.symm.prodCongr (Homeomorph.subRight (1 / 2 : ℝ))).trans TopManifold.lidHomeo
  have h1 : ∀ p, p ∈ frontier D ×ˢ Icc (0 : ℝ) (1 / 2) ∪ D ×ˢ {1 / 2} ↔
      (G p).2 = 0 ∧ ‖(G p).1‖ ≤ Real.exp (1 / 2) := by
    rintro ⟨z, t⟩
    have h2 : ‖(G (z, t)).1‖ = Real.exp (-(t - 1 / 2)) * ‖g.symm z‖ := by
      change ‖Real.exp (-(t - 1 / 2)) • g.symm z‖ = _
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h3 : (G (z, t)).2 = 0 ↔ _ := TopManifold.lidHomeo_snd_eq_zero
    rw [h2, h3]
    change (z ∈ frontier D ∧ t ∈ Icc (0 : ℝ) (1 / 2)) ∨ (z ∈ D ∧ t = 1 / 2) ↔
      (‖g.symm z‖ = 1 ∧ t - 1 / 2 ≤ 0 ∨ ‖g.symm z‖ ≤ 1 ∧ t - 1 / 2 = 0) ∧ _
    rw [hgD, hgF, or_and_right]
    refine or_congr ?_ ?_
    · rw [and_assoc]
      refine and_congr_right fun h => ?_
      rw [h, mul_one, Real.exp_le_exp, mem_Icc]
      constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
    · rw [and_assoc]
      refine and_congr_right fun h => ?_
      rw [sub_eq_zero]
      refine ⟨fun h' => ⟨h', ?_⟩, fun h' => h'.1⟩
      rw [h', sub_self, neg_zero, Real.exp_zero, one_mul]
      exact h.trans (Real.one_le_exp (by norm_num))
  have hr := Real.exp_pos (1 / 2)
  let F : {q : ℂ × ℝ // q.2 = 0 ∧ ‖q.1‖ ≤ Real.exp (1 / 2)} ≃ₜ closedBall (0 : ℂ) 1 :=
    { toFun := fun q => ⟨(Real.exp (1 / 2))⁻¹ • q.1.1, by
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
          inv_mul_le_one₀ hr]
        exact q.2.2⟩
      invFun := fun w => ⟨(Real.exp (1 / 2) • w, 0), rfl, by
        rw [norm_smul, Real.norm_of_nonneg hr.le, mul_le_iff_le_one_right hr]
        exact mem_closedBall_zero_iff.1 w.2⟩
      left_inv := fun q => Subtype.ext (Prod.ext (smul_inv_smul₀ hr.ne' q.1.1) q.2.1.symm)
      right_inv := fun w => Subtype.ext (inv_smul_smul₀ hr.ne' (w : ℂ))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨(G.subtype h1).trans F⟩

theorem discs_comp_birth {D : Set ℂ} (h : AddsDisc T T' D) :
    discs hB S T ≫ h.birth = discs hB S T' := by
  obtain ⟨C, hC, hd⟩ := exists_isDiscs hB S T
  rw [← (homMk_eq_discs hB hC).2 hd, AddsDisc.birth, homMk_comp_homMk, homMk_eq_discs]
  have h1 : stack C (birthSurface T.curve D) = stack C (curtain T.curve) ∪
      lower.symm '' (frontier D ×ˢ Icc 0 (1 / 2) ∪ D ×ˢ {1 / 2}) := by
    rw [stack_eq_union, stack_eq_union, birthSurface, image_union, union_right_comm]
  rw [h1]
  refine (hd.of_isotopic (isotopic_stack_curtain hC).symm).union
    ((IsDiscs.of_homeomorph h.nonempty_bowl_homeomorph.some).image _)
    (hC.stack (isCobordism_curtain T)).isCompact.isClosed
    (lower.symm.isClosedMap _ ((isClosed_frontier.prod isClosed_Icc).union
      (h.isClosed.prod isClosed_singleton))) (disjoint_left.2 ?_)
  rintro ⟨z, t⟩ h2 h3
  rw [lower.image_symm, mem_preimage, lower_apply] at h3
  have h4 : z ∈ D ∧ 2 * t ≤ 1 / 2 :=
    h3.elim (fun h3 => ⟨h.frontier_subset h3.1, h3.2.2⟩) fun h3 => ⟨h3.1, le_of_eq h3.2⟩
  rw [EmbeddedCob3.mem_stack_of_lt hC.subset_solidCylinder (by linarith)] at h2
  exact disjoint_left.1 h.disjoint h2.1 h4.1

/-- The curtain over an arc is a disc. -/
theorem nonempty_curtain_homeomorph {A : Set ℂ} {p q : ℂ} (hA : Jordan.IsArc A p q) :
    Nonempty (curtain A ≃ₜ closedBall (0 : ℂ) 1) := by
  obtain ⟨γ, hγ, hγi, rfl, -, -⟩ := hA
  obtain ⟨G, hG, -⟩ := exists_square_to_disc
  have hmem : ∀ w : closedBall (0 : ℂ) 1, ((G.symm w).re + 1) / 2 ∈ Icc (0 : ℝ) 1 ∧
      ((G.symm w).im + 1) / 2 ∈ Icc (0 : ℝ) 1 := fun w => by
    obtain ⟨u, hu, h⟩ := hG.ge w.2
    rw [← h, G.symm_apply_apply]
    exact ⟨⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩,
      ⟨by linarith [hu.2.1], by linarith [hu.2.2]⟩⟩
  let f : closedBall (0 : ℂ) 1 → ℂ × ℝ := fun w =>
    (γ (((G.symm w).re + 1) / 2), ((G.symm w).im + 1) / 2)
  have hf : Continuous f := (hγ.comp_continuous (by fun_prop) fun w => (hmem w).1).prodMk
    (by fun_prop)
  have hfi : Function.Injective f := fun w w' h => by
    have h1 := hγi (hmem w).1 (hmem w').1 (congrArg Prod.fst h)
    have h2 : ((G.symm w).im + 1) / 2 = ((G.symm w').im + 1) / 2 := congrArg Prod.snd h
    exact Subtype.ext (G.symm.injective (Complex.ext (by linarith) (by linarith)))
  refine ⟨((hf.isClosedEmbedding hfi).isEmbedding.toHomeomorph.trans (.setCongr ?_)).symm⟩
  ext ⟨z, t⟩
  constructor
  · rintro ⟨w, h⟩
    rw [← h]
    exact ⟨mem_image_of_mem γ (hmem w).1, (hmem w).2⟩
  · rintro ⟨⟨s, hs, rfl⟩, ht⟩
    have h1 : (⟨2 * s - 1, 2 * t - 1⟩ : ℂ) ∈ Icc (-1) 1 ×ℂ Icc (-1 : ℝ) 1 :=
      ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    refine ⟨⟨G ⟨2 * s - 1, 2 * t - 1⟩, hG ▸ mem_image_of_mem G h1⟩, ?_⟩
    simp only [f, G.symm_apply_apply]
    exact Prod.ext (congrArg γ (by ring)) (by ring)

/-- **The identity of a smoothing without circles** consists of discs. -/
theorem id_eq_discs (hS : S.IsCircleFree) : 𝟙 S = discs hB S S := by
  rw [id_eq_homMk, homMk_eq_discs]
  obtain ⟨𝒜, hfin, hd, hS, hA⟩ := hS
  have hc : ∀ 𝒜' ⊆ 𝒜, IsClosed (curtain (⋃₀ 𝒜')) := fun 𝒜' h => by
    refine IsClosed.prod ?_ isClosed_Icc
    rw [sUnion_eq_biUnion]
    refine (hfin.subset h).isClosed_biUnion fun A h' => ?_
    obtain ⟨p, q, h'', -⟩ := hA A (h h')
    exact h''.isCompact.isClosed
  rw [hS]
  refine hfin.induction_on_subset (motive := fun 𝒜' _ => IsDiscs (curtain (⋃₀ 𝒜'))) 𝒜 ?_
    fun {A 𝒜'} hA' h𝒜' hA𝒜' ih => ?_
  · rw [sUnion_empty, curtain, empty_prod]
    rintro P ⟨p, hp, -⟩
    exact hp.elim
  · obtain ⟨p, q, h, -⟩ := hA A hA'
    rw [sUnion_insert, curtain, union_prod]
    refine (IsDiscs.of_homeomorph (nonempty_curtain_homeomorph h).some).union ih
      (h.isCompact.isClosed.prod isClosed_Icc) (hc 𝒜' h𝒜') (disjoint_left.2 fun x hx hx' => ?_)
    obtain ⟨A', h1, h2⟩ := hx'.1
    exact disjoint_left.1 (hd hA' (h𝒜' h1) fun h => hA𝒜' (h ▸ h1)) hx.1 h2

end BarNatan.DiskCob3

end
