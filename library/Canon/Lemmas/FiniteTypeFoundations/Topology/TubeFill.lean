/-
A homeomorphism of the exteriors of two tangles which is the evident one on their boundaries
extends over the tubes.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.Dig

/-!
# Filling the tubes

A homeomorphism between the exteriors of two bottom-top tangles which carries the parametrised
boundary to the parametrised boundary and each side of a tube to the same side, point by point in
the parameters, extends by the parameters over the tubes.

## Main results

* `FiniteTypeFoundations.BottomTopTangle.exists_homeomorph_fill`.
-/

open Set Topology TopManifold Metric
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations.BottomTopTangle

variable {g f : ℕ} {T T' : BottomTopTangle g f}

/-- A parameter of the closed tube as one of the domain. -/
def unitTubeParam : C(I × closedBall (0 : ℂ) 1, TubeDomain) :=
  ⟨fun p => (p.1, ⟨p.2, closedBall_subset_closedBall one_le_two p.2.2⟩), by fun_prop⟩

/-- Whether a boundary point is dug out depends only on the feet. -/
theorem param_notMem_exterior {q : modelSurface 0 0} (h : T.param q ∉ T.exterior) :
    T'.param q ∉ T'.exterior := by
  obtain ⟨a, e, w, hw, rfl⟩ := T.exists_endPoint_of_notMem h
  rw [← T'.tube_end, T'.tube_mem_exterior_iff]
  exact not_le.2 hw

/-- A map of the exteriors, evident on the boundary, fills in over the tubes. -/
theorem exists_map_fill (G : C(T.exterior, T'.exterior))
    (hparam : ∀ q (h : T.param q ∈ T.exterior), (G ⟨_, h⟩ : T'.carrier) = T'.param q)
    (htube : ∀ a t ζ (h : T.tube a (sideParam t ζ) ∈ T.exterior),
      (G ⟨_, h⟩ : T'.carrier) = T'.tube a (sideParam t ζ)) :
    ∃ F : C(T.carrier, T'.carrier), (∀ q, F (T.param q) = T'.param q) ∧
      (∀ a p, ‖((p : TubeDomain).2 : ℂ)‖ ≤ 1 → F (T.tube a p) = T'.tube a p) ∧
      ∀ x : T.exterior, F (x : T.carrier) = G x := by
  classical
  have := T.isTopologicalManifold.t2Space
  have := T'.connectedSpace
  let b : ArcIndex g f × (I × closedBall (0 : ℂ) 1) → T.carrier :=
    fun p => T.tube p.1 (unitTubeParam p.2)
  let u : ArcIndex g f × (I × closedBall (0 : ℂ) 1) → T'.carrier :=
    fun p => T'.tube p.1 (unitTubeParam p.2)
  have hb : Continuous b := T.isEmbedding_tube.continuous.comp
    (continuous_fst.prodMk (unitTubeParam.continuous.comp continuous_snd))
  have hu : Continuous u := T'.isEmbedding_tube.continuous.comp
    (continuous_fst.prodMk (unitTubeParam.continuous.comp continuous_snd))
  have hbi : Function.Injective b := by
    rintro ⟨a, t, w⟩ ⟨a', t', w'⟩ h
    obtain ⟨rfl, e⟩ := Prod.mk.inj (T.isEmbedding_tube.injective
      (a₁ := (a, unitTubeParam (t, w))) (a₂ := (a', unitTubeParam (t', w'))) h)
    obtain ⟨rfl, ew⟩ := Prod.mk.inj e
    rw [show w = w' from Subtype.ext (congrArg Subtype.val ew :)]
  have hcov : range b ∪ T.exterior = univ := eq_univ_of_forall fun y => by
    by_cases hy : y ∈ T.exterior
    · exact Or.inr hy
    obtain ⟨a, ⟨t, w⟩, hw, rfl⟩ := mem_iUnion.1 (not_not.1 hy)
    exact Or.inl ⟨(a, t, ⟨w, mem_closedBall_zero_iff.2 hw.le⟩), rfl⟩
  let v : T.carrier → T'.carrier := fun y =>
    if h : y ∈ T.exterior then (G ⟨y, h⟩ : T'.carrier) else Classical.arbitrary _
  have hv : ContinuousOn v T.exterior := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp G.continuous).congr fun y => by simp [v, Set.domRestrict_apply, y.2]
  have huv : ∀ p, b p ∈ T.exterior → u p = v (b p) := by
    rintro ⟨a, t, w⟩ hp
    have h1 : ‖(w : ℂ)‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.1 w.2) ((T.tube_mem_exterior_iff _ _).1 hp)
    have e : unitTubeParam (t, w) = sideParam t ⟨w, by simpa [Submonoid.unitSphere] using h1⟩ :=
      rfl
    show T'.tube a (unitTubeParam (t, w)) = v (T.tube a (unitTubeParam (t, w)))
    rw [e] at ⊢
    exact ((dif_pos (e ▸ hp)).trans (htube _ _ _ _)).symm
  obtain ⟨F, hFb, hFv⟩ := exists_map_of_cover hb hbi T.isClosed_exterior hcov hu hv huv
  have htubes : ∀ a p, ‖((p : TubeDomain).2 : ℂ)‖ ≤ 1 → F (T.tube a p) = T'.tube a p :=
    fun a p hp => hFb (a, p.1, ⟨p.2, mem_closedBall_zero_iff.2 hp⟩)
  refine ⟨F, fun q => ?_, htubes, fun x => (hFv x x.2).trans (dif_pos x.2)⟩
  by_cases hq : T.param q ∈ T.exterior
  · exact (hFv _ hq).trans ((dif_pos hq).trans (hparam q hq))
  · obtain ⟨a, e, w, hw, rfl⟩ := T.exists_endPoint_of_notMem hq
    rw [← T.tube_end, ← T'.tube_end]
    exact htubes a _ hw.le

/-- **A homeomorphism of the exteriors, evident on the boundary, fills in over the tubes.** -/
theorem exists_homeomorph_fill (G : T.exterior ≃ₜ T'.exterior)
    (hparam : ∀ q (h : T.param q ∈ T.exterior), (G ⟨_, h⟩ : T'.carrier) = T'.param q)
    (htube : ∀ a t ζ (h : T.tube a (sideParam t ζ) ∈ T.exterior),
      (G ⟨_, h⟩ : T'.carrier) = T'.tube a (sideParam t ζ)) :
    ∃ F : T.carrier ≃ₜ T'.carrier, (∀ q, F (T.param q) = T'.param q) ∧
      T.orientation.PreservesOn T'.orientation F univ ∧
      (∀ a p, ‖((p : TubeDomain).2 : ℂ)‖ ≤ 1 → F (T.tube a p) = T'.tube a p) ∧
      ∀ x : T.exterior, F (x : T.carrier) = G x := by
  have hparam' : ∀ q (h : T'.param q ∈ T'.exterior),
      (G.symm ⟨_, h⟩ : T.carrier) = T.param q := fun q h => by
    have h' : T.param q ∈ T.exterior := by_contra fun hc => param_notMem_exterior hc h
    rw [show (⟨T'.param q, h⟩ : T'.exterior) = G ⟨_, h'⟩ from Subtype.ext (hparam q h').symm,
      G.symm_apply_apply]
  have htube' : ∀ a t ζ (h : T'.tube a (sideParam t ζ) ∈ T'.exterior),
      (G.symm ⟨_, h⟩ : T.carrier) = T.tube a (sideParam t ζ) := fun a t ζ h => by
    have h' : T.tube a (sideParam t ζ) ∈ T.exterior :=
      T.tube_mem_exterior _ _ (Circle.norm_coe ζ).ge
    rw [show (⟨_, h⟩ : T'.exterior) = G ⟨_, h'⟩ from Subtype.ext (htube a t ζ h').symm,
      G.symm_apply_apply]
  obtain ⟨F, hFp, hFt, hFe⟩ := exists_map_fill ⟨G, G.continuous⟩ hparam htube
  obtain ⟨F', hF'p, hF't, hF'e⟩ := exists_map_fill ⟨G.symm, G.symm.continuous⟩ hparam' htube'
  have key : ∀ {A B : BottomTopTangle g f} (K : A.exterior ≃ₜ B.exterior) (P : C(A.carrier, B.carrier))
      (Q : C(B.carrier, A.carrier)), (∀ x : A.exterior, P (x : A.carrier) = K x) →
      (∀ x : B.exterior, Q (x : B.carrier) = K.symm x) →
      (∀ a p, ‖((p : TubeDomain).2 : ℂ)‖ ≤ 1 → P (A.tube a p) = B.tube a p) →
      (∀ a p, ‖((p : TubeDomain).2 : ℂ)‖ ≤ 1 → Q (B.tube a p) = A.tube a p) →
      ∀ y, Q (P y) = y := by
    intro A B K P Q hPe hQe hPt hQt y
    by_cases hy : y ∈ A.exterior
    · rw [show P y = K ⟨y, hy⟩ from hPe ⟨y, hy⟩, hQe, K.symm_apply_apply]
    · obtain ⟨a, p, hp, rfl⟩ := mem_iUnion.1 (not_not.1 hy)
      rw [hPt a p (le_of_lt hp), hQt a p (le_of_lt hp)]
  let E : T.carrier ≃ₜ T'.carrier :=
    { toFun := F, invFun := F', left_inv := key G F F' hFe hF'e hFt hF't,
      right_inv := key G.symm F' F hF'e (by simpa using hFe) hF't hFt,
      continuous_toFun := F.continuous, continuous_invFun := F'.continuous }
  have := T.compactSpace
  have := T.connectedSpace
  exact ⟨E, hFp, preservesOn_of_param T.isTopologicalManifold T'.isTopologicalManifold
    T.preservesBoundaryOrientation T'.preservesBoundaryOrientation E hFp, hFt, hFe⟩

end FiniteTypeFoundations.BottomTopTangle

end
