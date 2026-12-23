/-
Tubes of the flat charts of a properly embedded plane.
-/
import Canon.Lemmas.SingularHomology.CellComplement
import Canon.Lemmas.TopManifold.FlatChart
import Canon.Lemmas.TopManifold.SubtypeChart
import Mathlib.Analysis.Convex.Contractible

/-!
# Tubes of a flat plane

Let `f` be a closed embedding of the plane in a space `X`, with flat charts at the points of its
image `Z`.  The set `CassonGordon.planeAdjoin f W` is the complement of `Z` with the part of `Z`
over the set `W` of the plane put back.

Near each point the parametrisation extends to an open embedding of a product of a square and a
disc, the *tube*, that meets `Z` in the middle square.  Over open convex sets `W ⊆ R` of a small
square the tube over `R`, and its part in `planeAdjoin f W`, are contractible.
-/

open Set Metric TopManifold Topology CategoryTheory

universe v

namespace CassonGordon

variable {X : Type} {f : ℝ × ℝ → X}

/-- The complement of the plane with the part over `W` put back. -/
def planeAdjoin (f : ℝ × ℝ → X) (W : Set (ℝ × ℝ)) : Set X :=
  (range f)ᶜ ∪ f '' W

theorem planeAdjoin_mono {W W' : Set (ℝ × ℝ)} (h : W ⊆ W') : planeAdjoin f W ⊆ planeAdjoin f W' :=
  union_subset_union_right _ (image_mono h)

theorem planeAdjoin_inter (hf : Function.Injective f) (W W' : Set (ℝ × ℝ)) :
    planeAdjoin f W ∩ planeAdjoin f W' = planeAdjoin f (W ∩ W') := by
  rw [planeAdjoin, planeAdjoin, planeAdjoin, ← union_inter_distrib_left, image_inter hf]

theorem planeAdjoin_union (W W' : Set (ℝ × ℝ)) :
    planeAdjoin f W ∪ planeAdjoin f W' = planeAdjoin f (W ∪ W') := by
  rw [planeAdjoin, planeAdjoin, planeAdjoin, image_union]
  ext x
  simp only [mem_union]
  tauto

variable [TopologicalSpace X]

/-- Putting back an open part of a properly embedded plane gives an open set. -/
theorem isOpen_planeAdjoin (hf : IsClosedEmbedding f) {W : Set (ℝ × ℝ)} (hW : IsOpen W) :
    IsOpen (planeAdjoin f W) := by
  have h : planeAdjoin f W = (f '' Wᶜ)ᶜ := by
    rw [planeAdjoin, hf.injective.compl_image_eq, compl_compl, union_comm]
  rw [h]
  exact (hf.isClosedMap _ hW.isClosed_compl).isOpen_compl

/-- **The tube of a flat chart.**  At a point of a properly embedded plane with a flat chart the
parametrisation extends to a partial homeomorphism on a product with a plane, which carries
exactly the middle to the plane. -/
theorem exists_planeTube (hf : IsClosedEmbedding f) (q : ℝ × ℝ)
    (h : HasFlatChartAt 4 2 (range f) (f q)) :
    ∃ e : OpenPartialHomeomorph ((ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)) X, (q, 0) ∈ e.source ∧
      ∀ p ∈ e.source, (e p ∈ range f ↔ p.2 = 0) ∧ (p.2 = 0 → e p = f p.1) := by
  classical
  obtain ⟨Φ, hqΦ, hΦ⟩ := h
  obtain ⟨E, hE⟩ : ∃ E : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ≃ₜ
      EuclideanSpace ℝ (Fin 4), ∀ a b, E (a, b) ∈ coordPlane 4 2 ↔ b = 0 :=
    ⟨euclideanAppend 2 2, euclideanAppend_mem_coordPlane⟩
  have hmem : ∀ x ∈ Φ.source, x ∈ range f ↔ Φ x ∈ coordPlane 4 2 := fun x hx =>
    mem_iff_of_image_source_inter_eq Φ hΦ hx
  have hκ : ∀ z, f z ∈ Φ.source → E ((E.symm (Φ (f z))).1, 0) = Φ (f z) := by
    intro z hz
    have h2 : (E.symm (Φ (f z))).2 = 0 := (hE _ _).1 (by
      rw [Prod.mk.eta, E.apply_symm_apply]
      exact (hmem _ hz).1 ⟨z, rfl⟩)
    rw [← h2]
    exact E.apply_symm_apply _
  have hplane : ∀ a, E (a, 0) ∈ Φ.target → Φ.symm (E (a, 0)) ∈ range f := fun a ha =>
    (hmem _ (Φ.map_target ha)).2 (by rw [Φ.right_inv ha]; exact (hE _ _).2 rfl)
  let κ : OpenPartialHomeomorph (ℝ × ℝ) (EuclideanSpace ℝ (Fin 2)) :=
    { toFun := fun z => (E.symm (Φ (f z))).1
      invFun := fun a => Function.invFun f (Φ.symm (E (a, 0)))
      source := f ⁻¹' Φ.source
      target := {a | E (a, 0) ∈ Φ.target}
      map_source' := fun z hz => by
        show E ((E.symm (Φ (f z))).1, 0) ∈ Φ.target
        rw [hκ z hz]
        exact Φ.map_source hz
      map_target' := fun a ha => by
        show f (Function.invFun f (Φ.symm (E (a, 0)))) ∈ Φ.source
        rw [Function.invFun_eq (hplane a ha)]
        exact Φ.map_target ha
      left_inv' := fun z hz => by
        show Function.invFun f (Φ.symm (E ((E.symm (Φ (f z))).1, 0))) = z
        rw [hκ z hz, Φ.left_inv hz]
        exact Function.leftInverse_invFun hf.injective z
      right_inv' := fun a ha => by
        show (E.symm (Φ (f (Function.invFun f (Φ.symm (E (a, 0))))))).1 = a
        rw [Function.invFun_eq (hplane a ha), Φ.right_inv ha, E.symm_apply_apply]
      open_source := Φ.open_source.preimage hf.continuous
      open_target := Φ.open_target.preimage
        (E.continuous.comp (continuous_id.prodMk continuous_const))
      continuousOn_toFun := (continuous_fst.comp E.symm.continuous).comp_continuousOn
        (Φ.continuousOn.comp hf.continuous.continuousOn fun _ hz => hz)
      continuousOn_invFun := by
        rw [hf.isInducing.continuousOn_iff]
        exact (Φ.continuousOn_symm.comp (E.continuous.comp
          (continuous_id.prodMk continuous_const)).continuousOn fun _ ha => ha).congr
            fun a ha => Function.invFun_eq (hplane a ha) }
  refine ⟨((κ.prod (OpenPartialHomeomorph.refl _)).transHomeomorph E).trans Φ.symm, ?_, ?_⟩
  · refine ⟨⟨hqΦ, mem_univ _⟩, ?_⟩
    show E ((E.symm (Φ (f q))).1, 0) ∈ Φ.target
    rw [hκ q hqΦ]
    exact Φ.map_source hqΦ
  · rintro ⟨z, v⟩ ⟨⟨hz, -⟩, hv⟩
    refine ⟨?_, fun h0 => ?_⟩
    · show Φ.symm (E ((E.symm (Φ (f z))).1, v)) ∈ range f ↔ v = 0
      have hv' : E ((E.symm (Φ (f z))).1, v) ∈ Φ.target := hv
      rw [hmem _ (Φ.map_target hv'), Φ.right_inv hv', hE]
    · simp only at h0
      subst h0
      show Φ.symm (E ((E.symm (Φ (f z))).1, 0)) = f z
      rw [hκ z hz, Φ.left_inv hz]

/-- The product of two convex sets, less the middle outside a convex `W`, is star-shaped about
a point of the middle over `W`. -/
theorem starConvex_punctured_prod {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] {S W : Set E} {T : Set F} (hS : Convex ℝ S) (hW : Convex ℝ W) (hWS : W ⊆ S)
    {w : E} (hw : w ∈ W) (hT : Convex ℝ T) (h0 : (0 : F) ∈ T) :
    StarConvex ℝ (w, (0 : F)) ((S ×ˢ T) ∩ {p | p.2 ≠ 0 ∨ p.1 ∈ W}) := by
  rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hxy⟩ a b ha hb hab
  refine ⟨⟨hS (hWS hw) hx ha hb hab, hT h0 hy ha hb hab⟩, ?_⟩
  show a • (0 : F) + b • y ≠ 0 ∨ a • w + b • x ∈ W
  rcases eq_or_ne b 0 with hb0 | hb0
  · subst hb0
    rw [add_zero] at hab
    simp [hab, hw]
  · rcases hxy with h | h
    · exact Or.inl (by simpa [hb0] using h)
    · exact Or.inr (hW hw h ha hb hab)

/-- The image of a product in the domain of a tube meets the plane in the image of the middle. -/
theorem image_planeTube_inter_range
    {e : OpenPartialHomeomorph ((ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)) X}
    (he : ∀ p ∈ e.source, (e p ∈ range f ↔ p.2 = 0) ∧ (p.2 = 0 → e p = f p.1))
    {S : Set (ℝ × ℝ)} {T : Set (EuclideanSpace ℝ (Fin 2))} (hsub : S ×ˢ T ⊆ e.source)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ T) : e '' (S ×ˢ T) ∩ range f = f '' S := by
  ext x
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hx⟩
    exact ⟨p.1, hp.1, ((he p (hsub hp)).2 ((he p (hsub hp)).1.1 hx)).symm⟩
  · rintro ⟨z, hz, rfl⟩
    have hp : (z, (0 : EuclideanSpace ℝ (Fin 2))) ∈ S ×ˢ T := ⟨hz, h0⟩
    exact ⟨⟨_, hp, (he _ (hsub hp)).2 rfl⟩, z, rfl⟩

/-- **Small tubes are contractible.**  Around each point of the plane there is a square over whose
open convex subsets `R` there are open contractible tubes `B` meeting the plane in the image of
`R`, such that for open convex `W ⊆ R` the part of `B` in `planeAdjoin f W` is contractible. -/
theorem exists_isAcyclic_planeTube {R : Type v} [CommRing R] (M : ModuleCat.{0} R)
    (hf : IsClosedEmbedding f) (q : ℝ × ℝ) (h : HasFlatChartAt 4 2 (range f) (f q)) :
    ∃ δ > 0, ∀ S : Set (ℝ × ℝ), S ⊆ ball q δ → IsOpen S → Convex ℝ S → S.Nonempty →
      ∃ B : Set X, IsOpen B ∧ B ∩ range f = f '' S ∧ SingularHomology.IsAcyclic M B ∧
        ∀ W ⊆ S, Convex ℝ W → W.Nonempty →
          SingularHomology.IsAcyclic M (B ∩ planeAdjoin f W) := by
  obtain ⟨e, hq, he⟩ := exists_planeTube hf q h
  obtain ⟨r, hr, hre⟩ := Metric.isOpen_iff.1 e.open_source _ hq
  refine ⟨r, hr, fun S hS hSo hSc hSne => ?_⟩
  have hsub : S ×ˢ ball (0 : EuclideanSpace ℝ (Fin 2)) r ⊆ e.source := fun p hp => hre (by
    rw [← ball_prod_same]
    exact ⟨hS hp.1, hp.2⟩)
  refine ⟨e '' (S ×ˢ ball 0 r), e.isOpen_image_of_subset_source (hSo.prod isOpen_ball) hsub,
    image_planeTube_inter_range he hsub (mem_ball_self hr), ?_, fun W hW hWc hWne => ?_⟩
  · have : ContractibleSpace ↥(S ×ˢ ball (0 : EuclideanSpace ℝ (Fin 2)) r) :=
      (hSc.prod (convex_ball _ _)).contractibleSpace (hSne.prod ⟨0, mem_ball_self hr⟩)
    have : ContractibleSpace ↥(e '' (S ×ˢ ball 0 r)) :=
      (e.homeomorphOfImageSubsetSource hsub rfl).symm.contractibleSpace
    exact SingularHomology.isAcyclic_of_contractibleSpace M _
  · set P := (S ×ˢ ball (0 : EuclideanSpace ℝ (Fin 2)) r) ∩ {p | p.2 ≠ 0 ∨ p.1 ∈ W}
    have hP : e '' P = e '' (S ×ˢ ball 0 r) ∩ planeAdjoin f W := by
      ext x
      constructor
      · rintro ⟨p, ⟨hp, hpW⟩, rfl⟩
        refine ⟨⟨p, hp, rfl⟩, ?_⟩
        by_cases h0 : p.2 = 0
        · exact Or.inr ⟨p.1, hpW.resolve_left (not_not.2 h0), ((he p (hsub hp)).2 h0).symm⟩
        · exact Or.inl fun hx => h0 ((he p (hsub hp)).1.1 hx)
      · rintro ⟨⟨p, hp, rfl⟩, hx⟩
        refine ⟨p, ⟨hp, ?_⟩, rfl⟩
        rcases hx with hx | ⟨w, hw, hwp⟩
        · exact Or.inl fun h0 => hx ⟨p.1, ((he p (hsub hp)).2 h0).symm⟩
        · have h0 : p.2 = 0 := (he p (hsub hp)).1.1 ⟨w, hwp⟩
          rw [(he p (hsub hp)).2 h0] at hwp
          exact Or.inr (hf.injective hwp ▸ hw)
    obtain ⟨w, hw⟩ := hWne
    have hstar : StarConvex ℝ (w, (0 : EuclideanSpace ℝ (Fin 2))) P :=
      starConvex_punctured_prod hSc hWc hW hw (convex_ball _ _) (mem_ball_self hr)
    have : ContractibleSpace ↥P :=
      hstar.contractibleSpace ⟨(w, 0), ⟨hW hw, mem_ball_self hr⟩, Or.inr hw⟩
    have hPs : P ⊆ e.source := inter_subset_left.trans hsub
    have : ContractibleSpace ↥(e '' (S ×ˢ ball 0 r) ∩ planeAdjoin f W) :=
      (e.homeomorphOfImageSubsetSource hPs hP).symm.contractibleSpace
    exact SingularHomology.isAcyclic_of_contractibleSpace M _

end CassonGordon
