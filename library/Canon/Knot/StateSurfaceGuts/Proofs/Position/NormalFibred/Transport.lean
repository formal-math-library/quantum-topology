/-
Fibred submanifolds under homeomorphisms of the pair, and their frontier as a family of bands.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Position.Basic
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.Manifold3.SeifertFibred.Basic
import Canon.Lemmas.TopManifold.Closed
import Canon.Manifold3.CharacteristicSubmanifold
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Fibred submanifolds under homeomorphisms of the pair

A homeomorphism keeping `P` carries fibred submanifolds to fibred submanifolds.  The annuli of
the frontier of one, with product discs inside it, form a family of bands.  An injective annulus
lies in no simply connected set.

## Main results

* `SkeinStructure.Guts.isFibredSubmanifold_image`.
* `SkeinStructure.Guts.exists_isBandFamily_frontier`.
* `SkeinStructure.Guts.not_range_subset_of_simplyConnected`.
-/

open Set Topology Manifold3
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X] {P C : Set X} {X' : Type*} [TopologicalSpace X']
  {P' : Set X'}

/-- A homeomorphism of pairs carries interval bundle pieces to interval bundle pieces. -/
theorem isIntervalBundlePiece_image (e : X ≃ₜ X') (hP : e '' P = P') {W : Set X}
    (hW : IsIntervalBundlePiece P W) : IsIntervalBundlePiece P' (e '' W) := by
  obtain ⟨τ, h, hτ, hfix, hh, hcl, h1, hrel, hrange⟩ := hW
  have hset : e '' (W ∩ P) = e '' W ∩ P' := by rw [image_inter e.injective, hP]
  let f : ↥(W ∩ P) ≃ₜ ↥(e '' W ∩ P') := (e.image (W ∩ P)).trans (Homeomorph.setCongr hset)
  have hf : ∀ x, (f x : X') = e x := fun x => rfl
  refine ⟨fun x => f (τ (f.symm x)), fun p => e (h (f.symm p.1, p.2)), by fun_prop,
    fun x hx => hfix (f.symm x) (by simpa using congrArg f.symm hx), by fun_prop,
    e.isClosedMap.comp (hcl.comp (f.symm.prodCongr (Homeomorph.refl I)).isClosedMap),
    fun x => ?_, fun x y s t => ?_, ?_⟩
  · show e (h (f.symm x, 1)) = x
    rw [h1, ← hf, f.apply_symm_apply]
  · show e (h (f.symm x, s)) = e (h (f.symm y, t)) ↔ s = t ∧ (x = y ∨ (s = 0 ∧ y = f (τ (f.symm x))))
    rw [e.injective.eq_iff, hrel, f.symm.injective.eq_iff]
    refine and_congr_right fun _ => or_congr_right (and_congr_right fun _ => ?_)
    exact ⟨fun q => by rw [← q, f.apply_symm_apply], fun q => by rw [q, f.symm_apply_apply]⟩
  · refine Eq.trans ?_ ((range_comp e h).trans (congrArg (e '' ·) hrange))
    exact (f.symm.prodCongr (Homeomorph.refl I)).surjective.range_comp (e ∘ h)

/-- A homeomorphism of pairs carries Seifert pieces to Seifert pieces. -/
theorem isSeifertPiece_image (e : X ≃ₜ X') (hP : e '' P = P') {W : Set X}
    (hW : IsSeifertPiece P W) : IsSeifertPiece P' (e '' W) := by
  obtain ⟨S, hS⟩ := hW
  let f : ↥W ≃ₜ ↥(e '' W) := e.image W
  refine ⟨S.map f, fun x y hxy => ?_⟩
  obtain ⟨x, rfl⟩ := f.surjective x
  obtain ⟨y, rfl⟩ := f.surjective y
  have hxy' : S.fibres.r x y := by
    have : S.fibres.r (f.symm (f x)) (f.symm (f y)) := hxy
    rwa [f.symm_apply_apply, f.symm_apply_apply] at this
  have hmem : ∀ (T : Set X), ∀ z : ↥W, ((f z : X') ∈ e '' T ↔ (z : X) ∈ T) := fun T z =>
    e.injective.mem_set_image
  obtain ⟨h1, h2, h3⟩ := hS x y hxy'
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [← hP, hmem] at h ⊢
    exact h1 h
  · rw [← e.image_frontier, hmem] at h ⊢
    exact h2 h
  · rw [← TopManifold.image_boundary e, hmem] at h ⊢
    exact h3 h

/-- **A homeomorphism of pairs carries fibred submanifolds to fibred submanifolds.** -/
theorem isFibredSubmanifold_image (e : X ≃ₜ X') (hP : e '' P = P')
    (hC : IsFibredSubmanifold P C) : IsFibredSubmanifold P' (e '' C) := by
  classical
  obtain ⟨hcl, hreg, hpiece, 𝒜, h𝒜, hdis, hfr⟩ := hC
  refine ⟨e.isClosed_image.2 hcl, ?_, ?_, 𝒜.image fun A => e '' A, ?_, ?_, ?_⟩
  · rw [← e.image_interior, ← e.image_closure, hreg]
  · rintro _ ⟨x, hx, rfl⟩
    rw [← e.image_connectedComponentIn hx]
    exact (hpiece x hx).imp (isIntervalBundlePiece_image e hP) (isSeifertPiece_image e hP)
  · simp only [Finset.mem_image, forall_exists_index, and_imp]
    rintro _ A hA rfl
    exact isEssentialAnnulus_image e hP (h𝒜 A hA)
  · simp only [Finset.coe_image]
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hAB
    exact disjoint_image_of_injective e.injective (hdis hA hB fun h => hAB (h ▸ rfl))
  · rw [← e.image_frontier, hfr]
    simp [image_iUnion]

/-- An essential annulus meets the boundary in `P` only. -/
theorem inter_boundary_subset_of_isEssentialAnnulus {A : Set X} (hA : IsEssentialAnnulus P A) :
    A ∩ TopManifold.boundary 3 X ⊆ P := by
  obtain ⟨c, hc, rfl, hends, -, -⟩ := hA
  rintro _ ⟨⟨⟨z, s⟩, rfl⟩, hb⟩
  rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding hc,
    TopManifold.mem_boundary_prod_iff (k := 2) (m := 1)
      ((TopManifold.isTopologicalManifold_circle.prod_one
        TopManifold.isTopologicalManifold_unitInterval).exists_halfSpace_chart (z, s))
      ⟨((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
        (Homeomorph.funUnique (Fin 1) ℝ)).symm.toOpenPartialHomeomorph, mem_univ _⟩] at hb
  rw [TopManifold.isClosedManifold_circle.boundary_prod_unitInterval] at hb
  rcases hb with rfl | rfl
  exacts [(hends z).1.1, (hends z).2.1]

/-- An essential annulus of a pair with `P` in the boundary is parametrised with exactly its two
circles in `P`. -/
theorem exists_param_of_isEssentialAnnulus [T2Space X] (hP : P ⊆ TopManifold.boundary 3 X)
    {A : Set X} (hA : IsEssentialAnnulus P A) :
    ∃ a : C(Circle × I, X), IsEmbedding a ∧ range a = A ∧ ∀ p, a p ∈ P ↔ p.2 = 0 ∨ p.2 = 1 := by
  obtain ⟨c, hc, rfl, hends, -, -⟩ := hA
  have hc0 : Continuous fun p : Circle × I => c (p, 0) := hc.continuous.comp (by fun_prop)
  refine ⟨⟨_, hc0⟩, (hc0.isClosedEmbedding fun p q h => ?_).isEmbedding, rfl,
    fun ⟨z, s⟩ => ⟨fun h => ?_, ?_⟩⟩
  · exact congrArg Prod.fst (hc.injective h)
  · have hb := hP h
    rw [show (⟨_, hc0⟩ : C(Circle × I, X)) (z, s) = c ((z, s), 0) from rfl,
      TopManifold.mem_boundary_iff_of_isOpenEmbedding hc,
      TopManifold.mem_boundary_prod_iff (k := 2) (m := 1)
        ((TopManifold.isTopologicalManifold_circle.prod_one
          TopManifold.isTopologicalManifold_unitInterval).exists_halfSpace_chart (z, s))
        ⟨((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
          (Homeomorph.funUnique (Fin 1) ℝ)).symm.toOpenPartialHomeomorph, mem_univ _⟩,
      TopManifold.isClosedManifold_circle.boundary_prod_unitInterval] at hb
    exact hb
  · rintro (rfl | rfl)
    exacts [(hends z).1.1, (hends z).2.1]

/-- **The frontier of a fibred submanifold and product discs inside it form a family of bands.** -/
theorem exists_isBandFamily_frontier [T2Space X] (hP : P ⊆ TopManifold.boundary 3 X)
    (hC : IsFibredSubmanifold P C) {l : ℕ} {q : Fin l → C(I × I, X)}
    (hq : IsBandFamily P (fun i : Fin 0 => i.elim0) q) (hqC : ∀ j, range (q j) ⊆ interior C) :
    ∃ (k : ℕ) (a : Fin k → C(Circle × I, X)), IsBandFamily P a q ∧
      (⋃ i, range (a i)) = frontier C := by
  classical
  obtain ⟨-, -, -, 𝒜, h𝒜, hdis, hfr⟩ := hC
  choose a hemb hrange hends using fun A : 𝒜 => exists_param_of_isEssentialAnnulus hP (h𝒜 A A.2)
  let v := 𝒜.equivFin
  have hU : (⋃ i, range (a (v.symm i))) = frontier C := by
    rw [hfr]
    ext x
    simp only [mem_iUnion, hrange]
    exact ⟨fun ⟨i, hx⟩ => ⟨_, (v.symm i).2, hx⟩,
      fun ⟨A, hA, hx⟩ => ⟨v ⟨A, hA⟩, by simpa using hx⟩⟩
  refine ⟨𝒜.card, fun i => a (v.symm i), ⟨fun i => ⟨hemb _, ?_, hends _⟩, hq.square, hq.corner, ?_⟩, hU⟩
  · rw [hrange]
    exact h𝒜 _ (v.symm i).2
  · have hout : ∀ i j, Disjoint (range (a (v.symm i))) (range (q j)) := fun i j =>
      disjoint_left.2 fun x hx hx' => (hU.subset (mem_iUnion.2 ⟨i, hx⟩)).2 (hqC j hx')
    rintro (i | j) (i' | j') hne
    · simp only [Sum.elim_inl, hrange]
      exact hdis (v.symm i).2 (v.symm i').2 fun h =>
        hne (congrArg Sum.inl (v.symm.injective (Subtype.ext h)))
    · exact hout i j'
    · exact (hout i' j).symm
    · exact hq.disjoint (i := Sum.inr j) (j := Sum.inr j') fun h => hne (by simpa using h)

/-- **An injective annulus lies in no simply connected set.** -/
theorem not_range_subset_of_simplyConnected {a : C(Circle × I, X)} (ha : IsEmbedding a)
    (hinj : IsPi1Injective (range a)) {B : Set X} [SimplyConnectedSpace ↥B] :
    ¬ range a ⊆ B := by
  intro hsub
  let e := ha.toHomeomorph
  let ℓ : Path (Circle.exp 0, (0 : I)) (Circle.exp 0, (0 : I)) :=
    (Circle.loop 0 1).prod (Path.refl 0)
  let g := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (ℓ.map e.continuous))
  let incl : C(↥(range a), X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hg : g = 1 := by
    refine hinj (e (Circle.exp 0, 0)) ((?_ : _ = (1 : FundamentalGroup X _)).trans
      (map_one (FundamentalGroup.map incl _)).symm)
    let δ : Path (⟨a (Circle.exp 0, 0), hsub (mem_range_self _)⟩ : B)
        ⟨a (Circle.exp 0, 0), hsub (mem_range_self _)⟩ :=
      ⟨⟨fun t => ⟨a (ℓ t), hsub (mem_range_self _)⟩, by fun_prop⟩,
        Subtype.ext (by simp), Subtype.ext (by simp)⟩
    have h := (SimplyConnectedSpace.paths_homotopic δ (Path.refl _)).map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
    refine congrArg FundamentalGroup.fromPath ?_
    exact Path.Homotopic.Quotient.eq.2 h
  let r : C(↥(range a), Circle) :=
    ⟨fun x => (e.symm x).1, continuous_fst.comp e.symm.continuous⟩
  have hr : r (e (Circle.exp 0, 0)) = Circle.exp 0 := by simp [r]
  have hmap : FundamentalGroup.mapOfEq r hr g =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 1)) := by
    rw [FundamentalGroup.mapOfEq_apply]
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
    simp [r, ℓ]
  rw [hg, map_one] at hmap
  have h1 := congrArg (Circle.fundamentalGroupEquiv (Circle.exp 0)) hmap
  rw [map_one, Circle.fundamentalGroupEquiv_loop] at h1
  exact one_ne_zero (Multiplicative.ofAdd.injective (h1.symm.trans ofAdd_zero.symm))

end SkeinStructure.Guts

end
