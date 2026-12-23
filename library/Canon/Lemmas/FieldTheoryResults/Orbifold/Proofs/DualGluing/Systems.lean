/-
The coloured systems of glued triangulated bordisms.
-/
import Canon.Bordism.Extended
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.PasteCover
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.GraphMapPaste
import Canon.DefectTQFT.RT.Theory
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGluing.Triangulation
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.BordismSystem

/-!
# The systems of tetrahedra under gluing

The system of tetrahedra of a glued triangulated bordism is pasted from those of the pieces, and
with exponents that restrict to those of the pieces its map in a theory is the composite of their
maps.

## Main definitions

* `FieldTheoryResults.Orbifold.orbifoldData D t n`: the colours, with exponents `n` at the tetrahedra.

## Main results

* `FieldTheoryResults.Orbifold.IsGluedTriangulation.exists_canPaste`: the pasting.
* `FieldTheoryResults.Orbifold.IsGluedTriangulation.graphMap_eq_comp`: the composite.
-/

open Set Function CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
open DGGPR DefectTQFT DefectTQFT.TetraSystem BordismB.IsGluing

noncomputable section

universe w v u

namespace FieldTheoryResults.Orbifold

section Data

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  (D : SpecialOrbifoldDatum k θ) {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y}
  {τ : OrderedTriangulation X} {τ' : OrderedTriangulation Y} (t : BordismTriangulation W τ τ')

/-- The colours of the datum on the system of a triangulated bordism, with the exponents `n` at
the edges of its tetrahedra. -/
def orbifoldData (n : t.toTriangulation.Simplex 3 → Fin 4 → Fin 4 → ℕ) :
    (orbifoldSystem t).DualData C :=
  datumData D (orbifoldSystem t) fun a => reversedExponent (n (orbifoldTet t a))

/-- The coupons are those of the dual graph. -/
theorem orbifoldData_coupon (n : t.toTriangulation.Simplex 3 → Fin 4 → Fin 4 → ℕ)
    (a : Fin (orbifoldSystem t).card) :
    Arrow.mk ((orbifoldData D t n).coupon a) =
      Arrow.mk (couponLabel D (t.sign (orbifoldTet t a)) (n (orbifoldTet t a))) :=
  congrArg Arrow.mk (datumCoupon_reversedExponent D _ _)

end Data

section Paste

variable {X Y Z : BordismB.ClosedOrientedManifold 2} {W₁ : BordismB X Y} {W₂ : BordismB Y Z}
  {W : BordismB X Z} {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
  {τ₃ : OrderedTriangulation Z} {j₁ : W₁.carrier → W.carrier} {j₂ : W₂.carrier → W.carrier}
  {t₁ : BordismTriangulation W₁ τ₁ τ₂} {t₂ : BordismTriangulation W₂ τ₂ τ₃}
  {t : BordismTriangulation W τ₁ τ₃}
  {g₁ : Fin t₁.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  {g₂ : Fin t₂.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}

namespace IsGluedTriangulation

variable (h : IsGluedTriangulation j₁ j₂ t₁ t₂ t g₁ g₂)
include h

/-- No tetrahedron of the glued triangulation is in both pieces. -/
theorem left_ne_right (s : t₁.toTriangulation.Simplex 3) (s' : t₂.toTriangulation.Simplex 3) :
    h.left s ≠ h.right s' := fun e => by
  obtain ⟨q, hq, -⟩ := h.image_eq_image_iff.1 (congrArg Subtype.val e)
  have hmem := h.isFull_left.outVertex_reflect q (hq ▸ s.2.1)
  have hc : q.card = 4 :=
    ((Finset.card_image_of_injective q t₁.strictMono_outVertex.injective).symm.trans
      ((congrArg Finset.card hq).trans s.2.2))
  have := τ₂.isOfClass.card_le (fun _ => BoundarylessManifold.isInteriorPoint) hmem
  rw [finrank_euclideanSpace_fin] at this
  omega

/-- The tetrahedra of the pieces are those of the glued triangulation. -/
def tetEquiv : Fin (orbifoldSystem t₁).card ⊕ Fin (orbifoldSystem t₂).card ≃
    Fin (orbifoldSystem t).card :=
  (Equiv.ofBijective (Sum.elim (fun a => h.left (orbifoldTet t₁ a))
      (fun a => h.right (orbifoldTet t₂ a)))
    ⟨by
      rintro (a | a) (b | b) e
      · exact congrArg Sum.inl ((orbifoldTet t₁).injective (Subtype.ext
          (Finset.image_injective h.isAmalgam.strictMono₀.injective (congrArg Subtype.val e :))))
      · exact absurd e (h.left_ne_right _ _)
      · exact absurd e.symm (h.left_ne_right _ _)
      · exact congrArg Sum.inr ((orbifoldTet t₂).injective (Subtype.ext
          (Finset.image_injective h.isAmalgam.strictMono₁.injective (congrArg Subtype.val e :)))),
    fun s => by
      rcases h.simplexCases s with ⟨s₁, e⟩ | ⟨s₂, e⟩
      · exact ⟨.inl ((orbifoldTet t₁).symm s₁), Subtype.ext ((congrArg (fun s => s.1.image g₁)
          ((orbifoldTet t₁).apply_symm_apply s₁)).trans e)⟩
      · exact ⟨.inr ((orbifoldTet t₂).symm s₂), Subtype.ext ((congrArg (fun s => s.1.image g₂)
          ((orbifoldTet t₂).apply_symm_apply s₂)).trans e)⟩⟩).trans (orbifoldTet t).symm

/-- A tetrahedron of the first piece in the glued system. -/
theorem orbifoldTet_tetEquiv_inl (a : Fin (orbifoldSystem t₁).card) :
    orbifoldTet t (h.tetEquiv (.inl a)) = h.left (orbifoldTet t₁ a) :=
  (orbifoldTet t).apply_symm_apply _

/-- A tetrahedron of the second piece in the glued system. -/
theorem orbifoldTet_tetEquiv_inr (a : Fin (orbifoldSystem t₂).card) :
    orbifoldTet t (h.tetEquiv (.inr a)) = h.right (orbifoldTet t₂ a) :=
  (orbifoldTet t).apply_symm_apply _

/-- **The system of the glued triangulation is pasted from those of the pieces.** -/
theorem exists_canPaste (hg : BordismB.IsGluing W₁ W₂ W j₁ j₂) :
    ∃ hP : CanPaste (orbifoldSystem t₁) (orbifoldSystem t₂) ⟨j₁, hg.continuous_left⟩
        ⟨j₂, hg.continuous_right⟩ ((𝓡∂ (2 + 1)).boundary W.carrier),
      IsReindex hP.paste (orbifoldSystem t) (finSumFinEquiv.symm.trans h.tetEquiv) := by
  refine exists_canPaste_isReindex (T₁ := orbifoldSystem t₁) (T₂ := orbifoldSystem t₂)
    (T := orbifoldSystem t) (j₁ := ⟨j₁, hg.continuous_left⟩) (j₂ := ⟨j₂, hg.continuous_right⟩)
    (isClosed_boundary_bordism W) hg.injective_left hg.injective_right
    (fun x y e => ?_) (fun x hx => ((hg.left_mem_boundary_iff x).1 hx).1)
    (fun x hx => ((hg.right_mem_boundary_iff x).1 hx).1) h.tetEquiv
    (fun a => ContinuousMap.ext fun y => ?_) (fun a => ContinuousMap.ext fun y => ?_)
    (fun a => ?_) (fun a => ?_)
  · obtain ⟨z, rfl, rfl⟩ := (hg.eq_iff x y).1 e
    refine ⟨(Set.ext_iff.1 W₁.boundary_eq _).2 (Or.inr ((mem_outSeam_iff W₁ _).2 ⟨z, rfl⟩)),
      (Set.ext_iff.1 W₂.boundary_eq _).2 (Or.inl ((mem_inSeam_iff W₂ _).2 ⟨z, rfl⟩)),
      fun hb => ((hg.left_mem_boundary_iff _).1 hb).2 ((mem_outSeam_iff W₁ _).2 ⟨z, rfl⟩)⟩
  · rw [orbifoldSystem_cell, h.orbifoldTet_tetEquiv_inl]
    exact (TriangulationB.toSingular_eq_comp h.isAmalgam.strictMono₀ h.isAmalgam.apply₀
      (orbifoldTet t₁ a) (h.left (orbifoldTet t₁ a)) rfl _).trans
      (congrArg j₁ (orbifoldSystem_cell t₁ a y).symm)
  · rw [orbifoldSystem_cell, h.orbifoldTet_tetEquiv_inr]
    exact (TriangulationB.toSingular_eq_comp h.isAmalgam.strictMono₁ h.isAmalgam.apply₁
      (orbifoldTet t₂ a) (h.right (orbifoldTet t₂ a)) rfl _).trans
      (congrArg j₂ (orbifoldSystem_cell t₂ a y).symm)
  · rw [orbifoldSystem_positive, orbifoldSystem_positive, h.orbifoldTet_tetEquiv_inl,
      h.sign_left (orbifoldTet t₁ a) (h.left (orbifoldTet t₁ a)) rfl]
  · rw [orbifoldSystem_positive, orbifoldSystem_positive, h.orbifoldTet_tetEquiv_inr,
      h.sign_right (orbifoldTet t₂ a) (h.right (orbifoldTet t₂ a)) rfl]

end IsGluedTriangulation

end Paste

section Maps

variable {C : Type u} [Category.{w} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {r : k} {D : SpecialOrbifoldDatum k θ} {Z : RTTheory k θ r}
  {S₁ S₂ S₃ : BordismB.ExtendedSurface} {W₁ : BordismB.ExtendedBordismB S₁ S₂}
  {W₂ : BordismB.ExtendedBordismB S₂ S₃}
  {W : BordismB.ExtendedBordismB S₁ S₃} {τ₁ : OrderedTriangulation S₁.surface}
  {τ₂ : OrderedTriangulation S₂.surface} {τ₃ : OrderedTriangulation S₃.surface}
  {j₁ : W₁.toBordismB.carrier → W.toBordismB.carrier}
  {j₂ : W₂.toBordismB.carrier → W.toBordismB.carrier}
  {t₁ : BordismTriangulation W₁.toBordismB τ₁ τ₂} {t₂ : BordismTriangulation W₂.toBordismB τ₂ τ₃}
  {t : BordismTriangulation W.toBordismB τ₁ τ₃}
  {g₁ : Fin t₁.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  {g₂ : Fin t₂.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}

/-- **The map of a glued system is the composite of the maps of the pieces.** -/
theorem IsGluedTriangulation.graphMap_eq_comp (h : IsGluedTriangulation j₁ j₂ t₁ t₂ t g₁ g₂)
    (hG : BordismB.ExtendedBordismB.IsGluing W₁ W₂ W j₁ j₂)
    {n₁ : t₁.toTriangulation.Simplex 3 → Fin 4 → Fin 4 → ℕ}
    {n₂ : t₂.toTriangulation.Simplex 3 → Fin 4 → Fin 4 → ℕ}
    {n : t.toTriangulation.Simplex 3 → Fin 4 → Fin 4 → ℕ}
    (hn₁ : ∀ s, n (h.left s) = n₁ s) (hn₂ : ∀ s, n (h.right s) = n₂ s)
    {f₁ : Z.obj (halfDualSurface D S₁ τ₁) ⟶ Z.obj (halfDualSurface D S₂ τ₂)}
    {f₂ : Z.obj (halfDualSurface D S₂ τ₂) ⟶ Z.obj (halfDualSurface D S₃ τ₃)}
    {f : Z.obj (halfDualSurface D S₁ τ₁) ⟶ Z.obj (halfDualSurface D S₃ τ₃)}
    (hf₁ : (orbifoldData D t₁ n₁).IsGraphMap (S := halfDualSurface D S₁ τ₁)
      (S' := halfDualSurface D S₂ τ₂) Z.map W₁.weight f₁)
    (hf₂ : (orbifoldData D t₂ n₂).IsGraphMap (S := halfDualSurface D S₂ τ₂)
      (S' := halfDualSurface D S₃ τ₃) Z.map W₂.weight f₂)
    (hf : (orbifoldData D t n).IsGraphMap (S := halfDualSurface D S₁ τ₁)
      (S' := halfDualSurface D S₃ τ₃) Z.map W.weight f) :
    f = f₁ ≫ f₂ := by
  obtain ⟨hg, β, hβ, hweight⟩ := hG
  obtain ⟨hP, hσ⟩ := h.exists_canPaste hg
  have e₁ := hasSmoothEnds_datumData D t₁ fun a => reversedExponent (n₁ (orbifoldTet t₁ a))
  have e₂ := hasSmoothEnds_datumData D t₂ fun a => reversedExponent (n₂ (orbifoldTet t₂ a))
  have hin : ∀ m, j₁ (W₁.toBordismB.inEnd m) = W.toBordismB.inEnd m := fun m => by
    obtain ⟨ε, hε, he⟩ := hg.exists_inCollar
    exact he (Manifold.halfLineMk 0, m)
      (show (Manifold.halfLineMk 0).1 0 < ε by simpa [Manifold.halfLineMk] using hε)
  have hout : ∀ m, j₂ (W₂.toBordismB.outEnd m) = W.toBordismB.outEnd m := fun m => by
    obtain ⟨ε, hε, he⟩ := hg.exists_outCollar
    exact he (Manifold.halfLineMk 0, m)
      (show (Manifold.halfLineMk 0).1 0 < ε by simpa [Manifold.halfLineMk] using hε)
  have hp : ∀ R : DecoratedSurface C, R.surface.orientation.Preserves R.surface.orientation
      (Diffeomorph.refl (𝓡 2) R.surface.carrier ∞) := fun R => (SurfaceIso.refl R).preserves
  have hm : ∀ R : DecoratedSurface C,
      MarkedPoint.map (Diffeomorph.refl (𝓡 2) R.surface.carrier ∞) '' R.marks = R.marks :=
    fun R => (SurfaceIso.refl R).image_marks
  have hk := fun R : DecoratedSurface C => SurgeryHQFT.keepsLagrangian_refl R
  have key := SurgeryHQFT.map_paste Z.isGraphTQFT.1
    (S₀ := halfDualSurface D S₁ τ₁) (S₁ := halfDualSurface D S₂ τ₂)
    (S₁' := halfDualSurface D S₂ τ₂) (S₂ := halfDualSurface D S₃ τ₃)
    (S := halfDualSurface D S₁ τ₁) (S' := halfDualSurface D S₃ τ₃)
    (V₁ := W₁.toBordismB) (V₂ := W₂.toBordismB) (V := W.toBordismB)
    (d₁ := orbifoldData D t₁ n₁) (d₂ := orbifoldData D t₂ n₂) (d := orbifoldData D t n)
    (isOriented_orbifoldSystem t₁) e₁.1 e₁.marksMatch
    (isOriented_orbifoldSystem t₂) e₂.1 e₂.marksMatch
    (Diffeomorph.refl (𝓡 2) S₂.surface.carrier ∞)
    (hp (halfDualSurface D S₂ τ₂)) (hm (halfDualSurface D S₂ τ₂))
    (Or.inr (hk (halfDualSurface D S₂ τ₂)))
    (Diffeomorph.refl (𝓡 2) S₁.surface.carrier ∞)
    (hp (halfDualSurface D S₁ τ₁)) (hm (halfDualSurface D S₁ τ₁))
    (Or.inr (hk (halfDualSurface D S₁ τ₁)))
    (Diffeomorph.refl (𝓡 2) S₃.surface.carrier ∞)
    (hp (halfDualSurface D S₃ τ₃)) (hm (halfDualSurface D S₃ τ₃))
    (Or.inr (hk (halfDualSurface D S₃ τ₃)))
    hP (fun x y => hg.eq_iff x y) hin hout hσ (fun _ _ _ => rfl)
    (fun c => by
      rcases CanPaste.left_or_right c with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact (DualData.obj_paste_left hP (orbifoldData D t₁ n₁) (orbifoldData D t₂ n₂)
          (fun _ _ _ => rfl) a).symm
      · exact (DualData.obj_paste_right hP (orbifoldData D t₁ n₁) (orbifoldData D t₂ n₂)
          (fun _ _ _ => rfl) b).symm)
    (fun a => by
      induction a using Fin.addCases with
      | left a =>
        refine Eq.trans ?_ (DualData.coupon_paste_left hP _ _ _ a).symm
        refine (orbifoldData_coupon D t n _).trans (Eq.trans ?_ (orbifoldData_coupon D _ _ a).symm)
        refine (congrArg (fun b => Arrow.mk (couponLabel D (t.sign b) (n b)))
          ((congrArg (fun x => orbifoldTet t (h.tetEquiv x))
            (finSumFinEquiv_symm_apply_castAdd a)).trans (h.orbifoldTet_tetEquiv_inl a))).trans ?_
        rw [hn₁, h.sign_left (orbifoldTet t₁ a) (h.left (orbifoldTet t₁ a)) rfl]
      | right a =>
        refine Eq.trans ?_ (DualData.coupon_paste_right hP _ _ _ a).symm
        refine (orbifoldData_coupon D t n _).trans (Eq.trans ?_ (orbifoldData_coupon D _ _ a).symm)
        refine (congrArg (fun b => Arrow.mk (couponLabel D (t.sign b) (n b)))
          ((congrArg (fun x => orbifoldTet t (h.tetEquiv x))
            (finSumFinEquiv_symm_apply_natAdd a)).trans (h.orbifoldTet_tetEquiv_inr a))).trans ?_
        rw [hn₂, h.sign_right (orbifoldTet t₂ a) (h.right (orbifoldTet t₂ a)) rfl])
    (Or.inr ⟨β, hβ, ?_⟩) hf₁ hf₂ hf
  · have i : ∀ R : DecoratedSurface C, (SurgeryHQFT.diffeoTransport Z.isGraphTQFT.1
        (Diffeomorph.refl (𝓡 2) R.surface.carrier ∞) (SurfaceIso.refl R).preserves
        (SurfaceIso.refl R).image_marks (Or.inr (SurgeryHQFT.keepsLagrangian_refl R))).hom =
          𝟙 (Z.obj R) := fun R =>
      congrArg Iso.hom (SurgeryHQFT.diffeoTransport_refl _ (fun _ => rfl) _ _ _)
    erw [i (halfDualSurface D S₁ τ₁), i (halfDualSurface D S₂ τ₂),
      i (halfDualSurface D S₃ τ₃)] at key
    simpa using key
  · refine hweight.trans (congrArg (fun L => W₁.weight + W₂.weight - β.maslovIndexB
      (W₁.toBordismB.pushLagrangian S₁.lagrangian) S₂.lagrangian L) ?_)
    show _ = Submodule.map (AlgebraicTopology.singularCohomologyB.map ℝ ℝ 1
      (ContinuousMap.id S₂.surface.carrier)) _
    rw [AlgebraicTopology.singularCohomologyB.map_id]
    exact (Submodule.map_id _).symm

end Maps

end FieldTheoryResults.Orbifold

end
