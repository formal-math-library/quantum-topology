import Canon.DefectTQFT.Orbifold.Proofs.Family.Ends
import Canon.Lemmas.DefectTQFT.Orbifold.Reindex
import Canon.Lemmas.HQFT.StateSum.Marks
import Canon.Lemmas.Triangulation.Amalgam

/-!
# Transport of triangulations with full ends

A triangulation with full ends of a bordism gives one of a diffeomorphic bordism with other
parametrisations of the ends, for triangulations of the new ends which correspond to the old
ones, once its vertices are renumbered so that the new ends are increasing.

## Main definitions

* `DefectTQFT.EndIso T T' φ`: simplices and points correspond along a bijection of vertices.
* `DefectTQFT.FullEndsTriangulation.transport`: the transported triangulation.
-/

open Set Function AbstractSimplicialComplex
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT

/-- A bijection of the vertices of two triangulations under which their simplices correspond and
which covers a map of the spaces. It need not respect the orders. -/
structure EndIso {X' X : Type*} [TopologicalSpace X'] [TopologicalSpace X]
    (T' : TriangulationB X') (T : TriangulationB X) (φ : X' → X) where
  /-- The bijection of the vertices. -/
  e : Fin T'.numVertices ≃ Fin T.numVertices
  mem_iff : ∀ s, s.image e ∈ T.faces ↔ s ∈ T'.faces
  apply : ∀ (y : T'.complex.stdRealization) (y' : T.complex.stdRealization),
    (∀ v, (y' : Fin T.numVertices → ℝ) (e v) = (y : Fin T'.numVertices → ℝ) v) →
      T.toHomeomorph y' = φ (T'.toHomeomorph y)

/-- A triangulation corresponds to itself along the identity. -/
def EndIso.refl {X : Type*} [TopologicalSpace X] (T : TriangulationB X) {φ : X → X}
    (hφ : ∀ x, φ x = x) : EndIso T T φ where
  e := Equiv.refl _
  mem_iff s := by rw [Equiv.coe_refl, Finset.image_id]
  apply y y' h := by
    rw [show y' = y from Subtype.ext (funext h), hφ]

namespace FullEndsTriangulation

variable {m : ℕ} {M N M' N' : BordismB.ClosedOrientedManifold m} {W : BordismB M N}
  {W' : BordismB M' N'} {T₀ : TriangulationB M.carrier} {T₁ : TriangulationB N.carrier}
  {T₀' : TriangulationB M'.carrier} {T₁' : TriangulationB N'.carrier}

/-- A triangulation with full ends, carried along a diffeomorphism and renumbered. -/
def transport (A : FullEndsTriangulation W T₀ T₁)
    (h : W.carrier ≃ₘ⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier)
    {φ₀ : M'.carrier → M.carrier} {φ₁ : N'.carrier → N.carrier}
    (e₀ : EndIso T₀' T₀ φ₀) (e₁ : EndIso T₁' T₁ φ₁)
    (hin : ∀ x, h (W.inEnd (φ₀ x)) = W'.inEnd x) (hout : ∀ x, h (W.outEnd (φ₁ x)) = W'.outEnd x)
    {n : ℕ} (σ : Fin A.T.numVertices ≃ Fin n)
    (hσ₀ : StrictMono fun v => σ (A.ι₀ (e₀.e v))) (hσ₁ : StrictMono fun v => σ (A.ι₁ (e₁.e v))) :
    FullEndsTriangulation W' T₀' T₁' where
  T := (reindex A.T σ).mapHomeomorph h.toHomeomorph
  isOfClass := by
    refine ⟨le_rfl, fun s hs => ?_⟩
    obtain ⟨t, ht, rfl⟩ := exists_of_mem_reindex_faces A.T σ hs
    exact A.isOfClass.exists_extension_image h.isLocalDiffeomorph (by simp) σ.injective
      (fun y y' hy => congrArg h (reindex_apply A.T σ y y' hy)) ht
  ι₀ v := σ (A.ι₀ (e₀.e v))
  ι₁ v := σ (A.ι₁ (e₁.e v))
  strictMono₀ := hσ₀
  strictMono₁ := hσ₁
  mem_iff₀ s := by
    have hs : s.image (fun v => σ (A.ι₀ (e₀.e v))) = ((s.image e₀.e).image A.ι₀).image σ := by
      rw [Finset.image_image, Finset.image_image]
      rfl
    refine (iff_of_eq (congrArg (· ∈ (reindex A.T σ).faces) hs)).trans ?_
    exact ((mem_reindex_faces A.T σ).trans (A.mem_iff₀ _)).trans (e₀.mem_iff s)
  mem_iff₁ s := by
    have hs : s.image (fun v => σ (A.ι₁ (e₁.e v))) = ((s.image e₁.e).image A.ι₁).image σ := by
      rw [Finset.image_image, Finset.image_image]
      rfl
    refine (iff_of_eq (congrArg (· ∈ (reindex A.T σ).faces) hs)).trans ?_
    exact ((mem_reindex_faces A.T σ).trans (A.mem_iff₁ _)).trans (e₁.mem_iff s)
  ne a b hab := A.ne _ _ (σ.injective hab)
  notMem a b hab := A.notMem (e₀.e a) (e₁.e b) ((mem_reindex_faces A.T σ).1 (by
    rw [Finset.image_insert, Finset.image_singleton]
    exact hab))
  apply₀ y y' hy := by
    obtain ⟨z, hz⟩ := HQFT.StateSum.exists_extend_mem_stdRealization e₀.e.injective
      (fun s hs => (e₀.mem_iff s).2 hs) y
    have hzv : ∀ v, (z : _ → ℝ) (e₀.e v) = (y : _ → ℝ) v := fun v =>
      (congrFun hz _).trans (e₀.e.injective.extend_apply _ _ v)
    obtain ⟨w, hw⟩ := HQFT.StateSum.exists_extend_mem_stdRealization A.strictMono₀.injective
      (fun s hs => (A.mem_iff₀ s).2 hs) z
    have hwv : ∀ v, (w : _ → ℝ) (A.ι₀ v) = (z : _ → ℝ) v := fun v =>
      (congrFun hw _).trans (A.strictMono₀.injective.extend_apply _ _ v)
    have hy' : ∀ v, (y' : Fin (reindex A.T σ).numVertices → ℝ) (σ v) = (w : _ → ℝ) v :=
      TriangulationB.apply_eq_of_comp_eq (A := T₀) σ.injective A.strictMono₀.injective z w y' hwv
        fun v => by
          rw [← e₀.e.apply_symm_apply v, hzv]
          exact hy _
    refine (congrArg h (reindex_apply A.T σ w y' hy')).trans ?_
    rw [A.apply₀ z w hwv, e₀.apply y z hzv]
    exact hin _
  apply₁ y y' hy := by
    obtain ⟨z, hz⟩ := HQFT.StateSum.exists_extend_mem_stdRealization e₁.e.injective
      (fun s hs => (e₁.mem_iff s).2 hs) y
    have hzv : ∀ v, (z : _ → ℝ) (e₁.e v) = (y : _ → ℝ) v := fun v =>
      (congrFun hz _).trans (e₁.e.injective.extend_apply _ _ v)
    obtain ⟨w, hw⟩ := HQFT.StateSum.exists_extend_mem_stdRealization A.strictMono₁.injective
      (fun s hs => (A.mem_iff₁ s).2 hs) z
    have hwv : ∀ v, (w : _ → ℝ) (A.ι₁ v) = (z : _ → ℝ) v := fun v =>
      (congrFun hw _).trans (A.strictMono₁.injective.extend_apply _ _ v)
    have hy' : ∀ v, (y' : Fin (reindex A.T σ).numVertices → ℝ) (σ v) = (w : _ → ℝ) v :=
      TriangulationB.apply_eq_of_comp_eq (A := T₁) σ.injective A.strictMono₁.injective z w y' hwv
        fun v => by
          rw [← e₁.e.apply_symm_apply v, hzv]
          exact hy _
    refine (congrArg h (reindex_apply A.T σ w y' hy')).trans ?_
    rw [A.apply₁ z w hwv, e₁.apply y z hzv]
    exact hout _

end FullEndsTriangulation

end DefectTQFT
