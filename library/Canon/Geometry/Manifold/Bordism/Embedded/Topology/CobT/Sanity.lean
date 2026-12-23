import Canon.Geometry.Manifold.Bordism.Embedded.Topology.CobT
import Canon.Geometry.Manifold.Bordism.Embedded.Topology.Sanity
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Complex.Circle

universe u

open CategoryTheory Set Bundle Manifold ClosedOrientedManifold MonoidalCategory
open scoped Manifold ContDiff

namespace Manifold.EmbeddedTopologySanity

section CobT

variable {n : ℕ} {C : OrientedBordismCategory.{u} n} {W : Type u} [NormedAddCommGroup W]
  [NormedSpace ℝ W] {hW : ¬ FiniteDimensional ℝ W}

/-- `B(Y, Y)` is nonempty: it contains the image of a unit of `Cob^t(n)`. Fails if the hom-spaces
are not (homotopy equivalent to) `B(Y₀, Y₁)`.
Catalogue: qt-con-cob-t-n-regarded-informally-as-an-1-category. -/
theorem nonempty_bordismClassifyingSpace_self (T : TopologicalBordismCategory C W hW)
    (Y : ClosedOrientedManifold.{u} n) :
    Nonempty (BordismClassifyingSpace W (T.embed Y) (T.embed Y) hW) :=
  letI := T.enriched
  ⟨T.homEquiv Y Y ((eId TopCat.{u + 1} Y).hom (PUnit.unit : (𝟙_ TopCat.{u + 1} : TopCat)))⟩

/-- `toClass ∘ homEquiv` is constant on path components of `Hom(Y₀, Y₁)`. Fails if `homEquiv`
is not continuous.
Catalogue: qt-con-cob-t-n-regarded-informally-as-an-1-category. -/
theorem toClass_homEquiv_eq_of_joined (T : TopologicalBordismCategory C W hW)
    (Y₀ Y₁ : ClosedOrientedManifold.{u} n) : letI := T.enriched;
    ∀ {f g : (Y₀ ⟶[TopCat.{u + 1}] Y₁ : TopCat.{u + 1})}, Joined f g →
      (T.homEquiv Y₀ Y₁ f).toClass hW = (T.homEquiv Y₀ Y₁ g).toClass hW :=
  fun h => toClass_eq_of_joined hW (h.map (T.homEquiv _ _).toFun.continuous)

/-- A composite in `Cob^t(n)` has the bordism class of the gluing of its factors. Fails if
composition is not homotopic to gluing.
Catalogue: qt-con-cob-t-n-regarded-informally-as-an-1-category. -/
theorem toClass_comp_eq_toClass_glue (T : TopologicalBordismCategory C W hW)
    (Y₀ Y₁ Y₂ : ClosedOrientedManifold.{u} n) : letI := T.enriched;
    ∀ q : ((Y₀ ⟶[TopCat.{u + 1}] Y₁) ⊗ (Y₁ ⟶[TopCat.{u + 1}] Y₂) : TopCat.{u + 1}),
      (T.homEquiv Y₀ Y₂ ((eComp TopCat.{u + 1} Y₀ Y₁ Y₂).hom q)).toClass hW =
        (T.glue Y₀ Y₁ Y₂ (T.homEquiv Y₀ Y₁ (TopCat.Hom.hom (CartesianMonoidalCategory.fst
            (Y₀ ⟶[TopCat.{u + 1}] Y₁) (Y₁ ⟶[TopCat.{u + 1}] Y₂)) q),
          T.homEquiv Y₁ Y₂ (TopCat.Hom.hom (CartesianMonoidalCategory.snd
            (Y₀ ⟶[TopCat.{u + 1}] Y₁) (Y₁ ⟶[TopCat.{u + 1}] Y₂)) q))).toClass hW := by
  intro q
  obtain ⟨H⟩ := T.homotopic_comp Y₀ Y₁ Y₂
  exact toClass_eq_of_joined hW
    ⟨⟨⟨fun t => H (t, q), H.continuous.comp (continuous_id.prodMk continuous_const)⟩,
      H.apply_zero q, H.apply_one q⟩⟩

/-- The identity class `C.id Y` is the class of the embedded cylinder `Y × [0, 1]`. Fails if the
units of `Cob^t(n)` are unconstrained on `π₀`.
Catalogue: qt-con-cob-t-n-regarded-informally-as-an-1-category. -/
theorem exists_isCylinder_toClass_eq_id (T : TopologicalBordismCategory C W hW)
    (Y : ClosedOrientedManifold.{u} n) :
    ∃ a : EmbeddedCobordism W (T.embed Y) (T.embed Y), a.IsCylinder ∧ a.1.toClass = C.id Y := by
  let _ := T.enriched
  obtain ⟨a, ha, hj⟩ := T.unit_joined_cylinder Y PUnit.unit
  exact ⟨a, ha, (toClass_eq_of_joined hW hj).symm.trans (T.toClass_id Y _)⟩

end CobT

section Flat

variable {n : ℕ} {C : OrientedBordismCategory.{u} n} {S : Type u} [TopologicalSpace S]

/-- Degenerate case, the constant path: `C.id Y_s` is realised by a bordism homeomorphic to the
cylinder `[0, 1] × Y_s`. Fails if transport is not tied to the total space.
Catalogue: qt-con-flat-vector-bundle-attached-to-a-family-of-closed-manifolds. -/
theorem exists_cylinder_transport_refl (Y : ClosedManifoldFamily C S) (s : S) :
    ∃ B : Cobordism (Y.fiber s) (Y.fiber s), B.toClass = C.id (Y.fiber s) ∧
      Nonempty (B.W ≃ₜ unitInterval × Y.fiber s) := by
  obtain ⟨B, h, hB, -, -⟩ := Y.exists_pullback (Path.refl s)
  let e : {q : unitInterval × Y.total // Y.proj q.2 = (Path.refl s) q.1} ≃ₜ
      unitInterval × (Y.proj ⁻¹' {s}) :=
    { toFun := fun q => (q.1.1, ⟨q.1.2, q.2⟩)
      invFun := fun r => ⟨(r.1, r.2.1), r.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
      continuous_invFun :=
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _ }
  exact ⟨B, hB.trans (Y.transport_refl s),
    ⟨h.trans (e.trans ((Homeomorph.refl _).prodCongr (Y.fiberHomeomorph s).symm))⟩⟩

variable {D : DisjointUnionMonoidal C} {K : Type} [Field K] (Y : ClosedManifoldFamily C S)
  (F : TQFT K D)

/-- Parallel transport of `F(Y/S)` along `γ` is `F` of a bordism homeomorphic to the pullback
`γ⁻¹Y`. Fails for the trivial bundle with fibre `F(∅)` and for unconstrained transport.
Catalogue: qt-con-flat-vector-bundle-attached-to-a-family-of-closed-manifolds. -/
theorem exists_flatBundle_map_eq {s₀ s₁ : S} (γ : Path s₀ s₁) :
    ∃ B : Cobordism (Y.fiber s₀) (Y.fiber s₁),
      Nonempty (B.W ≃ₜ {q : unitInterval × Y.total // Y.proj q.2 = γ q.1}) ∧
      (Y.flatBundle F).map (X := FundamentalGroupoid.mk s₀) (Y := FundamentalGroupoid.mk s₁) ⟦γ⟧ =
        F.toFunctor.map B.toClass := by
  obtain ⟨B, h, hB, -, -⟩ := Y.exists_pullback γ
  exact ⟨B, ⟨h⟩, by rw [hB]; rfl⟩

/-- A family with trivial transport around loops at `s` has trivial holonomy at `s`. Fails if
`map` is not `F` of the transport.
Catalogue: qt-con-flat-vector-bundle-attached-to-a-family-of-closed-manifolds. -/
theorem flatBundle_map_eq_id (s : S) (h : ∀ γ : Path s s, Y.transport γ = C.id (Y.fiber s))
    (f : FundamentalGroupoid.mk s ⟶ FundamentalGroupoid.mk s) :
    (Y.flatBundle F).map f = 𝟙 _ := by
  induction f using Quotient.inductionOn with
  | h γ =>
    change F.toFunctor.map (Y.transport γ) = _
    rw [h]
    exact F.toFunctor.map_id (Y.fiber s)

/-- `F(Y/S)` is a local system: every parallel transport is an isomorphism. Fails if the domain
is the path category rather than the fundamental groupoid.
Catalogue: qt-con-flat-vector-bundle-attached-to-a-family-of-closed-manifolds. -/
theorem isIso_flatBundle_map {s₀ s₁ : FundamentalGroupoid S} (f : s₀ ⟶ s₁) :
    IsIso ((Y.flatBundle F).map f) :=
  inferInstance

end Flat

end Manifold.EmbeddedTopologySanity

