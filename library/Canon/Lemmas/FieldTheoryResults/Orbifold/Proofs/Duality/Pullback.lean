/-
Triangulations pulled back along diffeomorphisms of surfaces.
-/
import Canon.DefectTQFT.Orbifold.DualGraph
import Canon.DefectTQFT.Orbifold.Proofs.Family.IsSum
import Canon.Lemmas.Manifold.FundamentalCycleMaps
import Canon.Lemmas.DGGPR.Universal.SurfaceIso

/-!
# Triangulations along diffeomorphisms

An ordered triangulation is pulled back along an orientation preserving diffeomorphism, with the
same numbers of the vertices; the diffeomorphism then identifies the dual surfaces.  For the
coherence diffeomorphisms of disjoint unions the pullback of a union is again a union.

## Main definitions

* `FieldTheoryResults.Orbifold.pullTriangulation`: the pullback.
* `FieldTheoryResults.Orbifold.pullIso`: the isomorphism of the dual surfaces.

## Main results

* `FieldTheoryResults.Orbifold.isSum_pull_sumAssoc`, `isSum_pull_sumComm`, `isSum_pull_emptySum`,
  `isSum_pull_sumEmpty`: pullbacks of unions are unions.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB.ClosedOrientedManifold CategoryTheory MonoidalCategory DGGPR DefectTQFT Set Function

noncomputable section

universe w v u

namespace FieldTheoryResults.Orbifold

section Pull

variable {M N : BordismB.ClosedOrientedManifold 2}

/-- The triangulation `σ` pulled back along `f`: simplices, numbers of vertices and signs are
those of `σ`. -/
def pullTriangulation (f : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) (σ : OrderedTriangulation N) :
    OrderedTriangulation M where
  toTriangulation := σ.toTriangulation.mapHomeomorph f.symm.toHomeomorph
  isOfClass := ⟨le_rfl, fun s hs => by
    have := σ.isOfClass.exists_extension_image
      (T' := σ.toTriangulation.mapHomeomorph f.symm.toHomeomorph) f.symm.isLocalDiffeomorph
      (by simp) Function.injective_id (fun y y' hy =>
        congrArg f.symm (congrArg σ.toTriangulation.toHomeomorph (Subtype.ext (funext hy)))) hs
    simpa using this⟩
  sign := σ.sign
  isFundamentalCycle := by
    have e : (σ.toTriangulation.mapHomeomorph f.symm.toHomeomorph).signedChain σ.sign =
        singularChainPush 2 ⟨f.symm, f.symm.continuous⟩
          (σ.toTriangulation.signedChain σ.sign) := by
      rw [TriangulationB.signedChain, TriangulationB.signedChain, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [singularChainPush_single]
      rfl
    rw [e]
    exact σ.isFundamentalCycle.push_diffeomorph f.symm (hf.of_inverse f.apply_symm_apply
      (f.mdifferentiable (by simp)) (f.symm.mdifferentiable (by simp)))

variable {f : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N.carrier} {hf : M.orientation.Preserves N.orientation f}
  {σ : OrderedTriangulation N}

/-- A point of the pullback is the point of `σ` pulled back. -/
theorem pull_apply (y : (pullTriangulation f hf σ).toTriangulation.complex.stdRealization) :
    f ((pullTriangulation f hf σ).toTriangulation.toHomeomorph y) =
      σ.toTriangulation.toHomeomorph y :=
  f.apply_symm_apply _

end Pull

section Sums

variable {X Y U : BordismB.ClosedOrientedManifold 2}

/-- The pullback of `τ ⊔ (τ' ⊔ ρ)` along the associativity is a union of `τ ⊔ τ'` and `ρ`. -/
theorem isSum_pull_sumAssoc (τ : OrderedTriangulation X) (τ' : OrderedTriangulation Y)
    (ρ : OrderedTriangulation U) :
    ∃ a b, OrderedTriangulation.IsSum (X := X.sum Y) (Y := U)
      (pullTriangulation (sumAssoc X Y U) (preserves_sumAssoc X Y U) (τ.sum (τ'.sum ρ)))
      (τ.sum τ') ρ a b := by
  let E := sumAssocEndIso τ.toTriangulation τ'.toTriangulation ρ.toTriangulation
  refine ⟨fun v => E.e (inlV v), fun v => E.e (inrV v), ?_, ?_, fun y => ?_, fun y => ?_⟩
  · exact fun a b h => strictMono_inlV (T₂ := ρ.toTriangulation) h
  · exact fun a b h => strictMono_inrV (T₁ := τ.toTriangulation.sum τ'.toTriangulation) h
  all_goals
    first
    | obtain ⟨w, hw⟩ := HQFT.StateSum.exists_extend_mem_stdRealization
        (T' := (τ.toTriangulation.sum τ'.toTriangulation).sum ρ.toTriangulation)
        strictMono_inlV.injective (fun s hs => image_inlV_mem.2 hs) y
      have hwv : ∀ v, w.1 (inlV v) = y.1 v := fun v =>
        (congrFun hw _).trans (strictMono_inlV.injective.extend_apply _ _ v)
      have hpt := sum_apply_inlV y w hwv
    | obtain ⟨w, hw⟩ := HQFT.StateSum.exists_extend_mem_stdRealization
        (T' := (τ.toTriangulation.sum τ'.toTriangulation).sum ρ.toTriangulation)
        strictMono_inrV.injective (fun s hs => image_inrV_mem.2 hs) y
      have hwv : ∀ v, w.1 (inrV v) = y.1 v := fun v =>
        (congrFun hw _).trans (strictMono_inrV.injective.extend_apply _ _ v)
      have hpt := sum_apply_inrV y w hwv
  all_goals
    obtain ⟨z, hz⟩ := HQFT.StateSum.exists_extend_mem_stdRealization E.e.injective
      (fun s hs => (E.mem_iff s).2 hs) w
    have hzv : ∀ v, z.1 (E.e v) = w.1 v := fun v =>
      (congrFun hz _).trans (E.e.injective.extend_apply _ _ v)
    refine ⟨z, fun v => (hzv _).trans (hwv v), (sumAssoc X Y U).injective ?_⟩
    exact (pull_apply (hf := preserves_sumAssoc X Y U) (σ := τ.sum (τ'.sum ρ)) z).trans
      ((E.apply w z hzv).trans (congrArg _ hpt))

/-- The pullback of `τ' ⊔ τ` along the symmetry is a union of `τ` and `τ'`. -/
theorem isSum_pull_sumComm (τ : OrderedTriangulation X) (τ' : OrderedTriangulation Y) :
    ∃ a b, OrderedTriangulation.IsSum (X := X) (Y := Y)
      (pullTriangulation (sumComm X Y) (preserves_sumComm X Y) (τ'.sum τ)) τ τ' a b := by
  obtain ⟨-, -, hl, hr⟩ := OrderedTriangulation.isSum_sum (τ₁ := τ') (τ₂ := τ)
  refine ⟨inrV, inlV, strictMono_inrV, strictMono_inlV, fun y => ?_, fun y => ?_⟩
  · obtain ⟨z, hz, hpt⟩ := hr y
    exact ⟨z, hz, (sumComm X Y).injective ((pull_apply (hf := preserves_sumComm X Y) (σ := τ'.sum τ) z).trans hpt)⟩
  · obtain ⟨z, hz, hpt⟩ := hl y
    exact ⟨z, hz, (sumComm X Y).injective ((pull_apply (hf := preserves_sumComm X Y) (σ := τ'.sum τ) z).trans hpt)⟩

/-- The pullback of `τ` along the left unit is a union of a triangulation of the empty surface
and `τ`. -/
theorem isSum_pull_emptySum (τ₀ : OrderedTriangulation (BordismB.ClosedOrientedManifold.empty 2))
    (τ : OrderedTriangulation X) :
    ∃ a b, OrderedTriangulation.IsSum (X := BordismB.ClosedOrientedManifold.empty 2) (Y := X)
      (pullTriangulation (emptySum X) (preserves_emptySum X) τ) τ₀ τ a b := by
  have := isEmpty_fin_numVertices τ₀.toTriangulation
  refine ⟨fun v => isEmptyElim v, id, fun v => isEmptyElim v, strictMono_id,
    fun y => isEmptyElim (τ₀.toTriangulation.toHomeomorph y), fun y => ⟨y, fun _ => rfl, ?_⟩⟩
  exact (emptySum X).injective (pull_apply (hf := preserves_emptySum X) y)

/-- The pullback of `τ` along the right unit is a union of `τ` and a triangulation of the empty
surface. -/
theorem isSum_pull_sumEmpty (τ : OrderedTriangulation X)
    (τ₀ : OrderedTriangulation (BordismB.ClosedOrientedManifold.empty 2)) :
    ∃ a b, OrderedTriangulation.IsSum (X := X) (Y := BordismB.ClosedOrientedManifold.empty 2)
      (pullTriangulation (sumEmpty X) (preserves_sumEmpty X) τ) τ τ₀ a b := by
  have := isEmpty_fin_numVertices τ₀.toTriangulation
  refine ⟨id, fun v => isEmptyElim v, strictMono_id, fun v => isEmptyElim v,
    fun y => ⟨y, fun _ => rfl, ?_⟩, fun y => isEmptyElim (τ₀.toTriangulation.toHomeomorph y)⟩
  exact (sumEmpty X).injective (pull_apply (hf := preserves_sumEmpty X) y)

end Sums

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  (D : SpecialOrbifoldDatum k θ) {S T : BordismB.ExtendedSurface}
  {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}

/-- The diffeomorphism carries the dual marks of the pullback to those of the triangulation. -/
theorem map_dualMark_pull (hf : S.surface.orientation.Preserves T.surface.orientation f)
    (σ : OrderedTriangulation T.surface) (s : σ.toTriangulation.Simplex 2) :
    MarkedPoint.map f (D.dualMark (pullTriangulation f hf σ) s) = D.dualMark σ s := by
  have hl : triangleLine (T := σ.toTriangulation) s =
      f ∘ triangleLine (T := (pullTriangulation f hf σ).toTriangulation) s :=
    funext fun u => (f.apply_symm_apply _).symm
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2)
      (triangleLine (T := (pullTriangulation f hf σ).toTriangulation) s) 0 := by
    by_contra h
    exact mfderiv_triangleLine_ne_zero (pullTriangulation f hf σ).isOfClass s (by
      rw [mfderiv_zero_of_not_mdifferentiableAt h]; rfl)
  refine MarkedPoint.ext_of (congrFun hl 0).symm rfl ?_ rfl
  change mfderiv (𝓡 2) (𝓡 2) f (triangleLine (T := (pullTriangulation f hf σ).toTriangulation) s 0)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (triangleLine (T := (pullTriangulation f hf σ).toTriangulation) s)
        0 1) = mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (triangleLine (T := σ.toTriangulation) s) 0 1
  rw [hl, mfderiv_comp (0 : ℝ) (f.mdifferentiable (by simp) _) hd]
  rfl

/-- A diffeomorphism keeping the Lagrangian subspaces is an isomorphism between the dual surfaces
of a triangulation and of its pullback. -/
def pullIso (hf : S.surface.orientation.Preserves T.surface.orientation f)
    (hL : S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = T.lagrangian)
    (σ : OrderedTriangulation T.surface) :
    SurfaceIso (D.dualSurface S (pullTriangulation f hf σ)) (D.dualSurface T σ) where
  toDiffeomorph := f
  preserves := hf
  image_marks := by
    change MarkedPoint.map f '' range (D.dualMark (pullTriangulation f hf σ)) = range (D.dualMark σ)
    rw [← range_comp]
    exact congrArg range (funext fun s => map_dualMark_pull D hf σ s)
  comap_lagrangian := hL

end FieldTheoryResults.Orbifold

end
