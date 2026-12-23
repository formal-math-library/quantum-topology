/-
Spanning of all surfaces from connected ones in a theory of extended bordisms.
-/
import Canon.Bridge.Proofs.BHMV.LagrangianExists
import Canon.Lemmas.Bordism.Components
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Duality.Rank

/-!
# Spanning from connected surfaces

In a theory of extended bordisms let the images under bordisms of a family of vectors span the
spaces of connected surfaces.  If products of members and the unit are such images, they span
the spaces of all surfaces.

## Main results

* `FieldTheoryResults.Orbifold.IsPlainTheory.surjective_mappingCylinder`: mapping cylinders act onto.
* `FieldTheoryResults.Orbifold.IsPlainTheory.span_eq_top_of_connected`: connected surfaces are enough.
-/

open scoped Manifold ContDiff TensorProduct
open CategoryTheory MonoidalCategory BordismB BordismB.ClosedOrientedManifold

noncomputable section

universe v w

namespace FieldTheoryResults.Orbifold

variable {k : Type v} [Field k] {obj : ExtendedSurface → ModuleCat.{v} k}
  {map : ∀ {S T : ExtendedSurface}, ExtendedBordismB S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : ExtendedSurface, obj S ⊗ obj T ≅ obj (S.sum T)}
  {unit : 𝟙_ (ModuleCat.{v} k) ≅ obj ExtendedSurface.empty}

namespace IsPlainTheory

variable (H : IsPlainTheory obj map μ unit)

include H

/-- A mapping cylinder acts onto, whatever the Lagrangian subspaces. -/
theorem surjective_mappingCylinder {S T : ExtendedSurface}
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hf : S.surface.orientation.Preserves T.surface.orientation f) :
    Function.Surjective (map (ExtendedBordismB.mappingCylinder f hf)).hom := by
  let A := ExtendedBordismB.mappingCylinder (S := T) (S' := S) f.symm
    (Manifold.Orientation.Preserves.diffeomorph_symm hf)
  let B := ExtendedBordismB.mappingCylinder f hf
  have h := H.map_of_comp A B (⟨cylinder T.surface, A.weight + B.weight -
    weightShift A.toBordismB B.toBordismB⟩ : ExtendedBordismB T T) (by
      rw [mk_mappingCylinder, mk_mappingCylinder]
      exact (isoOfDiffeo f hf).inv_hom_id.symm) rfl
  intro y
  let n := A.weight + B.weight - weightShift A.toBordismB B.toBordismB
  refine ⟨(map A).hom ((map (⟨cylinder T.surface, weightShift (S := T) (T := T) (U := T)
    (cylinder T.surface) (cylinder T.surface) - n⟩ : ExtendedBordismB T T)).hom y), ?_⟩
  have e := congrArg (fun g => (ModuleCat.Hom.hom g) y) (H.cylinder_inverse (S := T) n)
  rw [h] at e
  exact e

/-- **Connected surfaces are enough for spanning.** -/
theorem span_eq_top_of_connected {I : Type w} (A : I → ExtendedSurface) (v : ∀ i, obj (A i))
    (hadd : ∀ i i', ∃ (i'' : I) (P : ExtendedBordismB (A i'') ((A i).sum (A i'))),
      (map P).hom (v i'') = (μ (A i) (A i')).hom.hom (v i ⊗ₜ[k] v i'))
    (hempty : ∃ (i : I) (P : ExtendedBordismB (A i) ExtendedSurface.empty),
      (map P).hom (v i) = unit.hom.hom (1 : k))
    (hconn : ∀ S : ExtendedSurface, ConnectedSpace S.surface.carrier →
      Submodule.span k (Set.range fun q : Σ i, ExtendedBordismB (A i) S =>
        (map q.2).hom (v q.1)) = ⊤)
    (S : ExtendedSurface) :
    Submodule.span k (Set.range fun q : Σ i, ExtendedBordismB (A i) S =>
      (map q.2).hom (v q.1)) = ⊤ := by
  let G := fun S : ExtendedSurface => Submodule.span k
    (Set.range fun q : Σ i, ExtendedBordismB (A i) S => (map q.2).hom (v q.1))
  have hcarry : ∀ {S T : ExtendedSurface} (W : ExtendedBordismB S T) (x : obj S),
      x ∈ G S → (map W).hom x ∈ G T := by
    intro S T W x hx
    have hle : G S ≤ (G T).comap (map W).hom := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨⟨i, W'⟩, rfl⟩
      obtain ⟨X, j₁, j₂, hX⟩ := exists_isGluing W'.toBordismB W.toBordismB
      refine Submodule.subset_span ⟨⟨i, ⟨X, W'.weight + W.weight -
        weightShift W'.toBordismB W.toBordismB⟩⟩, ?_⟩
      exact congrArg (fun g => (ModuleCat.Hom.hom g) (v i))
        (H.map_of_comp W' W _ (Hom.mk_comp_mk_eq_of_isGluing hX).symm rfl)
    exact hle hx
  have htransfer : ∀ {S T : ExtendedSurface}
      (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier),
      S.surface.orientation.Preserves T.surface.orientation f → G S = ⊤ → G T = ⊤ := by
    intro S T f hf hS
    refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨x, rfl⟩ := H.surjective_mappingCylinder f hf y
    exact hcarry _ x (hS ▸ Submodule.mem_top)
  suffices h : ∀ (M : ClosedOrientedManifold 2) (L : Submodule ℝ
      (AlgebraicTopology.singularCohomologyB ℝ M.carrier ℝ 1)) (hL : M.IsLagrangianB L), G ⟨M, L, hL⟩ = ⊤ from
    h S.surface S.lagrangian S.isLagrangian
  intro M
  induction M using ClosedOrientedManifold.induction_on_components with
  | hdiff M N φ hφ ih =>
    intro L hL
    obtain ⟨L₀, hL₀⟩ := M.exists_isLagrangianB
    exact htransfer (S := ⟨M, L₀, hL₀⟩) (T := ⟨N, L, hL⟩) φ hφ (ih L₀ hL₀)
  | hempty =>
    intro L hL
    obtain ⟨i, P, hP⟩ := hempty
    refine htransfer (S := ExtendedSurface.empty) (T := ⟨_, L, hL⟩) (Diffeomorph.refl _ _ _)
      (Manifold.Orientation.Preserves.id _) (eq_top_iff.2 fun x _ => ?_)
    have hx : x = unit.inv.hom x • unit.hom.hom (1 : k) := by
      rw [← map_smul, smul_eq_mul, mul_one]
      exact (congrArg (fun g => (ModuleCat.Hom.hom g) x) unit.inv_hom_id).symm
    rw [hx, ← hP]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, P⟩, rfl⟩)
  | hsum C N hC ih =>
    intro L hL
    obtain ⟨LC, hLC⟩ := C.exists_isLagrangianB
    obtain ⟨LN, hLN⟩ := N.exists_isLagrangianB
    let S₁ : ExtendedSurface := ⟨C, LC, hLC⟩
    let S₂ : ExtendedSurface := ⟨N, LN, hLN⟩
    refine htransfer (S := S₁.sum S₂) (T := ⟨C.sum N, L, hL⟩) (Diffeomorph.refl _ _ _)
      (Manifold.Orientation.Preserves.id _) (eq_top_iff.2 fun z _ => ?_)
    obtain ⟨t, rfl⟩ : ∃ t, (μ S₁ S₂).hom.hom t = z :=
      ⟨(μ S₁ S₂).inv.hom z,
        congrArg (fun g => (ModuleCat.Hom.hom g) z) (μ S₁ S₂).inv_hom_id⟩
    let T₀ := (G (S₁.sum S₂)).comap (μ S₁ S₂).hom.hom
    suffices h : ∀ t, t ∈ T₀ from h t
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem ha hb
    | tmul x y =>
      show x ⊗ₜ[k] y ∈ T₀
      induction (hconn S₁ hC).ge (Submodule.mem_top (x := x)) using Submodule.span_induction with
      | zero => rw [TensorProduct.zero_tmul]; exact zero_mem _
      | add a b _ _ ha hb => rw [TensorProduct.add_tmul]; exact add_mem ha hb
      | smul c a _ ha => rw [← TensorProduct.smul_tmul']; exact T₀.smul_mem c ha
      | mem a ha =>
        obtain ⟨⟨i, W⟩, rfl⟩ := ha
        induction (ih LN hLN).ge (Submodule.mem_top (x := y)) using Submodule.span_induction with
        | zero => rw [TensorProduct.tmul_zero]; exact zero_mem _
        | add a b _ _ ha hb => rw [TensorProduct.tmul_add]; exact add_mem ha hb
        | smul c a _ ha => rw [TensorProduct.tmul_smul]; exact T₀.smul_mem c ha
        | mem b hb =>
          obtain ⟨⟨i', W'⟩, rfl⟩ := hb
          obtain ⟨i'', P, hP⟩ := hadd i i'
          have e := congrArg (fun g => (ModuleCat.Hom.hom g) (v i ⊗ₜ[k] v i')) (H.map_sum W W')
          show (μ S₁ S₂).hom.hom ((map W).hom (v i) ⊗ₜ[k] (map W').hom (v i')) ∈ G (S₁.sum S₂)
          refine Eq.mpr (congrArg (· ∈ G (S₁.sum S₂)) e.symm) ?_
          refine hcarry (W.sum W') _ ?_
          change (μ (A i) (A i')).hom.hom (v i ⊗ₜ[k] v i') ∈ G ((A i).sum (A i'))
          rw [← hP]
          exact Submodule.subset_span ⟨⟨i'', P⟩, rfl⟩

end IsPlainTheory

end FieldTheoryResults.Orbifold

end
