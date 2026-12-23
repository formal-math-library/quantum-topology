import Canon.ClassicalLanglands.Representation.Character
import Canon.ClassicalLanglands.TorsorBundle
import Canon.Lemmas.ClassicalLanglands.SquareRoot.InducedIdentity
import Canon.Lemmas.ClassicalLanglands.SquareRoot.InducedTorsor
import Canon.Lemmas.ClassicalLanglands.TorusTorsor.Points

/-!
# Lines in the adjoint bundle of a torsor with a reduction to a torus

If a torsor `E` of `G` comes from a torsor `F` of a split torus `T → G`, then `ad E` is the bundle
of `F` and the restricted adjoint representation, so a tangent vector of weight `χ` gives the line
of `χ` as a subsheaf of `ad E`.

## Main results

* `AlgebraicGeometry.SchemeTorsor.exists_mono_characterLine`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands

namespace ClassicalLanglands

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]
  {Y P : Scheme.{u}} (f : Y ⟶ Spec (.of k)) (π : P ⟶ Y)
  (α : Limits.pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P)
  (hα : α ≫ π = Limits.pullback.fst _ _ ≫ π)

/-- An injective map of representations gives a monomorphism of associated bundles. -/
theorem mono_associatedBundleMap {V W : FDComod.{u, u} k H} (φ : V ⟶ W)
    (hφ : Function.Injective (FDComod.Hom.toLinearMap φ)) :
    Mono (associatedBundleMap f π α hα φ) := by
  refine ⟨fun g h e ↦ Scheme.Modules.hom_ext _ _ fun U ↦ AddCommGrpCat.ext fun s ↦ ?_⟩
  have e' := congrArg (fun ψ ↦ ψ.app U s) e
  exact Subtype.ext (Module.Flat.lTensor_preserves_injective_linearMap _ hφ
    (congrArg Subtype.val (show equivariantMap f π α hα φ U (g.app U s) =
      equivariantMap f π α hα φ U (h.app U s) from e')))

end ClassicalLanglands

namespace AlgebraicGeometry.SchemeTorsor

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {M : Type u} [AddCommGroup M] (ν : H →ₐc[k] AddMonoidAlgebra k M)
  {Y : Over (Spec (CommRingCat.of k))}
  {F : SchemeTorsor (SplitTorus.scheme k M) Y}
  {E : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}

/-- **A weight vector of the adjoint representation gives a line in the adjoint bundle** of a
torsor which comes from a torsor of a split torus. -/
theorem exists_mono_characterLine (q : F.tot ⟶ E.tot) (hq : q ≫ E.proj = F.proj)
    (heq : F.act ≫ q = lift (fst F.tot _ ≫ q)
      (snd F.tot _ ≫ algHomEquivSpec (ν : H →ₐ[k] AddMonoidAlgebra k M)) ≫ E.act)
    {ξ : HopfAlgebra.PointDerivation k H} (hξ : ξ ≠ 0) {χ : M}
    (hw : ((HopfAlgebra.adjointComodule k H).restrict ν.toCoalgHom).coact ξ =
      TensorProduct.tmul k ξ (AddMonoidAlgebra.single χ (1 : k))) :
    ∃ i : F.associatedBundle (FDComod.character k χ) ⟶ E.adjointBundle, Mono i := by
  let W : FDComod.{u, u} k (AddMonoidAlgebra k M) :=
    (HopfAlgebra.adjointComodule k H).restrict ν.toCoalgHom
  let l : FDComod.character k χ →ₗ[k] W := LinearMap.toSpanSingleton k _ ξ
  let φ : FDComod.character k χ ⟶ W := FDComod.ofHom (M := FDComod.character k χ) (N := W) l <|
    LinearMap.ext fun c ↦ by
      show W.coact ((show k from c) • ξ) = l.rTensor _
        (TensorProduct.tmul k c (AddMonoidAlgebra.single χ (1 : k)))
      exact (map_smul W.coact (show k from c) ξ).trans
        ((congrArg (fun x ↦ (show k from c) • x) hw).trans
          (TensorProduct.smul_tmul' (show k from c) ξ (AddMonoidAlgebra.single χ (1 : k))))
  have hφ : Function.Injective (FDComod.Hom.toLinearMap φ) := smul_left_injective k hξ
  have hm := mono_associatedBundleMap Y.hom F.proj.left F.schemeAct F.schemeAct_proj φ hφ
  have hequiv := F.changeFactor_comp_schemeAct E (𝟙 Y) q (by rw [hq, Category.comp_id])
    (AlgHom.id k _) (ν : H →ₐ[k] AddMonoidAlgebra k M)
    (by rw [algHomEquivSpec_id, Category.comp_id, lift_fst_snd, Category.id_comp]; exact heq)
  let e : HopfAlgebra.adjointComodule k H ≃ₗ[k] W := LinearEquiv.refl k _
  have he : ∀ v : HopfAlgebra.adjointComodule k H,
      (AlgHom.id k (AddMonoidAlgebra k M)).toLinearMap.lTensor W (W.coact (e v)) =
        e.toLinearMap.rTensor _ ((ν : H →ₐ[k] AddMonoidAlgebra k M).toLinearMap.lTensor _
          ((HopfAlgebra.adjointComodule k H).coact v)) := fun v ↦ by
    simp only [AlgHom.toLinearMap_id, LinearMap.lTensor_id, LinearMap.id_apply]
    show _ = (LinearMap.id : HopfAlgebra.adjointComodule k H →ₗ[k] _).rTensor _ _
    rw [LinearMap.rTensor_id, LinearMap.id_apply]
    rfl
  have hql : q.left ≫ E.proj.left = F.proj.left ≫ 𝟙 Y.left := by
    rw [Category.comp_id]
    exact congrArg CommaMorphism.left hq
  let β := inducedHom Y.hom E.proj.left F.proj.left E.schemeAct E.schemeAct_proj
    F.schemeAct F.schemeAct_proj q.left hql
    (AlgHom.id k _) (ν : H →ₐ[k] AddMonoidAlgebra k M) hequiv (V' := W) e he Function.injective_id
  have hβ : IsIso β := isIso_inducedHom Y.hom E.proj.left F.proj.left E.schemeAct E.schemeAct_proj
    F.schemeAct F.schemeAct_proj q.left hql
    (AlgHom.id k _) (ν : H →ₐ[k] AddMonoidAlgebra k M) hequiv (V' := W) e he Function.injective_id
    (isTorsorAction_of_schemeTorsor E E.schemeAct rfl E.schemeAct_proj)
    (isTorsorAction_of_schemeTorsor F F.schemeAct rfl F.schemeAct_proj)
  exact ⟨ClassicalLanglands.associatedBundleMap Y.hom F.proj.left F.schemeAct F.schemeAct_proj φ ≫
    @inv _ _ _ _ β hβ, @mono_comp _ _ _ _ _ _ hm _ (@IsIso.mono_of_iso _ _ _ _ _ (@IsIso.inv_isIso _ _ _ _ β hβ))⟩

end AlgebraicGeometry.SchemeTorsor
