/-
The adjoint bundle of an inverse image over an extension of the field.
-/
import Canon.Lemmas.ClassicalLanglands.Semistable.AdjointExtension.Sections
import Canon.Lemmas.ClassicalLanglands.Torsor.FieldExtension
import Canon.Lemmas.LanglandsSpectral.HK.BundleSectionsBaseChange

/-!
# The adjoint bundle after an extension of the field

Let `G = Spec H` be an affine algebraic group over a field `k` and `K` a field over `k`.  If a
torsor `P` under `G_K` is the inverse image of a torsor `Q` under `G`, then the adjoint bundle of
`P` is the inverse image of the adjoint bundle of `Q`.

## Main results

* `AlgebraicGeometry.SchemeTorsor.isIso_extensionComparison`: other associated bundles.
* `AlgebraicGeometry.SchemeTorsor.IsInverseImage.nonempty_adjointBundle_iso`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace TensorProduct
open ClassicalLanglands hiding associatedBundle

namespace AlgebraicGeometry.SchemeTorsor

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {K : Type u} [Field K]
  [Algebra k K] {Y' : Over (Spec (CommRingCat.of K))} {Y : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor ((Spec (CommRingCat.of (K ⊗[k] H))).asOver (Spec (CommRingCat.of K))) Y'}
  {Q : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}
  {f : Y'.left ⟶ Y.left} {q : (Over.map (Spec (.of K) ↘ Spec (.of k))).obj P.tot ⟶ Q.tot}
  (hq : q.left ≫ Q.proj.left = P.proj.left ≫ f)
  (ha : (Over.map _).map P.act ≫ q = lift ((Over.map _).map (fst _ _) ≫ q)
    ((Over.map _).map (snd _ _) ≫ extensionProj k H K) ≫ Q.act)

/-- The actions correspond. -/
theorem schemeAct_extension : P.schemeAct ≫ q.left =
    FieldExtension.productMap Y.hom Y'.hom Q.proj.left P.proj.left f
      (IsInverseImage.comp_hom ⟨q, hq, ha⟩) q.left hq ≫ Q.schemeAct := by
  let G := (Spec (.of (K ⊗[k] H))).asOver (Spec (.of K))
  let a := (Over.map (Spec (.of K) ↘ Spec (.of k))).map (fst P.tot G) ≫ q
  let b := (Over.map (Spec (.of K) ↘ Spec (.of k))).map (snd P.tot G) ≫ extensionProj k H K
  have h₁ : (lift a b).left ≫ Limits.pullback.fst Q.tot.hom
      (Spec.map (CommRingCat.ofHom (algebraMap k H))) = Limits.pullback.fst P.tot.hom
        (Spec.map (CommRingCat.ofHom (algebraMap K (K ⊗[k] H)))) ≫ q.left :=
    congrArg CommaMorphism.left (lift_fst a b)
  have h₂ : (lift a b).left ≫ Limits.pullback.snd Q.tot.hom
      (Spec.map (CommRingCat.ofHom (algebraMap k H))) = Limits.pullback.snd P.tot.hom
        (Spec.map (CommRingCat.ofHom (algebraMap K (K ⊗[k] H)))) ≫
          FieldExtension.groupProj k H K :=
    congrArg CommaMorphism.left (lift_snd a b)
  let c := (Limits.pullback.congrHom (g₁ := Spec.map (CommRingCat.ofHom (algebraMap K (K ⊗[k] H))))
    (Over.w P.proj) rfl).hom
  let d := (Limits.pullback.congrHom (g₁ := Spec.map (CommRingCat.ofHom (algebraMap k H)))
    (Over.w Q.proj) rfl).hom
  let e := FieldExtension.productMap (H := H) Y.hom Y'.hom Q.proj.left P.proj.left f
    (IsInverseImage.comp_hom ⟨q, hq, ha⟩) q.left hq
  have hc : c ≫ Limits.pullback.fst _ _ = Limits.pullback.fst _ _ :=
    (Limits.pullback.lift_fst _ _ _).trans (Category.comp_id _)
  have hc' : c ≫ Limits.pullback.snd _ _ = Limits.pullback.snd _ _ :=
    (Limits.pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have hd : d ≫ Limits.pullback.fst _ _ = Limits.pullback.fst _ _ :=
    (Limits.pullback.lift_fst _ _ _).trans (Category.comp_id _)
  have hd' : d ≫ Limits.pullback.snd _ _ = Limits.pullback.snd _ _ :=
    (Limits.pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have key : c ≫ (lift a b).left = e ≫ d := by
    refine Limits.pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) h₁).trans ?_)
      exact ((reassoc_of% hc) _).trans ((FieldExtension.productMap_fst ..).symm.trans
        ((congrArg (e ≫ ·) hd.symm).trans (Category.assoc _ _ _).symm))
    · refine (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) h₂).trans ?_)
      exact ((reassoc_of% hc') _).trans ((FieldExtension.productMap_snd ..).symm.trans
        ((congrArg (e ≫ ·) hd'.symm).trans (Category.assoc _ _ _).symm))
  refine (Category.assoc _ _ _).trans ((congrArg (c ≫ ·)
    (congrArg CommaMorphism.left ha)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Q.act.left) key).trans
    (Category.assoc _ _ _))

variable {V : FDComod.{u, u} k H} {W : FDComod.{u, u} K (K ⊗[k] H)} (φ : V →ₛₗ[algebraMap k K] W)
  (hφ : ∀ v, W.coact (φ v) = TensorProduct.map φ (FieldExtension.extendFunction K) (V.coact v))

/-- The map of associated bundles, to the direct image. -/
def extensionBundleMap :
    Q.associatedBundle V ⟶ (Scheme.Modules.pushforward f).obj (P.associatedBundle W) :=
  FieldExtension.bundleMap Y.hom Y'.hom Q.proj.left P.proj.left Q.schemeAct Q.schemeAct_proj
    P.schemeAct P.schemeAct_proj f (IsInverseImage.comp_hom ⟨q, hq, ha⟩) q.left hq
    (schemeAct_extension hq ha) φ hφ

/-- The map of associated bundles, from the inverse image. -/
def extensionComparison :
    (Scheme.Modules.pullback f).obj (Q.associatedBundle V) ⟶ P.associatedBundle W :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm
    (extensionBundleMap hq ha φ hφ)

/-- The map from the inverse image takes a pulled back section to its comparison. -/
theorem extensionComparison_app_pullbackSec (U : Y.left.Opens) (s : Γ(Q.associatedBundle V, U)) :
    (extensionComparison hq ha φ hφ).app (f ⁻¹ᵁ U)
        (Scheme.Modules.pullbackSec f (Q.associatedBundle V) U s) =
      (extensionBundleMap hq ha φ hφ).app U s :=
  Scheme.Modules.homEquiv_symm_app_pullbackSec f (extensionBundleMap hq ha φ hφ) U s

/-- **The associated bundle does not change with the field**, for a representation `W` of `G_K` that
has a basis in a representation `V` of `G`. -/
theorem isIso_extensionComparison (hW : Submodule.span K (Set.range φ) = ⊤)
    (hr : Module.finrank K W = Module.finrank k V) : IsIso (extensionComparison hq ha φ hφ) := by
  have := Q.isQuasicoherent_associatedBundle V
  refine Scheme.Modules.isIso_of_frames _ fun y => ?_
  obtain ⟨U, e, hy, he⟩ := Q.exists_spanning V (f y)
  refine ⟨f ⁻¹ᵁ U, hy, Fin (Module.finrank k V), inferInstance,
    fun i => Scheme.Modules.pullbackSec f (Q.associatedBundle V) U (e i),
    Scheme.Modules.isFrame_pullbackSec f (Q.isFrame_of_span he), ?_⟩
  simp only [extensionComparison_app_pullbackSec]
  have h := FieldExtension.span_sectionMap Y.hom Y'.hom Q.proj.left P.proj.left f
    (IsInverseImage.comp_hom ⟨q, hq, ha⟩) q.left hq φ hW he
  have key : ∀ {n : ℕ} (_ : Module.finrank K W = n)
      {t : Fin n → Γ(P.associatedBundle W, f ⁻¹ᵁ U)}, Submodule.span
        (totalSections Y'.hom P.proj.left (f ⁻¹ᵁ U)) (Set.range fun i =>
          (show equivariantSections Y'.hom P.proj.left P.schemeAct P.schemeAct_proj W (f ⁻¹ᵁ U)
            from t i).1) = ⊤ → CurveBridge.IsFrame (P.associatedBundle W) t := by
    rintro _ rfl t ht
    exact P.isFrame_of_span ht
  exact key hr h

/-- **The adjoint bundle does not change with the field.** -/
theorem IsInverseImage.nonempty_adjointBundle_iso [Algebra.FiniteType k H]
    (h : P.IsInverseImage Q f) :
    Nonempty (P.adjointBundle ≅ (Scheme.Modules.pullback f).obj Q.adjointBundle) := by
  obtain ⟨q, hq, ha⟩ := h
  let V := HopfAlgebra.adjointComodule k H
  let W := HopfAlgebra.adjointComodule K (K ⊗[k] H)
  let φ : V →ₛₗ[algebraMap k K] W := FieldExtension.extendLie K
  have hr : Module.finrank K W = Module.finrank k V :=
    (CurveTorsor.extendLinearEquiv (k := k) (H := H) K).finrank_eq.symm.trans
      Module.finrank_baseChange
  have := isIso_extensionComparison hq ha (V := V) (W := W) φ (FieldExtension.adjointCoact_extend K)
    (CurveTorsor.span_range_extend K) hr
  exact ⟨(asIso (extensionComparison hq ha (V := V) (W := W) φ
    (FieldExtension.adjointCoact_extend K))).symm⟩

end AlgebraicGeometry.SchemeTorsor

end
