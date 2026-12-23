import Canon.Lemmas.ClassicalLanglands.DetCohomology.Sheaf.PullbackComp
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunTwistMap
import Canon.Lemmas.ClassicalLanglands.SquareRoot.PullbackComparisons

/-!
# Comparisons of the bundles of families of torsors

The comparison maps of associated bundles along maps of torsors, and of their twists by a module on
the curve along arrows of `Bun C G`, compose.

## Main results

* `ClassicalLanglands.Bun.associatedBundleMap_comp`,
  `ClassicalLanglands.Bun.twistedBundleComparison_comp`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite TopologicalSpace
  AlgebraicGeometry TensorProduct

namespace ClassicalLanglands

section Tensor

open Scheme.Modules hiding pullback

variable {X Y Z : Scheme.{u}}

/-- Comparisons of factors that compose give comparisons of tensor products that compose. -/
theorem tensorPullback_tensorMap_comp (g₁ : X ⟶ Y) (g₂ : Y ⟶ Z) {g₃ : X ⟶ Z}
    (e : g₁ ≫ g₂ = g₃) {M N : Z.Modules} {M' N' : Y.Modules} {M'' N'' : X.Modules}
    (a' : (Scheme.Modules.pullback g₂).obj M ⟶ M') (b' : (Scheme.Modules.pullback g₂).obj N ⟶ N')
    (a : (Scheme.Modules.pullback g₁).obj M' ⟶ M'') (b : (Scheme.Modules.pullback g₁).obj N' ⟶ N'')
    (a₃ : (Scheme.Modules.pullback g₃).obj M ⟶ M'') (b₃ : (Scheme.Modules.pullback g₃).obj N ⟶ N'')
    (ha : IsPullbackComp g₁ g₂ e a' a a₃) (hb : IsPullbackComp g₁ g₂ e b' b b₃) :
    IsPullbackComp g₁ g₂ e (Scheme.Modules.tensorPullback g₂ M N ≫ Scheme.Modules.tensorMap a' b')
      (Scheme.Modules.tensorPullback g₁ M' N' ≫ Scheme.Modules.tensorMap a b)
      (Scheme.Modules.tensorPullback g₃ M N ≫ Scheme.Modules.tensorMap a₃ b₃) := by
  unfold IsPullbackComp at *
  rw [Functor.map_comp, Category.assoc,
    ← Category.assoc ((Scheme.Modules.pullback g₁).map (Scheme.Modules.tensorMap _ _)),
    tensorPullback_natural, Category.assoc, ← Scheme.Modules.tensorMap_comp, ha, hb,
    Scheme.Modules.tensorMap_comp, ← Category.assoc (Scheme.Modules.tensorPullback g₁ _ _),
    ← Category.assoc ((Scheme.Modules.pullback g₁).map (Scheme.Modules.tensorPullback g₂ M N)),
    tensorPullback_comp g₁ g₂ e, Category.assoc]

end Tensor

section Comparison

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]
  {Y₁ Y₂ Y₃ P₁ P₂ P₃ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (.of k)) (f₂ : Y₂ ⟶ Spec (.of k))
  (f₃ : Y₃ ⟶ Spec (.of k)) (π₁ : P₁ ⟶ Y₁) (π₂ : P₂ ⟶ Y₂) (π₃ : P₃ ⟶ Y₃)
  (α₁ : pullback (π₁ ≫ f₁) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P₁)
  (hα₁ : α₁ ≫ π₁ = pullback.fst _ _ ≫ π₁)
  (α₂ : pullback (π₂ ≫ f₂) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P₂)
  (hα₂ : α₂ ≫ π₂ = pullback.fst _ _ ≫ π₂)
  (α₃ : pullback (π₃ ≫ f₃) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P₃)
  (hα₃ : α₃ ≫ π₃ = pullback.fst _ _ ≫ π₃)
  (V : FDComod.{u, u} k H)

/-- The map `g^* V_P → V_{P₁}` adjoint to pullback of sections. -/
def comparisonHom (g : Y₁ ⟶ Y₂) (hg : g ≫ f₂ = f₁) (q : P₁ ⟶ P₂) (hq : q ≫ π₂ = π₁ ≫ g)
    (he : α₁ ≫ q = productMap f₂ f₁ π₂ π₁ g hg q hq ≫ α₂) :
    (Scheme.Modules.pullback g).obj (associatedBundle f₂ π₂ α₂ hα₂ V) ⟶
      associatedBundle f₁ π₁ α₁ hα₁ V :=
  ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).symm
    (associatedBundlePullback f₂ f₁ π₂ π₁ α₂ hα₂ α₁ hα₁ g hg q hq he V)

theorem comparisonHom_pullbackSec (g : Y₁ ⟶ Y₂) (hg : g ≫ f₂ = f₁) (q : P₁ ⟶ P₂)
    (hq : q ≫ π₂ = π₁ ≫ g) (he : α₁ ≫ q = productMap f₂ f₁ π₂ π₁ g hg q hq ≫ α₂)
    (U : Y₂.Opens) (x : Γ(associatedBundle f₂ π₂ α₂ hα₂ V, U)) :
    (comparisonHom f₁ f₂ π₁ π₂ α₁ hα₁ α₂ hα₂ V g hg q hq he).app (g ⁻¹ᵁ U)
        (Scheme.Modules.pullbackSec g _ U x) =
      equivariantPullback f₂ f₁ π₂ π₁ α₂ hα₂ α₁ hα₁ g hg q hq he V U x :=
  Scheme.Modules.homEquiv_symm_pullbackSec g _ x

/-- Along the identity the comparison is the identification of the inverse image. -/
theorem comparisonHom_id (g : Y₁ ⟶ Y₁) (hg : g ≫ f₁ = f₁) (q : P₁ ⟶ P₁)
    (hq : q ≫ π₁ = π₁ ≫ g) (he : α₁ ≫ q = productMap f₁ f₁ π₁ π₁ g hg q hq ≫ α₁)
    (hg' : g = 𝟙 _) (hq' : q = 𝟙 _) :
    comparisonHom f₁ f₁ π₁ π₁ α₁ hα₁ α₁ hα₁ V g hg q hq he =
      (Scheme.Modules.pullbackCongr hg').hom.app _ ≫
        (Scheme.Modules.pullbackId Y₁).hom.app _ := by
  -- for a further proof, so that the kernel need not compare two proofs below `pullbackCongr`
  generalize hg' = w
  subst hg' hq'
  refine Scheme.Modules.pullback_sec_hom_ext fun U x => ?_
  refine (comparisonHom_pullbackSec f₁ f₁ π₁ π₁ α₁ hα₁ α₁ hα₁ V _ hg _ hq he U x).trans ?_
  have hid : ((Scheme.Modules.pullbackId Y₁).hom.app _).app ((𝟙 Y₁ : Y₁ ⟶ Y₁) ⁻¹ᵁ U)
      (Scheme.Modules.pullbackSec (𝟙 Y₁) (associatedBundle f₁ π₁ α₁ hα₁ V) U x) = x := by
    have key := unit_conjugateEquiv Adjunction.id
      (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 Y₁))
      (Scheme.Modules.pullbackId Y₁).hom (associatedBundle f₁ π₁ α₁ hα₁ V)
    rw [Scheme.Modules.conjugateEquiv_pullbackId_hom] at key
    exact (congr(($key).app U x)).symm
  refine Eq.trans ?_ hid.symm
  refine Subtype.ext ?_
  show (totalPullback f₁ f₁ π₁ π₁ _ hg _ hq U).toLinearMap.rTensor V
      (Subtype.val (p := fun z => z ∈ equivariantSections f₁ π₁ α₁ hα₁ V U) x) = _
  have e : totalPullback f₁ f₁ π₁ π₁ _ hg _ hq U = AlgHom.id k (totalSections f₁ π₁ U) :=
    AlgHom.ext fun a => overMap_id a
  exact (congrArg (fun ψ : totalSections f₁ π₁ U →ₐ[k] totalSections f₁ π₁ U =>
    ψ.toLinearMap.rTensor V (Subtype.val (p := fun z => z ∈ equivariantSections f₁ π₁ α₁ hα₁ V U)
      x)) e).trans (LinearMap.rTensor_id_apply _ _ _)

/-- Comparisons along a composite compose. -/
theorem comparisonHom_comp (g : Y₁ ⟶ Y₂) (hg : g ≫ f₂ = f₁) (q : P₁ ⟶ P₂)
    (hq : q ≫ π₂ = π₁ ≫ g) (he : α₁ ≫ q = productMap f₂ f₁ π₂ π₁ g hg q hq ≫ α₂)
    (g' : Y₂ ⟶ Y₃) (hg' : g' ≫ f₃ = f₂) (q' : P₂ ⟶ P₃)
    (hq' : q' ≫ π₃ = π₂ ≫ g') (he' : α₂ ≫ q' = productMap f₃ f₂ π₃ π₂ g' hg' q' hq' ≫ α₃)
    (g₃ : Y₁ ⟶ Y₃) (hg₃ : g₃ ≫ f₃ = f₁) (q₃ : P₁ ⟶ P₃) (hq₃ : q₃ ≫ π₃ = π₁ ≫ g₃)
    (he₃ : α₁ ≫ q₃ = productMap f₃ f₁ π₃ π₁ g₃ hg₃ q₃ hq₃ ≫ α₃)
    (eg : g ≫ g' = g₃) (eq : q ≫ q' = q₃) :
    Scheme.Modules.IsPullbackComp g g' eg
      (comparisonHom f₂ f₃ π₂ π₃ α₂ hα₂ α₃ hα₃ V g' hg' q' hq' he')
      (comparisonHom f₁ f₂ π₁ π₂ α₁ hα₁ α₂ hα₂ V g hg q hq he)
      (comparisonHom f₁ f₃ π₁ π₃ α₁ hα₁ α₃ hα₃ V g₃ hg₃ q₃ hq₃ he₃) := by
  subst eg eq
  unfold Scheme.Modules.IsPullbackComp
  rw [Scheme.Modules.pullbackCompCongrIso_rfl]
  refine Scheme.Modules.pullback_pullback_hom_ext g g' fun U x => ?_
  refine (Scheme.Modules.pullback_map_comp_pullbackSec g _ _ _).trans ?_
  refine (comparisonHom_pullbackSec f₁ f₂ π₁ π₂ α₁ hα₁ α₂ hα₂ V g hg q hq he _ _).trans ?_
  refine (congrArg (equivariantPullback f₂ f₁ π₂ π₁ α₂ hα₂ α₁ hα₁ g hg q hq he V (g' ⁻¹ᵁ U))
    (comparisonHom_pullbackSec f₂ f₃ π₂ π₃ α₂ hα₂ α₃ hα₃ V g' hg' q' hq' he' U x)).trans ?_
  refine Eq.trans ?_ (congrArg ((comparisonHom f₁ f₃ π₁ π₃ α₁ hα₁ α₃ hα₃ V (g ≫ g') hg₃ _ hq₃
    he₃).app _) (Scheme.Modules.pullbackComp_pullbackSec g g' _ x)).symm
  refine Eq.trans ?_ (comparisonHom_pullbackSec f₁ f₃ π₁ π₃ α₁ hα₁ α₃ hα₃ V _ hg₃ _ hq₃ he₃
    U x).symm
  refine Subtype.ext ?_
  show (totalPullback f₂ f₁ π₂ π₁ g hg q hq (g' ⁻¹ᵁ U)).toLinearMap.rTensor V
      ((totalPullback f₃ f₂ π₃ π₂ g' hg' q' hq' U).toLinearMap.rTensor V
        (Subtype.val (p := fun z => z ∈ equivariantSections f₃ π₃ α₃ hα₃ V U) x)) = _
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
  refine congrArg (fun ψ : totalSections f₃ π₃ U →ₗ[k] totalSections f₁ π₁ (g ⁻¹ᵁ (g' ⁻¹ᵁ U)) =>
    ψ.rTensor V _) ?_
  refine LinearMap.ext fun a => ?_
  exact overMap_comp q'
    (show q' ≫ π₃ ≫ f₃ = π₂ ≫ f₂ by rw [← Category.assoc, hq', Category.assoc, hg']) q
    (show q ≫ π₂ ≫ f₂ = π₁ ≫ f₁ by rw [← Category.assoc, hq, Category.assoc, hg])
    (preimage_le π₃ π₂ g' q' hq' U) (preimage_le π₂ π₁ g q hq (g' ⁻¹ᵁ U)) a

end Comparison

namespace Bun

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C : Over (Spec (CommRingCat.of k))}
  {a b c : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}

/-- The maps of total spaces along two arrows compose. -/
theorem totalMap_base_comp (φ : a ⟶ b) (ψ : b ⟶ c) :
    totalMap C.hom φ.base ≫ totalMap C.hom ψ.base = totalMap C.hom (φ ≫ ψ).base :=
  DetCohomology.totalMap_comp_totalMap φ.base ψ.base

/-- The comparison of associated bundles along an arrow, formed along `totalMap`. -/
theorem associatedBundleMap_eq (V : FDComod.{u, u} k H) (φ : a ⟶ b) :
    ∃ (hg : totalMap C.hom φ.base ≫ (C ⊗ b.base).hom = (C ⊗ a.base).hom)
      (hq : φ.map.hom.left ≫ b.torsor.proj.left = a.torsor.proj.left ≫ totalMap C.hom φ.base)
      (he : a.torsor.schemeAct ≫ φ.map.hom.left =
        productMap (C ⊗ b.base).hom (C ⊗ a.base).hom b.torsor.proj.left a.torsor.proj.left
          (totalMap C.hom φ.base) hg φ.map.hom.left hq ≫ b.torsor.schemeAct),
    associatedBundleMap V φ = comparisonHom (C ⊗ a.base).hom (C ⊗ b.base).hom a.torsor.proj.left
      b.torsor.proj.left a.torsor.schemeAct a.torsor.schemeAct_proj b.torsor.schemeAct
      b.torsor.schemeAct_proj V (totalMap C.hom φ.base) hg φ.map.hom.left hq he := by
  have key : ∀ (g : (C ⊗ a.base).left ⟶ (C ⊗ b.base).left) (e : (C ◁ φ.base).left = g),
      ∃ hg hq he, (Scheme.Modules.pullbackCongr e).inv.app _ ≫
        ((Scheme.Modules.pullbackPushforwardAdjunction (C ◁ φ.base).left).homEquiv _ _).symm
          ((associatedBundleComparison (C ⊗ b.base).hom (C ⊗ a.base).hom b.torsor.proj.left
            a.torsor.proj.left b.torsor.schemeAct b.torsor.schemeAct_proj a.torsor.schemeAct
            a.torsor.schemeAct_proj (C ◁ φ.base).left (Over.w _) φ.map.hom.left
            (congrArg CommaMorphism.left φ.map.isPullback.w) (schemeAct_comp_hom φ)).app V) =
        comparisonHom (C ⊗ a.base).hom (C ⊗ b.base).hom a.torsor.proj.left b.torsor.proj.left
          a.torsor.schemeAct a.torsor.schemeAct_proj b.torsor.schemeAct b.torsor.schemeAct_proj
          V g hg φ.map.hom.left hq he := by
    rintro g rfl
    refine ⟨Over.w _, congrArg CommaMorphism.left φ.map.isPullback.w, schemeAct_comp_hom φ, ?_⟩
    simp [Scheme.Modules.pullbackCongr]
    rfl
  exact key _ (whiskerLeft_left_eq_totalMap φ.base)

/-- Comparisons of associated bundles along arrows compose. -/
theorem associatedBundleMap_comp (V : FDComod.{u, u} k H) (φ : a ⟶ b) (ψ : b ⟶ c) :
    Scheme.Modules.IsPullbackComp (totalMap C.hom φ.base) (totalMap C.hom ψ.base)
      (totalMap_base_comp φ ψ)
      (associatedBundleMap V ψ) (associatedBundleMap V φ) (associatedBundleMap V (φ ≫ ψ)) := by
  obtain ⟨hg₁, hq₁, he₁, h₁⟩ := associatedBundleMap_eq V φ
  obtain ⟨hg₂, hq₂, he₂, h₂⟩ := associatedBundleMap_eq V ψ
  obtain ⟨hg₃, hq₃, he₃, h₃⟩ := associatedBundleMap_eq V (φ ≫ ψ)
  have h := comparisonHom_comp _ _ _ _ _ _ _ a.torsor.schemeAct_proj _ b.torsor.schemeAct_proj _
    c.torsor.schemeAct_proj V _ hg₁ _ hq₁ he₁ _ hg₂ _ hq₂ he₂ _ hg₃ _ hq₃ he₃
    (totalMap_base_comp φ ψ) rfl
  exact h.congr h₂ h₁ h₃

/-- Comparisons of twisted bundles along arrows compose. -/
theorem twistedBundleComparison_comp (V : FDComod.{u, u} k H) (L : C.left.Modules) (φ : a ⟶ b)
    (ψ : b ⟶ c) :
    Scheme.Modules.IsPullbackComp (totalMap C.hom φ.base) (totalMap C.hom ψ.base)
      (totalMap_base_comp φ ψ) (twistedBundleComparison V L ψ) (twistedBundleComparison V L φ)
      (twistedBundleComparison V L (φ ≫ ψ)) := by
  refine Scheme.Modules.IsPullbackComp.congr ?_ (twistedBundleComparison_eq V L ψ)
    (twistedBundleComparison_eq V L φ) (twistedBundleComparison_eq V L (φ ≫ ψ))
  exact tensorPullback_tensorMap_comp (totalMap C.hom φ.base) (totalMap C.hom ψ.base)
    (totalMap_base_comp φ ψ)
    (associatedBundleMap V ψ) _ (associatedBundleMap V φ) _ (associatedBundleMap V (φ ≫ ψ)) _
    (associatedBundleMap_comp V φ ψ)
    (Scheme.Modules.pullbackCompCongrIso_assoc (totalMap C.hom φ.base) (totalMap C.hom ψ.base)
      (pullback.fst C.hom c.base.hom) _ (totalMap_fst ψ.base) (totalMap_fst φ.base)
      (totalMap_fst (φ ≫ ψ).base) L)

end Bun

end ClassicalLanglands
