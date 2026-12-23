import Canon.AlgebraicTopology.Spectrum.Symmetric.LevelEquivalence
import Canon.AlgebraicTopology.Spectrum.Symmetric.Sequence
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Monoidal.CommMon_
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.CategoryTheory.Pi.Basic

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Limits

universe u

namespace CategoryTheory
variable (C : Type*) [Category C] [MonoidalCategory C]
/-- The tensor algebra (free monoid) `T : C → Mon(C)`, left adjoint to the forgetful functor; in a
cocomplete symmetric monoidal `C` it is `T(X) = 𝟙 ⨿ X ⨿ X^⊗2 ⨿ ⋯` with concatenation.
See more: Hovey–Shipley–Smith, Symmetric spectra, §4.4, unnumbered, p. 45, prose.
Catalogue: ht-con-tensor-algebra. -/
noncomputable def Mon.tensorAlgebra [(Mon.forget C).IsRightAdjoint] : C ⥤ Mon C :=
  (Mon.forget C).leftAdjoint

/-- The symmetric algebra (free commutative monoid) functor `C ⥤ CommMon C`, defined as the left
adjoint of the forgetful functor; with small colimits preserved by `⊗` it is `∐ₙ (C^⊗n)_Σₙ`.
See more: Lurie, Higher Algebra, §3.1, unnumbered.
See more: Hovey–Shipley–Smith, Symmetric spectra, §4.4, unnumbered, p. 45, prose.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Remark 9.9.6.
Catalogue: ht-con-symmetric-algebra. -/
noncomputable def CommMon.symmetricAlgebra [BraidedCategory C] [(CommMon.forget C).IsRightAdjoint] :
    C ⥤ CommMon C := (CommMon.forget C).leftAdjoint
end CategoryTheory

namespace SymmetricSequence
variable (M : Type*) [Category M]
/-- The forgetful functor `U : S^Σ_∗ → S^N_∗` from symmetric sequences to sequences,
`X ↦ (Xₙ)ₙ`, forgetting each `Σₙ`-action: `Evₙ` (`SymmetricSequence.eval`) in level `n`.
See more: Hovey–Shipley–Smith, Symmetric spectra, §4.4, unnumbered, p. 46, prose.
Catalogue: ht-con-left-adjoint-of-the-forgetful-functor-from-symmetric-to-non. -/
def forget : SymmetricSequence M ⥤ (ℕ → M) :=
  Functor.pi' fun n => eval M n

/-- `G : S^N_∗ → S^Σ_∗`, `GX = ⋁ₙ GₙXₙ` with `Gₙ = SymmetricSequence.free` the left adjoint of
`Evₙ`: level `n` of `GX` is `(Σₙ)₊ ∧ Xₙ = ∐_{Σₙ} Xₙ`, `Σₙ` permuting the summands by left
translation (the summands `(GₘXₘ)ₙ`, `m ≠ n`, are initial).
See more: Hovey–Shipley–Smith, Symmetric spectra, §4.4, unnumbered, p. 46, prose.
Catalogue: ht-con-left-adjoint-of-the-forgetful-functor-from-symmetric-to-non. -/
noncomputable def freeOfSequence [HasCoproducts.{0} M] : (ℕ → M) ⥤ SymmetricSequence M where
  obj X := ∐ fun n => (free M n).obj (X n)
  map f := Limits.Sigma.map fun n => (free M n).map (f n)
  map_id X := Limits.Sigma.hom_ext _ _ fun n => by
    rw [Limits.Sigma.ι_map, Category.comp_id]
    exact ((free M n).map_id (X n)).symm ▸ Category.id_comp _
  map_comp f g := Limits.Sigma.hom_ext _ _ fun n => by
    simp only [Pi.comp_apply, Functor.map_comp, Limits.Sigma.ι_map, Limits.Sigma.ι_map_assoc,
      Category.assoc]
end SymmetricSequence

namespace SSet
/-- The inclusion `(K ⊗ ∂Δ[1]) ⨿ (∗ ⊗ Δ[1]) → K ⊗ Δ[1]` of the part collapsed in `K ∧ S¹`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 4.3.5.
Catalogue: ht-def-shifted-free-non-symmetric-spectrum-functor. -/
noncomputable def circleCollapse (K : SSet.{u}) (k : 𝟙_ SSet.{u} ⟶ K) :
    (K ⊗ (∂Δ[1] : SSet.{u})) ⨿ (𝟙_ SSet.{u} ⊗ Δ[1]) ⟶ K ⊗ Δ[1] :=
  coprod.desc (K ◁ (∂Δ[1]).ι) (k ▷ Δ[1])

/-- `K ↦ K ∧ S¹`, the pushout of `circleCollapse` along `→ ∗`, pointed at the collapsed point.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 4.3.5.
Catalogue: ht-def-shifted-free-non-symmetric-spectrum-functor. -/
noncomputable def smashCircle : Under (𝟙_ SSet.{u}) ⥤ Under (𝟙_ SSet.{u}) where
  obj K := Under.mk (pushout.inr (circleCollapse K.right K.hom) (toUnit _))
  map {K L} f := Under.homMk (pushout.map _ _ _ _ (f.right ▷ Δ[1]) (𝟙 _)
      (coprod.map (f.right ▷ _) (𝟙 _)) (by
        apply coprod.hom_ext
        · simp only [circleCollapse, coprod.inl_desc_assoc, coprod.inl_map_assoc, coprod.inl_desc]
          exact whisker_exchange _ _
        · simp only [circleCollapse, coprod.inr_desc_assoc, coprod.inr_map_assoc, coprod.inr_desc,
            Category.id_comp]
          rw [← comp_whiskerRight, Under.w f]) (toUnit_unique _ _))
      ((pushout.inr_desc _ _ _).trans (Category.id_comp _))
  map_id K := Under.UnderMorphism.ext (pushout.hom_ext
    (by erw [pushout.inl_desc]
        simp only [Under.mk_right, Under.id_right, id_whiskerRight, Category.id_comp,
          Category.comp_id])
    (by erw [pushout.inr_desc]
        simp only [Under.mk_right, Category.id_comp, Under.id_right, Category.comp_id]))
  map_comp f g := Under.UnderMorphism.ext (pushout.hom_ext
    (by erw [pushout.inl_desc, pushout.inl_desc_assoc]; simp only [Category.assoc]
        erw [pushout.inl_desc]
        simp only [Under.mk_right, Under.comp_right, comp_whiskerRight, Category.assoc])
    (by erw [pushout.inr_desc, pushout.inr_desc_assoc]; simp only [Category.id_comp]
        erw [pushout.inr_desc]; simp only [Under.mk_right, Category.id_comp]))

/-- `K ↦ Sʲ ∧ K`, the `j`-fold iterate of `smashCircle`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 4.3.5.
Catalogue: ht-def-shifted-free-non-symmetric-spectrum-functor. -/
noncomputable def smashSphere (j : ℕ) : Under (𝟙_ SSet.{u}) ⥤ Under (𝟙_ SSet.{u}) :=
  match j with
  | 0 => Functor.id _
  | j + 1 => smashSphere j ⋙ smashCircle

namespace Spectrum
/-- The suspension spectrum `Σ^∞K = Fe₀K`: level `j` is `Sʲ ∧ K`, `σⱼ` the pushout inclusion.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 4.3.5.
Catalogue: ht-def-shifted-free-non-symmetric-spectrum-functor. -/
noncomputable def suspensionSpectrum : Under (𝟙_ SSet.{u}) ⥤ Spectrum.{u} where
  obj K :=
    { X := fun j => ((smashSphere j).obj K).right
      base := fun j => ((smashSphere j).obj K).hom
      σ := fun j => pushout.inl (circleCollapse ((smashSphere j).obj K).right
        ((smashSphere j).obj K).hom) (toUnit _)
      σ_base := fun j => by
        have h := coprod.inr ≫= pushout.condition
          (f := circleCollapse ((smashSphere j).obj K).right ((smashSphere j).obj K).hom)
          (g := toUnit _)
        simp only [circleCollapse] at h; erw [coprod.inr_desc_assoc] at h
        exact h.trans (by rw [← Category.assoc, comp_toUnit]; rfl)
      σ_boundary := fun j => by
        have h := coprod.inl ≫= pushout.condition
          (f := circleCollapse ((smashSphere j).obj K).right ((smashSphere j).obj K).hom)
          (g := toUnit _)
        simp only [circleCollapse] at h; erw [coprod.inl_desc_assoc] at h
        exact h.trans (by rw [← Category.assoc, comp_toUnit]; rfl) }
  map f :=
    { app := fun j => ((smashSphere j).map f).right
      base := fun j => Under.w ((smashSphere j).map f)
      σ := fun j => pushout.inl_desc _ _ _ }
  map_id K := Hom.ext (funext fun j => congrArg Under.Hom.right ((smashSphere j).map_id K))
  map_comp f g := Hom.ext (funext fun j => congrArg Under.Hom.right ((smashSphere j).map_comp f g))

/-- The level shift `E ↦ E[1]`: `E[1]₀ = ∗`, `E[1]ₘ₊₁ = Eₘ`, `σ₀` the basepoint map.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 4.3.5.
Catalogue: ht-def-shifted-free-non-symmetric-spectrum-functor. -/
def levelShift : Spectrum.{u} ⥤ Spectrum.{u} where
  obj E :=
    { X := fun m => match m with
        | 0 => 𝟙_ SSet.{u}
        | m + 1 => E.X m
      base := fun m => match m with
        | 0 => 𝟙 _
        | m + 1 => E.base m
      σ := fun m => match m with
        | 0 => toUnit _ ≫ E.base 0
        | m + 1 => E.σ m
      σ_base := fun m => match m with
        | 0 => by dsimp only; rw [← Category.assoc, comp_toUnit]
        | m + 1 => E.σ_base m
      σ_boundary := fun m => match m with
        | 0 => by dsimp only; rw [← Category.assoc, comp_toUnit]
        | m + 1 => E.σ_boundary m }
  map {E F} f :=
    { app := fun m => match m with
        | 0 => 𝟙 _
        | m + 1 => Hom.app f m
      base := fun m => match m with
        | 0 => Category.comp_id _
        | m + 1 => Hom.base f m
      σ := fun m => match m with
        | 0 => by
          dsimp only
          simp only [Category.assoc, Hom.base f, id_whiskerRight, comp_toUnit_assoc]
        | m + 1 => Hom.σ f m }
  map_id E := Hom.ext (funext fun m => by cases m <;> rfl)
  map_comp f g := Hom.ext (funext fun m => by cases m <;> rfl)

/-- The shifted free spectrum `Fe_n : S∗ → Sp^N`, `(Fe_n K)ₘ = S^{m-n} ∧ K` for `m ≥ n` and `∗`
for `m < n`; `Fe₀ = Σ^∞`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 4.3.5.
Catalogue: ht-def-shifted-free-non-symmetric-spectrum-functor. -/
noncomputable def shiftedFree (n : ℕ) : Under (𝟙_ SSet.{u}) ⥤ Spectrum.{u} :=
  match n with
  | 0 => suspensionSpectrum
  | n + 1 => shiftedFree n ⋙ levelShift

/-- `X ∈ Sp^N` is strictly bounded below if for some `n` every `σₘ`, `m ≥ n`, induces an
isomorphism `Xₘ ∧ S¹ ≅ Xₘ₊₁`: the square collapsing `circleCollapse` to `∗` is a pushout.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 4.3.9.
Catalogue: ht-def-strictly-bounded-below-spectrum. -/
def IsStrictlyBoundedBelow (X : Spectrum.{u}) : Prop :=
  ∃ n, ∀ m ≥ n, IsPushout (circleCollapse (X.X m) (X.base m)) (toUnit _) (X.σ m) (X.base (m + 1))

/-- `V : Sp^N → Sp^Σ`, the left adjoint of `U`, given that `U` is a right adjoint; HSS construct it
as `V(X) = S ⊗_{T(G₁S¹)} GX`.
See more: Hovey–Shipley–Smith, Symmetric spectra, §4.4, unnumbered, p. 46 (Description of V).
Catalogue: ht-con-construction-of-the-left-adjoint-v-of-the-forgetful-functor. -/
noncomputable def symmetrization [SSet.SymmetricSpectrum.underlying.{u}.IsRightAdjoint] :
    Spectrum.{u} ⥤ SSet.SymmetricSpectrum.{u} :=
  SSet.SymmetricSpectrum.underlying.leftAdjoint
end Spectrum

namespace SymmetricSpectrum
/-- The injective cofibrations of `Sp^Σ`: the level cofibrations, levelwise monomorphisms.
See more: Hovey–Shipley–Smith, Symmetric spectra, §5.3, unnumbered ('We mention as well...').
Catalogue: ht-con-injective-model-structure. -/
def injectiveCofibrations : MorphismProperty SSet.SymmetricSpectrum.{u} :=
  fun _ _ f => ∀ n, Mono (Hom.app f n)

/-- The injective stable fibrations: the right lifting class of the injective cofibrations that are
stable equivalences. With these and the stable equivalences, the injective stable model structure.
See more: Hovey–Shipley–Smith, Symmetric spectra, §5.3, unnumbered ('We mention as well...').
Catalogue: ht-con-injective-model-structure. -/
def injectiveStableFibrations : MorphismProperty SSet.SymmetricSpectrum.{u} :=
  (injectiveCofibrations ⊓ fun _ _ f => IsStableEquivalence f).rlp
end SymmetricSpectrum
end SSet
