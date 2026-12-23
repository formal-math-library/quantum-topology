/-
Fusions of defects from maps whose laws have names.
-/
import Canon.Lemmas.ConformalNet.ActionLaws
import Canon.Lemmas.ConformalNet.Dual.PartMaps
import Canon.Lemmas.VonNeumann.SpatialTensor.Normal

/-!
# Fusions of defects from their maps

A fusion of two defects consists of two families of maps with several laws, and of a realisation on
a gluing of vacuum sectors. Here a fusion is put together from laws that have names, so that what
builds one need not write them out.

## Main definitions and results

* `ConformalNet.Sector.Gluing.IsRealisation`: an algebra acts faithfully on a gluing, and two others
  act in it, each through one of the two sectors.
* `ConformalNet.BicolouredNet.AreGenerating`, `ConformalNet.BicolouredNet.AreRealised`: the laws of
  the two families of maps together.
* `ConformalNet.BicolouredNet.Fusion.ofMaps`: the fusion of two families of maps.
* `ConformalNet.isGeneratedBy_comp`: images that generate still do so after an isomorphism.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance 2000] homFunCoe normalFunCoe
attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instElementsSemiring instElementsAlgebra

open BiInterval (standard isUpper_leftPart isUpper_rightPart)

variable {A B C : Net} {M N P : VonNeumannAlgCat.{0}}

/-- The algebra `N` acts faithfully on a gluing of `H` and `K`; in it `M` acts through `H`, and `P`
through `K`. -/
def Sector.Gluing.IsRealisation {D₁ E₁ : BicolouredNet A B} {D₂ E₂ : BicolouredNet B C}
    {H : Sector D₁ E₁} {K : Sector D₂ E₂} (G : Gluing H K)
    (ρ : M.Elements →⋆ₐ[ℂ] (H.space →L[ℂ] H.space)) (σ : P.Elements →⋆ₐ[ℂ] (K.space →L[ℂ] K.space))
    (π : N.Elements →⋆ₐ[ℂ] (G.space →L[ℂ] G.space)) (a : NormalStarAlgHom M.alg N.alg)
    (b : NormalStarAlgHom P.alg N.alg) : Prop :=
  Function.Injective π ∧ IsNormalAction π ∧ (∀ x, G.ActsOnFirst (ρ x) (π (a x))) ∧
    ∀ y, G.ActsOnSecond (σ y) (π (b y))

/-- Images that generate an algebra still do so after an isomorphism. -/
theorem isGeneratedBy_comp {M' N' P' : VonNeumannAlgCat.{0}} {a : NormalStarAlgHom M.alg N.alg}
    {b : NormalStarAlgHom P.alg N.alg}
    (h : N.alg.IsGeneratedBy (Set.range (fun x => (a x).1) ∪ Set.range fun y => (b y).1))
    {κ : NormalStarAlgHom N.alg N'.alg} (hκ : Function.Bijective fun x => κ x)
    {δ : NormalStarAlgHom M'.alg M.alg} (hδ : Function.Surjective fun x => δ x)
    {ε : NormalStarAlgHom P'.alg P.alg} (hε : Function.Surjective fun x => ε x) :
    N'.alg.IsGeneratedBy (Set.range (fun x => ((κ.comp (a.comp δ)) x).1) ∪
      Set.range fun y => ((κ.comp (b.comp ε)) y).1) := by
  obtain ⟨hsub, hmin⟩ := h
  refine ⟨?_, fun R hR y hy => ?_⟩
  · rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩) <;> exact Subtype.prop _
  · obtain ⟨x, hx⟩ := hκ.2 ⟨y, hy⟩
    rw [show y = (κ x).1 from (congrArg Subtype.val hx).symm]
    refine IsNormalMap.apply_mem_of_generators (hmin (subset_generated _)) κ.rep κ.isNormalMap_rep R
      ?_ x
    rintro s (⟨z, rfl⟩ | ⟨z, rfl⟩)
    · obtain ⟨z, rfl⟩ := hδ z
      exact ⟨a (δ z), rfl, hR (Or.inl ⟨z, rfl⟩)⟩
    · obtain ⟨z, rfl⟩ := hε z
      exact ⟨b (ε z), rfl, hR (Or.inr ⟨z, rfl⟩)⟩

namespace BicolouredNet

variable {D : BicolouredNet A B} {E : BicolouredNet B C} {F : BicolouredNet A C}

/-- Two families of maps whose images generate. -/
def AreGenerating (ι : ∀ I : BiInterval, NormalStarAlgHom (D.alg I.leftPart).alg (F.alg I).alg)
    (κ : ∀ I : BiInterval, NormalStarAlgHom (E.alg I.rightPart).alg (F.alg I).alg) : Prop :=
  ∀ I, (F.alg I).alg.IsGeneratedBy
    (Set.range (fun x => (ι I x).1) ∪ Set.range fun y => (κ I y).1)

/-- Two maps that have a realisation on a gluing of vacuum sectors. -/
def AreRealised (a : NormalStarAlgHom (D.alg standard.leftPart).alg M.alg)
    (b : NormalStarAlgHom (E.alg standard.rightPart).alg M.alg) : Prop :=
  ∃ (H : Sector D D) (K : Sector E E), H.IsVacuum ∧ K.IsVacuum ∧ ∃ (G : Sector.Gluing H K)
    (π : M.Elements →⋆ₐ[ℂ] (G.space →L[ℂ] G.space)),
      G.IsRealisation (H.upper _ isUpper_leftPart) (K.upper _ isUpper_rightPart) π a b

namespace Fusion

/-- The fusion that two families of maps give. -/
def ofMaps (ι : ∀ I : BiInterval, NormalStarAlgHom (D.alg I.leftPart).alg (F.alg I).alg)
    (κ : ∀ I : BiInterval, NormalStarAlgHom (E.alg I.rightPart).alg (F.alg I).alg)
    (hι : IsLeftNatural ι) (hκ : IsRightNatural κ) (hw : IsLeftWhite ι) (hb : IsRightBlack κ)
    (hg : AreGenerating ι κ) (hr : AreRealised (ι standard) (κ standard)) : Fusion D E F where
  left := ι
  right := κ
  left_natural := hι
  right_natural := hκ
  left_white := hw
  right_black := hb
  generate := hg
  realised := hr

variable (φ : Fusion D E F)

/-- The maps of the first defect are natural. -/
theorem isLeftNatural : IsLeftNatural φ.left := φ.left_natural

/-- The maps of the second defect are natural. -/
theorem isRightNatural : IsRightNatural φ.right := φ.right_natural

/-- White intervals act through the first defect. -/
theorem isLeftWhite : IsLeftWhite φ.left := φ.left_white

/-- Black intervals act through the second defect. -/
theorem isRightBlack : IsRightBlack φ.right := φ.right_black

/-- The images of the maps of a fusion generate. -/
theorem areGenerating : AreGenerating φ.left φ.right := φ.generate

/-- A fusion is realised on a gluing of vacuum sectors. -/
theorem areRealised : AreRealised (φ.left standard) (φ.right standard) := φ.realised

end Fusion

end BicolouredNet

end ConformalNet
