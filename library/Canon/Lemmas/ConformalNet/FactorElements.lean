/-
Elements of the factors of an algebra identified with a tensor product.
-/
import Canon.ConformalNet.SectorTensor
import Canon.Lemmas.ConformalNet.ActionCoe
import Canon.Lemmas.ConformalNet.ElementMap
import Canon.Lemmas.ConformalNet.TensorDefect
import Canon.Lemmas.VonNeumann.ElementFunctions

/-!
# Elements of the factors of a tensor product

A map `e` from an algebra into a spatial tensor product says which elements of the algebra belong to
the first and which to the second factor. Maps that respect this relation act on the factors, and
two oriented homomorphisms that act equally on both factors are equal. Statements made with these
relations are free of the instances of the algebras of operators.

## Main definitions and results

* `ConformalNet.IsLeftElement`, `ConformalNet.IsRightElement`: an element is one of a factor.
* `ConformalNet.ActsOnFactors`: a map acts factor by factor.
* `ConformalNet.natural_of_factors`: a square of homomorphisms commutes if it does on both factors.
* `ConformalNet.RepresentsFactors`: a representation on a tensor product of spaces acts factor by
  factor.
* `ConformalNet.Sector.IsTensor.representsFactors`: so do the actions of a tensor product of
  sectors.
-/

open VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor

noncomputable section

namespace ConformalNet

attribute [local instance 2000] homFunCoe normalFunCoe
attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

section Elements

variable {M N R M₁ N₁ R₁ S S₁ : VonNeumannAlgCat.{0}}
  {e : NormalStarAlgHom R.alg (spatialTensor M.alg N.alg)}
  {e₁ : NormalStarAlgHom R₁.alg (spatialTensor M₁.alg N₁.alg)}

/-- Through `e`, the element `z` is the element `x` of the first factor. -/
def IsLeftElement (e : NormalStarAlgHom R.alg (spatialTensor M.alg N.alg)) (z : R.Elements)
    (x : M.Elements) : Prop :=
  e z = leftFactor _ x

/-- Through `e`, the element `z` is the element `y` of the second factor. -/
def IsRightElement (e : NormalStarAlgHom R.alg (spatialTensor M.alg N.alg)) (z : R.Elements)
    (y : N.Elements) : Prop :=
  e z = rightFactor _ y

/-- The map `m` between two algebras identified with tensor products **acts on the factors** as `μ`
and `ν`. -/
abbrev ActsOnFactors (e : NormalStarAlgHom R.alg (spatialTensor M.alg N.alg))
    (e₁ : NormalStarAlgHom R₁.alg (spatialTensor M₁.alg N₁.alg)) (m : R.Elements → R₁.Elements)
    (μ : M.Elements → M₁.Elements) (ν : N.Elements → N₁.Elements) : Prop :=
  (∀ z x, IsLeftElement e z x → IsLeftElement e₁ (m z) (μ x)) ∧
    ∀ z y, IsRightElement e z y → IsRightElement e₁ (m z) (ν y)

/-- A homomorphism into a tensor product lifts to an algebra identified with it. -/
theorem exists_lift (he : Function.Bijective e.toStarAlgHom)
    (F : NormalStarAlgHom S.alg (spatialTensor M.alg N.alg)) :
    ∃ Φ : NormalStarAlgHom S.alg R.alg,
      (Function.Bijective F.toStarAlgHom → Function.Bijective Φ.toStarAlgHom) ∧
        (∀ z x, IsLeftElement F z x → IsLeftElement e (Φ z) x) ∧
          ∀ z y, IsRightElement F z y → IsRightElement e (Φ z) y := by
  obtain ⟨ι, hι, hι'⟩ := e.exists_inverse he
  have h : ∀ w, e (ι w) = w := fun w => congrArg (fun f => f w) hι'
  have hb : Function.Bijective ι.toStarAlgHom :=
    ⟨Function.LeftInverse.injective h, fun z => ⟨e z, congrArg (fun f => f z) hι⟩⟩
  exact ⟨ι.comp F, hb.comp, fun z x hz => (h _).trans hz, fun z y hz => (h _).trans hz⟩

/-- Every element of the first factor comes from the algebra. -/
theorem exists_leftElement (he : Function.Bijective e.toStarAlgHom) (x : M.Elements) :
    ∃ z, IsLeftElement e z x :=
  he.2 (leftFactor N.alg x)

/-- Every element of the second factor comes from the algebra. -/
theorem exists_rightElement (he : Function.Bijective e.toStarAlgHom) (y : N.Elements) :
    ∃ z, IsRightElement e z y :=
  he.2 (rightFactor M.alg y)

/-- It comes from one element only. -/
theorem IsLeftElement.eq {z z' : R.Elements} {x : M.Elements} (h : IsLeftElement e z x)
    (h' : IsLeftElement e z' x) (he : Function.Bijective e.toStarAlgHom) : z = z' :=
  he.1 (h.trans h'.symm)

/-- It comes from one element only. -/
theorem IsRightElement.eq {z z' : R.Elements} {y : N.Elements} (h : IsRightElement e z y)
    (h' : IsRightElement e z' y) (he : Function.Bijective e.toStarAlgHom) : z = z' :=
  he.1 (h.trans h'.symm)

/-- Oriented homomorphisms out of a tensor product are equal if they agree on both factors. -/
theorem IsOrientedHom.ext_of_factors {p : Prop} {m m' : R.Elements →ₗ[ℂ] S.Elements}
    (hm : IsOrientedHom p m) (he : Function.Bijective e.toStarAlgHom) (hm' : IsOrientedHom p m')
    (hl : ∀ z x, IsLeftElement e z x → m z = m' z)
    (hr : ∀ z y, IsRightElement e z y → m z = m' z) : m = m' :=
  hm.ext_of_tensor hm' e he hl hr

/-- Normal homomorphisms with the same values are equal. -/
theorem hom_ext {Φ Ψ : NormalStarAlgHom R.alg R₁.alg}
    (h : ∀ z, Φ z = Ψ z) : Φ = Ψ :=
  NormalStarAlgHom.ext h

/-- Normal homomorphisms out of a tensor product are equal if they agree on both factors. -/
theorem hom_eq_of_factors (he : Function.Bijective e.toStarAlgHom)
    {Φ Ψ : NormalStarAlgHom R.alg S.alg} (hl : ∀ z x, IsLeftElement e z x → Φ z = Ψ z)
    (hr : ∀ z y, IsRightElement e z y → Φ z = Ψ z) : Φ = Ψ := by
  obtain ⟨f, hf, hΦ⟩ := exists_isOrientedHom_eq Φ
  obtain ⟨g, hg, hΨ⟩ := exists_isOrientedHom_eq Ψ
  have h := hf.ext_of_factors he hg
    (fun z x hz => (hΦ z).symm.trans ((hl z x hz).trans (hΨ z)))
    fun z y hz => (hΦ z).symm.trans ((hr z y hz).trans (hΨ z))
  exact hom_ext fun z => (hΦ z).trans ((LinearMap.congr_fun h z).trans (hΨ z).symm)

/-- Both composites around a square of homomorphisms are linear and preserve the orientation alike
if the two sides do. -/
theorem exists_composites {p : Prop} {m : R.Elements →ₗ[ℂ] S.Elements}
    {m' : R₁.Elements →ₗ[ℂ] S₁.Elements} (hm : IsOrientedHom p m) (hm' : IsOrientedHom p m')
    (Φ : NormalStarAlgHom S.alg S₁.alg) (Φ' : NormalStarAlgHom R.alg R₁.alg) :
    ∃ F G : R.Elements →ₗ[ℂ] S₁.Elements, IsOrientedHom p F ∧ IsOrientedHom p G ∧
      (∀ z, Φ (m z) = F z) ∧ ∀ z, m' (Φ' z) = G z := by
  obtain ⟨f, hf, hΦ⟩ := exists_isOrientedHom_eq Φ
  obtain ⟨g, hg, hΦ'⟩ := exists_isOrientedHom_eq Φ'
  exact ⟨f ∘ₗ m, m' ∘ₗ g, hf.comp hm ⟨fun h => iff_of_true True.intro h, fun h => h.1 True.intro⟩,
    hm'.comp hg ⟨fun h => iff_of_true h True.intro, fun h => h.2 True.intro⟩,
    fun z => hΦ _, fun z => congrArg m' (hΦ' z)⟩

/-- **A square of homomorphisms commutes if it does so on both factors.** -/
theorem natural_of_factors {p : Prop} (he : Function.Bijective e.toStarAlgHom)
    {m : R.Elements →ₗ[ℂ] S.Elements} {m' : R₁.Elements →ₗ[ℂ] S₁.Elements} (hm : IsOrientedHom p m)
    (hm' : IsOrientedHom p m') {Φ : NormalStarAlgHom S.alg S₁.alg}
    {Φ' : NormalStarAlgHom R.alg R₁.alg} (hl : ∀ z x, IsLeftElement e z x → Φ (m z) = m' (Φ' z))
    (hr : ∀ z y, IsRightElement e z y → Φ (m z) = m' (Φ' z)) (z : R.Elements) :
    Φ (m z) = m' (Φ' z) := by
  obtain ⟨F, G, hF, hG, hF', hG'⟩ := exists_composites hm hm' Φ Φ'
  have h := hF.ext_of_factors he hG
    (fun z x hz => (hF' z).symm.trans ((hl z x hz).trans (hG' z)))
    fun z y hz => (hF' z).symm.trans ((hr z y hz).trans (hG' z))
  exact (hF' z).trans ((LinearMap.congr_fun h z).trans (hG' z).symm)

end Elements

section Representations

variable {M N R : VonNeumannAlgCat.{0}} {H K X : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

/-- The operators `f` on a space identified with a tensor product are `π` on the first factor of the
algebra and `θ` on the second. -/
abbrev OperatesOnFactors (e : NormalStarAlgHom R.alg (spatialTensor M.alg N.alg))
    (U : X ≃ₗᵢ[ℂ] HilbertTensor H K) (f : R.Elements → (X →L[ℂ] X))
    (π : M.Elements → (H →L[ℂ] H)) (θ : N.Elements → (K →L[ℂ] K)) : Prop :=
  ∀ z v, (∀ x, e z = leftFactor _ x → U (f z v) = leftAmp (π x) (U v)) ∧
    ∀ y, e z = rightFactor _ y → U (f z v) = rightAmp (θ y) (U v)

/-- The representation `f` on a space identified with a tensor product is given on the first factor
of the algebra by `π` and on the second by `θ`. -/
def RepresentsFactors (e : NormalStarAlgHom R.alg (spatialTensor M.alg N.alg))
    (U : X ≃ₗᵢ[ℂ] HilbertTensor H K) (f : ActionOn R X)
    (π : ActionOn M H) (θ : ActionOn N K) : Prop :=
  OperatesOnFactors e U f π θ

/-- The operator `c` carries the representation `f` to the representation `f'` along `Φ`. -/
def Intertwines {S : VonNeumannAlgCat.{0}} (Φ : NormalStarAlgHom R.alg S.alg) (c : X →L[ℂ] H)
    (f : ActionOn R X) (f' : ActionOn S H) : Prop :=
  ∀ z, c ∘L f z = f' (Φ z) ∘L c

/-- A representation is normal. -/
def IsNormalRep (f : ActionOn R X) : Prop :=
  IsNormalMap fun z => f z

end Representations

variable {A A' B B' P Q : Net} {τ : Net.TensorProduct A A' P} {σ : Net.TensorProduct B B' Q}
  {D E : BicolouredNet A B} {D' E' : BicolouredNet A' B'} {F G : BicolouredNet P Q}
  {φ : BicolouredNet.TensorProduct τ σ D D' F} {ψ : BicolouredNet.TensorProduct τ σ E E' G}
  {H : Sector D E} {K : Sector D' E'} {L : Sector F G}
  {U : L.space ≃ₗᵢ[ℂ] HilbertTensor H.space K.space}

/-- The actions of a tensor product of sectors act factor by factor. -/
theorem Sector.IsTensor.representsFactors (h : Sector.IsTensor φ ψ H K L U) :
    (∀ J h, RepresentsFactors (τ.iso J) U (L.white J h) (H.white J h) (K.white J h)) ∧
      (∀ J h, RepresentsFactors (σ.iso J) U (L.black J h) (H.black J h) (K.black J h)) ∧
      (∀ I h, RepresentsFactors (φ.iso I) U (L.upper I h) (H.upper I h) (K.upper I h)) ∧
      ∀ I h, RepresentsFactors (ψ.iso I) U (L.lower I h) (H.lower I h) (K.lower I h) :=
  h

end ConformalNet
