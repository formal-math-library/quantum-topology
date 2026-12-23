import Canon.Lemmas.BordismPresentation.StringNet.Normal.Sides
import Canon.Lemmas.BordismPresentation.StringNet.Words.Linear

/-!
# Values given by lines on the sides are linear in the value of a face

## Main definitions and results

* `BordismPresentation.StringNets.LinearInFaces`: a function of dual graphs is linear in every
  vertex.
* `BordismPresentation.StringNets.LinearInFaces.sum_sidesValue`: so is its value on lines.
* `BordismPresentation.StringNets.sum_sidesClass_of_face`: the case of the class.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous
open _root_.BordismPresentation.StringNet (lineObj opposite oppositeLine castLine)

universe w z v u t

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] {D V E F : Type t} [Finite D]
  {M : CombinatorialMapB D V E F} {o : _root_.StringNet.Orientation M}

section Values

variable {N : Type z} [AddCommGroup N] [Module k N] {base : F → D} {U : F → C}

/-- A function of the graphs with one strand across every edge and one vertex with the source `U f`
in every face is linear in the colour of every vertex. -/
def LinearInFaces
    (cls : ∀ X : E → C, (∀ f, U f ⟶ _root_.StringNet.boundaryWord M o base X f) → N) : Prop :=
  ∀ ⦃X : E → C⦄ ⦃n : ℕ⦄ (a : Fin n → k)
    (ψ : Fin n → ∀ f, U f ⟶ _root_.StringNet.boundaryWord M o base X f) (f₀ : F),
    (∀ i j f, f ≠ f₀ → ψ i f = ψ j f) → ∑ i, a i • ψ i f₀ = 0 → ∑ i, a i • cls X (ψ i) = 0

variable {k} [PivotalCategoryB C]
  {cls : ∀ X : E → C, (∀ f, U f ⟶ _root_.StringNet.boundaryWord M o base X f) → N}
  {T B : E → List (C × Bool)} {n : ℕ} (a : Fin n → k)

/-- The value on lines along the sides is linear in the value of a face. -/
theorem LinearInFaces.sum_sidesValue (hcls : LinearInFaces k cls)
    (c : ∀ e, 𝟙_ C ⟶ lineObj (oppositeLine (B e) ++ oppositeLine (T e)))
    (φ : Fin n → ∀ f, U f ⟶ lineObj ((_root_.StringNet.walk M (base f)).flatMap (sideWord o T B)))
    (f₀ : F) (hφ : ∀ i j f, f ≠ f₀ → φ i f = φ j f) (h0 : ∑ i, a i • φ i f₀ = 0) :
    ∑ i, a i • sidesValue o cls T B c (φ i) = 0 := by
  refine hcls a _ f₀ (fun i j f hf => ?_) ?_
  · rw [hφ i j f hf]
  · simp only [← Linear.smul_comp, ← Preadditive.sum_comp, h0, Limits.zero_comp]

end Values

variable [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C]
  (base : {b : F → D // ∀ f, M.face (b f) = f}) {T B : E → List (C × Bool)} {n : ℕ} (a : Fin n → k)

/-- Linearity in the value of a face. -/
theorem sum_sidesClass_of_face (c : ∀ e, 𝟙_ C ⟶ lineObj (oppositeLine (B e) ++ oppositeLine (T e)))
    (φ : Fin n → ∀ f, 𝟙_ C ⟶
      lineObj ((_root_.StringNet.walk M (base.1 f)).flatMap (sideWord o T B)))
    (f₀ : F) (hφ : ∀ i j f, f ≠ f₀ → φ i f = φ j f) (h0 : ∑ i, a i • φ i f₀ = 0) :
    ∑ i, a i • sidesClass o k base.1 T B c (φ i) = 0 :=
  LinearInFaces.sum_sidesValue (cls := _root_.StringNet.mk k M o base.1) a
    (fun _ _ a ψ f h h0 => _root_.StringNet.sum_smul_mk_eq_zero f a ψ h h0) c φ f₀ hφ h0

end BordismPresentation.StringNets
