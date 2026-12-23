import Canon.HigherFusion.FusionTwo.SyllepticCentre.Unit.Slice

/-!
# Pastings that respect triangles

The mates of a pentagon and the two sides of the shuffle equation of a braided monoidal bicategory
are pastings. Formed in the slice over an object, they show that the pasting respects triangles
whenever its faces do.

## Main definitions

* `mateL`, `mateR`, `mateC`: the mates of a pentagon.
* `sideA`, `sideB`: the two sides of the shuffle equation.
* `whole`, `factors`: the two sides of the compatibility of a trivialisation with tensor products.
-/

universe w v u

open CategoryTheory Bicategory Checks.MonoidalBicategory

namespace Supplements.UnitCentre

variable {B : Type u} [Bicategory.{w, v} B] {a b c d e t : B}

section Mates

variable {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₃ : c ⟶ d} {y₁ : a ⟶ e} {y₂ : e ⟶ d}

/-- The mate of a pentagon at its first edges. -/
def mateL (π : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂) {x₁' : b ⟶ a} (κ : 𝟙 b ≅ x₁' ≫ x₁) {y₂' : d ⟶ e}
    (η : 𝟙 e ≅ y₂ ≫ y₂') : x₁' ≫ y₁ ⟶ x₂ ≫ x₃ ≫ y₂' :=
  𝟙 _ ⊗≫ (x₁' ≫ y₁) ◁ η.hom ⊗≫ (x₁' ◁ π.inv) ▷ y₂' ⊗≫ κ.inv ▷ (x₂ ≫ x₃ ≫ y₂') ⊗≫ 𝟙 _

/-- The mate of a pentagon at its last edges. -/
def mateR (π : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂) {y₁' : e ⟶ a} (κ : y₁' ≫ y₁ ≅ 𝟙 e) {x₃' : d ⟶ c}
    (η : 𝟙 c ≅ x₃ ≫ x₃') : y₂ ≫ x₃' ⟶ y₁' ≫ x₁ ≫ x₂ :=
  𝟙 _ ⊗≫ κ.inv ▷ (y₂ ≫ x₃') ⊗≫ (y₁' ◁ π.inv) ▷ x₃' ⊗≫ (y₁' ≫ x₁ ≫ x₂) ◁ η.inv ⊗≫ 𝟙 _

variable {p₁ : a ⟶ t} {p₂ : b ⟶ t} {p₃ : c ⟶ t} {p₄ : d ⟶ t} {p₅ : e ⟶ t} {φ₁ : x₁ ≫ p₂ ≅ p₁}
  {φ₂ : x₂ ≫ p₃ ≅ p₂} {φ₃ : x₃ ≫ p₄ ≅ p₃} {ψ₁ : y₁ ≫ p₅ ≅ p₁} {ψ₂ : y₂ ≫ p₄ ≅ p₅}

/-- The mate of a pentagon at its first edges respects triangles. -/
theorem respects_mateL {π : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂}
    (h : Respects (triComp φ₁ (triComp φ₂ φ₃)) (triComp ψ₁ ψ₂) π.hom) {x₁' : b ⟶ a}
    {φ₁' : x₁' ≫ p₁ ≅ p₂} {κ : 𝟙 b ≅ x₁' ≫ x₁} (hκ : Respects (λ_ p₂) (triComp φ₁' φ₁) κ.hom)
    {y₂' : d ⟶ e} {ψ₂' : y₂' ≫ p₅ ≅ p₄} {η : 𝟙 e ≅ y₂ ≫ y₂'}
    (hη : Respects (λ_ p₅) (triComp ψ₂ ψ₂') η.hom) :
    Respects (triComp φ₁' ψ₁) (triComp φ₂ (triComp φ₃ ψ₂')) (mateL π κ η) :=
  Slice.Hom₂.respects (F := edge φ₁' ≫ edge ψ₁) (G := edge φ₂ ≫ edge φ₃ ≫ edge ψ₂')
    (mateL (iso₃₂ h) (Slice.isoMk (F := 𝟙 _) (G := edge φ₁' ≫ edge φ₁) κ hκ)
      (Slice.isoMk (F := 𝟙 _) (G := edge ψ₂ ≫ edge ψ₂') η hη))

/-- The mate of a pentagon at its last edges respects triangles. -/
theorem respects_mateR {π : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂}
    (h : Respects (triComp φ₁ (triComp φ₂ φ₃)) (triComp ψ₁ ψ₂) π.hom) {y₁' : e ⟶ a}
    {ψ₁' : y₁' ≫ p₁ ≅ p₅} {κ : y₁' ≫ y₁ ≅ 𝟙 e} (hκ : Respects (triComp ψ₁' ψ₁) (λ_ p₅) κ.hom)
    {x₃' : d ⟶ c} {φ₃' : x₃' ≫ p₃ ≅ p₄} {η : 𝟙 c ≅ x₃ ≫ x₃'}
    (hη : Respects (λ_ p₃) (triComp φ₃ φ₃') η.hom) :
    Respects (triComp ψ₂ φ₃') (triComp ψ₁' (triComp φ₁ φ₂)) (mateR π κ η) :=
  Slice.Hom₂.respects (F := edge ψ₂ ≫ edge φ₃') (G := edge ψ₁' ≫ edge φ₁ ≫ edge φ₂)
    (mateR (iso₃₂ h) (Slice.isoMk (F := edge ψ₁' ≫ edge ψ₁) (G := 𝟙 _) κ hκ)
      (Slice.isoMk (F := 𝟙 _) (G := edge φ₃ ≫ edge φ₃') η hη))

end Mates

section Conjugate

/-- The adjunction of an equivalence. -/
def adj {B : Type*} [Bicategory B] {a b : B} (E : a ≌ b) : E.hom ⊣ E.inv where
  unit := E.unit.hom
  counit := E.counit.hom
  left_triangle := E.left_triangle_hom
  right_triangle := E.right_triangle_hom

variable {x₁ : a ≌ b} {x₂ : b ≌ c} {x₃ : c ≌ d} {y₁ : a ≌ e} {y₂ : e ≌ d} {p₁ : a ⟶ t} {p₂ : b ⟶ t}
  {p₃ : c ⟶ t} {p₄ : d ⟶ t} {p₅ : e ⟶ t} {φ₁ : x₁.hom ≫ p₂ ≅ p₁} {φ₂ : x₂.hom ≫ p₃ ≅ p₂}
  {φ₃ : x₃.hom ≫ p₄ ≅ p₃} {ψ₁ : y₁.hom ≫ p₅ ≅ p₁} {ψ₂ : y₂.hom ≫ p₄ ≅ p₅}

/-- The conjugate of a pentagon of equivalences. -/
def mateC (π : x₁.hom ≫ x₂.hom ≫ x₃.hom ≅ y₁.hom ≫ y₂.hom) :
    y₂.inv ≫ y₁.inv ⟶ (x₃.inv ≫ x₂.inv) ≫ x₁.inv :=
  (conjugateIsoEquiv ((adj y₁).comp (adj y₂)) ((adj x₁).comp ((adj x₂).comp (adj x₃))) π).hom

/-- The conjugate of a pentagon of equivalences respects triangles. -/
theorem respects_mateC {π : x₁.hom ≫ x₂.hom ≫ x₃.hom ≅ y₁.hom ≫ y₂.hom}
    (h : Respects (triComp φ₁ (triComp φ₂ φ₃)) (triComp ψ₁ ψ₂) π.hom) :
    Respects (triComp (invTri y₂ ψ₂) (invTri y₁ ψ₁))
      (triComp (triComp (invTri x₃ φ₃) (invTri x₂ φ₂)) (invTri x₁ φ₁)) (mateC π) :=
  Slice.Hom₂.respects (F := edge (invTri y₂ ψ₂) ≫ edge (invTri y₁ ψ₁))
    (G := (edge (invTri x₃ φ₃) ≫ edge (invTri x₂ φ₂)) ≫ edge (invTri x₁ φ₁))
    (mateC (x₁ := sliceEquiv x₁ φ₁) (x₂ := sliceEquiv x₂ φ₂) (x₃ := sliceEquiv x₃ φ₃)
      (y₁ := sliceEquiv y₁ ψ₁) (y₂ := sliceEquiv y₂ ψ₂) (iso₃₂ h))

end Conjugate

/-- Squares side by side respect triangles. -/
theorem respects_pasteNat {a' b' c' : B} {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'} {x : a ⟶ b}
    {x' : a' ⟶ b'} {y : b ⟶ c} {y' : b' ⟶ c'} {n : u ≫ x' ≅ x ≫ v} {m : v ≫ y' ≅ y ≫ w} {p : a ⟶ t}
    {q : b ⟶ t} {r : c ⟶ t} {p' : a' ⟶ t} {q' : b' ⟶ t} {r' : c' ⟶ t} {φu : u ≫ p' ≅ p}
    {φv : v ≫ q' ≅ q} {φw : w ≫ r' ≅ r} {φx : x ≫ q ≅ p} {φx' : x' ≫ q' ≅ p'} {φy : y ≫ r ≅ q}
    {φy' : y' ≫ r' ≅ q'} (hn : Respects (triComp φu φx') (triComp φx φv) n.hom)
    (hm : Respects (triComp φv φy') (triComp φy φw) m.hom) :
    Respects (triComp φu (triComp φx' φy')) (triComp (triComp φx φy) φw) (pasteNat n m).hom :=
  Slice.Hom₂.respects (F := edge φu ≫ edge φx' ≫ edge φy') (G := (edge φx ≫ edge φy) ≫ edge φw)
    (pasteNat (iso₂₂ hn) (iso₂₂ hm)).hom

section Shuffle

variable {v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ v₁₀ v₁₁ v₁₂ v₁₃ : B} {e₁ : v₀ ⟶ v₁} {e₂ : v₁ ⟶ v₂}
  {e₃ : v₂ ⟶ v₃} {e₄ : v₃ ⟶ v₄} {e₅ : v₄ ⟶ v₅} {e₆ : v₀ ⟶ v₆} {e₇ : v₆ ⟶ v₇} {e₈ : v₇ ⟶ v₈}
  {e₉ : v₈ ⟶ v₉} {e₁₀ : v₉ ⟶ v₁₀} {e₁₁ : v₁₀ ⟶ v₁₁} {e₁₂ : v₁₁ ⟶ v₅} {e₁₃ : v₁ ⟶ v₁₂}
  {e₁₄ : v₁₂ ⟶ v₁₃} {e₁₅ : v₁₃ ⟶ v₄} {e₁₆ : v₇ ⟶ v₁₂} {e₁₇ : v₁₃ ⟶ v₁₀}

/-- The side of the shuffle of two objects past two that braids a tensor product at once, for any
faces in a bicategory. -/
def sideA (σ₁ : e₂ ≫ e₃ ≫ e₄ ⟶ e₁₃ ≫ e₁₄ ≫ e₁₅) (σ₂ : e₁ ≫ e₁₃ ⟶ e₆ ≫ e₇ ≫ e₁₆)
    (σ₃ : e₁₅ ≫ e₅ ⟶ e₁₇ ≫ e₁₁ ≫ e₁₂) (σ₄ : e₁₆ ≫ e₁₄ ≫ e₁₇ ⟶ e₈ ≫ e₉ ≫ e₁₀) :
    e₁ ≫ e₂ ≫ e₃ ≫ e₄ ≫ e₅ ⟶ e₆ ≫ e₇ ≫ e₈ ≫ e₉ ≫ e₁₀ ≫ e₁₁ ≫ e₁₂ :=
  𝟙 _ ⊗≫ (e₁ ◁ σ₁) ▷ e₅ ⊗≫
    σ₂ ▷ (e₁₄ ≫ e₁₅ ≫ e₅) ⊗≫
    (e₆ ≫ e₇ ≫ e₁₆ ≫ e₁₄) ◁ σ₃ ⊗≫
    ((e₆ ≫ e₇) ◁ σ₄) ▷ (e₁₁ ≫ e₁₂) ⊗≫ 𝟙 _

variable {v₁₄ v₁₅ v₁₆ v₁₇ v₁₈ v₁₉ v₂₀ v₂₁ v₂₂ v₂₃ v₂₄ v₂₅ v₂₆ v₂₇ v₂₈ v₂₉ : B} {e₁₈ : v₂ ⟶ v₁₄}
  {e₁₉ : v₁₄ ⟶ v₂} {e₂₀ : v₀ ⟶ v₁₅} {e₂₁ : v₁₅ ⟶ v₁₆} {e₂₂ : v₁₆ ⟶ v₁₄} {e₂₃ : v₃ ⟶ v₁₇}
  {e₂₄ : v₁₇ ⟶ v₃} {e₂₅ : v₁₄ ⟶ v₁₈} {e₂₆ : v₁₈ ⟶ v₁₇} {e₂₇ : v₁₇ ⟶ v₁₉} {e₂₈ : v₁₉ ⟶ v₂₀}
  {e₂₉ : v₂₀ ⟶ v₅} {e₃₀ : v₁₈ ⟶ v₂₁} {e₃₁ : v₂₁ ⟶ v₁₉} {e₃₂ : v₁₆ ⟶ v₂₂} {e₃₃ : v₂₂ ⟶ v₁₈}
  {e₃₄ : v₂₂ ⟶ v₂₃} {e₃₅ : v₂₃ ⟶ v₂₁} {e₃₆ : v₁₅ ⟶ v₂₄} {e₃₇ : v₂₄ ⟶ v₂₅} {e₃₈ : v₂₅ ⟶ v₂₂}
  {e₃₉ : v₂₅ ⟶ v₂₆} {e₄₀ : v₂₆ ⟶ v₂₃} {e₄₁ : v₆ ⟶ v₂₄} {e₄₂ : v₂₁ ⟶ v₂₇} {e₄₃ : v₂₇ ⟶ v₂₈}
  {e₄₄ : v₂₈ ⟶ v₂₀} {e₄₅ : v₂₈ ⟶ v₁₁} {e₄₆ : v₂₃ ⟶ v₂₉} {e₄₇ : v₂₉ ⟶ v₂₇} {e₄₈ : v₂₆ ⟶ v₈}
  {e₄₉ : v₉ ⟶ v₂₉} {e₅₀ : v₂₉ ⟶ v₉} {e₅₁ : v₈ ⟶ v₂₆}

/-- The other side of the shuffle, for any faces in a bicategory. -/
def sideB (σ₁ : 𝟙 v₂ ⟶ e₁₈ ≫ e₁₉) (σ₂ : e₁ ≫ e₂ ≫ e₁₈ ⟶ e₂₀ ≫ e₂₁ ≫ e₂₂) (σ₃ : 𝟙 v₃ ⟶ e₂₃ ≫ e₂₄)
    (σ₄ : e₁₉ ≫ e₃ ≫ e₂₃ ⟶ e₂₅ ≫ e₂₆) (σ₅ : e₂₄ ≫ e₄ ≫ e₅ ⟶ e₂₇ ≫ e₂₈ ≫ e₂₉)
    (σ₆ : e₂₆ ≫ e₂₇ ⟶ e₃₀ ≫ e₃₁) (σ₇ : e₂₂ ≫ e₂₅ ⟶ e₃₂ ≫ e₃₃) (σ₈ : e₃₃ ≫ e₃₀ ⟶ e₃₄ ≫ e₃₅)
    (σ₉ : e₂₁ ≫ e₃₂ ⟶ e₃₆ ≫ e₃₇ ≫ e₃₈) (σ₁₀ : e₃₈ ≫ e₃₄ ⟶ e₃₉ ≫ e₄₀) (σ₁₁ : e₂₀ ≫ e₃₆ ⟶ e₆ ≫ e₄₁)
    (σ₁₂ : e₃₁ ≫ e₂₈ ⟶ e₄₂ ≫ e₄₃ ≫ e₄₄) (σ₁₃ : e₄₄ ≫ e₂₉ ⟶ e₄₅ ≫ e₁₂)
    (σ₁₄ : e₃₅ ≫ e₄₂ ⟶ e₄₆ ≫ e₄₇) (σ₁₅ : e₄₀ ≫ e₄₆ ⟶ ((e₄₈ ≫ e₉) ≫ e₄₉))
    (σ₁₆ : e₄₇ ≫ e₄₃ ≫ e₄₅ ⟶ e₅₀ ≫ e₁₀ ≫ e₁₁) (σ₁₇ : e₄₉ ≫ e₅₀ ⟶ 𝟙 v₉)
    (σ₁₈ : e₄₁ ≫ e₃₇ ≫ e₃₉ ⟶ e₇ ≫ e₈ ≫ e₅₁) (σ₁₉ : e₅₁ ≫ e₄₈ ⟶ 𝟙 v₈) :
    e₁ ≫ e₂ ≫ e₃ ≫ e₄ ≫ e₅ ⟶ e₆ ≫ e₇ ≫ e₈ ≫ e₉ ≫ e₁₀ ≫ e₁₁ ≫ e₁₂ :=
  𝟙 _ ⊗≫ ((e₁ ≫ e₂) ◁ σ₁) ▷ (e₃ ≫ e₄ ≫ e₅) ⊗≫
    σ₂ ▷ (e₁₉ ≫ e₃ ≫ e₄ ≫ e₅) ⊗≫
    ((e₂₀ ≫ e₂₁ ≫ e₂₂ ≫ e₁₉ ≫ e₃) ◁ σ₃) ▷ (e₄ ≫ e₅) ⊗≫
    ((e₂₀ ≫ e₂₁ ≫ e₂₂) ◁ σ₄) ▷ (e₂₄ ≫ e₄ ≫ e₅) ⊗≫
    (e₂₀ ≫ e₂₁ ≫ e₂₂ ≫ e₂₅ ≫ e₂₆) ◁ σ₅ ⊗≫
    ((e₂₀ ≫ e₂₁ ≫ e₂₂ ≫ e₂₅) ◁ σ₆) ▷ (e₂₈ ≫ e₂₉) ⊗≫
    ((e₂₀ ≫ e₂₁) ◁ σ₇) ▷ (e₃₀ ≫ e₃₁ ≫ e₂₈ ≫ e₂₉) ⊗≫
    ((e₂₀ ≫ e₂₁ ≫ e₃₂) ◁ σ₈) ▷ (e₃₁ ≫ e₂₈ ≫ e₂₉) ⊗≫
    (e₂₀ ◁ σ₉) ▷ (e₃₄ ≫ e₃₅ ≫ e₃₁ ≫ e₂₈ ≫ e₂₉) ⊗≫
    ((e₂₀ ≫ e₃₆ ≫ e₃₇) ◁ σ₁₀) ▷ (e₃₅ ≫ e₃₁ ≫ e₂₈ ≫ e₂₉) ⊗≫
    σ₁₁ ▷ (e₃₇ ≫ e₃₉ ≫ e₄₀ ≫ e₃₅ ≫ e₃₁ ≫ e₂₈ ≫ e₂₉) ⊗≫
    ((e₆ ≫ e₄₁ ≫ e₃₇ ≫ e₃₉ ≫ e₄₀ ≫ e₃₅) ◁ σ₁₂) ▷ e₂₉ ⊗≫
    (e₆ ≫ e₄₁ ≫ e₃₇ ≫ e₃₉ ≫ e₄₀ ≫ e₃₅ ≫ e₄₂ ≫ e₄₃) ◁ σ₁₃ ⊗≫
    ((e₆ ≫ e₄₁ ≫ e₃₇ ≫ e₃₉ ≫ e₄₀) ◁ σ₁₄) ▷ (e₄₃ ≫ e₄₅ ≫ e₁₂) ⊗≫
    ((e₆ ≫ e₄₁ ≫ e₃₇ ≫ e₃₉) ◁ σ₁₅) ▷ (e₄₇ ≫ e₄₃ ≫ e₄₅ ≫ e₁₂) ⊗≫
    ((e₆ ≫ e₄₁ ≫ e₃₇ ≫ e₃₉ ≫ e₄₈ ≫ e₉ ≫ e₄₉) ◁ σ₁₆) ▷ e₁₂ ⊗≫
    ((e₆ ≫ e₄₁ ≫ e₃₇ ≫ e₃₉ ≫ e₄₈ ≫ e₉) ◁ σ₁₇) ▷ (e₁₀ ≫ e₁₁ ≫ e₁₂) ⊗≫
    (e₆ ◁ σ₁₈) ▷ (e₄₈ ≫ e₉ ≫ e₁₀ ≫ e₁₁ ≫ e₁₂) ⊗≫
    ((e₆ ≫ e₇ ≫ e₈) ◁ σ₁₉) ▷ (e₉ ≫ e₁₀ ≫ e₁₁ ≫ e₁₂) ⊗≫ 𝟙 _

end Shuffle

section Trivialise

variable {v₁ v₂ v₃ v₄ v₅ v₆ : B} {a : v₁ ⟶ v₂} {a' : v₂ ⟶ v₁} {b : v₂ ⟶ v₃} {b' : v₃ ⟶ v₂}

/-- The trivialisation at a tensor product, for any cells in a bicategory. -/
def whole (τ : b ≫ b' ⟶ 𝟙 v₂) (ε : a ≫ a' ⟶ 𝟙 v₁) : a ≫ (b ≫ b') ≫ a' ⟶ 𝟙 v₁ :=
  𝟙 _ ⊗≫ a ◁ (τ ▷ a') ⊗≫ ε ⊗≫ 𝟙 _

variable {c : v₃ ⟶ v₄} {c' : v₄ ⟶ v₃} {d : v₁ ⟶ v₅} {d' : v₅ ⟶ v₁} {e : v₅ ⟶ v₆} {e' : v₆ ⟶ v₅}
  {f : v₆ ⟶ v₄} {f' : v₄ ⟶ v₆}

/-- The trivialisation at two factors, for any cells in a bicategory. -/
def factors (η : 𝟙 v₃ ⟶ c ≫ c') (σ : a ≫ b ≫ c ⟶ d ≫ e ≫ f) (σ' : c' ≫ b' ≫ a' ⟶ f' ≫ e' ≫ d')
    (τ : f ≫ f' ⟶ 𝟙 v₆) (ε : e ≫ e' ⟶ 𝟙 v₅) (τ' : d ≫ d' ⟶ 𝟙 v₁) :
    a ≫ (b ≫ b') ≫ a' ⟶ 𝟙 v₁ :=
  𝟙 _ ⊗≫ (a ≫ b) ◁ (η ▷ (b' ≫ a')) ⊗≫ σ ▷ (c' ≫ b' ≫ a') ⊗≫ (d ≫ e ≫ f) ◁ σ' ⊗≫
    (d ≫ e) ◁ (τ ▷ (e' ≫ d')) ⊗≫ d ◁ (ε ▷ d') ⊗≫ τ' ⊗≫ 𝟙 _

end Trivialise

end Supplements.UnitCentre
