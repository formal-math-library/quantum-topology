import Canon.CategoryTheory.Bicategory.Monoidal.Semistrict

/-!
# String diagrams for unbiased semistrict symmetric monoidal 2-categories

The string diagrams of an unbiased semistrict symmetric monoidal 2-category `M` are those of the
2-category `M`, with two additions: the regions are labelled by formal words in the objects, and
the strings `β^σ`, with the cells `X^{σ,σ'}`, `X^e` and `β^σ_{(f)}` between them, are marked, so
that a whole diagram can be tensored with an object.

* `UnbiasedWire`: the strings, read from one region to another.
* `UnbiasedDiagram`: the diagrams between two strings.
* `UnbiasedDiagram.eval`: the 2-cell of `M` that a diagram stands for.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

variable {M : Type u} [Bicategory.{w, v} M]

/-- The strings that cross a diagram of an unbiased semistrict symmetric monoidal 2-category, from
the region `⟨n, x⟩`, a formal word `x₀ ⋯ xₙ₋₁` in the objects, to another region: an ordinary
string is labelled by a 1-cell `⊗ⁿ x ⟶ ⊗ᵐ y` of `M`, a marked string by `β^σ_x`, and strings may
stand side by side.

Convention: `comp p q` is `p` followed by `q`; the source draws its diagrams from right to left.
See more: standard textbooks
See more: schommer-pries-thesis-2d-extended-tqft p.150 -/
inductive UnbiasedWire (S : TensorAssociator M) (U : TensorUnit S) :
    (Σ n, Fin n → M) → (Σ n, Fin n → M) → Type (max u v)
  /-- An ordinary string, labelled by a 1-cell between the tensor products of the two words. -/
  | arc {a b : Σ n, Fin n → M} (f : tensorPow S U a.2 ⟶ tensorPow S U b.2) : UnbiasedWire S U a b
  /-- The string `β^σ` at the word `x`. -/
  | braid {n : ℕ} (σ : Equiv.Perm (Fin n)) (x y : Fin n → M) (h : y = x ∘ σ) :
      UnbiasedWire S U ⟨n, x⟩ ⟨n, y⟩
  /-- No string. -/
  | id (a : Σ n, Fin n → M) : UnbiasedWire S U a a
  /-- Strings side by side. -/
  | comp {a b c : Σ n, Fin n → M} : UnbiasedWire S U a b → UnbiasedWire S U b c →
      UnbiasedWire S U a c

variable [Bicategory.Strict M] {S : TensorAssociator M} {U : TensorUnit S} {π : Pentagonator S}
  {ν : TwoUnitors U}

/-- The 1-cell of `M` that a row of strings stands for: the composite of their labels. -/
def UnbiasedWire.eval (E : UnbiasedSemistrictSymmetricMonoidal S π ν) :
    {a b : Σ n, Fin n → M} → UnbiasedWire S U a b → (tensorPow S U a.2 ⟶ tensorPow S U b.2)
  | _, _, .arc f => f
  | _, _, .braid σ x _ rfl => E.braid σ x
  | _, _, .id _ => 𝟙 _
  | _, _, .comp p q => p.eval E ≫ q.eval E

/-- The string diagrams of an unbiased semistrict symmetric monoidal 2-category `E`, from the
strings at the top to those at the bottom. As in the string diagrams of any 2-category, a coupon
may join any strings, marked or not, and is labelled by a 2-cell of `M` between their composites;
the coupons of the cells `X^{σ,σ'}`, `X^e`, of their inverses and of the naturality cells
`β^σ_{(f)}` are marked. Diagrams are pasted vertically, and strings may pass beside a diagram.

Convention: coupons of the interchanger `φ⊗` are ordinary coupons here; the source marks them too.
See more: standard textbooks
See more: schommer-pries-thesis-2d-extended-tqft p.150 -/
inductive UnbiasedDiagram (E : UnbiasedSemistrictSymmetricMonoidal S π ν) :
    {a b : Σ n, Fin n → M} → UnbiasedWire S U a b → UnbiasedWire S U a b → Type (max u v w)
  /-- A coupon labelled by a 2-cell. -/
  | coupon {a b : Σ n, Fin n → M} {p q : UnbiasedWire S U a b} (φ : p.eval E ⟶ q.eval E) :
      UnbiasedDiagram E p q
  /-- The coupon `β^σ_{(f)}`, through which the string `⊗ⁿ f` passes the string `β^σ`. -/
  | braidNat {n : ℕ} (σ : Equiv.Perm (Fin n)) {x y x' y' : Fin n → M} (f : ∀ i, x i ⟶ y i)
      (g : ∀ i, x' i ⟶ y' i) (hx : x' = x ∘ σ) (hy : y' = y ∘ σ) (hg : ∀ i, HEq (g i) (f (σ i))) :
      UnbiasedDiagram E
        (.comp (.arc (a := ⟨n, x⟩) (b := ⟨n, y⟩) (tensorPowHom S U f)) (.braid σ y y' hy))
        (.comp (.braid σ x x' hx) (.arc (a := ⟨n, x'⟩) (b := ⟨n, y'⟩) (tensorPowHom S U g)))
  /-- The inverse of `β^σ_{(f)}`. -/
  | braidNatInv {n : ℕ} (σ : Equiv.Perm (Fin n)) {x y x' y' : Fin n → M} (f : ∀ i, x i ⟶ y i)
      (g : ∀ i, x' i ⟶ y' i) (hx : x' = x ∘ σ) (hy : y' = y ∘ σ) (hg : ∀ i, HEq (g i) (f (σ i))) :
      UnbiasedDiagram E
        (.comp (.braid σ x x' hx) (.arc (a := ⟨n, x'⟩) (b := ⟨n, y'⟩) (tensorPowHom S U g)))
        (.comp (.arc (a := ⟨n, x⟩) (b := ⟨n, y⟩) (tensorPowHom S U f)) (.braid σ y y' hy))
  /-- The coupon `X^{σ,σ'}`, which joins `β^σ` and `β^{σ'}` to `β^{σσ'}`. -/
  | X {n : ℕ} (σ σ' ρ : Equiv.Perm (Fin n)) (x y z : Fin n → M) (h : y = x ∘ σ) (h' : z = y ∘ σ')
      (hρ : ρ = σ * σ') : UnbiasedDiagram E (.comp (.braid σ x y h) (.braid σ' y z h'))
        (.braid ρ x z (by subst h' h hρ; rfl))
  /-- The inverse of `X^{σ,σ'}`. -/
  | XInv {n : ℕ} (σ σ' ρ : Equiv.Perm (Fin n)) (x y z : Fin n → M) (h : y = x ∘ σ)
      (h' : z = y ∘ σ') (hρ : ρ = σ * σ') :
      UnbiasedDiagram E (.braid ρ x z (by subst h' h hρ; rfl))
        (.comp (.braid σ x y h) (.braid σ' y z h'))
  /-- The coupon `X^e`, at which a string `β^e` begins. -/
  | Xe {n : ℕ} (ρ : Equiv.Perm (Fin n)) (x : Fin n → M) (hρ : ρ = 1) :
      UnbiasedDiagram E (.id ⟨n, x⟩) (.braid ρ x x (by subst hρ; rfl))
  /-- The inverse of `X^e`. -/
  | XeInv {n : ℕ} (ρ : Equiv.Perm (Fin n)) (x : Fin n → M) (hρ : ρ = 1) :
      UnbiasedDiagram E (.braid ρ x x (by subst hρ; rfl)) (.id ⟨n, x⟩)
  /-- Strings without a coupon. -/
  | id {a b : Σ n, Fin n → M} (p : UnbiasedWire S U a b) : UnbiasedDiagram E p p
  /-- A diagram below another. -/
  | vcomp {a b : Σ n, Fin n → M} {p q r : UnbiasedWire S U a b} :
      UnbiasedDiagram E p q → UnbiasedDiagram E q r → UnbiasedDiagram E p r
  /-- Strings that pass before a diagram. -/
  | whiskerLeft {a b c : Σ n, Fin n → M} (p : UnbiasedWire S U a b) {q q' : UnbiasedWire S U b c} :
      UnbiasedDiagram E q q' → UnbiasedDiagram E (.comp p q) (.comp p q')
  /-- Strings that pass behind a diagram. -/
  | whiskerRight {a b c : Σ n, Fin n → M} {p p' : UnbiasedWire S U a b} (q : UnbiasedWire S U b c) :
      UnbiasedDiagram E p p' → UnbiasedDiagram E (.comp p q) (.comp p' q)

/-- The 2-cell of `M` that a diagram stands for: the marked coupons are the cells of `E`. -/
def UnbiasedDiagram.eval {E : UnbiasedSemistrictSymmetricMonoidal S π ν} :
    {a b : Σ n, Fin n → M} → {p q : UnbiasedWire S U a b} → UnbiasedDiagram E p q →
    (p.eval E ⟶ q.eval E)
  | _, _, _, _, .coupon φ => φ
  | _, _, _, _, .braidNat σ f g rfl rfl hg => (E.braidNat σ f).hom ≫
      eqToHom (by rw [show g = fun i => f (σ i) from funext fun i => eq_of_heq (hg i)]; rfl)
  | _, _, _, _, .braidNatInv σ f g rfl rfl hg =>
      eqToHom (by rw [show g = fun i => f (σ i) from funext fun i => eq_of_heq (hg i)]; rfl) ≫
        (E.braidNat σ f).inv
  | _, _, _, _, .X σ σ' _ x _ _ rfl rfl rfl => (E.X σ σ' x).hom
  | _, _, _, _, .XInv σ σ' _ x _ _ rfl rfl rfl => (E.X σ σ' x).inv
  | _, _, _, _, .Xe _ x rfl => (E.Xe x).hom
  | _, _, _, _, .XeInv _ x rfl => (E.Xe x).inv
  | _, _, _, _, .id _ => 𝟙 _
  | _, _, _, _, .vcomp d d' => d.eval ≫ d'.eval
  | _, _, _, _, .whiskerLeft p d => p.eval E ◁ d.eval
  | _, _, _, _, .whiskerRight q d => d.eval ▷ q.eval E

end CategoryTheory.Bicategory
