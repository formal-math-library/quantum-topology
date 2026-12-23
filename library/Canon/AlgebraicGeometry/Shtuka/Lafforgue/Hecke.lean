import Canon.AlgebraicGeometry.Shtuka.Lafforgue.Cohomology
import Mathlib.CategoryTheory.Bicategory.Span.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.NumberTheory.HeckeRing.Defs

universe w u

noncomputable section

open CategoryTheory Limits MulAction
open scoped Pointwise

namespace AlgebraicGeometry.Chtouca

variable {G Y : Type u} [Group G] [MulAction G Y]

/-- The Hecke correspondence `Γ_N(g)` on `Cht_N = Y/K_N`: the span
`Y/K ←pr₂− Y/(K ∩ gKg⁻¹) −pr₁→ Y/K`, `pr₁ [ψ] = [ψ]`, `pr₂ [ψ] = [g⁻¹ψ]` (the right action of
`g` on level structures, `ψ ↦ g⁻¹ ∘ ψ`). Left leg `pr₂`, right leg `pr₁`.
See more: lafforgue-v-chtoucas, Construction 2.20.
Catalogue: nt-con-hecke-correspondence-6. -/
def heckeCorrespondence (K : Subgroup G) (g : G) :
    Span (⊤ : MorphismProperty (Type u)) ⊤ (orbitRel.Quotient K Y) (orbitRel.Quotient K Y) where
  apex := orbitRel.Quotient (K ⊓ ConjAct.toConjAct g • K : Subgroup G) Y
  l := TypeCat.ofHom <| Quotient.map' (g⁻¹ • ·) fun a b ⟨y, hy⟩ => by
    have hyg : (y : G) ∈ ConjAct.toConjAct g • K := (Subgroup.mem_inf.mp y.2).2
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, ConjAct.toConjAct_smul,
      inv_inv] at hyg
    refine ⟨⟨g⁻¹ * y * g, hyg⟩, ?_⟩
    rw [← hy]
    show (⟨g⁻¹ * y * g, hyg⟩ : K) • g⁻¹ • b = g⁻¹ • y • b
    rw [Subgroup.smul_def, Subgroup.smul_def, smul_smul, smul_smul]
    simp only [mul_assoc, mul_inv_cancel, mul_one]
  r := TypeCat.ofHom <| Quotient.map' id fun a b ⟨y, hy⟩ =>
    ⟨⟨y, (Subgroup.mem_inf.mp y.2).1⟩, hy⟩
  wl := trivial
  wr := trivial

/-- The Hecke correspondence `Γ^{(I)}` of `Z^{(I)}` to itself: the disjoint union of the
`Γ_N(g_i)`, `g_i` running over representatives of `G(O_v)\Orb_V`, with legs `pr₂` (left) and
`pr₁` (right) on each component.
See more: lafforgue-v-chtoucas, §6.3 a), p. 78.
Catalogue: nt-con-hecke-correspondence-stack-and-cohomological-correspondence. -/
def heckeCorrespondenceSigma (K : Subgroup G) {ι : Type u} (g : ι → G) :
    Span (⊤ : MorphismProperty (Type u)) ⊤ (orbitRel.Quotient K Y) (orbitRel.Quotient K Y) where
  apex := Σ i, (heckeCorrespondence (Y := Y) K (g i)).apex
  l := TypeCat.ofHom fun γ => (heckeCorrespondence K (g γ.1)).l γ.2
  r := TypeCat.ofHom fun γ => (heckeCorrespondence K (g γ.1)).r γ.2
  wl := trivial
  wr := trivial

variable (F : ShriekSheafFormalism.{w} (Type u))

/-- The action `A ↦ pr_{1,!} pr_2^* A` of a correspondence `Z₁ ←pr₂− Γ −pr₁→ Z₂` on sheaves:
pull back along the left leg and push forward with compact supports along the right one.
See more: lafforgue-v-chtoucas, §4.4, unnumbered, p. 67.
Catalogue: nt-con-hecke-operator-7. -/
def heckeTransform {Z₁ Z₂ : Type u} (c : Span (⊤ : MorphismProperty (Type u)) ⊤ Z₁ Z₂) :
    F.D Z₁ ⥤ F.D Z₂ :=
  F.pull c.l ⋙ F.pushShriek c.r

/-- The restriction `∏ᵢ X(α(i)) × v → ∏_{j ∈ I ∪ {1,2}} X(α''(j))`, `(x, w) ↦ (x, ιv w, ιv w)`, to
`(∏ᵢ X(α(i))) × Δ(v)`, for `ιv : v → X(α''(1)) = X(α''(2))` on the geometric points of `v`.
See more: lafforgue-v-chtoucas, equations (6.2)-(6.5), p. 74.
See more: lafforgue-v-chtoucas, equation (12.15).
Catalogue: nt-con-general-construction-of-the-extended-hecke-morphism-s-v-v,
nt-con-generalized-hecke-morphism-s-v-v-for-the-alpha-indexed-cohom. -/
def legDiagonal {I Xv X₁₂ : Type u} (Xα : I → Type u) (ιv : Xv → X₁₂) :
    (∀ i, Xα i) × Xv → ∀ j : I ⊕ Fin 2, Sum.elim Xα (fun _ => X₁₂) j :=
  fun xw j => match j with
    | .inl i => xw.1 i
    | .inr _ => ιv xw.2

/-- The morphism `S_{V,v} : H ⟶ H'` (`H^{≤µ}_{N,I,W} → H^{≤µ+κ}_{N,I,W}`): the descent along
`π : B × v → B` of `C♭_{ev_V} ∘ (F_{1})^{deg v} ∘ C♯_{δ_V}`, the composite of the creation morphism
into `H₂|_{B × Δ(v)}` (`H₂ = H^{≤µ}_{N,I∪{1,2},W⊠V⊠V*}`), the partial Frobenius power into
`H₂'|_{B × Δ(v)}` and the annihilation morphism. It is the unique `s` with `π^*s` equal to the
composite (`π^*` faithful; `h` its existence).
See more: lafforgue-v-chtoucas, equations (6.2)-(6.5), p. 74.
See more: lafforgue-v-chtoucas, equation (12.15).
Catalogue: nt-con-general-construction-of-the-extended-hecke-morphism-s-v-v,
nt-con-generalized-hecke-morphism-s-v-v-for-the-alpha-indexed-cohom. -/
def extendedHeckeMorphism {I Xv X₁₂ : Type u} (Xα : I → Type u) (ιv : Xv → X₁₂)
    {H H' : F.D (∀ i, Xα i)} {H₂ H₂' : F.D (∀ j : I ⊕ Fin 2, Sum.elim Xα (fun _ => X₁₂) j)}
    [(F.pull (TypeCat.ofHom (Prod.fst : (∀ i, Xα i) × Xv → _))).Faithful]
    (creation : (F.pull (TypeCat.ofHom (Prod.fst : (∀ i, Xα i) × Xv → _))).obj H ⟶
      (F.pull (TypeCat.ofHom (legDiagonal Xα ιv))).obj H₂)
    (frobPow : (F.pull (TypeCat.ofHom (legDiagonal Xα ιv))).obj H₂ ⟶
      (F.pull (TypeCat.ofHom (legDiagonal Xα ιv))).obj H₂')
    (annihilation : (F.pull (TypeCat.ofHom (legDiagonal Xα ιv))).obj H₂' ⟶
      (F.pull (TypeCat.ofHom (Prod.fst : (∀ i, Xα i) × Xv → _))).obj H')
    (h : ∃ s : H ⟶ H', (F.pull (TypeCat.ofHom (Prod.fst : (∀ i, Xα i) × Xv → _))).map s =
      creation ≫ frobPow ≫ annihilation) : H ⟶ H' :=
  h.choose

variable (E : Type*) [Field E] [∀ X, Preadditive (F.D X)] [∀ X, Linear E (F.D X)]

/-- The cohomological correspondence `C_f` of `(Z^{(I)}, F^{(I)})` to itself supported on
`Γ^{(I)}`, given on the component `Γ_N(g_i)` as the multiplication by `f(K g_i K)` of the canonical
isomorphism `pr_2^*F ≅ pr_1^*F` (`pr₁` étale, `pr_1^! = pr_1^*`); `Ch_{V,v} = C_{h_{V,v}}`.
See more: lafforgue-v-chtoucas, §6.3 a), p. 78.
Catalogue: nt-con-hecke-correspondence-stack-and-cohomological-correspondence. -/
def heckeCohomologicalCorrespondence (K : Subgroup G) {ι : Type u} (g : ι → G)
    (f : HeckeRing (⊤ : Submonoid G) K E) (A : F.D (orbitRel.Quotient K Y))
    (φ : ∀ i, (F.pull (heckeCorrespondence K (g i)).l).obj A ≅
      (F.pull (heckeCorrespondence K (g i)).r).obj A) (i : ι) :
    (F.pull (heckeCorrespondence K (g i)).l).obj A ⟶
      (F.pull (heckeCorrespondence K (g i)).r).obj A :=
  (f : HeckeCoset (⊤ : Submonoid G) K K →₀ E)
      (HeckeCoset.mk K K (⟨g i, Submonoid.mem_top _⟩ : (⊤ : Submonoid G))) • (φ i).hom

/-- The Hecke operator `T(f) : H^{≤µ} ⟶ H^{≤µ''}` on `H^{≤µ} = (cohomologySheaf F p trunc).obj A`,
for `f ∈ C_c(K\G(𝔸)/K, E)`: `Σ_d f(d) T(g_d)` (Haar measure with `vol(K) = 1`), where for the
representative `g_d` of `d`, `T(g_d) = pr_{1,!} g^* pr_2^*` is the unit `pr_2^*`, then `p_!` of
`pr_{1,!}(g^*)` and of the trace of `pr₁` on `Γ_N(g_d)`. `_hrep` says `g_d ∈ d`.
See more: lafforgue-v-chtoucas, §4.4, unnumbered, p. 67.
Catalogue: nt-con-hecke-operator-7. -/
def heckeOperator {B : Type u} (K : Subgroup G) (p : orbitRel.Quotient K Y → B)
    (trunc trunc' : Set (orbitRel.Quotient K Y)) (A : F.D (orbitRel.Quotient K Y))
    (rep : HeckeCoset (⊤ : Submonoid G) K K → G)
    (_hrep : ∀ d, HeckeCoset.mk K K (⟨rep d, Submonoid.mem_top _⟩ : (⊤ : Submonoid G)) = d)
    (comparison : ∀ d, (F.pull (heckeCorrespondence K (rep d)).l).obj A ≅
      (F.pull (heckeCorrespondence K (rep d)).r).obj A)
    (trace : ∀ d, (F.pushShriek (heckeCorrespondence K (rep d)).r).obj
      ((F.pull (heckeCorrespondence K (rep d)).r).obj A) ⟶ A)
    (unit : ∀ d, (cohomologySheaf F p trunc).obj A ⟶ (cohomologySheaf F p trunc').obj
      ((F.pushShriek (heckeCorrespondence K (rep d)).r).obj
        ((F.pull (heckeCorrespondence K (rep d)).l).obj A)))
    (f : HeckeRing (⊤ : Submonoid G) K E) :
    (cohomologySheaf F p trunc).obj A ⟶ (cohomologySheaf F p trunc').obj A :=
  Finsupp.linearCombination E (fun d => unit d ≫ (cohomologySheaf F p trunc').map
    ((F.pushShriek _).map (comparison d).hom ≫ trace d)) (f : HeckeCoset _ K K →₀ E)

/-- The Hecke action extended from the open `U` (legs off `T`, `j : U → B`) to the whole base
`B = ∏ᵢ X(α(i))`: `f ↦ Σ_d f(d) S_d`, where `S_d : H ⟶ H'` extends `T(1_d)` (`_hS`; the `S_d`
are built from the `S_{V,v}`).
See more: lafforgue-v-chtoucas, §12.3.3, unnumbered (analogous to Corollaire 6.5).
Catalogue: nt-con-extension-of-the-hecke-algebra-action-on-h-mu-e-n-i-alpha-w. -/
def extendedHeckeAction {B U : Type u} (j : U → B) (K : Subgroup G) {H H' : F.D B}
    (T : HeckeCoset (⊤ : Submonoid G) K K →
      ((F.pull (TypeCat.ofHom j)).obj H ⟶ (F.pull (TypeCat.ofHom j)).obj H'))
    (S : HeckeCoset (⊤ : Submonoid G) K K → (H ⟶ H'))
    (_hS : ∀ d, (F.pull (TypeCat.ofHom j)).map (S d) = T d)
    (f : HeckeRing (⊤ : Submonoid G) K E) : H ⟶ H' :=
  Finsupp.linearCombination E S (f : HeckeCoset _ K K →₀ E)

end AlgebraicGeometry.Chtouca
