import Canon.AlgebraicGeometry.AffineGrassmannian.IntersectionCohomology
import Canon.RepresentationTheory.GeometricLanglands.Satake.Fusion

universe w u

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace AlgebraicGeometry.Chtouca

variable (F : ShriekSheafFormalism.{w} (Type u))

/-- The intersection complex of a space `Z` (the Deligne–Mumford stack
`Cht_{N,I,ω}^{(I₁,…,I_k)}/Ξ`) with coefficients in `E`, normalised relative to `(X ∖ N)^I`: an
object of `D(Z)` in the heart `perv` (perversity relative to `(X ∖ N)^I`), restricting to `E[d]`
on the smooth open `U` of relative dimension `d`, with no nonzero perverse subobject or quotient
whose stalks vanish on `U` (BBD's `j_{!*}`): the library's
`ShriekSheafFormalism.IntersectionComplex` with support all of `Z`.
See more: lafforgue-v-chtoucas, Définition 2.14.
Catalogue: nt-def-intersection-complex-sheaf-on-the-quotient-chtouca-stack. -/
abbrev IntersectionComplex {Z : Type u} (U : Set Z) (d : ℤ) (perv : ObjectProperty (F.D Z)) :=
  ShriekSheafFormalism.IntersectionComplex F perv Set.univ U d

variable {F}
variable {Z B : Type u}

variable (F) in
/-- The cohomology sheaf `K ↦ R(p^{≤µ})_!(K|_{Cht^{≤µ}})` on the base `B = (X ∖ N)^I` of a
complex `K` on `Z = Cht/Ξ`, for the legs `p : Z → B` and the truncation `trunc = Cht^{≤µ}`; at
the intersection complex `K = F_{N,I,ω,Ξ,E}` it is `H_{N,I,ω}^{≤µ,E}`.
See more: lafforgue-v-chtoucas, Définition 4.1.
Catalogue: nt-def-cohomology-sheaf-of-the-truncated-chtouca-stack. -/
def cohomologySheaf (p : Z → B) (trunc : Set Z) : F.D Z ⥤ F.D B :=
  F.pull (TypeCat.ofHom (Subtype.val : trunc → Z)) ⋙
    F.pushShriek (TypeCat.ofHom fun z : trunc => p z)

variable {E LG Gr : Type u} [Field E] [Group LG]

variable (F) in
/-- The intersection complex `F_{N,I,W,Ξ,E}^{(I₁,…,I_k)} = ε^*(S_{I,W,E}^{(I₁,…,I_k)})`,
functorial in the representation `W` of `LG = (Ĝ)^I` (of `(^LG)^I` for `G` not split), for the
Satake functor `S : W ↦ S_{I,W,E}` on `Gr = Gr_I^{(I₁,…,I_k)}/G^ad` and the smooth morphism
`ε : Cht/Ξ → Gr`.
See more: lafforgue-v-chtoucas, Définition 4.5.
See more: lafforgue-v-chtoucas, §12.3.2, unnumbered, p. 160, formula (12.12).
Catalogue: nt-def-intersection-complex-of-the-chtouca-stack-functorial-in-the,
nt-def-w-functorial-intersection-complex-of-the-chtouca-stack-for-g. -/
def intersectionComplexOfRep (S : FDRep E LG ⥤ F.D Gr) (ε : Z → Gr) : FDRep E LG ⥤ F.D Z :=
  S ⋙ F.pull (TypeCat.ofHom ε)

variable (F) in
/-- The cohomology sheaf `H_{N,I,W}^{≤µ,E} = R(p^{≤µ})_!(F_{N,I,W,Ξ,E}|_{Cht^{≤µ}})`, functorial in
`W`; `H(u)` for `u : W₁ ⟶ W₂` is its `map`. With `S = TwistedSatakeSheaves.functor` and
`p : Cht^α → ∏ᵢ X(α(i))` it is `H_{N,I,α,W}^{≤µ,E}`.
See more: lafforgue-v-chtoucas, Définition 4.7.
See more: lafforgue-v-chtoucas, Notation 4.9.
See more: lafforgue-v-chtoucas, §12.3.2, unnumbered, p. 160, formula (12.13).
See more: lafforgue-v-chtoucas, equation (12.14).
Catalogue: nt-def-w-functorial-cohomology-sheaf-of-the-chtouca-stack,
nt-not-functoriality-of-the-cohomology-sheaf-in-morphisms-of-repres,
nt-con-w-functorial-cohomology-sheaf-of-the-chtouca-stack-for-g-not,
nt-con-generalized-cohomology-sheaf-h-mu-e-n-i-alpha-w. -/
def cohomologySheafOfRep (S : FDRep E LG ⥤ F.D Gr) (ε : Z → Gr) (p : Z → B) (trunc : Set Z) :
    FDRep E LG ⥤ F.D B :=
  intersectionComplexOfRep F S ε ⋙ cohomologySheaf F p trunc

/-- The isotypic support `{ω | W_ω ≠ 0}` of `W`, `W_ω = Hom(V_ω, W)` the multiplicity space of
`V_ω = ⊠_{i ∈ I} V_{ω_i}` in `W = ⊕_ω V_ω ⊗_E W_ω`, for the irreducible representations `V`.
See more: lafforgue-v-chtoucas, Notation 4.4.
Catalogue: nt-not-isotypic-decomposition-of-a-representation-of-i-and-the-chto. -/
def isotypicSupport {Λ : Type u} (V : Λ → FDRep E LG) (W : FDRep E LG) : Set Λ :=
  {ω | Nontrivial (V ω ⟶ W)}

/-- `Cht_{N,I,W}^{(I₁,…,I_k),≤µ} = ⋃_{W_ω ≠ 0} Cht_{N,I,ω}^{(I₁,…,I_k),≤µ}`, for the bounded
substacks `cht ω = Cht_{N,I,ω}` (the same convention gives `Gr_{I,W}`).
See more: lafforgue-v-chtoucas, Notation 4.4.
Catalogue: nt-not-isotypic-decomposition-of-a-representation-of-i-and-the-chto. -/
def locusOfRep {Λ : Type u} (cht : Λ → Set Z) (V : Λ → FDRep E LG) (W : FDRep E LG) : Set Z :=
  ⋃ ω ∈ isotypicSupport V W, cht ω

variable (F) in
/-- The action `F_J : Frob_J^*(H^{≤µ}) ⟶ H^{≤µ''}` of the partial Frobenius
(`µ'' = µ + Σ_{i ∈ J} ωᵢ`), from `Z₁ = Cht^{(I₂,…,I_k,I₁)}/Ξ` (legs `p₁`, complex
`K₁ = F^{(I₂,…,I_k,I₁)}`) to `Z₂ = Cht^{(I₁,…,I_k)}/Ξ` (legs `p₂`, complex `K₂ = F^{(I₁,…,I_k)}`),
for `Fr = Fr^{I₁} : Z₂ → Z₁` over `Frob_J` (`_hfr`: `p₁ ∘ Fr = Frob_J ∘ p₂`, the left square of
the correspondence): the cohomological correspondence on `V = Fr⁻¹(Cht^{≤µ})`, left leg `Fr` to
`Cht^{≤µ} ⊆ Z₁`, right leg the open inclusion into `Cht^{≤µ''} ⊆ Z₂` (`htr`), and the canonical
isomorphism `φ = F^{I₁} : Fr^*K₁ ≅ K₂`; `bc` is the base change isomorphism of the square `_hfr`
(`Fr` and `Frob_J` being radicial) and `ext` the extension by zero from `V` to `Cht^{≤µ''}`.
The value does not read `_hfr`: it is the hypothesis under which `bc` is a base change.
See more: lafforgue-v-chtoucas, §4.3, unnumbered, p. 66, equation (4.3).
See more: lafforgue-v-chtoucas, Proposition 3.3.
Catalogue: nt-con-action-of-partial-frobenius-morphisms-on-cohomology-sheaves. -/
def partialFrobeniusAction {Z₁ Z₂ : Type u} (p₁ : Z₁ → B) (p₂ : Z₂ → B) (fr : Z₂ → Z₁)
    (frobJ : B → B) (_hfr : ∀ z, p₁ (fr z) = frobJ (p₂ z)) (trunc : Set Z₁) (trunc' : Set Z₂)
    (htr : fr ⁻¹' trunc ⊆ trunc') (K₁ : F.D Z₁) (K₂ : F.D Z₂)
    (φ : (F.pull (TypeCat.ofHom fr)).obj K₁ ≅ K₂)
    (bc : (F.pull (TypeCat.ofHom frobJ)).obj ((cohomologySheaf F p₁ trunc).obj K₁) ≅
      (F.pushShriek (TypeCat.ofHom fun z : ↥(fr ⁻¹' trunc) => p₂ z)).obj
        ((F.pull (TypeCat.ofHom fun z : ↥(fr ⁻¹' trunc) => (⟨fr z, z.2⟩ : trunc))).obj
          ((F.pull (TypeCat.ofHom (Subtype.val : trunc → Z₁))).obj K₁)))
    (ext : (F.pushShriek (TypeCat.ofHom fun z : ↥(fr ⁻¹' trunc) => p₂ z)).obj
        ((F.pull (TypeCat.ofHom (Set.inclusion htr))).obj
          ((F.pull (TypeCat.ofHom (Subtype.val : trunc' → Z₂))).obj K₂)) ⟶
      (cohomologySheaf F p₂ trunc').obj K₂) :
    (F.pull (TypeCat.ofHom frobJ)).obj ((cohomologySheaf F p₁ trunc).obj K₁) ⟶
      (cohomologySheaf F p₂ trunc').obj K₂ :=
  bc.hom ≫ (F.pushShriek _).map ((F.pullComp _ _).inv.app K₁ ≫
    (F.pullComp (TypeCat.ofHom (Subtype.val : ↥(fr ⁻¹' trunc) → Z₂)) (TypeCat.ofHom fr)).hom.app
      K₁ ≫ (F.pull _).map φ.hom ≫ (F.pullComp (TypeCat.ofHom (Set.inclusion htr))
        (TypeCat.ofHom (Subtype.val : trunc' → Z₂))).hom.app K₂) ≫ ext

end AlgebraicGeometry.Chtouca
