import Canon.CategoryTheory.Triangulated.TStructure.Defs
import Mathlib.CategoryTheory.Triangulated.Functor

namespace CategoryTheory

open Limits Pretriangulated ZeroObject

namespace Triangulated

variable (DF D DU : Type*) [Category* DF] [Category* D] [Category* DU] [Preadditive DF]
  [Preadditive D] [Preadditive DU] [HasZeroObject DF] [HasZeroObject D] [HasZeroObject DU]
  [HasShift DF ℤ] [HasShift D ℤ] [HasShift DU ℤ] [∀ n : ℤ, (shiftFunctor DF n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor DU n).Additive]
  [Pretriangulated DF] [Pretriangulated D] [Pretriangulated DU]

/-- A recollement of the triangulated category `D` by `D_U` (open part) and `D_F` (closed part):
exact functors `i^* ⊣ i_* ⊣ i^!` and `j_! ⊣ j^* ⊣ j_*` with `j^* i_* = 0`, distinguished
attaching triangles `j_!j^*K → K → i_*i^*K → ` and `i_*i^!K → K → j_*j^*K → `
whose first two maps are the adjunction morphisms, and `i_*`, `j_!`, `j_*` fully faithful
(adjunction morphisms invertible). The shift commutations of the six functors are independent
fields; they are not required to be compatible with the four adjunctions.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 1.4.3, axioms (1.4.3.1)-(1.4.3.5).
Catalogue: rt-def-recollement-triangulated-categories. -/
structure Recollement where
  /-- `i^* : D → D_F`. -/ iUpperStar : D ⥤ DF
  /-- `i_* = i_! : D_F → D`. -/ iLowerStar : DF ⥤ D
  /-- `i^! : D → D_F`. -/ iUpperShriek : D ⥤ DF
  /-- `j_! : D_U → D`. -/ jLowerShriek : DU ⥤ D
  /-- `j^* = j^! : D → D_U`. -/ jUpperStar : D ⥤ DU
  /-- `j_* : D_U → D`. -/ jLowerStar : DU ⥤ D
  /-- The commutation of `i^*` with the shift. -/
  [commShift_iUpperStar : iUpperStar.CommShift ℤ]
  /-- The commutation of `i_*` with the shift. -/
  [commShift_iLowerStar : iLowerStar.CommShift ℤ]
  /-- The commutation of `i^!` with the shift. -/
  [commShift_iUpperShriek : iUpperShriek.CommShift ℤ]
  /-- The commutation of `j_!` with the shift. -/
  [commShift_jLowerShriek : jLowerShriek.CommShift ℤ]
  /-- The commutation of `j^*` with the shift. -/
  [commShift_jUpperStar : jUpperStar.CommShift ℤ]
  /-- The commutation of `j_*` with the shift. -/
  [commShift_jLowerStar : jLowerStar.CommShift ℤ]
  [isTriangulated_iUpperStar : iUpperStar.IsTriangulated]
  [isTriangulated_iLowerStar : iLowerStar.IsTriangulated]
  [isTriangulated_iUpperShriek : iUpperShriek.IsTriangulated]
  [isTriangulated_jLowerShriek : jLowerShriek.IsTriangulated]
  [isTriangulated_jUpperStar : jUpperStar.IsTriangulated]
  [isTriangulated_jLowerStar : jLowerStar.IsTriangulated]
  /-- `i^* ⊣ i_*`. -/ adjI : iUpperStar ⊣ iLowerStar
  /-- `i_* ⊣ i^!`. -/ adjIShriek : iLowerStar ⊣ iUpperShriek
  /-- `j_! ⊣ j^*`. -/ adjJShriek : jLowerShriek ⊣ jUpperStar
  /-- `j^* ⊣ j_*`. -/ adjJ : jUpperStar ⊣ jLowerStar
  /-- (1.4.3.3) `j^* i_* = 0`. -/
  isZero_jUpperStar_iLowerStar (A : DF) : IsZero (jUpperStar.obj (iLowerStar.obj A))
  /-- (1.4.3.4) the triangle `j_!j^*K → K → i_*i^*K → j_!j^*K[1]` is distinguished. -/
  exists_triangleJ (K : D) : ∃ d : iLowerStar.obj (iUpperStar.obj K) ⟶
    (jLowerShriek.obj (jUpperStar.obj K))⟦(1 : ℤ)⟧,
    Triangle.mk (adjJShriek.counit.app K) (adjI.unit.app K) d ∈ distTriang D
  /-- (1.4.3.4) the triangle `i_*i^!K → K → j_*j^*K → i_*i^!K[1]` is distinguished. -/
  exists_triangleI (K : D) : ∃ d : jLowerStar.obj (jUpperStar.obj K) ⟶
    (iLowerStar.obj (iUpperShriek.obj K))⟦(1 : ℤ)⟧,
    Triangle.mk (adjIShriek.counit.app K) (adjJ.unit.app K) d ∈ distTriang D
  [isIso_adjI_counit : IsIso adjI.counit] [isIso_adjIShriek_unit : IsIso adjIShriek.unit]
  [isIso_adjJShriek_unit : IsIso adjJShriek.unit] [isIso_adjJ_counit : IsIso adjJ.counit]

attribute [instance] Recollement.commShift_iUpperStar Recollement.commShift_iLowerStar
  Recollement.commShift_iUpperShriek Recollement.commShift_jLowerShriek
  Recollement.commShift_jUpperStar Recollement.commShift_jLowerStar
  Recollement.isTriangulated_iUpperStar Recollement.isTriangulated_iLowerStar
  Recollement.isTriangulated_iUpperShriek Recollement.isTriangulated_jLowerShriek
  Recollement.isTriangulated_jUpperStar Recollement.isTriangulated_jLowerStar
  Recollement.isIso_adjI_counit Recollement.isIso_adjIShriek_unit
  Recollement.isIso_adjJShriek_unit Recollement.isIso_adjJ_counit

/-- The degenerate t-structure `(C, 0)`: every object is `≤ n`, only zero objects are `≥ n`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §1.4.13, unnumbered, prose.
Catalogue: rt-con-truncation-extension-functors-recollement-t-structure-only-o. -/
def TStructure.degenerateLE : TStructure D where
  le _ := ⊤
  ge _ := fun X => IsZero X
  ge_isClosedUnderIsomorphisms _ := ⟨fun e h => h.of_iso e.symm⟩
  le_shift _ _ _ _ _ _ := trivial
  ge_shift _ a _ _ _ hX := (shiftFunctor D a).map_isZero hX
  zero' _ _ f _ hY := hY.eq_of_tgt f 0
  le_zero_le _ _ := trivial
  ge_one_le _ h := h
  exists_triangle_zero_one A :=
    ⟨A, 0, trivial, isZero_zero D, 𝟙 A, 0, 0, contractible_distinguished A⟩

/-- The degenerate t-structure `(0, C)`: only zero objects are `≤ n`, every object is `≥ n`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §1.4.13, unnumbered, prose.
Catalogue: rt-con-truncation-extension-functors-recollement-t-structure-only-o. -/
def TStructure.degenerateGE : TStructure D where
  le _ := fun X => IsZero X
  ge _ := ⊤
  le_isClosedUnderIsomorphisms _ := ⟨fun e h => h.of_iso e.symm⟩
  le_shift _ a _ _ _ hX := (shiftFunctor D a).map_isZero hX
  ge_shift _ _ _ _ _ _ := trivial
  zero' _ _ f hX _ := hX.eq_of_src f 0
  le_zero_le _ h := h
  ge_one_le _ _ := trivial
  exists_triangle_zero_one A :=
    ⟨0, A, isZero_zero D, trivial, 0, 𝟙 A, 0, contractible_distinguished₁ A⟩

namespace Recollement

variable {DF D DU} (R : Recollement DF D DU)

/-- The attaching triangle `j_!j^*K → K → i_*i^*K → j_!j^*K[1]` (distinguished by (1.4.3.4)).
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, p. 91, prose (heading 'Relative (co)homology').
Catalogue: rt-con-recollement-attaching-triangles. -/
noncomputable def triangleJ (K : D) : Triangle D :=
  Triangle.mk (R.adjJShriek.counit.app K) (R.adjI.unit.app K) (R.exists_triangleJ K).choose

/-- The attaching triangle `i_!i^!K → K → j_*j^*K → i_!i^!K[1]` (distinguished by (1.4.3.4)).
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, p. 91, prose (heading 'Relative (co)homology').
Catalogue: rt-con-recollement-attaching-triangles. -/
noncomputable def triangleI (K : D) : Triangle D :=
  Triangle.mk (R.adjIShriek.counit.app K) (R.adjJ.unit.app K) (R.exists_triangleI K).choose

/-- A prolongement (extension) of `Y : D_U` to `D`: an object `X` of `D` with `j^*X ≅ Y`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §1.4.13, unnumbered, prose.
Catalogue: rt-def-extension-object-along-open-immersion. -/
structure Extension (Y : DU) where
  /-- The object `X` of `D`. -/ obj : D
  /-- The identification `j^*X ≅ Y`. -/ iso : R.jUpperStar.obj obj ≅ Y

/-- The comparison morphism `j_!Y → X` of an extension, adjoint to `Y ≅ j^*X`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §1.4.13, unnumbered, prose.
Catalogue: rt-def-extension-object-along-open-immersion. -/
def Extension.fromJLowerShriek {R : Recollement DF D DU} {Y : DU} (E : R.Extension Y) :
    R.jLowerShriek.obj Y ⟶ E.obj :=
  (R.adjJShriek.homEquiv Y E.obj).symm E.iso.inv

/-- The comparison morphism `X → j_*Y` of an extension, adjoint to `j^*X ≅ Y`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §1.4.13, unnumbered, prose.
Catalogue: rt-def-extension-object-along-open-immersion. -/
def Extension.toJLowerStar {R : Recollement DF D DU} {Y : DU} (E : R.Extension Y) :
    E.obj ⟶ R.jLowerStar.obj Y :=
  R.adjJ.homEquiv E.obj Y E.iso.hom

/-- The canonical morphism (1.4.6.2) `j_! → j_*`, the composite `j_! → j_*j^*j_! ≅ j_*`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §1.4.6 c), eq. (1.4.6.3)-(1.4.6.4).
Catalogue: rt-con-functor-j-j-dual-t-gluing-boundary-data-p-f. -/
noncomputable def canonicalMap : R.jLowerShriek ⟶ R.jLowerStar :=
  Functor.whiskerLeft R.jLowerShriek R.adjJ.unit ≫
    Functor.whiskerRight (inv R.adjJShriek.unit) R.jLowerStar

/-- The boundary functor `j_*/j_! : D_U → D_F` with its functorial distinguished triangle
(1.4.6.3) `j_!X → j_*X → i_*(j_*/j_!)X → j_!X[1]` based on the canonical morphism.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §1.4.6 c), eq. (1.4.6.3)-(1.4.6.4).
Catalogue: rt-con-functor-j-j-dual-t-gluing-boundary-data-p-f. -/
structure BoundaryFunctor where
  /-- The functor `j_*/j_!`. -/ functor : DU ⥤ DF
  /-- `j_*X → i_*(j_*/j_!)X`. -/ β : R.jLowerStar ⟶ functor ⋙ R.iLowerStar
  /-- `i_*(j_*/j_!)X → j_!X[1]`. -/
  δ : functor ⋙ R.iLowerStar ⟶ R.jLowerShriek ⋙ shiftFunctor D (1 : ℤ)
  /-- (1.4.6.3) the triangle `j_!X → j_*X → i_*(j_*/j_!)X → j_!X[1]` is distinguished. -/
  distinguished (X : DU) :
    Triangle.mk (R.canonicalMap.app X) (β.app X) (δ.app X) ∈ distTriang D

/-- The t-structure on `D` glued from `tU` on `D_U` and `tF` on `D_F`:
`D^{≤n} = {K | j^*K ∈ D_U^{≤n}, i^*K ∈ D_F^{≤n}}`,
`D^{≥n} = {K | j^*K ∈ D_U^{≥n}, i^!K ∈ D_F^{≥n}}`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §1.4.13, unnumbered, prose.
Catalogue: rt-con-truncation-extension-functors-recollement-t-structure-only-o. -/
structure GluedTStructure (tU : TStructure DU) (tF : TStructure DF) where
  /-- The glued t-structure. -/ t : TStructure D
  /-- `K ∈ D^{≤n}` iff `j^*K ∈ D_U^{≤n}` and `i^*K ∈ D_F^{≤n}`. -/
  le_iff (n : ℤ) (K : D) :
    t.le n K ↔ tU.le n (R.jUpperStar.obj K) ∧ tF.le n (R.iUpperStar.obj K)
  /-- `K ∈ D^{≥n}` iff `j^*K ∈ D_U^{≥n}` and `i^!K ∈ D_F^{≥n}`. -/
  ge_iff (n : ℤ) (K : D) :
    t.ge n K ↔ tU.ge n (R.jUpperStar.obj K) ∧ tF.ge n (R.iUpperShriek.obj K)

/-- `τ^U_{≤p}`: truncation when only `D_U` carries a t-structure, glued with `(D_F, 0)`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §1.4.13, unnumbered, prose.
Catalogue: rt-con-truncation-extension-functors-recollement-t-structure-only-o. -/
noncomputable def truncLEOpen {tU : TStructure DU}
    (g : R.GluedTStructure tU (TStructure.degenerateLE DF)) (p : ℤ) : D ⥤ D := g.t.truncLE p

/-- `τ^U_{≥p}`: truncation when only `D_U` carries a t-structure, glued with `(0, D_F)`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §1.4.13, unnumbered, prose.
Catalogue: rt-con-truncation-extension-functors-recollement-t-structure-only-o. -/
noncomputable def truncGEOpen {tU : TStructure DU}
    (g : R.GluedTStructure tU (TStructure.degenerateGE DF)) (p : ℤ) : D ⥤ D := g.t.truncGE p

/-- `τ^F_{≤p}`: truncation when only `D_F` carries a t-structure, glued with `(D_U, 0)`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §1.4.13, unnumbered, prose.
Catalogue: rt-con-truncation-extension-functors-recollement-t-structure-only-o. -/
noncomputable def truncLEClosed {tF : TStructure DF}
    (g : R.GluedTStructure (TStructure.degenerateLE DU) tF) (p : ℤ) : D ⥤ D := g.t.truncLE p

/-- `τ^F_{≥p}`: truncation when only `D_F` carries a t-structure, glued with `(0, D_U)`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §1.4.13, unnumbered, prose.
Catalogue: rt-con-truncation-extension-functors-recollement-t-structure-only-o. -/
noncomputable def truncGEClosed {tF : TStructure DF}
    (g : R.GluedTStructure (TStructure.degenerateGE DU) tF) (p : ℤ) : D ⥤ D := g.t.truncGE p

end Recollement

variable {D DU} [CategoryTheory.IsTriangulated DU] in
/-- The perverse functor `ᵖT := H^0 ∘ T ∘ e` between hearts induced by `T : D → D'`, for
`T` any of the recollement functors `j_!, j^*, j_*, i_*, i^*, i^!`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §1.4.15, unnumbered, prose.
Catalogue: rt-con-perverse-six-functor-formalism. -/
noncomputable def _root_.CategoryTheory.Functor.pHeart (T : D ⥤ DU) (t : TStructure D)
    (t' : TStructure DU) : t.heart.FullSubcategory ⥤ t'.heart.FullSubcategory :=
  t.heart.ι ⋙ T ⋙ t'.homology 0

end Triangulated

end CategoryTheory
