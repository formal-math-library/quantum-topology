import Canon.AlgebraicTopology.KTheory.Waldhausen.Theory

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  Opposite HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

noncomputable section

namespace SSet

/-- The data of Th. 7.4 (1) at `(C, m, k)`: `F_m(C)`, `S_m(C)` in `Wald∞`, the exact
functors `F_m` (left adjoint to `J_m`) and `I_{m,k} : F_m(C) ⟶ F_0(C) ≃ C`.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 7.5.
Catalogue: ht-def-additive-theory-add-e. -/
structure FilteredSplitting (C : WaldhausenQCat.{u}) (m : ℕ) (k : Fin (m + 1)) where
  /-- `F_m(C)` and `S_m(C)` as objects of `Wald∞`, with the exact functors `E_m` and `J_m` -/
  model : FilteredModel C m
  qcFiltered : (filteredLevel C m).Quasicategory
  qcTotally : (totallyFiltered C m : SSet.{u}).Quasicategory
  /-- `F_m ⊣ J_m`: the quotient functor on `F_m(C)`, left adjoint to the inclusion `J_m` -/
  adj : @FilteredQuotientAdjunction C m qcFiltered qcTotally
  /-- `F_m : F_m(C) ⟶ S_m(C)`, the quotient of `adj` as an exact functor -/
  quotient : model.filtered ⟶ model.totally
  quotient_eq : quotient.1 ≫ model.totallyIso.hom = model.filteredIso.hom ≫ adj.quotient.hom
  /-- `I_{m,k} : F_m(C) ⟶ F_0(C) ≃ C`, `X ↦ X_k`, as an exact functor -/
  piece : model.filtered ⟶ C
  piece_eq : piece.1 = model.filteredIso.hom ≫ filteredPiece C m k ≫ filteredBase C 0

/-- The retract diagram (7.3.1) in `Wald∞` on a splitting at `(C, m, k)`: the rows
`S_0 → S_m → S_0` (`E'_m`, `I'_{m,k}`) and `C ≃ F_0 → F_m → F_0 ≃ C` (`E_m`, `I_{m,k}`), the
verticals `J_0, J_m` (inclusions) and `F_0, F_m` (quotients), with its retract laws, the square
`E'_m ≫ J_m = J_0 ≫ E_m` (strict) and the squares through `F` (up to equivalence). The retract
law `E_m ≫ I_{m,k} = 𝟙` holds strictly from the pins of the splitting. The lower left square
`J_m ≫ I_{m,k} ≃ I'_{m,k} ≫ J_0` is carried only at `k = 0`: for `k > 0` its left side, as we read it, is
`X ↦ X_k` and its right side factors through `S_0(C) ≃ 0`, so the square, as we formalise it, fails there;
the proof of Th. 7.4 uses only `k = 0`.
See more: Barwick, On the algebraic K-theory of higher categories, Construction 7.3.
Catalogue: ht-con-the-functors-im-k-i-m-k-and-the-pushout-squares-7-3-1-7-3-2. -/
structure FilteredSplitting.RetractDiagram {C : WaldhausenQCat.{u}} {m : ℕ} {k : Fin (m + 1)}
    (S : FilteredSplitting C m k) where
  qcFiltered₀ : (filteredLevel C 0).Quasicategory
  qcTotally₀ : (totallyFiltered C 0 : SSet.{u}).Quasicategory
  /-- `F_0 ⊣ J_0` -/
  adj₀ : @FilteredQuotientAdjunction C 0 qcFiltered₀ qcTotally₀
  /-- `S_0(C)` -/
  zero : WaldhausenQCat.{u}
  /-- the identification `S_0(C) ≅ totallyFiltered C 0` of the underlying quasi-categories -/
  zeroIso : zero.carrier ≅ (totallyFiltered C 0 : SSet.{u})
  /-- `E'_m : S_0(C) ⟶ S_m(C)` -/
  zeroConstant : zero ⟶ S.model.totally
  zeroConstant_eq :
    zeroConstant.1 ≫ S.model.totallyIso.hom = zeroIso.hom ≫ zeroFiltration C m
  /-- `I'_{m,k} : S_m(C) ⟶ S_0(C)` -/
  zeroPiece : S.model.totally ⟶ zero
  zeroPiece_eq : zeroPiece.1 ≫ zeroIso.hom =
    S.model.totallyIso.hom ≫ @totalPiece C m k qcFiltered₀ qcTotally₀ adj₀
  /-- `J_0 : S_0(C) ⟶ F_0(C) ≃ C` -/
  zeroInclusion : zero ⟶ C
  zeroInclusion_eq : zeroInclusion.1 = zeroIso.hom ≫ Subcomplex.ι _ ≫ filteredBase C 0
  /-- `F_0 : C ≃ F_0(C) ⟶ S_0(C)` -/
  zeroQuotient : C ⟶ zero
  zeroQuotient_eq : filteredBase C 0 ≫ zeroQuotient.1 ≫ zeroIso.hom = adj₀.quotient.hom
  comm_constant_inclusion : zeroConstant ≫ S.model.inclusion = zeroInclusion ≫ S.model.constant
  retract_zero : WaldhausenQCat.HomEquivalent (zeroConstant ≫ zeroPiece) (𝟙 zero)
  retract_zeroInclusion : WaldhausenQCat.HomEquivalent (zeroInclusion ≫ zeroQuotient) (𝟙 zero)
  retract_inclusion : WaldhausenQCat.HomEquivalent (S.model.inclusion ≫ S.quotient) (𝟙 _)
  comm_constant_quotient :
    WaldhausenQCat.HomEquivalent (S.model.constant ≫ S.quotient) (zeroQuotient ≫ zeroConstant)
  comm_piece_quotient :
    WaldhausenQCat.HomEquivalent (S.quotient ≫ zeroPiece) (S.piece ≫ zeroQuotient)
  /-- the lower left square `J_m ≫ I_{m,0} ≃ I'_{m,0} ≫ J_0`, carried at `k = 0` only -/
  comm_inclusion_piece : k = 0 →
    WaldhausenQCat.HomEquivalent (S.model.inclusion ≫ S.piece) (zeroPiece ≫ zeroInclusion)

/-- `Add(E) ⊆ Thy(E)`: theories satisfying (1) of Th. 7.4: for all `C`, `m ≥ 1`, `k ≤ m`,
`φ(F_m)`, `φ(I_{m,k})` exhibit `φ(F_m(C))` as a product of `φ(S_m(C))` and `φ(F_0(C))`.
Of the equivalent conditions (7.4.1)–(7.4.7) of Th. 7.4, (7.4.1) is the one taken. The ∞-topos `E`
is narrowed to `Fun(J, Kan)`, `J` small, modelled by strict functors `J ⥤ SSet` read up to
pointwise weak equivalence; a theory (`theories J`) is, among its clauses, a strict functor
`Wald∞ ⥤ (J ⥤ SSet)` that sends exact equivalences to pointwise weak equivalences. Only the
predicate on objects is rendered, not the ∞-category `Add(E)`. Not claimed: that a
`FilteredSplitting C m k` exists for every `C`, `m`, `k`.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 7.5.
Catalogue: ht-def-additive-theory-add-e. -/
def additiveTheories (J : Type u) [SmallCategory J] :
    ObjectProperty (WaldhausenQCat.{u} ⥤ J ⥤ SSet.{u}) :=
  fun φ => theories J φ ∧ ∀ (C : WaldhausenQCat.{u}) (m : ℕ) (k : Fin (m + 1)), 1 ≤ m →
    ∀ (S : FilteredSplitting C m k) j,
      IsWeakEquivalence (lift ((φ.map S.quotient).app j) ((φ.map S.piece).app j))

/-- A shear functor `C ⊕ C ⟶ C ⊕ C`, `(X, Y) ↦ (X, X ∨ Y)`, on a direct-sum model: it
keeps the first coordinate, and its second coordinate carries coprojections `pr₁ ⟶ pr₂ ∘ sh`,
`pr₂ ⟶ pr₂ ∘ sh` in `Fun(C ⊕ C, C)` exhibiting it as the pointwise coproduct `pr₁ ∨ pr₂`.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 7.2.
Catalogue: ht-def-grouplike-theory. -/
structure ShearModel (C : WaldhausenQCat.{u}) where
  /-- the direct sum `C ⊕ C` -/
  sum : WaldhausenQCat.{u}
  /-- `sum` is a direct sum of `C` and `C` -/
  model : DirectSumModel C C sum
  /-- the shear `sh : C ⊕ C ⟶ C ⊕ C`, `(X, Y) ↦ (X, X ∨ Y)`, an exact functor -/
  shear : sum ⟶ sum
  shear_fst : shear.1 ≫ model.iso.hom ≫ fst _ _ = model.iso.hom ≫ fst _ _
  /-- the coprojection `ι₁ : pr₁ ⟶ pr₂ ∘ sh`, an edge of `Fun(C ⊕ C, C)` -/
  coprojLeft : Edge (diagramVertex (model.iso.hom ≫ fst _ _))
    (diagramVertex (shear.1 ≫ model.iso.hom ≫ snd _ _))
  /-- the coprojection `ι₂ : pr₂ ⟶ pr₂ ∘ sh`, an edge of `Fun(C ⊕ C, C)` -/
  coprojRight : Edge (diagramVertex (model.iso.hom ≫ snd _ _))
    (diagramVertex (shear.1 ≫ model.iso.hom ≫ snd _ _))
  /-- `pr₂ ∘ sh = pr₁ ∨ pr₂` through `ι₁`, `ι₂`, at every vertex -/
  isCoproduct : IsPointwiseCoproduct coprojLeft coprojRight

/-- A fold (sum) functor `∇ : C ⊕ C ⟶ C`, `(X, Y) ↦ X ∨ Y`, on a direct-sum model, with
coprojections `pr₁ ⟶ ∇`, `pr₂ ⟶ ∇` in `Fun(C ⊕ C, C)` exhibiting it as the pointwise coproduct
`pr₁ ∨ pr₂`; for a pre-additive theory it makes `π₀ φ(C)` a monoid.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 7.2.
Catalogue: ht-def-grouplike-theory. -/
structure FoldModel (C : WaldhausenQCat.{u}) where
  /-- the direct sum `C ⊕ C` -/
  sum : WaldhausenQCat.{u}
  /-- `sum` is a direct sum of `C` and `C` -/
  model : DirectSumModel C C sum
  /-- the fold `∇ : C ⊕ C ⟶ C`, `(X, Y) ↦ X ∨ Y`, an exact functor -/
  fold : sum ⟶ C
  /-- the coprojection `ι₁ : pr₁ ⟶ ∇`, an edge of `Fun(C ⊕ C, C)` -/
  coprojLeft : Edge (diagramVertex (model.iso.hom ≫ fst _ _)) (diagramVertex fold.1)
  /-- the coprojection `ι₂ : pr₂ ⟶ ∇`, an edge of `Fun(C ⊕ C, C)` -/
  coprojRight : Edge (diagramVertex (model.iso.hom ≫ snd _ _)) (diagramVertex fold.1)
  /-- `∇ = pr₁ ∨ pr₂` through `ι₁`, `ι₂`, at every vertex -/
  isCoproduct : IsPointwiseCoproduct coprojLeft coprojRight

/-- A grouplike theory: `φ` is a theory (`φ ∈ Thy(E)`), and every shear functor
`C ⊕ C ⟶ C ⊕ C` induces a bijection of `π₀ φ(C ⊕ C)`. The ∞-topos `E` is narrowed to `J ⥤ SSet`
(`J` small), read up to pointwise weak equivalence, with `π₀` taken at each `j`. Not claimed: that
every `C` admits a `ShearModel`.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 7.2.
Catalogue: ht-def-grouplike-theory. -/
def IsGrouplikeTheory {J : Type u} [SmallCategory J]
    (φ : WaldhausenQCat.{u} ⥤ J ⥤ SSet.{u}) : Prop :=
  theories J φ ∧ ∀ (C : WaldhausenQCat.{u}) (S : ShearModel C) j,
    Function.Bijective (mapπ₀ ((φ.map S.shear).app j))

/-- The additivization `Dφ`: an additive theory and `φ ⟶ Dφ`, initial in the homotopy category
of `Fun(Wald∞, E)` among maps to additive theories (`D` the left adjoint of Th. 7.8).
Only the presheaf case `E = Fun(J, Kan)` of Df. 7.9 is rendered, as strict functors `J ⥤ SSet`.
`φ` is not required to be a theory; a user that needs one carries `theories J φ`. The universal
property is an objectwise universal arrow at `φ` in the homotopy category (the localization at
pointwise weak equivalences), not an equivalence of mapping spaces; the functor `D` itself is not
packaged.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 7.9.
Catalogue: ht-def-additivization. -/
structure Additivization {J : Type u} [SmallCategory J]
    (φ : WaldhausenQCat.{u} ⥤ J ⥤ SSet.{u}) where
  /-- the additivization `Dφ` -/
  obj : WaldhausenQCat.{u} ⥤ J ⥤ SSet.{u}
  additive : additiveTheories J obj
  /-- the unit `φ ⟶ Dφ` -/
  unit : φ ⟶ obj
  universal (ψ : WaldhausenQCat.{u} ⥤ J ⥤ SSet.{u}) : additiveTheories J ψ →
    Function.Bijective fun g : (pointwiseWeakEquivalences J).Q.obj obj ⟶
      (pointwiseWeakEquivalences J).Q.obj ψ => (pointwiseWeakEquivalences J).Q.map unit ≫ g

/-- The two-sided bar construction `B_•(X', X, Y)` of `X' ⟵ X ⟶ Y` in `D(Wald∞)`: a simplicial
presheaf with `B_n = X' ⊕ X^{⊕n} ⊕ Y`, `⊕` the pointwise product, with sums on `X'`, `X`, `Y` and
a zero section of `X` as data. The sums are two-sided unital (as the folds of the biproduct `⊕`
are), with units `act ∘ 0` on `X'`, `0` on `X` and `map ∘ 0` on `Y`. `d_0` is the action
`X' ⊕ X ⟶ X'` (`act`, then the sum of `X'`), `d_n` the action `X ⊕ Y ⟶ Y` (`map`, then the sum
of `Y`), the inner faces sum adjacent coordinates of `X`, and the degeneracies insert the zero
section.
See more: Barwick, On the algebraic K-theory of higher categories, p. 66, unnumbered (within the
proof of Theorem 7.4).
Catalogue: ht-con-two-sided-bar-construction. -/
structure TwoSidedBar (K : ObjectProperty WaldhausenQCat.{u}) where
  /-- `X'` -/
  left : (virtualWaldhausen K).FullSubcategory
  /-- `X` -/
  middle : (virtualWaldhausen K).FullSubcategory
  /-- `Y` -/
  right : (virtualWaldhausen K).FullSubcategory
  /-- the map `X ⟶ X'` along which `X` acts on `X'` -/
  act : middle ⟶ left
  /-- the map `ψ : X ⟶ Y` along which `X` acts on `Y` -/
  map : middle ⟶ right
  /-- the sum `X' ⊕ X' ⟶ X'` -/
  sumLeft : left.obj ⨯ left.obj ⟶ left.obj
  /-- the sum `X ⊕ X ⟶ X` -/
  sum : middle.obj ⨯ middle.obj ⟶ middle.obj
  /-- the sum `Y ⊕ Y ⟶ Y` -/
  sumRight : right.obj ⨯ right.obj ⟶ right.obj
  /-- the zero section `0 : * ⟶ X` -/
  zero : ⊤_ (K.FullSubcategoryᵒᵖ ⥤ SSet.{u}) ⟶ middle.obj
  sumLeft_unit_left :
    prod.lift (terminal.from left.obj ≫ zero ≫ act.hom) (𝟙 left.obj) ≫ sumLeft = 𝟙 left.obj
  sumLeft_unit_right :
    prod.lift (𝟙 left.obj) (terminal.from left.obj ≫ zero ≫ act.hom) ≫ sumLeft = 𝟙 left.obj
  sum_unit_left : prod.lift (terminal.from middle.obj ≫ zero) (𝟙 middle.obj) ≫ sum = 𝟙 middle.obj
  sum_unit_right : prod.lift (𝟙 middle.obj) (terminal.from middle.obj ≫ zero) ≫ sum = 𝟙 middle.obj
  sumRight_unit_left :
    prod.lift (terminal.from right.obj ≫ zero ≫ map.hom) (𝟙 right.obj) ≫ sumRight = 𝟙 right.obj
  sumRight_unit_right :
    prod.lift (𝟙 right.obj) (terminal.from right.obj ≫ zero ≫ map.hom) ≫ sumRight = 𝟙 right.obj
  /-- the simplicial presheaf `B_•(X', X, Y)` -/
  bar : SimplicialObject (K.FullSubcategoryᵒᵖ ⥤ SSet.{u})
  /-- `B_n ≅ X' ⊕ X^{⊕n} ⊕ Y` -/
  level (n : ℕ) : bar.obj (op ⦋n⦌) ≅ barLevel left.obj middle.obj right.obj n
  δ_zero (n : ℕ) : bar.δ 0 ≫ (level n).hom =
    (level (n + 1)).hom ≫ barFaceFirst (prod.map (𝟙 _) act.hom ≫ sumLeft) n
  δ_last (n : ℕ) : bar.δ (Fin.last (n + 1)) ≫ (level n).hom =
    (level (n + 1)).hom ≫ barFaceLast (prod.map map.hom (𝟙 _) ≫ sumRight) n
  δ_inner (n : ℕ) (k : Fin n) : bar.δ k.succ.castSucc ≫ (level n).hom =
    (level (n + 1)).hom ≫ barFaceInner sum n k
  σ_eq (n : ℕ) (i : Fin (n + 1)) : bar.σ i ≫ (level (n + 1)).hom =
    (level n).hom ≫ barDegeneracy zero n i

/-- `|B_•(X', X, Y)|`, the geometric realization: at each `c` the diagonal `SSet.diagonal` of
the bisimplicial set `B_•(c)`, `|B_•|(c)_n = B_n(c)_n` (a homotopy colimit over `Δ^op`).
See more: Barwick, On the algebraic K-theory of higher categories, p. 66, unnumbered (within the
proof of Theorem 7.4).
Catalogue: ht-con-two-sided-bar-construction. -/
def TwoSidedBar.realization {K : ObjectProperty WaldhausenQCat.{u}} (B : TwoSidedBar K) :
    K.FullSubcategoryᵒᵖ ⥤ SSet.{u} where
  obj c := diagonal (B.bar ⋙ (evaluation _ _).obj c)
  map f := Functor.whiskerLeft (Functor.diag SimplexCategoryᵒᵖ)
    (Functor.uncurry.map (B.bar.flip.map f))
  map_id c := (B.bar.flip ⋙ Functor.uncurry ⋙ (Functor.whiskeringLeft _ _ (Type u)).obj
    (Functor.diag SimplexCategoryᵒᵖ)).map_id c
  map_comp f g := (B.bar.flip ⋙ Functor.uncurry ⋙ (Functor.whiskeringLeft _ _ (Type u)).obj
    (Functor.diag SimplexCategoryᵒᵖ)).map_comp f g

end SSet
