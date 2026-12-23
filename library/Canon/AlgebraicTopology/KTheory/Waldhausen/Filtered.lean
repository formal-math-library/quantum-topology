import Canon.AlgebraicTopology.KTheory.Waldhausen.Fibration
import Canon.AlgebraicTopology.KTheory.Waldhausen.Theory

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  Opposite

noncomputable section

namespace SSet

namespace PairStructure

variable {C : SSet.{u}} (I : PairStructure C)

/-- `F(C)`, `m ↦ Fun_Pair((Δ^m)^♯, C)`: filtered objects `X₀ ↪ ⋯ ↪ X_m` of `(C, I)` (the functors
`Δ^m ⟶ C` with every edge ingressive) and `η^*X = X ∘ η`; filtered objects of length `m` are the
vertices of level `m`.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 5.1.
Catalogue: ht-def-filtered-object. -/
abbrev filteredObjects : SimplicialObject SSet.{u} := SSet.filteredObjects C I.mem

/-- `F_m(C)`, the fibre of `F(C) ⟶ NΔᵒᵖ` over `m`: `Fun_Pair((Δ^m)^♯, C)`; for a pair
coCartesian fibration `p`, `F_m(X_s)` is this at the fibre pair structure
`Pair.fibreIngressive p s`.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 5.5.
Catalogue: ht-not-f-c-and-f-m-c-the-categories-of-filtered-objects-of-a-fixed. -/
abbrev filteredLevel (m : ℕ) : SSet.{u} := I.filteredObjects.obj (op ⦋m⦌)

/-- `F_1(C)†`: the smallest pair structure containing the squares `X ⟶ Y` of `F_1(C)` with
(5.6.1) `X₀ ⟶ Y₀` an equivalence and `X₁ ⟶ Y₁` ingressive, or (5.6.2) a pushout square
(`Y₁ = X₁ ⊔_{X₀} Y₀`) with `X₀ ⟶ Y₀` ingressive. In the square `Δ¹ × Δ¹ ⟶ C` of an edge the
first factor is the filtration, the second the transformation.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 5.6.
Catalogue: ht-def-pair-structure-ingressive-morphisms-on-f-1-c. -/
def filteredOneIngressive : PairStructure ((SSet.filteredObjects C I.mem).obj (op ⦋1⦌)) :=
  generatedBy fun η =>
    let s := uncurry (yonedaEquiv.symm η.1)
    (IsEquivalenceEdge (C.δ 2 (squareTriangle s 1)) ∧ I.mem (C.δ 0 (squareTriangle s 0))) ∨
      (IsPushoutTriangles (squareTriangle s 1) (squareTriangle s 0) ∧
        I.mem (C.δ 2 (squareTriangle s 1)))

/-- `F_m(C)†` (fibrewise `F(X/S)†`): the smallest pair structure containing the `f : X ⟶ Y` of
`F_m(C)` such that `η^*f` is ingressive in `F_1(C)` (Df. 5.6) for every `η : Δ¹ ⟶ Δ^m`.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 5.9.
Catalogue: ht-def-pair-structure-on-f-x-s. -/
def filteredIngressive (m : ℕ) : PairStructure ((SSet.filteredObjects C I.mem).obj (op ⦋m⦌)) :=
  generatedBy fun f => ∀ θ : ⦋1⦌ ⟶ ⦋m⦌,
    I.filteredOneIngressive.mem (((SSet.filteredObjects C I.mem).map θ.op).app _ f)

end PairStructure

/-- `S_m(C)†`: `S_m(C)` is a full subpair of `F_m(C)`, an edge being ingressive iff it is in
`F_m(C)†` (Df. 5.9).
See more: Barwick, On the algebraic K-theory of higher categories, Notation 5.14.
Catalogue: ht-con-waldhausen-s-construction. -/
def totallyFilteredIngressive (C : WaldhausenQCat.{u}) (m : ℕ) :
    PairStructure (totallyFiltered C m : SSet.{u}) :=
  PairStructure.generatedBy fun e =>
    (C.ingressive.filteredIngressive m).mem ((Subcomplex.ι (totallyFiltered C m)).app _ e)

namespace Pair

/-- The edge `p ⟶ q` of `R` is ingressive: the row of `Q²` is constant, and the Δ¹-
coordinate too if `p` lies over `∞` (so `0 ↪ 1`, `2 ↪ ∞'`, `2 ↪ ∞`, identities).
See more: Barwick, On the algebraic K-theory of higher categories, Notation 5.7.
Catalogue: ht-not-the-pair-r-and-its-inclusions-of-q2. -/
abbrev IsCylinderIngressive (p q : Fin 2 × Fin 2 × Fin 2) : Prop :=
  p.2.1 = q.2.1 ∧ (p.2 = (1, 1) → p.1 = q.1)

/-- `R`, the pair on `0, 1, 2, ∞', ∞` (`(0, q)` for `q ∈ Q²`, and `∞ = (1, (1, 1))`), the full
subposet of `[1] × Q²` off `{1} × Λ²₀`, with only `0 ↪ 1`, `2 ↪ ∞'`, `2 ↪ ∞` ingressive.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 5.7.
Catalogue: ht-not-the-pair-r-and-its-inclusions-of-q2. -/
def pushoutCylinder : Pair.{u} :=
  ⟨nerve (ULift.{u} {p : Fin 2 × Fin 2 × Fin 2 // p.1 = 0 ∨ p.2 = (1, 1)}), inferInstance,
    { mem := fun e => IsCylinderIngressive (e.obj 0).down.1 (e.obj 1).down.1
      equivalence_mem := fun e he => by
        have h := (PairStructure.levelwise (fun p : ULift.{u} {p : Fin 2 × Fin 2 × Fin 2 //
          p.1 = 0 ∨ p.2 = (1, 1)} => p.down.1) fun _ _ h => h).equivalence_mem e he
        exact (by decide : ∀ p q : Fin 2 × Fin 2 × Fin 2, p = q → IsCylinderIngressive p q) _ _ h
      comp_mem := fun σ => (by decide : ∀ p q r : Fin 2 × Fin 2 × Fin 2, p ≤ q →
        IsCylinderIngressive p q → IsCylinderIngressive q r → IsCylinderIngressive p r) _ _ _
        (show (σ.obj 0).down.1 ≤ (σ.obj 1).down.1 from
          (leOfHom (σ.map (homOfLE (Fin.zero_le 1))) : σ.obj 0 ≤ σ.obj 1)) }⟩

/-- The strict inclusion `Λ₀Q² ↪ R`, `q ↦ (0, q)`.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 5.7.
Catalogue: ht-not-the-pair-r-and-its-inclusions-of-q2. -/
def cornerToCylinder : pushoutCorner.{u} ⟶ pushoutCylinder.{u} :=
  Hom.mk (nerveMap (⟨fun q => ⟨⟨(0, q.down.1), Or.inl rfl⟩⟩, fun _ _ h => ⟨le_rfl, h⟩⟩ :
    ULift.{u} {p : Fin 2 × Fin 2 // p ≠ (1, 1)} →o
      ULift.{u} {p : Fin 2 × Fin 2 × Fin 2 // p.1 = 0 ∨ p.2 = (1, 1)}).monotone.functor)
    fun _ h => (by decide : ∀ a b : Fin 2 × Fin 2, a.1 = b.1 →
      IsCylinderIngressive (0, a) (0, b)) _ _ h

/-- `Q² ≅ Q² × Δ^{i} ↪ [1] × Q²`, `∞ ↦ (i, ∞)`, `q ↦ (0, q)` otherwise.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 5.7.
Catalogue: ht-not-the-pair-r-and-its-inclusions-of-q2. -/
def squareToCylinderFun (i : Fin 2) (q : Fin 2 × Fin 2) : Fin 2 × Fin 2 × Fin 2 :=
  (if q = (1, 1) then i else 0, q)

/-- The strict inclusions `Q² ≅ Q² × Δ^{i} ↪ R` (`i = 0`: `∞ ↦ ∞'`; `i = 1`: `∞ ↦ ∞`).
See more: Barwick, On the algebraic K-theory of higher categories, Notation 5.7.
Catalogue: ht-not-the-pair-r-and-its-inclusions-of-q2. -/
def squareToCylinder (i : Fin 2) : pushoutSquare.{u} ⟶ pushoutCylinder.{u} :=
  Hom.mk (nerveMap (⟨fun q => ⟨⟨squareToCylinderFun i q.down, by
      unfold squareToCylinderFun; split_ifs with h; exacts [Or.inr h, Or.inl rfl]⟩⟩,
    fun a b h => (by decide : ∀ (i : Fin 2) (a b : Fin 2 × Fin 2), a ≤ b →
      squareToCylinderFun i a ≤ squareToCylinderFun i b) i a.down b.down h⟩ :
    ULift.{u} (Fin 2 × Fin 2) →o
      ULift.{u} {p : Fin 2 × Fin 2 × Fin 2 // p.1 = 0 ∨ p.2 = (1, 1)}).monotone.functor)
    fun e h => (by decide : ∀ (i : Fin 2) (a b : Fin 2 × Fin 2), a ≤ b → a.1 = b.1 →
      IsCylinderIngressive (squareToCylinderFun i a) (squareToCylinderFun i b)) i _ _
      (show (e.obj 0).down ≤ (e.obj 1).down from (leOfHom (e.map' 0 1) : e.obj 0 ≤ e.obj 1)) h

variable {X S : Pair.{0}}

/-- `F(X/S) ⟶ NΔᵒᵖ × S` for a pair coCartesian fibration `p : X ⟶ S`: the full subcomplex of
`T'_{π × id_S}(NΔᵒᵖ × X)` on the vertices `(m, s, φ : Δ^m ≅ NM_m ⟶ X_s)` with `φ` a functor of
pairs `(Δ^m)^♯ ⟶ X_s`, i.e. `T_{π × id_S}((NΔᵒᵖ)^♭ × X)`.
See more: Barwick, On the algebraic K-theory of higher categories, Construction 5.3.
Catalogue: ht-con-the-cocartesian-fibration-f-x-s-of-filtered-objects. -/
def filteredFibration (p : X ⟶ S) (T : FunctorCategoryFibration
    (SimplexCategory.PointedOp.nerveProj ▷ S.carrier) (nerve SimplexCategoryᵒᵖ ◁ p.hom)) :
    T.total.Subcomplex :=
  T.total.fullSubcomplex fun v => ∀ e : (pullback (yonedaEquiv.symm v ≫ T.proj)
      (SimplexCategory.PointedOp.nerveProj ▷ S.carrier)) _⦋1⦌,
    X.ingressive.mem ((T.vertexMap v ≫ snd _ _).app _ e)

/-- `S(X/S) ⊆ F(X/S)`, the full subpair of totally filtered objects: `φ(0)` is a zero object of
the fibre `X_s`; its fibre over `m` (`S = Δ⁰`) is `S_m(X) = SSet.totallyFiltered`.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 5.14.
Catalogue: ht-con-waldhausen-s-construction. -/
def sConstruction (p : X ⟶ S) (T : FunctorCategoryFibration
    (SimplexCategory.PointedOp.nerveProj ▷ S.carrier) (nerve SimplexCategoryᵒᵖ ◁ p.hom)) :
    T.total.Subcomplex :=
  filteredFibration p T ⊓ T.total.fullSubcomplex fun v =>
    let P := pullback (yonedaEquiv.symm v ≫ T.proj)
      (SimplexCategory.PointedOp.nerveProj ▷ S.carrier)
    let a : P ⟶ nerve SimplexCategory.PointedOp := pullback.snd _ _ ≫ fst _ _
    let s : P ⟶ S.carrier := pullback.snd _ _ ≫ snd _ _
    ∀ y : P _⦋0⦌, nerveEquiv (a.app _ y) =
        SimplexCategory.PointedOp.mk (nerveEquiv (a.app _ y)).unop.base.len 0 →
      ∃ z : (fiber p.hom (s.app _ y)) _⦋0⦌, IsZeroVertex _ z ∧
        (pullback.fst _ _ : fiber p.hom _ ⟶ X.carrier).app _ z = (T.vertexMap v ≫ snd _ _).app _ y

end Pair

variable (C : WaldhausenQCat.{u}) {X B : Pair.{u}}

/-- `H(C, (X/S)) ⊆ H'(C, (X/S)) = T'_{pr}(X)` (`Mor_S(K, H') = Mor_S(C × K, X)`): the full
subcomplex on the vertices `(s, φ)` with `φ : C ⟶ X_s` an exact functor of Waldhausen ∞-categories.
See more: Barwick, On the algebraic K-theory of higher categories, Construction 4.18.
Catalogue: ht-con-the-left-fibration-h-c-x-s-and-the-functor-h-classifying-col. -/
def exactMappingFibration (p : X ⟶ B)
    (T : FunctorCategoryFibration (snd C.carrier B.carrier) p.hom) :
    T.total.Subcomplex :=
  T.total.fullSubcomplex fun v => ∃ (j : C.carrier ⟶ pullback (yonedaEquiv.symm v ≫ T.proj)
      (snd C.carrier B.carrier)) (φ : C.carrier ⟶ fiber p.hom (T.proj.app _ v)),
    j ≫ pullback.snd _ _ = lift (𝟙 _) (const (T.proj.app _ v)) ∧
      φ ≫ pullback.fst _ _ = j ≫ T.vertexMap v ∧ C.ingressive.IsExact φ ∧
        ∀ e, C.ingressive.mem e → (Pair.fibreIngressive p _).mem (φ.app _ e)

/-- `ι_S H(C, (X/S))`: the subcategory of `H(C, (X/S))` of the edges coCartesian for its projection
to `S`, a left fibration over `S`.
See more: Barwick, On the algebraic K-theory of higher categories, Construction 4.18.
Catalogue: ht-con-the-left-fibration-h-c-x-s-and-the-functor-h-classifying-col. -/
def exactMappingCore (p : X ⟶ B) (T : FunctorCategoryFibration (snd C.carrier B.carrier) p.hom) :
    (exactMappingFibration C p T : SSet.{u}).Subcomplex :=
  cocartesianCore (Subcomplex.ι (exactMappingFibration C p T) ≫ T.proj)

/-- Theories valued in pointed objects `E_* = E_{*/}` of `E = Fun(J, Kan)`: functors
`Wald∞ ⟶ E_*` whose underlying `Wald∞ ⟶ E` is a theory (reduced, finitary, inverting exact
equivalences).
See more: Barwick, On the algebraic K-theory of higher categories, Part 2 introduction, p. 43, prose.
Catalogue: ht-def-theory-functor-from-wald-to-pointed-objects-of-an-topos. -/
def pointedTheories (J : Type u) [SmallCategory J] :
    ObjectProperty (WaldhausenQCat.{u} ⥤ Under ((Functor.const J).obj (Δ[0] : SSet.{u}))) :=
  fun φ => theories J (φ ⋙ Under.forget _)

end SSet
