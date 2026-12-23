import Canon.AlgebraicTopology.KTheory.Waldhausen.Pair

universe u

open CategoryTheory Simplicial MonoidalClosed Opposite

noncomputable section

namespace SSet

namespace PairStructure

/-- A pair structure `C†` on `C` satisfies Waldhausen's axioms: (2.7.1) `C` has a zero object;
(2.7.2) every `0 ⟶ X` out of a zero object is ingressive; (2.7.3) every corner `X ⟵ X'' ↪ Y''`
with `X'' ↪ Y''` ingressive has a pushout square; (2.7.4) in a pushout square the edge `X ⟶ Y`
opposite an ingressive `X'' ↪ Y''` is ingressive.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 2.7 (2.7.1)-(2.7.4).
Catalogue: ht-def-waldhausen-category. -/
structure IsWaldhausen {X : SSet.{u}} (I : PairStructure X) : Prop where
  exists_zero : ∃ z, IsZeroVertex X z
  zero_ingressive ⦃z x : X _⦋0⦌⦄ (e : Edge z x) : IsZeroVertex X z → I.mem e.edge
  exists_pushout ⦃x'' x y'' : X _⦋0⦌⦄ (f'' : Edge x'' y'') (g'' : Edge x'' x) :
    I.mem f''.edge → ∃ (y : X _⦋0⦌) (g : Edge y'' y) (f : Edge x y)
      (h : Edge x'' y) (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h),
      IsPushoutSquare τ₁ τ₂
  pushout_ingressive ⦃x'' x y'' y : X _⦋0⦌⦄ ⦃f'' : Edge x'' y''⦄ ⦃g : Edge y'' y⦄
    ⦃g'' : Edge x'' x⦄ ⦃f : Edge x y⦄ ⦃h : Edge x'' y⦄ (τ₁ : Edge.CompStruct f'' g h)
    (τ₂ : Edge.CompStruct g'' f h) : IsPushoutSquare τ₁ τ₂ → I.mem f''.edge → I.mem f.edge

/-- `ψ : C ⟶ D` is *exact* for the ingressives `C†`: (2.7.5) it preserves zero objects; (2.7.6) it
preserves pushout squares `σ₁ : g ∘ f'' = h`, `σ₂` along ingressives `f'' = d₂σ₁`.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 2.7 (2.7.5)-(2.7.6).
Catalogue: ht-def-exact-functor-of-waldhausen-categories. -/
def IsExact {X Y : SSet.{u}} (I : PairStructure X) (F : X ⟶ Y) : Prop :=
  (∀ z, IsZeroVertex X z → IsZeroVertex Y (F.app _ z)) ∧
    ∀ σ₁ σ₂ : X _⦋2⦌, IsPushoutTriangles σ₁ σ₂ → I.mem (X.δ 2 σ₁) →
      IsPushoutTriangles (F.app _ σ₁) (F.app _ σ₂)

/-- On the nerve of a preorder `C`, the edges `c ⟶ c'` with `φ c = φ c'`, for `φ : C → P`
monotone into a poset `P` (an equivalence is invertible in `hN(C)`, so its image in `P` is).
See more: Barwick, On the algebraic K-theory of higher categories, 2.8.
Catalogue: ht-not-the-pair-shapes-2-and-q2-for-pushout-corners. -/
def levelwise {C : Type u} [Preorder C] {P : Type} [PartialOrder P] (φ : C → P)
    (hφ : Monotone φ) : PairStructure (nerve C) where
  mem e := φ (e.obj 0) = φ (e.obj 1)
  equivalence_mem e he := by
    let F : ((truncation 2).obj (nerve C)).HomotopyCategory ⥤ P :=
      Truncated.HomotopyCategory.lift (fun x => φ (x.obj 0))
        (fun {x y} e => homOfLE (by
          obtain ⟨e, rfl, rfl⟩ := e
          exact hφ (leOfHom (e.map (homOfLE (Fin.zero_le 1))))))
        (fun _ => Subsingleton.elim _ _) (fun _ => Subsingleton.elim _ _)
    exact le_antisymm (hφ (leOfHom (e.map (homOfLE (Fin.zero_le 1)))))
      (leOfHom (F.mapIso (@asIso _ _ _ _ (Truncated.HomotopyCategory.homMk
        (Edge.mk' e).toTruncated) he)).inv)
  comp_mem _ h₂ h₀ := h₂.trans h₀

end PairStructure

namespace Pair

/-- `Q² = ((Λ²₀)^▷, Δ^{0,1} ⊔ Δ^{2,∞}) ≅ (Δ¹)^♭ × (Δ¹)^♯`: `N((Fin 2)²)`, `0, 1, 2, ∞ = (0,0),
(0,1), (1,0), (1,1)`; ingressive: edges of constant first coordinate (`0 ↪ 1`, `2 ↪ ∞`, identities).
See more: Barwick, On the algebraic K-theory of higher categories, 2.8.
Catalogue: ht-not-the-pair-shapes-2-and-q2-for-pushout-corners. -/
def pushoutSquare : Pair.{u} :=
  ⟨nerve (ULift.{u} (Fin 2 × Fin 2)), inferInstance,
    PairStructure.levelwise (fun p => p.down.1) fun _ _ h => h.1⟩

/-- `Λ₀◁2`, the pair `(Λ²₀, Δ^{0,1} ⊔ Δ^{2})`: the corner `2 ⟵ 0 ↪ 1` of `Q²` (the nerve of its
full subposet without `∞`), with `0 ↪ 1` and the identities ingressive.
See more: Barwick, On the algebraic K-theory of higher categories, 2.8.
Catalogue: ht-not-the-pair-shapes-2-and-q2-for-pushout-corners. -/
def pushoutCorner : Pair.{u} :=
  ⟨nerve (ULift.{u} {p : Fin 2 × Fin 2 // p ≠ (1, 1)}), inferInstance,
    PairStructure.levelwise (fun p => p.down.1.1) fun _ _ h => h.1⟩

/-- The strict inclusion of pairs `Λ₀◁2 ↪ Q²`.
See more: Barwick, On the algebraic K-theory of higher categories, 2.8.
Catalogue: ht-not-the-pair-shapes-2-and-q2-for-pushout-corners. -/
def pushoutCornerInclusion : pushoutCorner.{u} ⟶ pushoutSquare.{u} :=
  Hom.mk (nerveMap (⟨fun p => ⟨p.down.1⟩, fun _ _ h => h⟩ :
    ULift.{u} {p : Fin 2 × Fin 2 // p ≠ (1, 1)} →o ULift.{u} (Fin 2 × Fin 2)).monotone.functor)
    fun _ h => h

/-- A functor of pairs is *exact*: (2.7.5)-(2.7.6) for the ingressives of its source.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 2.7 (2.7.5)-(2.7.6).
Catalogue: ht-def-exact-functor-of-waldhausen-categories. -/
def Hom.IsExact {P Q : Pair.{u}} (F : P ⟶ Q) : Prop := P.ingressive.IsExact F.hom

end Pair

namespace WaldhausenQCat

/-- The underlying pair `(C, C†)` of a Waldhausen ∞-category.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 2.7 (2.7.1)-(2.7.4).
Catalogue: ht-def-waldhausen-category. -/
def toPair (C : WaldhausenQCat.{u}) : Pair.{u} := ⟨C.carrier, C.quasicategory, C.ingressive⟩

/-- A pair satisfying Waldhausen's axioms, as a Waldhausen ∞-category.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 2.7 (2.7.1)-(2.7.4).
Catalogue: ht-def-waldhausen-category. -/
def ofPair (P : Pair.{u}) (h : P.ingressive.IsWaldhausen) : WaldhausenQCat.{u} :=
  ⟨P.carrier, P.quasicategory, P.ingressive, h.exists_zero, h.zero_ingressive, h.exists_pushout,
    h.pushout_ingressive⟩

/-- A *Waldhausen subcategory* of `C`: a subpair `D ⊆ C` satisfying Waldhausen's axioms (`D` is a
quasi-category as a subcategory of one) with exact inclusion `D ↪ C`.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 2.7, final paragraph.
Catalogue: ht-def-waldhausen-subcategory. -/
structure Subcategory (C : WaldhausenQCat.{u}) extends Pair.Subpair C.toPair where
  isWaldhausen : ingressive.IsWaldhausen
  isExact : ingressive.IsExact obj.ι

/-- `Wald∞ ⊆ Pair∞` on underlying categories (exact functors to functors of pairs).
See more: Barwick, On the algebraic K-theory of higher categories, Notation 2.13.
Catalogue: ht-con-the-category-wald-of-waldhausen-categories. -/
def forgetToPair : WaldhausenQCat.{u} ⥤ Pair.{u} where
  obj := toPair
  map F := Pair.Hom.mk F.1 F.2.1

/-- `FunWald∞(C, D)`: the full subcategory of `Fun(C, D)` spanned by the exact functors.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 2.13.
Catalogue: ht-con-the-category-wald-of-waldhausen-categories. -/
def funWald (C D : WaldhausenQCat.{u}) : ((ihom C.carrier).obj D.carrier).Subcomplex :=
  fullSubcomplex _ fun F => IsExact C D (homOfVertex F)

/-- `Wald∞^Δ(C, D) = ι FunWald∞(C, D)`, the mapping space of `Wald∞^Δ`.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 2.13.
Catalogue: ht-con-the-category-wald-of-waldhausen-categories. -/
def mapSpace (C D : WaldhausenQCat.{u}) : SSet.{u} := (funWald C D).toSSet.isoCore.toSSet

end WaldhausenQCat

/-- A *coWaldhausen ∞-category*: a quasi-category `C` with egressives `(Cᵒᵖ)†` (a pair structure
on `Cᵒᵖ`) such that `(Cᵒᵖ, (Cᵒᵖ)†)` satisfies Waldhausen's axioms.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 2.16.
Catalogue: ht-def-cowaldhausen-category. -/
structure CoWaldhausenQCat where
  /-- the underlying quasi-category `C` -/
  carrier : SSet.{u}
  quasicategory : carrier.Quasicategory
  /-- the egressives, as the pair structure `(Cᵒᵖ)†` -/
  egressive : PairStructure carrier.op
  isWaldhausen : egressive.IsWaldhausen

namespace CoWaldhausenQCat

/-- `ψ : C ⟶ D` of coWaldhausen ∞-categories is *exact*: `ψᵒᵖ` is an exact functor of pairs.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 2.16.
Catalogue: ht-def-cowaldhausen-category. -/
def IsExact (C D : CoWaldhausenQCat.{u}) (F : C.carrier ⟶ D.carrier) : Prop :=
  (∀ e, C.egressive.mem e → D.egressive.mem ((opFunctor.map F).app _ e)) ∧
    C.egressive.IsExact (opFunctor.map F)

/-- `coWald`: coWaldhausen ∞-categories and exact functors (a strict category).
See more: Barwick, On the algebraic K-theory of higher categories, Notation 2.17.
Catalogue: ht-con-the-category-cowald-of-cowaldhausen-categories. -/
instance category : Category CoWaldhausenQCat.{u} where
  Hom C D := {F : C.carrier ⟶ D.carrier // IsExact C D F}
  id C := ⟨𝟙 _, by
    rw [IsExact, CategoryTheory.Functor.map_id]; exact ⟨fun _ => id, fun _ => id, fun _ _ h _ => h⟩⟩
  comp {C D E} F G := ⟨F.1 ≫ G.1, by
    obtain ⟨⟨hF₁, hF₂, hF₃⟩, ⟨hG₁, hG₂, hG₃⟩⟩ := And.intro F.2 G.2
    rw [IsExact, CategoryTheory.Functor.map_comp]
    refine ⟨fun e h => hG₁ _ (hF₁ e h), fun z h => hG₂ _ (hF₂ z h),
      fun σ₁ σ₂ h hi => hG₃ _ _ (hF₃ σ₁ σ₂ h hi) ?_⟩
    have := hF₁ _ hi
    simp only [SimplicialObject.δ] at this ⊢
    rwa [NatTrans.naturality_apply] at this⟩
  id_comp F := Subtype.ext (Category.id_comp F.1)
  comp_id F := Subtype.ext (Category.comp_id F.1)
  assoc F G H := Subtype.ext (Category.assoc F.1 G.1 H.1)

/-- `FuncoWald(C, D)`: the full subcategory of `Fun(C, D)` spanned by the exact functors.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 2.17.
Catalogue: ht-con-the-category-cowald-of-cowaldhausen-categories. -/
def funCoWald (C D : CoWaldhausenQCat.{u}) : ((ihom C.carrier).obj D.carrier).Subcomplex :=
  fullSubcomplex _ fun F => IsExact C D (homOfVertex F)

/-- `coWald^Δ(C, D) = ι FuncoWald(C, D)`, the mapping space of `coWald^Δ`.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 2.17.
Catalogue: ht-con-the-category-cowald-of-cowaldhausen-categories. -/
def mapSpace (C D : CoWaldhausenQCat.{u}) : SSet.{u} := (funCoWald C D).toSSet.isoCore.toSSet

end CoWaldhausenQCat

end SSet
