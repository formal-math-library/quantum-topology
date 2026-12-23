/-
The strings of right exact functors are labelled by the cells of `Cat_ℂ`.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.LabelledStrings
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.ProductMaps
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RexPoints
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.SwapReading
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.UnitReading

/-!
# Labels of the strings of right exact functors

Every point over `⟨1⟩` of the diagram of strings of right exact displayed functors is labelled by a
finitely cocomplete linear category, and products of categories label points over `⟨2⟩`.

## Main results

* `FurtherProofs.CatC.exists_isStringLabelling`
-/

open CategoryTheory HigherCat HigherFusion Simplicial Opposite
open BraidedDualizability.BrTensModel.Universe
open TensorCat (foldMorphism swapMorphism)

noncomputable section

namespace FurtherProofs.CatC

open Displayed

/-- A point over `⟨2⟩` that reads a product of the labels of its images. -/
structure IsProductPoint (w : RexPoint (2 : ℕ)) (τ : CatCProducts) {x y z : RexPoint (1 : ℕ)}
    (a : Labelled x.val τ.1) (b : Labelled y.val τ.2.1) (c : Labelled z.val τ.2.2.1) : Prop where
  first : w.val.restrict (SegalGamma.segalMorphism 2 0) OrderHom.id = x.val
  second : w.val.restrict (SegalGamma.segalMorphism 2 1) OrderHom.id = y.val
  total : w.val.restrict foldMorphism OrderHom.id = z.val
  isProductReading : IsProductReading (V := w.val) (τ := τ)
    (Map.fib (eqToHom first) 0 (𝟙 _) ⋙ a.functor) (Map.fib (eqToHom second) 0 (𝟙 _) ⋙ b.functor)
    (Map.fib (eqToHom total) 0 (𝟙 _) ⋙ c.functor)

variable {w w' : RexPoint (2 : ℕ)} {τ τ' : CatCProducts} {x y z x' y' z' : RexPoint (1 : ℕ)}
  {a : Labelled x.val τ.1} {b : Labelled y.val τ.2.1} {c : Labelled z.val τ.2.2.1}
  {a' : Labelled x'.val τ'.1} {b' : Labelled y'.val τ'.2.1} {c' : Labelled z'.val τ'.2.2.1}

/-- Functors on the factors and on the products with a comparison label strings over `⟨2⟩`. -/
theorem IsProductPoint.exists_strings (h : IsProductPoint w τ a b c)
    (h' : IsProductPoint w' τ' a' b' c') :
    ∃ (U : CatCProductHom τ τ' → Strings ![w, w'])
      (α : ∀ p, (columnMap rexDiagram (SegalGamma.segalMorphism 2 0) _).obj (U p).obj ≅
        ((functorString a a').obj p.1).obj)
      (β : ∀ p, (columnMap rexDiagram (SegalGamma.segalMorphism 2 1) _).obj (U p).obj ≅
        ((functorString b b').obj p.2.1).obj)
      (γ : ∀ p, (columnMap rexDiagram foldMorphism _).obj (U p).obj ≅
        ((functorString c c').obj p.2.2.1).obj),
      ∀ {p q : CatCProductHom τ τ'} (s : CatCProductHomTwo p q), ∃ u : (U p).obj ⟶ (U q).obj,
        (columnMap rexDiagram (SegalGamma.segalMorphism 2 0) _).map u ≫ (α q).hom =
            (α p).hom ≫ ((functorString a a').map s.1.1).hom ∧
          (columnMap rexDiagram (SegalGamma.segalMorphism 2 1) _).map u ≫ (β q).hom =
              (β p).hom ≫ ((functorString b b').map s.1.2.1).hom ∧
            (columnMap rexDiagram foldMorphism _).map u ≫ (γ q).hom =
              (γ p).hom ≫ ((functorString c c').map s.1.2.2).hom := by
  have h₀ := exists_productMaps w.isRexFamily w'.isRexFamily h.isProductReading h'.isProductReading
  obtain ⟨U, e₁, e₂, e₃, hU⟩ := h₀
  have h₁ := exists_restrict_iso _ h.first h'.first a a' U (fun p => p.1) fun p => e₁ p
  have h₂ := exists_restrict_iso _ h.second h'.second b b' U (fun p => p.2.1) fun p => e₂ p
  have h₃ := exists_restrict_iso _ h.total h'.total c c' U (fun p => p.2.2.1) fun p => e₃ p
  obtain ⟨α, hα⟩ := h₁
  obtain ⟨β, hβ⟩ := h₂
  obtain ⟨γ, hγ⟩ := h₃
  refine ⟨fun p => (edgeString w w').obj (U p), α, β, γ, fun {p q} s => ?_⟩
  have hs := hU s
  obtain ⟨u, k₁, k₂, k₃⟩ := hs
  exact ⟨((edgeString w w').map u).hom, hα k₁, hβ k₂, hγ k₃⟩

/-- Exchange of the points of `⟨2⟩` exchanges the factors of a product. -/
theorem IsProductPoint.swap (h : IsProductPoint w τ a b c) (T' : CatCProduct τ.2.1 τ.1 τ.2.2.1)
    (e : τ.2.2.2.1.flip ≅ T'.1) :
    IsProductPoint ((columnMap rexDiagram swapMorphism _).obj w) ⟨τ.2.1, τ.1, τ.2.2.1, T'⟩ b a c :=
  have hs {f g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)} (hf : swapMorphism ≫ f = g) :
      (w.val.restrict swapMorphism OrderHom.id).restrict f OrderHom.id =
        w.val.restrict g OrderHom.id :=
    congrArg (fun f => w.val.restrict f OrderHom.id) hf
  ⟨(hs TensorCat.swapMorphism_comp_segalMorphism_zero).trans h.second,
    (hs TensorCat.swapMorphism_comp_segalMorphism_one).trans h.first,
    (hs TensorCat.swapMorphism_comp_foldMorphism).trans h.total,
    h.isProductReading.swap w.isRexFamily T' e _ _ _⟩

/-- The strings of right exact functors are labelled by the cells of `Cat_ℂ`. -/
theorem exists_isStringLabelling : ∃ o L t, IsStringLabelling rexDiagram o L t := by
  have h := exists_rexPoints
  obtain ⟨o, ε, t, h₁, h₂, h₃, ho, ht⟩ := h
  let o' (A : CatCObj) : RexPoint (1 : ℕ) := ⟨o A, (ho A).1.prop⟩
  let t' (τ : CatCProducts) : RexPoint (2 : ℕ) := ⟨t τ, (ht τ).1.prop⟩
  let a (A : CatCObj) : Labelled (o' A).val A := ⟨(ho A).1, ε A, (ho A).2⟩
  have h' (τ : CatCProducts) : IsProductPoint (t' τ) τ (a τ.1) (a τ.2.1) (a τ.2.2.1) :=
    ⟨h₁ τ, h₂ τ, h₃ τ, (ht τ).2⟩
  refine ⟨o', fun A B => functorString (a A) (a B), t',
    { isEquivalence := fun A B => ?_
      one_id := fun A => nonempty_functorString_id_iso (a A)
      composition := fun A B E => exists_composition_functorString (a A) (a B) (a E)
      obj_essSurj := fun x => ?_
      unit := ?_
      first := fun τ => Condition.Cell.ext_val (h₁ τ)
      second := fun τ => Condition.Cell.ext_val (h₂ τ)
      total := fun τ => Condition.Cell.ext_val (h₃ τ)
      product := fun τ τ' => (h' τ).exists_strings (h' τ')
      exchange := fun β => ?_ }⟩
  · have := isEquivalence_edgeString (o' A) (o' B)
    exact inferInstanceAs ((a A).label (a B) ⋙ edgeString _ _).IsEquivalence
  · obtain ⟨A, δ, hδ⟩ := (RexPoint.isRexFamily x).exists_isReading
    exact ⟨A, exists_isInvertibleString (a A) ⟨RexPoint.isRexFamily x, δ, hδ⟩⟩
  · obtain ⟨V, hV, -⟩ := exists_isRexFamily 0 Fin.elim0
    obtain ⟨δ, hδ⟩ := hV.exists_isReading_unit
    let e : RexPoint (0 : ℕ) := ⟨V, hV.prop⟩
    let x : RexPoint (1 : ℕ) := (columnMap rexDiagram (SegalGamma.unitHom (1 : ℕ)) _).obj e
    exact ⟨e, exists_isInvertibleString (x := x) ⟨x.isRexFamily, δ, hδ.1, hδ.2⟩ (a catCVect)⟩
  · obtain ⟨e⟩ := β.2.2.down
    have hβ := ((h' β.1).swap β.2.1 e).exists_strings (h' ⟨β.1.2.1, β.1.1, β.1.2.2.1, β.2.1⟩)
    obtain ⟨U, α₁, α₂, α₃, -⟩ := hβ
    let p : CatCProductHom ⟨β.1.2.1, β.1.1, β.1.2.2.1, β.2.1⟩ ⟨β.1.2.1, β.1.1, β.1.2.2.1, β.2.1⟩ :=
      ⟨𝟙 _, 𝟙 _, 𝟙 _, Iso.refl β.2.1.1⟩
    exact ⟨U p, ⟨α₁ p⟩, ⟨α₂ p⟩, ⟨α₃ p⟩⟩

end FurtherProofs.CatC
