/-
2-morphisms of 2-vector spaces are maps of right exact displayed functors.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RepresentedRex
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RepresentedStrings
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RexEdgeMaps
import Canon.Lemmas.FurtherProofs.CatC.Proofs.TwoVectFunctors

/-!
# 2-morphisms as maps of displayed functors

A displayed functor between the displayed categories that two 1-morphisms with the same ends
represent is composition with maps of the composites of the 1-morphisms out of the unit. For
2-vector spaces these come from a 2-morphism.

## Main results

* `FurtherProofs.CatC.Skeleton.exists_comp_eq`: displayed functors are natural maps of composites.
* `FurtherProofs.CatC.bijective_cellFunctor`: the 2-morphisms of 2-vector spaces are the displayed
  functors.
-/

open CategoryTheory CategoryTheory.Limits HigherCat Simplicial Opposite Bicategory

noncomputable section

namespace FurtherProofs.CatC

variable {Q : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{0, 0}} [IsStringGamma Q] {m : SegalGamma}

/-- The unit law depends on the identity only. -/
theorem unitor_comp_heq {u f f' w : Simplices Q 1 m} {p : Simplices Q 0 m}
    (hu : (vertex 1).obj u = p) (hf : f = one.obj p) (hf' : f' = one.obj p)
    (h : (vertex 1).obj u = (vertex 0).obj f) (h' : (vertex 1).obj u = (vertex 0).obj f')
    (a : u ⟶ w) : HEq (unitor hu hf h ≫ a) (unitor hu hf' h' ≫ a) := by
  subst hf hf'
  rfl

namespace Skeleton

/-- The edge of a string of length one as a 1-morphism between given objects. -/
abbrev hom (X : Skeleton Q m (Fin 2)) {p q : StringBicat Q m} (h₀ : X.pt 0 = p) (h₁ : X.pt 1 = q) :
    p ⟶ q :=
  ⟨X.edge (Fin.zero_le 1), (X.vertex_zero _).trans h₀, (X.vertex_one _).trans h₁⟩

variable (b : ∀ k, StringBicat Q k) (sc : ℂ → (𝟙 (b (1 : ℕ)) ⟶ 𝟙 (b (1 : ℕ))))

/-- A 1-morphism out of the unit as an object. -/
abbrev homOb {P : Type} [Preorder P] (X : Skeleton Q m P) {i : P} {p : StringBicat Q m}
    (hp : X.pt i = p) (u : b m ⟶ p) : (X.represented b sc).Ob i (𝟙 m) :=
  ⟨u.val, u.source, u.target.trans hp.symm⟩

variable {X X' : Skeleton Q m (Fin 2)} {p q : StringBicat Q m}

/-- A displayed functor that is the identity on the vertices is composition with natural maps of
composites. -/
theorem exists_comp_eq (h₀ : X.pt 0 = p) (h₁ : X.pt 1 = q) (h₀' : X'.pt 0 = p) (h₁' : X'.pt 1 = q)
    {T : X'.represented b sc ⟶ X.represented b sc} (hT : Displayed.IsVertical T) :
    ∃ τ : postcomp (b m) (X.hom h₀ h₁) ⟶ postcomp (b m) (X'.hom h₀' h₁'),
      ∀ {u : b m ⟶ p} {w : b m ⟶ q} (a : u ≫ X'.hom h₀' h₁' ⟶ w),
        HEq (T.map (h := Fin.zero_le 1) (g := 𝟙 m) (x := X'.homOb b sc h₀' u)
          (y := X'.homOb b sc h₁' w) a) (τ.app u ≫ a) := by
  have h₂ {i : Fin 2} {x y : (X'.represented b sc).Ob i (𝟙 m)}
      (a : (X'.represented b sc).Hom (le_refl i) (r := 𝟙 m) (𝟙 m) x y) : HEq (T.map a) a :=
    hT.map_heq a
  have h₃ {i : Fin 2} {k : SegalGamma} {r : m ⟶ k} (x : (X'.represented b sc).Ob i r) :
    HEq (T.obj x) x := hT.obj_heq x
  clear hT
  have hX : X'.pt = X.pt := funext (Fin.forall_fin_two.2 ⟨h₀'.trans h₀.symm, h₁'.trans h₁.symm⟩)
  obtain ⟨pt', edge', tri', a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉⟩ := X'
  obtain rfl : pt' = X.pt := hX
  obtain ⟨o, μ, hid, hcomp⟩ := T
  obtain rfl : @o = fun {_ _ _} x => x := by
    funext i k r x
    exact eq_of_heq (h₃ x)
  let X' : Skeleton Q m (Fin 2) := ⟨X.pt, edge', tri', a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉⟩
  let ν {u : b m ⟶ p} {w : b m ⟶ q} (a : u ≫ X'.hom h₀' h₁' ⟶ w) : u ≫ X.hom h₀ h₁ ⟶ w :=
    μ (h := Fin.zero_le 1) (g := 𝟙 m) (x := X'.homOb b sc h₀' u) (y := X'.homOb b sc h₁' w) a
  have h₄ {i : Fin 2} {x y : (X.represented b sc).Ob i (𝟙 m)} (c : x.1 ⟶ y.1) :
      μ (h := le_refl i) (r := 𝟙 m) (g := 𝟙 m) (x := x) (y := y) (ofMap (x := X') c) =
        (ofMap c : (X.represented b sc).Hom (le_refl i) (r := 𝟙 m) (𝟙 m) x y) :=
    eq_of_heq ((h₂ (x := x) (y := y) (ofMap (x := X') c)).trans
      (unitor_comp_heq x.2.2 (X'.edge_refl i) (X.edge_refl i)
        (X'.vertex_eq_zero (r := 𝟙 m) (le_refl i) x.2.2)
        (X.vertex_eq_zero (r := 𝟙 m) (le_refl i) x.2.2) c))
  have key₁ {u : b m ⟶ p} {w w' : b m ⟶ q} (a : u ≫ X'.hom h₀' h₁' ⟶ w) (c : w ⟶ w') :
      ν (a ≫ c) = ν a ≫ c := by
    have e₁ := comp_ofMap (x := X') (b := b) (sc := sc) (h := Fin.zero_le 1) (r := 𝟙 m) (g := 𝟙 m)
      (g' := 𝟙 m) (u := X'.homOb b sc h₀' u) (w := X'.homOb b sc h₁' w)
        (z := X'.homOb b sc h₁' w') a c
    have e₂ := comp_ofMap (x := X) (b := b) (sc := sc) (h := Fin.zero_le 1) (r := 𝟙 m) (g := 𝟙 m)
      (g' := 𝟙 m) (u := X.homOb b sc h₀ u) (w := X.homOb b sc h₁ w) (z := X.homOb b sc h₁ w')
        (ν a) c
    have e₃ := hcomp (h := Fin.zero_le 1) (h' := le_refl 1) (r := 𝟙 m) (g := 𝟙 m) (g' := 𝟙 m)
      (x := X'.homOb b sc h₀' u) (y := X'.homOb b sc h₁' w) (z := X'.homOb b sc h₁' w') a (ofMap c)
    refine Eq.trans ?_ (e₃.trans (Eq.trans ?_ e₂))
    · exact congrArg (μ (h := Fin.zero_le 1) (g := 𝟙 m) (x := X'.homOb b sc h₀' u)
        (y := X'.homOb b sc h₁' w')) e₁.symm
    · exact Displayed.comp_congr_right (W := X.represented b sc) (h := Fin.zero_le 1)
        (h' := le_refl 1) (r := 𝟙 m) (g := 𝟙 m) (g' := 𝟙 m) (x := X.homOb b sc h₀ u)
          (y := X.homOb b sc h₁ w) (z := X.homOb b sc h₁ w') (ν a)
            (h₄ (x := X.homOb b sc h₁ w) (y := X.homOb b sc h₁ w') c)
  have key₂ {u v : b m ⟶ p} {w : b m ⟶ q} (c : u ⟶ v) (a : v ≫ X'.hom h₀' h₁' ⟶ w) :
      ν (c ▷ X'.hom h₀' h₁' ≫ a) = c ▷ X.hom h₀ h₁ ≫ ν a := by
    have e₁ := ofMap_comp (x := X') (b := b) (sc := sc) (h := Fin.zero_le 1) (r := 𝟙 m) (g := 𝟙 m)
      (g' := 𝟙 m) (u := X'.homOb b sc h₀' u) (w := X'.homOb b sc h₀' v)
        (z := X'.homOb b sc h₁' w) c a
    have e₂ := ofMap_comp (x := X) (b := b) (sc := sc) (h := Fin.zero_le 1) (r := 𝟙 m) (g := 𝟙 m)
      (g' := 𝟙 m) (u := X.homOb b sc h₀ u) (w := X.homOb b sc h₀ v) (z := X.homOb b sc h₁ w)
        c (ν a)
    have e₃ := hcomp (h := le_refl 0) (h' := Fin.zero_le 1) (r := 𝟙 m) (g := 𝟙 m) (g' := 𝟙 m)
      (x := X'.homOb b sc h₀' u) (y := X'.homOb b sc h₀' v) (z := X'.homOb b sc h₁' w) (ofMap c) a
    refine Eq.trans ?_ (e₃.trans (Eq.trans ?_ e₂))
    · exact congrArg (μ (h := Fin.zero_le 1) (g := 𝟙 m) (x := X'.homOb b sc h₀' u)
        (y := X'.homOb b sc h₁' w)) e₁.symm
    · exact Displayed.comp_congr (W := X.represented b sc) (h := le_refl 0)
        (h' := Fin.zero_le 1) (r := 𝟙 m) (g := 𝟙 m) (g' := 𝟙 m) (u := X.homOb b sc h₀ u)
          (v := X.homOb b sc h₀ v) (w := X.homOb b sc h₁ w)
            (h₄ (x := X.homOb b sc h₀ u) (y := X.homOb b sc h₀ v) c) (ν a)
  refine ⟨{ app := fun u => ν (𝟙 _), naturality := fun u v c => ?_ }, fun {u w} a => ?_⟩
  · exact (key₂ c (𝟙 _)).symm.trans ((congrArg ν ((Category.comp_id _).trans
      (Category.id_comp _).symm)).trans (key₁ (𝟙 _) _))
  · exact heq_of_eq ((congrArg ν (Category.id_comp a)).symm.trans (key₁ (𝟙 _) a))

end Skeleton

section

variable {b : ∀ k, StringBicat Q k} [HasEdgeFamilies Q]
  (hb : ∀ {k l : SegalGamma} (g : k ⟶ l), (Images.push g).obj (b k) = b l)
  [Preadditive (b (1 : ℕ) ⟶ b (1 : ℕ))] [Linear ℂ (b (1 : ℕ) ⟶ b (1 : ℕ))]
  (hC : IsTwoVect (b (1 : ℕ)))

/-- The maps of edges are the displayed functors. -/
theorem bijective_cellFunctor {x x' : Simplices Q 1 (1 : ℕ)}
    (h₀ : (vertex 0).obj x' = (vertex 0).obj x) (h₁ : (vertex 1).obj x' = (vertex 1).obj x) :
    Function.Bijective fun α : x ⟶ x' => (Skeleton.cellFunctor rexEdge.toCondition b _
      (Skeleton.prop_represented hb hC)).map ((Skeleton.stringFunctor Q (1 : ℕ) 1).map α) := by
  have e : CatC.edge (Fin.zero_le 1) = 𝟭 (Simplices Q 1 (1 : ℕ)) :=
    (congrArg face (SimplexCategory.Hom.ext_one_left _ _)).trans (face_id 1)
  have hE : Function.Bijective fun α : x ⟶ x' => (CatC.edge (Fin.zero_le 1)).map α := by
    rw [e]
    exact Function.bijective_id
  let X := Skeleton.ofString x
  let X' := Skeleton.ofString x'
  let f : StringBicat.of ((vertex 0).obj x) ⟶ StringBicat.of ((vertex 1).obj x) := X.hom rfl rfl
  let f' : StringBicat.of ((vertex 0).obj x) ⟶ StringBicat.of ((vertex 1).obj x) := X'.hom h₀ h₁
  have key (τ : postcomp (b (1 : ℕ)) f ⟶ postcomp (b (1 : ℕ)) f') := hC.existsUnique_whiskerLeft τ
  constructor
  · intro α α' h
    refine hE.1 ((key { app := fun u => u ◁ ((CatC.edge (Fin.zero_le 1)).map α' : f ⟶ f')
                        naturality := fun _ _ _ => (whisker_exchange _ _).symm }).unique
      (fun u => ?_) fun u => rfl)
    have := eq_of_heq (Displayed.Map.map_heq (congrArg Subtype.val h) (h' := Fin.zero_le 1)
      (g := 𝟙 _) (x := X'.homOb b _ h₀ u) (y := X'.homOb b _ h₁ (u ≫ f')) (𝟙 (u ≫ f')))
    exact (Category.comp_id _).symm.trans (this.trans (Category.comp_id _))
  · rintro ⟨T, hT⟩
    obtain ⟨τ, hτ⟩ := Skeleton.exists_comp_eq b _ rfl rfl h₀ h₁ hT
    obtain ⟨β, hβ, -⟩ := key τ
    obtain ⟨α, rfl⟩ := hE.2 β
    refine ⟨α, Subtype.ext (Displayed.IsRexEdge.map_ext (Skeleton.isRexEdge_represented hb hC X')
      (Skeleton.isRexEdge_represented hb hC X) (Skeleton.isVertical_representedMap _ _ _) hT ?_)⟩
    intro u w a
    let u' : b (1 : ℕ) ⟶ StringBicat.of ((vertex 0).obj x) := ⟨u.1, u.2.1, u.2.2.trans h₀⟩
    let w' : b (1 : ℕ) ⟶ StringBicat.of ((vertex 1).obj x) := ⟨w.1, w.2.1, w.2.2.trans h₁⟩
    exact (heq_of_eq (congrArg (fun t : u' ≫ f ⟶ u' ≫ f' => (t ≫ a : u' ≫ f ⟶ w'))
      (hβ u'))).trans (hτ (u := u') (w := w') a).symm

end

end FurtherProofs.CatC

end
