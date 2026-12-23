import Canon.Bridge.Proofs.InfinityCat.Presheaves.LocallySmallYoneda
import Canon.Bridge.Proofs.InfinityCat.Representability.SpacesOpposite
import Canon.Bridge.Proofs.InfinityCat.Sifted.UniversalElementEdges
import Canon.InfinityCat.OppositeEdge
import Canon.Lemmas.InfinityCat.UniversalArrowHomotopyClasses

/-!
# Maps from representable presheaves as classes of points

For a Yoneda embedding `j` of a quasicategory with few simplices on given vertices, the morphisms
`j x ⟶ F` of the homotopy category of presheaves are the classes of points of `F x`, naturally in
`x`.

See more: Lurie, *Higher topos theory*, Lemma 5.1.5.2.

## Main results

* `InfinityFoundations.IsYonedaEmbedding.exists_pointClasses`
-/

universe w

open CategoryTheory Opposite Simplicial SSet InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace InfinityFoundations

variable {C : SSet.{w + 1}} [Quasicategory C] {j : C ⟶ presheaves.{w} C}

private theorem paste {K : Type*} [Category K] {p a a' b c c' d d' : K} {u : p ⟶ a} {u' : p ⟶ a'}
    {v : a ⟶ b} {v' : a' ⟶ b} {g : b ⟶ c} {g' : a ⟶ c'} {w : c' ⟶ c} {e : c ⟶ d} {e' : c' ⟶ d'}
    {f : d' ⟶ d} (h₁ : u ≫ v = u' ≫ v') (h₂ : v ≫ g = g' ≫ w) (h₃ : w ≫ e = e' ≫ f) :
    (u' ≫ v' ≫ g) ≫ e = ((u ≫ g') ≫ e') ≫ f := by
  rw [← reassoc_of% h₁, h₂, Category.assoc, Category.assoc, h₃]
  simp only [Category.assoc]

/-- **The Yoneda lemma on homotopy categories.**  The maps from `j x` to a presheaf `F` are the
classes of points of `F x`; composition with the image of an edge `φ` becomes composition with the
map of values that `φ` gives. -/
theorem IsYonedaEmbedding.exists_pointClasses (hj : IsYonedaEmbedding j)
    (hC : HasSmallSimplices.{w} C) (F : (presheaves.{w} C) _⦋0⦌) :
    ∃ β : ∀ x : C _⦋0⦌, (homotopyObj (j.app _ x) ⟶ homotopyObj F) →
        (homotopyObj kanComplexNerve.point.{w} ⟶
          homotopyObj ((presheaves.toHom F).app _ (opObjEquiv.symm x))),
      (∀ x, Function.Bijective (β x)) ∧
      ∀ {x' x : C _⦋0⦌} (φ : SSet.Edge x' x) (g : homotopyObj (j.app _ x) ⟶ homotopyObj F),
        β x' (homotopyHom (φ.map j) ≫ g) =
          β x g ≫ homotopyHom ((opEdge φ).map (presheaves.toHom F)) := by
  have : Quasicategory kanComplexNerve.{w} := quasicategory_kanComplexNerve
  obtain ⟨η, hη, hnat⟩ := exists_universalElements_of_hasColimitsAlong hj
    fun x => hC.op.hasColimitsAlong_point x
  let ev (x : C _⦋0⦌) : presheaves.{w} C ⟶ kanComplexNerve.{w} := evalAt _ (opObjEquiv.symm x)
  let E (x : C _⦋0⦌) := mapHomotopyCategory ((truncation 2).map (ev x))
  have hv (x : C _⦋0⦌) : (ev x).app _ F = (presheaves.toHom F).app _ (opObjEquiv.symm x) :=
    evalAt_app_eq_homOfVertex_app _ _
  have cast : ∀ {a b a' b' : kanComplexNerve.{w} _⦋0⦌} (ha : a = a') (hb : b = b')
      (e : SSet.Edge a b) (e' : SSet.Edge a' b'), e.edge = e'.edge →
        homotopyHom e ≫ eqToHom (congrArg homotopyObj hb) =
          eqToHom (congrArg homotopyObj ha) ≫ homotopyHom e' := by
    rintro a b _ _ rfl rfl e e' he
    obtain rfl := SSet.Edge.ext he
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  refine ⟨fun x g => (homotopyHom (η x) ≫ (E x).map g) ≫ eqToHom (congrArg homotopyObj (hv x)),
    fun x => ?_, fun {x' x} φ g => ?_⟩
  · exact (eqToIso (congrArg homotopyObj (hv x))).homToEquiv.bijective.comp
      ((hη x).bijective_homMk F)
  · obtain ⟨g, rfl⟩ := TwoCells.exists_homMk_eq g
    have h₁ := hnat x x' φ
    have h₂ := homMk_component_square (evalAtEdge kanComplexNerve.{w} (oppositeEdge φ))
      (ι₀_evalAtEdge _ _) (ι₁_evalAtEdge _ _) g
    have h₃ := cast (hv x) (hv x') (MapEdge.component
      (evalAtEdge kanComplexNerve.{w} (oppositeEdge φ)) (ι₀_evalAtEdge _ _) (ι₁_evalAtEdge _ _) F)
      ((opEdge φ).map (presheaves.toHom F)) (component_evalAtEdge _ _ _)
    dsimp only
    rw [(E x').map_comp]
    exact paste h₁ h₂ h₃

end InfinityFoundations

end
