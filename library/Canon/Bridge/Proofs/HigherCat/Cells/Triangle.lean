import Canon.Bridge.Proofs.HigherCat.Cells.Iterated
import Canon.Other.Proofs.HigherCategory.SegalSpace.Adjoint
import Canon.Other.Proofs.HigherCategory.SegalSpace.IteratedCells

/-!
# Strict triangles as composition witnesses

The triangles of a multi-simplicial space whose three faces are strict morphisms between three
objects form a space `HigherCat.triSpace X x y z` over `X.slice ⦋2⦌`, which maps by constant
paths to the space of composition witnesses; the three faces agree with those of the witnesses.
A cell of the slice with faces in the strict spaces of morphisms is a cell of this space.

An arrow is compared with another together with its two ends: `HigherCat.strictArrowImage φ` is
the arrow of the target given by a strict morphism of the source of a map `φ`, and
`HigherCat.strictArrowImage_comp` moves it along commuting squares of maps.

## Main definitions

* `HigherCat.triSpace`, `HigherCat.triTo`, `HigherCat.triFace₂`, `HigherCat.triFace₀`,
  `HigherCat.triFace₁`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
open Canon.MultiSimplicialSpace (faceMap homSubcomplex homι mapHom mapCell₁ sliceMap Simplices
  objectSimplex)

namespace HigherCat

open NUpleSimplicialSpace

/-! ### Maps into levelwise homotopy fibre products -/

section Levelwise

variable {J : Type*} [Category J] {W W' F G H F' G' H' : J ⥤ SSet.{u}}

/-- The comparison map of a square followed by the map induced by a map of cospans is a map
followed by the comparison map of another square, when the two sides agree. -/
theorem hoPullbackFunctor.lift_comp_map {f : F ⟶ H} {g : G ⟶ H} {f' : F' ⟶ H'} {g' : G' ⟶ H'}
    {p : W ⟶ F} {q : W ⟶ G} (w : p ≫ f = q ≫ g) (a : F ⟶ F') (b : G ⟶ G') (c : H ⟶ H')
    (h₁ : f ≫ c = a ≫ f') (h₂ : g ≫ c = b ≫ g') (ψ : W ⟶ W') {p' : W' ⟶ F'} {q' : W' ⟶ G'}
    (w' : p' ≫ f' = q' ≫ g') (hp : p ≫ a = ψ ≫ p') (hq : q ≫ b = ψ ≫ q') :
    hoPullbackFunctor.lift w ≫ hoPullbackFunctor.map a b c h₁ h₂ =
      ψ ≫ hoPullbackFunctor.lift w' := by
  ext j : 2
  dsimp only [NatTrans.comp_app, hoPullbackFunctor.lift, hoPullbackFunctor.map]
  erw [hoPullback.lift_map, hoPullback.comp_lift]
  exact hoPullback.lift_congr _ (congrArg (fun φ => NatTrans.app φ j) hp)
    (congrArg (fun φ => NatTrans.app φ j) hq)

/-- Two maps to the constant diagram on the point are equal. -/
theorem hom_const_point_ext (φ ψ : W ⟶ (Functor.const J).obj (Δ[0] : SSet.{u})) : φ = ψ :=
  NatTrans.ext (funext fun _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

end Levelwise

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}

/-! ### The space of strict triangles -/

/-- The triangles whose three faces are morphisms between `x`, `y` and `z`. -/
def triSubcomplex (x y z : X.Obj) (k : Fin n → SimplexCategory) :
    (((Canon.MultiSimplicialSpace.slice X).obj (op ⦋2⦌)).obj (op k)).Subcomplex :=
  (homSubcomplex x y k).preimage ((faceMap X 2).app (op k)) ⊓
    ((homSubcomplex y z k).preimage ((faceMap X 0).app (op k)) ⊓
      (homSubcomplex x z k).preimage ((faceMap X 1).app (op k)))

/-- Structure maps carry triangles over three objects to such triangles. -/
theorem triSubcomplex_le_preimage (x y z : X.Obj) {k k' : Fin n → SimplexCategory}
    (g : k' ⟶ k) :
    triSubcomplex x y z k ≤ (triSubcomplex x y z k').preimage
      (((Canon.MultiSimplicialSpace.slice X).obj (op ⦋2⦌)).map g.op) := by
  have key : ∀ (a b : X.Obj) (i : Fin 3) (m : SimplexCategoryᵒᵖ)
      (σ : (((Canon.MultiSimplicialSpace.slice X).obj (op ⦋2⦌)).obj (op k)).obj m),
      ((faceMap X i).app (op k)).app m σ ∈ (homSubcomplex a b k).obj m →
      ((faceMap X i).app (op k')).app m
          ((((Canon.MultiSimplicialSpace.slice X).obj (op ⦋2⦌)).map g.op).app m σ) ∈
        (homSubcomplex a b k').obj m := by
    intro a b i m σ hσ
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app ((faceMap X i).naturality g.op) m) σ
    exact (congrArg (· ∈ (homSubcomplex a b k').obj m) h).mpr
      (Canon.MultiSimplicialSpace.homSubcomplex_le_preimage a b g m hσ)
  exact fun m σ hσ => ⟨key x y _ m σ hσ.1, key y z _ m σ hσ.2.1, key x z _ m σ hσ.2.2⟩

/-- The n-uple space of strict triangles over three objects. -/
def triSpace (x y z : X.Obj) : NUpleSimplicialSpace.{u} n where
  obj k := triSubcomplex x y z k.unop
  map {k k'} g := SSet.Subcomplex.lift
    ((triSubcomplex x y z k.unop).ι ≫ ((Canon.MultiSimplicialSpace.slice X).obj (op ⦋2⦌)).map g)
    (fun _ => by rintro _ ⟨⟨σ, hσ⟩, rfl⟩; exact triSubcomplex_le_preimage x y z g.unop _ hσ)
  map_id k := by
    ext m σ; apply Subtype.ext
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (((Canon.MultiSimplicialSpace.slice X).obj (op ⦋2⦌)).map_id k) m) σ.1
  map_comp f g := by
    ext m σ; apply Subtype.ext
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (((Canon.MultiSimplicialSpace.slice X).obj (op ⦋2⦌)).map_comp f g) m)
      σ.1

/-- The inclusion of the strict triangles into the slice. -/
def triι (x y z : X.Obj) :
    triSpace x y z ⟶ (Canon.MultiSimplicialSpace.slice X).obj (op ⦋2⦌) where
  app k := (triSubcomplex x y z k.unop).ι

/-- A map into the slice at `⦋1⦌` with values in the morphisms from `a` to `b`, as a map to the
space of these morphisms. -/
def liftHom {W : NUpleSimplicialSpace.{u} n}
    (φ : W ⟶ (Canon.MultiSimplicialSpace.slice X).obj (op ⦋1⦌)) (a b : X.Obj)
    (h : ∀ k m (σ : (W.obj k).obj m),
      (φ.app k).app m σ ∈ (homSubcomplex a b k.unop).obj m) :
    W ⟶ Canon.MultiSimplicialSpace.Hom a b where
  app k := SSet.Subcomplex.lift (φ.app k) (fun m => by rintro _ ⟨σ, rfl⟩; exact h k m σ)
  naturality k k' g := by
    ext m σ; apply Subtype.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality g) m) σ

/-- The face of a strict triangle from its first vertex to its second. -/
def triFace₂ (x y z : X.Obj) : triSpace x y z ⟶ Canon.MultiSimplicialSpace.Hom x y :=
  liftHom (triι x y z ≫ faceMap X 2) x y fun _ _ σ => σ.2.1

/-- The face of a strict triangle from its second vertex to its third. -/
def triFace₀ (x y z : X.Obj) : triSpace x y z ⟶ Canon.MultiSimplicialSpace.Hom y z :=
  liftHom (triι x y z ≫ faceMap X 0) y z fun _ _ σ => σ.2.2.1

/-- The face of a strict triangle from its first vertex to its third. -/
def triFace₁ (x y z : X.Obj) : triSpace x y z ⟶ Canon.MultiSimplicialSpace.Hom x z :=
  liftHom (triι x y z ≫ faceMap X 1) x z fun _ _ σ => σ.2.2.2

/-- The faces of a strict triangle, in the slice of `curry`. -/
theorem triι_sliceIso_δ {W : NUpleSimplicialSpace.{u} n} (i : Fin 3) (a b : X.Obj)
    (ι : W ⟶ (Canon.MultiSimplicialSpace.slice X).obj (op ⦋2⦌))
    (ψ : W ⟶ Canon.MultiSimplicialSpace.Hom a b) (h : ψ ≫ homι a b = ι ≫ faceMap X i) :
    (ι ≫ (sliceIso X).hom.app (op ⦋2⦌)) ≫ X.curry.δ i =
      ψ ≫ homι a b ≫ (sliceIso X).hom.app (op ⦋1⦌) := by
  rw [← Category.assoc ψ, h, Category.assoc, Category.assoc, SimplicialObject.δ_def,
    (sliceIso X).hom.naturality]

/-- The vertices of a face that is a morphism from `a` to `b` are `a` and `b`. -/
theorem face_vertices {W : NUpleSimplicialSpace.{u} n} (i : Fin 3) (a b : X.Obj)
    (p : W ⟶ X.curry _⦋2⦌) (ψ : W ⟶ Canon.MultiSimplicialSpace.Hom a b)
    (h : p ≫ X.curry.δ i = ψ ≫ homι a b ≫ (sliceIso X).hom.app (op ⦋1⦌)) (j : Fin 2) :
    p ≫ X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ (i.succAbove j)).op =
      toTerminal W ≫ (if j = 0 then X.objPoint a else X.objPoint b) := by
  have e : SimplexCategory.const ⦋0⦌ ⦋2⦌ (i.succAbove j) =
      SimplexCategory.const ⦋0⦌ ⦋1⦌ j ≫ SimplexCategory.δ i := by
    rw [SimplexCategory.const_comp]
    rfl
  rw [e, op_comp, Functor.map_comp, ← Category.assoc, ← SimplicialObject.δ_def, h]
  have w := homι_sliceIso_ends (X := X) a b
  fin_cases j
  · have w₀ := congrArg (· ≫ fst _ _) w
    simp only [Category.assoc, lift_fst] at w₀
    simp only [Category.assoc]
    refine (congrArg (ψ ≫ ·) w₀).trans ?_
    rw [← Category.assoc, hom_const_point_ext (ψ ≫ toTerminal _) (toTerminal W)]
    simp
  · have w₁ := congrArg (· ≫ snd _ _) w
    simp only [Category.assoc, lift_snd] at w₁
    simp only [Category.assoc]
    refine (congrArg (ψ ≫ ·) w₁).trans ?_
    rw [← Category.assoc, hom_const_point_ext (ψ ≫ toTerminal _) (toTerminal W)]
    simp

/-- The vertices of a strict triangle are the degenerate images of its three objects. -/
theorem triι_sliceIso_vertices (x y z : X.Obj) :
    (triι x y z ≫ (sliceIso X).hom.app (op ⦋2⦌)) ≫
        lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
          (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
            (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op)) =
      toTerminal _ ≫ lift (X.objPoint x) (lift (X.objPoint y) (X.objPoint z)) := by
  have h₂ := fun j => face_vertices 2 x y _ _
    (triι_sliceIso_δ 2 x y (triι x y z) (triFace₂ x y z) rfl) j
  have h₀ := fun j => face_vertices 0 y z _ _
    (triι_sliceIso_δ 0 y z (triι x y z) (triFace₀ x y z) rfl) j
  rw [comp_lift, comp_lift, comp_lift, comp_lift]
  exact congrArg₂ lift (h₂ 0) (congrArg₂ lift (h₂ 1) (h₀ 1))

/-- A strict triangle as a composition witness, by constant paths. -/
noncomputable def triTo (x y z : X.Obj) : triSpace x y z ⟶ X.compSpace x y z :=
  hoPullbackFunctor.lift (triι_sliceIso_vertices x y z)

/-- The first arrow of a strict triangle as a witness is its face. -/
theorem triTo_comp_compFirst (x y z : X.Obj) :
    triTo x y z ≫ X.compFirst x y z = triFace₂ x y z ≫ homTo X x y :=
  hoPullbackFunctor.lift_comp_map _ _ _ _ _ _ _ _
    (triι_sliceIso_δ 2 x y _ _ rfl) (hom_const_point_ext _ _)

/-- The second arrow of a strict triangle as a witness is its face. -/
theorem triTo_comp_compSecond (x y z : X.Obj) :
    triTo x y z ≫ X.compSecond x y z = triFace₀ x y z ≫ homTo X y z :=
  hoPullbackFunctor.lift_comp_map _ _ _ _ _ _ _ _
    (triι_sliceIso_δ 0 y z _ _ rfl) (hom_const_point_ext _ _)

/-- The composite arrow of a strict triangle as a witness is its face. -/
theorem triTo_comp_compComposite (x y z : X.Obj) :
    triTo x y z ≫ X.compComposite x y z = triFace₁ x y z ≫ homTo X x z :=
  hoPullbackFunctor.lift_comp_map _ _ _ _ _ _ _ _
    (triι_sliceIso_δ 1 x z _ _ rfl) (hom_const_point_ext _ _)

/-! ### Cells of the space of strict triangles -/

/-- A triangle with given morphisms as faces, as an object of the space of strict triangles. -/
def triObj {x y z : X.Obj} (σ : Canon.MultiSimplicialSpace.Simplices X 2)
    {f : (Canon.MultiSimplicialSpace.Hom x y).Object}
    {g : (Canon.MultiSimplicialSpace.Hom y z).Object}
    {h : (Canon.MultiSimplicialSpace.Hom x z).Object}
    (hσ : Canon.MultiSimplicialSpace.IsComposite f g h σ) : (triSpace x y z).Obj :=
  ⟨σ, by
    exact ⟨(congrArg (· ∈ _) hσ.1).mpr f.2, (congrArg (· ∈ _) hσ.2.1).mpr g.2,
      (congrArg (· ∈ _) hσ.2.2).mpr h.2⟩⟩

/-- The first face of a triangle with given faces. -/
theorem objMap_triFace₂_triObj {x y z : X.Obj} (σ : Canon.MultiSimplicialSpace.Simplices X 2)
    {f : (Canon.MultiSimplicialSpace.Hom x y).Object}
    {g : (Canon.MultiSimplicialSpace.Hom y z).Object}
    {h : (Canon.MultiSimplicialSpace.Hom x z).Object}
    (hσ : Canon.MultiSimplicialSpace.IsComposite f g h σ) :
    objMap (triFace₂ x y z) (triObj σ hσ) = f :=
  Subtype.ext hσ.1

/-- The second face of a triangle with given faces. -/
theorem objMap_triFace₀_triObj {x y z : X.Obj} (σ : Canon.MultiSimplicialSpace.Simplices X 2)
    {f : (Canon.MultiSimplicialSpace.Hom x y).Object}
    {g : (Canon.MultiSimplicialSpace.Hom y z).Object}
    {h : (Canon.MultiSimplicialSpace.Hom x z).Object}
    (hσ : Canon.MultiSimplicialSpace.IsComposite f g h σ) :
    objMap (triFace₀ x y z) (triObj σ hσ) = g :=
  Subtype.ext hσ.2.1

/-- The composite face of a triangle with given faces. -/
theorem objMap_triFace₁_triObj {x y z : X.Obj} (σ : Canon.MultiSimplicialSpace.Simplices X 2)
    {f : (Canon.MultiSimplicialSpace.Hom x y).Object}
    {g : (Canon.MultiSimplicialSpace.Hom y z).Object}
    {h : (Canon.MultiSimplicialSpace.Hom x z).Object}
    (hσ : Canon.MultiSimplicialSpace.IsComposite f g h σ) :
    objMap (triFace₁ x y z) (triObj σ hσ) = h :=
  Subtype.ext hσ.2.2

end HigherCat
