import Canon.Lemmas.AlgebraicGeometry.RepresentableLocal.Local
import Canon.Lemmas.AlgebraicGeometry.RepresentableLocal.AffineSpaceSmooth

/-!
# Torsors under tuples of functions are representable

A Zariski sheaf on schemes over `T` on which `n`-tuples of functions act simply transitively,
naturally, and which has sections on an open cover of `T`, is representable by a smooth affine
surjective morphism with geometrically irreducible fibres, locally an affine space over `T`. The
moduli of connections on the universal bundle over a dual abelian variety is of this kind.

## Main results

* `AlgebraicGeometry.RepresentableLocal.exists_representableBy_of_freeTorsor`.
-/

noncomputable section

open CategoryTheory Limits Opposite

universe u

set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.RepresentableLocal

/-- A sheaf that is locally nonempty and a torsor under `n`-tuples of functions is representable
by a smooth affine surjective morphism of relative dimension `Nat.card n` with geometrically
irreducible fibres. -/
theorem exists_representableBy_of_freeTorsor (n : Type u) [Finite n] {T : Scheme.{u}}
    (F : (Over T)ᵒᵖ ⥤ Type u) (hF : Presieve.IsSheaf (Scheme.zariskiTopology.over T) F)
    (act : ∀ Y : Over T, (n → Γ(Y.left, ⊤)) → F.obj (op Y) → F.obj (op Y))
    (hnat : ∀ {Y Z : Over T} (g : Y ⟶ Z) (v : n → Γ(Z.left, ⊤)) (s : F.obj (op Z)),
      F.map g.op (act Z v s) = act Y (fun i => g.left.appTop (v i)) (F.map g.op s))
    (hbij : ∀ (Y : Over T) (s : F.obj (op Y)), Function.Bijective fun v => act Y v s)
    (𝒰 : T.OpenCover) [Small.{u} 𝒰.I₀] (s : ∀ i, F.obj (op (Over.mk (𝒰.f i)))) :
    ∃ V : Over T, Nonempty (F.RepresentableBy V) ∧ IsAffineHom V.hom ∧
      SmoothOfRelativeDimension (Nat.card n) V.hom ∧ GeometricallyIrreducible V.hom ∧
      Surjective V.hom := by
  let W : ∀ i, Over (𝒰.X i) := fun i => Over.mk (𝔸(n; 𝒰.X i) ↘ 𝒰.X i)
  let a : ∀ i (Y : Over (𝒰.X i)), (Over.map (𝒰.f i)).obj Y ⟶ Over.mk (𝒰.f i) :=
    fun i Y => Over.homMk Y.hom rfl
  let coords : ∀ i (Y : Over (𝒰.X i)), (Y ⟶ W i) ≃ (n → Γ(Y.left, ⊤)) := fun i Y =>
    { toFun := fun g j => g.left.appTop (AffineSpace.coord _ j)
      invFun := fun v => Over.homMk (AffineSpace.homOfVector Y.hom v)
        (AffineSpace.homOfVector_over _ _)
      left_inv := fun g => Over.OverMorphism.ext <| AffineSpace.hom_ext
        ((AffineSpace.homOfVector_over _ _).trans (Over.w g).symm)
        fun j => AffineSpace.homOfVector_appTop_coord _ _ _
      right_inv := fun v => funext fun j => AffineSpace.homOfVector_appTop_coord _ _ _ }
  let e : ∀ i, ((Over.map (𝒰.f i)).op ⋙ F).RepresentableBy (W i) := fun i =>
    { homEquiv := fun {Y} => (coords i Y).trans
        (Equiv.ofBijective _ (hbij _ (F.map (a i Y).op (s i))))
      homEquiv_comp := fun {Y Y'} g g' => by
        change act _ (coords i Y (g ≫ g')) (F.map (a i Y).op (s i)) =
          F.map ((Over.map (𝒰.f i)).map g).op (act _ (coords i Y' g') (F.map (a i Y').op (s i)))
        rw [hnat, ← Functor.map_comp_apply, ← op_comp]
        have : (Over.map (𝒰.f i)).map g ≫ a i Y' = a i Y :=
          Over.OverMorphism.ext (Over.w g)
        rw [this]
        rfl }
  obtain ⟨V, hV, h⟩ := exists_representableBy_of_openCover F hF 𝒰 W e
    (@IsAffineHom.{u} ⊓ @SmoothOfRelativeDimension.{u} (Nat.card n) ⊓
      geometrically.{u} (IrreducibleSpace ·) ⊓ @Surjective.{u})
    fun i => ⟨⟨⟨inferInstanceAs (IsAffineHom (𝔸(n; 𝒰.X i) ↘ 𝒰.X i)),
      AffineSpace.smoothOfRelativeDimension_over n _⟩,
      GeometricallyIrreducible.geometrically_irreducibleSpace
        (f := 𝔸(n; 𝒰.X i) ↘ 𝒰.X i)⟩,
      inferInstanceAs (Surjective (𝔸(n; 𝒰.X i) ↘ 𝒰.X i))⟩
  exact ⟨V, hV, h.1.1.1, h.1.1.2, ⟨h.1.2⟩, h.2⟩

end AlgebraicGeometry.RepresentableLocal

end
