import Canon.Lemmas.ClassicalLanglands.SquareRoot.PullbackComparisons

/-!
# Maps out of inverse images along a commutative square

A map out of the inverse image of a module along a map of schemes is moved along a commutative
square of schemes.  This respects composites and tensor products.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.squarePullback e u`: the map `u`, moved along the square `e`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.squarePullback_comp`: two squares in turn.
* `AlgebraicGeometry.Scheme.Modules.tensorPullback_squarePullback`: tensor products.
-/

noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

variable {P P' Q Q' : Scheme.{u}} {s : Q ⟶ P} {s' : Q' ⟶ P'} {f : P' ⟶ P} {g : Q' ⟶ Q}
  (e : s' ≫ f = g ≫ s) {L M : P.Modules} {L' M' : P'.Modules}

/-- A map out of an inverse image along `f`, moved along a commutative square of schemes. -/
def squarePullback (u : (pullback f).obj L ⟶ L') :
    (pullback g).obj ((pullback s).obj L) ⟶ (pullback s').obj L' :=
  (pullbackCompCongrIso rfl L).hom ≫ (pullbackCompCongrIso e L).inv ≫ (pullback s').map u

/-- An isomorphism with an inverse image along `f`, moved along a commutative square of schemes. -/
def squarePullbackIso (u : (pullback f).obj L ≅ L') :
    (pullback g).obj ((pullback s).obj L) ≅ (pullback s').obj L' :=
  pullbackCompCongrIso rfl L ≪≫ (pullbackCompCongrIso e L).symm ≪≫ (pullback s').mapIso u

theorem squarePullbackIso_hom (u : (pullback f).obj L ≅ L') :
    (squarePullbackIso e u).hom = squarePullback e u.hom :=
  rfl

/-- Moving along two commutative squares in turn. -/
theorem squarePullback_comp {P'' Q'' : Scheme.{u}} {s'' : Q'' ⟶ P''} {f' : P'' ⟶ P'} {g' : Q'' ⟶ Q'}
    (e' : s'' ≫ f' = g' ≫ s') {f₂ : P'' ⟶ P} {g₂ : Q'' ⟶ Q} (hf : f' ≫ f = f₂) (hg : g' ≫ g = g₂)
    (e₂ : s'' ≫ f₂ = g₂ ≫ s) (u : (pullback f).obj L ⟶ L') {L'' : P''.Modules}
    (v : (pullback f').obj L' ⟶ L'') :
    squarePullback e₂ ((pullbackCompCongrIso hf L).inv ≫ (pullback f').map u ≫ v) =
      (pullbackCompCongrIso hg ((pullback s).obj L)).inv ≫ (pullback g').map (squarePullback e u) ≫
        squarePullback e' v := by
  have n {X Y Z : Scheme.{u}} {g₁ : X ⟶ Y} {g₂ : Y ⟶ Z} {g₃ : X ⟶ Z} (e : g₁ ≫ g₂ = g₃)
      {L M : Z.Modules} (a : L ⟶ M) : (pullback g₁).map ((pullback g₂).map a) ≫
        (pullbackCompCongrIso e M).hom = (pullbackCompCongrIso e L).hom ≫ (pullback g₃).map a := by
    subst e
    rw [pullbackCompCongrIso_rfl, pullbackCompCongrIso_rfl]
    exact (pullbackComp g₁ g₂).hom.naturality a
  have h₁ : g' ≫ g ≫ s = g₂ ≫ s := by rw [← hg, Category.assoc]
  have h₂ : (g' ≫ s') ≫ f = g₂ ≫ s := by rw [Category.assoc, e, h₁]
  have a₁ := pullbackCompCongrIso_assoc g' g s hg rfl h₁ rfl L
  have a₂ := pullbackCompCongrIso_assoc g' s' f rfl e h₁ h₂ L
  have a₃ := pullbackCompCongrIso_assoc s'' f' f e' hf e₂ h₂ L
  have b₂ : (pullback g').map (pullbackCompCongrIso e L).inv ≫ (pullbackCompCongrIso rfl _).hom ≫
      (pullbackCompCongrIso h₂ L).hom = (pullbackCompCongrIso h₁ L).hom := by
    rw [← a₂, ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
  have b₃ : (pullbackCompCongrIso e' ((pullback f).obj L)).inv = (pullbackCompCongrIso h₂ L).hom ≫
      (pullbackCompCongrIso e₂ L).inv ≫ (pullback s'').map (pullbackCompCongrIso hf L).inv := by
    rw [← Category.comp_id (pullbackCompCongrIso e' _).inv, Iso.inv_comp_eq, ← reassoc_of% a₃,
      Iso.hom_inv_id_assoc, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  have c₂ : (pullback (g' ≫ s')).map u ≫ (pullbackCompCongrIso e' L').inv =
      (pullbackCompCongrIso e' _).inv ≫ (pullback s'').map ((pullback f').map u) := by
    rw [Iso.eq_inv_comp, ← reassoc_of% n e' u, Iso.hom_inv_id, Category.comp_id]
  simp only [squarePullback, Functor.map_comp, Category.assoc]
  rw [reassoc_of% n rfl u, reassoc_of% c₂, b₃, Iso.eq_inv_comp, ← reassoc_of% a₁]
  simp only [Category.assoc]
  rw [reassoc_of% b₂]

/-- The product of maps out of inverse images, moved along a commutative square. -/
theorem tensorPullback_squarePullback (u : (pullback f).obj L ⟶ L')
    (v : (pullback f).obj M ⟶ M') :
    (pullback g).map (tensorPullback s L M) ≫ tensorPullback g _ _ ≫
        tensorMap (squarePullback e u) (squarePullback e v) =
      squarePullback e (tensorPullback f L M ≫ tensorMap u v) ≫ tensorPullback s' L' M' := by
  have h₁ := tensorPullback_comp g s rfl L M
  have h₂ := tensorPullback_comp s' f e L M
  have h₃ : tensorPullback (g ≫ s) L M ≫ tensorMap (pullbackCompCongrIso e L).inv
      (pullbackCompCongrIso e M).inv = (pullbackCompCongrIso e (Scheme.Modules.tensorObj L M)).inv ≫
        (pullback s').map (tensorPullback f L M) ≫ tensorPullback s' _ _ := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← h₂, Category.assoc, Category.assoc, ← tensorMap_comp,
      Iso.hom_inv_id, Iso.hom_inv_id, tensorMap_id, Category.comp_id]
  simp only [squarePullback, tensorMap_comp, Functor.map_comp, Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₃, tensorPullback_natural]

end AlgebraicGeometry.Scheme.Modules

end
