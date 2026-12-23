/-
The rows of pointed objects of a diagram of rows.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Pointed.Under

/-!
# The rows of pointed objects exist

The rows of pointed objects of a natural family of symmetric monoidal infinity-categories are the
cones under the images of one empty tensor product of the row at `(0, …, 0)`.

## Main results

* `HigherCat.exists_pointedRows`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits InfinityCat

namespace HigherCat

variable {m : ℕ}

/-- A symmetric monoidal infinity-category has an empty tensor product. -/
theorem exists_app_eq_pt_zero {X : SSet.{u}} (q : X ⟶ NFin.{u})
    [hq : InfinityCat.IsSymmetricMonoidal q] :
    ∃ z : X _⦋0⦌, q.app _ z = NFin.pt 0 := by
  obtain ⟨F, -, -, -, G, -⟩ := hq.2 0
  let x := G.app _ (SSet.yonedaEquiv (Limits.Pi.lift (fun i : Fin 0 => (i.elim0 : Δ[0] ⟶ _))))
  exact ⟨x.1, (vertex_mem_fibre_iff q _ x.1).1 x.2⟩

/-- The rows of pointed objects of a natural family of symmetric monoidal infinity-categories
exist. -/
theorem exists_pointedRows {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u})
    (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l)) :
    ∃ (𝒱' : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u})
      (π' : 𝒱' ⟶ (Functor.const _).obj NFin.{u}) (U : 𝒱' ⟶ 𝒱),
      ∀ l, IsPointedObjects (π.app l) (π'.app l) (U.app l) := by
  have := hπ (op (zeroIndex m))
  obtain ⟨z₀, hz₀⟩ := exists_app_eq_pt_zero (π.app (op (zeroIndex m)))
  let z : ∀ l, (𝒱.obj l) _⦋0⦌ := fun l => (𝒱.map (toZero (unop l)).op).app _ z₀
  have hz : ∀ {l l'} (f : l ⟶ l'), (𝒱.map f).app _ (z l) = z l' := fun {l l'} f => by
    refine Eq.trans ?_ (congrArg (fun g => (𝒱.map g).app _ z₀)
      (show (toZero (unop l)).op ≫ f = (toZero (unop l')).op from
        Quiver.Hom.unop_inj (funext fun _ => Subsingleton.elim _ _)))
    rw [Functor.map_comp, NatTrans.comp_app]
    rfl
  let mp : ∀ {l l'} (_ : l ⟶ l'),
      (conesFrom (z l) : SSet.{u}) ⟶ (conesFrom (z l') : SSet.{u}) := fun {l l'} f =>
    Subcomplex.lift ((conesFrom (z l)).ι ≫ decalageMap (𝒱.map f)) (by
      rintro Δ _ ⟨⟨x, hx⟩, rfl⟩
      exact ((NatTrans.naturality_apply (𝒱.map f) _ x).symm.trans
        (congrArg (fun y => (𝒱.map f).app _ y) hx)).trans (hz f))
  let 𝒱' : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u} :=
    { obj := fun l => conesFrom (z l)
      map := mp
      map_id := fun l => by
        ext Δ x
        exact Subtype.ext (congrArg (fun g : 𝒱.obj l ⟶ 𝒱.obj l => g.app _ x.1) (𝒱.map_id l))
      map_comp := fun {l l' l''} f g => by
        ext Δ x
        exact Subtype.ext
          (congrArg (fun h : 𝒱.obj l ⟶ 𝒱.obj l'' => h.app _ x.1) (𝒱.map_comp f g)) }
  let U : 𝒱' ⟶ 𝒱 :=
    { app := fun l => conesTail (z l)
      naturality := fun l l' f => by
        ext Δ x
        exact (NatTrans.naturality_apply (𝒱.map f) _ x.1).symm }
  refine ⟨𝒱', U ≫ π, U, fun l => ?_⟩
  have := hπ l
  refine isPointedObjects_conesTail ?_
  refine Eq.trans ?_ hz₀
  exact congrArg (fun g : 𝒱.obj _ ⟶ NFin.{u} => g.app _ z₀)
    ((π.naturality (toZero (unop l)).op).trans (Category.comp_id _))

end HigherCat
