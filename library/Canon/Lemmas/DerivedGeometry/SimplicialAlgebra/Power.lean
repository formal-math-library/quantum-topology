import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.Cofibration
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Powers of simplicial algebras

The power of a simplicial algebra `B` by a simplicial set `K` has in degree `n` the compatible
families of elements of `B` indexed by the simplices of `K ⊗ Δ[n]`, with the algebra structure of
`B`.  Maps into it from a simplicial algebra are maps from `K` to the mapping object, and maps
into its underlying simplicial set are maps out of the product with `K`.

## Main definitions

* `DerivedGeometry.SimplicialAlgebra.power K B`, functorial by `powerPre` and `powerMap`.
* `DerivedGeometry.SimplicialAlgebra.powerHomEquiv`,
  `DerivedGeometry.SimplicialAlgebra.underlyingPowerEquiv`: the two adjunctions.

Original citation: Quillen, Homotopical algebra.
See more: Goerss and Schemmerhorn, Model categories and simplicial methods, arXiv:math/0609537,
Section 4.2, Examples 4.10(2); Joyal, Tierney, Quasi-categories vs Segal spaces, arXiv:math/0607820;
Riehl, Verity, The theory and practice of Reedy categories, arXiv:1304.6871.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory SimplicialCategory

noncomputable section

namespace DerivedGeometry.SimplicialAlgebra

variable {k : Type u} [CommRing k] {A B B' : SimplicialObject (CommAlgCat.{u} k)}
  {K K' Z Z' : SSet.{u}}

/-- The indices of the families of degree `n`: a simplex of `K` and an operator out of `n`. -/
abbrev PowerIndex (K : SSet.{u}) (n : SimplexCategoryᵒᵖ) : Type u :=
  Σ l : SimplexCategoryᵒᵖ, K.obj l × (n ⟶ l)

/-- The compatible families. -/
def powerSubalgebra (K : SSet.{u}) (B : SimplicialObject (CommAlgCat.{u} k))
    (n : SimplexCategoryᵒᵖ) : Subalgebra k (∀ i : PowerIndex K n, B.obj i.1) where
  carrier := {x | ∀ ⦃l l' : SimplexCategoryᵒᵖ⦄ (ρ : l ⟶ l') (a : K.obj l) (θ : n ⟶ l),
    (B.map ρ).hom (x ⟨l, a, θ⟩) = x ⟨l', K.map ρ a, θ ≫ ρ⟩}
  mul_mem' hx hy := fun _ _ ρ a θ => (map_mul (B.map ρ).hom _ _).trans
    (congr_arg₂ (· * ·) (hx ρ a θ) (hy ρ a θ))
  add_mem' hx hy := fun _ _ ρ a θ => (map_add (B.map ρ).hom _ _).trans
    (congr_arg₂ (· + ·) (hx ρ a θ) (hy ρ a θ))
  algebraMap_mem' r := fun _ _ ρ _ _ => (B.map ρ).hom.commutes r

/-- A family at equal operators takes equal values. -/
theorem powerSubalgebra_apply_congr {n l : SimplexCategoryᵒᵖ} (x : powerSubalgebra K B n)
    (a : K.obj l) {θ θ' : n ⟶ l} (h : θ = θ') : x.1 ⟨l, a, θ⟩ = x.1 ⟨l, a, θ'⟩ :=
  h ▸ rfl

/-- An operator restricts the families. -/
def powerRestrict (K : SSet.{u}) (B : SimplicialObject (CommAlgCat.{u} k))
    {n n' : SimplexCategoryᵒᵖ} (θ : n ⟶ n') : powerSubalgebra K B n →ₐ[k] powerSubalgebra K B n' :=
  (((AlgHom.pi fun i : PowerIndex K n' =>
      Pi.evalAlgHom k (fun i : PowerIndex K n => B.obj i.1) ⟨i.1, i.2.1, θ ≫ i.2.2⟩).comp
    (powerSubalgebra K B n).val)).codRestrict _ fun x l l' ρ a θ' => by
      refine (x.2 ρ a (θ ≫ θ')).trans ?_
      rw [Category.assoc]
      rfl

/-- The power of a simplicial algebra by a simplicial set. -/
def power (K : SSet.{u}) (B : SimplicialObject (CommAlgCat.{u} k)) :
    SimplicialObject (CommAlgCat.{u} k) where
  obj n := CommAlgCat.of k (powerSubalgebra K B n)
  map θ := CommAlgCat.ofHom (powerRestrict K B θ)
  map_id n := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => Subtype.ext (funext fun i => ?_))
    change x.1 ⟨i.1, i.2.1, 𝟙 n ≫ i.2.2⟩ = x.1 i
    rw [Category.id_comp]
  map_comp θ θ' := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => Subtype.ext (funext fun i => ?_))
    change x.1 ⟨i.1, i.2.1, (θ ≫ θ') ≫ i.2.2⟩ = x.1 ⟨i.1, i.2.1, θ ≫ θ' ≫ i.2.2⟩
    rw [Category.assoc]

/-- A map of simplicial sets restricts the powers. -/
def powerPre (g : K' ⟶ K) (B : SimplicialObject (CommAlgCat.{u} k)) : power K B ⟶ power K' B where
  app n := CommAlgCat.ofHom (((AlgHom.pi fun i : PowerIndex K' n =>
      Pi.evalAlgHom k (fun i : PowerIndex K n => B.obj i.1) ⟨i.1, g.app i.1 i.2.1, i.2.2⟩).comp
    (powerSubalgebra K B n).val).codRestrict _ fun x l l' ρ a θ => by
      refine (x.2 ρ (g.app l a) θ).trans ?_
      rw [← NatTrans.naturality_apply g ρ a]
      rfl)
  naturality _ _ _ := rfl

/-- A map of simplicial algebras maps the powers. -/
def powerMap (K : SSet.{u}) (f : B ⟶ B') : power K B ⟶ power K B' where
  app n := CommAlgCat.ofHom (((AlgHom.pi fun i : PowerIndex K n =>
      (f.app i.1).hom.comp (Pi.evalAlgHom k (fun i : PowerIndex K n => B.obj i.1) i)).comp
    (powerSubalgebra K B n).val).codRestrict _ fun x l l' ρ a θ => by
      refine ((DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (f.naturality ρ)) _).symm).trans ?_
      exact congrArg (f.app l').hom (x.2 ρ a θ))
  naturality _ _ _ := rfl

theorem powerPre_powerMap (g : K' ⟶ K) (f : B ⟶ B') :
    powerPre g B ≫ powerMap K' f = powerMap K f ≫ powerPre g B' :=
  rfl

/-- A map into a power, as a map of `K` into the mapping object. -/
def powerHomEquiv : (A ⟶ power K B) ≃ (K ⟶ sHom A B) where
  toFun g :=
    { app := fun m => ↾fun a =>
        { app := fun l θ => CommAlgCat.ofHom
            (((Pi.evalAlgHom k (fun i : PowerIndex K l => B.obj i.1) ⟨l, K.map θ a, 𝟙 l⟩).comp
              (powerSubalgebra K B l).val).comp (g.app l).hom)
          naturality := fun {l l'} ρ θ => by
            refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
            change ((g.app l').hom ((A.map ρ).hom x)).1 ⟨l', K.map (θ ≫ ρ) a, 𝟙 l'⟩ =
              (B.map ρ).hom (((g.app l).hom x).1 ⟨l, K.map θ a, 𝟙 l⟩)
            rw [((g.app l).hom x).2 ρ _ _,
              show (g.app l').hom ((A.map ρ).hom x) = powerRestrict K B ρ ((g.app l).hom x) from
                DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (g.naturality ρ)) x,
              Category.id_comp, Functor.map_comp_apply]
            exact powerSubalgebra_apply_congr ((g.app l).hom x) _ (Category.comp_id ρ) }
      naturality := fun m m' ρ => by
        ext a
        refine Functor.functorHom_ext fun l θ => CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
        change ((g.app l).hom x).1 ⟨l, K.map θ (K.map ρ a), 𝟙 l⟩ =
          ((g.app l).hom x).1 ⟨l, K.map (ρ ≫ θ) a, 𝟙 l⟩
        rw [Functor.map_comp_apply] }
  invFun h :=
    { app := fun n => CommAlgCat.ofHom ((AlgHom.pi fun i : PowerIndex K n =>
        ((h.app i.1 i.2.1).app i.1 (𝟙 i.1)).hom.comp (A.map i.2.2).hom).codRestrict _
          fun x l l' ρ a θ => by
            have hh : (h.app l' (K.map ρ a)).app l' (𝟙 l') = (h.app l a).app l' ρ :=
              (Functor.HomObj.congr_app (NatTrans.naturality_apply h ρ a) l' (𝟙 l')).trans
                (congrArg ((h.app l a).app l') (Category.comp_id ρ))
            change (B.map ρ).hom (((h.app l a).app l (𝟙 l)).hom ((A.map θ).hom x)) =
              ((h.app l' (K.map ρ a)).app l' (𝟙 l')).hom ((A.map (θ ≫ ρ)).hom x)
            rw [hh, A.map_comp]
            have key : A.map ρ ≫ (h.app l a).app l' ρ = (h.app l a).app l (𝟙 l) ≫ B.map ρ :=
              (congrArg (fun t => A.map ρ ≫ (h.app l a).app l' t) (Category.id_comp ρ).symm).trans
                ((h.app l a).naturality ρ (𝟙 l))
            exact (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom key) _).symm)
      naturality := fun n n' ρ => by
        refine CommAlgCat.hom_ext (AlgHom.ext fun x => Subtype.ext (funext fun i => ?_))
        change ((h.app i.1 i.2.1).app i.1 (𝟙 i.1)).hom ((A.map i.2.2).hom ((A.map ρ).hom x)) =
          ((h.app i.1 i.2.1).app i.1 (𝟙 i.1)).hom ((A.map (ρ ≫ i.2.2)).hom x)
        rw [A.map_comp]
        rfl }
  left_inv g := by
    refine NatTrans.ext (funext fun n => CommAlgCat.hom_ext (AlgHom.ext fun x =>
      Subtype.ext (funext fun i => ?_)))
    change ((g.app i.1).hom ((A.map i.2.2).hom x)).1 ⟨i.1, K.map (𝟙 i.1) i.2.1, 𝟙 i.1⟩ =
      ((g.app n).hom x).1 i
    rw [Functor.map_id_apply, show (g.app i.1).hom ((A.map i.2.2).hom x) =
      powerRestrict K B i.2.2 ((g.app n).hom x) from
        DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (g.naturality i.2.2)) x]
    exact powerSubalgebra_apply_congr ((g.app n).hom x) _ (Category.comp_id i.2.2)
  right_inv h := by
    ext m a
    refine Functor.functorHom_ext fun l θ => CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
    change ((h.app l (K.map θ a)).app l (𝟙 l)).hom ((A.map (𝟙 l)).hom x) =
      ((h.app m a).app l θ).hom x
    rw [A.map_id]
    refine congrArg (fun t : A.obj l ⟶ B.obj l => t.hom x) ?_
    exact (Functor.HomObj.congr_app (NatTrans.naturality_apply h θ a) l (𝟙 l)).trans
      (congrArg ((h.app m a).app l) (Category.comp_id θ))

/-- A map into the underlying simplicial set of a power, as a map out of the product. -/
def underlyingPowerEquiv :
    (Z ⟶ (underlying k).obj (power K B)) ≃ (K ⊗ Z ⟶ (underlying k).obj B) where
  toFun f :=
    { app := fun l => ↾fun x => (f.app l x.2).1 ⟨l, x.1, 𝟙 l⟩
      naturality := fun l l' ρ => ConcreteCategory.hom_ext _ _ fun x => by
        change (f.app l' (Z.map ρ x.2)).1 ⟨l', K.map ρ x.1, 𝟙 l'⟩ =
          (B.map ρ).hom ((f.app l x.2).1 ⟨l, x.1, 𝟙 l⟩)
        rw [(f.app l x.2).2 ρ _ _, Category.id_comp, show f.app l' (Z.map ρ x.2) =
          powerRestrict K B ρ (f.app l x.2) from NatTrans.naturality_apply f ρ x.2]
        exact powerSubalgebra_apply_congr (f.app l x.2) _ (Category.comp_id ρ) }
  invFun g :=
    { app := fun n => ↾fun z =>
        ⟨fun i => g.app i.1 (i.2.1, Z.map i.2.2 z), fun l l' ρ a θ => by
          change (B.map ρ).hom (g.app l (a, Z.map θ z)) = g.app l' (K.map ρ a, Z.map (θ ≫ ρ) z)
          rw [Functor.map_comp_apply]
          exact (NatTrans.naturality_apply g ρ ((a, Z.map θ z) : (K ⊗ Z).obj l)).symm⟩
      naturality := fun n n' ρ => ConcreteCategory.hom_ext _ _ fun z =>
        Subtype.ext (funext fun i => by
          change g.app i.1 (i.2.1, Z.map i.2.2 (Z.map ρ z)) =
            g.app i.1 (i.2.1, Z.map (ρ ≫ i.2.2) z)
          rw [Functor.map_comp_apply]) }
  left_inv f := by
    refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun z =>
      Subtype.ext (funext fun i => ?_))
    change (f.app i.1 (Z.map i.2.2 z)).1 ⟨i.1, i.2.1, 𝟙 i.1⟩ = (f.app n z).1 i
    rw [show f.app i.1 (Z.map i.2.2 z) = powerRestrict K B i.2.2 (f.app n z) from
      NatTrans.naturality_apply f i.2.2 z]
    exact powerSubalgebra_apply_congr (f.app n z) _ (Category.comp_id i.2.2)
  right_inv g := by
    refine NatTrans.ext (funext fun l => ConcreteCategory.hom_ext _ _ fun x => ?_)
    change g.app l (x.1, Z.map (𝟙 l) x.2) = g.app l x
    rw [Functor.map_id_apply]
    rfl

theorem powerHomEquiv_comp_powerPre (g : K' ⟶ K) (f : A ⟶ power K B) :
    powerHomEquiv (f ≫ powerPre g B) = g ≫ powerHomEquiv f :=
  by
  ext m a
  refine Functor.functorHom_ext fun l θ => CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
  change ((f.app l).hom x).1 ⟨l, g.app l (K'.map θ a), 𝟙 l⟩ =
    ((f.app l).hom x).1 ⟨l, K.map θ (g.app _ a), 𝟙 l⟩
  rw [NatTrans.naturality_apply g θ a]

theorem powerHomEquiv_comp_powerMap (h : B ⟶ B') (f : A ⟶ power K B) :
    powerHomEquiv (f ≫ powerMap K h) = powerHomEquiv f ≫ eHomWhiskerLeft SSet A h :=
  by
  ext m a
  exact Functor.functorHom_ext fun _ _ => rfl

theorem underlyingPowerEquiv_comp_powerPre (g : K' ⟶ K) (f : Z ⟶ (underlying k).obj (power K B)) :
    underlyingPowerEquiv (f ≫ (underlying k).map (powerPre g B)) =
      g ▷ Z ≫ underlyingPowerEquiv f :=
  rfl

theorem underlyingPowerEquiv_comp_powerMap (h : B ⟶ B')
    (f : Z ⟶ (underlying k).obj (power K B)) :
    underlyingPowerEquiv (f ≫ (underlying k).map (powerMap K h)) =
      underlyingPowerEquiv f ≫ (underlying k).map h :=
  rfl

theorem underlyingPowerEquiv_comp (t : Z' ⟶ Z) (f : Z ⟶ (underlying k).obj (power K B)) :
    underlyingPowerEquiv (t ≫ f) = K ◁ t ≫ underlyingPowerEquiv f :=
  rfl

end DerivedGeometry.SimplicialAlgebra
