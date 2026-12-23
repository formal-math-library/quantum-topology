/-
The tensor product of a braided tensor category extended to a product with itself, and the
crossings that it carries to braidings.
-/
import Canon.Lemmas.BraidedDualizability.ProductExtension.Pair
import Canon.Lemmas.BraidedDualizability.BopDual.Chain.Crossing
import Canon.Lemmas.PrTensor.DeligneKellyGenerators
import Canon.PrTensor.Central

/-!
# The multiplication on a product of a braided tensor category with itself

For a presentation `π : B × B → Q` of a product, the tensor product of `B` extends to a
monoidal functor `m : Q ⥤ B`. On the two copies of an object of `B` in `Q`, crossing by the
braiding or by its inverse is carried by `m` to the braidings of `B`.
-/

namespace BraidedDualizability.Chain

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

variable {k : Type u} [Field k]

/-- Two natural crossings past the values of a cocontinuous monoidal functor on a product agree
when they agree on pure objects. -/
theorem crossesSquare_ext {C D P : TensCat k} {E : TensCat k} (T : TensCat.Product C D P)
    (G : P.carrier ⥤ E.carrier) [G.Monoidal] (hG : IsCocontinuousLinear k G) {z : P.carrier}
    {z' : E.carrier} (e : G.obj z ⟶ z') (f : ∀ r : P.carrier, z ⊗ r ⟶ r ⊗ z)
    (hf : ∀ {r r' : P.carrier} (g : r ⟶ r'), CrossesSquare (𝟙 z) g (f r) (f r'))
    (g : ∀ r : P.carrier, z' ⊗ G.obj r ⟶ G.obj r ⊗ z')
    (hg : ∀ {r r' : P.carrier} (v : r ⟶ r'), CrossesSquare (𝟙 z') (G.map v) (g r) (g r'))
    (h : ∀ x, CrossesSquare e (𝟙 _) (conjMap G (f (T.functor.obj x))) (g (T.functor.obj x)))
    (r : P.carrier) : CrossesSquare e (𝟙 _) (conjMap G (f r)) (g r) := by
  have := E.isPrTensor.locallyPresentable
  obtain ⟨hl, hr⟩ := E.isPrTensor.isCocontinuousBilinear_curriedTensor
  let a₁ : G ⋙ tensorLeft (G.obj z) ⟶ G ⋙ tensorRight z' :=
    { app := fun r => conjMap G (f r) ≫ (𝟙 (G.obj r) ⊗ₘ e)
      naturality := fun r r' v => by
        change G.obj z ◁ G.map v ≫ _ = _ ≫ G.map v ▷ z'
        have h₁ : conjMap G (f r) ≫ (G.map v ⊗ₘ 𝟙 (G.obj z)) =
            (𝟙 (G.obj z) ⊗ₘ G.map v) ≫ conjMap G (f r') := by
          have := (hf v).map G
          rwa [CrossesSquare, G.map_id] at this
        rw [← id_tensorHom, ← reassoc_of% h₁, Category.assoc, ← tensorHom_id,
          tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id,
          Category.id_comp, Category.comp_id] }
  let a₂ : G ⋙ tensorLeft (G.obj z) ⟶ G ⋙ tensorRight z' :=
    { app := fun r => (e ⊗ₘ 𝟙 (G.obj r)) ≫ g r
      naturality := fun r r' v => by
        change G.obj z ◁ G.map v ≫ _ = _ ≫ G.map v ▷ z'
        have h₁ : g r ≫ (G.map v ⊗ₘ 𝟙 z') = (𝟙 z' ⊗ₘ G.map v) ≫ g r' := hg v
        rw [← id_tensorHom, ← tensorHom_id, Category.assoc, h₁, tensorHom_comp_tensorHom_assoc,
          tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id, Category.id_comp,
          Category.comp_id] }
  have ha : a₁ = a₂ := (TensDual.isCocontDense_tensProduct T).natTrans_ext
    (hG.comp k (hl (G.obj z))) (hG.comp k (hr z')) h
  exact congrArg (fun t => t.app r) ha

attribute [local instance] sectLMonoidal sectRMonoidal

variable {B Q : BrTensCat k} (π : BrTensCat.Product B B Q)

/-- Two natural crossings past the values of a cocontinuous monoidal functor on the product
agree when they agree on pure objects. -/
theorem crossesSquare_ext_pairs {m : Q.carrier ⥤ B.carrier} [m.Monoidal]
    (hm : IsCocontinuousLinear k m) {z : Q.carrier} {z' : B.carrier} (e : m.obj z ⟶ z')
    (f : ∀ r : Q.carrier, z ⊗ r ⟶ r ⊗ z)
    (hf : ∀ {r r' : Q.carrier} (g : r ⟶ r'), CrossesSquare (𝟙 z) g (f r) (f r'))
    (g : ∀ r : Q.carrier, z' ⊗ m.obj r ⟶ m.obj r ⊗ z')
    (hg : ∀ {r r' : Q.carrier} (v : r ⟶ r'), CrossesSquare (𝟙 z') (m.map v) (g r) (g r'))
    (h : ∀ x, CrossesSquare e (𝟙 _) (conjMap m (f (π.functor.obj x))) (g (π.functor.obj x)))
    (r : Q.carrier) : CrossesSquare e (𝟙 _) (conjMap m (f r)) (g r) :=
  @crossesSquare_ext k _ B.toTensCat B.toTensCat Q.toTensCat B.toTensCat (brProductTens π) m
    (inferInstance : m.Monoidal) hm z z' e f hf g hg h r

/-- The tensor product of `B` extends to the product `Q` of `B` with itself as a monoidal
functor. -/
theorem exists_multiplication :
    ∃ (m : Q.carrier ⥤ B.carrier) (_ : m.Monoidal) (θ : π.functor ⋙ m ≅ tensor B.carrier),
      NatTrans.IsMonoidal θ.hom ∧ IsCocontinuousLinear k m :=
  @exists_tensorExtension k _ B.toTensCat B.toTensCat Q.toTensCat B.toTensCat (brProductTens π)
    (tensor B.carrier) (inferInstance : (tensor B.carrier).Monoidal)
    (IsCocontinuousBilinear.of_iso (T := curriedTensor B.carrier)
      (NatIso.ofComponents (fun _ => NatIso.ofComponents (fun _ => Iso.refl _)
        (fun f => by
          change _ ◁ f ≫ 𝟙 _ = 𝟙 _ ≫ (𝟙 _ ⊗ₘ f)
          simp))
        (fun f => by
          ext Y
          change f ▷ Y ≫ 𝟙 _ = 𝟙 _ ≫ (f ⊗ₘ 𝟙 Y)
          simp))
      B.isPrTensor.isCocontinuousBilinear_curriedTensor)

/-- Pairs of braidings go to the braiding. -/
theorem conjMap_pair_braiding (x y : B.carrier × B.carrier) :
    conjMap π.functor (z := x) (p := y) (Prod.mkHom (β_ x.1 y.1).hom (β_ x.2 y.2).hom) =
      (β_ (π.functor.obj x) (π.functor.obj y)).hom := by
  rw [conjMap, reassoc_of% (π.isProdBraided x.1 y.1 x.2 y.2), Functor.Monoidal.μ_δ,
    Category.comp_id]

/-- Pairs of inverse braidings go to the inverse braiding. -/
theorem conjMap_pair_braiding_inv (x y : B.carrier × B.carrier) :
    conjMap π.functor (z := x) (p := y) (Prod.mkHom (β_ y.1 x.1).inv (β_ y.2 x.2).inv) =
      (β_ (π.functor.obj y) (π.functor.obj x)).inv := by
  have h := conjMap_pair_braiding π y x
  have hinv : conjMap π.functor (z := x) (p := y)
      (Prod.mkHom (β_ y.1 x.1).inv (β_ y.2 x.2).inv) ≫
        conjMap π.functor (z := y) (p := x) (Prod.mkHom (β_ y.1 x.1).hom (β_ y.2 x.2).hom) =
          𝟙 _ := by
    simp [conjMap, ← Functor.map_comp_assoc]
  rw [h] at hinv
  rw [← Iso.eq_comp_inv, Category.id_comp] at hinv
  exact hinv

variable {m : Q.carrier ⥤ B.carrier} [m.Monoidal] (θ : π.functor ⋙ m ≅ tensor B.carrier)

/-- The copy of an object in the first factor is carried to the object. -/
def leftCopyIso (a : B.carrier) : m.obj (π.functor.obj (a, 𝟙_ B.carrier)) ≅ a :=
  θ.app (a, 𝟙_ B.carrier) ≪≫ ρ_ a

/-- The copy of an object in the second factor is carried to the object. -/
def rightCopyIso (a : B.carrier) : m.obj (π.functor.obj (𝟙_ B.carrier, a)) ≅ a :=
  θ.app (𝟙_ B.carrier, a) ≪≫ λ_ a

variable [NatTrans.IsMonoidal θ.hom]

/-- A crossing of pairs is carried to its tensor product along the multiplication. -/
theorem crossesSquare_pair {x y : B.carrier × B.carrier} (f : x ⊗ y ⟶ y ⊗ x) :
    CrossesSquare (θ.hom.app x) (θ.hom.app y) (conjMap m (conjMap π.functor f))
      (conjMap (tensor B.carrier) f) := by
  rw [← conjMap_comp]
  exact CrossesSquare.natTrans θ.hom f

variable (hm : IsCocontinuousLinear k m)
include hm

/-- The inverse braiding with the first copy of an object is carried to the inverse braiding
with the object. -/
theorem crossesSquare_leftCopy_inv (a : B.carrier) (r : Q.carrier) :
    CrossesSquare (leftCopyIso π θ a).hom (𝟙 (m.obj r))
      (conjMap m (β_ r (π.functor.obj (a, 𝟙_ B.carrier))).inv) (β_ (m.obj r) a).inv := by
  refine crossesSquare_ext_pairs π hm _ _ (fun v => CrossesSquare.braiding_inv _ v)
    _ (fun v => CrossesSquare.braiding_inv _ _) (fun x => ?_) r
  obtain ⟨b, b'⟩ := x
  have h₁ := crossesSquare_pair π θ (x := (a, 𝟙_ B.carrier)) (y := (b, b'))
    (Prod.mkHom (β_ b a).inv (β_ b' (𝟙_ B.carrier)).inv)
  rw [conjMap_pair_braiding_inv π (a, 𝟙_ B.carrier) (b, b')] at h₁
  have h₂ := conjMap_tensor_left (β_ b a).inv b'
  rw [crossPair_braiding_inv, braiding_tensorUnit_left, ← braiding_inv_tensorUnit_right] at h₂
  have h₃ : CrossesSquare (𝟙 a) (θ.app (b, b')).inv (β_ (b ⊗ b') a).inv
      (β_ (m.obj (π.functor.obj (b, b'))) a).inv := CrossesSquare.braiding_inv _ _
  have := (h₁.comp h₂).comp h₃
  simpa [leftCopyIso] using this

/-- The braiding with the second copy of an object is carried to the braiding with the
object. -/
theorem crossesSquare_rightCopy (a : B.carrier) (r : Q.carrier) :
    CrossesSquare (rightCopyIso π θ a).hom (𝟙 (m.obj r))
      (conjMap m (β_ (π.functor.obj (𝟙_ B.carrier, a)) r).hom) (β_ a (m.obj r)).hom := by
  refine crossesSquare_ext_pairs π hm _ _ (fun v => CrossesSquare.braiding _ v)
    _ (fun v => CrossesSquare.braiding _ _) (fun x => ?_) r
  obtain ⟨b, b'⟩ := x
  have h₁ := crossesSquare_pair π θ (x := (𝟙_ B.carrier, a)) (y := (b, b'))
    (Prod.mkHom (β_ (𝟙_ B.carrier) b).hom (β_ a b').hom)
  rw [conjMap_pair_braiding π (𝟙_ B.carrier, a) (b, b')] at h₁
  have h₂ := conjMap_tensor_right (β_ a b').hom b
  rw [crossPair_braiding] at h₂
  have h₃ : CrossesSquare (𝟙 a) (θ.app (b, b')).inv (β_ a (b ⊗ b')).hom
      (β_ a (m.obj (π.functor.obj (b, b')))).hom := CrossesSquare.braiding _ _
  have := (h₁.comp h₂).comp h₃
  simpa [rightCopyIso] using this

/-- The inverse braiding with the second copy and the braiding with the first copy of an
object are carried to the same crossing. -/
theorem crossesSquare_copies (a : B.carrier) (r : Q.carrier) :
    CrossesSquare ((rightCopyIso π θ a).hom ≫ (leftCopyIso π θ a).inv) (𝟙 (m.obj r))
      (conjMap m (β_ r (π.functor.obj (𝟙_ B.carrier, a))).inv)
      (conjMap m (β_ (π.functor.obj (a, 𝟙_ B.carrier)) r).hom) := by
  refine crossesSquare_ext_pairs π hm _ _ (fun v => CrossesSquare.braiding_inv _ v)
    (fun r => conjMap m (β_ (π.functor.obj (a, 𝟙_ B.carrier)) r).hom)
    (fun v => ?_) (fun x => ?_) r
  · simpa using (CrossesSquare.braiding (𝟙 (π.functor.obj (a, 𝟙_ B.carrier))) v).map m
  obtain ⟨b, b'⟩ := x
  have h₁ := crossesSquare_pair π θ (x := (𝟙_ B.carrier, a)) (y := (b, b'))
    (Prod.mkHom (β_ b (𝟙_ B.carrier)).inv (β_ b' a).inv)
  rw [conjMap_pair_braiding_inv π (𝟙_ B.carrier, a) (b, b')] at h₁
  have h₂ := conjMap_tensor_right (β_ b' a).inv b
  rw [braiding_tensorUnit_left, ← braiding_inv_tensorUnit_right] at h₂
  have h₃ := crossesSquare_pair π θ (x := (a, 𝟙_ B.carrier)) (y := (b, b'))
    (Prod.mkHom (β_ a b).hom (β_ (𝟙_ B.carrier) b').hom)
  rw [conjMap_pair_braiding π (a, 𝟙_ B.carrier) (b, b')] at h₃
  have h₄ := conjMap_tensor_left (β_ a b).hom b'
  have h₅ := CrossesSquare.symm (e := θ.app (a, 𝟙_ B.carrier) ≪≫ ρ_ a) (d := θ.app (b, b'))
    (f := conjMap m (β_ (π.functor.obj (a, 𝟙_ B.carrier)) (π.functor.obj (b, b'))).hom)
    (g := crossPair (β_ a b).hom (β_ b' a).inv) (by simpa using h₃.comp h₄)
  have := (h₁.comp h₂).comp h₅
  simpa [rightCopyIso, leftCopyIso] using this

end BraidedDualizability.Chain
