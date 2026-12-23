import Canon.TensorCat.DeligneProduct
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic

/-!
# Functors between linear products of linear categories

The `k`-linear product `K ⊗ₖ L` of two `k`-linear categories (`TensorCat.LinearProduct`) is
functorial in both factors, and a linear product of three categories may be rebracketed.

## Main definitions

* `TensorCat.LinearProduct.map F H`: the functor `K ⊗ₖ L ⥤ K' ⊗ₖ L'` given by two linear
  functors `F : K ⥤ K'` and `H : L ⥤ L'`; it is monoidal, and braided, when `F` and `H` are,
  and full or faithful when both are.
* `TensorCat.LinearProduct.shuffle`: the functor `A ⊗ₖ (B ⊗ₖ C) ⥤ B ⊗ₖ (A ⊗ₖ C)` exchanging the
  first two of three factors, a braided monoidal full embedding.

## Main results

* `TensorCat.LinearProduct.exists_bicone_map_comp_embedding`: the images of `K ⊗ₖ L` under
  `LinearProduct.map F H` generate the completion of `K' ⊗ₖ L'` under finite direct sums, when
  `F` is essentially surjective and the images of `H` generate `L'`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory TensorProduct

universe w v u₁ u₂ u₃ u₄

namespace LinearProduct

section Map

variable {k : Type w} [Field k]
  {K : Type u₁} [Category.{v} K] [Preadditive K] [Linear k K]
  {L : Type u₂} [Category.{v} L] [Preadditive L] [Linear k L]
  {K' : Type u₃} [Category.{v} K'] [Preadditive K'] [Linear k K']
  {L' : Type u₄} [Category.{v} L'] [Preadditive L'] [Linear k L']
  (F : K ⥤ K') [F.Additive] [F.Linear k] (H : L ⥤ L') [H.Additive] [H.Linear k]

/-- The image `(F X, H Y)` of a pair `(X, Y)` under two functors. -/
abbrev mapObj (p : LinearProduct k K L) : LinearProduct k K' L' :=
  (F.obj p.1, H.obj p.2)

/-- The action on morphisms of the functor `K ⊗ₖ L ⥤ K' ⊗ₖ L'` given by two linear functors:
the tensor product of the linear maps `f ↦ F f` and `g ↦ H g`. -/
def mapHom (p q : LinearProduct k K L) : (p ⟶ q) →ₗ[k] (mapObj F H p ⟶ mapObj F H q) :=
  TensorProduct.map (F.mapLinearMap k) (H.mapLinearMap k)

/-- The image of a tensor `f ⊗ g` is the tensor `F f ⊗ H g`. -/
theorem mapHom_homMk {p q : LinearProduct k K L} (f : p.1 ⟶ q.1) (g : p.2 ⟶ q.2) :
    mapHom F H p q (homMk f g) =
      homMk (p := mapObj F H p) (q := mapObj F H q) (F.map f) (H.map g) :=
  rfl

variable (k) in
/-- The functor `K ⊗ₖ L ⥤ K' ⊗ₖ L'` given by two linear functors `F : K ⥤ K'` and
`H : L ⥤ L'`: a pair `(X, Y)` goes to `(F X, H Y)` and a tensor `f ⊗ g` to `F f ⊗ H g`. -/
def map : LinearProduct k K L ⥤ LinearProduct k K' L' where
  obj p := mapObj F H p
  map {p q} s := mapHom F H p q s
  map_id p := by
    rw [id_eq, mapHom_homMk, F.map_id, H.map_id]
    rfl
  map_comp {p q r} s t := by
    induction s using hom_induction with
    | add s s' hs hs' => rw [Preadditive.add_comp, map_add, map_add, hs, hs', Preadditive.add_comp]
    | homMk f g =>
      induction t using hom_induction with
      | add t t' ht ht' =>
        rw [Preadditive.comp_add, map_add, map_add, ht, ht', Preadditive.comp_add]
      | homMk f' g' =>
        rw [homMk_comp_homMk, mapHom_homMk, mapHom_homMk, mapHom_homMk, homMk_comp_homMk,
          F.map_comp, H.map_comp]

instance map_additive : (map k F H).Additive where
  map_add {p q s t} := (mapHom F H p q).map_add s t

instance map_linear : (map k F H).Linear k where
  map_smul {p q} s a := (mapHom F H p q).map_smul a s

instance map_full [F.Full] [H.Full] : (map k F H).Full where
  map_surjective {_ _} :=
    TensorProduct.map_surjective (g := F.mapLinearMap k) (g' := H.mapLinearMap k)
      (fun f => F.map_surjective f) (fun g => H.map_surjective g)

instance map_faithful [F.Faithful] [H.Faithful] : (map k F H).Faithful where
  map_injective {_ _} :=
    TensorProduct.map_injective_of_flat_flat' (F.mapLinearMap k) (H.mapLinearMap k)
      (fun _ _ h => F.map_injective h) (fun _ _ h => H.map_injective h)

end Map

section MonoidalLinear

variable {k : Type w} [Field k]
  {K : Type u₁} [Category.{v} K] [Preadditive K] [Linear k K]
  [MonoidalCategory K] [MonoidalPreadditive K] [MonoidalLinear k K]
  {L : Type u₂} [Category.{v} L] [Preadditive L] [Linear k L]
  [MonoidalCategory L] [MonoidalPreadditive L] [MonoidalLinear k L]

/-- The tensor product of `K ⊗ₖ L` is linear in each variable. -/
instance monoidalLinear : MonoidalLinear k (LinearProduct k K L) where
  whiskerLeft_smul p {q r} a t :=
    (TensorProduct.map₂ (tensorHomₗ k p.1 p.1 q.1 r.1) (tensorHomₗ k p.2 p.2 q.2 r.2)
      (𝟙 p)).map_smul a t
  smul_whiskerRight a {p q} s r :=
    LinearMap.map_smul₂ (TensorProduct.map₂ (tensorHomₗ k p.1 q.1 r.1 r.1)
      (tensorHomₗ k p.2 q.2 r.2 r.2)) a s (𝟙 r)

end MonoidalLinear

section MapMonoidal

variable {k : Type w} [Field k]
  {K : Type u₁} [Category.{v} K] [Preadditive K] [Linear k K]
  [MonoidalCategory K] [MonoidalPreadditive K] [MonoidalLinear k K]
  {L : Type u₂} [Category.{v} L] [Preadditive L] [Linear k L]
  [MonoidalCategory L] [MonoidalPreadditive L] [MonoidalLinear k L]
  {K' : Type u₃} [Category.{v} K'] [Preadditive K'] [Linear k K']
  [MonoidalCategory K'] [MonoidalPreadditive K'] [MonoidalLinear k K']
  {L' : Type u₄} [Category.{v} L'] [Preadditive L'] [Linear k L']
  [MonoidalCategory L'] [MonoidalPreadditive L'] [MonoidalLinear k L']
  (F : K ⥤ K') [F.Additive] [F.Linear k] [F.Monoidal]
  (H : L ⥤ L') [H.Additive] [H.Linear k] [H.Monoidal]

open Functor.LaxMonoidal Functor.Monoidal

/-- The tensorator of `LinearProduct.map F H`: the tensor of the tensorators of `F` and `H`. -/
def mapTensorIso (p q : LinearProduct k K L) :
    (map k F H).obj p ⊗ (map k F H).obj q ≅ (map k F H).obj (p ⊗ q) :=
  isoMk (p := (map k F H).obj p ⊗ (map k F H).obj q) (q := (map k F H).obj (p ⊗ q))
    (μIso F p.1 q.1) (μIso H p.2 q.2)

/-- The unit comparison of `LinearProduct.map F H`: the tensor of those of `F` and `H`. -/
def mapUnitIso : 𝟙_ (LinearProduct k K' L') ≅ (map k F H).obj (𝟙_ (LinearProduct k K L)) :=
  isoMk (p := 𝟙_ (LinearProduct k K' L')) (q := (map k F H).obj (𝟙_ (LinearProduct k K L)))
    (εIso F) (εIso H)

/-- The tensorators of `LinearProduct.map F H` are natural. -/
theorem map_tensorHom_comp_mapTensorIso {p q p' q' : LinearProduct k K L} (s : p ⟶ q)
    (t : p' ⟶ q') :
    tensorHom ((map k F H).map s) ((map k F H).map t) ≫ (mapTensorIso F H q q').hom =
      (mapTensorIso F H p p').hom ≫ (map k F H).map (tensorHom s t) := by
  induction s using hom_induction with
  | add s s' hs hs' =>
    rw [(map k F H).map_add, tensorHom_add_left, tensorHom_add_left, Preadditive.add_comp, hs,
      hs', (map k F H).map_add, Preadditive.comp_add]
  | homMk f g =>
    induction t using hom_induction with
    | add t t' ht ht' =>
      rw [(map k F H).map_add, tensorHom_add_right, tensorHom_add_right, Preadditive.add_comp,
        ht, ht', (map k F H).map_add, Preadditive.comp_add]
    | homMk f' g' =>
      exact congrArg₂ (homMk (p := (map k F H).obj p ⊗ (map k F H).obj p')
          (q := (map k F H).obj (q ⊗ q')))
        (μ_natural F f f') (μ_natural H g g')

/-- The functor `K ⊗ₖ L ⥤ K' ⊗ₖ L'` given by two linear monoidal functors is monoidal, with
the tensors of the structure morphisms of the two functors. -/
instance mapMonoidal : (map k F H).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := mapUnitIso F H
      μIso := mapTensorIso F H
      μIso_hom_natural_left := fun {p q} s r => by
        have h := map_tensorHom_comp_mapTensorIso F H s (𝟙 r)
        rw [(map k F H).map_id] at h
        exact h
      μIso_hom_natural_right := fun {p q} r t => by
        have h := map_tensorHom_comp_mapTensorIso F H (𝟙 r) t
        rw [(map k F H).map_id] at h
        exact h
      associativity := fun p q r =>
        congrArg₂ (homMk (p := ((map k F H).obj p ⊗ (map k F H).obj q) ⊗ (map k F H).obj r)
            (q := (map k F H).obj (p ⊗ (q ⊗ r))))
          (show (μ F p.1 q.1 ⊗ₘ 𝟙 (F.obj r.1)) ≫ μ F (p.1 ⊗ q.1) r.1 ≫
              F.map (α_ p.1 q.1 r.1).hom =
            (α_ (F.obj p.1) (F.obj q.1) (F.obj r.1)).hom ≫ (𝟙 (F.obj p.1) ⊗ₘ μ F q.1 r.1) ≫
              μ F p.1 (q.1 ⊗ r.1) by
            rw [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom]
            exact Functor.LaxMonoidal.associativity F p.1 q.1 r.1)
          (show (μ H p.2 q.2 ⊗ₘ 𝟙 (H.obj r.2)) ≫ μ H (p.2 ⊗ q.2) r.2 ≫
              H.map (α_ p.2 q.2 r.2).hom =
            (α_ (H.obj p.2) (H.obj q.2) (H.obj r.2)).hom ≫ (𝟙 (H.obj p.2) ⊗ₘ μ H q.2 r.2) ≫
              μ H p.2 (q.2 ⊗ r.2) by
            rw [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom]
            exact Functor.LaxMonoidal.associativity H p.2 q.2 r.2)
      left_unitality := fun p =>
        congrArg₂ (homMk (p := 𝟙_ (LinearProduct k K' L') ⊗ (map k F H).obj p)
            (q := (map k F H).obj p))
          (show (λ_ (F.obj p.1)).hom =
              (ε F ⊗ₘ 𝟙 (F.obj p.1)) ≫ μ F (𝟙_ K) p.1 ≫ F.map (λ_ p.1).hom by
            rw [MonoidalCategory.tensorHom_id]
            exact Functor.LaxMonoidal.left_unitality F p.1)
          (show (λ_ (H.obj p.2)).hom =
              (ε H ⊗ₘ 𝟙 (H.obj p.2)) ≫ μ H (𝟙_ L) p.2 ≫ H.map (λ_ p.2).hom by
            rw [MonoidalCategory.tensorHom_id]
            exact Functor.LaxMonoidal.left_unitality H p.2)
      right_unitality := fun p =>
        congrArg₂ (homMk (p := (map k F H).obj p ⊗ 𝟙_ (LinearProduct k K' L'))
            (q := (map k F H).obj p))
          (show (ρ_ (F.obj p.1)).hom =
              (𝟙 (F.obj p.1) ⊗ₘ ε F) ≫ μ F p.1 (𝟙_ K) ≫ F.map (ρ_ p.1).hom by
            rw [MonoidalCategory.id_tensorHom]
            exact Functor.LaxMonoidal.right_unitality F p.1)
          (show (ρ_ (H.obj p.2)).hom =
              (𝟙 (H.obj p.2) ⊗ₘ ε H) ≫ μ H p.2 (𝟙_ L) ≫ H.map (ρ_ p.2).hom by
            rw [MonoidalCategory.id_tensorHom]
            exact Functor.LaxMonoidal.right_unitality H p.2) }

end MapMonoidal

section MapBraided

variable {k : Type w} [Field k]
  {K : Type u₁} [Category.{v} K] [Preadditive K] [Linear k K]
  [MonoidalCategory K] [MonoidalPreadditive K] [MonoidalLinear k K] [BraidedCategory K]
  {L : Type u₂} [Category.{v} L] [Preadditive L] [Linear k L]
  [MonoidalCategory L] [MonoidalPreadditive L] [MonoidalLinear k L] [BraidedCategory L]
  {K' : Type u₃} [Category.{v} K'] [Preadditive K'] [Linear k K']
  [MonoidalCategory K'] [MonoidalPreadditive K'] [MonoidalLinear k K'] [BraidedCategory K']
  {L' : Type u₄} [Category.{v} L'] [Preadditive L'] [Linear k L']
  [MonoidalCategory L'] [MonoidalPreadditive L'] [MonoidalLinear k L'] [BraidedCategory L']
  (F : K ⥤ K') [F.Additive] [F.Linear k] [F.Braided]
  (H : L ⥤ L') [H.Additive] [H.Linear k] [H.Braided]

/-- The functor `K ⊗ₖ L ⥤ K' ⊗ₖ L'` given by two linear braided functors is braided. -/
instance mapBraided : (map k F H).Braided where
  braided p q :=
    congrArg₂ (homMk (p := (map k F H).obj p ⊗ (map k F H).obj q)
        (q := (map k F H).obj (q ⊗ p)))
      (Functor.LaxBraided.braided (F := F) p.1 q.1) (Functor.LaxBraided.braided (F := H) p.2 q.2)

end MapBraided

section Shuffle

variable {k : Type w} [Field k]
  {A : Type u₁} [Category.{v} A] [Preadditive A] [Linear k A]
  {B : Type u₂} [Category.{v} B] [Preadditive B] [Linear k B]
  {C : Type u₃} [Category.{v} C] [Preadditive C] [Linear k C]

/-- A property of the morphisms of `A ⊗ₖ (B ⊗ₖ C)` that holds for the tensors `f ⊗ (g ⊗ h)` and
is stable under sums holds for all of them. -/
theorem hom_induction₃ {p q : LinearProduct k A (LinearProduct k B C)}
    {motive : (p ⟶ q) → Prop}
    (homMk : ∀ (f : p.1 ⟶ q.1) (g : p.2.1 ⟶ q.2.1) (h : p.2.2 ⟶ q.2.2),
      motive (homMk f (homMk (p := p.2) (q := q.2) g h)))
    (add : ∀ s t : p ⟶ q, motive s → motive t → motive (s + t)) (s : p ⟶ q) : motive s := by
  induction s using hom_induction with
  | add s t hs ht => exact add s t hs ht
  | homMk f u =>
    induction u using hom_induction with
    | add u u' hu hu' =>
      rw [homMk_add_right]
      exact add _ _ hu hu'
    | homMk g h => exact homMk f g h

/-- The triple `(Y, (X, Z))` obtained from `(X, (Y, Z))`. -/
abbrev shuffleObj (p : LinearProduct k A (LinearProduct k B C)) :
    LinearProduct k B (LinearProduct k A C) :=
  (p.2.1, (p.1, p.2.2))

/-- The exchange of the first two factors of a tensor product of three morphism spaces. -/
def shuffleHom (p q : LinearProduct k A (LinearProduct k B C)) :
    (p ⟶ q) →ₗ[k] (shuffleObj p ⟶ shuffleObj q) :=
  (TensorProduct.leftComm k (p.1 ⟶ q.1) (p.2.1 ⟶ q.2.1) (p.2.2 ⟶ q.2.2)).toLinearMap

/-- The exchange sends `f ⊗ (g ⊗ h)` to `g ⊗ (f ⊗ h)`. -/
theorem shuffleHom_homMk {p q : LinearProduct k A (LinearProduct k B C)} (f : p.1 ⟶ q.1)
    (g : p.2.1 ⟶ q.2.1) (h : p.2.2 ⟶ q.2.2) :
    shuffleHom p q (homMk f (homMk (p := p.2) (q := q.2) g h)) =
      homMk (p := shuffleObj p) (q := shuffleObj q) g
        (homMk (p := (shuffleObj p).2) (q := (shuffleObj q).2) f h) :=
  rfl

variable (k A B C) in
/-- The functor `A ⊗ₖ (B ⊗ₖ C) ⥤ B ⊗ₖ (A ⊗ₖ C)` exchanging the first two of three factors:
`(X, (Y, Z))` goes to `(Y, (X, Z))` and `f ⊗ (g ⊗ h)` to `g ⊗ (f ⊗ h)`. -/
def shuffle : LinearProduct k A (LinearProduct k B C) ⥤ LinearProduct k B (LinearProduct k A C) where
  obj p := shuffleObj p
  map {p q} s := shuffleHom p q s
  map_id p := by
    rw [id_eq, id_eq, shuffleHom_homMk]
    rfl
  map_comp {p q r} s t := by
    induction s using hom_induction₃ with
    | add s s' hs hs' => rw [Preadditive.add_comp, map_add, map_add, hs, hs', Preadditive.add_comp]
    | homMk f g h =>
      induction t using hom_induction₃ with
      | add t t' ht ht' =>
        rw [Preadditive.comp_add, map_add, map_add, ht, ht', Preadditive.comp_add]
      | homMk f' g' h' =>
        rw [homMk_comp_homMk, homMk_comp_homMk, shuffleHom_homMk, shuffleHom_homMk,
          shuffleHom_homMk, homMk_comp_homMk, homMk_comp_homMk]

instance shuffle_additive : (shuffle k A B C).Additive where
  map_add {p q s t} := (shuffleHom p q).map_add s t

instance shuffle_linear : (shuffle k A B C).Linear k where
  map_smul {p q} s a := (shuffleHom p q).map_smul a s

instance shuffle_full : (shuffle k A B C).Full where
  map_surjective {p q} :=
    (TensorProduct.leftComm k (p.1 ⟶ q.1) (p.2.1 ⟶ q.2.1) (p.2.2 ⟶ q.2.2)).surjective

instance shuffle_faithful : (shuffle k A B C).Faithful where
  map_injective {p q} :=
    (TensorProduct.leftComm k (p.1 ⟶ q.1) (p.2.1 ⟶ q.2.1) (p.2.2 ⟶ q.2.2)).injective

end Shuffle

section ShuffleMonoidal

variable {k : Type w} [Field k]
  {A : Type u₁} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
  {B : Type u₂} [Category.{v} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] [MonoidalPreadditive B] [MonoidalLinear k B]
  {C : Type u₃} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The tensorator of the exchange of the first two factors: the tensor of three identities. -/
def shuffleTensorIso (p q : LinearProduct k A (LinearProduct k B C)) :
    (shuffle k A B C).obj p ⊗ (shuffle k A B C).obj q ≅ (shuffle k A B C).obj (p ⊗ q) :=
  isoMk (p := (shuffle k A B C).obj p ⊗ (shuffle k A B C).obj q)
    (q := (shuffle k A B C).obj (p ⊗ q)) (Iso.refl (p.2.1 ⊗ q.2.1))
    (isoMk (p := ((shuffle k A B C).obj p ⊗ (shuffle k A B C).obj q).2)
      (q := ((shuffle k A B C).obj (p ⊗ q)).2) (Iso.refl (p.1 ⊗ q.1)) (Iso.refl (p.2.2 ⊗ q.2.2)))

/-- The unit comparison of the exchange of the first two factors: the tensor of three
identities. -/
def shuffleUnitIso :
    𝟙_ (LinearProduct k B (LinearProduct k A C)) ≅
      (shuffle k A B C).obj (𝟙_ (LinearProduct k A (LinearProduct k B C))) :=
  isoMk (p := 𝟙_ (LinearProduct k B (LinearProduct k A C)))
    (q := (shuffle k A B C).obj (𝟙_ (LinearProduct k A (LinearProduct k B C)))) (Iso.refl (𝟙_ B))
    (isoMk (p := (𝟙_ (LinearProduct k B (LinearProduct k A C))).2)
      (q := ((shuffle k A B C).obj (𝟙_ (LinearProduct k A (LinearProduct k B C)))).2)
      (Iso.refl (𝟙_ A)) (Iso.refl (𝟙_ C)))

/-- The tensorators of the exchange of the first two factors are natural. -/
theorem shuffle_map_tensorHom_comp_shuffleTensorIso
    {p q p' q' : LinearProduct k A (LinearProduct k B C)} (s : p ⟶ q) (t : p' ⟶ q') :
    tensorHom ((shuffle k A B C).map s) ((shuffle k A B C).map t) ≫ (shuffleTensorIso q q').hom =
      (shuffleTensorIso p p').hom ≫ (shuffle k A B C).map (tensorHom s t) := by
  induction s using hom_induction₃ with
  | add s s' hs hs' =>
    rw [(shuffle k A B C).map_add, tensorHom_add_left, tensorHom_add_left, Preadditive.add_comp,
      hs, hs', (shuffle k A B C).map_add, Preadditive.comp_add]
  | homMk f g h =>
    induction t using hom_induction₃ with
    | add t t' ht ht' =>
      rw [(shuffle k A B C).map_add, tensorHom_add_right, tensorHom_add_right,
        Preadditive.add_comp, ht, ht', (shuffle k A B C).map_add, Preadditive.comp_add]
    | homMk f' g' h' =>
      exact congrArg₂ (homMk (p := (shuffle k A B C).obj p ⊗ (shuffle k A B C).obj p')
          (q := (shuffle k A B C).obj (q ⊗ q')))
        (show (g ⊗ₘ g') ≫ 𝟙 _ = 𝟙 _ ≫ (g ⊗ₘ g') by rw [Category.comp_id, Category.id_comp])
        (congrArg₂ (homMk (p := ((shuffle k A B C).obj p ⊗ (shuffle k A B C).obj p').2)
            (q := ((shuffle k A B C).obj (q ⊗ q')).2))
          (show (f ⊗ₘ f') ≫ 𝟙 _ = 𝟙 _ ≫ (f ⊗ₘ f') by rw [Category.comp_id, Category.id_comp])
          (show (h ⊗ₘ h') ≫ 𝟙 _ = 𝟙 _ ≫ (h ⊗ₘ h') by rw [Category.comp_id, Category.id_comp]))

/-- The exchange of the first two of three factors is a monoidal functor, with identities as
structure morphisms. -/
instance shuffleMonoidal : (shuffle k A B C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := shuffleUnitIso
      μIso := shuffleTensorIso
      μIso_hom_natural_left := fun {p q} s r => by
        have h := shuffle_map_tensorHom_comp_shuffleTensorIso s (𝟙 r)
        rw [(shuffle k A B C).map_id] at h
        exact h
      μIso_hom_natural_right := fun {p q} r t => by
        have h := shuffle_map_tensorHom_comp_shuffleTensorIso (𝟙 r) t
        rw [(shuffle k A B C).map_id] at h
        exact h
      associativity := fun p q r =>
        congrArg₂ (homMk
            (p := ((shuffle k A B C).obj p ⊗ (shuffle k A B C).obj q) ⊗ (shuffle k A B C).obj r)
            (q := (shuffle k A B C).obj (p ⊗ (q ⊗ r))))
          (show (𝟙 (p.2.1 ⊗ q.2.1) ⊗ₘ 𝟙 r.2.1) ≫ 𝟙 _ ≫ (α_ p.2.1 q.2.1 r.2.1).hom =
            (α_ p.2.1 q.2.1 r.2.1).hom ≫ (𝟙 p.2.1 ⊗ₘ 𝟙 (q.2.1 ⊗ r.2.1)) ≫ 𝟙 _ by simp)
          (congrArg₂ (homMk
              (p := (((shuffle k A B C).obj p ⊗ (shuffle k A B C).obj q) ⊗
                (shuffle k A B C).obj r).2)
              (q := ((shuffle k A B C).obj (p ⊗ (q ⊗ r))).2))
            (show (𝟙 (p.1 ⊗ q.1) ⊗ₘ 𝟙 r.1) ≫ 𝟙 _ ≫ (α_ p.1 q.1 r.1).hom =
              (α_ p.1 q.1 r.1).hom ≫ (𝟙 p.1 ⊗ₘ 𝟙 (q.1 ⊗ r.1)) ≫ 𝟙 _ by simp)
            (show (𝟙 (p.2.2 ⊗ q.2.2) ⊗ₘ 𝟙 r.2.2) ≫ 𝟙 _ ≫ (α_ p.2.2 q.2.2 r.2.2).hom =
              (α_ p.2.2 q.2.2 r.2.2).hom ≫ (𝟙 p.2.2 ⊗ₘ 𝟙 (q.2.2 ⊗ r.2.2)) ≫ 𝟙 _ by simp))
      left_unitality := fun p =>
        congrArg₂ (homMk
            (p := 𝟙_ (LinearProduct k B (LinearProduct k A C)) ⊗ (shuffle k A B C).obj p)
            (q := (shuffle k A B C).obj p))
          (show (λ_ p.2.1).hom = (𝟙 (𝟙_ B) ⊗ₘ 𝟙 p.2.1) ≫ 𝟙 _ ≫ (λ_ p.2.1).hom by simp)
          (congrArg₂ (homMk
              (p := (𝟙_ (LinearProduct k B (LinearProduct k A C)) ⊗ (shuffle k A B C).obj p).2)
              (q := ((shuffle k A B C).obj p).2))
            (show (λ_ p.1).hom = (𝟙 (𝟙_ A) ⊗ₘ 𝟙 p.1) ≫ 𝟙 _ ≫ (λ_ p.1).hom by simp)
            (show (λ_ p.2.2).hom = (𝟙 (𝟙_ C) ⊗ₘ 𝟙 p.2.2) ≫ 𝟙 _ ≫ (λ_ p.2.2).hom by simp))
      right_unitality := fun p =>
        congrArg₂ (homMk
            (p := (shuffle k A B C).obj p ⊗ 𝟙_ (LinearProduct k B (LinearProduct k A C)))
            (q := (shuffle k A B C).obj p))
          (show (ρ_ p.2.1).hom = (𝟙 p.2.1 ⊗ₘ 𝟙 (𝟙_ B)) ≫ 𝟙 _ ≫ (ρ_ p.2.1).hom by simp)
          (congrArg₂ (homMk
              (p := ((shuffle k A B C).obj p ⊗ 𝟙_ (LinearProduct k B (LinearProduct k A C))).2)
              (q := ((shuffle k A B C).obj p).2))
            (show (ρ_ p.1).hom = (𝟙 p.1 ⊗ₘ 𝟙 (𝟙_ A)) ≫ 𝟙 _ ≫ (ρ_ p.1).hom by simp)
            (show (ρ_ p.2.2).hom = (𝟙 p.2.2 ⊗ₘ 𝟙 (𝟙_ C)) ≫ 𝟙 _ ≫ (ρ_ p.2.2).hom by simp)) }

end ShuffleMonoidal

section ShuffleBraided

variable {k : Type w} [Field k]
  {A : Type u₁} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [BraidedCategory A]
  {B : Type u₂} [Category.{v} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] [MonoidalPreadditive B] [MonoidalLinear k B] [BraidedCategory B]
  {C : Type u₃} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]

/-- The exchange of the first two of three factors is a braided functor. -/
instance shuffleBraided : (shuffle k A B C).Braided where
  braided p q :=
    congrArg₂ (homMk (p := (shuffle k A B C).obj p ⊗ (shuffle k A B C).obj q)
        (q := (shuffle k A B C).obj (q ⊗ p)))
      (show 𝟙 _ ≫ (β_ p.2.1 q.2.1).hom = (β_ p.2.1 q.2.1).hom ≫ 𝟙 _ by
        rw [Category.comp_id, Category.id_comp])
      (congrArg₂ (homMk (p := ((shuffle k A B C).obj p ⊗ (shuffle k A B C).obj q).2)
          (q := ((shuffle k A B C).obj (q ⊗ p)).2))
        (show 𝟙 _ ≫ (β_ p.1 q.1).hom = (β_ p.1 q.1).hom ≫ 𝟙 _ by
          rw [Category.comp_id, Category.id_comp])
        (show 𝟙 _ ≫ (β_ p.2.2 q.2.2).hom = (β_ p.2.2 q.2.2).hom ≫ 𝟙 _ by
          rw [Category.comp_id, Category.id_comp]))

end ShuffleBraided

section Generation

open Limits

/-- A finite biproduct of objects that are finite biproducts of members of a family is a finite
biproduct of members of the family. -/
theorem exists_bicone_of_iso_biproduct {W : Type u₁} [Category.{v} W] [Preadditive W]
    [HasFiniteBiproducts W] {L : Type u₂} (J : L → W) {ι : Type} [Finite ι] (Y : ι → W) {Z : W}
    (e : Z ≅ ⨁ Y)
    (h : ∀ i, ∃ (n : ℕ) (a : Fin n → L) (b : Bicone fun j => J (a j)),
      Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ Y i)) :
    ∃ (n : ℕ) (a : Fin n → L) (b : Bicone fun j => J (a j)),
      Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ Z) := by
  choose n a b hb eb using h
  have := Fintype.ofFinite ι
  let ε : Fin (Nat.card (Σ i, Fin (n i))) ≃ Σ i, Fin (n i) := (Finite.equivFin _).symm
  exact ⟨_, fun m => a (ε m).1 (ε m).2, biproduct.bicone _, ⟨biproduct.isBilimit _⟩,
    ⟨biproduct.reindex ε (fun p : Σ i, Fin (n i) => J (a p.1 p.2)) ≪≫
      (biproductBiproductIso (fun i => Fin (n i)) fun i j => J (a i j)).symm ≪≫
      biproduct.mapIso (fun i => (biproduct.uniqueUpToIso _ (hb i).some).symm ≪≫ (eb i).some) ≪≫
      e.symm⟩⟩

variable {k : Type w} [Field k]
  {K : Type u₁} [Category.{v} K] [Preadditive K] [Linear k K]
  {L : Type u₂} [Category.{v} L] [Preadditive L] [Linear k L]
  {K' : Type u₃} [Category.{v} K'] [Preadditive K'] [Linear k K']
  {L' : Type u₄} [Category.{v} L'] [Preadditive L'] [Linear k L']

variable (k) in
/-- The functor `Y ↦ (X, Y)` from `L` to `K ⊗ₖ L`, for an object `X` of `K`; it sends `g` to
`𝟙 X ⊗ g`. -/
def inr (X : K) : L ⥤ LinearProduct k K L where
  obj Y := (X, Y)
  map {Y Y'} g := homMk (p := (X, Y)) (q := (X, Y')) (𝟙 X) g
  map_id _ := rfl
  map_comp {Y₁ Y₂ Y₃} g g' := by
    have h := homMk_comp_homMk (k := k) (p := ((X, Y₁) : LinearProduct k K L)) (q := (X, Y₂))
      (r := (X, Y₃)) (𝟙 X) g (𝟙 X) g'
    rw [Category.comp_id] at h
    exact h.symm

/-- The functor `Y ↦ (X, Y)` is additive. -/
instance inr_additive (X : K) : (inr k (L := L) X).Additive where
  map_add {Y Y' g g'} := homMk_add_right (p := (X, Y)) (q := (X, Y')) (𝟙 X) g g'

/-- **The images of `K ⊗ₖ L` generate the completion of `K' ⊗ₖ L'`.**  Let `F : K ⥤ K'` be an
essentially surjective linear functor and `H : L ⥤ L'` a linear functor such that every object
of `L'` is a finite direct sum of objects `H Y`.  Then every object of the completion of
`K' ⊗ₖ L'` under finite direct sums is a finite direct sum of one-member families of pairs
`(F X, H Y)`. -/
theorem exists_bicone_map_comp_embedding (F : K ⥤ K') [F.Additive] [F.Linear k] [F.EssSurj]
    (H : L ⥤ L') [H.Additive] [H.Linear k]
    (hH : ∀ Y : L', ∃ (n : ℕ) (a : Fin n → L) (b : Bicone fun j => H.obj (a j)),
      Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ Y))
    (Z : Mat_ (LinearProduct k K' L')) :
    ∃ (n : ℕ) (a : Fin n → LinearProduct k K L)
      (b : Bicone fun j => (map k F H ⋙ Mat_.embedding (LinearProduct k K' L')).obj (a j)),
      Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ Z) := by
  refine exists_bicone_of_iso_biproduct _ (fun i => (Mat_.embedding _).obj (Z.X i))
    Z.isoBiproductEmbedding fun i => ?_
  obtain ⟨n, a, b, ⟨hb⟩, ⟨eb⟩⟩ := hH (Z.X i).2
  let Φ : L' ⥤ Mat_ (LinearProduct k K' L') :=
    inr k (F.obj (F.objPreimage (Z.X i).1)) ⋙ Mat_.embedding _
  exact ⟨n, fun j => (F.objPreimage (Z.X i).1, a j), Φ.mapBicone b, ⟨isBilimitOfPreserves Φ hb⟩,
    ⟨Φ.mapIso eb ≪≫ (Mat_.embedding _).mapIso
      (isoMk (p := (F.obj (F.objPreimage (Z.X i).1), (Z.X i).2)) (q := Z.X i)
        (F.objObjPreimageIso (Z.X i).1) (Iso.refl _))⟩⟩

end Generation

end LinearProduct

end TensorCat
