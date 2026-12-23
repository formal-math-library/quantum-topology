import Canon.CategoryTheory.Monoidal.TensorCategory.Semigroup
import Mathlib.RepresentationTheory.Rep.Res

/-!
# Representations over the Ran space of a discrete set of points

Let `P` be a set and `G` a monoid. A point of the Ran space of the discrete set `P` is a nonempty
finite subset `S`. A family over the Ran space consists of a representation `V S` of `S → G` for
every such `S`. Convolution along the union of subsets,
`(V ⋆ W) R = ⨁ (S ∪ T = R), V S ⊗ W T`, makes the families into a category with an associative
product. It has no unit object in general: see `Canon.Lemmas.ComplementaryLemmas.RanConvolution.Point`.

## Main definitions

* `ComplementaryLemmas.RanConvolution.Family`: the category of families.
* `ComplementaryLemmas.RanConvolution.Conv`: the convolution of two families at a point of the Ran space.

## Main results

* The families are a semigroup category under convolution.
-/

universe u

open CategoryTheory TensorProduct

namespace ComplementaryLemmas.RanConvolution

noncomputable section

variable (P : Type u)

/-- A point of the Ran space of the discrete set `P`: a nonempty finite subset of `P`. -/
abbrev Pt : Type u :=
  {S : Finset P // S.Nonempty}

variable {P}

/-- The restriction of functions to a smaller subset, as a homomorphism of the powers of `G`. -/
def restrict (G : Type u) [Monoid G] {S T : Pt P} (h : S.1 ⊆ T.1) : (T.1 → G) →* (S.1 → G) where
  toFun g x := g ⟨x, h x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

variable [DecidableEq P]

/-- The union of two points of the Ran space. -/
def union (S T : Pt P) : Pt P :=
  ⟨S.1 ∪ T.1, S.2.mono Finset.subset_union_left⟩

/-- Unions of points of the Ran space are associative. -/
theorem union_assoc (S T R : Pt P) : union (union S T) R = union S (union T R) :=
  Subtype.ext (Finset.union_assoc _ _ _)

/-- The first member of a union is contained in it. -/
theorem left_subset {S T R : Pt P} (h : union S T = R) : S.1 ⊆ R.1 :=
  h ▸ Finset.subset_union_left

/-- The second member of a union is contained in it. -/
theorem right_subset {S T R : Pt P} (h : union S T = R) : T.1 ⊆ R.1 :=
  h ▸ Finset.subset_union_right

variable (k G : Type u) [CommRing k] [Monoid G]

variable (P) in
/-- The families of representations over the Ran space of `P`: a representation of `S → G` for
every nonempty finite subset `S` of `P`. -/
def Family : Type (u + 1) :=
  ∀ S : Pt P, Rep.{u} k (S.1 → G)

instance : Category.{u} (Family P k G) :=
  inferInstanceAs (Category (∀ S : Pt P, Rep.{u} k (S.1 → G)))

variable {k G}

/-- The convolution of two families at `R`: the sum of `V S ⊗ W T` over `S ∪ T = R`. -/
def Conv (V W : Family P k G) (R : Pt P) : Type u :=
  DirectSum {q : Pt P × Pt P // union q.1 q.2 = R} fun q => V q.1.1 ⊗[k] W q.1.2

instance (V W : Family P k G) (R : Pt P) : AddCommGroup (Conv V W R) :=
  inferInstanceAs (AddCommGroup (DirectSum _ _))

instance (V W : Family P k G) (R : Pt P) : Module k (Conv V W R) :=
  inferInstanceAs (Module k (DirectSum _ _))

variable {V W U V' W' U' : Family P k G} {R S T : Pt P}

/-- The element `v ⊗ w` of the convolution at `R`, for `v` at `S` and `w` at `T` with
`S ∪ T = R`. -/
def mk (h : union S T = R) : V S →ₗ[k] W T →ₗ[k] Conv V W R :=
  (TensorProduct.mk k (V S) (W T)).compr₂
    (DirectSum.lof k {q : Pt P × Pt P // union q.1 q.2 = R} (fun q => V q.1.1 ⊗[k] W q.1.2)
      ⟨(S, T), h⟩)

section Lift

variable {M : Type*} [AddCommGroup M] [Module k M]

/-- The linear map out of the convolution given by bilinear maps on the summands. -/
def lift (f : ∀ S T, union S T = R → (V S →ₗ[k] W T →ₗ[k] M)) : Conv V W R →ₗ[k] M :=
  DirectSum.toModule k _ M fun q => TensorProduct.lift (f q.1.1 q.1.2 q.2)

/-- The value of `lift` on an element `v ⊗ w`. -/
@[simp]
theorem lift_mk (f : ∀ S T, union S T = R → (V S →ₗ[k] W T →ₗ[k] M)) (h : union S T = R)
    (v : V S) (w : W T) : lift f (mk h v w) = f S T h v w := by
  change DirectSum.toModule k _ M _ (DirectSum.lof k _ _ _ _) = _
  rw [DirectSum.toModule_lof]
  rfl

/-- Linear maps out of the convolution are determined by their values on the elements `v ⊗ w`. -/
theorem linearMap_ext {f g : Conv V W R →ₗ[k] M}
    (hfg : ∀ S T (h : union S T = R) (v : V S) (w : W T), f (mk h v w) = g (mk h v w)) : f = g :=
  DirectSum.linearMap_ext _ fun q => TensorProduct.ext' fun v w => hfg q.1.1 q.1.2 q.2 v w

end Lift

/-- A property of the elements of the convolution holds if it holds for the elements `v ⊗ w` and
is kept by sums. -/
theorem conv_induction {p : Conv V W R → Prop} (x : Conv V W R) (zero : p 0)
    (add : ∀ x y, p x → p y → p (x + y))
    (tmul : ∀ S T (h : union S T = R) (v : V S) (w : W T), p (mk h v w)) : p x := by
  let M (q : {q : Pt P × Pt P // union q.1 q.2 = R}) : Type u := V q.1.1 ⊗[k] W q.1.2
  refine DirectSum.induction_on (β := M) x zero (fun q t => ?_) add
  refine TensorProduct.induction_on (motive := fun t => p (DirectSum.of M q t)) t ?_
    (fun v w => tmul q.1.1 q.1.2 q.2 v w) fun s t hs ht => ?_
  · exact (map_zero (DirectSum.of M q)).symm ▸ zero
  · exact (map_add (DirectSum.of M q) s t).symm ▸ add _ _ hs ht

/-- The map of convolutions given by linear maps on the members of the two families. -/
def convMap (f : ∀ S : Pt P, V S →ₗ[k] V' S) (g : ∀ S : Pt P, W S →ₗ[k] W' S) (R : Pt P) :
    Conv V W R →ₗ[k] Conv V' W' R :=
  lift fun S T h => (mk h).compl₁₂ (f S) (g T)

/-- The value of `convMap` on an element `v ⊗ w`. -/
@[simp]
theorem convMap_mk (f : ∀ S : Pt P, V S →ₗ[k] V' S) (g : ∀ S : Pt P, W S →ₗ[k] W' S)
    (h : union S T = R) (v : V S) (w : W T) :
    convMap f g R (mk h v w) = mk h (f S v) (g T w) :=
  lift_mk _ _ _ _

/-- The action of an element of `R → G` on the convolution at `R`, through the restrictions to
`S` and `T`. -/
def convAct (V W : Family P k G) (R : Pt P) (g : R.1 → G) : Conv V W R →ₗ[k] Conv V W R :=
  lift fun S T h => (mk h).compl₁₂ ((V S).ρ (restrict G (left_subset h) g))
    ((W T).ρ (restrict G (right_subset h) g))

/-- The value of `convAct` on an element `v ⊗ w`. -/
@[simp]
theorem convAct_mk (h : union S T = R) (g : R.1 → G) (v : V S) (w : W T) :
    convAct V W R g (mk h v w) = mk h ((V S).ρ (restrict G (left_subset h) g) v)
      ((W T).ρ (restrict G (right_subset h) g) w) :=
  lift_mk _ _ _ _

/-- The representation of `R → G` on the convolution at `R`. -/
def convρ (V W : Family P k G) (R : Pt P) : Representation k (R.1 → G) (Conv V W R) where
  toFun := convAct V W R
  map_one' := linearMap_ext fun S T h v w => by
    rw [convAct_mk, map_one, map_one, map_one, map_one]
    rfl
  map_mul' g g' := linearMap_ext fun S T h v w => by
    rw [convAct_mk, map_mul, map_mul, map_mul, map_mul, Module.End.mul_apply,
      Module.End.mul_apply, Module.End.mul_apply, convAct_mk, convAct_mk]

/-- An element of `R → G` acts on `v ⊗ w` through its restrictions. -/
@[simp]
theorem convρ_mk (h : union S T = R) (g : R.1 → G) (v : V S) (w : W T) :
    convρ V W R g (mk h v w) = mk h ((V S).ρ (restrict G (left_subset h) g) v)
      ((W T).ρ (restrict G (right_subset h) g) w) :=
  convAct_mk _ _ _ _

/-! ### The product of families -/

/-- A linear map between convolutions that respects the actions on the elements `v ⊗ w`, as a
morphism of representations. -/
def homOfMk {N : Rep.{u} k (R.1 → G)} (f : Conv V W R →ₗ[k] N)
    (hf : ∀ S T (h : union S T = R) (g : R.1 → G) (v : V S) (w : W T),
      f (mk h ((V S).ρ (restrict G (left_subset h) g) v)
        ((W T).ρ (restrict G (right_subset h) g) w)) = N.ρ g (f (mk h v w))) :
    Rep.of (convρ V W R) ⟶ N :=
  Rep.ofHom ⟨f, fun g => linearMap_ext fun S T h v w => by
    rw [LinearMap.comp_apply, convρ_mk, LinearMap.comp_apply, hf]⟩

/-- Morphisms out of a convolution are determined by their values on the elements `v ⊗ w`. -/
theorem hom_ext {N : Rep.{u} k (R.1 → G)} {f g : Rep.of (convρ V W R) ⟶ N}
    (hfg : ∀ S T (h : union S T = R) (v : V S) (w : W T),
      f.hom.toLinearMap (mk h v w) = g.hom.toLinearMap (mk h v w)) : f = g :=
  Rep.hom_ext (Representation.IntertwiningMap.ext (linearMap_ext hfg))

/-- The morphism of convolutions given by morphisms of the two families. -/
def tensorMap (f : V ⟶ V') (g : W ⟶ W') (R : Pt P) :
    Rep.of (convρ V W R) ⟶ Rep.of (convρ V' W' R) :=
  homOfMk (convMap (fun S => (f S).hom.toLinearMap) (fun S => (g S).hom.toLinearMap) R)
    fun S T h a v w => by
      rw [convMap_mk, convMap_mk]
      exact (congrArg₂ (fun a b => mk h a b) (Rep.hom_comm_apply (f S) _ v)
        (Rep.hom_comm_apply (g T) _ w)).trans (convρ_mk h a _ _).symm

/-- The value of `tensorMap` on an element `v ⊗ w`. -/
theorem tensorMap_mk (f : V ⟶ V') (g : W ⟶ W') (h : union S T = R) (v : V S) (w : W T) :
    (tensorMap f g R).hom.toLinearMap (mk h v w) =
      mk h ((f S).hom.toLinearMap v) ((g T).hom.toLinearMap w) :=
  convMap_mk (fun S => (f S).hom.toLinearMap) (fun S => (g S).hom.toLinearMap) h v w

/-- The convolution of two families. -/
abbrev conv (V W : Family P k G) : Family P k G :=
  fun R => Rep.of (convρ V W R)

variable (P k G) in
/-- The convolution of families, as a functor of both. -/
def tensor : Family P k G × Family P k G ⥤ Family P k G where
  obj X := conv X.1 X.2
  map f R := tensorMap f.1 f.2 R
  map_id X := funext fun R => hom_ext fun S T h v w =>
    tensorMap_mk (𝟙 X.1) (𝟙 X.2) h v w
  map_comp {X Y Z} f g := funext fun R => hom_ext fun S T h v w => by
    refine (tensorMap_mk (f.1 ≫ g.1) (f.2 ≫ g.2) h v w).trans ?_
    refine Eq.trans ?_ (congrArg (tensorMap g.1 g.2 R).hom.toLinearMap
      (tensorMap_mk f.1 f.2 h v w).symm)
    exact (tensorMap_mk g.1 g.2 h _ _).symm

/-! ### Associativity -/

/-- Two nested unions, bracketed to the right. -/
theorem union_left {S S' T Q R : Pt P} (h' : union S S' = Q) (h : union Q T = R) :
    union S (union S' T) = R := by
  rw [← union_assoc, h', h]

/-- Two nested unions, bracketed to the left. -/
theorem union_right {S S' T Q R : Pt P} (h' : union S' T = Q) (h : union S Q = R) :
    union (union S S') T = R := by
  rw [union_assoc, h', h]

/-- The map `(V ⋆ W) ⋆ U → V ⋆ (W ⋆ U)` at a point. -/
def assocMap (V W U : Family P k G) (R : Pt P) :
    Conv (conv V W) U R →ₗ[k] Conv V (conv W U) R :=
  lift (V := conv V W) fun Q T h => lift fun S S' h' =>
    LinearMap.mk₂ k (fun v w => (mk (V := V) (W := conv W U) (union_left h' h) v).comp
      (mk (V := W) (W := U) rfl w))
      (fun v v' w => by rw [map_add, LinearMap.add_comp])
      (fun a v w => by rw [map_smul, LinearMap.smul_comp])
      (fun v w w' => by rw [map_add, LinearMap.comp_add])
      (fun a v w => by rw [map_smul, LinearMap.comp_smul])

/-- The value of `assocMap` on an element `(v ⊗ w) ⊗ u`. -/
theorem assocMap_mk {S S' T Q R : Pt P} (h' : union S S' = Q) (h : union Q T = R) (v : V S)
    (w : W S') (u : U T) : assocMap V W U R (mk (V := conv V W) h (mk h' v w) u) =
      mk (W := conv W U) (union_left h' h) v (mk rfl w u) := by
  rw [assocMap, lift_mk, lift_mk]
  rfl

/-- The map `V ⋆ (W ⋆ U) → (V ⋆ W) ⋆ U` at a point. -/
def assocInv (V W U : Family P k G) (R : Pt P) :
    Conv V (conv W U) R →ₗ[k] Conv (conv V W) U R :=
  lift (W := conv W U) fun S Q h => LinearMap.flip <| lift fun S' T h' =>
    LinearMap.mk₂ k (fun w u => ((mk (V := conv V W) (W := U) (union_right h' h)).flip u).comp
      ((mk (V := V) (W := W) rfl).flip w))
      (fun v v' w => by rw [map_add, LinearMap.comp_add])
      (fun a v w => by rw [map_smul, LinearMap.comp_smul])
      (fun v w w' => by rw [map_add, LinearMap.add_comp])
      (fun a v w => by rw [map_smul, LinearMap.smul_comp])

/-- The value of `assocInv` on an element `v ⊗ (w ⊗ u)`. -/
theorem assocInv_mk {S S' T Q R : Pt P} (h' : union S' T = Q) (h : union S Q = R) (v : V S)
    (w : W S') (u : U T) : assocInv V W U R (mk (W := conv W U) h v (mk h' w u)) =
      mk (V := conv V W) (union_right h' h) (mk rfl v w) u := by
  rw [assocInv, lift_mk, LinearMap.flip_apply, lift_mk]
  rfl

/-- Linear maps out of a threefold convolution are determined by their values on the elements
`(v ⊗ w) ⊗ u`. -/
theorem linearMap_ext₃ {M : Type*} [AddCommGroup M] [Module k M]
    {f g : Conv (conv V W) U R →ₗ[k] M}
    (hfg : ∀ S S' Q T (h' : union S S' = Q) (h : union Q T = R) (v : V S) (w : W S') (u : U T),
      f (mk (V := conv V W) h (mk h' v w) u) = g (mk (V := conv V W) h (mk h' v w) u)) : f = g :=
  linearMap_ext fun Q T h x u => by
    refine conv_induction (p := fun x => f (mk (V := conv V W) h x u) =
      g (mk (V := conv V W) h x u)) x ?_ (fun x y hx hy => ?_)
      fun S S' h' v w => hfg S S' Q T h' h v w u
    · rw [map_zero, LinearMap.zero_apply, map_zero, map_zero]
    · rw [map_add, LinearMap.add_apply, map_add, map_add, hx, hy]

/-- Linear maps out of a threefold convolution are determined by their values on the elements
`v ⊗ (w ⊗ u)`. -/
theorem linearMap_ext₃' {M : Type*} [AddCommGroup M] [Module k M]
    {f g : Conv V (conv W U) R →ₗ[k] M}
    (hfg : ∀ S Q S' T (h' : union S' T = Q) (h : union S Q = R) (v : V S) (w : W S') (u : U T),
      f (mk (W := conv W U) h v (mk h' w u)) = g (mk (W := conv W U) h v (mk h' w u))) : f = g :=
  linearMap_ext fun S Q h v x => by
    refine conv_induction (p := fun x => f (mk (W := conv W U) h v x) =
      g (mk (W := conv W U) h v x)) x ?_ (fun x y hx hy => ?_)
      fun S' T h' w u => hfg S Q S' T h' h v w u
    · rw [map_zero, map_zero, map_zero]
    · rw [map_add, map_add, map_add, hx, hy]

/-- The action on an element `(v ⊗ w) ⊗ u` is the action on the three members. -/
theorem convρ_mk_mk_left {S S' Q T : Pt P} (h' : union S S' = Q) (h : union Q T = R)
    (g : R.1 → G) (v : V S) (w : W S') (u : U T) :
    convρ (conv V W) U R g (mk (V := conv V W) h (mk h' v w) u) =
      mk (V := conv V W) h
        (mk h' ((V S).ρ (restrict G ((left_subset h').trans (left_subset h)) g) v)
          ((W S').ρ (restrict G ((right_subset h').trans (left_subset h)) g) w))
        ((U T).ρ (restrict G (right_subset h) g) u) := by
  have e : (conv V W Q).ρ (restrict G (left_subset h) g) (mk h' v w) = _ :=
    convρ_mk h' (restrict G (left_subset h) g) v w
  rw [convρ_mk, e]
  rfl

/-- The action on an element `v ⊗ (w ⊗ u)` is the action on the three members. -/
theorem convρ_mk_mk_right {S S' Q T : Pt P} (h' : union S' T = Q) (h : union S Q = R)
    (g : R.1 → G) (v : V S) (w : W S') (u : U T) :
    convρ V (conv W U) R g (mk (W := conv W U) h v (mk h' w u)) =
      mk (W := conv W U) h ((V S).ρ (restrict G (left_subset h) g) v)
        (mk h' ((W S').ρ (restrict G ((left_subset h').trans (right_subset h)) g) w)
          ((U T).ρ (restrict G ((right_subset h').trans (right_subset h)) g) u)) := by
  have e : (conv W U Q).ρ (restrict G (right_subset h) g) (mk h' w u) = _ :=
    convρ_mk h' (restrict G (right_subset h) g) w u
  rw [convρ_mk, e]
  rfl

/-- The isomorphism `(V ⋆ W) ⋆ U ≅ V ⋆ (W ⋆ U)` at a point. -/
def assocIso (V W U : Family P k G) (R : Pt P) :
    Rep.of (convρ (conv V W) U R) ≅ Rep.of (convρ V (conv W U) R) where
  hom := Rep.ofHom ⟨assocMap V W U R, fun g => linearMap_ext₃ fun S S' Q T h' h v w u => by
    rw [LinearMap.comp_apply, convρ_mk_mk_left, assocMap_mk, LinearMap.comp_apply, assocMap_mk,
      convρ_mk_mk_right]⟩
  inv := Rep.ofHom ⟨assocInv V W U R, fun g => linearMap_ext₃' fun S Q S' T h' h v w u => by
    rw [LinearMap.comp_apply, convρ_mk_mk_right, assocInv_mk, LinearMap.comp_apply, assocInv_mk,
      convρ_mk_mk_left]⟩
  hom_inv_id := Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    linearMap_ext₃ fun S S' Q T h' h v w u => by
      subst h'
      exact (congrArg (assocInv V W U R) (assocMap_mk rfl h v w u)).trans (assocInv_mk rfl _ v w u)
  inv_hom_id := Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    linearMap_ext₃' fun S Q S' T h' h v w u => by
      subst h'
      exact (congrArg (assocMap V W U R) (assocInv_mk rfl h v w u)).trans (assocMap_mk rfl _ v w u)

/-- The isomorphism of families `(V ⋆ W) ⋆ U ≅ V ⋆ (W ⋆ U)`. -/
def associator (V W U : Family P k G) : conv (conv V W) U ≅ conv V (conv W U) where
  hom R := (assocIso V W U R).hom
  inv R := (assocIso V W U R).inv
  hom_inv_id := funext fun R => (assocIso V W U R).hom_inv_id
  inv_hom_id := funext fun R => (assocIso V W U R).inv_hom_id

/-- The value of the associativity isomorphism on an element `(v ⊗ w) ⊗ u`. -/
theorem associator_mk {S S' Q T : Pt P} (h' : union S S' = Q) (h : union Q T = R) (v : V S)
    (w : W S') (u : U T) :
    ((associator V W U).hom R).hom.toLinearMap (mk (V := conv V W) h (mk h' v w) u) =
      mk (W := conv W U) (union_left h' h) v (mk rfl w u) :=
  assocMap_mk h' h v w u

/-- The morphism of convolutions of families given by morphisms of the two families. -/
abbrev convHom (f : V ⟶ V') (g : W ⟶ W') : conv V W ⟶ conv V' W' :=
  fun R => tensorMap f g R

/-- The value of a morphism of threefold convolutions on an element `(v ⊗ w) ⊗ u`. -/
theorem convHom_mk_mk_left (f : V ⟶ V') (g : W ⟶ W') (h : U ⟶ U') {S S' Q T : Pt P}
    (e' : union S S' = Q) (e : union Q T = R) (v : V S) (w : W S') (u : U T) :
    (convHom (convHom f g) h R).hom.toLinearMap (mk (V := conv V W) e (mk e' v w) u) =
      mk (V := conv V' W') e (mk e' ((f S).hom.toLinearMap v) ((g S').hom.toLinearMap w))
        ((h T).hom.toLinearMap u) := by
  have i : (convHom f g Q).hom.toLinearMap (mk e' v w) = _ := tensorMap_mk f g e' v w
  rw [convHom, tensorMap_mk, i]

/-- The value of a morphism of threefold convolutions on an element `v ⊗ (w ⊗ u)`. -/
theorem convHom_mk_mk_right (f : V ⟶ V') (g : W ⟶ W') (h : U ⟶ U') {S S' Q T : Pt P}
    (e' : union S' T = Q) (e : union S Q = R) (v : V S) (w : W S') (u : U T) :
    (convHom f (convHom g h) R).hom.toLinearMap (mk (W := conv W U) e v (mk e' w u)) =
      mk (W := conv W' U') e ((f S).hom.toLinearMap v)
        (mk e' ((g S').hom.toLinearMap w) ((h T).hom.toLinearMap u)) := by
  have i : (convHom g h Q).hom.toLinearMap (mk e' w u) = _ := tensorMap_mk g h e' w u
  rw [convHom, tensorMap_mk, i]

/-- The associativity isomorphism is natural in the three families. -/
theorem associator_naturality (f : V ⟶ V') (g : W ⟶ W') (h : U ⟶ U') :
    convHom (convHom f g) h ≫ (associator V' W' U').hom =
      (associator V W U).hom ≫ convHom f (convHom g h) :=
  funext fun R => Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    linearMap_ext₃ fun S S' Q T e' e v w u => by
      refine (congrArg ((associator V' W' U').hom R).hom.toLinearMap
        (convHom_mk_mk_left f g h e' e v w u)).trans ((associator_mk e' e _ _ _).trans ?_)
      exact ((congrArg (convHom f (convHom g h) R).hom.toLinearMap
        (associator_mk e' e v w u)).trans (convHom_mk_mk_right f g h rfl _ v w u)).symm

/-- Linear maps out of a fourfold convolution are determined by their values on the elements
`((a ⊗ v) ⊗ w) ⊗ u`. -/
theorem linearMap_ext₄ {X : Family P k G} {M : Type*} [AddCommGroup M] [Module k M]
    {f g : Conv (conv (conv X V) W) U R →ₗ[k] M}
    (hfg : ∀ S₁ S₂ S S' Q T (e'' : union S₁ S₂ = S) (e' : union S S' = Q) (e : union Q T = R)
      (a : X S₁) (v : V S₂) (w : W S') (u : U T),
      f (mk (V := conv (conv X V) W) e (mk (V := conv X V) e' (mk e'' a v) w) u) =
        g (mk (V := conv (conv X V) W) e (mk (V := conv X V) e' (mk e'' a v) w) u)) : f = g :=
  linearMap_ext₃ fun S S' Q T e' e x w u => by
    refine conv_induction
      (p := fun x => f (mk (V := conv (conv X V) W) e (mk (V := conv X V) e' x w) u) =
        g (mk (V := conv (conv X V) W) e (mk (V := conv X V) e' x w) u)) x ?_
      (fun x y hx hy => ?_) fun S₁ S₂ e'' a v => hfg S₁ S₂ S S' Q T e'' e' e a v w u
    · rw [map_zero, LinearMap.zero_apply, map_zero, LinearMap.zero_apply, map_zero, map_zero]
    · rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, map_add, map_add, hx, hy]

/-- The inner product of `v ⊗ (w ⊗ u)` may be formed at the union itself. -/
theorem mk_mk_eq {S S' Q T : Pt P} (e' : union S' T = Q) (e : union S Q = R) (v : V S) (w : W S')
    (u : U T) : mk (W := conv W U) e v (mk e' w u) =
      mk (W := conv W U) ((congrArg (union S) e').trans e) v (mk rfl w u) := by
  subst e'
  rfl

/-- The pentagon of the associativity isomorphisms. -/
theorem pentagon (X V W U : Family P k G) :
    convHom (associator X V W).hom (𝟙 U) ≫ (associator X (conv V W) U).hom ≫
        convHom (𝟙 X) (associator V W U).hom =
      (associator (conv X V) W U).hom ≫ (associator X V (conv W U)).hom :=
  funext fun R => Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    linearMap_ext₄ fun S₁ S₂ S S' Q T e'' e' e a v w u => by
      have h₁ : (convHom (associator X V W).hom (𝟙 U) R).hom.toLinearMap
          (mk (V := conv (conv X V) W) e (mk (V := conv X V) e' (mk e'' a v) w) u) =
          mk (V := conv X (conv V W)) e (mk (W := conv V W) (union_left e'' e') a (mk rfl v w))
            u := by
        rw [convHom, tensorMap_mk, associator_mk]
        rfl
      have h₂ := associator_mk (V := X) (W := conv V W) (U := U) (union_left e'' e') e a
        (mk rfl v w) u
      have h₃ : (convHom (𝟙 X) (associator V W U).hom R).hom.toLinearMap
          (mk (W := conv (conv V W) U) (union_left (union_left e'' e') e) a
            (mk (V := conv V W) rfl (mk rfl v w) u)) =
          mk (W := conv V (conv W U)) (union_left (union_left e'' e') e) a
            (mk (W := conv W U) (union_left rfl rfl) v (mk rfl w u)) := by
        rw [convHom, tensorMap_mk, associator_mk]
        rfl
      have h₄ := associator_mk (V := conv X V) (W := W) (U := U) e' e (mk e'' a v) w u
      have h₅ := associator_mk (V := X) (W := V) (U := conv W U) e'' (union_left e' e) a v
        (mk rfl w u)
      refine (congrArg (fun z => (convHom (𝟙 X) (associator V W U).hom R).hom.toLinearMap
        (((associator X (conv V W) U).hom R).hom.toLinearMap z)) h₁).trans ?_
      refine (congrArg (convHom (𝟙 X) (associator V W U).hom R).hom.toLinearMap h₂).trans ?_
      refine h₃.trans ((mk_mk_eq _ _ _ _ _).trans ?_)
      exact (congrArg ((associator X V (conv W U)).hom R).hom.toLinearMap h₄ |>.trans h₅).symm

/-- The families of representations over the Ran space, with convolution, are a semigroup
category. -/
instance : SemigroupCategory (Family P k G) where
  tensor := tensor P k G
  associator := associator
  associator_naturality := associator_naturality
  pentagon X V W U := pentagon X V W U

end

end ComplementaryLemmas.RanConvolution
