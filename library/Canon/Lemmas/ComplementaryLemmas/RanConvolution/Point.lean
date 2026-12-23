import Canon.CategoryTheory.Monoidal.TensorCategory.Semigroup.Functor
import Canon.Lemmas.ComplementaryLemmas.RanConvolution.Basic

/-!
# Representations at one point of the Ran space

A representation of `G`, placed at the point `{x}` of the Ran space of a discrete set `P`, is a
family of representations over the Ran space.

## Main results

* `ComplementaryLemmas.RanConvolution.placeAdj`: placing at `{x}` is left adjoint to the value at `{x}`.
* Placing at `{x}` is a semigroup functor: it carries tensor products to convolutions.
* `ComplementaryLemmas.RanConvolution.not_exists_unit`: convolution has no unit object as soon as `P` has
  two points.
-/

universe u

open CategoryTheory TensorProduct

namespace ComplementaryLemmas.RanConvolution

noncomputable section

variable {k G P : Type u} [CommRing k] [Monoid G]

/-- The point `{x}` of the Ran space. -/
def pt (x : P) : Pt P :=
  ⟨{x}, Finset.singleton_nonempty x⟩

/-- The point `x` lies in `{x}`. -/
theorem mem_of_eq {x : P} {S : Pt P} (h : S = pt x) : x ∈ S.1 :=
  h ▸ Finset.mem_singleton_self x

/-- A point of the Ran space contained in `{x}` is `{x}`. -/
theorem eq_pt_of_subset {x : P} {S : Pt P} (h : S.1 ⊆ {x}) : S = pt x :=
  Subtype.ext ((Finset.Nonempty.subset_singleton_iff S.2).1 h)

/-! ### The value at a point -/

variable (k G) in
/-- The value of a family at `{x}`, as a representation of `G`. -/
def value (x : P) : Family P k G ⥤ Rep.{u} k G where
  obj V := Rep.res (Pi.constMonoidHom _ G) (V (pt x))
  map f := (Rep.resFunctor (Pi.constMonoidHom _ G)).map (f (pt x))
  map_id V := (Rep.resFunctor (Pi.constMonoidHom _ G)).map_id (V (pt x))
  map_comp f g := (Rep.resFunctor (Pi.constMonoidHom _ G)).map_comp (f (pt x)) (g (pt x))

/-! ### A representation placed at a point -/

/-- The module at `S` of a representation placed at `{x}`: the representation itself if `S = {x}`,
and zero otherwise. -/
abbrev PlaceModule (x : P) (V : Rep.{u} k G) (S : Pt P) : Type u :=
  PLift (S = pt x) → V

/-- The action on `PlaceModule`. -/
def placeρ (x : P) (V : Rep.{u} k G) (S : Pt P) :
    Representation k (S.1 → G) (PlaceModule x V S) where
  toFun g := LinearMap.pi fun i => V.ρ (g ⟨x, mem_of_eq i.down⟩) ∘ₗ LinearMap.proj i
  map_one' := LinearMap.ext fun f => funext fun i => by simp
  map_mul' g g' := LinearMap.ext fun f => funext fun i => by simp

variable (k G) in
/-- A representation of `G`, placed at `{x}`. -/
def place (x : P) : Rep.{u} k G ⥤ Family P k G where
  obj V := fun _ => Rep.of (placeρ x V _)
  map f _ := Rep.ofHom ⟨LinearMap.pi fun i => f.hom.toLinearMap ∘ₗ LinearMap.proj i, fun _ =>
    LinearMap.ext fun _ => funext fun _ => Rep.hom_comm_apply f _ _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Away from `{x}` a representation placed at `{x}` is zero. -/
theorem subsingleton_place {x : P} (V : Rep.{u} k G) {S : Pt P} (h : S ≠ pt x) :
    Subsingleton ((place k G x).obj V S) :=
  ⟨fun _ _ => funext fun i => absurd i.down h⟩

/-- The element of a representation placed at `{x}` with the value `v`. -/
def single (x : P) (V : Rep.{u} k G) (S : Pt P) : V →ₗ[k] (place k G x).obj V S :=
  LinearMap.pi fun _ => LinearMap.id

/-- The action on the element with the value `v` is the action of the value at `x` on `v`. -/
theorem ρ_single {x : P} (V : Rep.{u} k G) {S : Pt P} (h : S = pt x) (g : S.1 → G) (v : V) :
    ((place k G x).obj V S).ρ g (single x V S v) =
      single x V S (V.ρ (g ⟨x, mem_of_eq h⟩) v) :=
  rfl

/-- Linear maps out of a representation placed at `{x}` are determined by their values at
`{x}`. -/
theorem place_linearMap_ext {x : P} {V : Rep.{u} k G} {S : Pt P} {M : Type*} [AddCommGroup M]
    [Module k M] {f g : (place k G x).obj V S →ₗ[k] M}
    (h : S = pt x → ∀ v : V, f (single x V S v) = g (single x V S v)) : f = g := by
  refine LinearMap.ext fun t => ?_
  by_cases e : S = pt x
  · have : t = single x V S (t ⟨e⟩) := funext fun i => rfl
    rw [this, h e]
  · have := subsingleton_place V e
    rw [Subsingleton.elim t 0, map_zero, map_zero]

open Classical in
/-- The linear map out of a representation placed at `{x}` given by its value at `{x}`. -/
def extend {x : P} {V : Rep.{u} k G} {W : Family P k G} (f : V →ₗ[k] W (pt x)) (S : Pt P) :
    (place k G x).obj V S →ₗ[k] W S :=
  if h : S = pt x then by subst h; exact f ∘ₗ LinearMap.proj ⟨rfl⟩ else 0

theorem extend_single {x : P} {V : Rep.{u} k G} {W : Family P k G} (f : V →ₗ[k] W (pt x))
    (v : V) : extend f (pt x) (single x V (pt x) v) = f v := by
  rw [extend, dif_pos rfl]
  rfl

/-- A function on `{x}` is constant. -/
theorem const_eq {x : P} (g : (pt x).1 → G) :
    Pi.constMonoidHom (pt x).1 G (g ⟨x, mem_of_eq rfl⟩) = g :=
  funext fun y => congrArg g (Subtype.ext (Finset.mem_singleton.1 y.2).symm)

/-- A morphism of representations of `G` into the value of a family at `{x}` is the same as a
morphism of families out of the representation placed at `{x}`. -/
def placeHomEquiv (x : P) (V : Rep.{u} k G) (W : Family P k G) :
    ((place k G x).obj V ⟶ W) ≃ (V ⟶ (value k G x).obj W) where
  toFun f := Rep.ofHom ⟨(f (pt x)).hom.toLinearMap ∘ₗ single x V (pt x), fun g =>
    LinearMap.ext fun v => Rep.hom_comm_apply (f (pt x)) (fun _ => g) (single x V (pt x) v)⟩
  invFun f S := Rep.ofHom ⟨extend f.hom.toLinearMap S, fun g => place_linearMap_ext fun h v => by
    subst h
    have e : (W (pt x)).ρ (Pi.constMonoidHom (pt x).1 G (g ⟨x, mem_of_eq rfl⟩))
        (f.hom.toLinearMap v) = (W (pt x)).ρ g (f.hom.toLinearMap v) := by rw [const_eq]
    refine (extend_single f.hom.toLinearMap _).trans ((Rep.hom_comm_apply f _ v).trans
      (e.trans ?_))
    exact congrArg ((W (pt x)).ρ g) (extend_single f.hom.toLinearMap v).symm⟩
  left_inv f := funext fun S => Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    place_linearMap_ext fun h v => by
      subst h
      exact extend_single ((f (pt x)).hom.toLinearMap ∘ₗ single x V (pt x)) v
  right_inv f := Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun v =>
    extend_single f.hom.toLinearMap v

variable (k G) in
/-- Placing at `{x}` is left adjoint to the value at `{x}`. -/
def placeAdj (x : P) : place k G x ⊣ value k G x :=
  Adjunction.mkOfHomEquiv
    { homEquiv := placeHomEquiv x
      homEquiv_naturality_left_symm := fun {V V' W} f g => funext fun S => Rep.hom_ext <|
        Representation.IntertwiningMap.ext <| place_linearMap_ext fun h v => by
          subst h
          exact (extend_single (f ≫ g).hom.toLinearMap v).trans
            (extend_single g.hom.toLinearMap (f.hom v)).symm
      homEquiv_naturality_right := fun f g => rfl }

/-- Linear maps out of a tensor product placed at `{x}` are determined by their values at `{x}` on
the elements `v ⊗ w`. -/
theorem place_tensor_ext {x : P} {V W : Rep.{u} k G} {R : Pt P} {M : Type*} [AddCommGroup M]
    [Module k M] {f g : (place k G x).obj (Rep.of (V.ρ.tprod W.ρ)) R →ₗ[k] M}
    (h : R = pt x → ∀ (v : V) (w : W), f (single x (Rep.of (V.ρ.tprod W.ρ)) R (v ⊗ₜ w)) =
      g (single x (Rep.of (V.ρ.tprod W.ρ)) R (v ⊗ₜ w))) : f = g :=
  place_linearMap_ext fun e t => LinearMap.congr_fun (f := f ∘ₗ single x _ R)
    (g := g ∘ₗ single x _ R) (TensorProduct.ext' fun v w => h e v w) t

/-- If a family is zero at a point, so is every isomorphic family. -/
theorem subsingleton_of_iso {V W : Family P k G} (e : V ≅ W) (R : Pt P) [Subsingleton (W R)] :
    Subsingleton (V R) := by
  refine ⟨fun a b => ?_⟩
  have h (a : V R) : (e.inv R).hom.toLinearMap ((e.hom R).hom.toLinearMap a) = a :=
    LinearMap.congr_fun (congrArg (fun f => f.hom.toLinearMap) (congr_fun e.hom_inv_id R)) a
  rw [← h a, ← h b, Subsingleton.elim ((e.hom R).hom.toLinearMap a)]

/-! ### Products of representations placed at a point -/

variable [DecidableEq P]

/-- The union of a point of the Ran space with itself. -/
theorem union_self (S : Pt P) : union S S = S :=
  Subtype.ext (Finset.union_self S.1)

/-- If a union is `{x}`, so is its first member. -/
theorem left_eq_pt {x : P} {S T R : Pt P} (h : union S T = R) (e : R = pt x) : S = pt x :=
  eq_pt_of_subset ((left_subset h).trans (congrArg Subtype.val e).subset)

/-- If a union is `{x}`, so is its second member. -/
theorem right_eq_pt {x : P} {S T R : Pt P} (h : union S T = R) (e : R = pt x) : T = pt x :=
  eq_pt_of_subset ((right_subset h).trans (congrArg Subtype.val e).subset)

/-- Linear maps out of the convolution of two representations placed at `{x}` are determined by
their values at `{x}`. -/
theorem place_conv_ext {x : P} {V W : Rep.{u} k G} {R : Pt P} {M : Type*} [AddCommGroup M]
    [Module k M] {f g : Conv ((place k G x).obj V) ((place k G x).obj W) R →ₗ[k] M}
    (h : R = pt x → ∀ (v : V) (w : W), f (mk (union_self R) (single x V R v) (single x W R w)) =
      g (mk (union_self R) (single x V R v) (single x W R w))) : f = g := by
  refine linearMap_ext fun S T e a b => ?_
  by_cases eS : S = pt x
  · by_cases eT : T = pt x
    · obtain rfl : S = T := eS.trans eT.symm
      obtain rfl : S = R := (union_self S).symm.trans e
      exact h eS (a ⟨eS⟩) (b ⟨eS⟩)
    · have := subsingleton_place W eT
      rw [Subsingleton.elim b 0, map_zero, map_zero, map_zero]
  · have := subsingleton_place V eS
    rw [Subsingleton.elim a 0, map_zero, LinearMap.zero_apply, map_zero, map_zero]

/-- The map from the convolution of two representations placed at `{x}` to their tensor product
placed at `{x}`. -/
def placeTensorMap (x : P) (V W : Rep.{u} k G) (R : Pt P) :
    Conv ((place k G x).obj V) ((place k G x).obj W) R →ₗ[k]
      (place k G x).obj (Rep.of (V.ρ.tprod W.ρ)) R :=
  lift fun _ _ h => LinearMap.mk₂ k
    (fun a b => fun i : PLift (R = pt x) =>
      (a ⟨left_eq_pt h i.down⟩ ⊗ₜ[k] b ⟨right_eq_pt h i.down⟩ : V ⊗[k] W))
    (fun _ _ _ => funext fun _ => add_tmul _ _ _) (fun _ _ _ => funext fun _ => smul_tmul' _ _ _)
    (fun _ _ _ => funext fun _ => tmul_add _ _ _) (fun _ _ _ => funext fun _ => tmul_smul _ _ _)

/-- The value of `placeTensorMap` on an element `v ⊗ w`. -/
theorem placeTensorMap_mk (x : P) (V W : Rep.{u} k G) {S T R : Pt P} (h : union S T = R) (v : V)
    (w : W) : placeTensorMap x V W R (mk h (single x V S v) (single x W T w)) =
      single x (Rep.of (V.ρ.tprod W.ρ)) R (v ⊗ₜ w) := by
  rw [placeTensorMap, lift_mk]
  rfl

open Classical in
/-- The map from the tensor product placed at `{x}` to the convolution. -/
def placeTensorInv (x : P) (V W : Rep.{u} k G) (R : Pt P) :
    (place k G x).obj (Rep.of (V.ρ.tprod W.ρ)) R →ₗ[k]
      Conv ((place k G x).obj V) ((place k G x).obj W) R :=
  if h : R = pt x then TensorProduct.lift ((mk (union_self R)).compl₁₂ (single x V R)
    (single x W R)) ∘ₗ LinearMap.proj ⟨h⟩ else 0

/-- The value of `placeTensorInv` on an element `v ⊗ w`. -/
theorem placeTensorInv_single {x : P} (V W : Rep.{u} k G) {R : Pt P} (h : R = pt x) (v : V)
    (w : W) : placeTensorInv x V W R (single x (Rep.of (V.ρ.tprod W.ρ)) R (v ⊗ₜ w)) =
      mk (union_self R) (single x V R v) (single x W R w) := by
  rw [placeTensorInv, dif_pos h]
  rfl

/-- `placeTensorMap` respects the actions. -/
theorem placeTensorMap_act {x : P} (V W : Rep.{u} k G) {R : Pt P} (e : R = pt x) (g : R.1 → G)
    (v : V) (w : W) : placeTensorMap x V W R (convρ ((place k G x).obj V) ((place k G x).obj W) R g
      (mk (union_self R) (single x V R v) (single x W R w))) =
        ((place k G x).obj (Rep.of (V.ρ.tprod W.ρ)) R).ρ g (placeTensorMap x V W R
          (mk (union_self R) (single x V R v) (single x W R w))) := by
  rw [convρ_mk, ρ_single V e, ρ_single W e, placeTensorMap_mk, placeTensorMap_mk, ρ_single _ e]
  rfl

/-- `placeTensorInv` respects the actions. -/
theorem placeTensorInv_act {x : P} (V W : Rep.{u} k G) {R : Pt P} (e : R = pt x) (g : R.1 → G)
    (v : V) (w : W) : placeTensorInv x V W R (((place k G x).obj (Rep.of (V.ρ.tprod W.ρ)) R).ρ g
      (single x (Rep.of (V.ρ.tprod W.ρ)) R (v ⊗ₜ w))) =
        convρ ((place k G x).obj V) ((place k G x).obj W) R g (placeTensorInv x V W R
          (single x (Rep.of (V.ρ.tprod W.ρ)) R (v ⊗ₜ w))) := by
  rw [placeTensorInv_single V W e, convρ_mk, ρ_single V e, ρ_single W e, ρ_single _ e]
  exact placeTensorInv_single V W e _ _

/-- The convolution of two representations placed at `{x}` is their tensor product placed at
`{x}`. -/
def placeTensorIso (x : P) (V W : Rep.{u} k G) :
    conv ((place k G x).obj V) ((place k G x).obj W) ≅
      (place k G x).obj (Rep.of (V.ρ.tprod W.ρ)) where
  hom R := Rep.ofHom ⟨placeTensorMap x V W R, fun g =>
    place_conv_ext fun e v w => placeTensorMap_act V W e g v w⟩
  inv R := Rep.ofHom ⟨placeTensorInv x V W R, fun g =>
    place_tensor_ext fun e v w => placeTensorInv_act V W e g v w⟩
  hom_inv_id := funext fun R => Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    place_conv_ext fun e v w => by
      exact (congrArg (placeTensorInv x V W R) (placeTensorMap_mk x V W _ v w)).trans
        (placeTensorInv_single V W e v w)
  inv_hom_id := funext fun R => Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    place_tensor_ext fun e v w => by
      exact (congrArg (placeTensorMap x V W R) (placeTensorInv_single V W e v w)).trans
        (placeTensorMap_mk x V W _ v w)

/-- Linear maps out of the threefold convolution of representations placed at `{x}` are determined
by their values at `{x}`. -/
theorem place_conv_ext₃ {x : P} {V W U : Rep.{u} k G} {R : Pt P} {M : Type*} [AddCommGroup M]
    [Module k M]
    {f g : Conv (conv ((place k G x).obj V) ((place k G x).obj W)) ((place k G x).obj U) R →ₗ[k] M}
    (h : R = pt x → ∀ (v : V) (w : W) (u : U),
      f (mk (V := conv _ _) (union_self R) (mk (union_self R) (single x V R v) (single x W R w))
        (single x U R u)) =
      g (mk (V := conv _ _) (union_self R) (mk (union_self R) (single x V R v) (single x W R w))
        (single x U R u))) : f = g := by
  refine linearMap_ext₃ fun S S' Q T e' e a b c => ?_
  by_cases eS : S = pt x
  · by_cases eS' : S' = pt x
    · by_cases eT : T = pt x
      · obtain rfl : S = S' := eS.trans eS'.symm
        obtain rfl : S = Q := (union_self S).symm.trans e'
        obtain rfl : S = T := eS.trans eT.symm
        obtain rfl : S = R := (union_self S).symm.trans e
        exact h eS (a ⟨eS⟩) (b ⟨eS⟩) (c ⟨eS⟩)
      · have := subsingleton_place U eT
        rw [Subsingleton.elim c 0, map_zero, map_zero, map_zero]
    · have := subsingleton_place W eS'
      rw [Subsingleton.elim b 0, map_zero, map_zero, LinearMap.zero_apply, map_zero, map_zero]
  · have := subsingleton_place V eS
    rw [Subsingleton.elim a 0, map_zero, LinearMap.zero_apply, map_zero, LinearMap.zero_apply,
      map_zero, map_zero]

/-- Placing at `{x}` carries tensor products to convolutions. -/
instance (x : P) : SemigroupFunctor (place k G x) where
  tensorIso := NatIso.ofComponents (fun X => placeTensorIso x X.1 X.2) fun {X Y} f =>
    funext fun R => Rep.hom_ext <| Representation.IntertwiningMap.ext <|
      place_conv_ext fun _ v w => by
        have h₁ := tensorMap_mk ((place k G x).map f.1) ((place k G x).map f.2) (union_self R)
          (single x X.1 R v) (single x X.2 R w)
        have h₂ := placeTensorMap_mk x Y.1 Y.2 (union_self R) (f.1.hom.toLinearMap v)
          (f.2.hom.toLinearMap w)
        have h₃ := placeTensorMap_mk x X.1 X.2 (union_self R) v w
        exact ((congrArg (placeTensorMap x Y.1 Y.2 R) h₁).trans h₂).trans (congrArg
          ((place k G x).map ((MonoidalCategory.tensor _).map f) R).hom.toLinearMap h₃).symm
  associativity V W U := funext fun R => Rep.hom_ext <| Representation.IntertwiningMap.ext <|
      place_conv_ext₃ fun _ v w u => by
        have h₁ : (convHom (placeTensorIso x V W).hom (𝟙 ((place k G x).obj U))
            R).hom.toLinearMap (mk (V := conv _ _) (union_self R)
              (mk (union_self R) (single x V R v) (single x W R w)) (single x U R u)) =
            mk (union_self R) (single x (Rep.of (V.ρ.tprod W.ρ)) R (v ⊗ₜ w)) (single x U R u) :=
          (tensorMap_mk _ _ _ _ _).trans (congrArg
            (fun t => mk (union_self R) t (single x U R u)) (placeTensorMap_mk x V W _ v w))
        have h₂ := placeTensorMap_mk x (Rep.of (V.ρ.tprod W.ρ)) U (union_self R) (v ⊗ₜ w) u
        have h₃ := associator_mk (union_self R) (union_self R) (single x V R v) (single x W R w)
          (single x U R u)
        have h₄ : (convHom (𝟙 ((place k G x).obj V)) (placeTensorIso x W U).hom
            R).hom.toLinearMap (mk (W := conv _ _) (union_left (union_self R) (union_self R))
              (single x V R v) (mk rfl (single x W R w) (single x U R u))) =
            mk (union_left (union_self R) (union_self R)) (single x V R v)
              (single x (Rep.of (W.ρ.tprod U.ρ)) (union R R) (w ⊗ₜ u)) :=
          (tensorMap_mk _ _ _ _ _).trans (congrArg
            (mk (union_left (union_self R) (union_self R)) (single x V R v))
            (placeTensorMap_mk x W U rfl w u))
        have h₅ := placeTensorMap_mk x V (Rep.of (W.ρ.tprod U.ρ))
          (union_left (union_self R) (union_self R)) v (w ⊗ₜ u)
        refine (congrArg (fun t => ((place k G x).map (MonoidalCategory.associator V W U).hom
          R).hom.toLinearMap (placeTensorMap x (Rep.of (V.ρ.tprod W.ρ)) U R t)) h₁).trans ?_
        refine (congrArg ((place k G x).map (MonoidalCategory.associator V W U).hom
          R).hom.toLinearMap h₂).trans ?_
        exact ((congrArg (fun t => placeTensorMap x V (Rep.of (W.ρ.tprod U.ρ)) R
          ((convHom (𝟙 ((place k G x).obj V)) (placeTensorIso x W U).hom R).hom.toLinearMap t))
            h₃).trans ((congrArg (placeTensorMap x V (Rep.of (W.ρ.tprod U.ρ)) R) h₄).trans h₅)).symm

/-! ### There is no unit -/

/-- An element `v ⊗ w` of the convolution is zero only if it is zero in the tensor product. -/
theorem tmul_eq_zero_of_mk_eq_zero {V W : Family P k G} {S T R : Pt P} (h : union S T = R) {v : V S}
    {w : W T} (hz : mk h v w = 0) : v ⊗ₜ[k] w = 0 :=
  DirectSum.of_injective (β := fun q : {q : Pt P × Pt P // union q.1 q.2 = R} =>
    V q.1.1 ⊗[k] W q.1.2) ⟨(S, T), h⟩ (hz.trans (map_zero _).symm)

/-- **Convolution has no unit** as soon as there are two points: no family `E` satisfies
`E ⋆ V ≅ V` for every family `V`. -/
theorem not_exists_unit [Nontrivial k] {x y : P} (hxy : x ≠ y) :
    ¬ ∃ E : Family P k G, ∀ V : Family P k G,
      Nonempty ((SemigroupCategory.tensor (C := Family P k G)).obj (E, V) ≅ V) := by
  rintro ⟨E, hE⟩
  let I : Rep.{u} k G := Rep.trivial k G k
  obtain ⟨φ⟩ := hE ((place k G x).obj I)
  obtain ⟨ψ⟩ := hE ((place k G y).obj I)
  -- the value of `E` at `{x}` is zero, since `E ⋆ V` is zero at `{x, y}` for `V` placed at `{y}`
  have hx (e : E (pt x)) : e = 0 := by
    have h₀ : union (pt x) (pt y) ≠ pt y := fun h =>
      hxy (Finset.mem_singleton.1 (left_subset h (Finset.mem_singleton_self x)))
    have := subsingleton_place I h₀
    have : Subsingleton (Conv E ((place k G y).obj I) (union (pt x) (pt y))) :=
      subsingleton_of_iso ψ _
    have h₁ := tmul_eq_zero_of_mk_eq_zero (V := E) (W := (place k G y).obj I) rfl (v := e)
      (w := single y I (pt y) (1 : k)) (Subsingleton.elim _ _)
    have h₂ := congrArg (TensorProduct.lift ((LinearMap.lsmul k (E (pt x))).flip.compl₂
      (LinearMap.proj ⟨rfl⟩ : PlaceModule y I (pt y) →ₗ[k] k))) h₁
    exact (one_smul k e).symm.trans (h₂.trans (map_zero _))
  -- so `E ⋆ V` is zero at `{x}` for `V` placed at `{x}`
  have : Subsingleton (Conv E ((place k G x).obj I) (pt x)) := by
    have h (z : Conv E ((place k G x).obj I) (pt x)) : z = 0 := by
      refine conv_induction (p := fun z => z = 0) z rfl (fun a b ha hb => ?_) fun S T h v w => ?_
      · rw [ha, hb, add_zero]
      · obtain rfl := left_eq_pt h rfl
        rw [hx v, map_zero, LinearMap.zero_apply]
    exact ⟨fun a b => (h a).trans (h b).symm⟩
  have h₁ : Subsingleton ((place k G x).obj I (pt x)) :=
    @subsingleton_of_iso _ _ _ _ _ _ _ φ.symm (pt x) this
  exact one_ne_zero (congr_fun (h₁.elim (single x I (pt x) (1 : k)) 0) ⟨rfl⟩)

end

end ComplementaryLemmas.RanConvolution
