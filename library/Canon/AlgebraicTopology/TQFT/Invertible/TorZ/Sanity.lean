/-
Tests for the symmetric monoidal category of torsors over the integers.
-/
import Canon.AlgebraicTopology.TQFT.Invertible.TorZ
import Mathlib.Algebra.Torsor.Basic
import Mathlib.Algebra.Group.Action.Sum
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.CategoryTheory.Equivalence
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Tests for the category of `ℤ`-torsors

* Objects: a set with an action of the integers is an object exactly when it is not empty and
  the action is transitive and free, and exactly when the action is that of a torsor in
  Mathlib's sense; for an object every map `n ↦ n +ᵥ x₀` is a bijection, so an object is an
  infinite set.  The integers under translation, the odd integers under `n +ᵥ x = x + 2 * n`
  and every fibre of an extension of a group by the integers are objects; the two-element set
  `ℤ / 2` under translation, two copies of `ℤ`, the empty set and a point are not.
* Morphisms: the morphisms are the equivariant maps, composed as maps; for points `x` of `X` and
  `y` of `Y` exactly one morphism carries `x` to `y`; every morphism is an isomorphism and any
  two objects are isomorphic; an endomorphism is the action of a unique integer, so the
  translation by `1` is not the identity; the map `m ↦ -m` of `ℤ` is not a morphism.
* Tensor product: the points of `X ⊗ Y` are the classes `[x, y]`, with `[n +ᵥ x, y] =
  [x, n +ᵥ y]`, and `[x, y] = [x', y']` exactly when an integer `n` has `n +ᵥ x = x'` and
  `n +ᵥ y' = y`; an integer acts on a class through either factor; the values of the tensor
  product of two morphisms, of the associativity and unit isomorphisms and of the symmetry on
  the classes; the symmetry of `X ⊗ X` is the identity.
-/

namespace TorZ

open CategoryTheory MonoidalCategory

/-! ### Objects -/

/-- The source's wording: a set with an action of the integers is a torsor exactly when it is
not empty and the action is transitive and free. -/
theorem torsors_iff_transitive_free (X : ActSet ℤ) :
    torsors ℤ X ↔ Nonempty X ∧ (∀ x y : X, ∃ n : ℤ, n +ᵥ x = y) ∧
      ∀ (n : ℤ) (x : X), n +ᵥ x = x → n = 0 := by
  refine ⟨fun h => ⟨h.1, fun x y => (h.2 x y).exists, fun n x hn => ?_⟩,
    fun h => ⟨h.1, fun x y => ?_⟩⟩
  · exact (h.2 x x).unique hn (zero_vadd ℤ x)
  · obtain ⟨n, hn⟩ := h.2.1 x y
    refine ⟨n, hn, fun m hm => ?_⟩
    have key : (m - n) +ᵥ y = y := by
      rw [sub_eq_add_neg, add_vadd]
      nth_rewrite 1 [← hn]
      rw [neg_vadd_vadd, hm]
    exact sub_eq_zero.mp (h.2.2 (m - n) y key)

/-- The link with Mathlib: a set with an action of the integers is a torsor exactly when the
action is that of a torsor in Mathlib's sense. -/
theorem torsors_iff_exists_addTorsor (X : ActSet ℤ) :
    torsors ℤ X ↔ ∃ T : AddTorsor ℤ X, T.toAddAction = ActSet.addAction X := by
  constructor
  · intro h
    choose d hd hd' using h.2
    replace hd : ∀ x y : X, d x y +ᵥ x = y := hd
    exact ⟨{ ActSet.addAction X with
      vsub := fun y x => d x y
      nonempty := h.1
      vsub_vadd' := fun y x => hd x y
      vadd_vsub' := fun n x => (hd' x (n +ᵥ x) n rfl).symm }, rfl⟩
  · rintro ⟨T, hT⟩
    obtain ⟨carrier, action⟩ := X
    change AddTorsor ℤ carrier at T
    change T.toAddAction = action at hT
    subst hT
    exact ⟨T.nonempty, fun (x y : carrier) => ⟨y -ᵥ x, vsub_vadd y x, fun n hn =>
      (congrArg (· -ᵥ x) hn).symm.trans (vadd_vsub n x) |>.symm⟩⟩

/-- In an object, the action of a non-zero integer fixes no point: the action is free. -/
theorem eq_zero_of_vadd_eq (X : TorZ.1) (n : ℤ) (x : X.obj) (h : n +ᵥ x = x) : n = 0 :=
  (X.property.2 x x).unique h (zero_vadd ℤ x)

/-- Once a point `x₀` of an object is chosen, the map `n ↦ n +ᵥ x₀` is a bijection from the
integers to the object. -/
theorem bijective_vadd (X : TorZ.1) (x₀ : X.obj) : Function.Bijective fun n : ℤ => n +ᵥ x₀ :=
  ⟨fun m n h => by
    have key : (m - n) +ᵥ x₀ = x₀ := by
      rw [sub_eq_add_neg, add_comm, add_vadd]
      exact (congrArg (-n +ᵥ ·) h).trans (neg_vadd_vadd n x₀)
    exact sub_eq_zero.mp (eq_zero_of_vadd_eq X (m - n) x₀ key),
  fun y => (X.property.2 x₀ y).exists⟩

/-- The underlying set of an object is infinite: the empty set, a point and the finite cyclic
groups carry no structure of a `ℤ`-torsor. -/
theorem infinite_carrier (X : TorZ.1) : Infinite X.obj.carrier := by
  obtain ⟨x₀⟩ := X.property.1
  exact Infinite.of_injective (fun n : ℤ => n +ᵥ x₀) (bijective_vadd X x₀).1

/-- The unit object is the set of the integers with the action by translation. -/
theorem tensorUnit_obj : (𝟙_ TorZ.1).obj = @ActSet.of ℤ _ ℤ (AddMonoid.toAddAction ℤ) :=
  rfl

/-- Value: in the unit object the integer `n` carries the point `m` to `n + m`. -/
theorem tensorUnit_vadd (n : ℤ) (m : (𝟙_ TorZ.1).obj) :
    unitObj.val (G := ℤ) (n +ᵥ m) = n + unitObj.val (G := ℤ) m :=
  rfl

/-- The action `n +ᵥ x = x + 2 * n` of the integers on the odd integers. -/
abbrev oddAction : AddAction ℤ {x : ℤ // Odd x} where
  vadd n x := ⟨x.1 + 2 * n, x.2.add_even (even_two_mul n)⟩
  zero_vadd x := Subtype.ext (by change x.1 + 2 * 0 = x.1; ring)
  add_vadd m n x := Subtype.ext (by change x.1 + 2 * (m + n) = x.1 + 2 * n + 2 * m; ring)

/-- An example: the odd integers, on which the integer `n` acts by `x ↦ x + 2 * n`, are an
object. -/
def oddIntegers : TorZ.1 :=
  ⟨@ActSet.of ℤ _ {x : ℤ // Odd x} oddAction, ⟨⟨1, odd_one⟩⟩, fun x y => by
    obtain ⟨k, hk⟩ := x.2
    obtain ⟨l, hl⟩ := y.2
    refine ⟨l - k, Subtype.ext ?_, fun n hn => ?_⟩
    · change x.1 + 2 * (l - k) = y.1
      rw [hk, hl]
      ring
    · have h : x.1 + 2 * n = y.1 := congrArg Subtype.val hn
      rw [hk, hl] at h
      omega⟩

/-- Value: in the object of the odd integers, `n` carries `x` to `x + 2 * n`. -/
theorem oddIntegers_vadd (n : ℤ) (x : oddIntegers.obj) : (n +ᵥ x).1 = x.1 + 2 * n :=
  rfl

/-- The action `n +ᵥ e = ι n + e` of the integers on the fibre over `b` of a homomorphism `p`
of additive groups, for a homomorphism `ι` from the integers into the kernel of `p`. -/
abbrev fibreAction {E B : Type} [AddGroup E] [AddGroup B] (p : E →+ B) (ι : ℤ →+ E)
    (hp : ∀ n : ℤ, p (ι n) = 0) (b : B) : AddAction ℤ {e : E // p e = b} where
  vadd n e := ⟨ι n + e.1, by rw [map_add, hp, zero_add, e.2]⟩
  zero_vadd e := Subtype.ext (by change ι 0 + e.1 = e.1; rw [map_zero, zero_add])
  add_vadd m n e := Subtype.ext (by
    change ι (m + n) + e.1 = ι m + (ι n + e.1)
    rw [map_add, add_assoc])

/-- An example of the source's kind, a fibre of an extension by the integers: for a homomorphism
`p : E →+ B` of additive groups and an injective homomorphism `ι : ℤ →+ E` whose range is the
kernel of `p`, the fibre of `p` over a point `b` of its range, on which the integer `n` acts by
`e ↦ ι n + e`, is an object. -/
def fibre {E B : Type} [AddGroup E] [AddGroup B] (p : E →+ B) (ι : ℤ →+ E)
    (hι : Function.Injective ι) (hp : ι.range = p.ker) (b : B) (hb : b ∈ p.range) : TorZ.1 :=
  ⟨@ActSet.of ℤ _ {e : E // p e = b} (fibreAction p ι
      (fun n => AddMonoidHom.mem_ker.mp (hp ▸ AddMonoidHom.mem_range.mpr ⟨n, rfl⟩)) b),
    (AddMonoidHom.mem_range.mp hb).elim fun e he => ⟨⟨e, he⟩⟩, fun e e' => by
    have hmem : e'.1 - e.1 ∈ ι.range := by
      rw [hp, AddMonoidHom.mem_ker, map_sub, e.2, e'.2, sub_self]
    obtain ⟨n, hn⟩ := AddMonoidHom.mem_range.mp hmem
    refine ⟨n, Subtype.ext ?_, fun m hm => hι ?_⟩
    · change ι n + e.1 = e'.1
      rw [hn, sub_add_cancel]
    · have h : ι m + e.1 = e'.1 := congrArg Subtype.val hm
      rw [hn, ← h, add_sub_cancel_right]⟩

/-- Value: in a fibre of an extension by the integers, `n` carries `e` to `ι n + e`. -/
theorem fibre_vadd {E B : Type} [AddGroup E] [AddGroup B] (p : E →+ B) (ι : ℤ →+ E)
    (hι : Function.Injective ι) (hp : ι.range = p.ker) (b : B) (hb : b ∈ p.range) (n : ℤ)
    (e : (fibre p ι hι hp b hb).obj) : (n +ᵥ e).1 = ι n + e.1 :=
  rfl

/-- A set that fails: the two-element set `ℤ / 2`, on which the integers act by translation, is
not a torsor: the action is transitive and not free. -/
theorem not_torsors_zmod_two :
    ¬ torsors ℤ
      (@ActSet.of ℤ _ (ZMod 2) (AddAction.compHom (ZMod 2) (Int.castAddHom (ZMod 2)))) := by
  intro h
  let _ : AddAction ℤ (ZMod 2) := AddAction.compHom (ZMod 2) (Int.castAddHom (ZMod 2))
  have h2 : (2 : ℤ) +ᵥ (0 : ZMod 2) = 0 := by
    change ((2 : ℤ) : ZMod 2) + 0 = 0
    decide
  exact absurd ((h.2 (0 : ZMod 2) (0 : ZMod 2)).unique h2 (zero_vadd ℤ (0 : ZMod 2)))
    (by decide)

/-- A set that fails: two copies of the integers, each under translation, are not a torsor: the
action is free and not transitive. -/
theorem not_torsors_sum : ¬ torsors ℤ (ActSet.of (ℤ ⊕ ℤ)) := by
  intro h
  obtain ⟨n, hn⟩ := (h.2 (Sum.inl 0 : ℤ ⊕ ℤ) (Sum.inr 0 : ℤ ⊕ ℤ)).exists
  exact Sum.inl_ne_inr hn

/-- The trivial action of the integers on a set. -/
abbrev trivialAction (α : Type) : AddAction ℤ α where
  vadd _ x := x
  zero_vadd _ := rfl
  add_vadd _ _ _ := rfl

/-- A set that fails: the empty set is not a torsor, though any two of its points are carried to
each other by exactly one integer. -/
theorem not_torsors_empty : ¬ torsors ℤ (@ActSet.of ℤ _ Empty (trivialAction Empty)) :=
  fun h => h.1.elim Empty.elim

/-- A set that fails: a point is not a torsor. -/
theorem not_torsors_unit : ¬ torsors ℤ (@ActSet.of ℤ _ Unit (trivialAction Unit)) := by
  intro h
  let _ : AddAction ℤ Unit := trivialAction Unit
  exact absurd ((h.2 () ()).unique (rfl : (1 : ℤ) +ᵥ () = ()) (zero_vadd ℤ ())) one_ne_zero

/-! ### Morphisms -/

/-- A morphism commutes with the action. -/
theorem hom_map_vadd {X Y : TorZ.1} (f : X ⟶ Y) (n : ℤ) (x : X.obj) :
    f.hom.toFun (n +ᵥ x) = n +ᵥ f.hom.toFun x :=
  f.hom.map_vadd' n x

/-- The morphisms are the equivariant maps: an equivariant map is the map of exactly one
morphism. -/
theorem existsUnique_hom_toFun_eq {X Y : TorZ.1} (φ : X.obj → Y.obj)
    (hφ : ∀ (n : ℤ) (x : X.obj), φ (n +ᵥ x) = n +ᵥ φ x) : ∃! f : X ⟶ Y, f.hom.toFun = φ :=
  ⟨ObjectProperty.homMk ⟨φ, hφ⟩, rfl, fun _ hf =>
    ObjectProperty.hom_ext _ (AddActionHom.ext fun x => congrFun hf x)⟩

/-- Morphisms are composed as maps. -/
theorem comp_hom_toFun {X Y Z : TorZ.1} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom.toFun = g.hom.toFun ∘ f.hom.toFun :=
  rfl

/-- The identity morphism is the identity map. -/
theorem id_hom_toFun (X : TorZ.1) : (𝟙 X : X ⟶ X).hom.toFun = id :=
  rfl

/-- For a point `x` of `X` and a point `y` of `Y`, exactly one morphism carries `x` to `y`. -/
theorem existsUnique_hom_apply_eq (X Y : TorZ.1) (x : X.obj) (y : Y.obj) :
    ∃! f : X ⟶ Y, f.hom.toFun x = y := by
  choose d hd hd' using X.property.2 x
  replace hd : ∀ x' : X.obj, d x' +ᵥ x = x' := hd
  have key : ∀ (n : ℤ) (x' : X.obj), d (n +ᵥ x') = n + d x' := fun n x' =>
    (hd' (n +ᵥ x') (n + d x') ((add_vadd n _ x).trans (congrArg (n +ᵥ ·) (hd x')))).symm
  refine ⟨ObjectProperty.homMk ⟨fun x' => d x' +ᵥ y, fun n x' =>
    (congrArg (· +ᵥ y) (key n x')).trans (add_vadd n (d x') y)⟩, ?_, fun f hf => ?_⟩
  · change d x +ᵥ y = y
    rw [← hd' x 0 (zero_vadd ℤ x), zero_vadd]
  · refine ObjectProperty.hom_ext _ (AddActionHom.ext fun x' => ?_)
    change f.hom.toFun x' = d x' +ᵥ y
    rw [← hf, ← hom_map_vadd, hd]

/-- Every morphism is an isomorphism: the category is a groupoid. -/
theorem isIso_hom {X Y : TorZ.1} (f : X ⟶ Y) : IsIso f := by
  obtain ⟨x₀⟩ := X.property.1
  obtain ⟨g, hg, -⟩ := existsUnique_hom_apply_eq Y X (f.hom.toFun x₀) x₀
  exact ⟨g, (existsUnique_hom_apply_eq X X x₀ x₀).unique hg rfl,
    (existsUnique_hom_apply_eq Y Y (f.hom.toFun x₀) (f.hom.toFun x₀)).unique
      (congrArg f.hom.toFun hg) rfl⟩

/-- Any two objects are isomorphic. -/
theorem nonempty_iso (X Y : TorZ.1) : Nonempty (X ≅ Y) := by
  obtain ⟨x₀⟩ := X.property.1
  obtain ⟨y₀⟩ := Y.property.1
  obtain ⟨f, -, -⟩ := existsUnique_hom_apply_eq X Y x₀ y₀
  have := isIso_hom f
  exact ⟨asIso f⟩

/-- An endomorphism of an object is the action of exactly one integer. -/
theorem existsUnique_endo_eq_vadd (X : TorZ.1) (f : X ⟶ X) :
    ∃! k : ℤ, ∀ x : X.obj, f.hom.toFun x = k +ᵥ x := by
  obtain ⟨x₀⟩ := X.property.1
  obtain ⟨k, hk, hk'⟩ := X.property.2 x₀ (f.hom.toFun x₀)
  replace hk : k +ᵥ x₀ = f.hom.toFun x₀ := hk
  refine ⟨k, fun x => ?_, fun l hl => hk' l (hl x₀).symm⟩
  obtain ⟨n, rfl⟩ := (X.property.2 x₀ x).exists
  rw [hom_map_vadd, ← hk, vadd_vadd, vadd_vadd, add_comm]

/-- The morphisms are not collapsed: the unit object has an endomorphism, the translation by
`1`, which is not the identity. -/
theorem exists_endo_ne_id : ∃ f : 𝟙_ TorZ.1 ⟶ 𝟙_ TorZ.1, f ≠ 𝟙 _ := by
  obtain ⟨f, hf, -⟩ :=
    existsUnique_hom_apply_eq (𝟙_ TorZ.1) (𝟙_ TorZ.1) (unitObj.of (0 : ℤ)) (unitObj.of (1 : ℤ))
  refine ⟨f, fun h => ?_⟩
  rw [h] at hf
  exact absurd (congrArg (unitObj.val (G := ℤ)) hf) (by decide)

/-- A map that fails: the map `m ↦ -m` of the integers is not the map of a morphism of the unit
object. -/
theorem not_exists_hom_neg :
    ¬ ∃ f : 𝟙_ TorZ.1 ⟶ 𝟙_ TorZ.1,
      ∀ m : (𝟙_ TorZ.1).obj,
        unitObj.val (G := ℤ) (f.hom.toFun m) = -unitObj.val (G := ℤ) m := by
  rintro ⟨f, hf⟩
  have h0 : unitObj.val (G := ℤ) (f.hom.toFun (unitObj.of (0 : ℤ))) = 0 :=
    hf (unitObj.of (0 : ℤ))
  have h1 : unitObj.val (G := ℤ) (f.hom.toFun (unitObj.of (1 : ℤ))) = -1 :=
    hf (unitObj.of (1 : ℤ))
  have h2 : unitObj.val (G := ℤ) (f.hom.toFun (unitObj.of (1 : ℤ))) =
      1 + unitObj.val (G := ℤ) (f.hom.toFun (unitObj.of (0 : ℤ))) :=
    congrArg (unitObj.val (G := ℤ)) (f.hom.map_vadd' (1 : ℤ) (unitObj.of (0 : ℤ)))
  omega

/-! ### The tensor product -/

/-- The points of `X ⊗ Y` are the classes `[x, y]` of the pairs. -/
theorem tensor_exists_mk (X Y : TorZ.1) (t : (X ⊗ Y).obj) :
    ∃ (x : X.obj) (y : Y.obj), t = Balanced.mk x y :=
  Balanced.exists_mk t

/-- The relation of the quotient: `[n +ᵥ x, y] = [x, n +ᵥ y]` in `X ⊗ Y`. -/
theorem tensor_mk_vadd (X Y : TorZ.1) (n : ℤ) (x : X.obj) (y : Y.obj) :
    (Balanced.mk (n +ᵥ x) y : (X ⊗ Y).obj) = Balanced.mk x (n +ᵥ y) :=
  Balanced.mk_vadd_left n x y

/-- An integer acts on a class of `X ⊗ Y` through either factor. -/
theorem tensor_vadd_mk (X Y : TorZ.1) (n : ℤ) (x : X.obj) (y : Y.obj) :
    n +ᵥ (Balanced.mk x y : (X ⊗ Y).obj) = Balanced.mk (n +ᵥ x) y ∧
      n +ᵥ (Balanced.mk x y : (X ⊗ Y).obj) = Balanced.mk x (n +ᵥ y) :=
  ⟨rfl, Balanced.mk_vadd_left n x y⟩

/-- The quotient is by the stated relation and by no more: two classes `[x, y]` and `[x', y']`
of `X ⊗ Y` are equal exactly when an integer `n` has `n +ᵥ x = x'` and `n +ᵥ y' = y`. -/
theorem tensor_mk_eq_mk_iff (X Y : TorZ.1) (x x' : X.obj) (y y' : Y.obj) :
    (Balanced.mk x y : (X ⊗ Y).obj) = Balanced.mk x' y' ↔
      ∃ n : ℤ, n +ᵥ x = x' ∧ n +ᵥ y' = y := by
  constructor
  · intro h
    choose d hd hd' using X.property.2 x
    replace hd : ∀ x'' : X.obj, d x'' +ᵥ x = x'' := hd
    have key : ∀ (n : ℤ) (x'' : X.obj), d (n +ᵥ x'') = n + d x'' := fun n x'' =>
      (hd' (n +ᵥ x'') (n + d x'') ((add_vadd n _ x).trans (congrArg (n +ᵥ ·) (hd x'')))).symm
    have h0 : d x = 0 := (hd' x 0 (zero_vadd ℤ x)).symm
    have h2 := congrArg (Balanced.lift (fun (x'' : X.obj) (y'' : Y.obj) => d x'' +ᵥ y'')
      fun g x'' y'' => by rw [key, vadd_vadd, add_comm]) h
    change d x +ᵥ y = d x' +ᵥ y' at h2
    rw [h0, zero_vadd] at h2
    exact ⟨d x', hd x', h2.symm⟩
  · rintro ⟨n, rfl, rfl⟩
    exact (Balanced.mk_vadd_left n x y').symm

/-- Value: the tensor product of two morphisms `f` and `g` is `[x, y] ↦ [f x, g y]`. -/
theorem tensorHom_mk {X₁ Y₁ X₂ Y₂ : TorZ.1} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (x : X₁.obj)
    (y : X₂.obj) :
    (f ⊗ₘ g).hom.toFun (Balanced.mk x y) = Balanced.mk (f.hom.toFun x) (g.hom.toFun y) :=
  rfl

/-- Value: the associativity isomorphism is `[[x, y], z] ↦ [x, [y, z]]`. -/
theorem associator_mk (X Y Z : TorZ.1) (x : X.obj) (y : Y.obj) (z : Z.obj) :
    (α_ X Y Z).hom.hom.toFun (Balanced.mk (Balanced.mk x y) z) =
      Balanced.mk x (Balanced.mk y z) :=
  rfl

/-- Value: the left unit isomorphism is `[n, x] ↦ n +ᵥ x`. -/
theorem leftUnitor_mk (X : TorZ.1) (n : (𝟙_ TorZ.1).obj) (x : X.obj) :
    (λ_ X).hom.hom.toFun (Balanced.mk n x) = unitObj.val (G := ℤ) n +ᵥ x :=
  rfl

/-- Value: the right unit isomorphism is `[x, n] ↦ n +ᵥ x`. -/
theorem rightUnitor_mk (X : TorZ.1) (x : X.obj) (n : (𝟙_ TorZ.1).obj) :
    (ρ_ X).hom.hom.toFun (Balanced.mk x n) = unitObj.val (G := ℤ) n +ᵥ x :=
  rfl

/-- Value: the symmetry is induced by the exchange, `[x, y] ↦ [y, x]`. -/
theorem braiding_mk (X Y : TorZ.1) (x : X.obj) (y : Y.obj) :
    (β_ X Y).hom.hom.toFun (Balanced.mk x y) = Balanced.mk y x :=
  rfl

/-- The symmetry of `X ⊗ X` is the identity, since `[x, n +ᵥ x] = [n +ᵥ x, x]`. -/
theorem braiding_self (X : TorZ.1) : (β_ X X).hom = 𝟙 (X ⊗ X) := by
  refine ObjectProperty.hom_ext _ (AddActionHom.ext fun t => ?_)
  obtain ⟨x, y, rfl⟩ := Balanced.exists_mk t
  obtain ⟨n, rfl⟩ := (X.property.2 x y).exists
  exact Balanced.mk_vadd_left n x x

/-! ### The link with the torsors of Mathlib -/

/-- The structure of a torsor in Mathlib's sense on an object: the action is kept, and the
difference `y -ᵥ x` of two points is the integer `n` with `n +ᵥ x = y`. -/
noncomputable abbrev addTorsorOf (X : TorZ.1) : AddTorsor ℤ X.obj.carrier :=
  { X.obj.2 with
    vsub := fun y x => Classical.choose (X.property.2 x y).exists
    nonempty := X.property.1
    vsub_vadd' := fun y x => Classical.choose_spec (X.property.2 x y).exists
    vadd_vsub' := fun n x => (X.property.2 x (n +ᵥ x)).unique
      (Classical.choose_spec (X.property.2 x (n +ᵥ x)).exists) rfl }

end TorZ
