/-
Linear algebra of pairs and B-objects: morphisms, stable subspaces, simple objects.
-/
import Canon.NumberTheory.Motive.BObject

/-!
# Pairs and `B`-objects as spaces with operators

The objects of `SemisimpleAutPair L` are finite-dimensional spaces with a semisimple automorphism,
and a `B`-object has an action of the algebra `B` that commutes with it. This file reads morphisms
and simple objects of both categories in terms of the spaces.

* `ComplementaryLemmas.SimpleBObject.homOf`, `ComplementaryLemmas.SimpleBObject.homOfAct`: linear maps that
  commute with the operators are morphisms.
* `ComplementaryLemmas.SimpleBObject.pair_simple_iff`, `ComplementaryLemmas.SimpleBObject.simple_iff`: simple
  objects are the nonzero ones without proper nonzero stable subspaces.
-/

open CategoryTheory Polynomial

universe u

namespace ComplementaryLemmas.SimpleBObject

open SemisimpleAutPair

variable {L : Type u} [Field L]

/-- A linear map that commutes with the automorphisms commutes with their powers. -/
theorem comm_zpow {X Y : SemisimpleAutPair L} {φ : X.obj.V →ₗ[L] Y.obj.V}
    (h : ∀ x, φ (aut X x) = aut Y (φ x)) (g : Multiplicative ℤ) :
    X.obj.ρ g ≫ ModuleCat.ofHom φ = ModuleCat.ofHom φ ≫ Y.obj.ρ g := by
  let S : Subgroup (Multiplicative ℤ) :=
    { carrier := {g | X.obj.ρ g ≫ ModuleCat.ofHom φ = ModuleCat.ofHom φ ≫ Y.obj.ρ g}
      mul_mem' := fun {a b} (ha : _ = _) (hb : _ = _) => by
        change _ = _
        rw [map_mul, map_mul, End.mul_def, End.mul_def, Category.assoc, ha, reassoc_of% hb]
      one_mem' := by
        change _ = _
        rw [map_one, map_one, End.one_def, End.one_def, Category.id_comp, Category.comp_id]
      inv_mem' := fun {a} (ha : _ = _) => by
        change _ = _
        have hX : X.obj.ρ a⁻¹ ≫ X.obj.ρ a = 𝟙 _ := by
          rw [← End.mul_def, ← map_mul, mul_inv_cancel, map_one, End.one_def]
        have hY : Y.obj.ρ a ≫ Y.obj.ρ a⁻¹ = 𝟙 _ := by
          rw [← End.mul_def, ← map_mul, inv_mul_cancel, map_one, End.one_def]
        calc _ = X.obj.ρ a⁻¹ ≫ ModuleCat.ofHom φ ≫ Y.obj.ρ a ≫ Y.obj.ρ a⁻¹ := by
              rw [hY, Category.comp_id]
          _ = _ := by rw [← reassoc_of% ha, reassoc_of% hX] }
  have h1 : Multiplicative.ofAdd 1 ∈ S := ModuleCat.hom_ext (LinearMap.ext h)
  have := S.zpow_mem h1 g.toAdd
  rwa [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd] at this

/-- The morphism of pairs given by a linear map that commutes with the automorphisms. -/
def homOf {X Y : SemisimpleAutPair L} (φ : X.obj.V →ₗ[L] Y.obj.V)
    (h : ∀ x, φ (aut X x) = aut Y (φ x)) : X ⟶ Y :=
  ObjectProperty.homMk ⟨ModuleCat.ofHom φ, comm_zpow h⟩

/-- The linear map of a morphism of pairs commutes with the automorphisms. -/
theorem hom_aut {X Y : SemisimpleAutPair L} (f : X ⟶ Y) (x : X.obj.V) :
    f.hom.hom.hom (aut X x) = aut Y (f.hom.hom.hom x) :=
  congrArg (fun g => g.hom x) (f.hom.comm (.ofAdd 1))

/-- Morphisms of pairs with the same linear map are equal. -/
theorem pair_hom_ext {X Y : SemisimpleAutPair L} {f g : X ⟶ Y}
    (h : ∀ x, f.hom.hom.hom x = g.hom.hom.hom x) : f = g := by
  ext1; ext1
  exact ModuleCat.hom_ext (LinearMap.ext h)

/-- The automorphism of the pair `(V, γ)` is `γ`. -/
theorem aut_of (V : Type u) [AddCommGroup V] [Module L V] [Module.Finite L V]
    (γ : (Module.End L V)ˣ) (hγ : (γ : Module.End L V).IsSemisimple) :
    aut (of V γ hγ) = (γ : Module.End L V) := by
  simp only [aut, of, RingHom.toMonoidHom_eq_coe, RingEquiv.toRingHom_eq_coe]
  rfl

/-- A pair has an inverse automorphism. -/
theorem aut_injective (X : SemisimpleAutPair L) : Function.Injective (aut X) := by
  have h : X.obj.ρ (.ofAdd 1) ≫ X.obj.ρ (.ofAdd (-1)) = 𝟙 _ := by
    rw [← End.mul_def, ← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one, End.one_def]
  exact Function.LeftInverse.injective (g := (X.obj.ρ (.ofAdd (-1))).hom) fun x =>
    congrArg (fun g => g.hom x) h

/-- A stable subspace of a pair. -/
theorem exists_sub (X : SemisimpleAutPair L) (N : Submodule L X.obj.V)
    (hN : ∀ x ∈ N, aut X x ∈ N) : ∃ (Y : SemisimpleAutPair L) (e : Y.obj.V ≃ₗ[L] N),
      ∀ y, aut X (e y) = e (aut Y y) := by
  have : Module.Finite L X.obj.V := X.property.1
  let γ : Module.End L N := (aut X).restrict hN
  have hγ : Function.Injective γ := fun x y h =>
    Subtype.ext (aut_injective X (congrArg Subtype.val h))
  have hu : IsUnit γ := (Module.End.isUnit_iff _).2 ⟨hγ, LinearMap.injective_iff_surjective.1 hγ⟩
  have hs : (hu.unit : Module.End L N).IsSemisimple :=
    Module.End.IsSemisimple.restrict hN X.property.2
  refine ⟨of N hu.unit hs, LinearEquiv.refl L N, fun y => ?_⟩
  rw [aut_of]
  rfl

variable {B : Type u} [Ring B] [Algebra L B]

/-- The action of `B` on the space of a `B`-object. -/
def act (X : SemisimpleAutPair.BObject L B) : B →ₐ[L] Module.End L X.obj.V.obj.V where
  toFun b := (X.obj.ρ b).hom.hom.hom
  map_one' := by rw [map_one]; rfl
  map_mul' a b := by rw [map_mul]; rfl
  map_zero' := by
    have := map_zero (CategoryTheory.BObject.act X)
    exact congrArg (fun g => g.hom.hom.hom) this
  map_add' a b := by rw [X.property.map_add]; rfl
  commutes' r := by rw [X.property.commutes]; rfl

/-- The action of `B` commutes with the automorphism. -/
theorem act_aut (X : SemisimpleAutPair.BObject L B) (b : B) (x : X.obj.V.obj.V) :
    act X b (aut X.obj.V x) = aut X.obj.V (act X b x) :=
  hom_aut (X.obj.ρ b) x

/-- The `B`-object given by a pair and an action of `B` that commutes with its automorphism. -/
def ofAct (Y : SemisimpleAutPair L) (β : B →ₐ[L] Module.End L Y.obj.V)
    (h : ∀ b x, β b (aut Y x) = aut Y (β b x)) : SemisimpleAutPair.BObject L B where
  obj :=
    { V := Y
      ρ :=
        { toFun := fun b => homOf (β b) (h b)
          map_one' := pair_hom_ext fun x => by
            change β 1 x = x
            rw [map_one, Module.End.one_apply]
          map_mul' := fun a b => pair_hom_ext fun x => by
            change β (a * b) x = β a (β b x)
            rw [map_mul, Module.End.mul_apply] } }
  property :=
    { map_add := fun a b => pair_hom_ext fun x => by
        change β (a + b) x = β a x + β b x
        rw [map_add, LinearMap.add_apply]
      commutes := fun r => pair_hom_ext fun x => by
        change β (algebraMap L B r) x = r • x
        rw [AlgHom.commutes, Module.algebraMap_end_apply] }

/-- The morphism of `B`-objects given by a linear map that commutes with the automorphisms and the
actions of `B`. -/
def homOfAct {X Y : SemisimpleAutPair.BObject L B} (φ : X.obj.V.obj.V →ₗ[L] Y.obj.V.obj.V)
    (h : ∀ x, φ (aut X.obj.V x) = aut Y.obj.V (φ x)) (hβ : ∀ b x, φ (act X b x) = act Y b (φ x)) :
    X ⟶ Y :=
  ObjectProperty.homMk ⟨homOf φ h, fun b => pair_hom_ext (hβ b)⟩

/-- The linear map of a morphism of `B`-objects. -/
def lin {X Y : SemisimpleAutPair.BObject L B} (f : X ⟶ Y) : X.obj.V.obj.V →ₗ[L] Y.obj.V.obj.V :=
  f.hom.hom.hom.hom.hom

theorem lin_aut {X Y : SemisimpleAutPair.BObject L B} (f : X ⟶ Y) (x : X.obj.V.obj.V) :
    lin f (aut X.obj.V x) = aut Y.obj.V (lin f x) :=
  hom_aut f.hom.hom x

theorem lin_act {X Y : SemisimpleAutPair.BObject L B} (f : X ⟶ Y) (b : B) (x : X.obj.V.obj.V) :
    lin f (act X b x) = act Y b (lin f x) :=
  congrArg (fun g => g.hom.hom.hom x) (f.hom.comm b)

theorem hom_ext_lin {X Y : SemisimpleAutPair.BObject L B} {f g : X ⟶ Y} (h : lin f = lin g) :
    f = g := by
  ext1; ext1
  exact pair_hom_ext fun x => LinearMap.congr_fun h x

/-- A bijective linear map that commutes with the automorphisms and the actions of `B` is an
isomorphism of `B`-objects. -/
theorem isIso_of_bijective {X Y : SemisimpleAutPair.BObject L B} (f : X ⟶ Y)
    (h : Function.Bijective (lin f)) : IsIso f := by
  let e := LinearEquiv.ofBijective (lin f) h
  have he (x) : e x = lin f x := rfl
  refine ⟨homOfAct e.symm.toLinearMap (fun y => ?_) (fun b y => ?_), hom_ext_lin ?_,
    hom_ext_lin ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective y
    change e.symm _ = aut X.obj.V (e.symm _)
    rw [e.symm_apply_apply, e.symm_apply_eq, he, he, lin_aut]
  · obtain ⟨x, rfl⟩ := e.surjective y
    change e.symm _ = act X b (e.symm _)
    rw [e.symm_apply_apply, e.symm_apply_eq, he, he, lin_act]
  · exact LinearMap.ext fun x => e.symm_apply_apply x
  · exact LinearMap.ext fun x => e.apply_symm_apply x

/-- A stable subspace is the image of a subobject. -/
theorem exists_subobject (X : SemisimpleAutPair.BObject L B) (N : Submodule L X.obj.V.obj.V)
    (hN : ∀ x ∈ N, aut X.obj.V x ∈ N) (hB : ∀ b, ∀ x ∈ N, act X b x ∈ N) :
    ∃ (Y : SemisimpleAutPair.BObject L B) (i : Y ⟶ X), Function.Injective (lin i) ∧
      LinearMap.range (lin i) = N := by
  obtain ⟨Y, e, he⟩ := exists_sub X.obj.V N hN
  let b₀ (b : B) : Module.End L Y.obj.V :=
    e.symm.toLinearMap ∘ₗ (act X b).restrict (hB b) ∘ₗ e.toLinearMap
  have hb₀ (b : B) (y : Y.obj.V) : (e (b₀ b y) : X.obj.V.obj.V) = act X b (e y) :=
    congrArg Subtype.val (e.apply_symm_apply _)
  have ext {f g : Module.End L Y.obj.V}
      (h : ∀ y, (e (f y) : X.obj.V.obj.V) = e (g y)) : f = g :=
    LinearMap.ext fun y => e.injective (Subtype.ext (h y))
  let β : B →ₐ[L] Module.End L Y.obj.V :=
    { toFun := b₀
      map_one' := ext fun y => by rw [hb₀, map_one]; rfl
      map_mul' := fun a b => ext fun y => by
        rw [hb₀, map_mul, Module.End.mul_apply, Module.End.mul_apply, hb₀, hb₀]
      map_zero' := ext fun y => by rw [hb₀, map_zero]; simp
      map_add' := fun a b => ext fun y => by
        rw [hb₀, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, Submodule.coe_add,
          hb₀, hb₀]
      commutes' := fun r => ext fun y => by rw [hb₀, AlgHom.commutes]; simp }
  refine ⟨ofAct Y β fun b y => e.injective (Subtype.ext ?_),
    homOfAct (N.subtype ∘ₗ e.toLinearMap) (fun y => (he y).symm) fun b y => hb₀ b y, ?_, ?_⟩
  · change (e (b₀ b (aut Y y)) : X.obj.V.obj.V) = e (aut Y (b₀ b y))
    rw [hb₀, ← he, ← he, hb₀, act_aut]
  · exact Subtype.val_injective.comp e.injective
  · change LinearMap.range (N.subtype ∘ₗ e.toLinearMap) = N
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]

/-- A morphism of `B`-objects with injective linear map is a monomorphism. -/
theorem mono_of_injective {X Y : SemisimpleAutPair.BObject L B} (f : X ⟶ Y)
    (h : Function.Injective (lin f)) : Mono f :=
  ⟨fun _ _ hab => hom_ext_lin (LinearMap.ext fun x => h (congrArg (fun g => lin g x) hab))⟩

/-- A monomorphism of `B`-objects has an injective linear map. -/
theorem injective_of_mono {X Y : SemisimpleAutPair.BObject L B} (f : X ⟶ Y) [Mono f] :
    Function.Injective (lin f) := by
  obtain ⟨Z, i, hi, hr⟩ := exists_subobject X (LinearMap.ker (lin f))
    (fun x hx => by rw [LinearMap.mem_ker] at hx ⊢; rw [lin_aut, hx, map_zero])
    (fun b x hx => by rw [LinearMap.mem_ker] at hx ⊢; rw [lin_act, hx, map_zero])
  have hif (z) : lin f (lin i z) = 0 :=
    LinearMap.mem_ker.1 (hr ▸ LinearMap.mem_range_self (lin i) z)
  have h0 : i = 0 := (cancel_mono f).1 (hom_ext_lin (LinearMap.ext fun z => by
    rw [Limits.zero_comp]
    exact hif z))
  rw [← LinearMap.ker_eq_bot, ← hr, h0]
  exact LinearMap.range_zero

/-- **Simple `B`-objects** are the nonzero ones without proper nonzero stable subspaces. -/
theorem simple_iff (X : SemisimpleAutPair.BObject L B) : Simple X ↔ Nontrivial X.obj.V.obj.V ∧
    ∀ N : Submodule L X.obj.V.obj.V, (∀ x ∈ N, aut X.obj.V x ∈ N) →
      (∀ b, ∀ x ∈ N, act X b x ∈ N) → N = ⊥ ∨ N = ⊤ := by
  refine ⟨fun hX => ⟨?_, fun N hN hB => ?_⟩, fun ⟨hnt, h⟩ => ⟨fun {Y} f hf => ?_⟩⟩
  · by_contra hnt
    rw [not_nontrivial_iff_subsingleton] at hnt
    exact id_nonzero X (hom_ext_lin (LinearMap.ext fun x => Subsingleton.elim _ _))
  · obtain ⟨Y, i, hi, hr⟩ := exists_subobject X N hN hB
    have := mono_of_injective i hi
    by_cases h0 : i = 0
    · left
      rw [← hr, h0]
      exact LinearMap.range_zero
    · right
      have := isIso_of_mono_of_nonzero h0
      rw [← hr, LinearMap.range_eq_top]
      exact fun x => ⟨lin (inv i) x, congrArg (fun g => lin g x) (IsIso.inv_hom_id i)⟩
  · refine ⟨fun _ h0 => ?_, fun h0 => isIso_of_bijective f ⟨injective_of_mono f, ?_⟩⟩
    · obtain ⟨x, hx⟩ := exists_ne (0 : X.obj.V.obj.V)
      exact hx ((congrArg (fun g => lin g x) (IsIso.inv_hom_id f)).symm.trans
        (congrArg (fun g => lin g (lin (inv f) x)) h0))
    · rw [← LinearMap.range_eq_top]
      refine (h _ ?_ ?_).resolve_left fun hb => h0 (hom_ext_lin (LinearMap.range_eq_bot.1 hb))
      · rintro _ ⟨y, rfl⟩
        exact ⟨_, lin_aut f y⟩
      · rintro b _ ⟨y, rfl⟩
        exact ⟨_, lin_act f b y⟩

/-- A morphism of pairs carries polynomials in the automorphisms to each other. -/
theorem hom_aeval {X Y : SemisimpleAutPair L} (f : X ⟶ Y) (g : L[X]) (x : X.obj.V) :
    f.hom.hom.hom (aeval (aut X) g x) = aeval (aut Y) g (f.hom.hom.hom x) := by
  have hpow (n : ℕ) (x : X.obj.V) :
      f.hom.hom.hom ((aut X ^ n) x) = (aut Y ^ n) (f.hom.hom.hom x) := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => rw [pow_succ, Module.End.mul_apply, ih, hom_aut, pow_succ, Module.End.mul_apply]
  simp only [aeval_eq_sum_range, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, hpow]

/-- The isomorphism of pairs given by a linear isomorphism that commutes with the automorphisms. -/
def isoOf {X Y : SemisimpleAutPair L} (e : X.obj.V ≃ₗ[L] Y.obj.V)
    (h : ∀ x, e (aut X x) = aut Y (e x)) : X ≅ Y where
  hom := homOf e.toLinearMap h
  inv := homOf e.symm.toLinearMap fun y => e.injective (by
    change e (e.symm _) = e (aut X (e.symm y))
    rw [h, e.apply_symm_apply, e.apply_symm_apply])
  hom_inv_id := pair_hom_ext e.symm_apply_apply
  inv_hom_id := pair_hom_ext e.apply_symm_apply

/-- **Simple pairs** are the nonzero ones without proper nonzero stable subspaces. -/
theorem pair_simple_iff (S : SemisimpleAutPair L) : Simple S ↔ Nontrivial S.obj.V ∧
    ∀ N : Submodule L S.obj.V, (∀ x ∈ N, aut S x ∈ N) → N = ⊥ ∨ N = ⊤ := by
  refine ⟨fun hS => ⟨?_, fun N hN => ?_⟩, fun ⟨hnt, h⟩ => ⟨fun {Y} f hf => ⟨fun _ h0 => ?_,
    fun h0 => ?_⟩⟩⟩
  · by_contra hnt
    rw [not_nontrivial_iff_subsingleton] at hnt
    exact id_nonzero S (pair_hom_ext fun x => Subsingleton.elim _ _)
  · obtain ⟨Y, e, he⟩ := exists_sub S N hN
    let i : Y ⟶ S := homOf (N.subtype ∘ₗ e.toLinearMap) fun y => (he y).symm
    have : Mono i := ⟨fun _ _ hab => pair_hom_ext fun x => e.injective (Subtype.ext
      (congrArg (fun g => g.hom.hom.hom x) hab))⟩
    by_cases h0 : i = 0
    · left
      rw [eq_bot_iff]
      intro x hx
      have h1 : (e (e.symm ⟨x, hx⟩) : S.obj.V) = 0 :=
        congrArg (fun g : Y ⟶ S => g.hom.hom.hom (e.symm ⟨x, hx⟩)) h0
      rwa [e.apply_symm_apply] at h1
    · right
      have := isIso_of_mono_of_nonzero h0
      rw [eq_top_iff]
      rintro x -
      have := congrArg (fun g => g.hom.hom.hom x) (IsIso.inv_hom_id i)
      change (e ((inv i).hom.hom.hom x) : S.obj.V) = x at this
      exact this ▸ (e _).2
  · obtain ⟨x, hx⟩ := exists_ne (0 : S.obj.V)
    exact hx ((congrArg (fun g => g.hom.hom.hom x) (IsIso.inv_hom_id f)).symm.trans
      (congrArg (fun g : Y ⟶ S => g.hom.hom.hom ((inv f).hom.hom.hom x)) h0))
  · have hinj : LinearMap.ker f.hom.hom.hom = ⊥ := by
      obtain ⟨Z, e, he⟩ := exists_sub Y (LinearMap.ker f.hom.hom.hom) fun x hx => by
        rw [LinearMap.mem_ker] at hx ⊢
        rw [hom_aut, hx, map_zero]
      let i : Z ⟶ Y := homOf ((LinearMap.ker f.hom.hom.hom).subtype ∘ₗ e.toLinearMap)
        fun y => (he y).symm
      have hi : i = 0 := (cancel_mono f).1 (pair_hom_ext fun z => by
        rw [Limits.zero_comp]
        exact LinearMap.mem_ker.1 (e z).2)
      rw [eq_bot_iff]
      intro x hx
      have h1 : (e (e.symm ⟨x, hx⟩) : Y.obj.V) = 0 :=
        congrArg (fun g : Z ⟶ Y => g.hom.hom.hom (e.symm ⟨x, hx⟩)) hi
      rwa [e.apply_symm_apply] at h1
    have hsurj : LinearMap.range f.hom.hom.hom = ⊤ := by
      refine (h _ ?_).resolve_left fun hb => h0 (pair_hom_ext fun x => ?_)
      · rintro _ ⟨y, rfl⟩
        exact ⟨_, hom_aut f y⟩
      · rw [LinearMap.range_eq_bot.1 hb]
        rfl
    let e := LinearEquiv.ofBijective f.hom.hom.hom
      ⟨LinearMap.ker_eq_bot.1 hinj, LinearMap.range_eq_top.1 hsurj⟩
    have : f = (isoOf e (hom_aut f)).hom := rfl
    rw [this]
    infer_instance

end ComplementaryLemmas.SimpleBObject
