import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.CategoryTheory.Localization.Construction
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Spectra, their homotopy groups and the homotopy category

Sequential spectra in the sense of Freed–Hopkins §6.1: a sequence of pointed spaces `X_n` with
structure maps `S¹ ∧ X_n → X_{n+1}`; maps of spectra; the homotopy groups
`π_n X = colim_k π_{n+k} X_k`; weak equivalences; the homotopy category `ho S` as the
localization at the weak equivalences, and the sets `[X, Y]` of homotopy classes of maps.

## Main definitions

* `SequentialSpectrum`: a spectrum; `SequentialSpectrum.Hom`: a map of spectra.
* `SequentialSpectrum.homotopyGroup X n`: the abelian group `π_n X`, for an integer `n`, as an
  object of `CommGrpCat`.
* `SequentialSpectrum.Hom.homotopyGroupMap f n`: the homomorphism `π_n X → π_n Y` of a map `f`.
* `SequentialSpectrum.weakEquivalences`: the maps inducing isomorphisms on all `π_n`.
* `SequentialSpectrum.HomotopyCategory`, `SequentialSpectrum.toHomotopyCategory`: `ho S` with its
  universal homotopy functor; `SequentialSpectrum.HomotopyClasses X Y`: the set `[X, Y]`.
-/

universe u

open CategoryTheory
open scoped unitInterval Topology

/-- A spectrum: pointed spaces `X_n = space n`, with base points `base n`, and structure maps
`S¹ ∧ X_n → X_{n+1}`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.39
See more: freed-hopkins-reflection-positivity-invertible-phases p.39
Convention: the pointed map `s_n : S¹ ∧ X_n → X_{n+1}` is recorded by its composite `structMap n` with the quotient map `I × X_n → S¹ ∧ X_n`, where `I` is the closed unit interval and `S¹` is `I` with its end points identified to the base point: a continuous map `I × X_n → X_{n+1}` that sends `{0, 1} × X_n` and `I × {base n}` to `base (n + 1)`. -/
structure SequentialSpectrum where
  /-- The spaces `X_n`. -/
  space : ℕ → Type u
  /-- The topology of `X_n`. -/
  [top : ∀ n, TopologicalSpace (space n)]
  /-- The base point of `X_n`. -/
  base : ∀ n, space n
  /-- The structure map `S¹ ∧ X_n → X_{n+1}`, on `[0, 1] × X_n`. -/
  structMap : ∀ n, C(I × space n, space (n + 1))
  /-- The end `0` of the interval is collapsed. -/
  structMap_zero : ∀ n x, structMap n (0, x) = base (n + 1)
  /-- The end `1` of the interval is collapsed. -/
  structMap_one : ∀ n x, structMap n (1, x) = base (n + 1)
  /-- The base point of `X_n` is collapsed. -/
  structMap_base : ∀ n t, structMap n (t, base n) = base (n + 1)

namespace SequentialSpectrum

instance (X : SequentialSpectrum.{u}) (n : ℕ) : TopologicalSpace (X.space n) := X.top n

/-- A map of spectra `X → Y`: base point preserving continuous maps `X_n → Y_n` that commute with
the structure maps.

See more: freed-hopkins-reflection-positivity-invertible-phases p.39 -/
@[ext]
structure Hom (X Y : SequentialSpectrum.{u}) where
  /-- The maps `X_n → Y_n`. -/
  app : ∀ n, C(X.space n, Y.space n)
  /-- The maps preserve base points. -/
  app_base : ∀ n, app n (X.base n) = Y.base n
  /-- The maps commute with the structure maps. -/
  app_structMap : ∀ n t x, app (n + 1) (X.structMap n (t, x)) = Y.structMap n (t, app n x)

instance : Category SequentialSpectrum.{u} where
  Hom := Hom
  id _ := ⟨fun _ => ContinuousMap.id _, fun _ => rfl, fun _ _ _ => rfl⟩
  comp f g := ⟨fun n => (g.app n).comp (f.app n),
    fun n => (congrArg (g.app n) (f.app_base n)).trans (g.app_base n),
    fun n t x => (congrArg (g.app (n + 1)) (f.app_structMap n t x)).trans
      (g.app_structMap n t (f.app n x))⟩

@[simp]
theorem id_app (X : SequentialSpectrum.{u}) (n : ℕ) : Hom.app (𝟙 X) n = ContinuousMap.id _ := rfl

@[simp]
theorem comp_app {X Y Z : SequentialSpectrum.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    Hom.app (f ≫ g) n = (Hom.app g n).comp (Hom.app f n) := rfl

@[ext]
theorem hom_ext {X Y : SequentialSpectrum.{u}} {f g : X ⟶ Y}
    (h : ∀ n x, Hom.app f n x = Hom.app g n x) : f = g :=
  Hom.ext (funext fun n => ContinuousMap.ext (h n))

variable (X : SequentialSpectrum.{u})

/-- The suspension of a loop: `γ : I^m → X_k` goes to `(t₀, t₁, …, t_m) ↦ s_k (t₀, γ (t₁, …, t_m))`,
a map `I^(m+1) → X_{k+1}`. -/
def suspendLoop (k m : ℕ) (γ : GenLoop (Fin m) (X.space k) (X.base k)) :
    GenLoop (Fin (m + 1)) (X.space (k + 1)) (X.base (k + 1)) :=
  ⟨(X.structMap k).comp ⟨fun y => (y 0, γ fun i => y i.succ), (continuous_apply 0).prodMk
      (γ.1.continuous.comp (continuous_pi fun i => continuous_apply i.succ))⟩, fun y ⟨i, hi⟩ => by
    change X.structMap k (y 0, γ fun i => y i.succ) = X.base (k + 1)
    induction i using Fin.cases with
    | zero =>
      rcases hi with h | h <;> rw [h]
      exacts [X.structMap_zero k _, X.structMap_one k _]
    | succ j =>
      rw [show γ (fun i => y i.succ) = X.base k from γ.2 (fun i => y i.succ) ⟨j, hi⟩]
      exact X.structMap_base k _⟩

@[simp]
theorem suspendLoop_apply (k m : ℕ) (γ : GenLoop (Fin m) (X.space k) (X.base k))
    (y : Fin (m + 1) → I) :
    X.suspendLoop k m γ y = X.structMap k (y 0, γ fun i => y i.succ) := rfl

theorem suspendLoop_const (k m : ℕ) : X.suspendLoop k m GenLoop.const = GenLoop.const :=
  GenLoop.ext _ _ fun _ => X.structMap_base k _

theorem suspendLoop_transAt (k m : ℕ) (i : Fin m) (p q : GenLoop (Fin m) (X.space k) (X.base k)) :
    X.suspendLoop k m (GenLoop.transAt i p q) =
      GenLoop.transAt i.succ (X.suspendLoop k m p) (X.suspendLoop k m q) := by
  refine GenLoop.ext _ _ fun y => ?_
  have h0 (v : I) : Function.update y i.succ v 0 = y 0 :=
    Function.update_of_ne (Fin.succ_ne_zero i).symm _ _
  have hs (v : I) : (fun j : Fin m => Function.update y i.succ v j.succ) =
      Function.update (fun j => y j.succ) i v := by
    funext j
    simp only [Function.update_apply, Fin.succ_inj]
  simp only [suspendLoop_apply, GenLoop.transAt, GenLoop.coe_copy, h0, hs]
  split_ifs <;> rfl

theorem suspendLoop_homotopic (k m : ℕ) {p q : GenLoop (Fin m) (X.space k) (X.base k)}
    (h : GenLoop.Homotopic p q) : GenLoop.Homotopic (X.suspendLoop k m p) (X.suspendLoop k m q) := by
  obtain ⟨H⟩ := h
  exact ⟨{
    toFun := fun ty => X.structMap k (ty.2 0, H (ty.1, fun i => ty.2 i.succ))
    continuous_toFun := (X.structMap k).continuous.comp (((continuous_apply 0).comp
      continuous_snd).prodMk (H.continuous.comp (continuous_fst.prodMk
        (continuous_pi fun i => (continuous_apply i.succ).comp continuous_snd))))
    map_zero_left := fun y => congrArg (fun z => X.structMap k (y 0, z))
      (ContinuousMap.HomotopyWith.apply_zero H _)
    map_one_left := fun y => congrArg (fun z => X.structMap k (y 0, z))
      (ContinuousMap.HomotopyWith.apply_one H _)
    prop' := fun t y hy => ((X.suspendLoop k m ⟨⟨fun x => H (t, x), H.continuous.comp
      (continuous_const.prodMk continuous_id)⟩, fun x hx => (H.eq_fst t hx).trans (p.2 x hx)⟩).2
        y hy).trans ((X.suspendLoop k m p).2 y hy).symm }⟩

/-- The suspension homomorphism `π_m (X_k) → π_{m+1} (X_{k+1})`, for `m ≥ 1`: suspension
`π_m (X_k) → π_{m+1} (S¹ ∧ X_k)` followed by the structure map. -/
noncomputable def suspensionHom (k m : ℕ) [Nonempty (Fin m)] :
    HomotopyGroup (Fin m) (X.space k) (X.base k) →*
      HomotopyGroup (Fin (m + 1)) (X.space (k + 1)) (X.base (k + 1)) where
  toFun := Quotient.map (X.suspendLoop k m) fun _ _ h => X.suspendLoop_homotopic k m h
  map_one' := congrArg Quotient.mk' (X.suspendLoop_const k m)
  map_mul' := by
    rintro ⟨p⟩ ⟨q⟩
    have i : Fin m := Classical.arbitrary _
    exact ((congrArg (Quotient.map (X.suspendLoop k m)
      fun _ _ h => X.suspendLoop_homotopic k m h) (HomotopyGroup.mul_spec (i := i))).trans
        (congrArg Quotient.mk' (X.suspendLoop_transAt k m i q p))).trans
          (HomotopyGroup.mul_spec (i := i.succ)).symm

/-- The groups `π_{a+2+j} (X_{b+j})`, `j ≥ 0`, whose colimit is `π_{a+2-b} X`. -/
abbrev Stage (a b j : ℕ) : Type u :=
  HomotopyGroup (Fin (a + 2 + j)) (X.space (b + j)) (X.base (b + j))

instance (a j : ℕ) : Nontrivial (Fin (a + 2 + j)) := Fin.nontrivial_iff_two_le.2 (by omega)

/-- The bonding map `π_{a+2+i} (X_{b+i}) → π_{a+2+j} (X_{b+j})` for `i ≤ j`: the composite of the
suspension homomorphisms. -/
noncomputable def bonding (a b : ℕ) (i j : ℕ) (h : i ≤ j) : X.Stage a b i →* X.Stage a b j where
  toFun := Nat.leRecOn (C := X.Stage a b) h fun {k} => X.suspensionHom (b + k) (a + 2 + k)
  map_one' := by
    induction j, h using Nat.le_induction with
    | base => exact Nat.leRecOn_self _
    | succ j h ih => rw [Nat.leRecOn_succ h, ih]; exact map_one _
  map_mul' x y := by
    induction j, h using Nat.le_induction with
    | base => simp only [Nat.leRecOn_self]
    | succ j h ih => simp only [Nat.leRecOn_succ h, ih]; exact map_mul _ _ _

@[simp]
theorem bonding_self (a b i : ℕ) (x : X.Stage a b i) : X.bonding a b i i le_rfl x = x :=
  Nat.leRecOn_self x

theorem bonding_succ (a b : ℕ) {i j : ℕ} (h : i ≤ j) (x : X.Stage a b i) :
    X.bonding a b i (j + 1) (h.trans (Nat.le_succ j)) x =
      X.suspensionHom (b + j) (a + 2 + j) (X.bonding a b i j h x) :=
  Nat.leRecOn_succ h x

instance (a b : ℕ) : DirectedSystem (X.Stage a b) fun _ _ h => X.bonding a b _ _ h where
  map_self _ x := Nat.leRecOn_self x
  map_map _ _ _ hij hjk x := (Nat.leRecOn_trans hij hjk x).symm

/-- The `n`-th homotopy group `π_n X` of a spectrum, for an integer `n`: the colimit of the groups
`π_{n+k} (X_k)` along the suspension homomorphisms
`π_{n+k} (X_k) → π_{n+k+1} (S¹ ∧ X_k) → π_{n+k+1} (X_{k+1})`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.39
Convention: the terms of the colimit are `π_{n+k} (X_k)`, the standard indexing; display (6.1) of the source repeats the subscript `n + k` on the space. The colimit runs over `k ≥ max (-n, 0) + 2`, where `n + k ≥ 2`, so that all terms are abelian groups, and the group is written multiplicatively, as `HomotopyGroup` is. -/
noncomputable def homotopyGroup (n : ℤ) : CommGrpCat.{u} :=
  CommGrpCat.of
    (DirectLimit (X.Stage n.toNat ((-n).toNat + 2)) (X.bonding n.toNat ((-n).toNat + 2)))

/-- The class in `π_n X` of an element of `π_{n+k} (X_k)`, where `k = max (-n, 0) + 2 + j`. -/
noncomputable def homotopyGroupOf (n : ℤ) (j : ℕ) :
    X.Stage n.toNat ((-n).toNat + 2) j →* X.homotopyGroup n where
  toFun x := (⟦⟨j, x⟩⟧ : DirectLimit (X.Stage n.toNat ((-n).toNat + 2))
    (X.bonding n.toNat ((-n).toNat + 2)))
  map_one' := (DirectLimit.one_def j).symm
  map_mul' x y := (DirectLimit.mul_def j x y).symm

theorem homotopyGroupOf_bonding (n : ℤ) {i j : ℕ} (h : i ≤ j)
    (x : X.Stage n.toNat ((-n).toNat + 2) i) :
    X.homotopyGroupOf n j (X.bonding n.toNat ((-n).toNat + 2) i j h x) = X.homotopyGroupOf n i x :=
  DirectLimit.mk_apply (f := X.bonding n.toNat ((-n).toNat + 2)) i j x h

theorem homotopyGroupOf_surjective (n : ℤ) (y : X.homotopyGroup n) :
    ∃ j x, X.homotopyGroupOf n j x = y := by
  obtain ⟨j, x, rfl⟩ := DirectLimit.exists_eq_mk (X.bonding n.toNat ((-n).toNat + 2)) y
  exact ⟨j, x, rfl⟩

theorem homotopyGroupOf_eq_one_iff (n : ℤ) (j : ℕ) (x : X.Stage n.toNat ((-n).toNat + 2) j) :
    X.homotopyGroupOf n j x = 1 ↔
      ∃ k, ∃ h : j ≤ k, X.bonding n.toNat ((-n).toNat + 2) j k h x = 1 :=
  DirectLimit.exists_eq_one (f := X.bonding n.toNat ((-n).toNat + 2)) ⟨j, x⟩

variable {X} {Y Z : SequentialSpectrum.{u}}

/-- The composite of a loop in `X_k` with the `k`-th map of a map of spectra. -/
def Hom.mapLoop (f : X ⟶ Y) (k : ℕ) {m : ℕ} (γ : GenLoop (Fin m) (X.space k) (X.base k)) :
    GenLoop (Fin m) (Y.space k) (Y.base k) :=
  ⟨(Hom.app f k).comp γ.1, fun y hy => (congrArg (Hom.app f k) (γ.2 y hy)).trans (f.app_base k)⟩

@[simp]
theorem Hom.mapLoop_apply (f : X ⟶ Y) (k : ℕ) {m : ℕ} (γ : GenLoop (Fin m) (X.space k) (X.base k))
    (y : Fin m → I) : f.mapLoop k γ y = Hom.app f k (γ y) := rfl

theorem Hom.mapLoop_transAt (f : X ⟶ Y) (k : ℕ) {m : ℕ} (i : Fin m)
    (p q : GenLoop (Fin m) (X.space k) (X.base k)) :
    f.mapLoop k (GenLoop.transAt i p q) = GenLoop.transAt i (f.mapLoop k p) (f.mapLoop k q) := by
  refine GenLoop.ext _ _ fun y => ?_
  simp only [Hom.mapLoop_apply, GenLoop.transAt, GenLoop.coe_copy]
  split_ifs <;> rfl

theorem Hom.mapLoop_suspendLoop (f : X ⟶ Y) (k m : ℕ) (γ : GenLoop (Fin m) (X.space k) (X.base k)) :
    f.mapLoop (k + 1) (X.suspendLoop k m γ) = Y.suspendLoop k m (f.mapLoop k γ) :=
  GenLoop.ext _ _ fun _ => f.app_structMap k _ _

/-- The homomorphism `π_m (X_k) → π_m (Y_k)` of a map of spectra, for `m ≥ 1`. -/
noncomputable def Hom.mapHomotopyGroup (f : X ⟶ Y) (k m : ℕ) [Nonempty (Fin m)] :
    HomotopyGroup (Fin m) (X.space k) (X.base k) →*
      HomotopyGroup (Fin m) (Y.space k) (Y.base k) where
  toFun := Quotient.map (f.mapLoop k) fun _ _ h =>
    ContinuousMap.HomotopicRel.comp_continuousMap h (Hom.app f k)
  map_one' := congrArg Quotient.mk' (GenLoop.ext _ _ fun _ => f.app_base k)
  map_mul' := by
    rintro ⟨p⟩ ⟨q⟩
    have i : Fin m := Classical.arbitrary _
    exact ((congrArg (Quotient.map (f.mapLoop k) fun _ _ h =>
      ContinuousMap.HomotopicRel.comp_continuousMap h (Hom.app f k))
        (HomotopyGroup.mul_spec (i := i))).trans
          (congrArg Quotient.mk' (f.mapLoop_transAt k i q p))).trans
            (HomotopyGroup.mul_spec (i := i)).symm

theorem Hom.mapHomotopyGroup_suspensionHom (f : X ⟶ Y) (k m : ℕ) [Nonempty (Fin m)]
    (x : HomotopyGroup (Fin m) (X.space k) (X.base k)) :
    f.mapHomotopyGroup (k + 1) (m + 1) (X.suspensionHom k m x) =
      Y.suspensionHom k m (f.mapHomotopyGroup k m x) := by
  induction x using Quotient.inductionOn with
  | _ γ => exact congrArg Quotient.mk' (f.mapLoop_suspendLoop k m γ)

theorem Hom.mapHomotopyGroup_bonding (f : X ⟶ Y) (a b i j : ℕ) (h : i ≤ j) (x : X.Stage a b i) :
    f.mapHomotopyGroup (b + j) (a + 2 + j) (X.bonding a b i j h x) =
      Y.bonding a b i j h (f.mapHomotopyGroup (b + i) (a + 2 + i) x) := by
  induction j, h using Nat.le_induction with
  | base => rw [X.bonding_self, Y.bonding_self]
  | succ j h ih =>
    rw [X.bonding_succ a b h, Y.bonding_succ a b h, ← ih]
    exact f.mapHomotopyGroup_suspensionHom (b + j) (a + 2 + j) _

/-- The homomorphism `π_n X → π_n Y` induced by a map of spectra. -/
noncomputable def Hom.homotopyGroupMap (f : X ⟶ Y) (n : ℤ) :
    X.homotopyGroup n →* Y.homotopyGroup n where
  toFun := DirectLimit.map _ _ (fun j => f.mapHomotopyGroup _ _)
    fun i j h x => (f.mapHomotopyGroup_bonding _ _ i j h x).symm
  map_one' := by
    rw [show (1 : X.homotopyGroup n) = X.homotopyGroupOf n 0 1 from (map_one _).symm]
    exact (DirectLimit.map_def _ _ _ _ _).trans
      ((congrArg (Y.homotopyGroupOf n 0) (map_one _)).trans (map_one _))
  map_mul' x y := by
    induction x, y using DirectLimit.induction₂ with
    | _ i x y =>
      change DirectLimit.map _ _ _ _ (X.homotopyGroupOf n i x * X.homotopyGroupOf n i y) =
        DirectLimit.map _ _ _ _ (X.homotopyGroupOf n i x) *
          DirectLimit.map _ _ _ _ (X.homotopyGroupOf n i y)
      rw [← map_mul]
      exact (DirectLimit.map_def _ _ _ _ _).trans
        ((congrArg (Y.homotopyGroupOf n i) (map_mul _ _ _)).trans (map_mul _ _ _))

@[simp]
theorem Hom.homotopyGroupMap_of (f : X ⟶ Y) (n : ℤ) (j : ℕ)
    (x : X.Stage n.toNat ((-n).toNat + 2) j) :
    f.homotopyGroupMap n (X.homotopyGroupOf n j x) =
      Y.homotopyGroupOf n j (f.mapHomotopyGroup ((-n).toNat + 2 + j) (n.toNat + 2 + j) x) :=
  rfl

/-- The weak equivalences of spectra: the maps that induce an isomorphism `π_n X → π_n Y` for
every integer `n`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.39 -/
def weakEquivalences : MorphismProperty SequentialSpectrum.{u} :=
  fun _ _ f => ∀ n : ℤ, Function.Bijective (Hom.homotopyGroupMap f n)

/-- The homotopy category `ho S` of spectra: the localization of the category of spectra at the
weak equivalences.

See more: freed-hopkins-reflection-positivity-invertible-phases p.39, freed-hopkins-reflection-positivity-invertible-phases p.40 -/
abbrev HomotopyCategory : Type (u + 1) := weakEquivalences.{u}.Localization

/-- The category structure of `ho S`. -/
noncomputable instance : Category HomotopyCategory.{u} := inferInstance

/-- The universal homotopy functor `S ⥤ ho S`. -/
abbrev toHomotopyCategory : SequentialSpectrum.{u} ⥤ HomotopyCategory.{u} := weakEquivalences.Q

/-- The set `[X, Y] = ho S (X, Y)` of homotopy classes of maps of spectra. -/
abbrev HomotopyClasses (X Y : SequentialSpectrum.{u}) : Type (u + 1) :=
  toHomotopyCategory.obj X ⟶ toHomotopyCategory.obj Y

end SequentialSpectrum
