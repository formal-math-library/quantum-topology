import Canon.AlgebraicTopology.Chromatic.EilenbergMacLane
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Category.Grp.Zero

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory

namespace HT.Witnesses.AlgebraicTopology.Chromatic.EilenbergMacLane

open AlgebraicGeometry.Spectral SSet.Truncated

/-- The standard derived category of `Ab`, with morphisms in `Type 1`. -/
@[instance_reducible] def derived : HasDerivedCategory.{1} AddCommGrpCat.{0} :=
  HasDerivedCategory.standard _

attribute [local instance] derived

/-- `Hⁿ`. -/
abbrev H (n : ℤ) : DerivedCategory AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0} :=
  DerivedCategory.homologyFunctor AddCommGrpCat.{0} n

/-- `M ↦ ∏ₙ Hⁿ(M)`, as a set. -/
def coh : DerivedCategory AddCommGrpCat.{0} ⥤ Type where
  obj M := ∀ n : ℤ, ((H n).obj M : Type)
  map f := TypeCat.ofHom fun x n => ((H n).map f).hom (x n)
  map_id M := by ext x n; simp
  map_comp f g := by ext x n; simp

/-- The class in `h N(Set)` of a map of sets. -/
def hm {v w : (nerve Type) _⦋0⦌} (f : nerveEquiv v ⟶ nerveEquiv w) :
    SSet.hoObj v ⟶ SSet.hoObj w :=
  HomotopyCategory.homMk (nerve.homEquiv.symm f).toTruncated

theorem hm_comp {u v w : (nerve Type) _⦋0⦌} (f : nerveEquiv u ⟶ nerveEquiv v)
    (g : nerveEquiv v ⟶ nerveEquiv w) : hm f ≫ hm g = hm (f ≫ g) := by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective u
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective v
  obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective w
  exact HomotopyCategory.homMk_comp_homMk
    ((nerve.nonempty_compStruct_iff (C := Type) f g (f ≫ g)).2 rfl).some.toTruncated

theorem hm_id (v : (nerve Type) _⦋0⦌) : hm (𝟙 (nerveEquiv v)) = 𝟙 _ := by
  have : nerve.homEquiv.symm (𝟙 (nerveEquiv v)) = SSet.Edge.id v :=
    nerve.homEquiv.symm_apply_eq.2 (nerve.homEquiv_id v).symm
  rw [hm, this, SSet.Edge.toTruncated_id]
  exact HomotopyCategory.homMk_id _

/-- `h N(Set) ⥤ Set`. -/
def back : ((SSet.truncation 2).obj (nerve Type)).HomotopyCategory ⥤ Type :=
  HomotopyCategory.lift (fun x ↦ nerveEquiv x) (fun e ↦ nerve.homEquiv e)
    (fun x ↦ by simpa using! nerve.homEquiv_id x) (fun h ↦ nerve.homEquiv_comp h)

theorem back_hm {v w : (nerve Type) _⦋0⦌} (f : nerveEquiv v ⟶ nerveEquiv w) :
    back.map (hm f) = f := by
  exact (HomotopyCategory.lift_map_homMk _ _ _ _ _).trans (nerve.homEquiv.apply_symm_apply f)

theorem hm_injective {v w : (nerve Type) _⦋0⦌} {f g : nerveEquiv v ⟶ nerveEquiv w}
    (h : hm f = hm g) : f = g := by
  rw [← back_hm f, ← back_hm g, h]

/-- The pointwise product of two strings of composable maps of sets. -/
def prodArrows {n : ℕ} (x y : ComposableArrows Type n) : ComposableArrows Type n where
  obj i := x.obj i × y.obj i
  map φ := TypeCat.ofHom (Prod.map (x.map φ) (y.map φ))
  map_id i := by ext ⟨a, b⟩ <;> simp
  map_comp φ ψ := by ext ⟨a, b⟩ <;> simp

/-- The cartesian product `N(Set) × N(Set) → N(Set)`. -/
def prodN : nerve Type ⊗ nerve Type ⟶ nerve Type where
  app X := TypeCat.ofHom fun (p : (nerve Type).obj X × (nerve Type).obj X) => prodArrows p.1 p.2

/-- The product `f × g` in `hS` of two maps, along a product `μ : S × S → S`. -/
def hoProdMap {S : SSet.{1}} (μ : S ⊗ S ⟶ S) {x x' y y' : S _⦋0⦌}
    (f : SSet.hoObj x ⟶ SSet.hoObj x') (g : SSet.hoObj y ⟶ SSet.hoObj y') :
    SSet.hoObj (μ.app _ (x, y)) ⟶ SSet.hoObj (μ.app _ (x', y')) :=
  (SSet.Truncated.HomotopyCategory.BinaryProduct.inverse ((SSet.truncation 2).obj S)
      ((SSet.truncation 2).obj S) ⋙
    SSet.Truncated.mapHomotopyCategory ((SSet.truncation 2).map μ)).map
    (X := (SSet.hoObj x, SSet.hoObj y)) (Y := (SSet.hoObj x', SSet.hoObj y')) (f, g)

/-- The product of two maps of sets is the class of their cartesian product. -/
theorem hoProdMap_hm {x x' y y' : (nerve Type) _⦋0⦌} (f : nerveEquiv x ⟶ nerveEquiv x')
    (g : nerveEquiv y ⟶ nerveEquiv y') :
    hoProdMap prodN (hm f) (hm g) =
      hm (v := prodN.app _ (x, y)) (w := prodN.app _ (x', y'))
        (TypeCat.ofHom
          (Prod.map f g : nerveEquiv x × nerveEquiv y → nerveEquiv x' × nerveEquiv y')) := by
  unfold hoProdMap hm
  rw [Functor.comp_map]
  erw [HomotopyCategory.BinaryProduct.inverse_map_mkHom_homMk_homMk]
  erw [SSet.Truncated.mapHomotopyCategory_homMk]
  congr 1
  ext : 1
  exact ComposableArrows.ext₁ rfl rfl rfl

/-- An isomorphism of sets, as an isomorphism in `h N(Set)`. -/
def hmIso {v w : (nerve Type) _⦋0⦌} (e : nerveEquiv v ≅ nerveEquiv w) :
    SSet.hoObj v ≅ SSet.hoObj w where
  hom := hm e.hom
  inv := hm e.inv
  hom_inv_id := by rw [hm_comp, e.hom_inv_id, hm_id]
  inv_hom_id := by rw [hm_comp, e.inv_hom_id, hm_id]

theorem homMk_edgeMk_map {C : Type 1} [Category.{0} C] (G : C ⥤ Type) {X Y : C} (φ : X ⟶ Y) :
    HomotopyCategory.homMk ((nerve.edgeMk φ).map (nerveMap G)).toTruncated =
      hm (v := (nerveMap G).app _ (nerveEquiv.symm X))
        (w := (nerveMap G).app _ (nerveEquiv.symm Y)) (G.map φ) := by
  unfold hm
  congr 2
  exact nerve.homEquiv.eq_symm_apply.2 (nerve.homEquiv_edgeMk_map_nerveMap φ G)

/-- `Hⁿ(Σ^{-n} HA) ≅ A`. -/
abbrev eIso (A : AddCommGrpCat.{0}) (n : ℤ) :
    (H n).obj ((DerivedCategory.singleFunctor AddCommGrpCat.{0} n).obj A) ≅ A :=
  (DerivedCategory.singleFunctorCompHomologyFunctorIso AddCommGrpCat.{0} n).app A

theorem eIso_inv_nat {D D' : AddCommGrpCat.{0}} (g : D ⟶ D') (n : ℤ) (z : D) :
    ((H n).map ((DerivedCategory.singleFunctor _ n).map g)) ((eIso D n).inv z) =
      (eIso D' n).inv (g z) :=
  (ConcreteCategory.congr_hom
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso AddCommGrpCat.{0} n).inv.naturality g)
    z).symm

theorem eIso_hom_nat {A A' : AddCommGrpCat.{0}} (a : A' ⟶ A) (n : ℤ)
    (x : (H n).obj ((DerivedCategory.singleFunctor AddCommGrpCat.{0} n).obj A')) :
    (eIso A n).hom (((H n).map ((DerivedCategory.singleFunctor _ n).map a)) x) =
      a ((eIso A' n).hom x) :=
  ConcreteCategory.congr_hom
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso AddCommGrpCat.{0} n).hom.naturality a) x

/-- `Σ^d HA`, spelled through the single functor. -/
abbrev K (A : AddCommGrpCat.{0}) (d : ℕ) : DerivedCategory AddCommGrpCat.{0} :=
  (DerivedCategory.singleFunctor AddCommGrpCat.{0} (-(d : ℤ))).obj A

/-- The cup product on `∏ₙ Hⁿ`: `(x, y) ↦ β(x_{-d}, y_{-e})` in degree `-(d + e)`. -/
def cupFn {A B D : AddCommGrpCat.{0}} (β : A →+ B →+ D) (d e : ℕ)
    (p : coh.obj (K A d) × coh.obj (K B e)) : ∀ n : ℤ, ((H n).obj (K D (d + e)) : Type) :=
  Pi.single (-((d + e : ℕ) : ℤ)) ((eIso D _).inv
    (β ((eIso A _).hom (p.1 (-(d : ℤ)))) ((eIso B _).hom (p.2 (-(e : ℤ))))))

theorem cupFn_single {A B D : AddCommGrpCat.{0}} (β : A →+ B →+ D) (d e : ℕ) (a : A) (b : B) :
    cupFn β d e (Pi.single (-(d : ℤ)) ((eIso A _).inv a), Pi.single (-(e : ℤ)) ((eIso B _).inv b))
      (-((d + e : ℕ) : ℤ)) = (eIso D _).inv (β a b) := by
  unfold cupFn
  rw [Pi.single_eq_same]
  dsimp only
  rw [Pi.single_eq_same, Pi.single_eq_same, Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]

/-- `leave_out d` parses the declaration `d` and discards it: `d` is neither checked nor added. -/
local macro "leave_out " command : command => `(section end)

leave_out
/-- Eilenberg–MacLane spaces in `N(Set)`: `Ω^∞ M = ∏ₙ Hⁿ(M)`, cup product from `β`. -/
def emSpaces : EilenbergMacLaneSpaces.{1, 1} (nerve Type) where
  omegaInfinity M := nerveEquiv.symm (coh.obj M)
  omegaInfinityMap f := hm (coh.map f)
  omegaInfinityMap_id M := by rw [coh.map_id]; exact hm_id _
  omegaInfinityMap_comp f g := by
    rw [coh.map_comp]
    exact (hm_comp (u := nerveEquiv.symm (coh.obj _)) (v := nerveEquiv.symm (coh.obj _))
      (w := nerveEquiv.symm (coh.obj _)) _ _).symm
  product := prodN
  cup β d e := hm (TypeCat.ofHom (cupFn β d e))
  cup_injective := @fun A B D β β' d e h => by
    have h2 : cupFn β d e = cupFn β' d e :=
      congrArg (fun φ : _ ⟶ _ => (φ : _ → _)) (hm_injective h)
    ext a b
    have h3 := congrFun (congrFun h2
      (Pi.single (-(d : ℤ)) ((eIso A _).inv a), Pi.single (-(e : ℤ)) ((eIso B _).inv b)))
      (-((d + e : ℕ) : ℤ))
    rw [cupFn_single, cupFn_single] at h3
    simpa using congrArg (eIso D _).hom h3
  cup_compr₂ β g d e := by
    refine (congrArg hm ?_).trans (hm_comp _ _).symm
    ext : 2
    funext p n
    change cupFn (β.compr₂ g.hom) d e p n =
      ((H n).map ((DerivedCategory.singleFunctor _ _).map g)) (cupFn β d e p n)
    unfold cupFn
    rw [Pi.apply_single (fun n x => ((H n).map ((DerivedCategory.singleFunctor _ _).map g)) x)
      (fun n => map_zero _), eIso_inv_nat]
    rfl
  cup_compl₂ := @fun A A' B B' D β a b d e => by
    change hm _ = hoProdMap prodN (hm _) (hm _) ≫ hm _
    erw [hoProdMap_hm, hm_comp]
    congr 1
    ext : 2
    funext p n
    change cupFn ((β.comp a.hom).compl₂ b.hom) d e p n =
      cupFn β d e (fun k => ((H k).map ((DerivedCategory.singleFunctor _ _).map a)) (p.1 k),
        fun k => ((H k).map ((DerivedCategory.singleFunctor _ _).map b)) (p.2 k)) n
    unfold cupFn
    dsimp only
    erw [eIso_hom_nat, eIso_hom_nat]
    rfl

instance (X : DerivedCategory AddCommGrpCat.{0}) : AddCommGroup (coh.obj X) :=
  inferInstanceAs (AddCommGroup (∀ n : ℤ, ((H n).obj X : Type)))

theorem coh_map_zero {X Y : DerivedCategory AddCommGrpCat.{0}} (x : coh.obj X) :
    coh.map (0 : X ⟶ Y) x = 0 := by
  funext n
  change ((H n).map 0) (x n) = 0
  rw [Functor.map_zero]
  rfl

theorem coh_map_apply_zero {X Y : DerivedCategory AddCommGrpCat.{0}} (f : X ⟶ Y) :
    coh.map f 0 = 0 := by
  funext n
  change ((H n).map f) 0 = 0
  exact map_zero _

theorem coh_single_subsingleton (X : AddCommGrpCat.{0}) [Subsingleton X] (k : ℤ) :
    Subsingleton (coh.obj ((DerivedCategory.singleFunctor AddCommGrpCat.{0} k).obj X)) := by
  have hS := (DerivedCategory.singleFunctor AddCommGrpCat.{0} k).map_isZero
    (AddCommGrpCat.isZero_of_subsingleton X)
  refine ⟨fun x y => funext fun n => ?_⟩
  have := AddCommGrpCat.subsingleton_of_isZero ((H n).map_isZero hS)
  exact Subsingleton.elim _ _

/-- `Hⁿ(Σ^{-k} HA) = 0` for `n ≠ k`. -/
theorem isZero_H_single (A : AddCommGrpCat.{0}) {k n : ℤ} (h : n ≠ k) :
    IsZero ((H n).obj ((DerivedCategory.singleFunctor AddCommGrpCat.{0} k).obj A)) :=
  (HomologicalComplex.isZero_single_obj_homology (c := ComplexShape.up ℤ) k A n h).of_iso
    ((H n).mapIso ((DerivedCategory.singleFunctorIsoCompQ AddCommGrpCat.{0} k).app A) ≪≫
      (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{0} n).app _)

/-- A map between single complexes in different degrees is zero on `∏ₙ Hⁿ`. -/
theorem coh_map_single_ne {A B : AddCommGrpCat.{0}} {k l : ℤ} (hkl : k ≠ l)
    (g : (DerivedCategory.singleFunctor AddCommGrpCat.{0} k).obj A ⟶
      (DerivedCategory.singleFunctor AddCommGrpCat.{0} l).obj B) (x : coh.obj _) :
    coh.map g x = 0 := by
  funext n
  change ((H n).map g) (x n) = 0
  by_cases hn : n = l
  · rw [(isZero_H_single A (hn ▸ hkl.symm : n ≠ k)).eq_of_src ((H n).map g) 0]
    rfl
  · rw [(isZero_H_single B hn).eq_of_tgt ((H n).map g) 0]
    rfl

section Lat

variable {p : ℕ}

instance : AddCommGrpCat.pontryaginDual.Additive :=
  inferInstanceAs (preadditiveYoneda.obj (AddCommGrpCat.of (AddCircle (1 : ℚ)))).Additive

/-- `M^∨ = Hom(M, ℤ)`. -/
abbrev dualOb (M : AddCommGrpCat.Lat p) : AddCommGrpCat.{0} :=
  AddCommGrpCat.of (Module.Dual ℤ M.obj)

/-- `M^* = Hom(M, ℚ/ℤ)`. -/
abbrev charOb (M : AddCommGrpCat.Lat p) : AddCommGrpCat.{0} :=
  AddCommGrpCat.pontryaginDual.obj (op M.obj)

/-- `Ω^∞ Σ² HM^∨`, as a set. -/
abbrev LL (M : AddCommGrpCat.Lat p) : Type :=
  coh.obj ((DerivedCategory.singleFunctor AddCommGrpCat.{0} (-((2 : ℕ) : ℤ))).obj (dualOb M))

/-- `Ω^∞ Σ HM^*`, as a set. -/
abbrev PP (M : AddCommGrpCat.Lat p) : Type :=
  coh.obj ((DerivedCategory.singleFunctor AddCommGrpCat.{0} (-((1 : ℕ) : ℤ))).obj (charOb M))

/-- `K(f^∨, 2)`. -/
abbrev Lmap {M N : AddCommGrpCat.Lat p} (f : M ⟶ N) : LL N ⟶ LL M :=
  coh.map ((DerivedCategory.singleFunctor _ _).map
    (AddCommGrpCat.ofHom f.hom.hom.toIntLinearMap.dualMap.toAddMonoidHom))

/-- `K(f^*, 1)`. -/
abbrev Pmap {M N : AddCommGrpCat.Lat p} (f : M ⟶ N) : PP N ⟶ PP M :=
  coh.map ((DerivedCategory.singleFunctor _ _).map (AddCommGrpCat.pontryaginDual.map f.hom.op))

theorem Lmap_id (M : AddCommGrpCat.Lat p) (x : LL M) : Lmap (𝟙 M) x = x := by
  have : AddCommGrpCat.ofHom (𝟙 M : M ⟶ M).hom.hom.toIntLinearMap.dualMap.toAddMonoidHom =
      𝟙 (dualOb M) := by ext; rfl
  rw [Lmap, this, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

theorem Lmap_comp {A B C : AddCommGrpCat.Lat p} (v : C ⟶ B) (u : B ⟶ A) (x : LL A) :
    Lmap (v ≫ u) x = Lmap v (Lmap u x) := by
  have : AddCommGrpCat.ofHom (v ≫ u).hom.hom.toIntLinearMap.dualMap.toAddMonoidHom =
      AddCommGrpCat.ofHom u.hom.hom.toIntLinearMap.dualMap.toAddMonoidHom ≫
        AddCommGrpCat.ofHom v.hom.hom.toIntLinearMap.dualMap.toAddMonoidHom := by ext; rfl
  rw [Lmap, this, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  rfl

theorem Lmap_zero {M N : AddCommGrpCat.Lat p} (f : M ⟶ N) (hf : f.hom = 0) (x : LL N) :
    Lmap f x = 0 := by
  have : AddCommGrpCat.ofHom f.hom.hom.toIntLinearMap.dualMap.toAddMonoidHom = 0 := by
    ext φ m
    simp [hf]
  rw [Lmap, this, CategoryTheory.Functor.map_zero]
  exact coh_map_zero x

theorem Pmap_id (M : AddCommGrpCat.Lat p) (y : PP M) : Pmap (𝟙 M) y = y := by
  rw [Pmap]
  erw [op_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

theorem Pmap_comp {A B C : AddCommGrpCat.Lat p} (v : C ⟶ B) (u : B ⟶ A) (y : PP A) :
    Pmap (v ≫ u) y = Pmap v (Pmap u y) := by
  rw [Pmap]
  erw [op_comp, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp]
  rfl

theorem Pmap_zero {M N : AddCommGrpCat.Lat p} (f : M ⟶ N) (hf : f.hom = 0) (y : PP N) :
    Pmap f y = 0 := by
  rw [Pmap, hf, op_zero, CategoryTheory.Functor.map_zero, CategoryTheory.Functor.map_zero]
  exact coh_map_zero y

theorem hom_eq_zero {B A : AddCommGrpCat.Lat p} (u : B ⟶ A)
    (hB : ¬ AddCommGroup.IsLattice B.obj) (hA : AddCommGroup.IsLattice A.obj) : u.hom = 0 := by
  have hfin : Finite B.obj := (B.property.resolve_left hB).1
  obtain ⟨r, ⟨e⟩⟩ := hA
  ext b
  have h1 : Nat.card B.obj • b = 0 := card_nsmul_eq_zero'
  apply e.injective
  funext i
  have h2 : Nat.card B.obj • (e (u.hom b)) i = 0 := by
    rw [← Pi.smul_apply, ← map_nsmul, ← map_nsmul, h1, map_zero, map_zero]
    rfl
  have hc : Nat.card B.obj ≠ 0 := Nat.card_pos.ne'
  simpa [hc] using h2

theorem subsingleton_of_both {M : AddCommGrpCat.Lat p} (h1 : AddCommGroup.IsLattice M.obj)
    (h2 : AddCommGrpCat.IsFinitePGroup p M.obj) : Subsingleton M.obj := by
  obtain ⟨r, ⟨e⟩⟩ := h1
  have := h2.1
  cases r with
  | zero => exact e.injective.subsingleton
  | succ r =>
    have : Infinite (Fin (r + 1) → ℤ) :=
      Infinite.of_injective (fun k : ℤ => fun _ : Fin (r + 1) => k) (fun a b h => congrFun h 0)
    have : Finite (Fin (r + 1) → ℤ) := Finite.of_equiv M.obj e.toEquiv
    exact (not_finite (Fin (r + 1) → ℤ)).elim

/-- The set attached to `M ∈ Lat(p)`: `Ω^∞Σ²HM^∨` on lattices, `Ω^∞ΣHM^*` otherwise. -/
abbrev FO (M : AddCommGrpCat.Lat p) : Type :=
  {_x : LL M // AddCommGroup.IsLattice M.obj} ⊕ {_y : PP M // ¬ AddCommGroup.IsLattice M.obj}

open Classical in
/-- The map attached to `f : M → N`: `K(f^∨, 2)`, `K(f^*, 1)`, or the base point. -/
def FM {M N : AddCommGrpCat.Lat p} (f : M ⟶ N) (z : FO N) : FO M :=
  Sum.elim
    (fun x => if h : AddCommGroup.IsLattice M.obj then Sum.inl ⟨Lmap f x.1, h⟩ else Sum.inr ⟨0, h⟩)
    (fun y => if h : AddCommGroup.IsLattice M.obj then Sum.inl ⟨0, h⟩ else Sum.inr ⟨Pmap f y.1, h⟩)
    z

theorem FM_id (M : AddCommGrpCat.Lat p) (x : FO M) : FM (𝟙 M) x = x := by
  rcases x with ⟨x, h⟩ | ⟨y, h⟩
  · simp only [FM, Sum.elim_inl, dif_pos h, Lmap_id]
  · simp only [FM, Sum.elim_inr, dif_neg h, Pmap_id]

theorem FM_comp {A B C : AddCommGrpCat.Lat p} (v : C ⟶ B) (u : B ⟶ A) (x : FO A) :
    FM (v ≫ u) x = FM v (FM u x) := by
  rcases x with ⟨x, hA⟩ | ⟨y, hA⟩ <;>
    by_cases hB : AddCommGroup.IsLattice B.obj <;> by_cases hC : AddCommGroup.IsLattice C.obj
  · simp only [FM, Sum.elim_inl, dif_pos hB, dif_pos hC, Lmap_comp]
  · simp only [FM, Sum.elim_inl, dif_pos hB, dif_neg hC]
  · have hu := hom_eq_zero u hB hA
    simp only [FM, Sum.elim_inl, Sum.elim_inr, dif_neg hB, dif_pos hC,
      Lmap_zero (v ≫ u) (by simp [hu])]
  · simp only [FM, Sum.elim_inl, Sum.elim_inr, dif_neg hB, dif_neg hC, coh_map_apply_zero]
  · simp only [FM, Sum.elim_inl, Sum.elim_inr, dif_pos hB, dif_pos hC, coh_map_apply_zero]
  · have hv := hom_eq_zero v hC hB
    simp only [FM, Sum.elim_inl, Sum.elim_inr, dif_pos hB, dif_neg hC,
      Pmap_zero (v ≫ u) (by simp [hv])]
  · simp only [FM, Sum.elim_inr, dif_neg hB, dif_pos hC]
  · simp only [FM, Sum.elim_inr, dif_neg hB, dif_neg hC, Pmap_comp]

/-- `M ↦ Ω^{∞-2}M^∨`, a functor `Lat(p)^op → Set`. -/
def dualizing (p : ℕ) : (AddCommGrpCat.Lat p)ᵒᵖ ⥤ Type where
  obj M := FO M.unop
  map f := TypeCat.ofHom (FM f.unop)
  map_id M := by ext : 2; funext x; exact FM_id _ x
  map_comp f g := by ext : 2; funext x; exact FM_comp g.unop f.unop x

/-- On a lattice, `F(M) ≃ Ω^∞Σ²HM^∨`. -/
def isoL (M : AddCommGrpCat.Lat p) (h : AddCommGroup.IsLattice M.obj) : FO M ≃ LL M where
  toFun := Sum.elim Subtype.val (fun y => absurd h y.2)
  invFun x := .inl ⟨x, h⟩
  left_inv := by
    rintro (⟨x, _⟩ | ⟨y, hy⟩)
    · rfl
    · exact absurd h hy
  right_inv _ := rfl

open Classical in
/-- On a finite `p`-group, `F(M) ≃ Ω^∞ΣHM^*`. -/
def isoP (M : AddCommGrpCat.Lat p) (h : AddCommGrpCat.IsFinitePGroup p M.obj) : FO M ≃ PP M where
  toFun := Sum.elim (fun _ => 0) Subtype.val
  invFun y := if hl : AddCommGroup.IsLattice M.obj then .inl ⟨0, hl⟩ else .inr ⟨y, hl⟩
  left_inv := by
    rintro (⟨x, hl⟩ | ⟨y, hl⟩)
    · have := subsingleton_of_both hl h
      have : Subsingleton (LL M) := coh_single_subsingleton _ _
      simp only [Sum.elim_inl, dif_pos hl]
      exact congrArg Sum.inl (Subtype.ext (Subsingleton.elim _ _))
    · simp only [Sum.elim_inr, dif_neg hl]
  right_inv y := by
    by_cases hl : AddCommGroup.IsLattice M.obj
    · have := subsingleton_of_both hl h
      have : Subsingleton (charOb M) := AddCommGrpCat.subsingleton_of_isZero
        (AddCommGrpCat.pontryaginDual.map_isZero (AddCommGrpCat.isZero_of_subsingleton M.obj).op)
      have : Subsingleton (PP M) := coh_single_subsingleton _ _
      exact Subsingleton.elim _ _
    · simp only [dif_neg hl, Sum.elim_inr]

end Lat

leave_out
/-- A degenerate dualizing functor `N(Lat(p)^op) → N(Set)`: `M ↦ ∏ₙ Hⁿ(Σ²HM^∨)` on lattices
and `∏ₙ Hⁿ(ΣHM^*)` on finite `p`-groups, the base point on maps between the two classes (on a
map from a lattice to a finite `p`-group this is `isoMixed_naturality`: the `Ext¹` class induces
zero on `∏ₙ Hⁿ`, its source and target being concentrated in degrees `-1` and `-2`). -/
def latDualizing (p : ℕ) : LatDualizing p (nerve Type) emSpaces where
  toMap := nerveMap (dualizing p)
  isoLattice M h := hmIso (isoL M h).toIso
  isoFinite M h := hmIso (isoP M h).toIso
  isoLattice_naturality := @fun M N f hM hN => by
    erw [homMk_edgeMk_map]
    change hm _ ≫ hm _ = hm _ ≫ hm _
    refine (hm_comp _ _).trans (Eq.trans ?_ (hm_comp _ _).symm)
    congr 1
    ext : 2
    funext x
    rcases x with ⟨x, h⟩ | ⟨y, h⟩
    · change (isoL M hM) (FM f (Sum.inl ⟨x, h⟩)) = Lmap f x
      simp only [FM, Sum.elim_inl, dif_pos hM]
      rfl
    · exact absurd hN h
  isoFinite_naturality := @fun M N f hM hN => by
    erw [homMk_edgeMk_map]
    change hm _ ≫ hm _ = hm _ ≫ hm _
    refine (hm_comp _ _).trans (Eq.trans ?_ (hm_comp _ _).symm)
    congr 1
    ext : 2
    funext x
    rcases x with ⟨x, h⟩ | ⟨y, h⟩
    · change (isoP M hM) (FM f (Sum.inl ⟨x, h⟩)) = Pmap f 0
      rw [coh_map_apply_zero]
      by_cases hl : AddCommGroup.IsLattice M.obj
      · simp only [FM, Sum.elim_inl, dif_pos hl]
        rfl
      · simp only [FM, Sum.elim_inl, dif_neg hl]
        rfl
    · change (isoP M hM) (FM f (Sum.inr ⟨y, h⟩)) = Pmap f y
      by_cases hl : AddCommGroup.IsLattice M.obj
      · have := subsingleton_of_both hl hM
        have hf : f.hom = 0 := by
          ext m
          rw [Subsingleton.elim m 0, map_zero, map_zero]
        erw [Pmap_zero f hf]
        simp only [FM, Sum.elim_inr, dif_pos hl]
        rfl
      · simp only [FM, Sum.elim_inr, dif_neg hl]
        rfl
  isoMixed_naturality := @fun L M f hL hM hS => by
    erw [homMk_edgeMk_map]
    change hm _ ≫ hm _ = hm _ ≫ hm _
    refine (hm_comp _ _).trans (Eq.trans ?_ (hm_comp _ _).symm)
    congr 1
    ext : 2
    funext x
    change (isoL L hL) (FM f x) = coh.map (AddCommGrpCat.mixedMap f.hom hS) ((isoP M hM) x)
    rw [coh_map_single_ne (by norm_num)]
    rcases x with ⟨x, h⟩ | ⟨y, h⟩
    · have : Subsingleton M.obj := subsingleton_of_both h hM
      have hf : f.hom = 0 := by
        ext m
        rw [Subsingleton.elim (f.hom.hom m) 0]
        rfl
      change (isoL L hL) (FM f (Sum.inl ⟨x, h⟩)) = 0
      simp only [FM, Sum.elim_inl, dif_pos hL]
      exact Lmap_zero f hf x
    · change (isoL L hL) (FM f (Sum.inr ⟨y, h⟩)) = 0
      simp only [FM, Sum.elim_inr, dif_pos hL]
      rfl

end HT.Witnesses.AlgebraicTopology.Chromatic.EilenbergMacLane
