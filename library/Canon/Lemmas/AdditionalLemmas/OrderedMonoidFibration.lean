import Canon.InfinityCat.SymmetricMonoidalFunctor
import Canon.InfinityCat.UnitAndTensor
import Canon.Lemmas.FoundationalLemmas.SiftedComplete.Fold
import Canon.Lemmas.InfinityCat.OrderedElementsLift
import Canon.Lemmas.InfinityCat.OrderedMonoidModule
import Canon.Lemmas.InfinityCat.UnderlyingMap
import Canon.Lemmas.SatakeTheory.NerveCartesian
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Data.ENat.Basic

/-!
# Monotone maps between ordered commutative monoids as functors

An ordered commutative monoid is a symmetric monoidal infinity-category: its elements are the
objects, there is one morphism from `x` to `y` if `x ≤ y`, and the tensor product is the
product.  A monotone map `φ` with `1 ≤ φ 1` and `φ x * φ y ≤ φ (x * y)` acts on families of
elements.  An edge `x ≤ x'` is coCartesian for `φ` if `x'` is the least of the elements `z ≥ x`
with `φ x' ≤ φ z`.

## Main results

* `AdditionalLemmas.OrderedMonoid.isSymmetricMonoidalFunctor_familyMap_iff`: when `φ` is a symmetric
  monoidal functor.
* `AdditionalLemmas.OrderedMonoid.isCoCartesianFibration_underlyingMap_iff`: when it is a coCartesian
  fibration.
* `AdditionalLemmas.OrderedMonoid.isCoCartesianEdge_tensor_iff`: when tensor products of coCartesian
  edges are coCartesian.
* `AdditionalLemmas.OrderedMonoid.positive`, `AdditionalLemmas.OrderedMonoid.square`: two examples on the
  natural numbers under multiplication.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace AdditionalLemmas.OrderedMonoid

open InfinityCat InfinityCat.OrderedMonoidModule

variable (G H : Type u) [CommMonoid G] [PartialOrder G] [MulLeftMono G] [CommMonoid H]
  [PartialOrder H] [MulLeftMono H]

/-- The symmetric monoidal infinity-category of an ordered commutative monoid: its objects are
the elements, there is one morphism from `x` to `y` if `x ≤ y`, and the tensor product is the
product. -/
noncomputable abbrev category : SymmetricMonoidalInfinityCategory.{u} :=
  ⟨nerve (OrderedElements (monoidFunctor G)), proj G,
    (isCommutativeModule G).isSymmetricMonoidal⟩

/-- Its underlying infinity-category is the nerve of the partial order. -/
noncomputable def underlyingIso : nerve G ≅ (underlying (category G).proj : SSet.{u}) :=
  pointIso G (monoidFunctor G) (FinPtd.of 1) (OrderIso.funUnique (Fin 1) G).symm

variable {G H} (φ : G →o H)

/-- The map of nerves of a monotone map. -/
abbrev nerveOf : nerve G ⟶ nerve H :=
  nerveMap φ.monotone.functor

omit [MulLeftMono G] in
/-- A monotone map that is lax for products of two elements is lax for finite products. -/
theorem prod_map_le (h₁ : 1 ≤ φ 1) (hφ : ∀ x y, φ x * φ y ≤ φ (x * y)) {ι : Type*}
    (s : Finset ι) (x : ι → G) : ∏ i ∈ s, φ (x i) ≤ φ (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h₁
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (mul_le_mul_right ih _).trans (hφ _ _)

/-- A lax monotone map, applied to the members of families. -/
def familyFunctor (h₁ : 1 ≤ φ 1) (hφ : ∀ x y, φ x * φ y ≤ φ (x * y)) :
    OrderedElements (monoidFunctor G) ⥤ OrderedElements (monoidFunctor H) :=
  OrderedElements.lift (monoidFunctor H) (OrderedElements.π (monoidFunctor G))
    (fun x i => φ (x.val i)) fun {x y} f (j : Fin y.base.card) =>
      (prod_map_le φ h₁ hφ {i | f.1 i = some j} x.val).trans (φ.monotone (f.2 j))

/-- The map of families of a lax monotone map. -/
abbrev familyMap (h₁ : 1 ≤ φ 1) (hφ : ∀ x y, φ x * φ y ≤ φ (x * y)) :
    (category G).total ⟶ (category H).total :=
  nerveMap (familyFunctor φ h₁ hφ)

variable (h₁ : 1 ≤ φ 1) (hφ : ∀ x y, φ x * φ y ≤ φ (x * y))

/-- The map of families is a map over pointed finite sets. -/
theorem familyMap_comp_proj : familyMap φ h₁ hφ ≫ (category H).proj = (category G).proj :=
  rfl

/-- It is a symmetric monoidal functor exactly if the monotone map is a homomorphism. -/
theorem isSymmetricMonoidalFunctor_familyMap_iff :
    (category G).IsSymmetricMonoidalFunctor (category H) (familyMap φ h₁ hφ) ↔
      φ 1 = 1 ∧ ∀ x y, φ (x * y) = φ x * φ y := by
  constructor
  · rintro ⟨-, h⟩
    have key {n : ℕ} (x : Fin n → G) : ∏ i, φ (x i) = φ (∏ i, x i) := by
      let a : OrderedElements (monoidFunctor G) := ⟨FinPtd.of n, x⟩
      let b : OrderedElements (monoidFunctor G) :=
        ⟨FinPtd.of 1, (monoidFunctor G).map (FinPtd.fold n) x⟩
      let f : a ⟶ b := ⟨FinPtd.fold n, le_rfl⟩
      have h' := h (ComposableArrows.mk₁ f) ((OrderedElements.isCoCartesianEdge_iff _ f).2 rfl)
      rw [nerveMap_app_mk₁] at h'
      have hf : (Finset.univ.filter fun i : Fin n => FinPtd.fold.{u} n i = some (0 : Fin 1)) =
          Finset.univ := Finset.filter_true_of_mem fun _ _ => rfl
      have h'' := congrFun ((OrderedElements.isCoCartesianEdge_iff _ _).1 h') (0 : Fin 1)
      change ∏ i with FinPtd.fold.{u} n i = some (0 : Fin 1), φ (x i) =
        φ (∏ i with FinPtd.fold.{u} n i = some (0 : Fin 1), x i) at h''
      rwa [hf] at h''
    refine ⟨?_, fun x y => ?_⟩
    · simpa using (key (n := 0) Fin.elim0).symm
    · simpa [Fin.prod_univ_two] using (key ![x, y]).symm
  · rintro ⟨h1, h2⟩
    refine ⟨rfl, fun e he => ?_⟩
    obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    have hf := (OrderedElements.isCoCartesianEdge_iff _ f).1 he
    rw [nerveMap_app_mk₁]
    refine (OrderedElements.isCoCartesianEdge_iff _ _).2 (funext fun (j : Fin y.base.card) => ?_)
    let ψ : G →* H := ⟨⟨φ, h1⟩, h2⟩
    exact (map_prod ψ x.val {i | f.1 i = some j}).symm.trans (congrArg φ (congrFun hf j))

/-! ### The underlying map -/

/-- The object of an element. -/
theorem underlyingIso_hom_app (x : G) :
    ((underlyingIso G).hom.app (op ⦋0⦌) (nerveEquiv.symm x : (nerve G) _⦋0⦌)).1 =
      ComposableArrows.mk₀ (⟨FinPtd.of 1, fun _ => x⟩ : OrderedElements (monoidFunctor G)) :=
  (congrArg Subtype.val (pointIso_app G (monoidFunctor G) (FinPtd.of 1) _ x)).trans
    (OrderedAction.fibrePt_val _)

/-- Between the underlying infinity-categories the map of families is the monotone map. -/
theorem underlyingIso_hom_comp :
    (underlyingIso G).hom ≫ underlyingMap (familyMap φ h₁ hφ) (familyMap_comp_proj φ h₁ hφ) =
      nerveOf φ ≫ (underlyingIso H).hom := by
  refine (cancel_mono (underlyingIso H).inv).1 (nerve_hom_ext_of_isThin fun v => ?_)
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective v
  refine congrArg ((underlyingIso H).inv.app (op ⦋0⦌)) (Subtype.ext ?_)
  have e : (nerveOf φ).app (op ⦋0⦌) (nerveEquiv.symm x : (nerve G) _⦋0⦌) =
      nerveEquiv.symm (φ x) := ComposableArrows.ext₀ rfl
  refine Eq.trans ?_ ((congrArg (fun w => ((underlyingIso H).hom.app (op ⦋0⦌) w).1) e).trans
    (underlyingIso_hom_app (φ x))).symm
  refine (congrArg ((familyMap φ h₁ hφ).app (op ⦋0⦌)) (underlyingIso_hom_app x)).trans ?_
  exact ComposableArrows.ext₀ rfl

/-- A tensor product takes the objects of two elements to the object of their product. -/
theorem app_of_isTensorProduct
    {T : (underlying (category G).proj : SSet.{u}) ⊗ (underlying (category G).proj : SSet.{u}) ⟶
      (underlying (category G).proj : SSet.{u})} (hT : (category G).IsTensorProduct T) (x y : G) :
    T.app (op ⦋0⦌) ((underlyingIso G).hom.app (op ⦋0⦌) (nerveEquiv.symm x : (nerve G) _⦋0⦌),
        (underlyingIso G).hom.app (op ⦋0⦌) (nerveEquiv.symm y : (nerve G) _⦋0⦌)) =
      (underlyingIso G).hom.app (op ⦋0⦌) (nerveEquiv.symm (x * y) : (nerve G) _⦋0⦌) := by
  obtain ⟨F, R, hF, hR, h⟩ := hT
  have pt (z : G) : (underlyingIso G).hom.app (op ⦋0⦌) (nerveEquiv.symm z : (nerve G) _⦋0⦌) =
      OrderedAction.fibrePt (monoidFunctor G) (FinPtd.of 1) fun _ => z :=
    pointIso_app G (monoidFunctor G) (FinPtd.of 1) _ z
  have hv := ConcreteCategory.congr_hom (NatTrans.congr_app
    (OrderedAction.eq_of_areNaturallyEquivalent h) (op ⦋0⦌))
    (OrderedAction.fibrePt (monoidFunctor G) (FinPtd.of 2) ![x, y])
  have hr (i : Fin 2) : (R i).app (op ⦋0⦌)
      (OrderedAction.fibrePt (monoidFunctor G) (FinPtd.of 2) ![x, y]) =
        OrderedAction.fibrePt (monoidFunctor G) (FinPtd.of 1) fun _ => ![x, y] i :=
    (OrderedAction.app_fibrePt (hR i) _).trans (congrArg (OrderedAction.fibrePt _ _)
      (funext fun j => by
        obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        exact map_rho G 2 i ![x, y]))
  have hf : F.app (op ⦋0⦌) (OrderedAction.fibrePt (monoidFunctor G) (FinPtd.of 2) ![x, y]) =
      OrderedAction.fibrePt (monoidFunctor G) (FinPtd.of 1) fun _ => x * y :=
    (OrderedAction.app_fibrePt hF _).trans (congrArg (OrderedAction.fibrePt _ _)
      (funext fun j => by
        obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        have hf : (Finset.univ.filter fun i : Fin 2 =>
            FinPtd.fold.{u} 2 i = some (0 : Fin 1)) = Finset.univ :=
          Finset.filter_true_of_mem fun _ _ => rfl
        change ∏ i with FinPtd.fold.{u} 2 i = some (0 : Fin 1), ![x, y] i = x * y
        rw [hf, Fin.prod_univ_two]
        rfl))
  refine Eq.trans ?_ ((hv.symm.trans hf).trans (pt (x * y)).symm)
  exact congrArg (T.app (op ⦋0⦌)) (Prod.ext ((pt x).trans (hr 0).symm) ((pt y).trans (hr 1).symm))

/-- The edge of the nerve from `x` to `y`, for `x ≤ y`. -/
abbrev edge {x y : G} (h : x ≤ y) : (nerve G) _⦋1⦌ :=
  ComposableArrows.mk₁ (homOfLE h)

/-- A tensor product takes the edges `x ≤ y` and `x' ≤ y'` to the edge `x * x' ≤ y * y'`. -/
theorem app_edge_of_isTensorProduct
    {T : (underlying (category G).proj : SSet.{u}) ⊗ (underlying (category G).proj : SSet.{u}) ⟶
      (underlying (category G).proj : SSet.{u})} (hT : (category G).IsTensorProduct T)
    {x y x' y' : G} (h : x ≤ y) (h' : x' ≤ y') :
    T.app (op ⦋1⦌) ((underlyingIso G).hom.app (op ⦋1⦌) (edge h),
        (underlyingIso G).hom.app (op ⦋1⦌) (edge h')) =
      (underlyingIso G).hom.app (op ⦋1⦌) (edge (mul_le_mul' h h')) := by
  let T' : nerve G ⊗ nerve G ⟶ nerve G :=
    ((underlyingIso G).hom ⊗ₘ (underlyingIso G).hom) ≫ T ≫ (underlyingIso G).inv
  have hv (a b : G) : T'.app (op ⦋0⦌) (nerveEquiv.symm a, nerveEquiv.symm b) =
      nerveEquiv.symm (a * b) :=
    (congrArg ((underlyingIso G).inv.app (op ⦋0⦌)) (app_of_isTensorProduct hT a b)).trans
      ((underlyingIso G).hom_inv_id_app_apply (op ⦋0⦌) _)
  have key : T'.app (op ⦋1⦌) (edge h, edge h') = edge (mul_le_mul' h h') := by
    have hs : (nerve G).δ 1 (T'.app (op ⦋1⦌) (edge h, edge h')) = nerveEquiv.symm (x * x') := by
      refine (δ_naturality_apply T' 1
        ((edge h, edge h') : (nerve G ⊗ nerve G : SSet.{u}) _⦋1⦌)).symm.trans ?_
      refine Eq.trans (congrArg (T'.app (op ⦋0⦌)) ?_) (hv x x')
      exact Prod.ext (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)
    have ht : (nerve G).δ 0 (T'.app (op ⦋1⦌) (edge h, edge h')) = nerveEquiv.symm (y * y') := by
      refine (δ_naturality_apply T' 0
        ((edge h, edge h') : (nerve G ⊗ nerve G : SSet.{u}) _⦋1⦌)).symm.trans ?_
      refine Eq.trans (congrArg (T'.app (op ⦋0⦌)) ?_) (hv y y')
      exact Prod.ext (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)
    exact ComposableArrows.ext₁ (congrArg (fun s : ComposableArrows G 0 => s.obj 0) hs)
      (congrArg (fun s : ComposableArrows G 0 => s.obj 0) ht) (Subsingleton.elim _ _)
  exact ((underlyingIso G).inv_hom_id_app_apply (op ⦋1⦌) _).symm.trans
    (congrArg ((underlyingIso G).hom.app (op ⦋1⦌)) key)

/-! ### CoCartesian edges -/

omit [CommMonoid G] [MulLeftMono G] [CommMonoid H] [MulLeftMono H] in
/-- The edge from `x` to `x'` is coCartesian for a monotone map `φ` if `x'` is the least element
over `x` whose image is at least `φ x'`. -/
theorem isCoCartesianEdge_nerveOf_iff {x x' : G} (h : x ≤ x') :
    IsCoCartesianEdge (nerveOf φ) (edge h) ↔ ∀ z, x ≤ z → φ x' ≤ φ z → x' ≤ z := by
  refine (isCoCartesianEdge_nerveMap_mk₁_iff _ _).trans ⟨fun H z hz hz' => ?_, fun H z g w _ => ?_⟩
  · obtain ⟨k, -, -⟩ := H (z := z) (homOfLE hz) (homOfLE hz') (Subsingleton.elim _ _)
    exact k.le
  · exact ⟨homOfLE (H z g.le w.le), ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      fun _ _ => Subsingleton.elim _ _⟩

/-- The same for the map of families, between the underlying infinity-categories. -/
theorem isCoCartesianEdge_underlyingMap_iff {x x' : G} (h : x ≤ x') :
    IsCoCartesianEdge (underlyingMap (familyMap φ h₁ hφ) (familyMap_comp_proj φ h₁ hφ))
        ((underlyingIso G).hom.app (op ⦋1⦌) (edge h)) ↔
      ∀ z, x ≤ z → φ x' ≤ φ z → x' ≤ z :=
  (SatakeTheory.isCoCartesianEdge_iff_of_iso _ (underlyingIso H) (underlyingIso_hom_comp φ h₁ hφ)
    _).trans (isCoCartesianEdge_nerveOf_iff φ h)

/-- The map of families is a coCartesian fibration between the underlying infinity-categories
exactly if over each `x` and for each `y ≥ φ x` there is a least `x'` with `y ≤ φ x'`, and
`φ x' = y`. -/
theorem isCoCartesianFibration_underlyingMap_iff :
    IsCoCartesianFibration
        (underlyingMap (familyMap φ h₁ hφ) (familyMap_comp_proj φ h₁ hφ)) ↔
      ∀ x y, φ x ≤ y → ∃ x', φ x' = y ∧ IsLeast {z | x ≤ z ∧ y ≤ φ z} x' := by
  have sq := underlyingIso_hom_comp φ h₁ hφ
  have hiff : IsCoCartesianFibration
      (underlyingMap (familyMap φ h₁ hφ) (familyMap_comp_proj φ h₁ hφ)) ↔
        IsCoCartesianFibration (nerveOf φ) :=
    ⟨IsCoCartesianFibration.of_isPullback (.of_horiz_isIso ⟨sq⟩),
      IsCoCartesianFibration.of_isPullback (.of_horiz_isIso
        ⟨inv_comp_of_hom_comp (underlyingIso G) (underlyingIso H) sq⟩)⟩
  refine hiff.trans ⟨fun H x y hxy => ?_, fun H => ⟨innerFibration_nerveMap _, fun v f hf => ?_⟩⟩
  · obtain ⟨e, he, hp, hco⟩ := H.2 (nerveEquiv.symm x) (edge hxy) (ComposableArrows.ext₀ rfl)
    obtain ⟨x₁, x', h, rfl⟩ := ComposableArrows.mk₁_surjective e
    obtain rfl : x₁ = x := congrArg (fun s : ComposableArrows G 0 => s.obj 0) he
    obtain rfl : φ x' = y := congrArg (fun s : ComposableArrows _ 1 => s.obj 1) hp
    exact ⟨x', rfl, ⟨h.le, le_rfl⟩, fun z hz =>
      (isCoCartesianEdge_nerveOf_iff φ h.le).1 hco z hz.1 hz.2⟩
  · obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective v
    obtain ⟨y₁, y, h, rfl⟩ := ComposableArrows.mk₁_surjective f
    obtain rfl : y₁ = φ x := congrArg (fun s : ComposableArrows _ 0 => s.obj 0) hf
    obtain ⟨x', rfl, hx', hmin⟩ := H x y h.le
    exact ⟨edge hx'.1, ComposableArrows.ext₀ rfl,
      ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _),
      (isCoCartesianEdge_nerveOf_iff φ hx'.1).2 fun z hz hz' => hmin ⟨hz, hz'⟩⟩

/-- The edge from `x` to `x'` is coCartesian if `x'` is a least element. -/
theorem isCoCartesianEdge_iff_isLeast {x x' : G} (h : x ≤ x') :
    IsCoCartesianEdge (underlyingMap (familyMap φ h₁ hφ) (familyMap_comp_proj φ h₁ hφ))
        ((underlyingIso G).hom.app (op ⦋1⦌) (edge h)) ↔
      IsLeast {z | x ≤ z ∧ φ x' ≤ φ z} x' :=
  (isCoCartesianEdge_underlyingMap_iff φ h₁ hφ h).trans
    ⟨fun H => ⟨⟨h, le_rfl⟩, fun z hz => H z hz.1 hz.2⟩, fun H _ hz hz' => H.2 ⟨hz, hz'⟩⟩

/-- Tensor products of coCartesian edges are coCartesian exactly if products of the pairs
`x ≤ x'`, where `x'` is the least element over `x` with image at least `φ x'`, are such pairs. -/
theorem isCoCartesianEdge_tensor_iff :
    (∀ T, (category G).IsTensorProduct T → ∀ e e',
      IsCoCartesianEdge (underlyingMap (familyMap φ h₁ hφ) (familyMap_comp_proj φ h₁ hφ)) e →
      IsCoCartesianEdge (underlyingMap (familyMap φ h₁ hφ) (familyMap_comp_proj φ h₁ hφ)) e' →
      IsCoCartesianEdge (underlyingMap (familyMap φ h₁ hφ) (familyMap_comp_proj φ h₁ hφ))
        (T.app (op ⦋1⦌) (e, e'))) ↔
      ∀ x x' y y', IsLeast {z | x ≤ z ∧ φ x' ≤ φ z} x' → IsLeast {z | y ≤ z ∧ φ y' ≤ φ z} y' →
        IsLeast {z | x * y ≤ z ∧ φ (x' * y') ≤ φ z} (x' * y') := by
  have hco {x x' : G} (h : x ≤ x') := isCoCartesianEdge_iff_isLeast φ h₁ hφ h
  constructor
  · intro H x x' y y' hx hy
    obtain ⟨T, hT⟩ := FoundationalLemmas.exists_isTensorProduct (category G)
    have := H T hT _ _ ((hco hx.1.1).2 hx) ((hco hy.1.1).2 hy)
    rw [app_edge_of_isTensorProduct hT] at this
    exact (hco _).1 this
  · intro H T hT e e' he he'
    obtain ⟨e, rfl⟩ : ∃ e₀, (underlyingIso G).hom.app (op ⦋1⦌) e₀ = e :=
      ⟨_, (underlyingIso G).inv_hom_id_app_apply (op ⦋1⦌) e⟩
    obtain ⟨e', rfl⟩ : ∃ e₀, (underlyingIso G).hom.app (op ⦋1⦌) e₀ = e' :=
      ⟨_, (underlyingIso G).inv_hom_id_app_apply (op ⦋1⦌) e'⟩
    obtain ⟨x, x', f, rfl⟩ := ComposableArrows.mk₁_surjective e
    obtain ⟨y, y', f', rfl⟩ := ComposableArrows.mk₁_surjective e'
    have := (hco (mul_le_mul' f.le f'.le)).2 (H x x' y y' ((hco f.le).1 he) ((hco f'.le).1 he'))
    rwa [← app_edge_of_isTensorProduct hT] at this

/-! ### Examples -/

/-- The truth values under conjunction are an ordered commutative monoid. -/
instance mulLeftMono_bool : MulLeftMono Bool :=
  ⟨fun a b c h => by revert a b c; decide⟩

/-- The truth value that says whether a natural number is positive. -/
def positive : ℕ →o Bool where
  toFun n := decide (0 < n)
  monotone' m n h := by
    by_cases hm : 0 < m
    · simp [hm, hm.trans_le h]
    · simp [hm]

/-- The order of the truth values of positivity. -/
theorem positive_le_iff {m n : ℕ} : positive m ≤ positive n ↔ (0 < m → 0 < n) := by
  change decide (0 < m) ≤ decide (0 < n) ↔ _
  cases m <;> cases n <;> simp

/-- A product is positive if both factors are. -/
theorem positive_mul (m n : ℕ) : positive (m * n) = positive m * positive n := by
  change decide (0 < m * n) = (decide (0 < m) && decide (0 < n))
  simp [Nat.pos_iff_ne_zero]

/-- Positivity is a symmetric monoidal functor from the natural numbers under multiplication to
the truth values under conjunction. -/
theorem isSymmetricMonoidalFunctor_positive :
    (category ℕ).IsSymmetricMonoidalFunctor (category Bool)
      (familyMap positive le_rfl fun m n => (positive_mul m n).ge) :=
  (isSymmetricMonoidalFunctor_familyMap_iff _ _ _).2 ⟨rfl, positive_mul⟩

/-- It is a coCartesian fibration: `1` is the least positive number. -/
theorem isCoCartesianFibration_positive :
    IsCoCartesianFibration (underlyingMap _ isSymmetricMonoidalFunctor_positive.1) := by
  refine (isCoCartesianFibration_underlyingMap_iff positive _ _).2 fun n b h => ?_
  cases b with
  | false => exact ⟨n, le_bot_iff.1 h, ⟨le_rfl, bot_le⟩, fun m hm => hm.1⟩
  | true =>
    have key (m : ℕ) : true ≤ positive m ↔ 1 ≤ m := by
      change true ≤ decide (0 < m) ↔ 0 < m
      cases m <;> simp
    have h' : true ≤ positive (max n 1) := (key _).2 (le_max_right _ _)
    exact ⟨max n 1, le_antisymm le_top h', ⟨le_max_left _ _, h'⟩,
      fun m hm => max_le hm.1 ((key m).1 hm.2)⟩

/-- Squaring, on the natural numbers. -/
def square : ℕ →o ℕ :=
  ⟨fun n => n ^ 2, fun _ _ h => Nat.pow_le_pow_left h 2⟩

/-- Squares are multiplicative. -/
theorem square_mul (m n : ℕ) : square (m * n) = square m * square n :=
  mul_pow m n 2

/-- Squaring is a symmetric monoidal functor from the natural numbers under multiplication to
themselves. -/
theorem isSymmetricMonoidalFunctor_square :
    (category ℕ).IsSymmetricMonoidalFunctor (category ℕ)
      (familyMap square le_rfl fun m n => (square_mul m n).ge) :=
  (isSymmetricMonoidalFunctor_familyMap_iff _ _ _).2 ⟨rfl, square_mul⟩

/-- All edges are coCartesian for squaring, so tensor products of coCartesian edges are. -/
theorem isCoCartesianEdge_square (e : (underlying (category ℕ).proj : SSet.{0}) _⦋1⦌) :
    IsCoCartesianEdge (underlyingMap _ isSymmetricMonoidalFunctor_square.1) e := by
  obtain ⟨e, rfl⟩ : ∃ e₀, (underlyingIso ℕ).hom.app (op ⦋1⦌) e₀ = e :=
    ⟨_, (underlyingIso ℕ).inv_hom_id_app_apply (op ⦋1⦌) e⟩
  obtain ⟨x, x', f, rfl⟩ := ComposableArrows.mk₁_surjective e
  exact (isCoCartesianEdge_underlyingMap_iff square _ _ f.le).2 fun z _ hz =>
    (Nat.pow_le_pow_iff_left two_ne_zero).1 hz

/-- The constant map to infinity, from the natural numbers to the extended natural numbers, is
a coCartesian fibration. -/
theorem isCoCartesianFibration_top :
    IsCoCartesianFibration (underlyingMap _
      (familyMap_comp_proj (OrderHom.const ℕ (⊤ : ℕ∞)) le_top fun _ _ => le_top)) :=
  (isCoCartesianFibration_underlyingMap_iff _ _ _).2 fun x _ hy =>
    ⟨x, (top_le_iff.1 hy).symm, ⟨le_rfl, le_top⟩, fun _ hz => hz.1⟩

/-- For the constant map to infinity tensor products of coCartesian edges are coCartesian. -/
theorem isCoCartesianEdge_tensor_top (T) (hT : (category ℕ).IsTensorProduct T) (e e')
    (he : IsCoCartesianEdge (underlyingMap _
      (familyMap_comp_proj (OrderHom.const ℕ (⊤ : ℕ∞)) le_top fun _ _ => le_top)) e)
    (he' : IsCoCartesianEdge (underlyingMap _
      (familyMap_comp_proj (OrderHom.const ℕ (⊤ : ℕ∞)) le_top fun _ _ => le_top)) e') :
    IsCoCartesianEdge (underlyingMap _
      (familyMap_comp_proj (OrderHom.const ℕ (⊤ : ℕ∞)) le_top fun _ _ => le_top))
      (T.app (op ⦋1⦌) (e, e')) := by
  refine (isCoCartesianEdge_tensor_iff _ _ _).2 (fun x x' y y' hx hy => ?_) T hT e e' he he'
  obtain rfl : x' = x := le_antisymm (hx.2 ⟨le_rfl, le_rfl⟩) hx.1.1
  obtain rfl : y' = y := le_antisymm (hy.2 ⟨le_rfl, le_rfl⟩) hy.1.1
  exact ⟨⟨le_rfl, le_rfl⟩, fun _ hz => hz.1⟩

end AdditionalLemmas.OrderedMonoid
