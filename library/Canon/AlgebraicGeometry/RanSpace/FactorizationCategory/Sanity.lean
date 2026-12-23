import Canon.AlgebraicGeometry.RanSpace.FactorizationCategory
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

universe u

open CategoryTheory Limits MonoidalCategory Opposite
open scoped TensorProduct

namespace AlgebraicGeometry
namespace CommFactorizationAlgebra
variable {k P : Type u} [CommRing k] [DecidableEq P] (A : CommFactorizationAlgebra k P)

/-- Degenerate case: at `∅` (the fibre `Vect`, `A_∅ = k`) the unit is nonzero when `k ≠ 0`. -/
theorem qcohUnit_empty_nontrivial [Nontrivial k] : Nontrivial (A.qcohUnit ∅) :=
  (A.isInitial_empty.to (CommAlgCat.of k k)).hom.toRingHom.domain_nontrivial

/-- The unit is the structure sheaf: free of rank one on a generator. -/
theorem qcohUnit_free_rank_one (S : Finset P) :
    ∃ x : A.qcohUnit S, (∀ a : A.toFunctor.obj S, a • x = 0 ↔ a = 0) ∧
      ∀ y : A.qcohUnit S, ∃ a : A.toFunctor.obj S, a • x = y :=
  ⟨(1 : A.toFunctor.obj S), fun a => by
    change a * 1 = 0 ↔ a = 0
    rw [mul_one], fun y => ⟨y, @mul_one (A.toFunctor.obj S) _ y⟩⟩

/-- Unitality: the unit insertion along `S ⊆ T` sends the unit `O_S` to the unit `O_T`. -/
theorem qcohInsert_qcohUnit {S T : Finset P} (h : S ⊆ T) :
    Nonempty ((A.qcohInsert h).obj (A.qcohUnit S) ≅ A.qcohUnit T) :=
  ⟨(Functor.Monoidal.εIso
    (ModuleCat.extendScalars (A.toFunctor.map (homOfLE h)).hom.toRingHom)).symm⟩

/-- The external product is a product of both factors: `M ⊠ N = 0` when `N = 0`. -/
theorem qcohExtProd_isZero_of_isZero_right {S T : Finset P} (h : Disjoint S T)
    (M : ModuleCat.{u} (A.toFunctor.obj S)) {N : ModuleCat.{u} (A.toFunctor.obj T)}
    (hN : IsZero N) : IsZero ((A.qcohExtProd S T h).obj (M, N)) := by
  have : (A.qcohInsert (Finset.subset_union_right (s₁ := S) (s₂ := T))).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj.{u, u, u} _).isLeftAdjoint
  have hN' := Functor.map_isZero (A.qcohInsert (Finset.subset_union_right (s₁ := S) (s₂ := T))) hN
  have hT : IsZero ((A.qcohInsert (Finset.subset_union_left (s₁ := S) (s₂ := T))).obj M ⊗
      (A.qcohInsert (Finset.subset_union_right (s₁ := S) (s₂ := T))).obj N) := by
    refine (IsZero.iff_id_eq_zero _).mpr ?_
    rw [← MonoidalCategory.whiskerLeft_id, hN'.eq_of_src (𝟙 _) 0,
      MonoidalPreadditive.whiskerLeft_zero]
  exact hT

/-- Factorization of the unit: `O_S ⊠ O_T ≅ O_{S ∪ T}` for disjoint `S`, `T`. -/
theorem qcohExtProd_qcohUnit {S T : Finset P} (h : Disjoint S T) :
    Nonempty ((A.qcohExtProd S T h).obj (A.qcohUnit S, A.qcohUnit T) ≅ A.qcohUnit (S ∪ T)) := by
  obtain ⟨e₁⟩ := A.qcohInsert_qcohUnit (Finset.subset_union_left (s₂ := T))
  obtain ⟨e₂⟩ := A.qcohInsert_qcohUnit (Finset.subset_union_right (s₁ := S))
  exact ⟨(e₁ ⊗ᵢ e₂) ≪≫ λ_ (𝟙_ (ModuleCat.{u} (A.toFunctor.obj (S ∪ T))))⟩

end CommFactorizationAlgebra

namespace FactorizationIndAffineScheme
variable {k P : Type u} [CommRing k] [DecidableEq P] (L : FactorizationIndAffineScheme k P)
  (S : Finset P)

/-- A function vanishing on `L_{m,S}` vanishes on `L_{n,S} ⊆ L_{m,S}` (`n ≤ m`). -/
theorem restrictTo_eq_zero_of_le {n m : ℕ} (h : n ≤ m) (b : L.funcRing S)
    (hb : (L.restrictTo S m).hom b = 0) : (L.restrictTo S n).hom b = 0 := by
  change (limit.π (CommFactorizationAlgebra.towerAt L.tower S) (op n)).hom b = 0
  rw [← limit.w (CommFactorizationAlgebra.towerAt L.tower S) (homOfLE h).op]
  have e : (L.restrictTo S m).hom b =
      (0 : (CommFactorizationAlgebra.towerAt L.tower S).obj (op m)) := hb
  change ((CommFactorizationAlgebra.towerAt L.tower S).map (homOfLE h).op).hom
    ((L.restrictTo S m).hom b) = 0
  rw [e, map_zero]

/-- `QCoh^co(L)_S` is closed under arbitrary direct sums (it is `colim_n QCoh(L_{n,S})`, not the
union of the `QCoh(L_{n,S})`, which is not). -/
theorem qcohCo_directSum {ι : Type u} (M : ι → ModuleCat.{u} (L.funcRing S))
    (hM : ∀ i, L.qcohCo S (M i)) : L.qcohCo S (ModuleCat.of _ (DirectSum ι fun i => M i)) := by
  classical
  intro x
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0, fun b _ => smul_zero b⟩
  | of i m =>
    obtain ⟨n, hn⟩ := hM i m
    refine ⟨n, fun b hb => ?_⟩
    rw [← DirectSum.lof_eq_of (L.funcRing S), ← LinearMap.map_smul, hn b hb, map_zero]
  | add x y hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨n', hn'⟩ := hy
    refine ⟨max n n', fun b hb => ?_⟩
    rw [smul_add, hn b (L.restrictTo_eq_zero_of_le S (le_max_left n n') b hb),
      hn' b (L.restrictTo_eq_zero_of_le S (le_max_right n n') b hb), add_zero]

/-- Non-instance: the structure sheaf `O_{L_S}` lies in `QCoh^co(L)_S` only if `L_S` is already
the scheme `L_{n,S}` for some `n` (`B_S → 𝔅_{n,S}` injective). -/
theorem injective_of_qcohCo_funcRing (hO : L.qcohCo S (ModuleCat.of _ (L.funcRing S))) :
    ∃ n : ℕ, ∀ b : L.funcRing S, (L.restrictTo S n).hom b = 0 → b = 0 := by
  obtain ⟨n, hn⟩ := hO (1 : L.funcRing S)
  exact ⟨n, fun b hb => by simpa using hn b hb⟩

/-- The unit `ι_* O_{L^+}` has annihilator exactly the ideal `ker(B_S → 𝔅_{0,S})` of `L^+_S`. -/
theorem qcohCoUnit_annihilator (b : L.funcRing S) :
    (∀ y : (L.qcohCoUnit S).obj, b • y = 0) ↔ (L.restrictTo S 0).hom b = 0 := by
  constructor
  · intro hy
    have h1 : (L.restrictTo S 0).hom b * 1 = 0 := hy (1 : (L.tower.obj (op 0)).toFunctor.obj S)
    rwa [mul_one] at h1
  · intro hb y
    change (L.restrictTo S 0).hom b * (show (L.tower.obj (op 0)).toFunctor.obj S from y) = 0
    rw [hb, zero_mul]

/-- The unit `ι_* O_{L^+}` is cyclic over `B_S` (`ι` a closed embedding), so with the previous
proposition it is `B_S / ker(B_S → 𝔅_{0,S}) = 𝔅_{0,S}`. -/
theorem qcohCoUnit_cyclic :
    ∃ x : (L.qcohCoUnit S).obj, ∀ y : (L.qcohCoUnit S).obj, ∃ b : L.funcRing S, b • x = y := by
  refine ⟨(1 : (L.tower.obj (op 0)).toFunctor.obj S), fun y => ?_⟩
  let y' : (L.tower.obj (op 0)).toFunctor.obj S := y
  obtain ⟨b, hb⟩ := L.surjective 0 S y'
  refine ⟨b, ?_⟩
  change (L.restrictTo S 0).hom b * 1 = y'
  rw [mul_one]
  exact hb

/-- Degenerate case: if some `π_n : B_S → 𝔅_{n,S}` is injective (a constant tower, `L = L^+` a
scheme), every `B_S`-module lies in `QCoh^co(L)_S`, so `QCoh^co = QCoh`. -/
theorem qcohCo_of_injective (n : ℕ) (hn : Function.Injective (L.restrictTo S n).hom)
    (M : ModuleCat.{u} (L.funcRing S)) : L.qcohCo S M :=
  fun _ => ⟨n, fun b hb => by
    rw [hn (hb.trans (map_zero _).symm), zero_smul]⟩

attribute [local instance] moduleK isScalarTowerK smulCommClassK

/-- The component `(i_n)^! (i_n)_* N ≅ N`. -/
noncomputable def upperShriekPushforwardIso (n : ℕ)
    (N : ModuleCat.{u} ((L.tower.obj (op n)).toFunctor.obj S)) :
    (L.upperShriek S n).obj ((L.pushforward S n).obj N) ≅ N :=
  letI := L.torsionModule S n ((L.pushforward S n).obj N).obj
  LinearEquiv.toModuleIso
    { toFun := fun x => (x.1 : N)
      invFun := fun y => ⟨(y : ((L.pushforward S n).obj N).obj),
        (Submodule.mem_torsionBySet_iff _ _).mpr fun i =>
          (ModuleCat.restrictScalars.smul_def _ i.1 y).trans (by
            rw [show (L.restrictTo S n).hom.toRingHom i.1 = 0 from i.2, zero_smul]; rfl)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun c x => by
        obtain ⟨b, rfl⟩ := L.surjective n S c
        exact (congrArg Subtype.val (L.torsionAct_apply S n _ b x)).trans
          (ModuleCat.restrictScalars.smul_def _ b x.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- `(i_n)^! (i_n)_* ≅ 𝟭`: on a module over `𝔅_{n,S}` pushed forward to `L_S`, the
`ker π_n`-torsion is everything, with its `𝔅_{n,S}`-structure recovered through `π_n`. -/
theorem upperShriek_pushforward (n : ℕ) :
    Nonempty (L.pushforward S n ⋙ L.upperShriek S n ≅ 𝟭 _) :=
  ⟨NatIso.ofComponents (L.upperShriekPushforwardIso S n)
    fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)⟩

/-- The external product is a product of both factors: `M ⊠ N = 0` when `N = 0`. -/
theorem qcohCoExtProd_isZero_of_isZero_right {T : Finset P} (h : Disjoint S T)
    (M : (L.qcohCo S).FullSubcategory) {N : (L.qcohCo T).FullSubcategory} (hN : IsZero N.obj) :
    IsZero ((L.qcohCoExtProd T h).obj (M, N)).obj := by
  have := ModuleCat.subsingleton_of_isZero hN
  have hl : ∀ n, IsZero (L.extLevel T h n M.obj N.obj) := fun n => by
    have h0 : ∀ t : L.torsion S n M.obj ⊗[k] L.torsion T n N.obj, t = 0 := fun t =>
      TensorProduct.induction_on t rfl
        (fun x y => by rw [Subsingleton.elim y 0, TensorProduct.tmul_zero])
        fun a b ha hb => by rw [ha, hb, add_zero]
    have : Subsingleton (L.extLevel T h n M.obj N.obj) :=
      ⟨fun a b => (h0 a).trans (h0 b).symm⟩
    exact ModuleCat.isZero_of_subsingleton _
  have : IsZero (colimit (L.extDiagram T h M.obj N.obj)) :=
    (IsZero.iff_id_eq_zero _).mpr (colimit.hom_ext fun n => (hl n).eq_of_src _ _)
  exact this

/-- Every element of `ι_* O_{L^+}` is `ker π_n`-torsion. -/
theorem mem_torsion_qcohCoUnit (n : ℕ) (y : (L.qcohCoUnit S).obj) :
    y ∈ L.torsion S n (L.qcohCoUnit S).obj :=
  (Submodule.mem_torsionBySet_iff _ _).mpr fun i => by
    change (L.restrictTo S 0).hom i.1 * (show (L.tower.obj (op 0)).toFunctor.obj S from y) = 0
    rw [L.restrictTo_ker_mono S (Nat.zero_le n) i.2, zero_mul]

/-- An element of `ι_* O_{L^+}` as a function on `L^+_S`. -/
def unitVal (y : (L.qcohCoUnit S).obj) : (L.tower.obj (op 0)).toFunctor.obj S := y

/-- `𝔅_{0,S}` acts on `ι_* O_{L^+}` by multiplication. -/
theorem torsionAct_qcohCoUnit (a : (L.tower.obj (op 0)).toFunctor.obj S)
    (x : L.torsion S 0 (L.qcohCoUnit S).obj) :
    L.unitVal S (L.torsionAct S 0 _ a x).1 = a * L.unitVal S x.1 := by
  obtain ⟨b, rfl⟩ := L.surjective 0 S a
  exact congrArg (fun z => L.unitVal S z.1) (L.torsionAct_apply S 0 _ b x)

/-- The levels of `ι_* O_{L^+}` are all of it. -/
theorem torsionMap_qcohCoUnit_bijective {n m : ℕ} (hnm : n ≤ m) :
    Function.Bijective (L.torsionMap (𝟙 (L.qcohCoUnit S).obj) hnm) :=
  ⟨fun _ _ hxy => Subtype.ext (by have := congrArg Subtype.val hxy; exact this),
    fun y => ⟨⟨y.1, L.mem_torsion_qcohCoUnit S n y.1⟩, rfl⟩⟩

/-- The product `𝔅_{0,S} ⊗ 𝔅_{0,T} → 𝔅_{0,S ∪ T}` of the two unital maps. -/
noncomputable abbrev unitProd {T : Finset P} :
    (L.tower.obj (op 0)).toFunctor.obj S ⊗[k] (L.tower.obj (op 0)).toFunctor.obj T →ₐ[k]
      (L.tower.obj (op 0)).toFunctor.obj (S ∪ T) :=
  Algebra.TensorProduct.productMap
    ((L.tower.obj (op 0)).toFunctor.map (homOfLE (Finset.subset_union_left (s₂ := T)))).hom
    ((L.tower.obj (op 0)).toFunctor.map (homOfLE (Finset.subset_union_right (s₁ := S)))).hom

theorem unitProd_factMap {T : Finset P} (h : Disjoint S T)
    (z : (L.tower.obj (op 0)).toFunctor.obj (S ∪ T)) :
    L.unitProd S ((L.factMap T h 0).hom z) = z := by
  have e : L.factMap T h 0 ≫ CommAlgCat.ofHom (L.unitProd S (T := T)) = 𝟙 _ := by
    refine BinaryCofan.IsColimit.hom_ext ((L.tower.obj (op 0)).factorization S T h) ?_ ?_
    · change (L.tower.obj (op 0)).toFunctor.map (homOfLE (Finset.subset_union_left (s₂ := T))) ≫
        L.factMap T h 0 ≫ _ = _ ≫ 𝟙 _
      rw [reassoc_of% L.factMap_inl T h 0]
      ext a
      simp
    · change (L.tower.obj (op 0)).toFunctor.map (homOfLE (Finset.subset_union_right (s₁ := S))) ≫
        L.factMap T h 0 ≫ _ = _ ≫ 𝟙 _
      rw [reassoc_of% L.factMap_inr T h 0]
      ext a
      simp
  exact congrArg (fun f => f.hom z) e

theorem factMap_unitProd {T : Finset P} (h : Disjoint S T)
    (c : (L.tower.obj (op 0)).toFunctor.obj S ⊗[k] (L.tower.obj (op 0)).toFunctor.obj T) :
    (L.factMap T h 0).hom (L.unitProd S c) = c := by
  have hl := fun a => congrArg (fun f => f.hom a) (L.factMap_inl T h 0)
  have hr := fun a => congrArg (fun f => f.hom a) (L.factMap_inr T h 0)
  induction c using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul a a' =>
    rw [Algebra.TensorProduct.productMap_apply_tmul, map_mul]
    change (L.factMap T h 0).hom (_) * (L.factMap T h 0).hom (_) = _
    simp only at hl hr
    erw [hl a, hr a']
    simp
  | add c c' hc hc' => rw [map_add, map_add, hc, hc']

/-- `unitVal` on the torsion, `k`-linearly. -/
noncomputable def unitValₗ :
    L.torsion S 0 (L.qcohCoUnit S).obj →ₗ[k] (L.tower.obj (op 0)).toFunctor.obj S where
  toFun x := L.unitVal S x.1
  map_add' _ _ := rfl
  map_smul' r x := by
    change (L.restrictTo S 0).hom (algebraMap k _ r) * L.unitVal S x.1 = r • L.unitVal S x.1
    rw [AlgHom.commutes, Algebra.smul_def]

theorem unitValₗ_bijective : Function.Bijective (L.unitValₗ S) :=
  ⟨fun _ _ hxy => Subtype.ext hxy, fun y => ⟨⟨y, L.mem_torsion_qcohCoUnit S 0 y⟩, rfl⟩⟩

/-- The level-`0` term of `ι_* O_{L^+} ⊠ ι_* O_{L^+}` is `ι_* O_{L^+}`, as a function. -/
noncomputable def unitLevelMap {T : Finset P} :
    L.torsion S 0 (L.qcohCoUnit S).obj ⊗[k] L.torsion T 0 (L.qcohCoUnit T).obj →ₗ[k]
      (L.tower.obj (op 0)).toFunctor.obj (S ∪ T) :=
  (L.unitProd S).toLinearMap ∘ₗ TensorProduct.map (L.unitValₗ S) (L.unitValₗ T)

theorem unitLevelMap_tensorAct {T : Finset P} (c) (t) :
    L.unitLevelMap S (T := T) (L.tensorAct T 0 _ _ c t) =
      L.unitProd S c * L.unitLevelMap S t := by
  induction c using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, zero_mul]; rfl
  | add c c' hc hc' => rw [map_add, map_add, add_mul, LinearMap.add_apply, map_add, hc, hc']
  | tmul a a' =>
    rw [tensorAct_tmul]
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, mul_zero]
    | add t t' ht ht' => rw [map_add, map_add, map_add, mul_add, ht, ht']
    | tmul x y =>
      rw [TensorProduct.map_tmul]
      change L.unitProd S (L.unitVal S (L.torsionAct S 0 _ a x).1 ⊗ₜ
          L.unitVal T (L.torsionAct T 0 _ a' y).1) =
        L.unitProd S (a ⊗ₜ a') * L.unitProd S (L.unitVal S x.1 ⊗ₜ L.unitVal T y.1)
      rw [L.torsionAct_qcohCoUnit S, L.torsionAct_qcohCoUnit T, ← map_mul,
        Algebra.TensorProduct.tmul_mul_tmul]

theorem unitLevelMap_bijective {T : Finset P} (h : Disjoint S T) :
    Function.Bijective (L.unitLevelMap S (T := T)) := by
  have h1 : Function.Bijective (L.unitProd S (T := T)) :=
    ⟨fun x y hxy => by
      rw [← L.factMap_unitProd S h x, ← L.factMap_unitProd S h y, hxy],
      fun z => ⟨(L.factMap T h 0).hom z, L.unitProd_factMap S h z⟩⟩
  have h2 : Function.Bijective (TensorProduct.map (L.unitValₗ S) (L.unitValₗ T)) :=
    (TensorProduct.congr (LinearEquiv.ofBijective _ (L.unitValₗ_bijective S))
      (LinearEquiv.ofBijective _ (L.unitValₗ_bijective T))).bijective
  exact h1.comp h2

/-- Factorization of the unit: `ι_* O_{L^+_S} ⊠ ι_* O_{L^+_T} ≅ ι_* O_{L^+_{S ∪ T}}`. -/
theorem qcohCoExtProd_qcohCoUnit {T : Finset P} (h : Disjoint S T) :
    Nonempty ((L.qcohCoExtProd T h).obj (L.qcohCoUnit S, L.qcohCoUnit T) ≅
      L.qcohCoUnit (S ∪ T)) := by
  let D := L.extDiagram T h (L.qcohCoUnit S).obj (L.qcohCoUnit T).obj
  have hD : D.IsEventuallyConstantFrom 0 := fun j f =>
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (TensorProduct.congr
        (LinearEquiv.ofBijective _ (L.torsionMap_qcohCoUnit_bijective S (leOfHom f)))
        (LinearEquiv.ofBijective _ (L.torsionMap_qcohCoUnit_bijective T (leOfHom f)))).bijective
  have := hD.isIso_ι_of_isColimit (colimit.isColimit D)
  let σ : L.extLevel T h 0 (L.qcohCoUnit S).obj (L.qcohCoUnit T).obj →ₗ[L.funcRing (S ∪ T)]
      (L.qcohCoUnit (S ∪ T)).obj :=
    { toFun := fun t => L.unitLevelMap S t
      map_add' := map_add _
      map_smul' := fun b t => by
        change L.unitLevelMap S (L.tensorAct T 0 _ _
          ((L.factMap T h 0).hom ((L.restrictTo (S ∪ T) 0).hom b)) t) =
          (L.restrictTo (S ∪ T) 0).hom b * L.unitLevelMap S t
        exact (L.unitLevelMap_tensorAct S _ t).trans
          (congrArg (· * L.unitLevelMap S t) (L.unitProd_factMap S h _)) }
  exact ⟨(L.qcohCo (S ∪ T)).isoMk ((asIso ((colimit.cocone D).ι.app 0)).symm ≪≫
    (LinearEquiv.ofBijective σ (L.unitLevelMap_bijective S h)).toModuleIso)⟩

/-- Unitality: the unit insertion along `S ⊆ T` sends `ι_* O_{L^+_S}` to `ι_* O_{L^+_T}`. -/
theorem qcohCoInsert_qcohCoUnit {T : Finset P} (hST : S ⊆ T) :
    Nonempty ((L.qcohCoInsert hST).obj (L.qcohCoUnit S) ≅ L.qcohCoUnit T) := by
  obtain ⟨e⟩ := L.qcohCoExtProd_qcohCoUnit S (T := T \ S) Finset.disjoint_sdiff
  have key : ∀ {X : Finset P} (hX : X = T),
      Nonempty ((L.qcohCoTransport hX).obj (L.qcohCoUnit X) ≅ L.qcohCoUnit T) := by
    intro X hX
    subst hX
    exact ⟨Iso.refl _⟩
  obtain ⟨e'⟩ := key (Finset.union_sdiff_of_subset hST)
  exact ⟨(L.qcohCoTransport _).mapIso e ≪≫ e'⟩

end FactorizationIndAffineScheme

namespace LoopLine
variable (k : Type u) [CommRing k]

/-- Functions on the `n`-th term of the loop space `𝔸¹((t))`: `k[a_i : i ≥ -n]`, the coordinates
of Laurent series `∑_{i ≥ -n} a_i tⁱ` with a pole of order at most `n`. -/
abbrev Coord (n : ℕ) : Type u := MvPolynomial {i : ℤ // -(n : ℤ) ≤ i} k

/-- `k[a_i : i ≥ -a] → k[a_i : i ≥ -b]`, `a_i ↦ a_i` for `i ≥ -b` and `↦ 0` otherwise: for `b ≤ a`
the restriction along `L_b ⊆ L_a`, for `a ≤ b` the inclusion of polynomial rings. -/
noncomputable def trunc (a b : ℕ) : Coord k a →ₐ[k] Coord k b :=
  MvPolynomial.aeval fun i => if h : -(b : ℤ) ≤ i.1 then MvPolynomial.X ⟨i.1, h⟩ else 0

theorem trunc_self (a : ℕ) : trunc k a a = AlgHom.id k _ :=
  MvPolynomial.algHom_ext fun i => by simp [trunc, i.2]

theorem trunc_trunc {a b c : ℕ} (h : c ≤ b ∨ a ≤ b) :
    (trunc k b c).comp (trunc k a b) = trunc k a c := by
  refine MvPolynomial.algHom_ext fun i => ?_
  have hi := i.2
  by_cases hb : -(b : ℤ) ≤ i.1
  · simp [trunc, hb]
  · have hc : ¬ -(c : ℤ) ≤ i.1 := by omega
    simp [trunc, hb, hc]

/-- The tower `n ↦ k[a_i : i ≥ -n]` along the restrictions. -/
noncomputable def tower : ℕᵒᵖ ⥤ CommAlgCat.{u} k where
  obj n := CommAlgCat.of k (Coord k n.unop)
  map {n m} _ := CommAlgCat.ofHom (trunc k n.unop m.unop)
  map_id n := CommAlgCat.hom_ext (trunc_self k n.unop)
  map_comp _ g := CommAlgCat.hom_ext (trunc_trunc k (Or.inl (leOfHom g.unop))).symm

variable (P : Type u) [DecidableEq P]

/-- The loop space over the Ran space of `P`: at `S`, `∏_{x ∈ S} L(𝔸¹)`, i.e. the factorization
envelope `𝔅_{n,S} = ⨂_{x ∈ S} k[a_i^{(x)} : i ≥ -n]`. -/
noncomputable def ranTower : ℕᵒᵖ ⥤ CommFactorizationAlgebra k P :=
  Functor.pi' (fun _ : P => tower k) ⋙ factorizationEnvelope k P

/-- The section `𝔅_{n,S} → B_S`: the cone of inclusions (and restrictions) out of `𝔅_{n,S}`. -/
noncomputable def sectionCone (n : ℕ) (S : Finset P) :
    Cone (CommFactorizationAlgebra.towerAt (ranTower k P) S) where
  pt := (CommFactorizationAlgebra.towerAt (ranTower k P) S).obj (op n)
  π :=
    { app m := Limits.Sigma.map fun _ : S => CommAlgCat.ofHom (trunc k n m.unop)
      naturality m m' f := by
        change 𝟙 _ ≫ Limits.Sigma.map (fun _ : S => CommAlgCat.ofHom (trunc k n m'.unop)) =
          Limits.Sigma.map (fun _ : S => CommAlgCat.ofHom (trunc k n m.unop)) ≫
            Limits.Sigma.map (fun _ : S => CommAlgCat.ofHom (trunc k m.unop m'.unop))
        rw [Category.id_comp, Sigma.map_comp_map]
        congr 1
        funext x
        exact CommAlgCat.hom_ext (trunc_trunc k (Or.inl (leOfHom f.unop))).symm }

theorem sectionCone_π_self (n : ℕ) (S : Finset P) :
    (sectionCone k P n S).π.app (op n) = 𝟙 _ := by
  change Limits.Sigma.map (fun _ : S => CommAlgCat.ofHom (trunc k n n)) = 𝟙 _
  rw [trunc_self]
  exact Sigma.map_id

/-- The loop space `L(𝔸¹) = 𝔸¹((t))` over the Ran space of `P`, as a factorization ind-affine
scheme: the closed embeddings hold because each projection `B_S → 𝔅_{n,S}` has a section. -/
noncomputable def scheme : FactorizationIndAffineScheme k P where
  tower := ranTower k P
  surjective n S y := ⟨(limit.lift _ (sectionCone k P n S)).hom y, by
    change (limit.lift _ (sectionCone k P n S) ≫ limit.π _ (op n)).hom y = y
    rw [limit.lift_π, sectionCone_π_self]; rfl⟩

/-- Non-degeneracy: `L_n ⊊ L_{n+1}`, the restriction `k[a_i : i ≥ -n-1] → k[a_i : i ≥ -n]` kills
the coordinate `a_{-n-1}`, so the tower is not constant (`L` is not a scheme). -/
theorem trunc_succ_not_injective [Nontrivial k] (n : ℕ) :
    ¬ Function.Injective (trunc k (n + 1) n) := fun h =>
  MvPolynomial.X_ne_zero (R := k) (⟨-((n + 1 : ℕ) : ℤ), le_rfl⟩ : {i : ℤ // _}) <|
    h (by simp [trunc] : trunc k (n + 1) n (MvPolynomial.X ⟨-((n + 1 : ℕ) : ℤ), le_rfl⟩) =
      trunc k (n + 1) n 0)

end LoopLine

/-- The loop space `L(𝔸¹) = 𝔸¹((t)) = colim_n Spec ℚ[a_i : i ≥ -n]` over the (discrete) Ran space
of the affine line `𝔸¹_ℚ` (points `ℚ`), with `L^+ = 𝔸¹[[t]] = Spec ℚ[a_i : i ≥ 0]` and
`L_S = ∏_{x ∈ S} 𝔸¹((t_x))`: the horizontal loops `L_∇(Y)` of the jet `D`-scheme of `𝔸¹`.
See more: GLC II (Kac–Moody localization and the FLE), §4.3.6.
Catalogue: rt-def-factorization-category-qcoh-co. -/
noncomputable def loopAffineLine : FactorizationIndAffineScheme ℚ ℚ :=
  LoopLine.scheme ℚ ℚ

end AlgebraicGeometry
