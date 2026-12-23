import Canon.AlgebraicTopology.Spectrum.PowerOperation.Cyclic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Canon.Lemmas.SSet.FunctorComplexVertex

universe u

noncomputable section

open CategoryTheory Limits Opposite Simplicial
open scoped TensorProduct

namespace PowerOperationCyclicSanity

/-- Characterisation: `g ∈ C_p` sends `v₁ ⊗ ⋯ ⊗ v_p` to `v_{g⁻¹(1)} ⊗ ⋯ ⊗ v_{g⁻¹(p)}`.
Catalogue: ht-con-cyclic-power-operation. -/
theorem cyclicPower_tprod (k V : Type) [CommRing k] [AddCommGroup V] [Module k V] (p : ℕ)
    (g : FinPointed.cyclicGroup.{0} p) (f : Fin p → V) :
    Representation.cyclicPower k V p g (PiTensorProduct.tprod k f) =
      PiTensorProduct.tprod k fun i => f ((FinPointed.cyclicRotation p g).symm i) :=
  PiTensorProduct.reindex_tprod _ _

/-- Degenerate case `p = 1`: `V^{⊗1}` with the trivial group `C_1` acting trivially.
Catalogue: ht-con-cyclic-power-operation. -/
theorem cyclicPower_one (k V : Type) [CommRing k] [AddCommGroup V] [Module k V]
    (g : FinPointed.cyclicGroup.{0} 1) :
    Representation.cyclicPower k V 1 g = LinearMap.id := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
  rw [LinearMap.compMultilinearMap_apply, cyclicPower_tprod, LinearMap.compMultilinearMap_apply,
    LinearMap.id_apply]
  exact congrArg (PiTensorProduct.tprod k) (funext fun i => congrArg f (Subsingleton.elim _ _))

/-- The generator `finRotate 2` of `C_2`. -/
def swapGen : FinPointed.cyclicGroup.{0} 2 := ULift.up ⟨finRotate 2, Subgroup.mem_zpowers _⟩

/-- Non-instance of the trivial action: the generator of `C_2` does not fix `e₀ ⊗ e₁` in
`(ℤ²)^{⊗2}` (the product of the `(i, i)` coordinates is `1` on `e₀ ⊗ e₁`, `0` on `e₁ ⊗ e₀`).
Catalogue: ht-con-cyclic-power-operation. -/
theorem cyclicPower_swap_ne :
    Representation.cyclicPower ℤ (Fin 2 → ℤ) 2 swapGen
        (PiTensorProduct.tprod ℤ ![Pi.single 0 1, Pi.single 1 1]) ≠
      PiTensorProduct.tprod ℤ ![Pi.single 0 1, Pi.single 1 1] := by
  intro h
  rw [cyclicPower_tprod] at h
  have h0 : (FinPointed.cyclicRotation 2 swapGen).symm 0 = 1 :=
    (Equiv.symm_apply_eq _).2 (by show (0 : Fin 2) = finRotate 2 1; rw [finRotate_apply]; rfl)
  have h1 : (FinPointed.cyclicRotation 2 swapGen).symm 1 = 0 :=
    (Equiv.symm_apply_eq _).2 (by show (1 : Fin 2) = finRotate 2 0; rw [finRotate_apply]; rfl)
  have := congrArg (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℤ (Fin 2) ℤ).compLinearMap
    fun i => LinearMap.proj i)) h
  simp only [Fin.isValue, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    LinearMap.coe_proj, Function.eval, Matrix.cons_val', Pi.single_apply, Matrix.cons_val_fin_one,
    MultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_two, ↓reduceIte, zero_ne_one, h0,
    Matrix.cons_val_one, one_ne_zero, h1, Matrix.cons_val_zero, mul_zero, Nat.succ_eq_add_one,
    Nat.reduceAdd, mul_one] at this

open TopPair in
/-- The identity stable operation `E → E` of degree `0`. -/
def idOperation (E : CohomologyTheory.{u}) : StableOperation E E 0 where
  φ q k h P x := (eqToHom (congrArg (fun m => (E.A m).obj (op P)) (by omega : q = k))).hom x
  natural q k h P Q f x := by
    obtain rfl : q = k := by omega
    rfl
  comm_δ q k h h' P x := by
    obtain rfl : q = k := by omega
    rfl

open TopPair in
/-- Degenerate case `p = 1`: the identity of `E` is a stable Adams operation `ψ¹` (for any
invertible `β ∈ E⁻²(∗)`).
Catalogue: ht-con-adams-operation-2. -/
theorem nonempty_stableAdamsOperation_one (E : MultiplicativeCohomologyTheory.{u})
    (β : (incl.op ⋙ E.A (-2)).obj (op (TopCat.of PUnit)))
    (hβ : ∃ β' : (incl.op ⋙ E.A 2).obj (op (TopCat.of PUnit)),
      E.mul _ (by omega : (-2 : ℤ) + 2 = 0) β β' = E.one _ ∧
        E.mul _ (by omega : (2 : ℤ) + -2 = 0) β' β = E.one _) :
    Nonempty (StableAdamsOperation E E 1 β β) :=
  ⟨{ ψ := idOperation E.toCohomologyTheory
     bijective_nsmul := fun n P =>
       ⟨fun a b h => by simpa only [one_smul] using h, fun b => ⟨b, one_smul ℕ b⟩⟩
     map_one := fun X => rfl
     map_mul := fun X n m l h x y => rfl
     map_bott := (one_smul ℕ β).symm
     isUnit_bottE := hβ
     isUnit_bottF := hβ }⟩

open TopPair in
/-- Non-instance: the identity is not the `p`-th stable Adams operation when `pβ ≠ β`.
Catalogue: ht-con-adams-operation-2. -/
theorem idOperation_ne_stableAdamsOperation (E : MultiplicativeCohomologyTheory.{u})
    (β : (incl.op ⋙ E.A (-2)).obj (op (TopCat.of PUnit))) (p : ℕ) (hβ : p • β ≠ β)
    (A : StableAdamsOperation E E p β β) : A.ψ ≠ idOperation E.toCohomologyTheory := by
  intro hA
  have h := A.map_bott
  rw [hA] at h
  exact hβ h.symm

open TopPair in
/-- The zero theory (every group `0`, so `1 = 0`). -/
def zeroTheory : MultiplicativeCohomologyTheory.{0} where
  A := fun _ => (Functor.const _).obj (AddCommGrpCat.of PUnit.{1})
  δ := fun _ => { app := fun _ => AddCommGrpCat.ofHom 0, naturality := fun _ _ _ => rfl }
  homotopy := by intros; rfl
  exact_left := fun _ _ _ => ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  exact_mid := fun _ _ _ => ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  exact_right := fun _ _ _ => ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  weakEquiv := fun _ _ _ _ _ => inferInstanceAs (IsIso (𝟙 (AddCommGrpCat.of PUnit.{1})))
  excision := fun _ _ _ _ _ => inferInstanceAs (IsIso (𝟙 (AddCommGrpCat.of PUnit.{1})))
  additive := fun _ _ _ => ⟨fun _ _ _ => rfl, fun _ => ⟨0, rfl⟩⟩
  mul := fun _ _ _ _ _ => 0
  one := fun _ => 0
  one_mul := by intros; rfl
  mul_one := by intros; rfl
  mul_assoc := by intros; rfl
  mul_comm := by intros; rfl
  map_mul := by intros; rfl
  map_one := by intros; rfl

/-- Degenerate witness: the identity of the zero theory is a stable Adams operation `ψ²` with
`β = 0`, invertible since `1 = 0` (every group is `0`, so every law holds trivially).
Catalogue: ht-con-adams-operation-2. -/
def stableAdamsOperationZero : StableAdamsOperation zeroTheory zeroTheory 2 0 0 where
  ψ := idOperation zeroTheory.toCohomologyTheory
  bijective_nsmul _ _ := ⟨fun _ _ _ => rfl, fun b => ⟨b, rfl⟩⟩
  map_one _ := rfl
  map_mul _ _ _ _ _ _ _ := rfl
  map_bott := rfl
  isUnit_bottE := ⟨0, rfl, rfl⟩
  isUnit_bottF := ⟨0, rfl, rfl⟩

variable (V : Type 1) [Category.{0} V] [MonoidalCategory V] [SymmetricCategory V]
  {G : Type} [Group G] (H : Subgroup G)
  [((Functor.whiskeringLeft (SingleObj H) (SingleObj G) (CommMon V)).obj
    (SingleObj.mapHom H G H.subtype)).IsRightAdjoint]

/-- Characterisation: maps `N_H^G A ⟶ B` in `Comm^G` are maps `A ⟶ i_H^* B` in `Comm^H`.
Catalogue: ht-def-norm-functor-2. -/
theorem equivariantNorm_homEquiv (A : SingleObj H ⥤ CommMon V) (B : SingleObj G ⥤ CommMon V) :
    Nonempty (((CommMon.equivariantNorm V H).obj A ⟶ B) ≃ (A ⟶ ((Functor.whiskeringLeft
      (SingleObj H) (SingleObj G) (CommMon V)).obj (SingleObj.mapHom H G H.subtype)).obj B)) :=
  ⟨(Adjunction.ofIsRightAdjoint _).homEquiv A B⟩

/-- Degenerate case `H = G`: restriction along `B⊤ ⟶ BG` is an equivalence, so
`i_G^* ∘ N_G^G ≅ 𝟭` (the unit of `N_G^G ⊣ i_G^*` is invertible).
Catalogue: ht-def-norm-functor-2. -/
theorem equivariantNorm_top
    [((Functor.whiskeringLeft (SingleObj (⊤ : Subgroup G)) (SingleObj G) (CommMon V)).obj
      (SingleObj.mapHom (⊤ : Subgroup G) G (⊤ : Subgroup G).subtype)).IsRightAdjoint] :
    Nonempty (CommMon.equivariantNorm V (⊤ : Subgroup G) ⋙
      (Functor.whiskeringLeft (SingleObj (⊤ : Subgroup G)) (SingleObj G) (CommMon V)).obj
        (SingleObj.mapHom (⊤ : Subgroup G) G (⊤ : Subgroup G).subtype) ≅ 𝟭 _) := by
  have hJ : (SingleObj.mapHom (⊤ : Subgroup G) G (⊤ : Subgroup G).subtype).IsEquivalence :=
    { faithful := ⟨fun h => Subtype.ext h⟩
      full := ⟨fun f => ⟨⟨f, Subgroup.mem_top f⟩, rfl⟩⟩
      essSurj := ⟨fun _ => ⟨SingleObj.star _, ⟨Iso.refl _⟩⟩⟩ }
  have hR : ((Functor.whiskeringLeft (SingleObj (⊤ : Subgroup G)) (SingleObj G) (CommMon V)).obj
      (SingleObj.mapHom (⊤ : Subgroup G) G (⊤ : Subgroup G).subtype)).IsEquivalence :=
    (Equivalence.congrLeft (E := CommMon V)
      (SingleObj.mapHom (⊤ : Subgroup G) G (⊤ : Subgroup G).subtype).asEquivalence.symm
        ).isEquivalence_functor
  have adj := Adjunction.ofIsRightAdjoint
    ((Functor.whiskeringLeft (SingleObj (⊤ : Subgroup G)) (SingleObj G) (CommMon V)).obj
      (SingleObj.mapHom (⊤ : Subgroup G) G (⊤ : Subgroup G).subtype))
  have := adj.isEquivalence_left_of_isEquivalence_right
  exact ⟨(asIso adj.unit).symm⟩

/-- Characterisation: the norm of an initial `H`-commutative monoid (the unit) is initial.
Catalogue: ht-def-norm-functor-2. -/
theorem equivariantNorm_isInitial {A : SingleObj H ⥤ CommMon V} (hA : IsInitial A) :
    Nonempty (IsInitial ((CommMon.equivariantNorm V H).obj A)) :=
  ⟨IsInitial.ofUniqueHom (fun B => ((Adjunction.ofIsRightAdjoint _).homEquiv A B).symm (hA.to _))
    fun B _ => (((Adjunction.ofIsRightAdjoint _).homEquiv A B).symm_apply_eq.2
      (hA.hom_ext _ _)).symm⟩

section ShiftedSuspension

open MonoidalCategory CartesianMonoidalCategory MonoidalClosed SSet

variable {D : Type u} [SmallCategory D]

/-- A constant map takes every vertex to the given vertex. -/
theorem const_app_zero {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (const y : X ⟶ Y).app _ x = y := by
  change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from by ext i; fin_cases i; rfl]
  exact Functor.map_id_apply Y _ y

/-- Maps into a nerve agreeing on vertices and on edges are equal (the nerve is strict
Segal). -/
theorem nerve_hom_ext {S : SSet.{u}} {f g : S ⟶ nerve D}
    (h₀ : ∀ x : S _⦋0⦌, f.app _ x = g.app _ x) (h₁ : ∀ x : S _⦋1⦌, f.app _ x = g.app _ x) :
    f = g := by
  ext d x
  induction d using Opposite.rec with | op d => ?_
  induction d using SimplexCategory.rec with | _ m => ?_
  cases m with
  | zero => exact h₀ x
  | succ m =>
    apply (Nerve.strictSegal D).spineInjective
    apply SSet.Path.ext'
    intro k
    change (nerve D).map (SimplexCategory.mkOfSucc k).op (f.app _ x) =
      (nerve D).map (SimplexCategory.mkOfSucc k).op (g.app _ x)
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, h₁]

/-- A vertex of `Δ[1]` is `0` or `1`. -/
theorem stdSimplex_one_vertex (a : (Δ[1] : SSet.{u}) _⦋0⦌) :
    a = stdSimplex.obj₀Equiv.symm 0 ∨ a = stdSimplex.obj₀Equiv.symm 1 := by
  rw [← stdSimplex.obj₀Equiv.symm_apply_apply a]
  generalize stdSimplex.obj₀Equiv a = k
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- An edge of `Δ[1]` ending at `0` is the degenerate edge at `0`. -/
theorem stdSimplex_one_edge_of_δ_zero {a : (Δ[1] : SSet.{u}) _⦋1⦌}
    (h : (Δ[1] : SSet.{u}).δ 0 a = stdSimplex.obj₀Equiv.symm 0) (b : (Δ[1] : SSet.{u}) _⦋1⦌) :
    a = (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u}) ⟶ Δ[1]).app _ b := by
  have h1 : a 1 = 0 := congrArg (fun v : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ v 0) h
  have h0 : a 0 ≤ a 1 := (stdSimplex.objEquiv a).toOrderHom.monotone (by decide)
  ext i : 1
  fin_cases i
  · change a 0 = 0
    rw [h1] at h0
    exact le_antisymm h0 (Fin.zero_le _)
  · exact h1

/-- Simplices of a mapping space are determined by their image in `X^{Δ¹}`. -/
theorem homSpace_ext {X : SSet.{u}} {a b : X _⦋0⦌} {n : SimplexCategory}
    {y y' : (homSpace X a b).obj (op n)}
    (h : (pullback.fst _ _ : homSpace X a b ⟶ _).app _ y =
      (pullback.fst _ _ : homSpace X a b ⟶ _).app _ y') : y = y' := by
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · exact (SSet.yonedaEquiv_symm_comp _ _).trans
      ((congrArg SSet.yonedaEquiv.symm h).trans (SSet.yonedaEquiv_symm_comp _ _).symm)
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- A simplex of `Hom_X(a, b)`, read as a map `Δ¹ × Δⁿ ⟶ X`, is constant at `a` over `0`
and at `b` over `1`. -/
theorem homSpace_ends {X : SSet.{u}} {a b : X _⦋0⦌} {n : SimplexCategory}
    (y : (homSpace X a b).obj (op n)) :
    lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
        uncurry (SSet.yonedaEquiv.symm ((pullback.fst _ _ : homSpace X a b ⟶ _).app _ y)) =
      const a ∧
    lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
        uncurry (SSet.yonedaEquiv.symm ((pullback.fst _ _ : homSpace X a b ⟶ _).app _ y)) =
      const b := by
  unfold homSpace at y
  have hw := SSet.yonedaEquiv.symm y ≫= pullback.condition
  have h0 := hw =≫ fst _ _
  have h1 := hw =≫ snd _ _
  simp only [Category.assoc, lift_fst, lift_snd, comp_const] at h0 h1
  rw [← SSet.yonedaEquiv_symm_comp]
  constructor
  · rw [uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp, ← h0, comp_lift_assoc, comp_const,
      Category.comp_id, comp_lift_assoc, comp_const]
  · rw [uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp, ← h1, comp_lift_assoc, comp_const,
      Category.comp_id, comp_lift_assoc, comp_const]

/-- An edge `a → b` gives a vertex of `Hom_X(a, b)`. -/
theorem nonempty_homSpace_of_edge {X : SSet.{u}} {a b : X _⦋0⦌} (e : X _⦋1⦌) (h1 : X.δ 1 e = a)
    (h0 : X.δ 0 e = b) : Nonempty ((homSpace X a b) _⦋0⦌) := by
  have key : ∀ v : (Δ[1] : SSet.{u}) _⦋0⦌,
      lift (const v) (curry (fst _ Δ[0] ≫ SSet.yonedaEquiv.symm e)) ≫ (ihom.ev Δ[1]).app X =
        const ((SSet.yonedaEquiv.symm e).app _ v) := fun v ↦ by
    rw [← Category.id_comp (curry _), ← lift_whiskerLeft_assoc, ← uncurry_eq, uncurry_curry,
      lift_fst_assoc, const_comp]
  have ha : (SSet.yonedaEquiv.symm e).app _ (stdSimplex.obj₀Equiv.symm 0) = a := by
    rw [← h1]
    change X.map (stdSimplex.objEquiv (stdSimplex.obj₀Equiv.{u}.symm 0)).op e =
      X.map (SimplexCategory.δ 1).op e
    refine congrArg (fun φ : ⦋0⦌ ⟶ ⦋1⦌ ↦ X.map φ.op e) ?_
    ext i
    fin_cases i
    rfl
  have hb : (SSet.yonedaEquiv.symm e).app _ (stdSimplex.obj₀Equiv.symm 1) = b := by
    rw [← h0]
    change X.map (stdSimplex.objEquiv (stdSimplex.obj₀Equiv.{u}.symm 1)).op e =
      X.map (SimplexCategory.δ 0).op e
    refine congrArg (fun φ : ⦋0⦌ ⟶ ⦋1⦌ ↦ X.map φ.op e) ?_
    ext i
    fin_cases i
    rfl
  unfold homSpace
  refine ⟨SSet.yonedaEquiv (pullback.lift (curry (fst _ Δ[0] ≫ SSet.yonedaEquiv.symm e))
    (𝟙 Δ[0]) ?_)⟩
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp only [Category.assoc, lift_fst, Category.id_comp, comp_lift_assoc, comp_const,
      Category.comp_id]
    rw [key, ha]
  · simp only [Category.assoc, lift_snd, Category.id_comp, comp_lift_assoc, comp_const,
      Category.comp_id]
    rw [key, hb]

/-- A simplicial set with at most one simplex in each degree and a vertex is terminal. -/
def isTerminalOfSubsingleton {Y : SSet.{u}} (hs : ∀ n, Subsingleton (Y.obj n))
    (y₀ : Y _⦋0⦌) : IsTerminal Y :=
  IsTerminal.ofUniqueHom
    (fun _ ↦ { app n := ↾fun _ ↦ Y.map (SimplexCategory.const n.unop ⦋0⦌ 0).op y₀
               naturality _ _ _ := by
                 ext
                 exact (hs _).elim _ _ })
    (fun _ _ ↦ by
      ext n z
      exact (hs n).elim _ _)

/-- The map from a terminal simplicial set to the point is a trivial fibration. -/
theorem trivialFibrations_toUnit_of_isTerminal {Y : SSet.{u}} (hY : IsTerminal Y) :
    trivialFibrations (toUnit Y) := by
  have : IsIso (toUnit Y) :=
    ⟨⟨hY.from _, hY.hom_ext _ _, CartesianMonoidalCategory.toUnit_unique _ _⟩⟩
  exact MorphismProperty.rlp_of_isIso _ _

/-- An edge of `Δ[1]` starting at `1` is the degenerate edge at `1`. -/
theorem stdSimplex_one_edge_of_δ_one {a : (Δ[1] : SSet.{u}) _⦋1⦌}
    (h : (Δ[1] : SSet.{u}).δ 1 a = stdSimplex.obj₀Equiv.symm 1) (b : (Δ[1] : SSet.{u}) _⦋1⦌) :
    a = (const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u}) ⟶ Δ[1]).app _ b := by
  have h0 : a 0 = 1 := congrArg (fun v : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ v 0) h
  have h1 : a 0 ≤ a 1 := (stdSimplex.objEquiv a).toOrderHom.monotone (by decide)
  ext i : 1
  fin_cases i
  · change a 0 = 1
    exact h0
  · change a 1 = 1
    rw [h0] at h1
    exact le_antisymm (Fin.le_last _) h1

/-- Two edges of a nerve with the same ends `a`, `b` are equal when `a ⟶ b` has at most
one element. -/
theorem nerve_edge_eq_of_subsingleton {a b : D} [Subsingleton (a ⟶ b)]
    {x y : (nerve D) _⦋1⦌}
    (hx₁ : (nerve D).δ 1 x = ComposableArrows.mk₀ a)
    (hy₁ : (nerve D).δ 1 y = ComposableArrows.mk₀ a)
    (hx₀ : (nerve D).δ 0 x = ComposableArrows.mk₀ b)
    (hy₀ : (nerve D).δ 0 y = ComposableArrows.mk₀ b) : x = y := by
  obtain ⟨a₁, b₁, f, rfl⟩ := ComposableArrows.mk₁_surjective x
  obtain ⟨a₂, b₂, f', rfl⟩ := ComposableArrows.mk₁_surjective y
  have ha₁ : a₁ = a := congrArg (fun F : ComposableArrows D 0 ↦ F.obj 0) hx₁
  have ha₂ : a₂ = a := congrArg (fun F : ComposableArrows D 0 ↦ F.obj 0) hy₁
  have hb₁ : b₁ = b := congrArg (fun F : ComposableArrows D 0 ↦ F.obj 0) hx₀
  have hb₂ : b₂ = b := congrArg (fun F : ComposableArrows D 0 ↦ F.obj 0) hy₀
  subst ha₁ ha₂ hb₁ hb₂
  rw [Subsingleton.elim f f']

/-- Two maps `Δ¹ × S ⟶ N(D)`, constant at `a` over `0` and at `b` over `1`, are equal when
`a ⟶ b` has at most one element. -/
theorem nerve_hom_ext_of_subsingleton {S : SSet.{u}} {a b : D} [Subsingleton (a ⟶ b)]
    {f g : Δ[1] ⊗ S ⟶ nerve D}
    (hf₀ : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 S) ≫ f =
      const (ComposableArrows.mk₀ a))
    (hg₀ : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 S) ≫ g =
      const (ComposableArrows.mk₀ a))
    (hf₁ : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 S) ≫ f =
      const (ComposableArrows.mk₀ b))
    (hg₁ : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 S) ≫ g =
      const (ComposableArrows.mk₀ b)) : f = g := by
  have hv : ∀ (k : Fin 2) (s : S _⦋0⦌), ((stdSimplex.obj₀Equiv.symm k, s) : (Δ[1] ⊗ S) _⦋0⦌) =
      (lift (const (stdSimplex.obj₀Equiv.symm k)) (𝟙 S)).app _ s := fun k s ↦ by
    change _ = ((const (stdSimplex.obj₀Equiv.symm k) : S ⟶ Δ[1]).app _ s, s)
    rw [const_app_zero]
  have h₀ : ∀ x : (Δ[1] ⊗ S) _⦋0⦌, f.app _ x = g.app _ x := by
    rintro ⟨e, s⟩
    rcases stdSimplex_one_vertex e with rfl | rfl
    · rw [hv, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hf₀,
        ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← hg₀]
    · rw [hv, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hf₁,
        ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← hg₁]
  refine nerve_hom_ext h₀ ?_
  rintro ⟨e, s⟩
  have hδ : ∀ (i k : Fin 2) (c : (nerve D) _⦋0⦌) (φ : Δ[1] ⊗ S ⟶ nerve D),
      lift (const (stdSimplex.obj₀Equiv.symm k)) (𝟙 S) ≫ φ = const c →
      (Δ[1] : SSet.{u}).δ i e = stdSimplex.obj₀Equiv.symm k →
      (nerve D).δ i (φ.app _ (e, s)) = c := fun i k c φ hφ he ↦ by
    refine (NatTrans.naturality_apply φ (SimplexCategory.δ (n := 0) i).op
      ((e, s) : (Δ[1] ⊗ S) _⦋1⦌)).symm.trans ?_
    change φ.app _ ((Δ[1] : SSet.{u}).δ i e, S.δ i s) = _
    rw [he, hv, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hφ]
    exact const_app_zero (X := S) (Y := nerve D) c _
  rcases stdSimplex_one_vertex ((Δ[1] : SSet.{u}).δ 0 e) with h0 | h0
  · have he : ((e, s) : (Δ[1] ⊗ S) _⦋1⦌) =
        (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 S)).app _ s := by
      change _ = ((const (stdSimplex.obj₀Equiv.symm 0) : S ⟶ Δ[1]).app _ s, s)
      rw [stdSimplex_one_edge_of_δ_zero h0 (stdSimplex.const 1 0 _)]
      rfl
    rw [he, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hf₀,
      ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← hg₀]
  rcases stdSimplex_one_vertex ((Δ[1] : SSet.{u}).δ 1 e) with h1 | h1
  · exact nerve_edge_eq_of_subsingleton (hδ 1 0 _ f hf₀ h1) (hδ 1 0 _ g hg₀ h1)
      (hδ 0 1 _ f hf₁ h0) (hδ 0 1 _ g hg₁ h0)
  · have he : ((e, s) : (Δ[1] ⊗ S) _⦋1⦌) =
        (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 S)).app _ s := by
      change _ = ((const (stdSimplex.obj₀Equiv.symm 1) : S ⟶ Δ[1]).app _ s, s)
      rw [stdSimplex_one_edge_of_δ_one h1 (stdSimplex.const 1 0 _)]
      rfl
    rw [he, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hf₁,
      ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← hg₁]

/-- `Map_{N(D)}(a, b)` is contractible when `a ⟶ b` has exactly one element. -/
theorem trivialFibrations_homSpace_nerve {a b : D} (φ : a ⟶ b) [Subsingleton (a ⟶ b)] :
    trivialFibrations (toUnit (homSpace (nerve D) (ComposableArrows.mk₀ a)
      (ComposableArrows.mk₀ b))) := by
  have e1 : (nerve D).δ 1 (ComposableArrows.mk₁ φ) = ComposableArrows.mk₀ a :=
    ComposableArrows.ext₀ (F := ((nerve D).δ 1 (ComposableArrows.mk₁ φ) :
      ComposableArrows D 0)) (G := ComposableArrows.mk₀ a) rfl
  have e0 : (nerve D).δ 0 (ComposableArrows.mk₁ φ) = ComposableArrows.mk₀ b :=
    ComposableArrows.ext₀ (F := ((nerve D).δ 0 (ComposableArrows.mk₁ φ) :
      ComposableArrows D 0)) (G := ComposableArrows.mk₀ b) rfl
  refine trivialFibrations_toUnit_of_isTerminal (isTerminalOfSubsingleton (fun d ↦ ?_)
    (nonempty_homSpace_of_edge _ e1 e0).some)
  induction d using Opposite.rec with | op n => ?_
  refine ⟨fun y y' ↦ homSpace_ext (SSet.yonedaEquiv.symm.injective (uncurry_injective ?_))⟩
  exact nerve_hom_ext_of_subsingleton (homSpace_ends y).1 (homSpace_ends y').1
    (homSpace_ends y).2 (homSpace_ends y').2

/-- A zero object of `D` is a zero vertex of `N(D)`. -/
theorem isZeroVertex_nerve {z : D} (hz : IsZero z) :
    IsZeroVertex (nerve D) (ComposableArrows.mk₀ z) := by
  have hw : ∀ w : (nerve D) _⦋0⦌, w = ComposableArrows.mk₀ (w.obj 0) := fun w ↦
    ComposableArrows.ext₀ (F := (w : ComposableArrows D 0))
      (G := ComposableArrows.mk₀ (w.obj 0)) rfl
  refine ⟨fun w ↦ ?_, fun w ↦ ?_⟩
  · rw [hw w]
    have : Subsingleton (z ⟶ w.obj 0) := ⟨hz.eq_of_src⟩
    exact trivialFibrations_homSpace_nerve (hz.to_ _)
  · rw [hw w]
    have : Subsingleton (w.obj 0 ⟶ z) := ⟨hz.eq_of_tgt⟩
    exact trivialFibrations_homSpace_nerve (hz.from_ _)

/-- Evaluating the vertex of a diagram `p` at `v` is `p(v)`. -/
theorem evalAt_diagramVertex {K X : SSet.{u}} (p : K ⟶ X) (v : K _⦋0⦌) :
    (evalAt X v).app _ (diagramVertex p) = p.app _ v := by
  have key : lift (const v) (curry (fst K Δ[0] ≫ p)) ≫ (ihom.ev K).app X = const (p.app _ v) := by
    rw [← Category.id_comp (curry _), ← lift_whiskerLeft_assoc, ← uncurry_eq, uncurry_curry,
      lift_fst_assoc, const_comp]
  rw [diagramVertex, evalAt, ← SSet.yonedaEquiv_comp, comp_lift_assoc, comp_const,
    Category.comp_id, key]
  exact const_app_zero (X := Δ[0]) _ (SSet.yonedaEquiv (𝟙 _))

/-- Segal's category `Γᵒᵖ` of finite pointed sets `⟨n⟩ = {0, 1, …, n}` (base point `0`),
skeletal: one object for each `n`. -/
structure SegalGamma : Type where
  card : ℕ

namespace SegalGamma

/-- A pointed map `⟨a⟩ ⟶ ⟨b⟩`. -/
@[ext]
structure Hom (a b : SegalGamma) : Type where
  toFun : Fin (a.card + 1) → Fin (b.card + 1)
  map_zero : toFun 0 = 0

instance : Category SegalGamma where
  Hom := Hom
  id a := ⟨id, rfl⟩
  comp f g := ⟨g.toFun ∘ f.toFun, by simp only [Function.comp_apply, f.map_zero, g.map_zero]⟩

@[ext]
theorem hom_ext {a b : SegalGamma} {f g : a ⟶ b} (h : f.toFun = g.toFun) : f = g := Hom.ext h

/-- The zero object `⟨0⟩ = {0}`. -/
abbrev zero : SegalGamma := ⟨0⟩

theorem eq_zero_of_card (k : Fin (zero.card + 1)) : k = 0 := Subsingleton.elim (α := Fin 1) _ _

instance (b : SegalGamma) : Subsingleton (zero ⟶ b) :=
  ⟨fun f g => hom_ext (funext fun k => by
    rw [eq_zero_of_card k, f.map_zero, g.map_zero])⟩

instance (a : SegalGamma) : Subsingleton (a ⟶ zero) :=
  ⟨fun f g => hom_ext (funext fun k => by
    rw [eq_zero_of_card (f.toFun k), eq_zero_of_card (g.toFun k)])⟩

/-- The map out of `⟨0⟩`. -/
def fromZero (b : SegalGamma) : zero ⟶ b := ⟨fun _ => 0, rfl⟩

/-- The map to `⟨0⟩`. -/
def toZero (a : SegalGamma) : a ⟶ zero := ⟨fun _ => 0, rfl⟩

instance (b : SegalGamma) : Unique (zero ⟶ b) := ⟨⟨fromZero b⟩, fun _ => Subsingleton.elim _ _⟩

instance (a : SegalGamma) : Unique (a ⟶ zero) := ⟨⟨toZero a⟩, fun _ => Subsingleton.elim _ _⟩

end SegalGamma

theorem isZero_segalGammaZero : IsZero SegalGamma.zero :=
  ⟨fun _ ↦ ⟨inferInstance⟩, fun _ ↦ ⟨inferInstance⟩⟩

/-- The level of `Σ̃^{∞-n}⟨1⟩` at `p`: `1` at `(n, n)`, `0` elsewhere. -/
def sigmaOneCard (n : ℤ) (p : ULift.{0} (ℤ × ℤ)) : ℕ := if p.down = (n, n) then 1 else 0

def sigmaOne (n : ℤ) : ULift.{0} (ℤ × ℤ) ⥤ SegalGamma where
  obj p := ⟨sigmaOneCard n p⟩
  map {_ q} _ := ⟨fun k ↦ ⟨min k.val (sigmaOneCard n q), Nat.lt_succ_of_le (min_le_right _ _)⟩,
    Fin.ext (by simp only [Fin.val_zero, Nat.zero_min])⟩
  map_id p := SegalGamma.hom_ext (funext fun k ↦ Fin.ext (by
    have hk : k.val < sigmaOneCard n p + 1 := k.isLt
    show min k.val (sigmaOneCard n p) = k.val
    omega))
  map_comp {p q r} f g := SegalGamma.hom_ext (funext fun k ↦ Fin.ext (by
    have hk : k.val < sigmaOneCard n p + 1 := k.isLt
    have hpq : p.down ≤ q.down := leOfHom f
    have hqr : q.down ≤ r.down := leOfHom g
    show min k.val (sigmaOneCard n r) = min (min k.val (sigmaOneCard n q)) (sigmaOneCard n r)
    have hc : ∀ x, sigmaOneCard n x ≤ 1 := fun x ↦ by
      unfold sigmaOneCard
      split_ifs <;> omega
    by_cases hq : q.down = (n, n)
    · have h1 : sigmaOneCard n q = 1 := if_pos hq
      have := hc r
      omega
    · have h0 : sigmaOneCard n q = 0 := if_neg hq
      have h : sigmaOneCard n p = 0 ∨ sigmaOneCard n r = 0 := by
        by_cases hp : p.down = (n, n)
        · by_cases hr : r.down = (n, n)
          · rw [hp] at hpq
            rw [hr] at hqr
            exact absurd (le_antisymm hqr hpq) hq
          · exact Or.inr (if_neg hr)
        · exact Or.inl (if_neg hp)
      omega))

/-- `Σ̃^{∞-n}⟨1⟩` as a vertex of `Fun(N(ℤ × ℤ), N(Γᵒᵖ))`. -/
def sigmaOneVertex (n : ℤ) :
    ((ihom (nerve (ULift.{0} (ℤ × ℤ)))).obj (nerve SegalGamma)) _⦋0⦌ :=
  diagramVertex (nerveMap (sigmaOne n))

theorem gridValue_sigmaOneVertex (n : ℤ) (p : ℤ × ℤ) :
    gridValue (nerve SegalGamma) (sigmaOneVertex n) p =
      ComposableArrows.mk₀ ((sigmaOne n).obj ⟨p⟩) := by
  rw [gridValue, sigmaOneVertex, ← evalAt_app_eq_homOfVertex_app, evalAt_diagramVertex]
  exact ComposableArrows.ext₀ rfl

theorem sigmaOneVertex_mem (n : ℤ) :
    sigmaOneVertex n ∈ (prespectrumObjects (nerve SegalGamma)).obj (op ⦋0⦌) := by
  intro f i j hij
  obtain rfl : f = 𝟙 _ := by
    ext x : 3
    exact Subsingleton.elim (α := Fin 1) _ _
  rw [op_id, CategoryTheory.Functor.map_id, types_id_apply, gridValue_sigmaOneVertex]
  refine isZeroVertex_nerve ?_
  have hne : (i, j) ≠ (n, n) := fun h ↦ hij ((Prod.ext_iff.1 h).1.trans (Prod.ext_iff.1 h).2.symm)
  show IsZero (⟨if (i, j) = (n, n) then 1 else 0⟩ : SegalGamma)
  rw [if_neg hne]
  exact isZero_segalGammaZero

/-- A concrete evaluation in `N(Γᵒᵖ)`: `Ω̃^{∞-n}` of `Σ̃^{∞-n}⟨1⟩` (`⟨1⟩` at `(n, n)`, `⟨0⟩`
elsewhere) is `⟨1⟩`, and `Ω̃^{∞-(n+1)}` of it is the zero vertex `⟨0⟩`.
Catalogue: ht-con-the-functors-n-and-n-and-their-adjunction. -/
theorem prespectrumEval_sigmaOne (n : ℤ) :
    (prespectrumEval (nerve SegalGamma) n).app _ ⟨sigmaOneVertex n, sigmaOneVertex_mem n⟩ =
        ComposableArrows.mk₀ (⟨1⟩ : SegalGamma) ∧
      (prespectrumEval (nerve SegalGamma) (n + 1)).app _
        ⟨sigmaOneVertex n, sigmaOneVertex_mem n⟩ = ComposableArrows.mk₀ SegalGamma.zero := by
  refine ⟨(gridValue_sigmaOneVertex n (n, n)).trans ?_,
    (gridValue_sigmaOneVertex n (n + 1, n + 1)).trans ?_⟩
  · exact congrArg (fun c ↦ ComposableArrows.mk₀ (⟨c⟩ : SegalGamma)) (if_pos rfl)
  · refine congrArg (fun c ↦ ComposableArrows.mk₀ (⟨c⟩ : SegalGamma)) (if_neg fun h ↦ ?_)
    have : n + 1 = n := congrArg Prod.fst h
    omega

/-- Degenerate case `C = ∗ = N([0]) ≅ Δ[0]`: every diagram in `∗` is a prespectrum, and
`Ω̃^{∞-n} : PSp(∗) ⟶ ∗` is a bijection on vertices (so `Σ̃^{∞-n}` is its inverse).
Catalogue: ht-con-the-functors-n-and-n-and-their-adjunction. -/
theorem prespectrumEval_point_bijective (n : ℤ) :
    Function.Bijective ((prespectrumEval (nerve (Fin 1)) n).app (op ⦋0⦌)) := by
  have hsub : ∀ (m : ℕ) (x y : ComposableArrows (Fin 1) m), x = y := fun _ x y ↦
    CategoryTheory.Functor.ext (fun _ ↦ Subsingleton.elim _ _) (fun _ _ _ ↦ Subsingleton.elim _ _)
  have hmap : ∀ (S : SSet.{0}) (f g : S ⟶ nerve (Fin 1)), f = g := fun _ _ _ ↦
    nerve_hom_ext (fun _ ↦ hsub _ _ _) (fun _ ↦ hsub _ _ _)
  have hz : IsZero (0 : Fin 1) :=
    ⟨fun _ ↦ ⟨⟨⟨homOfLE (le_of_eq (Subsingleton.elim _ _))⟩, fun _ ↦ Subsingleton.elim _ _⟩⟩,
      fun _ ↦ ⟨⟨⟨homOfLE (le_of_eq (Subsingleton.elim _ _))⟩, fun _ ↦ Subsingleton.elim _ _⟩⟩⟩
  refine ⟨fun x y _ ↦ Subtype.ext (SSet.yonedaEquiv.symm.injective
    (uncurry_injective (hmap _ _ _))), fun c ↦ ?_⟩
  refine ⟨⟨diagramVertex (nerveMap ((Functor.const (ULift.{0} (ℤ × ℤ))).obj (0 : Fin 1))),
    fun _ _ _ _ ↦ ?_⟩, hsub _ _ _⟩
  have hall : ∀ v : (nerve (Fin 1)) _⦋0⦌, IsZeroVertex (nerve (Fin 1)) v := fun v ↦
    hsub 0 (ComposableArrows.mk₀ 0) v ▸ isZeroVertex_nerve hz
  exact hall _

/-- The 2-cells `f ⟶ g` of `SSet.QCat`, the homs of its bicategory's hom-category (named
explicitly: `QCat` also carries the full-subcategory `Category` instance). -/
abbrev qcatTwoCell {a b : SSet.QCat.{u}} (f g : a ⟶ b) :=
  @Quiver.Hom _ (Bicategory.homCategory (B := SSet.QCat.{u}) a b).toQuiver f g

/-- Characterisation (Groth's hom-equivalence, in families): for `g : X ⟶ C` and `h : X ⟶ PSp(C)`,
2-cells `g ≫ Σ̃^{∞-n} ⟶ h` are 2-cells `g ⟶ h ≫ Ω̃^{∞-n}`. Direction-specific: for the reversed
adjunction `Ω̃ ⊣ Σ̃` it is well-typed and false in general.
Catalogue: ht-con-the-functors-n-and-n-and-their-adjunction. -/
theorem shiftedSuspension_homEquiv (C : SSet.{u}) [C.Quasicategory]
    [(prespectrumObjects C : SSet.{u}).Quasicategory] (n : ℤ)
    (A : ShiftedSuspensionAdjunction C n) (X : SSet.QCat.{u}) :
    ∀ (g : X ⟶ _) (h : X ⟶ _), Nonempty (qcatTwoCell (g ≫ A.sigma) h ≃
      qcatTwoCell g (h ≫ ObjectProperty.homMk (prespectrumEval C n))) :=
  fun _ _ => ⟨A.adj.homEquiv₂⟩

end ShiftedSuspension

section Koszul

open Pretriangulated

variable (C : Type u) [Category.{u} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasCoproductsOfShape ℕ C]

/-- Degenerate case: the quotient by the unit `1 ∈ π₀R` (`x = Σ⁰ ≅ 𝟭`) vanishes at every positive
stage, `M/(1) ≃ 0`.
Catalogue: ht-con-koszul-type-quotient-by-a-regular-sequence-stable-homotopy-v. -/
theorem koszulQuotient_stage_succ_one {M : C}
    (Q : KoszulQuotient C (fun _ => 0) (fun _ => (shiftFunctorZero C ℤ).hom) M) (n : ℕ) :
    IsZero (Q.stage (n + 1)) :=
  Triangle.isZero₃_of_isIso₁ _ (Q.dist n) (Iso.isIso_hom ((shiftFunctorZero C ℤ).app (Q.stage n)))

/-- Degenerate case: the quotient `0/(x₁, x₂, …)` of the zero module is zero.
Catalogue: ht-con-koszul-type-quotient-by-a-regular-sequence-stable-homotopy-v. -/
theorem koszulQuotient_colim_of_isZero {d : ℕ → ℤ} {x : ∀ n, shiftFunctor C (d n) ⟶ 𝟭 C} {M : C}
    (Q : KoszulQuotient C d x M) (hM : IsZero M) : IsZero Q.colim := by
  have hs : ∀ n, IsZero (Q.stage n) := by
    intro n
    induction n with
    | zero => exact hM.of_iso Q.stageZero
    | succ n ih =>
      exact Triangle.isZero₃_of_isZero₁₂ _ (Q.dist n) ((shiftFunctor C (d n)).map_isZero ih) ih
  have hsum : IsZero (∐ Q.stage) := by
    rw [IsZero.iff_id_eq_zero]
    exact Limits.Sigma.hom_ext _ _ fun n => (hs n).eq_of_src _ _
  exact Triangle.isZero₃_of_isZero₁₂ _ Q.distColim hsum hsum

end Koszul

section Log

open FormalGroup MvPowerSeries

/-- `X` is a logarithm of `𝔾ₐ`. -/
theorem isLogarithm_X_Ga {B : Type*} [CommRing B] :
    IsLogarithm (𝔾ₐ : FormalGroup B) PowerSeries.X :=
  ⟨PowerSeries.constantCoeff_X, PowerSeries.coeff_one_X, by
    rw [PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero 𝔾ₐ.zero_constantCoeff),
      PowerSeries.subst_X (PowerSeries.HasSubst.X 0),
      PowerSeries.subst_X (PowerSeries.HasSubst.X 1), 𝔾ₐ_toPowerSeries]⟩

/-- Over a `ℚ`-algebra the only logarithm of `𝔾ₐ` is `X`. -/
theorem eq_X_of_isLogarithm_Ga {B : Type*} [CommRing B] [Algebra ℚ B] {f : PowerSeries B}
    (h : IsLogarithm (𝔾ₐ : FormalGroup B) f) : f = PowerSeries.X := by
  obtain ⟨h0, h1, hadd⟩ := h
  have hv : MvPowerSeries.HasSubst fun _ : Fin 2 ↦ (PowerSeries.X : PowerSeries B) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ PowerSeries.constantCoeff_X
  have key (a : MvPowerSeries (Fin 2) B) (ha : a.constantCoeff = 0) :
      MvPowerSeries.subst (fun _ : Fin 2 ↦ (PowerSeries.X : PowerSeries B)) (f.subst a) =
        f.subst (MvPowerSeries.subst (fun _ : Fin 2 ↦ (PowerSeries.X : PowerSeries B)) a) :=
    MvPowerSeries.subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun _ : Unit ↦ ha) hv f
  have h2 := congrArg (MvPowerSeries.subst fun _ : Fin 2 ↦ (PowerSeries.X : PowerSeries B)) hadd
  rw [subst_add hv, key _ (constantCoeff_X 0), key _ (constantCoeff_X 1),
    key _ 𝔾ₐ.zero_constantCoeff, 𝔾ₐ_toPowerSeries, subst_add hv, subst_X hv, subst_X hv,
    PowerSeries.X_subst, ← two_smul B (PowerSeries.X : PowerSeries B),
    ← PowerSeries.rescale_eq_subst] at h2
  ext n
  have hn := congrArg (PowerSeries.coeff n) h2
  rw [PowerSeries.coeff_rescale, map_add] at hn
  rcases n with _ | _ | n
  · simpa only [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_zero_X] using h0
  · simpa only [_root_.zero_add, PowerSeries.coeff_one_X] using h1
  · have hq : ((2 : ℚ) ^ (n + 2) - 2) ≠ 0 := by
      have : (1 : ℚ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      intro h; rw [pow_add] at h; norm_num at h; linarith
    have hz : algebraMap ℚ B ((2 : ℚ) ^ (n + 2) - 2) * PowerSeries.coeff (n + 2) f = 0 := by
      rw [map_sub, map_pow, map_ofNat]; linear_combination hn
    rw [((IsUnit.mk0 _ hq).map (algebraMap ℚ B)).mul_right_eq_zero] at hz
    simp only [hz, PowerSeries.coeff_X, Nat.add_eq_right, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte]

/-- `log_{𝔾ₐ}(X) = X` over `ℤ`. -/
theorem logarithm_Ga : logarithm (⟨𝔾ₐ⟩ : FGL ℤ) = PowerSeries.X := by
  have hmap : (𝔾ₐ : FormalGroup ℤ).map
      (Algebra.TensorProduct.includeRight : ℤ →ₐ[ℤ] ℚ ⊗[ℤ] ℤ).toRingHom = 𝔾ₐ := by
    ext1
    simp only [AlgHom.toRingHom_eq_coe, map_toPowerSeries, 𝔾ₐ_toPowerSeries, Fin.isValue, map_add,
      map_X]
  have hL : IsLogarithm ((𝔾ₐ : FormalGroup ℤ).map
      (Algebra.TensorProduct.includeRight : ℤ →ₐ[ℤ] ℚ ⊗[ℤ] ℤ).toRingHom)
      (logarithm (⟨𝔾ₐ⟩ : FGL ℤ)) :=
    Classical.epsilon_spec (p := IsLogarithm _) ⟨PowerSeries.X, hmap ▸ isLogarithm_X_Ga⟩
  rw [hmap] at hL
  exact eq_X_of_isLogarithm_Ga hL

/-- Test (normalisation): `m₀ = 1` for the additive law, the coefficient of `x` in `log = x`.
Catalogue: ht-def-coefficients-of-the-logarithm-of-the-universal-formal-group. -/
theorem logCoeff_Ga_zero : logCoeff (⟨𝔾ₐ⟩ : FGL ℤ) 0 = 1 := by
  rw [logCoeff, logarithm_Ga]
  exact PowerSeries.coeff_one_X

/-- For the additive law (`log = x`) every `mᵢ`, `i ≥ 1`, vanishes.
Catalogue: ht-def-coefficients-of-the-logarithm-of-the-universal-formal-group. -/
theorem logCoeff_Ga_succ (i : ℕ) : logCoeff (⟨𝔾ₐ⟩ : FGL ℤ) (i + 1) = 0 := by
  rw [logCoeff, logarithm_Ga, PowerSeries.coeff_X]
  simp only [Nat.add_eq_right, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]

end Log

/-- For `|I| = 1`, `E_⊤ = E_⊥` and `Equiv⁺(I) = Equiv⁻(I) = Equiv^±(I) = ∅`.
Catalogue: ht-def-poset-of-equivalence-relations-partition-lattice. -/
theorem equiv_unit : Setoid.equivPlus Unit = ∅ ∧ Setoid.equivMinus Unit = ∅ ∧
    Setoid.equivPlusMinus Unit = ∅ := by
  have hT : ∀ E : Setoid Unit, E = ⊤ := fun E =>
    eq_top_iff.2 (Setoid.le_def.2 fun {x y} _ => by cases x; cases y; exact E.refl' _)
  have hB : ∀ E : Setoid Unit, E = ⊥ := fun E =>
    eq_bot_iff.2 (Setoid.le_def.2 fun {x y} _ => by cases x; cases y; exact Setoid.refl' _ _)
  have h1 : Setoid.equivPlus Unit = ∅ := Set.eq_empty_iff_forall_notMem.2 fun E hE => hE (hT E)
  have h2 : Setoid.equivMinus Unit = ∅ := Set.eq_empty_iff_forall_notMem.2 fun E hE => hE (hB E)
  refine ⟨h1, h2, ?_⟩
  rw [Setoid.equivPlusMinus, h1, Set.empty_inter]

/-- Agreement with the orientation: on a two-element set the discrete relation `E_⊥` lies in
`Equiv⁺` (it is not `E_⊤`) and not in `Equiv⁻`.
Catalogue: ht-def-poset-of-equivalence-relations-partition-lattice. -/
theorem bot_mem_equivPlus_fin_two : (⊥ : Setoid (Fin 2)) ∈ Setoid.equivPlus (Fin 2) ∧
    (⊥ : Setoid (Fin 2)) ∉ Setoid.equivMinus (Fin 2) := by
  simp only [Setoid.equivPlus, Setoid.equivMinus, Set.mem_compl_iff, Set.mem_singleton_iff,
    not_true_eq_false, not_false_eq_true, and_true]
  intro h
  have h01 : (⊤ : Setoid (Fin 2)) 0 1 := by rw [Setoid.top_def]; trivial
  rw [← h, Setoid.bot_def] at h01
  exact absurd h01 (by decide)

/-- A two-element set has only `E_⊥` and `E_⊤`, so `Equiv^±` is empty.
Catalogue: ht-def-poset-of-equivalence-relations-partition-lattice. -/
theorem equivPlusMinus_fin_two : Setoid.equivPlusMinus (Fin 2) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun E hE => ?_
  simp only [Setoid.equivPlusMinus, Setoid.equivPlus, Setoid.equivMinus, Set.mem_inter_iff,
    Set.mem_compl_iff, Set.mem_singleton_iff] at hE
  obtain ⟨hT, hB⟩ := hE
  by_cases h : E 0 1
  · refine hT (eq_top_iff.2 (Setoid.le_def.2 fun {x y} _ => ?_))
    fin_cases x <;> fin_cases y
    exacts [E.refl' _, h, E.symm' h, E.refl' _]
  · refine hB (eq_bot_iff.2 (Setoid.le_def.2 fun {x y} hxy => ?_))
    rw [Setoid.bot_def]
    fin_cases x <;> fin_cases y
    exacts [rfl, absurd hxy h, absurd (E.symm' hxy) h, rfl]

/-- Degenerate case: for `p = id` only the discrete relation is `p`-admissible,
`Equiv_{id} = {E_⊥}`.
Catalogue: ht-not-p-admissible-equivalence-relations-on-a-finite-set. -/
theorem fiberwise_id (S : Type u) : Setoid.fiberwise (id : S → S) = {⊥} := by
  have hker : Setoid.ker (id : S → S) = ⊥ :=
    eq_bot_iff.2 (Setoid.le_def.2 fun {x y} h => by rw [Setoid.bot_def]; exact Setoid.ker_def.1 h)
  ext E
  show E ≤ Setoid.ker id ↔ E = ⊥
  rw [hker]
  exact le_bot_iff

/-- Agreement: for `p` constant, `Equiv_p(S) = Equiv(S)` and `Equiv_p⁺(S) = Equiv⁺(S)`.
Catalogue: ht-not-p-admissible-equivalence-relations-on-a-finite-set. -/
theorem fiberwise_const (S : Type u) : Setoid.fiberwise (fun _ : S => ()) = Set.univ ∧
    Setoid.fiberwisePlus (fun _ : S => ()) = Setoid.equivPlus S := by
  have hker : Setoid.ker (fun _ : S => ()) = ⊤ :=
    eq_top_iff.2 (Setoid.le_def.2 fun _ => Setoid.ker_def.2 rfl)
  refine ⟨?_, ?_⟩
  · show Set.Iic _ = _
    rw [hker, Set.Iic_top]
  · show Set.Iio _ = _
    rw [hker, Set.Iio_top]
    rfl

/-- Characterisation: `p` is constant on the classes of a `p`-admissible relation.
Catalogue: ht-not-p-admissible-equivalence-relations-on-a-finite-set. -/
theorem fiberwise_rel {S T : Type u} (p : S → T) {E : Setoid S} (hE : E ∈ Setoid.fiberwise p)
    {x y : S} (h : E x y) : p x = p y :=
  Setoid.ker_def.1 (Setoid.le_def.1 (show E ≤ Setoid.ker p from hE) h)

end PowerOperationCyclicSanity
