import Canon.Lemmas.ComplementaryLemmas.Coalgebra.OrderedElements
import Canon.Lemmas.InfinityCat.OrderedActionModules

/-!
# Coalgebras and comodules in an ordered monoid

In the monoidal category of an ordered monoid `G` the coalgebras are the elements `a` with `a ≤ 1`
and `a ≤ a * a`.  For an action of `G` on a partial order `X` the left comodules over `a` are the `x`
in `X` with `x ≤ a • x`.

## Main results

* `ComplementaryLemmas.OrderedCoalgebra.exists_coalgebra_iff`
* `ComplementaryLemmas.OrderedCoalgebra.exists_comodule_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  InfinityCat.MonoidBar InfinityCat.OrderedAction

namespace ComplementaryLemmas.OrderedCoalgebra

variable {G : Type u} [Monoid G] [PartialOrder G] [MulLeftMono G] [MulRightMono G]

omit [MulLeftMono G] in
/-- Products of a constant family are above its value. -/
theorem le_segProd_const {a : G} (h₁ : a ≤ 1) (h₂ : a ≤ a * a) {k : ℕ} (i j : ℕ) (hij : i ≤ j)
    (hj : j ≤ k) : a ≤ segProd (fun _ : Fin k => a) i j := by
  induction j, hij using Nat.le_induction with
  | base => rw [segProd_self]; exact h₁
  | succ j hij ih =>
    rw [← segProd_mul _ hij (Nat.le_succ j), segProd_succ _ j (by omega)]
    exact h₂.trans (mul_le_mul_left (ih (by omega)) a)

omit [MulLeftMono G] in
/-- A constant family maps above a constant family. -/
theorem const_le_barMap {a : G} (h₁ : a ≤ 1) (h₂ : a ≤ a * a) {m k : ℕ}
    (φ : Fin (m + 1) →o Fin (k + 1)) : (fun _ => a) ≤ barMap φ (fun _ : Fin k => a) :=
  fun _ => le_segProd_const h₁ h₂ _ _ (Fin.le_def.1 (φ.monotone (Fin.castSucc_lt_succ).le))
    (Fin.is_le _)

/-- The edge of a morphism that is inert. -/
theorem isInertEdge_mk₁_iff {x y : (DeltaN.{u} 1)ᵒᵖ} (u : x ⟶ y) :
    NDelta.IsInertEdge (ComposableArrows.mk₁ u) ↔ IsInertMap (u.unop 0) :=
  ⟨fun h => h 0, fun h j => by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact h⟩

variable (G) in
/-- The value of a coalgebra is an element `a` with `a ≤ 1` and `a ≤ a * a`, and the value at an
arrow consists of powers of `a`. -/
theorem exists_value_of_coalgebra
    {K : edgewiseSubdivision.obj (NDelta.{u} 1) ⟶ nerve (OrderedElements (orderedBarFunctor G))}
    (hK : K ≫ orderedBarProj G = twistedDiagonal _ ≫ snd _ _)
    (hK' : ∀ e, NDelta.IsInertEdge (opObjEquiv ((twistedDiagonal _ ≫ fst _ _).app (op ⦋1⦌) e)) →
      IsCoCartesianEdge (orderedBarProj G) (K.app _ e)) :
    ∃ a : G, a ≤ 1 ∧ a ≤ a * a ∧ ∀ x : (DeltaN.{u} 1)ᵒᵖ,
      K.app (op ⦋0⦌) (ComposableArrows.mk₁ (𝟙 x)) =
        ComposableArrows.mk₀ (⟨x, fun _ => a⟩ : OrderedElements (orderedBarFunctor G)) := by
  have hin : ∀ {x' x y y' : (DeltaN.{u} 1)ᵒᵖ} (u : x' ⟶ x) (f : x ⟶ y) (v : y ⟶ y'),
      IsInertMap (u.unop 0) → IsCoCartesianEdge (orderedBarProj G)
        (K.app (op ⦋1⦌) (ComposableArrows.mk₃ u f v)) := fun u f v hu =>
    hK' _ ((congrArg NDelta.IsInertEdge (OrderedTwistedArrows.sourceEdge_mk₃ u f v)).mpr
      ((isInertEdge_mk₁_iff u).2 hu))
  obtain ⟨s, hs, hmap⟩ := OrderedTwistedArrows.exists_elements (F := orderedBarFunctor G) hK
    fun f => hin _ _ f fun _ => (Nat.zero_add _).symm
  let a : G := s (level.{u} 1) (0 : Fin 1)
  have hcell : ∀ (n : ℕ) (i : Fin n), s (level.{u} n) i = a := fun n i => by
    let g : level.{u} n ⟶ level 1 :=
      Quiver.Hom.op (X := DeltaN.of fun _ => ⦋1⦌) (Y := DeltaN.of fun _ => ⦋n⦌)
        fun _ => SimplexCategory.mkOfSucc i
    have h := congrFun ((hmap g).2 (hin _ _ _ (isInertMap_mkOfSucc i))) (0 : Fin 1)
    exact (segProd_succ (s (level.{u} n)) i i.isLt).symm.trans h.symm
  have hval : ∀ x, s x = fun _ => a := fun x => by
    obtain ⟨I, rfl⟩ : ∃ I, x = op (DeltaN.of.{u} I) := ⟨x.unop.shape, rfl⟩
    obtain ⟨n, rfl⟩ : ∃ n, I = fun _ : Fin 1 => ⦋n⦌ :=
      ⟨(I 0).len, funext fun j => by obtain rfl : j = 0 := Subsingleton.elim _ _; rfl⟩
    exact funext (hcell n)
  refine ⟨a, ?_, ?_, fun x => ?_⟩
  · let g : level.{u} 0 ⟶ level 1 :=
      Quiver.Hom.op (X := DeltaN.of fun _ => ⦋1⦌) (Y := DeltaN.of fun _ => ⦋0⦌)
        fun _ => SimplexCategory.σ (0 : Fin 1)
    exact ((hmap g).1 (0 : Fin 1)).trans (segProd_self (s (level.{u} 0)) 0).le
  · let g : level.{u} 2 ⟶ level 1 :=
      Quiver.Hom.op (X := DeltaN.of fun _ => ⦋1⦌) (Y := DeltaN.of fun _ => ⦋2⦌)
        fun _ => SimplexCategory.δ (1 : Fin 3)
    refine ((hmap g).1 (0 : Fin 1)).trans (le_of_eq ?_)
    change segProd (s (level.{u} 2)) 0 2 = a * a
    rw [← segProd_mul (s (level.{u} 2)) (show 0 ≤ 1 by omega) (show 1 ≤ 2 by omega)]
    exact congrArg₂ (· * ·) ((segProd_succ _ 0 (by decide)).trans (hcell 2 0))
      ((segProd_succ _ 1 (by decide)).trans (hcell 2 1))
  · exact (hs x).trans (by rw [hval])

/-- The map on the twisted arrows that consists of the powers of `a`. -/
def copowers (a : G) (h₁ : a ≤ 1) (h₂ : a ≤ a * a) :
    edgewiseSubdivision.obj (NDelta.{u} 1) ⟶ nerve (OrderedElements (orderedBarFunctor G)) :=
  OrderedTwistedArrows.map (F := orderedBarFunctor G)
    (fun x => (fun _ => a : Fin (x.unop.shape 0).len → G)) fun _ => const_le_barMap h₁ h₂ _

/-- Inclusions of intervals do not change the powers of `a`. -/
theorem isCoCartesianEdge_copowers {a : G} (h₁ : a ≤ 1) (h₂ : a ≤ a * a)
    (e : (edgewiseSubdivision.obj (NDelta.{u} 1)) _⦋1⦌)
    (he : NDelta.IsInertEdge (opObjEquiv ((twistedDiagonal _ ≫ fst _ _).app (op ⦋1⦌) e))) :
    IsCoCartesianEdge (orderedBarProj G) ((copowers a h₁ h₂).app _ e) := by
  obtain ⟨_, _, _, _, u, f, v, rfl⟩ := ComposableArrows.mk₃_surjective e
  exact OrderedTwistedArrows.isCoCartesianEdge_map _ (fun _ => const_le_barMap h₁ h₂ _) u f v
    (barMap_const_of_isInertMap a _ ((isInertEdge_mk₁_iff u).1
      ((congrArg NDelta.IsInertEdge (OrderedTwistedArrows.sourceEdge_mk₃ u f v)).mp he))).symm

/-- In the monoidal category of an ordered monoid an element `a` is a coalgebra exactly when `a ≤ 1`
and `a ≤ a * a`. -/
theorem exists_coalgebra_iff (a : G) :
    (∃ K : edgewiseSubdivision.obj (NDelta.{u} 1) ⟶ nerve (OrderedElements (orderedBarFunctor G)),
      K ≫ orderedBarProj G = twistedDiagonal _ ≫ snd _ _ ∧
      (∀ e, NDelta.IsInertEdge (opObjEquiv ((twistedDiagonal _ ≫ fst _ _).app (op ⦋1⦌) e)) →
        IsCoCartesianEdge (orderedBarProj G) (K.app _ e)) ∧
      K.app (op ⦋0⦌) (ComposableArrows.mk₁ (𝟙 (level.{u} 1))) =
        ComposableArrows.mk₀ (⟨level 1, fun _ => a⟩ : OrderedElements (orderedBarFunctor G))) ↔
      a ≤ 1 ∧ a ≤ a * a := by
  constructor
  · rintro ⟨K, hK, hK', ha⟩
    obtain ⟨b, h₁, h₂, hb⟩ := exists_value_of_coalgebra G hK hK'
    have h := congrArg (fun s : ComposableArrows (OrderedElements (orderedBarFunctor G)) 0 =>
      s.obj 0) ((hb (level.{u} 1)).symm.trans ha)
    injection h with _ h
    obtain rfl : b = a := congrFun h (0 : Fin 1)
    exact ⟨h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨copowers a h₁ h₂, rfl, isCoCartesianEdge_copowers h₁ h₂,
      OrderedTwistedArrows.map_app_mk₁_id _ (fun _ => const_le_barMap h₁ h₂ _) (level.{u} 1)⟩

/-! ### Comodules -/

variable {X : Type u} [PartialOrder X] [MulAction G X] [IsOrderedSMul G X]

/-- For an action of an ordered monoid on a partial order, an element `x` is a left comodule over
the coalgebra `a` exactly when `x ≤ a • x`. -/
theorem exists_comodule_iff (a : G) (x : X) :
    (∃ N : edgewiseSubdivision.obj (NDelta.{u} 1) ⟶ nerve (OrderedElements (actFunctor G X)),
      (N ≫ proj G X) ≫ orderedBarProj G = twistedDiagonal _ ≫ snd _ _ ∧
      (∀ e, NDelta.IsInertEdge (opObjEquiv ((twistedDiagonal _ ≫ fst _ _).app (op ⦋1⦌) e)) →
        IsCoCartesianEdge (orderedBarProj G) ((N ≫ proj G X).app _ e)) ∧
      (∀ e, NDelta.IsLastVertexEdge (opObjEquiv ((twistedDiagonal _ ≫ fst _ _).app (op ⦋1⦌) e)) →
        IsCoCartesianEdge (proj G X ≫ orderedBarProj G) (N.app _ e)) ∧
      N.app (op ⦋0⦌) (ComposableArrows.mk₁ (𝟙 (level.{u} 1))) =
        ComposableArrows.mk₀ (⟨level 1, (fun _ => a, x)⟩ : OrderedElements (actFunctor G X))) ↔
      a ≤ 1 ∧ a ≤ a * a ∧ x ≤ a • x := by
  constructor
  · rintro ⟨N, hN, hN', hN'', hx⟩
    obtain ⟨h₁, h₂⟩ := (exists_coalgebra_iff a).1 ⟨N ≫ proj G X, hN, hN',
      (congrArg ((proj G X).app (op ⦋0⦌)) hx).trans (ComposableArrows.ext₀ rfl)⟩
    refine ⟨h₁, h₂, ?_⟩
    have hlast : ∀ {x' x y y' : (DeltaN.{u} 1)ᵒᵖ} (u : x' ⟶ x) (f : x ⟶ y) (v : y ⟶ y'),
        NDelta.IsLastVertexEdge (ComposableArrows.mk₁ u) →
          IsCoCartesianEdge (proj G X ≫ orderedBarProj G)
            (N.app (op ⦋1⦌) (ComposableArrows.mk₃ u f v)) := fun u f v hu =>
      hN'' _ ((congrArg NDelta.IsLastVertexEdge (OrderedTwistedArrows.sourceEdge_mk₃ u f v)).mpr hu)
    obtain ⟨s, hs, hmap⟩ := OrderedTwistedArrows.exists_elements (F := actFunctor G X) hN
      fun f => hlast _ _ f ⟨(isInertEdge_mk₁_iff _).2 fun _ => (Nat.zero_add _).symm, rfl⟩
    have h1 : s (level.{u} 1) = (fun _ => a, x) := by
      have h := congrArg (fun s : ComposableArrows (OrderedElements (actFunctor G X)) 0 =>
        s.obj 0) ((hs (level.{u} 1)).symm.trans hx)
      injection h
    have h0 : (s (level.{u} 0)).2 = x := by
      have h := congrArg Prod.snd ((hmap (lastHom.{u} 1)).2
        (hlast _ _ _ ⟨fun _ => isInertMap_lastVertex 1, rfl⟩))
      exact h.trans ((map_lastVertex G X 1 (s (level.{u} 1))).trans (congrArg Prod.snd h1))
    have h := (hmap (endHom.{u} 1)).1.2
    rw [h0, h1] at h
    refine h.trans (le_of_eq ?_)
    change segProd (fun _ : Fin 1 => a) 0 1 • x = a • x
    rw [segProd_succ _ 0 Nat.one_pos]
  · rintro ⟨h₁, h₂, hx⟩
    refine ⟨OrderedTwistedArrows.map (F := actFunctor G X) (fun y => (fun _ => a, x)) fun u =>
      ⟨const_le_barMap h₁ h₂ _, hx.trans
        (monotone_smul_left G X x (le_segProd_const h₁ h₂ _ _ (Fin.is_le _) le_rfl))⟩,
      rfl, isCoCartesianEdge_copowers h₁ h₂, fun e he => ?_,
      OrderedTwistedArrows.map_app_mk₁_id (F := actFunctor G X) _ _ _⟩
    obtain ⟨_, _, _, _, u, f, v, rfl⟩ := ComposableArrows.mk₃_surjective e
    obtain ⟨hu, hu'⟩ :=
      (congrArg NDelta.IsLastVertexEdge (OrderedTwistedArrows.sourceEdge_mk₃ u f v)).mp he
    refine OrderedTwistedArrows.isCoCartesianEdge_map _ _ u f v (Prod.ext
      (barMap_const_of_isInertMap a _ ((isInertEdge_mk₁_iff u).1 hu)).symm ?_)
    change x = segProd _ ((u.unop 0).toOrderHom (Fin.last _)) _ • x
    rw [show (u.unop 0).toOrderHom (Fin.last _) = Fin.last _ from hu']
    exact ((congrArg (· • x) (segProd_self _ _)).trans (one_smul G x)).symm

end ComplementaryLemmas.OrderedCoalgebra
