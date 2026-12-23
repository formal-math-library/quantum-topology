import Canon.Lemmas.HigherCat.ZeroLineSquareComplete
import Canon.Lemmas.CobordismProgram.MonotoneSquare

/-!
# Adjoints and completeness of the 2-category with 2-morphisms in one direction

The two sub-2-categories of `Canon.Lemmas.CobordismProgram.MonotoneSquare` are complete.  In the
one with the 2-morphisms going upwards the 1-morphism from `Z` to the unit is left adjoint to
the one back, with a counit from the idempotent of the unit through `Z` to the identity; in the
other one it is left adjoint to nothing.

## Main definitions

* `HigherCat.monotoneSquareNerve up`: the double nerve.

## Main results

* `HigherCat.isSymmetricMonoidalComplete_monotoneSquareGamma`
* `HigherCat.monotoneSquareNerve.isAdjointPair`
* `HigherCat.monotoneSquareNerve.not_isAdjointPair`
* `HigherCat.monotoneSquareNerve.not_isAdjointPair_up`: going upwards, the one back has no right
  adjoint.
-/

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {up : Bool}

/-- A monotone diagram without 2-morphisms. -/
theorem monotoneSquares.mem_zero {i : ℕ} (s : ZeroLineSquare i 0) :
    s ∈ monotoneSquares up i 0 := fun a b u v _ => by
  obtain rfl : u = 0 := Fin.fin_one_eq_zero u
  obtain rfl : v = 0 := Fin.fin_one_eq_zero v
  cases up <;> rfl

/-- An inclusion into a complete nerve that hits every vertex makes its source complete. -/
theorem isCompleteSegalSpace_of_injective {X Y : SSet.{0}} [X.IsStrictSegal] (φ : X ⟶ Y)
    (hY : IsCompleteSegalSpace (Y ⋙ discrete)) (h₁ : Function.Injective (φ.app (op ⦋1⦌)))
    (h₀ : Function.Surjective (φ.app (op ⦋0⦌))) : IsCompleteSegalSpace (X ⋙ discrete) := by
  refine (isCompleteSegalSpace_comp_discrete_iff_forall_isInvertible X).2
    ⟨inferInstance, fun e => ⟨fun he => ?_, ?_⟩⟩
  · obtain ⟨v, hv⟩ := (((isCompleteSegalSpace_comp_discrete_iff_forall_isInvertible Y).1 hY).2 _).1
      (he.map (Functor.whiskerRight φ discrete))
    obtain ⟨w, rfl⟩ := h₀ v
    exact ⟨w, h₁ ((NatTrans.naturality_apply φ _ _).trans hv)⟩
  · rintro ⟨v, rfl⟩
    exact isInvertible_degenerate (X := X ⋙ discrete) v

variable (up : Bool) (m : ℕ)

/-- The nerve in the direction of the 1-morphisms is complete. -/
theorem isCompleteSegalSpace_monotoneSquareCol_zero :
    IsCompleteSegalSpace (monotoneSquareCol up m 0 ⋙ discrete) :=
  isCompleteSegalSpace_of_injective (monotoneSquareCol.ι up m 0)
    (isCompleteSegalSpace_zeroSquareCol_zero m) (monotoneSquares.mapHom_injective m) fun c =>
      ⟨monotoneSquares.restrict c fun _ _ => monotoneSquares.mem_zero _, rfl⟩

/-- The nerve in the direction of the 2-morphisms is complete. -/
theorem isCompleteSegalSpace_monotoneSquareRow (i : ℕ) :
    IsCompleteSegalSpace (monotoneSquareRow up m i ⋙ discrete) :=
  isCompleteSegalSpace_of_injective (monotoneSquareRow.ι up m i)
    (isCompleteSegalSpace_zeroSquareRow m i) (monotoneSquares.mapHom_injective m) fun c =>
      ⟨monotoneSquares.restrict c fun _ _ => monotoneSquares.mem_zero _, rfl⟩

/-- The two sub-2-categories are symmetric monoidal complete 2-fold Segal spaces. -/
theorem isSymmetricMonoidalComplete_monotoneSquareGamma :
    IsSymmetricMonoidalComplete (monotoneSquareGamma up) := by
  refine ⟨isSymmetricMonoidal_monotoneSquareGamma up, fun m =>
    ⟨(isSymmetricMonoidal_monotoneSquareGamma up).1 m, fun k => discrete_kanComplex _,
      fun i k => ?_⟩⟩
  induction i using Fin.lastCases with
  | last => exact isCompleteSegalSpace_monotoneSquareRow up m (k 0).len
  | cast i =>
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact isCompleteSegalSpace_monotoneSquareCol_zero up m

/-- The double nerve of the two sub-2-categories. -/
def monotoneSquareNerve : SimplicialObject (SimplicialObject SSet.{0}) where
  obj a := monotoneSquareRow up 1 a.unop.len ⋙ discrete
  map θ := Functor.whiskerRight
    ({ app := fun _ => ↾(MonoidChain.mapHom
        (monotoneSquares.reindex up θ.unop.toOrderHom OrderHom.id)
        (monotoneSquares.reindex_monotone _ _) 1)
       naturality := fun _ _ _ => rfl } :
      monotoneSquareRow up 1 _ ⟶ monotoneSquareRow up 1 _) discrete
  map_id _ := rfl
  map_comp _ _ := rfl

namespace monotoneSquareNerve

variable {up}

/-- The pasting diagram of a point. -/
def square {i j : ℕ} (p : ((monotoneSquareNerve up _⦋i⦌) _⦋j⦌) _⦋0⦌) : ZeroLineSquare i j :=
  ((show MonoidChain (monotoneSquares up i j) 1 from p).1 0 1).1

/-- The point of a monotone pasting diagram. -/
def point {i j : ℕ} (s : monotoneSquares up i j) :
    ((monotoneSquareNerve up _⦋i⦌) _⦋j⦌) _⦋0⦌ :=
  (MonoidChain.ofList [s] 1 : MonoidChain (monotoneSquares up i j) 1)

/-- A point is determined by the entries of its diagram. -/
theorem ext_val {i j : ℕ} {c c' : MonoidChain (monotoneSquares up i j) 1}
    (h : ∀ a b u v, (c.1 0 1).1.val a b u v = (c'.1 0 1).1.val a b u v) : c = c' :=
  MonoidChain.ext_one (Subtype.ext (ZeroLineSquare.ext (funext fun a => funext fun b =>
    funext fun u => funext fun v => h a b u v)))

/-- A chain of 1-morphisms as a point. -/
def chainPoint (up : Bool) {i : ℕ} (d : ZeroLineChain i) :
    ((monotoneSquareNerve up _⦋i⦌) _⦋0⦌) _⦋0⦌ :=
  point ⟨ZeroLineSquare.ofChain 0 d, monotoneSquares.mem_zero _⟩

/-- The largest 2-morphisms through given chains, when they are monotone. -/
def cells {i j : ℕ} (d : Fin (j + 1) → ZeroLineChain i)
    (h : ∀ u a, (d u).val a a = (d 0).val a a)
    (hm : ∀ a b u v, u ≤ v → (ZeroLineSquare.ofChains d h).val a b u v =
      bif up then (ZeroLineSquare.ofChains d h).val a b u u
      else (ZeroLineSquare.ofChains d h).val a b v v) :
    ((monotoneSquareNerve up _⦋i⦌) _⦋j⦌) _⦋0⦌ :=
  point ⟨ZeroLineSquare.ofChains d h, hm⟩

/-- The chain of four 1-morphisms from the unit to `Z` and back. -/
abbrev fourChain : ((monotoneSquareNerve true _⦋4⦌) _⦋0⦌) _⦋0⦌ :=
  chainPoint true (ZeroLineChain.alternating 4 true false false)

/-- The chain of the vertices `a`, `b`, `c` of the chain of four. -/
abbrev triangleChain (a b c : Fin 5) : ZeroLineChain 2 :=
  ZeroLineSquare.base (square (triangleOf (monotoneSquareNerve true) fourChain a b c))

/-- The edge from `a` to `b` of the chain of four. -/
abbrev edgeChain (a b : Fin 5) : ZeroLineChain 1 :=
  ZeroLineSquare.base (square (edgeOf (monotoneSquareNerve true) fourChain a b))

/-- With the 2-morphisms going upwards the 1-morphism from `Z` to the unit is left adjoint to the
one back: the unit is an identity and the counit goes from the idempotent to the identity. -/
theorem unitCounitCell_fourChain : UnitCounitCell (monotoneSquareNerve true) fourChain := by
  refine (unitCounitCell_iff_adjunctionArrows _).2 ?_
  have hT : triangleOf (monotoneSquareNerve true) fourChain 2 3 4 =
      triangleOf (monotoneSquareNerve true) fourChain 0 1 2 := ext_val (by decide)
  rw [hT]
  refine adjunctionArrows_of_edges (monotoneSquareNerve true) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (cells ![triangleChain 3 3 4, triangleChain 1 3 4] (by decide) (by decide))
    (cells ![triangleChain 1 2 4, triangleChain 1 2 2] (by decide) (by decide))
    (cells ![triangleChain 0 1 1, triangleChain 0 1 3] (by decide) (by decide))
    (cells ![triangleChain 0 2 3, triangleChain 2 2 3] (by decide) (by decide))
    (cells ![edgeChain 3 4, edgeChain 1 4, edgeChain 1 2] (by decide) (by decide))
    (cells ![edgeChain 0 1, edgeChain 0 3, edgeChain 2 3] (by decide) (by decide))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
  exact ext_val (by decide)

/-- With the 2-morphisms going upwards, `Z ⟶ 1` is left adjoint to `1 ⟶ Z`. -/
theorem isAdjointPair :
    AdmitsAdjoints.IsAdjointPair (monotoneSquareNerve true)
      (chainPoint true (ZeroLineChain.alternating 1 false true false))
      (chainPoint true (ZeroLineChain.alternating 1 true false false)) :=
  ⟨fourChain, unitCounitCell_fourChain,
    ⟨HoArrow.id _, HoArrow.isIso_id _, rfl, ext_val (by decide)⟩,
    ⟨HoArrow.id _, HoArrow.isIso_id _, rfl, ext_val (by decide)⟩⟩

/-- With the 2-morphisms going downwards the truth value of the target of a 2-morphism is at
most that of its source. -/
theorem src_of_tgt {i : ℕ} (e : HoArrow (monotoneSquareNerve false _⦋i⦌)) (a b : Fin (i + 1))
    (h : (square e.tgt).val a b 0 0 = true) : (square e.src).val a b 0 0 = true := by
  obtain ⟨c, rfl⟩ := HoArrow.exists_eq_ofEdge (X := monotoneSquareNerve false _⦋i⦌)
    (hasConstantPaths_discrete ((monotoneSquareRow false 1 i).obj (op ⦋0⦌))) e
  let s := square c
  have h₁ : s.val a b 0 1 = s.val a b 1 1 :=
    ((show MonoidChain (monotoneSquares false i 1) 1 from c).1 0 1).2 a b 0 1 (by decide)
  have h₂ := s.and₂ a b 0 0 1 le_rfl (by decide)
  have h₀ : s.val a b 1 1 = true := h
  rw [h₁, h₀, Bool.and_true] at h₂
  exact h₂

/-- A 2-morphism fixes the objects. -/
theorem object_eq {i : ℕ} (e : HoArrow (monotoneSquareNerve up _⦋i⦌)) (a : Fin (i + 1)) :
    (square e.src).val a a 0 0 = (square e.tgt).val a a 0 0 := by
  obtain ⟨c, rfl⟩ := HoArrow.exists_eq_ofEdge (X := monotoneSquareNerve up _⦋i⦌)
    (hasConstantPaths_discrete ((monotoneSquareRow up 1 i).obj (op ⦋0⦌))) e
  exact ((square c).glob a 1 1).symm

/-- With the 2-morphisms going downwards no 1-morphism from `Z` to the unit has a right
adjoint. -/
theorem not_isAdjointPair {l r : ((monotoneSquareNerve false _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (hs : (square l).val 0 0 0 0 = false) (ht : (square l).val 1 1 0 0 = true) :
    ¬ AdmitsAdjoints.IsAdjointPair (monotoneSquareNerve false) l r := by
  rintro ⟨ω, hω, ⟨e, -, hes, het⟩, -⟩
  obtain ⟨-, -, -, ε, -, -, -, -, -, -, -, -, -, -, -, -, hεs, hεt, -⟩ := hω
  let s := square ω
  have g₁ : s.val 1 1 0 0 = false := by
    have h := object_eq e 0
    rw [hes, het, hs] at h
    exact h.symm
  have g₂ : s.val 2 2 0 0 = true := by
    have h := object_eq e 1
    rw [hes, het, ht] at h
    exact h.symm
  have g₀ : s.val 0 2 0 0 = true := by
    have h := src_of_tgt ε 0 1
    rw [hεs, hεt] at h
    exact h g₂
  have k := s.and₁ 0 1 2 0 0 (by decide) (by decide)
  have k' := s.and₁ 0 1 1 0 0 (by decide) (by decide)
  rw [g₀, Bool.and_eq_true] at k
  rw [k.1, Bool.and_eq_true] at k'
  exact absurd (g₁.symm.trans k'.2) (by decide)

/-- With the 2-morphisms going upwards the truth value of the source of a 2-morphism is at most
that of its target. -/
theorem tgt_of_src {i : ℕ} (e : HoArrow (monotoneSquareNerve true _⦋i⦌)) (a b : Fin (i + 1))
    (h : (square e.src).val a b 0 0 = true) : (square e.tgt).val a b 0 0 = true := by
  obtain ⟨c, rfl⟩ := HoArrow.exists_eq_ofEdge (X := monotoneSquareNerve true _⦋i⦌)
    (hasConstantPaths_discrete ((monotoneSquareRow true 1 i).obj (op ⦋0⦌))) e
  let s := square c
  have h₁ : s.val a b 0 1 = s.val a b 0 0 :=
    ((show MonoidChain (monotoneSquares true i 1) 1 from c).1 0 1).2 a b 0 1 (by decide)
  have h₂ := s.and₂ a b 0 1 1 (by decide) le_rfl
  have h₀ : s.val a b 0 0 = true := h
  rw [h₁, h₀, Bool.true_and] at h₂
  exact h₂

/-- With the 2-morphisms going upwards no 1-morphism from the unit to `Z` has a right adjoint. -/
theorem not_isAdjointPair_up {l r : ((monotoneSquareNerve true _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (hs : (square l).val 0 0 0 0 = true) (ht : (square l).val 1 1 0 0 = false) :
    ¬ AdmitsAdjoints.IsAdjointPair (monotoneSquareNerve true) l r := by
  rintro ⟨ω, hω, ⟨e, -, hes, het⟩, -⟩
  obtain ⟨-, -, η, -, -, -, -, -, -, -, -, -, -, -, hηs, hηt, -⟩ := hω
  let s := square ω
  have g₁ : s.val 1 1 0 0 = true := by
    have h := object_eq e 0
    rw [hes, het, hs] at h
    exact h.symm
  have g₂ : s.val 2 2 0 0 = false := by
    have h := object_eq e 1
    rw [hes, het, ht] at h
    exact h.symm
  have g₃ : s.val 1 3 0 0 = true := by
    have h := tgt_of_src η 0 1
    rw [hηs, hηt] at h
    exact h g₁
  have k := s.and₁ 1 2 3 0 0 (by decide) (by decide)
  have k' := s.and₁ 1 2 2 0 0 (by decide) (by decide)
  rw [g₃, Bool.and_eq_true] at k
  rw [k.1, g₂, Bool.and_false] at k'
  exact absurd k' (by decide)

end monotoneSquareNerve

end HigherCat
