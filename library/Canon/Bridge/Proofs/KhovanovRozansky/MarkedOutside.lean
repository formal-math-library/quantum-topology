import Canon.Bridge.Proofs.KhovanovRozansky.MarkedReplace

/-!
# Linearity over the outside, carried to the chains of the code

A map of translated marked cubes that commutes, with signs, with the marks, the rows and the
changes of resolution at places matched outside a disc commutes, in the chains of the code, with
the exchanges of basis elements there.

## Main definitions

* `Canon.Bridge.KhovanovRozansky.transferMap`: a map of translated cubes as a map of the chains of
  the codes.

## Main results

* `Canon.Bridge.KhovanovRozansky.transferMap_X_smul`: it commutes with matched marks.
* `Canon.Bridge.KhovanovRozansky.transferMap_replaceGen_arc`,
  `Canon.Bridge.KhovanovRozansky.transferMap_replaceGen_crossing`: it commutes with the exchanges at
  matched factors.
-/

noncomputable section

namespace Canon.Bridge.KhovanovRozansky

open _root_.KhovanovRozansky (FactorGen LinkMarking)
open _root_.KhovanovRozansky.LinkMarking (genParity genHeight)
open MatrixFactorization (paritySign)

/-- The sign of a parity, as a rational number. -/
theorem paritySign_cast_rat (p : ZMod 2) : (paritySign p : ℚ) = (-1 : ℚ) ^ p.val := by
  fin_cases p <;> simp [paritySign] <;> decide

section Intertwining

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module ℚ V] [Module ℚ W]
  {f : V →ₗ[ℚ] W} {k k₁ k₂ : ZMod 2} {A A₁ A₂ : V →ₗ[ℚ] V} {B B₁ B₂ : W →ₗ[ℚ] W}

/-- Signed commutation of a map with composites. -/
theorem signed_comm_comp (h₁ : ∀ v, f (A₁ v) = paritySign k₁ • B₁ (f v))
    (h₂ : ∀ v, f (A₂ v) = paritySign k₂ • B₂ (f v)) (v : V) :
    f ((A₁ ∘ₗ A₂) v) = paritySign (k₁ + k₂) • (B₁ ∘ₗ B₂) (f v) := by
  rw [LinearMap.comp_apply, h₁, h₂, map_zsmul, smul_smul, paritySign_mul, LinearMap.comp_apply]

/-- Signed commutation of a map, from the same for the composites as linear maps. -/
theorem signed_comm_of_eq {p : ZMod 2} (h : f ∘ₗ A = (-1 : ℚ) ^ p.val • B ∘ₗ f) (v : V) :
    f (A v) = paritySign p • B (f v) := by
  rw [← Int.cast_smul_eq_zsmul ℚ, paritySign_cast_rat]
  exact LinearMap.congr_fun h v

end Intertwining

variable {D D' : LinkDiagram} {μ : Canon.LinkHomology.KhovanovRozansky.LinkMarking D}
  {μ' : Canon.LinkHomology.KhovanovRozansky.LinkMarking D'} {f : μ.Chain →ₗ[ℚ] μ'.Chain}
  {p : ZMod 2}

theorem rowUnit_comm {r : Fin μ.numRows} {r' : Fin μ'.numRows}
    (h : f ∘ₗ μ.rowUp r = (-1 : ℚ) ^ p.val • μ'.rowUp r' ∘ₗ f ∧
      f ∘ₗ μ.rowDown r = (-1 : ℚ) ^ p.val • μ'.rowDown r' ∘ₗ f) (x y : Bool) (v : μ.Chain) :
    f (rowUnit μ r x y v) = paritySign ((bit x + bit y) * p) • rowUnit μ' r' x y (f v) := by
  have hu := signed_comm_of_eq h.1
  have hd := signed_comm_of_eq h.2
  cases x <;> cases y <;>
    simp only [bit, Bool.false_eq_true, if_false, if_true, add_zero, zero_add, zero_mul, one_mul,
      add_mul]
  · rw [← CharTwo.add_self_eq_zero p]
    exact signed_comm_comp hd hu v
  · exact hu v
  · exact hd v
  · exact signed_comm_comp hu hd v

theorem wideUnit_comm {c : Fin D.numCrossings} {c' : Fin D'.numCrossings}
    (h : f ∘ₗ μ.wideUp c = (-1 : ℚ) ^ p.val • μ'.wideUp c' ∘ₗ f ∧
      f ∘ₗ μ.wideDown c = (-1 : ℚ) ^ p.val • μ'.wideDown c' ∘ₗ f) (x y : Bool) (v : μ.Chain) :
    f (wideUnit μ c x y v) = paritySign ((bit x + bit y) * p) • wideUnit μ' c' x y (f v) := by
  have hu := signed_comm_of_eq h.1
  have hd := signed_comm_of_eq h.2
  cases x <;> cases y <;>
    simp only [bit, Bool.false_eq_true, if_false, if_true, add_zero, zero_add, zero_mul, one_mul,
      add_mul]
  · rw [← CharTwo.add_self_eq_zero p]
    exact signed_comm_comp hd hu v
  · exact hu v
  · exact hd v
  · exact signed_comm_comp hu hd v

variable {X Y : Σ P : Diagram.PD, P.Orientation} {m : LinkMarking X} {m' : LinkMarking Y} (n : ℕ)

/-- A map of translated cubes as a map of the chains of the codes. -/
def transferMap (hm : AllLoopsMarked m) (hm' : AllLoopsMarked m')
    (g : (toLinkMarking X.2 m).Chain →ₗ[ℚ] (toLinkMarking Y.2 m').Chain) :
    m.Chain n →ₗ[ℚ] m'.Chain n :=
  (chainEquiv m' n hm').symm.toLinearMap ∘ₗ g ∘ₗ (chainEquiv m n hm).toLinearMap

variable (hm : AllLoopsMarked m) (hm' : AllLoopsMarked m')
  {g : (toLinkMarking X.2 m).Chain →ₗ[ℚ] (toLinkMarking Y.2 m').Chain}

theorem chainEquiv_transferMap (v : m.Chain n) :
    chainEquiv m' n hm' (transferMap n hm hm' g v) = g (chainEquiv m n hm v) :=
  (chainEquiv m' n hm').apply_symm_apply _

/-- The chains of the code and of the translation have the same scalars. -/
theorem chainEquiv_smul (a : MvPolynomial m.MarkVar ℚ) (v : m.Chain n) :
    chainEquiv m n hm (a • v) = ringEquiv m a • chainEquiv m n hm v := by
  refine chainEquiv_ext m n hm fun γ => ?_
  rw [chainEquiv_apply, Finsupp.smul_apply, smul_eq_mul, map_mul]
  show _ = ringEquiv m a * _
  rw [chainEquiv_apply, mul_smul_comm]

theorem transferMap_X_smul {x : m.MarkVar} {x' : m'.MarkVar}
    (h : ∀ w, g (markVariable X.2 m x • w) = markVariable Y.2 m' x' • g w) (v : m.Chain n) :
    transferMap n hm hm' g ((MvPolynomial.X x : MvPolynomial m.MarkVar ℚ) • v) =
      (MvPolynomial.X x' : MvPolynomial m'.MarkVar ℚ) • transferMap n hm hm' g v := by
  apply (chainEquiv m' n hm').injective
  rw [chainEquiv_transferMap, chainEquiv_smul, chainEquiv_smul, chainEquiv_transferMap,
    ringEquiv_X, ringEquiv_X, h]

variable {h : ℤ}

theorem transferMap_replaceGen_arc {a : Fin m.linkArcs.length} {a' : Fin m'.linkArcs.length}
    (hg : g ∘ₗ (toLinkMarking X.2 m).rowUp (markedArcRow m a) =
        (-1 : ℚ) ^ p.val • (toLinkMarking Y.2 m').rowUp (markedArcRow m' a') ∘ₗ g ∧
      g ∘ₗ (toLinkMarking X.2 m).rowDown (markedArcRow m a) =
        (-1 : ℚ) ^ p.val • (toLinkMarking Y.2 m').rowDown (markedArcRow m' a') ∘ₗ g)
    (x y : Fin 2) (v : m.Chain n) :
    transferMap n hm hm' g (m.replaceGen n (.inr (.inl a)) x y v) =
      (paritySign (p * (genParity n (m.kind (.inr (.inl a))) x +
          genParity n (m.kind (.inr (.inl a))) y)) *
        (h * (genHeight n (m.kind (.inr (.inl a))) y -
          genHeight n (m.kind (.inr (.inl a))) x)).negOnePow : ℤ) •
        m'.replaceGen n (.inr (.inl a')) x y (transferMap n hm hm' g v) := by
  apply (chainEquiv m' n hm').injective
  rw [chainEquiv_transferMap, map_zsmul, chainEquiv_replaceGen_arc, chainEquiv_replaceGen_arc,
    chainEquiv_transferMap, rowUnit_comm hg]
  refine congrArg₂ (fun (k : ℤ) w => k • w) ?_ rfl
  have hp : ∀ g : Fin 2, ((g : ℕ) : ZMod 2) = bit (decide (g = 1)) := by decide
  rw [negOnePow_eq_paritySign, ← paritySign_mul]
  simp only [genParity, genHeight, sub_zero, mul_zero, Int.cast_zero, add_zero]
  erw [hp, hp]
  rw [mul_comm]

theorem crossingParities (s : Bool) (g : Bool × (Fin 2 ⊕ Fin 2)) :
    genParity n (.inl s) g =
        bit (decide ((0 : Fin 2) ∈ crossingGen g.2)) + bit (decide ((1 : Fin 2) ∈ crossingGen g.2)) ∧
      ((genHeight n (.inl s) g : ℤ) : ZMod 2) = bit g.1 :=
  ⟨(show ∀ g : Fin 2 ⊕ Fin 2, Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) g =
      bit (decide ((0 : Fin 2) ∈ crossingGen g)) + bit (decide ((1 : Fin 2) ∈ crossingGen g)) by
        decide) g.2,
    (show ∀ s x : Bool, ((_root_.KhovanovRozansky.crossingHeight s x : ℤ) : ZMod 2) = bit x by
      decide) s g.1⟩

theorem transferMap_replaceGen_crossing {c : X.1.Crossing} {c' : Y.1.Crossing}
    (hrow : ∀ t, g ∘ₗ (toLinkMarking X.2 m).rowUp (markedRow m c t) =
        (-1 : ℚ) ^ p.val • (toLinkMarking Y.2 m').rowUp (markedRow m' c' t) ∘ₗ g ∧
      g ∘ₗ (toLinkMarking X.2 m).rowDown (markedRow m c t) =
        (-1 : ℚ) ^ p.val • (toLinkMarking Y.2 m').rowDown (markedRow m' c' t) ∘ₗ g)
    (hwide : g ∘ₗ (toLinkMarking X.2 m).wideUp c =
        (-1 : ℚ) ^ (h : ZMod 2).val • (toLinkMarking Y.2 m').wideUp c' ∘ₗ g ∧
      g ∘ₗ (toLinkMarking X.2 m).wideDown c =
        (-1 : ℚ) ^ (h : ZMod 2).val • (toLinkMarking Y.2 m').wideDown c' ∘ₗ g)
    (a b : Bool × (Fin 2 ⊕ Fin 2)) (v : m.Chain n) :
    transferMap n hm hm' g (m.replaceGen n (.inl c) a b v) =
      (paritySign (p * (genParity n (m.kind (.inl c)) a + genParity n (m.kind (.inl c)) b)) *
        (h * (genHeight n (m.kind (.inl c)) b - genHeight n (m.kind (.inl c)) a)).negOnePow : ℤ) •
        m'.replaceGen n (.inl c') a b (transferMap n hm hm' g v) := by
  apply (chainEquiv m' n hm').injective
  rw [chainEquiv_transferMap, map_zsmul, chainEquiv_replaceGen_crossing,
    chainEquiv_replaceGen_crossing, chainEquiv_transferMap, crossingUnit, crossingUnit,
    LinearMap.smul_apply, LinearMap.smul_apply, map_zsmul]
  erw [signed_comm_comp (wideUnit_comm hwide a.1 b.1)
    (fun v => signed_comm_comp (rowUnit_comm (hrow 0) _ _) (rowUnit_comm (hrow 1) _ _) v)]
  rw [smul_smul, smul_smul, mul_comm (paritySign _) (paritySign _)]
  refine congrArg₂ (fun (k : ℤ) w => k • w) ?_ rfl
  refine congrArg (· * _) ?_
  obtain ⟨pa, qa⟩ := crossingParities n
    (_root_.KhovanovRozansky.complex.isPositive _ (_root_.KhovanovRozansky.linkOrientation X.1 X.2) c)
    a
  obtain ⟨pb, qb⟩ := crossingParities n
    (_root_.KhovanovRozansky.complex.isPositive _ (_root_.KhovanovRozansky.linkOrientation X.1 X.2) c)
    b
  rw [negOnePow_eq_paritySign, ← paritySign_mul, Int.cast_mul, Int.cast_sub, CharTwo.sub_eq_add]
  erw [pa, pb, qa, qb]
  refine congrArg _ ?_
  ring

end Canon.Bridge.KhovanovRozansky
