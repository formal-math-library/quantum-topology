import Canon.Bridge.Proofs.KhovanovRozansky.MarkedCommutator

/-!
# Maps of translated cubes that come from the chains of the codes

Every map of the translated marked cubes of two codes is the transfer of one map of their chains.
The two states of a row, or of a crossing, add up to the identity, so that the maps of single rows
and crossings are sums of the exchanges of basis elements: commutation with the exchanges at
matched factors gives back linearity over the outside.

## Main definitions

* `Canon.Bridge.KhovanovRozansky.transferBack`: a map of chains as a map of translated cubes.

## Main results

* `Canon.Bridge.KhovanovRozansky.sum_rowUnit_self`, `sum_wideUnit_self`: the two states of a row,
  of a crossing.
* `Canon.Bridge.KhovanovRozansky.isOutsideLinear_transferBack`: linearity over the outside.
-/

noncomputable section

namespace Canon.Bridge.KhovanovRozansky

open _root_.KhovanovRozansky (FactorGen DiscMatching)
open _root_.KhovanovRozansky.LinkMarking (genParity genHeight)
open Canon.LinkHomology.KhovanovRozansky (DiagramMatching)
open MatrixFactorization (paritySign)

section Units

variable {D : LinkDiagram} (μ : Canon.LinkHomology.KhovanovRozansky.LinkMarking D)

/-- The two states of a row add up to the identity. -/
theorem sum_rowUnit_self (r : Fin μ.numRows) (v : μ.Chain) :
    rowUnit μ r false false v + rowUnit μ r true true v = v := by
  funext s S
  rw [Pi.add_apply, Pi.add_apply, rowUnit_apply, rowUnit_apply]
  by_cases h : r ∈ S <;> simp [h, rowUnitSign, setMem]

/-- The two states of a crossing add up to the identity. -/
theorem sum_wideUnit_self (c : Fin D.numCrossings) (v : μ.Chain) :
    wideUnit μ c false false v + wideUnit μ c true true v = v := by
  funext s S
  rw [Pi.add_apply, Pi.add_apply, wideUnit_apply, wideUnit_apply]
  by_cases h : c ∈ s <;> simp [h, wideUnitSign, setMem]

end Units

variable {X Y : Σ P : Diagram.PD, P.Orientation} {n : ℕ}
  {m : _root_.KhovanovRozansky.LinkMarking X} {m' : _root_.KhovanovRozansky.LinkMarking Y}

/-- A map of the chains of the codes as a map of the translated cubes. -/
def transferBack (hm : AllLoopsMarked m) (hm' : AllLoopsMarked m')
    (g : m.Chain n →ₗ[ℚ] m'.Chain n) :
    (toLinkMarking X.2 m).Chain →ₗ[ℚ] (toLinkMarking Y.2 m').Chain :=
  (chainEquiv m' n hm').toLinearMap ∘ₗ g ∘ₗ (chainEquiv m n hm).symm.toLinearMap

variable (hm : AllLoopsMarked m) (hm' : AllLoopsMarked m')

/-- The transferred map intertwines the two identifications with chains of codes. -/
theorem transferBack_chainEquiv (g : m.Chain n →ₗ[ℚ] m'.Chain n) (v : m.Chain n) :
    transferBack hm hm' g (chainEquiv m n hm v) = chainEquiv m' n hm' (g v) :=
  congrArg (fun w => chainEquiv m' n hm' (g w)) ((chainEquiv m n hm).symm_apply_apply v)

/-- The transfer inverts. -/
theorem transferMap_transferBack (g : m.Chain n →ₗ[ℚ] m'.Chain n) :
    transferMap n hm hm' (transferBack hm hm' g) = g := by
  refine LinearMap.ext fun v => (chainEquiv m' n hm').injective ?_
  rw [chainEquiv_transferMap, transferBack_chainEquiv]

variable {p : ZMod 2} {h : ℤ} {g : m.Chain n →ₗ[ℚ] m'.Chain n}

/-- Commutation with the exchanges of an arc gives commutation with the maps of its row. -/
theorem rowUnit_arc_of_replaceGen {a : Fin m.linkArcs.length} {a' : Fin m'.linkArcs.length}
    (hg : ∀ (x y : Fin 2) (v : m.Chain n),
      g (m.replaceGen n (.inr (.inl a)) x y v) =
        (paritySign (p * (genParity n (m.kind (.inr (.inl a))) x +
            genParity n (m.kind (.inr (.inl a))) y)) *
          (h * (genHeight n (m.kind (.inr (.inl a))) y -
            genHeight n (m.kind (.inr (.inl a))) x)).negOnePow : ℤ) •
          m'.replaceGen n (.inr (.inl a')) x y (g v))
    (x y : Bool) (v : (toLinkMarking X.2 m).Chain) :
    transferBack hm hm' g (rowUnit (toLinkMarking X.2 m) (markedArcRow m a) x y v) =
      paritySign ((bit x + bit y) * p) • rowUnit (toLinkMarking Y.2 m') (markedArcRow m' a') x y
        (transferBack hm hm' g v) := by
  obtain ⟨v, rfl⟩ := (chainEquiv m n hm).surjective v
  obtain ⟨x, rfl⟩ : ∃ z : Fin 2, decide (z = 1) = x := ⟨if x then 1 else 0, by cases x <;> rfl⟩
  obtain ⟨y, rfl⟩ : ∃ z : Fin 2, decide (z = 1) = y := ⟨if y then 1 else 0, by cases y <;> rfl⟩
  rw [← chainEquiv_replaceGen_arc m n hm a x y v, transferBack_chainEquiv,
    transferBack_chainEquiv, hg, map_zsmul, chainEquiv_replaceGen_arc]
  refine congrArg₂ (fun (k : ℤ) w => k • w) ?_ rfl
  have hp : ∀ g : Fin 2, ((g : ℕ) : ZMod 2) = bit (decide (g = 1)) := by decide
  rw [negOnePow_eq_paritySign, ← paritySign_mul]
  simp only [genParity, genHeight, sub_zero, mul_zero, Int.cast_zero, add_zero]
  erw [hp, hp]
  rw [mul_comm]

/-- Commutation with the exchanges of a crossing gives commutation with the composites of the maps
of its wide edge and rows. -/
theorem unitTriple_of_replaceGen {c : X.1.Crossing} {c' : Y.1.Crossing}
    (hg : ∀ (a b : Bool × (Fin 2 ⊕ Fin 2)) (v : m.Chain n),
      g (m.replaceGen n (.inl c) a b v) =
        (paritySign (p * (genParity n (m.kind (.inl c)) a + genParity n (m.kind (.inl c)) b)) *
          (h * (genHeight n (m.kind (.inl c)) b - genHeight n (m.kind (.inl c)) a)).negOnePow : ℤ) •
          m'.replaceGen n (.inl c') a b (g v))
    (w w' x₀ y₀ x₁ y₁ : Bool) (v : (toLinkMarking X.2 m).Chain) :
    transferBack hm hm' g (wideUnit (toLinkMarking X.2 m) c w w'
        (rowUnit (toLinkMarking X.2 m) (markedRow m c 0) x₀ y₀
          (rowUnit (toLinkMarking X.2 m) (markedRow m c 1) x₁ y₁ v))) =
      paritySign ((bit w + bit w') * h + (bit x₀ + bit x₁ + (bit y₀ + bit y₁)) * p) •
        wideUnit (toLinkMarking Y.2 m') c' w w'
          (rowUnit (toLinkMarking Y.2 m') (markedRow m' c' 0) x₀ y₀
            (rowUnit (toLinkMarking Y.2 m') (markedRow m' c' 1) x₁ y₁
              (transferBack hm hm' g v))) := by
  obtain ⟨v, rfl⟩ := (chainEquiv m n hm).surjective v
  have hgen : ∀ z z' : Bool, ∃ r : Fin 2 ⊕ Fin 2,
      decide ((0 : Fin 2) ∈ crossingGen r) = z ∧ decide ((1 : Fin 2) ∈ crossingGen r) = z' := by
    decide
  obtain ⟨r, rfl, rfl⟩ := hgen x₀ x₁
  obtain ⟨r', rfl, rfl⟩ := hgen y₀ y₁
  have e := congrArg (transferBack hm hm' g)
    (chainEquiv_replaceGen_crossing m n hm c (w, r) (w', r') v).symm
  rw [transferBack_chainEquiv, hg, map_zsmul, chainEquiv_replaceGen_crossing,
    ← transferBack_chainEquiv hm hm'] at e
  simp only [crossingUnit, LinearMap.smul_apply, map_zsmul, LinearMap.comp_apply] at e
  rw [smul_comm] at e
  have e' := congrArg (paritySign ((bit (decide ((0 : Fin 2) ∈ crossingGen r)) +
    bit (decide ((0 : Fin 2) ∈ crossingGen r'))) * bit (decide ((1 : Fin 2) ∈ crossingGen r')))
      • ·) e
  simp only [smul_smul, MatrixFactorization.paritySign_mul_self, one_smul] at e'
  refine e'.trans (congrArg₂ (fun (j : ℤ) z => j • z) ?_ rfl)
  obtain ⟨pa, qa⟩ := crossingParities n
    (_root_.KhovanovRozansky.complex.isPositive _
      (_root_.KhovanovRozansky.linkOrientation X.1 X.2) c) (w, r)
  obtain ⟨pb, qb⟩ := crossingParities n
    (_root_.KhovanovRozansky.complex.isPositive _
      (_root_.KhovanovRozansky.linkOrientation X.1 X.2) c) (w', r')
  rw [negOnePow_eq_paritySign, ← paritySign_mul, Int.cast_mul, Int.cast_sub, CharTwo.sub_eq_add]
  erw [pa, pb, qa, qb]
  rw [← mul_assoc, MatrixFactorization.paritySign_mul_self, one_mul]
  refine congrArg _ ?_
  ring

/-- Commutation with the exchanges of a crossing gives commutation with the maps of its rows. -/
theorem rowUnit_crossing_of_replaceGen {c : X.1.Crossing} {c' : Y.1.Crossing}
    (hg : ∀ (a b : Bool × (Fin 2 ⊕ Fin 2)) (v : m.Chain n),
      g (m.replaceGen n (.inl c) a b v) =
        (paritySign (p * (genParity n (m.kind (.inl c)) a + genParity n (m.kind (.inl c)) b)) *
          (h * (genHeight n (m.kind (.inl c)) b - genHeight n (m.kind (.inl c)) a)).negOnePow : ℤ) •
          m'.replaceGen n (.inl c') a b (g v))
    (t : Fin 2) (x y : Bool) (v : (toLinkMarking X.2 m).Chain) :
    transferBack hm hm' g (rowUnit (toLinkMarking X.2 m) (markedRow m c t) x y v) =
      paritySign ((bit x + bit y) * p) • rowUnit (toLinkMarking Y.2 m') (markedRow m' c' t) x y
        (transferBack hm hm' g v) := by
  have hb : ∀ b : Bool, bit b + bit b = 0 := fun b => CharTwo.add_self_eq_zero _
  have T := unitTriple_of_replaceGen hm hm' hg
  have s₀ : ∀ w b : Bool,
      paritySign ((bit w + bit w) * (h : ZMod 2) + (bit x + bit b + (bit y + bit b)) * p) =
        paritySign ((bit x + bit y) * p) := fun w b => by
    rw [hb, zero_mul, zero_add, add_add_add_comm, hb, add_zero]
  have s₁ : ∀ w b : Bool,
      paritySign ((bit w + bit w) * (h : ZMod 2) + (bit b + bit x + (bit b + bit y)) * p) =
        paritySign ((bit x + bit y) * p) := fun w b => by
    rw [hb, zero_mul, zero_add, add_add_add_comm, hb, zero_add]
  have key : ∀ w, transferBack hm hm' g (wideUnit (toLinkMarking X.2 m) c w w
      (rowUnit (toLinkMarking X.2 m) (markedRow m c t) x y v)) =
      paritySign ((bit x + bit y) * p) • wideUnit (toLinkMarking Y.2 m') c' w w
        (rowUnit (toLinkMarking Y.2 m') (markedRow m' c' t) x y (transferBack hm hm' g v)) := by
    intro w
    rcases Fin.exists_fin_two.1 (⟨t, rfl⟩ : ∃ u, t = u) with rfl | rfl
    · conv_lhs => rw [← sum_rowUnit_self _ (markedRow m c 1) v]
      conv_rhs => rw [← sum_rowUnit_self _ (markedRow m' c' 1) (transferBack hm hm' g v)]
      simp only [map_add, smul_add]
      exact congrArg₂ (· + ·) ((T w w x y false false v).trans (congrArg (· • _) (s₀ _ _)))
        ((T w w x y true true v).trans (congrArg (· • _) (s₀ _ _)))
    · conv_lhs => rw [← sum_rowUnit_self _ (markedRow m c 0)
        (rowUnit (toLinkMarking X.2 m) _ x y v)]
      conv_rhs => rw [← sum_rowUnit_self _ (markedRow m' c' 0)
        (rowUnit (toLinkMarking Y.2 m') _ x y _)]
      simp only [map_add, smul_add]
      exact congrArg₂ (· + ·) ((T w w false false x y v).trans (congrArg (· • _) (s₁ _ _)))
        ((T w w true true x y v).trans (congrArg (· • _) (s₁ _ _)))
  refine Eq.trans (congrArg (transferBack hm hm' g) (sum_wideUnit_self (toLinkMarking X.2 m) c
    (rowUnit (toLinkMarking X.2 m) (markedRow m c t) x y v)).symm) ?_
  rw [map_add, key, key, ← smul_add]
  exact congrArg (_ • ·) (sum_wideUnit_self (toLinkMarking Y.2 m') c' _)

/-- Commutation with the exchanges of a crossing gives commutation with the maps of its wide
edge. -/
theorem wideUnit_of_replaceGen {c : X.1.Crossing} {c' : Y.1.Crossing}
    (hg : ∀ (a b : Bool × (Fin 2 ⊕ Fin 2)) (v : m.Chain n),
      g (m.replaceGen n (.inl c) a b v) =
        (paritySign (p * (genParity n (m.kind (.inl c)) a + genParity n (m.kind (.inl c)) b)) *
          (h * (genHeight n (m.kind (.inl c)) b - genHeight n (m.kind (.inl c)) a)).negOnePow : ℤ) •
          m'.replaceGen n (.inl c') a b (g v))
    (x y : Bool) (v : (toLinkMarking X.2 m).Chain) :
    transferBack hm hm' g (wideUnit (toLinkMarking X.2 m) c x y v) =
      paritySign ((bit x + bit y) * h) • wideUnit (toLinkMarking Y.2 m') c' x y
        (transferBack hm hm' g v) := by
  have hb : ∀ b : Bool, bit b + bit b = 0 := fun b => CharTwo.add_self_eq_zero _
  have T := unitTriple_of_replaceGen hm hm' hg
  have sgn : ∀ a b : Bool,
      paritySign ((bit x + bit y) * (h : ZMod 2) + (bit a + bit b + (bit a + bit b)) * p) =
        paritySign ((bit x + bit y) * h) := fun a b => by
    rw [add_add_add_comm, hb, hb, add_zero, zero_mul, add_zero]
  conv_lhs => rw [← sum_rowUnit_self _ (markedRow m c 0) v,
    ← sum_rowUnit_self _ (markedRow m c 1) v]
  conv_rhs => rw [← sum_rowUnit_self _ (markedRow m' c' 0) (transferBack hm hm' g v),
    ← sum_rowUnit_self _ (markedRow m' c' 1) (transferBack hm hm' g v)]
  simp only [map_add, smul_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (congrArg₂ (· + ·) ?_ ?_) <;>
  · exact (T x y _ _ _ _ v).trans (congrArg (· • _) (sgn _ _))

variable {σ : Fin X.1.numCrossings ≃. Fin Y.1.numCrossings}
  {τ : (toLinkMarking X.2 m).InternalMark ≃. (toLinkMarking Y.2 m').InternalMark}
  {α : Fin (toLinkMarking X.2 m).arcs.length ≃. Fin (toLinkMarking Y.2 m').arcs.length}
  {h₃ h₄ h₅}

/-- A map linear over the outside of a translated matching is the transfer of one linear over
the outside. -/
theorem isOutsideLinear_transferBack (hg : (discMatching m m' σ τ α).IsOutsideLinear n p h g) :
    DiagramMatching.IsOutsideLinear (D := X.1.toLinkDiagram X.2) (D' := Y.1.toLinkDiagram Y.2)
      ⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', hm, hm', σ, τ, α, h₃, h₄, h₅⟩ p (h : ZMod 2)
      (transferBack hm hm' g) := by
  have hc : ∀ c c', c' ∈ σ c → ∀ (a b : Bool × (Fin 2 ⊕ Fin 2)) (v : m.Chain n),
      g (m.replaceGen n (.inl c) a b v) =
        (paritySign (p * (genParity n (m.kind (.inl c)) a + genParity n (m.kind (.inl c)) b)) *
          (h * (genHeight n (m.kind (.inl c)) b - genHeight n (m.kind (.inl c)) a)).negOnePow : ℤ) •
          m'.replaceGen n (.inl c') a b (g v) := fun c c' hcc a b v => by
    have hs : crossingPositive c' = crossingPositive c := by
      have e := h₃ c c' hcc
      erw [crossingSigns c', crossingSigns c] at e
      exact Bool.not_inj e
    have hk : m.kind (.inl c) = m'.kind (.inl c') := congrArg Sum.inl hs.symm
    refine (hg.2 (.inl c) (.inl c') (mem_positionMatching_crossing.2 ⟨c', hcc, rfl⟩) hk a b
      v).trans ?_
    rw [cast_crossingGen n hk a, cast_crossingGen n hk b]
    rfl
  have sgn : ∀ {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module ℚ V] [Module ℚ W]
      {f : V →ₗ[ℚ] W} {A : V →ₗ[ℚ] V} {B : W →ₗ[ℚ] W} {k : ZMod 2},
      (∀ v, f (A v) = paritySign k • B (f v)) → f ∘ₗ A = (-1 : ℚ) ^ k.val • B ∘ₗ f := by
    intro V W _ _ _ _ f A B k hf
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.smul_apply, ← paritySign_cast_rat, LinearMap.comp_apply, LinearMap.comp_apply,
      Int.cast_smul_eq_zsmul]
    exact hf v
  have one : ∀ k : ZMod 2, (bit false + bit true) * k = k ∧ (bit true + bit false) * k = k :=
    fun k => by simp [bit]
  refine ⟨fun u u' hu v => ?_, fun r r' hr => ?_, fun c c' hcc => ?_⟩
  · obtain ⟨x, rfl⟩ := (internalMarkEquiv X.2 m).symm.surjective u
    obtain ⟨x', rfl⟩ := (internalMarkEquiv Y.2 m').symm.surjective u'
    obtain ⟨v, rfl⟩ := (chainEquiv m n hm).surjective v
    have e := congrArg (chainEquiv m' n hm') (hg.1 x x' (mem_markMatching.2 hu) v)
    have e₁ := chainEquiv_smul (n := n) hm (MvPolynomial.X x) v
    have e₂ := chainEquiv_smul (n := n) hm' (MvPolynomial.X x') (g v)
    rw [ringEquiv_X] at e₁ e₂
    refine (congrArg (transferBack hm hm' g) e₁.symm).trans ?_
    refine (transferBack_chainEquiv hm hm' g _).trans ?_
    exact e.trans (e₂.trans (congrArg _ (transferBack_chainEquiv hm hm' g v).symm))
  · rcases hr with ⟨c, c', t, hcc, rfl, rfl⟩ | ⟨j, j', hj, rfl, rfl⟩
    · have T := rowUnit_crossing_of_replaceGen hm hm' (hc c c' hcc) t
      exact ⟨sgn fun v => (T false true v).trans (by rw [(one p).1]; rfl),
        sgn fun v => (T true false v).trans (by rw [(one p).2]; rfl)⟩
    · obtain ⟨a, rfl⟩ := (arcEquiv m).surjective j
      obtain ⟨a', rfl⟩ := (arcEquiv m').surjective j'
      have T := rowUnit_arc_of_replaceGen hm hm' fun x y v =>
        hg.2 (.inr (.inl a)) (.inr (.inl a'))
          (mem_positionMatching_arc.2 ⟨_, hj, congrArg (Sum.inr ∘ Sum.inl)
            ((arcEquiv m').symm_apply_apply a')⟩) rfl x y v
      exact ⟨sgn fun v => (T false true v).trans (by rw [(one p).1]; rfl),
        sgn fun v => (T true false v).trans (by rw [(one p).2]; rfl)⟩
  · have T := wideUnit_of_replaceGen hm hm' (hc c c' hcc)
    exact ⟨sgn fun v => (T false true v).trans (by rw [(one _).1]; rfl),
      sgn fun v => (T true false v).trans (by rw [(one _).2]; rfl)⟩

end Canon.Bridge.KhovanovRozansky
