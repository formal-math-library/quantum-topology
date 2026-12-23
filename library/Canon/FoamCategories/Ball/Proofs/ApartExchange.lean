/-
Pieces in disjoint discs between four diagrams pass each other.
-/
import Canon.FoamCategories.Ball.Proofs.ApartExchange.Crossings
import Canon.FoamCategories.Ball.Proofs.ApartExchange.Renumbered
import Canon.Lemmas.FloerLinks.Interchange.Exchange
import Canon.Lemmas.FloerLinks.TangleMaps.Enlarge.Completions

/-!
# Local maps in disjoint discs pass each other

Between four diagrams around a square of changes in two disjoint discs the resolutions in the two
orders are determined by the first and the last choice, the pieces in either order give one map of
state spaces, and the signs of the renumberings differ only where the change in the first disc
changes the parity of the degree, so that its map vanishes.

## Main results

* `FloerLinks.LocalMaps.foamMap_exchange`: the pieces in either order.
* `FloerLinks.LocalMaps.hasApartExchange`: **pieces in disjoint discs pass each other.**
-/

noncomputable section

open CategoryTheory FoamCat GlFoam Set
open FloerLinks.MoveStep (crossingEnds crossingEnds_injective)

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {E A E₂ B : DrawnDiagram} {U W : Set (ℝ × ℝ)} {m₁ m₂ k n : ℕ} {d d' : ℤ}
  {σE : Equiv.Perm (Fin E.numCrossings)} {τE : Equiv.Perm (Fin E₂.numCrossings)}
  {σ : Equiv.Perm (Fin A.numCrossings)} {τ : Equiv.Perm (Fin B.numCrossings)}
  {hE : E.IsUncoloured} {hA : A.IsUncoloured} {hE₂ : E₂.IsUncoloured} {hB : B.IsUncoloured}
  {tf tg : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)}
  {f : GradedChainMap N E A d'} {f₂ : GradedChainMap N E₂ B d'}
  {gE : GradedChainMap N (renumber E σE) (renumber E₂ τE) d}
  {g : GradedChainMap N (renumber A σ) (renumber B τ) d}

/-- Combinations of maps that pass one by one pass. -/
theorem sum_comp_sum_eq {R M₁ M₂ M₃ M₄ ι κ : Type*} [CommRing R] [AddCommGroup M₁]
    [AddCommGroup M₂] [AddCommGroup M₃] [AddCommGroup M₄] [Module R M₁] [Module R M₂] [Module R M₃]
    [Module R M₄] [Fintype ι] [Fintype κ] (c : ι → R) (e : κ → R) (p : ι → M₁ →ₗ[R] M₂)
    (q : κ → M₂ →ₗ[R] M₄) (p' : ι → M₃ →ₗ[R] M₄) (q' : κ → M₁ →ₗ[R] M₃)
    (h : ∀ i j, (q j).comp (p i) = (p' i).comp (q' j)) :
    (∑ j, e j • q j).comp (∑ i, c i • p i) = (∑ i, c i • p' i).comp (∑ j, e j • q' j) :=
  LinearMap.ext fun x => by
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
      Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show q i (p j x) = p' j (q' i x) from LinearMap.congr_fun (h j i) x]
    exact smul_comm _ _ _

/-- **The resolutions around the square.** -/
theorem isSquare_resolution (hUW : Disjoint U W) (hEA : AgreeOutside E A U m₁)
    (hE₂B : AgreeOutside E₂ B U m₂) (hWE : AgreeOutside (renumber E σE) (renumber E₂ τE) W k)
    (hW : AgreeOutside (renumber A σ) (renumber B τ) W n) {r : E.State} {a : A.State}
    {s : E₂.State} {b : B.State} (hra : SameOuter E A m₁ r a) (hsb : SameOuter E₂ B m₂ s b)
    (hrs : SameOuter (renumber E σE) (renumber E₂ τE) k (renumberState σE hE r)
      (renumberState τE hE₂ s))
    (hab : SameOuter (renumber A σ) (renumber B τ) n (renumberState σ hA a)
      (renumberState τ hB b)) :
    Interchange.IsSquare N U W (E.resolution r) (A.resolution a) (E₂.resolution s)
      (B.resolution b) where
  strict := hEA.1
  strict' := hWE.1
  closed := hEA.2.1.isClosed
  closed' := hWE.2.1.isClosed
  disjoint := hUW
  arcs Γ hΓ := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hΓ
    rcases hΓ with rfl | rfl | rfl | rfl
    exacts [TangleMaps.isArcEnd_resolution hEA.1 hEA.2.2.1 hEA.2.2.2.2.2.1 r,
      TangleMaps.isArcEnd_resolution hEA.1 hEA.2.2.1 hEA.2.2.2.2.2.2.1 a,
      TangleMaps.isArcEnd_resolution hE₂B.1 hE₂B.2.2.1 hE₂B.2.2.2.2.2.1 s,
      TangleMaps.isArcEnd_resolution hE₂B.1 hE₂B.2.2.1 hE₂B.2.2.2.2.2.2.1 b]
  arcs' Γ hΓ := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hΓ
    rcases hΓ with rfl | rfl | rfl | rfl
    exacts [isArcEnd_of_renumber (isRenaming_renumber σE hE r)
        (TangleMaps.isArcEnd_resolution hWE.1 hWE.2.2.1 hWE.2.2.2.2.2.1 _),
      isArcEnd_of_renumber (isRenaming_renumber σ hA a)
        (TangleMaps.isArcEnd_resolution hW.1 hW.2.2.1 hW.2.2.2.2.2.1 _),
      isArcEnd_of_renumber (isRenaming_renumber τE hE₂ s)
        (TangleMaps.isArcEnd_resolution hWE.1 hWE.2.2.1 hWE.2.2.2.2.2.2.1 _),
      isArcEnd_of_renumber (isRenaming_renumber τ hB b)
        (TangleMaps.isArcEnd_resolution hW.1 hW.2.2.1 hW.2.2.2.2.2.2.1 _)]
  outer := outerSegments_resolution_congr hEA r a hra
  outerTop := outerSegments_resolution_congr hE₂B s b hsb
  outer' := (outerSegments_of_renumber (isRenaming_renumber σE hE r)).trans
    ((outerSegments_resolution_congr hWE _ _ hrs).trans
      (outerSegments_of_renumber (isRenaming_renumber τE hE₂ s)).symm)
  outerTop' := (outerSegments_of_renumber (isRenaming_renumber σ hA a)).trans
    ((outerSegments_resolution_congr hW _ _ hab).trans
      (outerSegments_of_renumber (isRenaming_renumber τ hB b)).symm)
  fillable Γ hΓ γ hγ := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hΓ
    rcases hΓ with rfl | rfl | rfl | rfl <;>
      exact (DrawnDiagram.hasIntegralSplitting_resolution _ N _).isFillable hγ

/-- **The pieces in either order** give one map, read between the resolutions themselves. -/
theorem foamMap_exchange (hUW : Disjoint U W) (hEA : AgreeOutside E A U m₁)
    (hE₂B : AgreeOutside E₂ B U m₂) (hWE : AgreeOutside (renumber E σE) (renumber E₂ τE) W k)
    (hW : AgreeOutside (renumber A σ) (renumber B τ) W n)
    (hf : IsLocalMapWith U m₁ tf f) (hf₂ : IsLocalMapWith U m₂ tf f₂)
    (hgE : IsLocalMapWith W k tg gE) (hg : IsLocalMapWith W n tg g) {r : E.State} {a : A.State}
    {s : E₂.State} {b : B.State} (hra : SameOuter E A m₁ r a) (hsb : SameOuter E₂ B m₂ s b)
    (hrs : SameOuter (renumber E σE) (renumber E₂ τE) k (renumberState σE hE r)
      (renumberState τE hE₂ s))
    (hab : SameOuter (renumber A σ) (renumber B τ) n (renumberState σ hA a)
      (renumberState τ hB b))
    (hr : innerState E₂ m₂ s = innerState E m₁ r) (ha : innerState B m₂ b = innerState A m₁ a)
    (hr' : innerState (renumber A σ) n (renumberState σ hA a) =
      innerState (renumber E σE) k (renumberState σE hE r))
    (hs' : innerState (renumber B τ) n (renumberState τ hB b) =
      innerState (renumber E₂ τE) k (renumberState τE hE₂ s)) :
    ∃ (F : StateSpace N ℤ (E.resolution r) →ₗ[SymPoly N ℤ] StateSpace N ℤ (E₂.resolution s))
      (G : StateSpace N ℤ (A.resolution a) →ₗ[SymPoly N ℤ] StateSpace N ℤ (B.resolution b)),
      (gE.component (renumberState σE hE r) (renumberState τE hE₂ s)).comp
          (renumberEquiv σE hE N r).toLinearMap = (renumberEquiv τE hE₂ N s).toLinearMap.comp F ∧
      (g.component (renumberState σ hA a) (renumberState τ hB b)).comp
          (renumberEquiv σ hA N a).toLinearMap = (renumberEquiv τ hB N b).toLinearMap.comp G ∧
      G.comp (f.component r a) = (f₂.component s b).comp F := by
  obtain ⟨Wf, hWf, ef⟩ := (hf r a).2 hra
  have h₂ := (hf₂ s b).2 hsb
  rw [hr, ha] at h₂
  obtain ⟨Wf₂, hWf₂, ef₂⟩ := h₂
  obtain ⟨V, hV, eV⟩ := exists_pieces_renumber hgE r s hrs rfl
  obtain ⟨V', hV', eV'⟩ := exists_pieces_renumber hg a b hab
    ((congrArg₂ tg hr' hs' :) : _ = tg (innerState (renumber E σE) k (renumberState σE hE r))
      (innerState (renumber E₂ τE) k (renumberState τE hE₂ s)))
  refine ⟨_, _, eV, eV', ?_⟩
  rw [ef, ef₂]
  exact sum_comp_sum_eq _ _ _ _ _ _ fun i j => Interchange.foamMap_comp_exchange
    (isSquare_resolution hUW hEA hE₂B hWE hW hra hsb hrs hab) (hWf i) (hWf₂ i) (hV' j) (hV j)

variable {O : Type} [Fintype O] {ends : O → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)}
  {p₁ p₂ q₁ q₂ : ℕ}
  {CE : Corner ends E σE m₁ k p₁ q₁} {CA : Corner ends A σ m₁ n p₂ q₁}
  {CS : Corner ends E₂ τE m₂ k p₁ q₂} {CB : Corner ends B τ m₂ n p₂ q₂}

/-- **The signs around the square** agree, or the change in the first disc changes the parity of
the degree. -/
theorem renumberSign_exchange (hEA : AgreeOutside E A U m₁) (hE₂B : AgreeOutside E₂ B U m₂)
    (hEE₂ : SameInside E E₂ U m₁ m₂) (hAB : SameInside A B U m₁ m₂)
    (hWE : AgreeOutside (renumber E σE) (renumber E₂ τE) W k)
    (hW : AgreeOutside (renumber A σ) (renumber B τ) W n)
    (hP : SameInside (renumber A σ) (renumber E σE) W n k)
    (hQ : SameInside (renumber B τ) (renumber E₂ τE) W n k)
    {r : E.State} {a : A.State} {s : E₂.State} {b : B.State}
    (hoa : ∀ o, CA.value a (.inl o) = CE.value r (.inl o))
    (hos : ∀ o, CS.value s (.inl o) = CE.value r (.inl o))
    (hob : ∀ o, CB.value b (.inl o) = CE.value r (.inl o))
    (hwa : ∀ j, CA.value a (.inr (.inr j)) = CE.value r (.inr (.inr j)))
    (hwb : ∀ j, CB.value b (.inr (.inr j)) = CS.value s (.inr (.inr j)))
    (hus : ∀ i, CS.value s (.inr (.inl i)) = CE.value r (.inr (.inl i)))
    (hub : ∀ i, CB.value b (.inr (.inl i)) = CA.value a (.inr (.inl i))) :
    renumberSign (D' := renumber A σ) σ a =
        renumberSign (D' := renumber E σE) σE r * renumberSign (D' := renumber E₂ τE) τE s *
          renumberSign (D' := renumber B τ) τ b ∨
      A.stateDegree a ≠ E.stateDegree r ∧ B.stateDegree b ≠ E₂.stateDegree s := by
  let vO : O → ZMod 2 := fun o => CE.value r (.inl o)
  let vP : Fin p₁ → ZMod 2 := fun i => CE.value r (.inr (.inl i))
  let vP' : Fin p₂ → ZMod 2 := fun i => CA.value a (.inr (.inl i))
  let vQ : Fin q₁ → ZMod 2 := fun j => CE.value r (.inr (.inr j))
  let vQ' : Fin q₂ → ZMod 2 := fun j => CS.value s (.inr (.inr j))
  have eE : (fun x => (CE.value r x : ZMod 2)) = Sum.elim vO (Sum.elim vP vQ) :=
    funext fun x => by rcases x with o | i | j <;> rfl
  have eA : (fun x => (CA.value a x : ZMod 2)) = Sum.elim vO (Sum.elim vP' vQ) :=
    funext fun x => by
      rcases x with o | i | j <;> simp only [Sum.elim_inl, Sum.elim_inr, vO, vP', vQ, hoa, hwa]
  have eS : (fun x => (CS.value s x : ZMod 2)) = Sum.elim vO (Sum.elim vP vQ') :=
    funext fun x => by
      rcases x with o | i | j <;> simp only [Sum.elim_inl, Sum.elim_inr, vO, vP, vQ', hos, hus]
  have eB : (fun x => (CB.value b x : ZMod 2)) = Sum.elim vO (Sum.elim vP' vQ') :=
    funext fun x => by
      rcases x with o | i | j <;>
        simp only [Sum.elim_inl, Sum.elim_inr, vO, vP', vQ', hob, hub, hwb]
  by_cases hodd : (∑ i, vP i) + ∑ i, vP' i = 0
  · left
    obtain ⟨hA₀, hAQ₁⟩ := CE.val_eq (C' := CA) hEA hP
    obtain ⟨hA₁, hAQ₂⟩ := CS.val_eq (C' := CB) hE₂B hQ
    obtain ⟨hB₀, hBP₁⟩ := CE.val_eq' (C' := CS) hWE hEE₂
    obtain ⟨hB₁, hBP₂⟩ := CA.val_eq' (C' := CB) hW hAB
    have inj : ∀ {D : DrawnDiagram} {π : Equiv.Perm (Fin D.numCrossings)} {m l p q : ℕ}
        (C : Corner ends D π m l p q),
        Function.Injective (fun o => (C.equiv (.inl o) : ℕ)) ∧
          Function.Injective fun o => (π (C.equiv (.inl o)) : ℕ) := fun C =>
      ⟨Fin.val_injective.comp (C.equiv.injective.comp Sum.inl_injective),
        Fin.val_injective.comp ((Equiv.injective _).comp
          (C.equiv.injective.comp Sum.inl_injective))⟩
    have key := inversions_square (a₀₀ := fun x => (CE.equiv x : ℕ))
      (b₀₀ := fun x => (σE (CE.equiv x) : ℕ)) (a₁₀ := fun x => (CA.equiv x : ℕ))
      (b₁₀ := fun x => (σ (CA.equiv x) : ℕ)) (a₀₁ := fun x => (CS.equiv x : ℕ))
      (b₀₁ := fun x => (τE (CS.equiv x) : ℕ)) (a₁₁ := fun x => (CB.equiv x : ℕ))
      (b₁₁ := fun x => (τ (CB.equiv x) : ℕ)) vO vP vP' vQ vQ' hA₀ hA₁ hAQ₁ hAQ₂
      (fun i i' => by simp only [CS.first, CE.first, Nat.add_lt_add_iff_left])
      (fun i i' => by simp only [CB.first, CA.first, Nat.add_lt_add_iff_left])
      hB₀ hB₁ hBP₁ hBP₂
      (fun j j' => by simp only [CA.second, CE.second, Nat.add_lt_add_iff_left])
      (fun j j' => by simp only [CB.second, CS.second, Nat.add_lt_add_iff_left])
      ⟨(inj CE).1, (inj CS).1, (inj CE).2, (inj CA).2⟩ CE.orders CA.orders CS.orders CB.orders
    rw [hodd, zero_mul] at key
    rw [CA.renumberSign_eq, CE.renumberSign_eq, CS.renumberSign_eq, CB.renumberSign_eq, eA, eE, eS,
      eB, ← paritySign_add, ← paritySign_add]
    refine congrArg _ ?_
    rw [← sub_eq_zero, CharTwo.sub_eq_add]
    linear_combination key
  · right
    have hne : ∀ {x y z : ZMod 2}, x + y ≠ 0 → x + z = y + z → False := fun {x y z} h e => h <| by
      rw [add_right_cancel e]
      exact CharTwo.add_self_eq_zero y
    have hE' := CE.cast_stateDegree r
    have hA' := CA.cast_stateDegree a
    have hS' := CS.cast_stateDegree s
    have hB' := CB.cast_stateDegree b
    rw [eE, Fintype.sum_sum_type, Fintype.sum_sum_type] at hE'
    rw [eA, Fintype.sum_sum_type, Fintype.sum_sum_type] at hA'
    rw [eS, Fintype.sum_sum_type, Fintype.sum_sum_type] at hS'
    rw [eB, Fintype.sum_sum_type, Fintype.sum_sum_type] at hB'
    simp only [Sum.elim_inl, Sum.elim_inr] at hE' hA' hS' hB'
    refine ⟨fun h => hne (z := (∑ o, vO o) + ∑ j, vQ j) hodd ?_,
      fun h => hne (z := (∑ o, vO o) + ∑ j, vQ' j) hodd ?_⟩
    · have := congrArg (Int.cast : ℤ → ZMod 2) h
      linear_combination hA' - this - hE'
    · have := congrArg (Int.cast : ℤ → ZMod 2) h
      linear_combination hB' - this - hS'

omit [Fintype O] in
/-- The choices between take from the first and the last what each map keeps. -/
theorem exists_middle_states (hE : E.IsUncoloured) (hA : A.IsUncoloured) (hE₂ : E₂.IsUncoloured)
    (hB : B.IsUncoloured) (r : E.State) (b : B.State) :
    ∃ (a : A.State) (s : E₂.State),
      (∀ o, CA.value a (.inl o) = CE.value r (.inl o)) ∧
      (∀ i, CB.value b (.inr (.inl i)) = CA.value a (.inr (.inl i))) ∧
      (∀ j, CA.value a (.inr (.inr j)) = CE.value r (.inr (.inr j))) ∧
      (∀ o, CS.value s (.inl o) = CE.value r (.inl o)) ∧
      (∀ i, CS.value s (.inr (.inl i)) = CE.value r (.inr (.inl i))) ∧
      ∀ j, CB.value b (.inr (.inr j)) = CS.value s (.inr (.inr j)) := by
  obtain ⟨a, ha⟩ := CA.exists_value hA (Sum.elim (fun o => CE.value r (.inl o))
    (Sum.elim (fun i => CB.value b (.inr (.inl i))) fun j => CE.value r (.inr (.inr j))))
    fun x => by
      rcases x with o | i | j
      exacts [CE.value_lt hE r _, CB.value_lt hB b _, CE.value_lt hE r _]
  obtain ⟨s, hs⟩ := CS.exists_value hE₂ (Sum.elim (fun o => CE.value r (.inl o))
    (Sum.elim (fun i => CE.value r (.inr (.inl i))) fun j => CB.value b (.inr (.inr j))))
    fun x => by
      rcases x with o | i | j
      exacts [CE.value_lt hE r _, CE.value_lt hE r _, CB.value_lt hB b _]
  exact ⟨a, s, fun o => congrFun ha (.inl o), fun i => (congrFun ha (.inr (.inl i))).symm,
    fun j => congrFun ha (.inr (.inr j)), fun o => congrFun hs (.inl o),
    fun i => congrFun hs (.inr (.inl i)), fun j => (congrFun hs (.inr (.inr j))).symm⟩

/-- With the signs, the two composites at one pair of middle choices are one. -/
theorem zsmul_exchange {R M₁ M₂ M₃ M₄ M₁' M₃' M₂' M₄' : Type*} [CommRing R] [AddCommGroup M₁]
    [AddCommGroup M₂] [AddCommGroup M₃] [AddCommGroup M₄] [AddCommGroup M₁'] [AddCommGroup M₃']
    [AddCommGroup M₂'] [AddCommGroup M₄'] [Module R M₁] [Module R M₂] [Module R M₃] [Module R M₄]
    [Module R M₁'] [Module R M₃'] [Module R M₂'] [Module R M₄'] {za zr zs zb : ℤ}
    (ρr : M₁ →ₗ[R] M₁') (ρa : M₂ →ₗ[R] M₂') (ρs : M₃ ≃ₗ[R] M₃') (ρb : M₄ →ₗ[R] M₄')
    {p : M₁ →ₗ[R] M₂} {p' : M₃ →ₗ[R] M₄} {q : M₂ →ₗ[R] M₄} {q' : M₁ →ₗ[R] M₃}
    {Q : M₂' →ₗ[R] M₄'} {Q' : M₁' →ₗ[R] M₃'} (hQ : Q.comp ρa = ρb.comp q)
    (hQ' : Q'.comp ρr = ρs.toLinearMap.comp q') (h : q.comp p = p'.comp q')
    (hsign : za = zr * zs * zb ∨ p = 0 ∧ p' = 0) :
    (Q.comp (za • ρa)).comp p =
      ((zb • ρb).comp p').comp ((zs • ρs.symm.toLinearMap).comp (Q'.comp (zr • ρr))) := by
  refine LinearMap.ext fun x => ?_
  have e₁ : Q (ρa (p x)) = ρb (p' (q' x)) :=
    (LinearMap.congr_fun hQ (p x)).trans (congrArg _ (LinearMap.congr_fun h x))
  have e₂ : ρs.symm (Q' (ρr x)) = q' x :=
    (congrArg _ (LinearMap.congr_fun hQ' x)).trans (ρs.symm_apply_apply _)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_zsmul, LinearEquiv.coe_coe, e₁, e₂,
    smul_smul]
  rcases hsign with hz | ⟨hp, hp'⟩
  · rw [hz]
  · rw [hp', LinearMap.zero_apply, map_zero, smul_zero, smul_zero]

/-- A summand of the composite through `A`. -/
theorem component_front {u : GradedChainMap N A (renumber A σ) 0}
    (hu : IsTracingMap (D := A) (D' := renumber A σ) PlaneIsotopy.refl σ u) (r : E.State)
    (a : A.State) (b : B.State) :
    ((FoamKom.compose u g).component a (renumberState τ hB b)).comp (f.component r a) =
      ((g.component (renumberState σ hA a) (renumberState τ hB b)).comp
        (renumberSign (D' := renumber A σ) σ a • (renumberEquiv σ hA N a).toLinearMap)).comp
        (f.component r a) := by
  rw [component_renumber_compose (hD := hA) hu g a, component_renumber (hD := hA) hu a]

/-- A summand of the composite through `E₂`. -/
theorem component_back {uE : GradedChainMap N E (renumber E σE) 0}
    {vE : GradedChainMap N (renumber E₂ τE) E₂ 0} {w : GradedChainMap N B (renumber B τ) 0}
    (huE : IsTracingMap (D := E) (D' := renumber E σE) PlaneIsotopy.refl σE uE)
    (hvE : IsTracingMap (D := renumber E₂ τE) (D' := E₂) PlaneIsotopy.refl τE.symm vE)
    (hw : IsTracingMap (D := B) (D' := renumber B τ) PlaneIsotopy.refl τ w)
    (r : E.State) (s : E₂.State) (b : B.State) :
    ((FoamKom.compose f₂ w).component s (renumberState τ hB b)).comp
        ((FoamKom.compose uE (FoamKom.compose gE vE)).component r s) =
      ((renumberSign (D' := renumber B τ) τ b • (renumberEquiv τ hB N b).toLinearMap).comp
        (f₂.component s b)).comp
        ((renumberSign (D' := renumber E₂ τE) τE s •
            (renumberEquiv τE hE₂ N s).symm.toLinearMap).comp
          ((gE.component (renumberState σE hE r) (renumberState τE hE₂ s)).comp
            (renumberSign (D' := renumber E σE) σE r •
              (renumberEquiv σE hE N r).toLinearMap))) := by
  rw [component_compose_renumber (hD := hB) f₂ hw s b, component_renumber (hD := hB) hw b,
    component_renumber_compose (hD := hE) huE _ r s,
    component_compose_unnumber (hD := hE₂) gE hvE _ s, component_unnumber (hD := hE₂) hvE s,
    component_renumber (hD := hE) huE r]
  exact congrArg _ (LinearMap.comp_assoc _ _ _)

/-- A summand through `A` vanishes unless both maps keep the choices outside their discs. -/
theorem component_front_eq_zero (hf : IsLocalMapWith U m₁ tf f) (hg : IsLocalMapWith W n tg g)
    {u : GradedChainMap N A (renumber A σ) 0}
    (hu : IsTracingMap (D := A) (D' := renumber A σ) PlaneIsotopy.refl σ u) {r : E.State}
    {a : A.State} {b : B.State}
    (h : SameOuter E A m₁ r a → ¬SameOuter (renumber A σ) (renumber B τ) n (renumberState σ hA a)
      (renumberState τ hB b)) :
    ((FoamKom.compose u g).component a (renumberState τ hB b)).comp (f.component r a) = 0 := by
  rw [component_front (hA := hA) hu r a b]
  by_cases h₁ : SameOuter E A m₁ r a
  · rw [(hg _ _).1 (h h₁), LinearMap.zero_comp, LinearMap.zero_comp]
  · rw [(hf r a).1 h₁, LinearMap.comp_zero]

/-- A summand through `E₂` vanishes unless both maps keep the choices outside their discs. -/
theorem component_back_eq_zero (hf₂ : IsLocalMapWith U m₂ tf f₂) (hgE : IsLocalMapWith W k tg gE)
    {uE : GradedChainMap N E (renumber E σE) 0} {vE : GradedChainMap N (renumber E₂ τE) E₂ 0}
    {w : GradedChainMap N B (renumber B τ) 0}
    (huE : IsTracingMap (D := E) (D' := renumber E σE) PlaneIsotopy.refl σE uE)
    (hvE : IsTracingMap (D := renumber E₂ τE) (D' := E₂) PlaneIsotopy.refl τE.symm vE)
    (hw : IsTracingMap (D := B) (D' := renumber B τ) PlaneIsotopy.refl τ w) {r : E.State}
    {s : E₂.State} {b : B.State}
    (h : SameOuter E₂ B m₂ s b → ¬SameOuter (renumber E σE) (renumber E₂ τE) k
      (renumberState σE hE r) (renumberState τE hE₂ s)) :
    ((FoamKom.compose f₂ w).component s (renumberState τ hB b)).comp
        ((FoamKom.compose uE (FoamKom.compose gE vE)).component r s) = 0 := by
  rw [component_back (hE := hE) (hE₂ := hE₂) huE hvE hw r s b]
  by_cases h₁ : SameOuter E₂ B m₂ s b
  · rw [(hgE _ _).1 (h h₁), LinearMap.zero_comp, LinearMap.comp_zero, LinearMap.comp_zero]
  · rw [(hf₂ s b).1 h₁, LinearMap.comp_zero, LinearMap.zero_comp]

/-- The components of the two composites agree, the kinds of crossings given. -/
theorem component_exchange_of_corners (CE : Corner ends E σE m₁ k p₁ q₁)
    (CA : Corner ends A σ m₁ n p₂ q₁) (CS : Corner ends E₂ τE m₂ k p₁ q₂)
    (CB : Corner ends B τ m₂ n p₂ q₂) (hpE : E.numCrossings = m₁ + p₁)
    (hqE : E.numCrossings = k + q₁) (hpA : A.numCrossings = m₁ + p₂)
    (hqA : A.numCrossings = n + q₁) (hpS : E₂.numCrossings = m₂ + p₁)
    (hqS : E₂.numCrossings = k + q₂) (hpB : B.numCrossings = m₂ + p₂)
    (hqB : B.numCrossings = n + q₂)
    (hE : E.IsUncoloured) (hA : A.IsUncoloured) (hE₂ : E₂.IsUncoloured) (hB : B.IsUncoloured)
    (hUW : Disjoint U W) (hEA : AgreeOutside E A U m₁)
    (hE₂B : AgreeOutside E₂ B U m₂) (hEE₂ : SameInside E E₂ U m₁ m₂)
    (hAB : SameInside A B U m₁ m₂) (hWE : AgreeOutside (renumber E σE) (renumber E₂ τE) W k)
    (hW : AgreeOutside (renumber A σ) (renumber B τ) W n)
    (hP : SameInside (renumber A σ) (renumber E σE) W n k)
    (hQ : SameInside (renumber B τ) (renumber E₂ τE) W n k)
    (hf : IsLocalMapWith U m₁ tf f) (hf₂ : IsLocalMapWith U m₂ tf f₂)
    (hgE : IsLocalMapWith W k tg gE) (hg : IsLocalMapWith W n tg g)
    {uE : GradedChainMap N E (renumber E σE) 0} {vE : GradedChainMap N (renumber E₂ τE) E₂ 0}
    {u : GradedChainMap N A (renumber A σ) 0} {w : GradedChainMap N B (renumber B τ) 0}
    (huE : IsTracingMap (D := E) (D' := renumber E σE) PlaneIsotopy.refl σE uE)
    (hvE : IsTracingMap (D := renumber E₂ τE) (D' := E₂) PlaneIsotopy.refl τE.symm vE)
    (hu : IsTracingMap (D := A) (D' := renumber A σ) PlaneIsotopy.refl σ u)
    (hw : IsTracingMap (D := B) (D' := renumber B τ) PlaneIsotopy.refl τ w)
    (r : E.State) (b : B.State) :
    (FoamKom.compose f (FoamKom.compose u g)).component r (renumberState τ hB b) =
      (FoamKom.compose (FoamKom.compose uE (FoamKom.compose gE vE))
        (FoamKom.compose f₂ w)).component r (renumberState τ hB b) := by
  classical
  rw [Window.component_compose f, Window.component_compose _ (FoamKom.compose f₂ w)]
  by_cases hO : ∀ o, CE.value r (.inl o) = CB.value b (.inl o)
  swap
  · refine (Finset.sum_eq_zero fun a _ => ?_).trans (Finset.sum_eq_zero fun s _ => ?_).symm
    · exact component_front_eq_zero (hA := hA) hf hg hu fun h₁ h₂ => hO fun o =>
        (((CE.sameOuter_iff (C' := CA) hEA hP r a).1 h₁).1 o).trans
          (((CA.sameOuter_iff' (C' := CB) hA hB hW hAB a b).1 h₂).1 o)
    · exact component_back_eq_zero (hE := hE) (hE₂ := hE₂) hf₂ hgE huE hvE hw fun h₁ h₂ => hO
        fun o => (((CE.sameOuter_iff' (C' := CS) hE hE₂ hWE hEE₂ r s).1 h₂).1 o).trans
          (((CS.sameOuter_iff (C' := CB) hE₂B hQ s b).1 h₁).1 o)
  obtain ⟨a, s, hoa, hub, hwa, hos, hus, hwb⟩ :=
    exists_middle_states (CE := CE) (CA := CA) (CS := CS) (CB := CB) hE hA hE₂ hB r b
  rw [Finset.sum_eq_single a (fun a' _ hne => ?_) (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single s (fun s' _ hne => ?_) (fun h => absurd (Finset.mem_univ _) h)]
  rotate_left
  · refine component_back_eq_zero (hE := hE) (hE₂ := hE₂) hf₂ hgE huE hvE hw fun h₁ h₂ => hne ?_
    obtain ⟨h₂o, h₂u⟩ := (CE.sameOuter_iff' (C' := CS) hE hE₂ hWE hEE₂ r s').1 h₂
    obtain ⟨-, h₁w⟩ := (CS.sameOuter_iff (C' := CB) hE₂B hQ s' b).1 h₁
    exact CS.eq_of_values (fun o => (h₂o o).symm.trans (hos o).symm)
      (fun i => (h₂u i).symm.trans (hus i).symm) fun j => (h₁w j).trans (hwb j)
  · refine component_front_eq_zero (hA := hA) hf hg hu fun h₁ h₂ => hne ?_
    obtain ⟨h₁o, h₁w⟩ := (CE.sameOuter_iff (C' := CA) hEA hP r a').1 h₁
    obtain ⟨-, h₂u⟩ := (CA.sameOuter_iff' (C' := CB) hA hB hW hAB a' b).1 h₂
    exact CA.eq_of_values (fun o => (h₁o o).symm.trans (hoa o).symm)
      (fun i => (h₂u i).trans (hub i)) fun j => (h₁w j).symm.trans (hwa j).symm
  have hob : ∀ o, CB.value b (.inl o) = CE.value r (.inl o) := fun o => (hO o).symm
  have hra : SameOuter E A m₁ r a :=
    (CE.sameOuter_iff (C' := CA) hEA hP r a).2 ⟨fun o => (hoa o).symm, fun j => (hwa j).symm⟩
  have hsb : SameOuter E₂ B m₂ s b :=
    (CS.sameOuter_iff (C' := CB) hE₂B hQ s b).2
      ⟨fun o => (hos o).trans (hob o).symm, fun j => (hwb j).symm⟩
  have hrs := (CE.sameOuter_iff' (C' := CS) hE hE₂ hWE hEE₂ r s).2
    ⟨fun o => (hos o).symm, fun i => (hus i).symm⟩
  have hab := (CA.sameOuter_iff' (C' := CB) hA hB hW hAB a b).2
    ⟨fun o => (hoa o).trans (hob o).symm, fun i => (hub i).symm⟩
  obtain ⟨F, G, hF, hG, hGF⟩ := foamMap_exchange hUW hEA hE₂B hWE hW hf hf₂ hgE hg hra hsb hrs hab
    (funext fun i => by
      rw [CS.innerState_eq hpS, CE.innerState_eq hpE]
      exact dite_congr rfl (fun h => hus _) fun _ => rfl)
    (funext fun i => by
      rw [CB.innerState_eq hpB, CA.innerState_eq hpA]
      exact dite_congr rfl (fun h => hub _) fun _ => rfl)
    (funext fun i => by
      rw [CA.innerState_eq' hA hqA, CE.innerState_eq' hE hqE]
      exact dite_congr rfl (fun h => hwa _) fun _ => rfl)
    (funext fun i => by
      rw [CB.innerState_eq' hB hqB, CS.innerState_eq' hE₂ hqS]
      exact dite_congr rfl (fun h => hwb _) fun _ => rfl)
  rw [component_front (hA := hA) hu r a b, component_back (hE := hE) (hE₂ := hE₂) huE hvE hw r s b]
  refine zsmul_exchange _ _ (renumberEquiv τE hE₂ N s) _ hG hF hGF ?_
  exact (renumberSign_exchange hEA hE₂B hEE₂ hAB hWE hW hP hQ hoa hos hob hwa hwb hus hub).imp id
    fun h => ⟨Window.component_eq_zero f h.1, Window.component_eq_zero f₂ h.2⟩

/-- The components of the two composites agree. -/
theorem component_exchange (hUW : Disjoint U W) (hEA : AgreeOutside E A U m₁)
    (hE₂B : AgreeOutside E₂ B U m₂) (hEE₂ : SameInside E E₂ U m₁ m₂)
    (hAB : SameInside A B U m₁ m₂) (hWE : AgreeOutside (renumber E σE) (renumber E₂ τE) W k)
    (hW : AgreeOutside (renumber A σ) (renumber B τ) W n)
    (hP : SameInside (renumber A σ) (renumber E σE) W n k)
    (hQ : SameInside (renumber B τ) (renumber E₂ τE) W n k)
    (hf : IsLocalMapWith U m₁ tf f) (hf₂ : IsLocalMapWith U m₂ tf f₂)
    (hgE : IsLocalMapWith W k tg gE) (hg : IsLocalMapWith W n tg g)
    {uE : GradedChainMap N E (renumber E σE) 0} {vE : GradedChainMap N (renumber E₂ τE) E₂ 0}
    {u : GradedChainMap N A (renumber A σ) 0} {w : GradedChainMap N B (renumber B τ) 0}
    (huE : IsTracingMap (D := E) (D' := renumber E σE) PlaneIsotopy.refl σE uE)
    (hvE : IsTracingMap (D := renumber E₂ τE) (D' := E₂) PlaneIsotopy.refl τE.symm vE)
    (hu : IsTracingMap (D := A) (D' := renumber A σ) PlaneIsotopy.refl σ u)
    (hw : IsTracingMap (D := B) (D' := renumber B τ) PlaneIsotopy.refl τ w)
    (r : E.State) (R : (renumber B τ).State) :
    (FoamKom.compose f (FoamKom.compose u g)).component r R =
      (FoamKom.compose (FoamKom.compose uE (FoamKom.compose gE vE))
        (FoamKom.compose f₂ w)).component r R := by
  classical
  have hE : E.IsUncoloured := hEA.2.2.2.1
  have hA : A.IsUncoloured := hEA.2.2.2.2.1
  have hE₂ : E₂.IsUncoloured := hE₂B.2.2.2.1
  have hB : B.IsUncoloured := hE₂B.2.2.2.2.1
  obtain ⟨b, rfl⟩ :=
    ((renumberMatch B τ).stateEquiv hB (uncoloured_renumber τ hB)).surjective R
  -- the four corners
  let ends : {c : Fin E.numCrossings // IsBetween E U W c} →
      (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := fun o => crossingEnds E o.1
  have hinj : Function.Injective ends := (crossingEnds_injective E).comp Subtype.val_injective
  have n₁ := hEE₂.2.1
  have n₂ := hAB.2.1
  have n₃ : A.numCrossings + k = E.numCrossings + n := hP.2.1
  have n₄ : B.numCrossings + k = E₂.numCrossings + n := hQ.2.1
  have l₁ := hEA.2.2.2.2.2.1.1
  have l₂ := hEA.2.2.2.2.2.2.1.1
  have l₃ := hE₂B.2.2.2.2.2.1.1
  have l₄ : k ≤ E.numCrossings := hWE.2.2.2.2.2.1.1
  have l₅ : k ≤ E₂.numCrossings := hWE.2.2.2.2.2.2.1.1
  obtain ⟨CE⟩ := exists_corner (p := E.numCrossings - m₁) (q := E.numCrossings - k) hinj hUW hEA
    hWE (fun o => ⟨o.1, o.2, rfl⟩) (fun c hc => ⟨⟨c, hc⟩, rfl⟩) (by omega) (by omega)
  obtain ⟨CA⟩ := exists_corner (p := A.numCrossings - m₁) (q := E.numCrossings - k) hinj hUW
    hEA.symm hW (fun o => exists_between_twin hEA o.2)
    (fun c hc => by
      obtain ⟨c', hc', e⟩ := exists_between_twin hEA.symm hc
      exact ⟨⟨c', hc'⟩, e.symm⟩) (by omega) (by omega)
  obtain ⟨CS⟩ := exists_corner (p := E.numCrossings - m₁) (q := E₂.numCrossings - k) hinj hUW
    hE₂B hWE.symm (fun o => exists_between_twin_renumber hWE o.2)
    (fun c hc => by
      obtain ⟨c', hc', e⟩ := exists_between_twin_renumber hWE.symm hc
      exact ⟨⟨c', hc'⟩, e.symm⟩) (by omega) (by omega)
  obtain ⟨CB⟩ := exists_corner (p := A.numCrossings - m₁) (q := E₂.numCrossings - k) hinj hUW
    hE₂B.symm hW.symm
    (fun o => by
      obtain ⟨c, hc, e⟩ := exists_between_twin hEA o.2
      obtain ⟨c', hc', e'⟩ := exists_between_twin_renumber hW hc
      exact ⟨c', hc', e'.trans e⟩)
    (fun c hc => by
      obtain ⟨c', hc', e⟩ := exists_between_twin_renumber hW.symm hc
      obtain ⟨c'', hc'', e'⟩ := exists_between_twin hEA.symm hc'
      exact ⟨⟨c'', hc''⟩, (e'.trans e).symm⟩) (by omega) (by omega)
  exact component_exchange_of_corners CE CA CS CB (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) hE hA hE₂ hB hUW hEA hE₂B hEE₂ hAB hWE hW hP hQ
    hf hf₂ hgE hg huE hvE hu hw r b

/-- **Pieces in disjoint discs pass each other.** -/
theorem hasApartExchange : HasApartExchange N := by
  intro E A E₂ B U W m₁ m₂ k n d d' σE τE σ τ hUW hEA hE₂B hEE₂ hAB hWE hW hP hQ tf tg f f₂ gE g hf
    hf₂ hgE hg uE vE wE u w huE hwE hu hw hwv
  obtain ⟨v, hv⟩ := exists_isTracingMap_unnumber τE hwE.1 N
  rw [homMk_eq_unnumber hwE hv hwv]
  refine Eq.trans ?_ (Eq.trans
    (FoamKom.homMk_eq_iff.2 (FoamKom.isHomotopic_of_eq (by omega) fun i => Sweep.component_ext
      (component_exchange hUW hEA hE₂B hEE₂ hAB hWE hW hP hQ hf hf₂ hgE hg huE hv hu hw) i) :
      FoamKom.homMk (X := (⟨E⟩ : FoamKom N)) (Y := ⟨renumber B τ⟩)
          (FoamKom.compose f (FoamKom.compose u g)) =
        FoamKom.homMk (FoamKom.compose (FoamKom.compose uE (FoamKom.compose gE v))
          (FoamKom.compose f₂ w))) ?_)
  · exact rfl
  · exact rfl

end FloerLinks.LocalMaps

end
