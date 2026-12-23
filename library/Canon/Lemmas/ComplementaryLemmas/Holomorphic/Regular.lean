import Canon.Lemmas.ComplementaryLemmas.Holomorphic.Irregular
import Canon.Lemmas.ComplementaryLemmas.Holomorphic.Symbol

/-!
# Modules with a regular filtration

The module over the differential operators on the complex line with one generator and the relation
`a d/dz + b` has a regular filtration if the symbol of the relation has simple zeros. So have the
module of the function `1 / z`, with the relation `z d/dz + 1`, and the module of the delta function
at the origin, with the relation `z`.

## Main results

* `ComplementaryLemmas.Holomorphic.Line.hasRegularFiltration_poleModule`
* `ComplementaryLemmas.Holomorphic.Line.hasRegularFiltration_deltaModule`
-/

universe u v

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry
open ClassicalLanglands.DerivedTensor
open scoped Manifold ContDiff

namespace ComplementaryLemmas.Holomorphic

section Filtration

variable {D : Type u} [Ring D] {F : ℕ → AddSubgroup D} {N : ModuleCat.{v} D} {e : N}

theorem generatedPiece_singleton (j : ℕ) :
    generatedPiece (fun j => (F j : Set D)) {(e, 0)} j = cyclicPiece F e j := by
  refine le_antisymm ((AddSubgroup.closure_le _).2 ?_) ?_
  · rintro _ ⟨m, l, hm, -, P, hP, rfl⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Finset.mem_singleton.1 hm)
    exact ⟨P, hP, rfl⟩
  · rintro _ ⟨P, hP, rfl⟩
    exact AddSubgroup.subset_closure ⟨e, 0, Finset.mem_singleton_self _, j.zero_le, P, hP, rfl⟩

variable (F) in
/-- The operators that are zero or of order less than `n`. -/
def operatorsBelow (n : ℕ) : Set D := {P | P = 0 ∨ ∃ m < n, P ∈ F m}

theorem smul_mem_pieceBefore (hmono : Monotone F) {n : ℕ} {P : D} (hP : P ∈ operatorsBelow F n) :
    P • e ∈ pieceBefore (fun j => (F j : Set D)) {(e, 0)} n := by
  obtain rfl | ⟨m, hm, hP⟩ := hP
  · rw [zero_smul]
    exact zero_mem _
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hm)
    exact (generatedPiece_singleton n).ge ⟨P, hmono (Nat.le_of_lt_succ hm) hP, rfl⟩

theorem exists_of_mem_pieceBefore {n : ℕ} {m : N}
    (hm : m ∈ pieceBefore (fun j => (F j : Set D)) {(e, 0)} n) :
    ∃ P ∈ operatorsBelow F n, P • e = m := by
  rcases n with - | n
  · exact ⟨0, .inl rfl, (zero_smul D e).trans (AddSubgroup.mem_bot.1 hm).symm⟩
  · obtain ⟨P, hP, h⟩ := (generatedPiece_singleton n).le hm
    exact ⟨P, .inr ⟨n, n.lt_succ_self, hP⟩, h⟩

/-- A cyclic module with the relation `r` has a regular filtration if an operator has lower order
modulo `r` whenever some power of it does. -/
theorem hasRegularFiltration_of_forall_pow (hmono : Monotone F)
    (hmul : ∀ {i j P Q}, P ∈ F i → Q ∈ F j → P * Q ∈ F (i + j)) (h1 : 1 ∈ F 0)
    (hF : ∀ Q, ∃ j, Q ∈ F j) (he : ∀ m : N, ∃ Q : D, Q • e = m) {r : D} (hr : r • e = 0)
    (hr' : ∀ Q : D, Q • e = 0 → ∃ T, Q = T * r)
    (hcomm : ∀ {i j P Q}, P ∈ F i → Q ∈ F j → P * Q - Q * P ∈ operatorsBelow F (i + j))
    (h : ∀ {i P}, P ∈ F i → ∀ n, ∀ Q ∈ operatorsBelow F (n * i), ∀ T, P ^ n = Q + T * r →
      ∃ Q' ∈ operatorsBelow F i, ∃ T', P = Q' + T' * r) :
    HasRegularFiltration (fun j => (F j : Set D)) N := by
  refine ⟨{(e, 0)}, fun m => ?_, fun i P hP hP' j m hm => ?_⟩
  · obtain ⟨Q, rfl⟩ := he m
    obtain ⟨j, hj⟩ := hF Q
    exact ⟨j, (generatedPiece_singleton j).ge ⟨Q, hj, rfl⟩⟩
  · obtain ⟨n, hn⟩ := hP'
    obtain ⟨Q, hQ, hQ'⟩ := exists_of_mem_pieceBefore
      (hn 0 e ((generatedPiece_singleton 0).ge ⟨1, h1, one_smul D e⟩))
    obtain ⟨T, hT⟩ := hr' (P ^ n - Q) (by rw [sub_smul, hQ', sub_self])
    obtain ⟨Q', hQ', T', h2⟩ := h hP n Q hQ T (sub_eq_iff_eq_add'.1 hT)
    obtain ⟨R, hR, rfl⟩ := (generatedPiece_singleton j).le hm
    have h3 : P • R • e = (R * Q') • e + (P * R - R * P) • e := by
      have h4 : P • e = Q' • e := by rw [h2, add_smul, mul_smul, hr, smul_zero, add_zero]
      rw [mul_smul, ← h4, sub_smul, mul_smul, mul_smul, add_sub_cancel]
    change P • R • e ∈ _
    rw [h3]
    refine add_mem (smul_mem_pieceBefore hmono ?_) (smul_mem_pieceBefore hmono (hcomm hP hR))
    obtain rfl | ⟨k, hk, h4⟩ := hQ'
    · exact .inl (mul_zero R)
    · exact .inr ⟨j + k, by omega, hmul hR h4⟩

end Filtration

namespace Line

variable {U V W : Opens ℂ} {x : TopCat.of ℂ}

theorem germ_mem_operatorsBelow {n : ℕ} (hx : x ∈ U) {Q : Op U} (hQ : HasOrderLT n Q) :
    germ hx Q ∈ operatorsBelow (orderSubgroup x) n := by
  obtain rfl | ⟨m, hm, h⟩ := hQ
  · exact .inl (map_zero _)
  · exact .inr ⟨m, hm, germ_mem_germsOfOrder hx h⟩

theorem exists_of_mem_operatorsBelow {n : ℕ} {P : OpGerm x}
    (hP : P ∈ operatorsBelow (orderSubgroup x) n) :
    ∃ (U : Opens ℂ) (hx : x ∈ U) (Q : Op U), HasOrderLT n Q ∧ germ hx Q = P := by
  obtain rfl | ⟨m, hm, h⟩ := hP
  · exact ⟨⊤, Opens.mem_top x, 0, .inl rfl, map_zero _⟩
  · obtain ⟨U, hx, Q, hQ, rfl⟩ := exists_of_mem_germsOfOrder h
    exact ⟨U, hx, Q, .inr ⟨m, hm, hQ⟩, rfl⟩

theorem HasOrderLT.restrictOp {n : ℕ} {Q : Op U} (hQ : HasOrderLT n Q) (h : V ≤ U) :
    HasOrderLT n (restrictOp h Q) := by
  obtain rfl | ⟨m, hm, hQ⟩ := hQ
  · exact .inl (map_zero _)
  · exact .inr ⟨m, hm, hQ.restrictOp h⟩

/-- The stalks of the module with the relation `a d/dz + b` have a regular filtration if the symbol
of the relation has simple zeros. -/
theorem hasRegularFiltration_of_exact {a b : Fn ⊤} {d : ℕ} (hd : d ≤ 1)
    (hr : HasOrderLE d (firstOrder a b))
    (hc : ∀ (V : Opens ℂ) (f : Fn V), f * symbol d (restrictOp le_top (firstOrder a b)) = 0 → f = 0)
    (hc' : ∀ V : Opens ℂ, IsRadical (symbol d (restrictOp (le_top : V ≤ ⊤) (firstOrder a b))))
    {M : SheafOfModules.{0} (operatorSheaf 𝓘(ℂ) ℂ)} {g : SheafOfModules.unit _ ⟶ M} [Epi g]
    {w : firstOrderMap a b ≫ g = 0} (h : (ShortComplex.mk (firstOrderMap a b) g w).Exact)
    (x : TopCat.of ℂ) :
    HasRegularFiltration (germsOfOrder 𝓘(ℂ) ℂ x) (stalkObj M.val x) := by
  refine hasRegularFiltration_of_forall_pow (F := orderSubgroup x) (orderSubgroup_mono x)
    mul_mem_orderSubgroup ?_ (fun Q => ?_) (CyclicModule.exists_smul_generator_eq g)
    (CyclicModule.relation_smul_generator w x) (fun Q => CyclicModule.smul_generator_eq_zero h)
    (fun hP hQ => ?_) fun {i P} hP n Q hQ T hT => ?_
  · rw [← map_one (germ (Opens.mem_top x)), ← map_one (mulOp ⊤)]
    exact germ_mem_germsOfOrder _ (hasOrderLE_mulOp 1 0)
  · obtain ⟨U, hx, Q, n, hQ, rfl⟩ := exists_germ_eq Q
    exact ⟨n, germ_mem_germsOfOrder hx hQ⟩
  · obtain ⟨U, hx, P, Q, hP', hQ', rfl, rfl⟩ := exists_germ_pair_of_mem hP hQ
    rw [← map_mul, ← map_mul, ← map_sub]
    exact germ_mem_operatorsBelow hx (hasOrderLT_commutator hP' hQ')
  · obtain ⟨U₁, h₁, P, hP', rfl⟩ := exists_of_mem_germsOfOrder hP
    obtain ⟨U₂, h₂, Q, hQ', rfl⟩ := exists_of_mem_operatorsBelow hQ
    obtain ⟨U₃, h₃, T, k, hT', rfl⟩ := exists_germ_eq T
    have i₁ : U₁ ⊓ U₂ ⊓ U₃ ≤ U₁ := inf_le_left.trans inf_le_left
    have i₂ : U₁ ⊓ U₂ ⊓ U₃ ≤ U₂ := inf_le_left.trans inf_le_right
    have i₃ : U₁ ⊓ U₂ ⊓ U₃ ≤ U₃ := inf_le_right
    have hx : x ∈ U₁ ⊓ U₂ ⊓ U₃ := ⟨⟨h₁, h₂⟩, h₃⟩
    rw [relation_firstOrderMap, ← germ_restrictOp le_top hx, ← germ_restrictOp i₁ hx,
      ← germ_restrictOp i₂ hx, ← germ_restrictOp i₃ hx, ← map_pow, ← map_mul, ← map_add,
      ← sub_eq_zero, ← map_sub] at hT
    obtain ⟨V, hV, hx', h1⟩ := exists_restrictOp_eq_zero hT
    rw [map_sub, map_add, map_mul, map_pow, sub_eq_zero] at h1
    obtain ⟨Q', T', h2, h3⟩ := exists_eq_add_mul hd (hr.restrictOp le_top) (hc V) (hc' V)
      (hP'.restrictOp (hV.trans i₁)) (hQ'.restrictOp (hV.trans i₂)) (hT'.restrictOp (hV.trans i₃))
      h1
    refine ⟨_, germ_mem_operatorsBelow hx' h2, germ hx' T', ?_⟩
    rw [relation_firstOrderMap, ← germ_restrictOp le_top hx', ← map_mul, ← map_add, ← h3]
    exact (germ_restrictOp (hV.trans i₁) hx' P).symm

/-- The stalk at `x` of the module with the relation `a d/dz + b` is not zero if the symbol of the
relation is no unit near `x`. -/
theorem generator_ne_zero_of_exact {a b : Fn ⊤} {d : ℕ} (hr : HasOrderLE d (firstOrder a b))
    (hc : ∀ (V : Opens ℂ) (f : Fn V), f * symbol d (restrictOp le_top (firstOrder a b)) = 0 → f = 0)
    (hx : ∀ V : Opens ℂ, x ∈ V →
      0 < d ∨ ¬ IsUnit (symbol d (restrictOp (le_top : V ≤ ⊤) (firstOrder a b))))
    {M : SheafOfModules.{0} (operatorSheaf 𝓘(ℂ) ℂ)} {g : SheafOfModules.unit _ ⟶ M}
    {w : firstOrderMap a b ≫ g = 0} (h : (ShortComplex.mk (firstOrderMap a b) g w).Exact) :
    CyclicModule.generator g x ≠ 0 := fun h0 => by
  obtain ⟨T, hT⟩ := CyclicModule.smul_generator_eq_zero h
    ((CyclicModule.ringGerm_smul_generator g (Opens.mem_top x) (1 : Op ⊤)).trans h0)
  obtain ⟨U, hU, T, k, hT', rfl⟩ := exists_germ_eq T
  have h1 : germ hU (1 - T * restrictOp le_top (firstOrder a b)) = 0 := by
    rw [map_sub, map_mul, germ_restrictOp, ← relation_firstOrderMap, ← hT, map_one, sub_eq_zero]
    exact (map_one (germ (Opens.mem_top x))).symm
  obtain ⟨V, hV, hV', h2⟩ := exists_restrictOp_eq_zero h1
  rw [map_sub, map_mul, map_one, sub_eq_zero] at h2
  have h3 : HasOrderLE 0 (1 : Op V) := map_one (mulOp V) ▸ hasOrderLE_mulOp 1 0
  obtain ⟨h4, h5⟩ := dvd_symbol_mul (hr.restrictOp le_top) (hc V) (hT'.restrictOp hV) (h2 ▸ h3)
  have h6 : restrictOp hV T * restrictOp le_top (firstOrder a b) = 1 := h2.symm
  rw [h6, ← map_one (mulOp V)] at h4 h5
  rw [symbol_mulOp] at h4
  refine (hx V hV').elim (fun hd => ?_) fun hd => hd (isUnit_of_dvd_one h4)
  exact one_ne_zero (α := ℂ)
    (congrArg (fun f : Fn V => f ⟨x, hV'⟩) (mulOp_injective V ((h5 hd).trans (map_zero _).symm)))

/-- The coordinate is no zero divisor. -/
theorem eq_zero_of_mul_coord {f : Fn V} (hf : f * coord V = 0) : f = 0 :=
  eq_zero_of_coord_sq_mul V f (by
    have h : restrictFunctions 𝓘(ℂ) (le_top : V ≤ ⊤) (coord ⊤ ^ 2) = coord V ^ 2 := map_pow _ _ 2
    rw [h, sq, mul_assoc, mul_comm (coord V) f, hf, mul_zero])

/-- The coordinate has simple zeros. -/
theorem isRadical_coord (V : Opens ℂ) : IsRadical (coord V) := by
  rintro n f ⟨t, ht⟩
  have h0 : extend f 0 = 0 ∧ DifferentiableOn ℂ (dslope (extend f) 0) V := by
    by_cases h : (0 : ℂ) ∈ V
    · have h1 : f ⟨0, h⟩ ^ n = 0 * t ⟨0, h⟩ := congrArg (fun f : Fn V => f ⟨0, h⟩) ht
      rw [zero_mul] at h1
      exact ⟨(extend_apply f ⟨0, h⟩).trans (eq_zero_of_pow_eq_zero h1),
        (Complex.differentiableOn_dslope (V.isOpen.mem_nhds h)).2 (differentiableOn_extend f)⟩
    · exact ⟨Function.extend_apply' _ _ _ fun ⟨z, hz⟩ => h (hz ▸ z.2),
        (differentiableOn_dslope_of_notMem h).2 (differentiableOn_extend f)⟩
  refine ⟨ofDiff V _ h0.2, ContMDiffMap.ext fun z => ?_⟩
  have h1 := sub_smul_dslope (extend f) 0 (z : ℂ)
  rw [h0.1, sub_zero, sub_zero, extend_apply] at h1
  exact h1.symm

theorem hasOrderLE_firstOrder (a b : Fn ⊤) : HasOrderLE 1 (firstOrder a b) :=
  (pow_one (partialOp ⊤) ▸ hasOrderLE_mulOp_mul_partialOp_pow a 1).add (hasOrderLE_mulOp b 1)

theorem symbol_firstOrder (a b : Fn ⊤) (V : Opens ℂ) :
    symbol 1 (restrictOp le_top (firstOrder a b)) = restrictFunctions 𝓘(ℂ) (le_top : V ≤ ⊤) a := by
  have h : restrictOp (le_top : V ≤ ⊤) (firstOrder a b) =
      mulOp V (restrictFunctions 𝓘(ℂ) le_top a) * partialOp V ^ 1 +
        mulOp V (restrictFunctions 𝓘(ℂ) le_top b) := by
    rw [pow_one]
    rfl
  rw [h, map_add, symbol_mulOp_mul_partialOp_pow,
    symbol_eq_zero Nat.zero_lt_one (hasOrderLE_mulOp _ 0), add_zero]

theorem firstOrder_zero (b : Fn ⊤) : firstOrder 0 b = mulOp ⊤ b := by
  rw [firstOrder, map_zero, zero_mul, zero_add]

theorem symbol_firstOrder_zero (b : Fn ⊤) (V : Opens ℂ) :
    symbol 0 (restrictOp le_top (firstOrder 0 b)) = restrictFunctions 𝓘(ℂ) (le_top : V ≤ ⊤) b := by
  rw [firstOrder_zero, restrictOp_mulOp, symbol_mulOp]

/-- The module with one generator and the relation `z d/dz + 1`, which the function `1 / z`
satisfies. -/
abbrev poleModule : SheafOfModules.{0} (operatorSheaf 𝓘(ℂ) ℂ) :=
  cokernel (firstOrderMap (coord ⊤) 1)

theorem isFinitePresentation_poleModule : poleModule.IsFinitePresentation :=
  CyclicModule.isFinitePresentation (ShortComplex.exact_cokernel (firstOrderMap (coord ⊤) 1))

theorem subsingleton_ext_poleModule (x : TopCat.of ℂ) (i : ℕ) (hi : i < Module.finrank ℂ ℂ) :
    Subsingleton (Abelian.Ext (stalkObj poleModule.val x) (ModuleCat.of _ (OpGerm x)) i) :=
  subsingleton_ext_of_exact (fun _ _ hf => eq_zero_of_mul_coord ((mul_comm _ _).trans hf))
    (cokernel.condition (firstOrderMap (coord ⊤) 1)) x i hi

theorem eq_zero_of_mul_symbol_firstOrder (V : Opens ℂ) (f : Fn V)
    (hf : f * symbol 1 (restrictOp le_top (firstOrder (coord ⊤) 1)) = 0) : f = 0 :=
  eq_zero_of_mul_coord (by rwa [symbol_firstOrder] at hf)

theorem generator_poleModule_ne_zero (x : TopCat.of ℂ) :
    CyclicModule.generator (cokernel.π (firstOrderMap (coord ⊤) 1)) x ≠ 0 :=
  generator_ne_zero_of_exact (hasOrderLE_firstOrder (coord ⊤) 1) eq_zero_of_mul_symbol_firstOrder
    (fun _ _ => .inl Nat.zero_lt_one) (ShortComplex.exact_cokernel _)

/-- **The stalks of the module of the function `1 / z` have a regular filtration.** -/
theorem hasRegularFiltration_poleModule (x : TopCat.of ℂ) :
    HasRegularFiltration (germsOfOrder 𝓘(ℂ) ℂ x) (stalkObj poleModule.val x) :=
  hasRegularFiltration_of_exact le_rfl (hasOrderLE_firstOrder (coord ⊤) 1)
    eq_zero_of_mul_symbol_firstOrder
    (fun V => symbol_firstOrder (coord ⊤) 1 V ▸ isRadical_coord V)
    (ShortComplex.exact_cokernel (firstOrderMap (coord ⊤) 1)) x

/-- The module with one generator and the relation `z`, which the delta function at the origin
satisfies. -/
abbrev deltaModule : SheafOfModules.{0} (operatorSheaf 𝓘(ℂ) ℂ) :=
  cokernel (firstOrderMap 0 (coord ⊤))

theorem isFinitePresentation_deltaModule : deltaModule.IsFinitePresentation :=
  CyclicModule.isFinitePresentation (ShortComplex.exact_cokernel (firstOrderMap 0 (coord ⊤)))

theorem subsingleton_ext_deltaModule (x : TopCat.of ℂ) (i : ℕ) (hi : i < Module.finrank ℂ ℂ) :
    Subsingleton (Abelian.Ext (stalkObj deltaModule.val x) (ModuleCat.of _ (OpGerm x)) i) := by
  obtain rfl : i = 0 := by
    rw [Module.finrank_self] at hi
    omega
  refine CyclicModule.subsingleton_ext_zero
    (CyclicModule.exists_smul_generator_eq (cokernel.π (firstOrderMap 0 (coord ⊤))))
    (CyclicModule.relation_smul_generator (cokernel.condition _) x) fun Q hQ => ?_
  obtain ⟨U, hx, Q, -, -, rfl⟩ := exists_germ_eq Q
  rw [relation_firstOrderMap, firstOrder_zero, ← germ_restrictOp le_top hx, ← map_mul] at hQ
  obtain ⟨V, hV, hx', h1⟩ := exists_restrictOp_eq_zero hQ
  have h2 : restrictOp hV Q = 0 := Op.ext fun W h f =>
    eq_zero_of_mul_coord ((mul_comm _ _).trans (congrArg (fun P : Op V => P.app h f) h1))
  rw [← germ_restrictOp hV hx', h2, map_zero]

theorem eq_zero_of_mul_symbol_firstOrder_zero (V : Opens ℂ) (f : Fn V)
    (hf : f * symbol 0 (restrictOp le_top (firstOrder 0 (coord ⊤))) = 0) : f = 0 :=
  eq_zero_of_mul_coord (by rwa [symbol_firstOrder_zero] at hf)

theorem hasOrderLE_firstOrder_zero (b : Fn ⊤) : HasOrderLE 0 (firstOrder 0 b) :=
  firstOrder_zero b ▸ hasOrderLE_mulOp b 0

theorem generator_deltaModule_ne_zero {x : TopCat.of ℂ} (hx : x = (0 : ℂ)) :
    CyclicModule.generator (cokernel.π (firstOrderMap 0 (coord ⊤))) x ≠ 0 := by
  refine generator_ne_zero_of_exact (hasOrderLE_firstOrder_zero (coord ⊤))
    eq_zero_of_mul_symbol_firstOrder_zero (fun V hV => .inr fun h => ?_)
    (ShortComplex.exact_cokernel _)
  rw [symbol_firstOrder_zero] at h
  exact (h.map (ContMDiffMap.evalRingHom (⟨x, hV⟩ : V))).ne_zero hx

/-- **The stalks of the module of the delta function have a regular filtration.** -/
theorem hasRegularFiltration_deltaModule (x : TopCat.of ℂ) :
    HasRegularFiltration (germsOfOrder 𝓘(ℂ) ℂ x) (stalkObj deltaModule.val x) :=
  hasRegularFiltration_of_exact (Nat.zero_le 1) (hasOrderLE_firstOrder_zero (coord ⊤))
    eq_zero_of_mul_symbol_firstOrder_zero
    (fun V => symbol_firstOrder_zero (coord ⊤) V ▸ isRadical_coord V)
    (ShortComplex.exact_cokernel (firstOrderMap 0 (coord ⊤))) x

end Line

end ComplementaryLemmas.Holomorphic
