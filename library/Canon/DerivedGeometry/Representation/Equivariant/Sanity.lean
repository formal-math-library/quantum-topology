import Canon.DerivedGeometry.Representation.Equivariant
import Canon.DerivedGeometry.Representation.Complex.Sanity

/-!
# Tests for equivariant multilinear maps

Characters multiply: an equivariant map carries inputs of characters `gₐ` to a value of character
`∏ gₐ`, so with no inputs to an invariant.  The multiplication of two characters into their
product is equivariant, and into another character it is not.  The multiplication of `H` is
equivariant for the regular coactions, where the sums in the coactions matter, and `x ↦ ε x • 1`
is not.  Identities are equivariant and equivariant maps compose.
-/

namespace DerivedGeometry.EquivariantSanity

universe u

open CategoryTheory DerivedGeometry.Koszul
open scoped TensorProduct

open ComoduleComplexSanity

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H] {p : ℕ}
  {φ : (groundAlgebra k).obj ⟶ (groundAlgebra k).obj}
  {M : Fin p → ComoduleComplex k H} {S : Finset (Fin p)} {N : ComoduleComplex k H}

/-- An equivariant map multiplies characters. -/
theorem coact_of_characters {f : MultilinearMap φ (fun a => (M a).toDGModule) S N.toDGModule}
    (hf : IsEquivariant f) (x : ∀ a, (M a).toDGModule.Homog) (g : Fin p → H)
    (hx : ∀ a ∈ S, (M a).toComod.coact (x a).val = (x a).val ⊗ₜ[k] g a) :
    N.toComod.coact (f.toFun x) = f.toFun x ⊗ₜ[k] ∏ a ∈ S, g a := by
  rw [hf x (oneTerm x g) fun a => ?_, valueOnExpansions_oneTerm]
  change (M a.1).toComod.coact (x a.1).val = _
  rw [toTensor_oneTerm, LinearMap.rTensor_tmul]
  exact hx a.1 a.2

/-- With no inputs, an equivariant map is an invariant. -/
theorem coact_of_isEmpty {f : MultilinearMap φ (fun a => (M a).toDGModule) ∅ N.toDGModule}
    (hf : IsEquivariant f) (x : ∀ a, (M a).toDGModule.Homog) :
    N.toComod.coact (f.toFun x) = f.toFun x ⊗ₜ[k] (1 : H) := by
  have h := coact_of_characters hf x (fun _ => 1) (by simp)
  rwa [Finset.prod_empty] at h

/-- A map with no inputs is equivariant if and only if it is an invariant, as the unit is. -/
theorem isEquivariant_iff_of_isEmpty
    {f : MultilinearMap φ (fun a => (M a).toDGModule) ∅ N.toDGModule} :
    IsEquivariant f ↔
      ∀ x, N.toComod.coact (f.toFun x) = f.toFun x ⊗ₜ[k] (1 : H) := by
  refine ⟨fun hf => coact_of_isEmpty hf, fun hf x E _ => ?_⟩
  rw [show E = oneTerm x (fun _ => 1) from funext fun a => absurd a.2 (Finset.notMem_empty _),
    valueOnExpansions_oneTerm, Finset.prod_empty]
  exact hf x

/-- The characters `g` in degree `n` and `g'` in degree `m`, as a family with two members. -/
noncomputable abbrev twoLines (g g' : H) (hg : IsGroupLikeElem k g) (hg' : IsGroupLikeElem k g')
    (n m : ℤ) (a : Fin 2) : ComoduleComplex k H :=
  line (![g, g'] a) (show IsGroupLikeElem k (![g, g'] a) by fin_cases a <;> assumption) (![n, m] a)

variable (g g' h : H) (hg : IsGroupLikeElem k g) (hg' : IsGroupLikeElem k g')
  (hh : IsGroupLikeElem k h) (n m : ℤ)

/-- An element of one of the two lines, as a scalar. -/
def scalar (x : ∀ a, (twoLines g g' hg hg' n m a).toDGModule.Homog) (a : Fin 2) : k :=
  (x a).val

theorem scalar_eq_zero (x : ∀ a, (twoLines g g' hg hg' n m a).toDGModule.Homog) (a : Fin 2)
    (ha : (x a).degree ≠ ![n, m] a) : scalar g g' hg hg' n m x a = 0 := by
  have h0 : scalar g g' hg hg' n m x a ∈
      (if (x a).degree = ![n, m] a then (⊤ : Submodule k k) else ⊥) := (x a).mem
  rw [if_neg ha] at h0
  exact (Submodule.mem_bot k).1 h0

/-- The product of two elements of lines in degrees `n` and `m`, into a line in degree `n + m`. -/
noncomputable def mulMap :
    MultilinearMap (𝟙 (groundAlgebra k).obj)
      (fun a => (twoLines g g' hg hg' n m a).toDGModule) Finset.univ
      (line h hh (n + m)).toDGModule where
  toFun x := scalar g g' hg hg' n m x 0 * scalar g g' hg hg' n m x 1
  mem' x := by
    change scalar g g' hg hg' n m x 0 * scalar g g' hg hg' n m x 1 ∈
      (if ∑ a, (x a).degree = n + m then (⊤ : Submodule k k) else ⊥)
    by_cases e0 : (x 0).degree = n
    · by_cases e1 : (x 1).degree = m
      · rw [Fin.sum_univ_two, if_pos (by rw [e0, e1])]
        trivial
      · rw [scalar_eq_zero g g' hg hg' n m x 1 e1, mul_zero]
        exact zero_mem _
    · rw [scalar_eq_zero g g' hg hg' n m x 0 e0, zero_mul]
      exact zero_mem _
  congr' {x y} e := by rw [show x = y from funext fun a => e a (Finset.mem_univ a)]
  map_add' {a} _ x d u v hu hv := by
    fin_cases a
    · exact add_mul (show k from u) v (scalar g g' hg hg' n m x 1)
    · exact mul_add (scalar g g' hg hg' n m x 0) (show k from u) v
  map_smul' {a} _ x e r hr := by
    by_cases he : e = 0
    · subst he
      rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
      fin_cases a
      · exact mul_assoc (show k from r) (scalar g g' hg hg' n m x 0) (scalar g g' hg hg' n m x 1)
      · exact mul_left_comm (scalar g g' hg hg' n m x 0) (show k from r)
          (scalar g g' hg hg' n m x 1)
    · obtain rfl := eq_zero_of_mem_groundDeg k he hr
      refine Eq.trans ?_ (smul_eq_zero_of_right _ (zero_mul (show k from _))).symm
      fin_cases a
      · exact mul_eq_zero_of_left (zero_mul (scalar g g' hg hg' n m x 0)) _
      · exact mul_eq_zero_of_right _ (zero_mul (scalar g g' hg hg' n m x 1))
  d_apply' x := by
    refine Eq.trans (show _ = (0 : k) from rfl) (Finset.sum_eq_zero fun a _ => ?_).symm
    fin_cases a
    · exact smul_eq_zero_of_right _ (zero_mul (scalar g g' hg hg' n m x 1))
    · exact smul_eq_zero_of_right _ (mul_zero (scalar g g' hg hg' n m x 0))

/-- The product of the characters `g` and `g'` is equivariant into the character `g g'` and into
no other. -/
theorem isEquivariant_mulMap_iff :
    IsEquivariant (mulMap g g' h hg hg' hh n m) ↔ h = g * g' := by
  have hx : ∀ (x : ∀ a, (twoLines g g' hg hg' n m a).toDGModule.Homog),
      ∀ a ∈ (Finset.univ : Finset (Fin 2)),
        (twoLines g g' hg hg' n m a).toComod.coact (x a).val = (x a).val ⊗ₜ[k] (![g, g'] a) :=
    fun _ _ _ => rfl
  refine ⟨fun hf => ?_, fun e => ?_⟩
  · let x : ∀ a, (twoLines g g' hg hg' n m a).toDGModule.Homog := fun a =>
      ⟨![n, m] a, (1 : k),
        show (1 : k) ∈ (if ![n, m] a = ![n, m] a then (⊤ : Submodule k k) else ⊥) by simp⟩
    have e := coact_of_characters hf x ![g, g'] (hx x)
    rw [Fin.prod_univ_two] at e
    have e' : ((1 : k) * 1) ⊗ₜ[k] h = ((1 : k) * 1) ⊗ₜ[k] (g * g') := e
    simpa using congrArg (TensorProduct.lid k H) e'
  · subst e
    intro x E hE
    rw [valueOnExpansions_congr _ x E (oneTerm x ![g, g']) fun a => ?_,
      valueOnExpansions_oneTerm, Fin.prod_univ_two]
    · rfl
    · refine Module.Flat.rTensor_preserves_injective_linearMap _
        (Submodule.injective_subtype _) ?_
      rw [toTensor_oneTerm, LinearMap.rTensor_tmul]
      exact (hE a).symm.trans (hx x a.1 (Finset.mem_univ _))

section regular

variable (k H) in
/-- The regular comodule, `H` with its comultiplication, as a complex in degree zero. -/
noncomputable def regular : ComoduleComplex k H where
  toComod :=
    { carrier := H
      coact := Coalgebra.comul
      coassoc := Coalgebra.coassoc
      counit := Coalgebra.lTensor_counit_comp_comul }
  deg n := if n = 0 then ⊤ else ⊥
  isInternal := by
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun i => ?_)
      (eq_top_iff.2 (le_iSup_of_le 0 (by simp)))
    by_cases hi : i = 0
    · have : ⨆ (j : ℤ) (_ : j ≠ i), (if j = 0 then (⊤ : Submodule k H) else ⊥) = ⊥ := by
        simp only [iSup_eq_bot]
        intro j hj
        simp [show j ≠ 0 from hi ▸ hj]
      rw [this]
      exact disjoint_bot_right
    · simp [hi]
  coact_mem {n x} hx := by
    by_cases hn : n = 0
    · subst hn
      change Coalgebra.comul (R := k) x ∈ LinearMap.range
        ((if (0 : ℤ) = 0 then (⊤ : Submodule k H) else ⊥).subtype.rTensor H)
      rw [if_pos rfl]
      exact LinearMap.rTensor_surjective H (g := (⊤ : Submodule k H).subtype)
        (fun y => ⟨⟨y, trivial⟩, rfl⟩) _
    · rw [if_neg hn] at hx
      rw [show x = 0 from hx, map_zero]
      exact zero_mem _
  d := 0
  d_mem _ := zero_mem _
  d_d := Limits.comp_zero

/-- An element of the regular comodule, as an element of `H`. -/
def element (x : ∀ _a : Fin 2, (regular k H).toDGModule.Homog) (a : Fin 2) : H :=
  (x a).val

theorem element_eq_zero (x : ∀ _a : Fin 2, (regular k H).toDGModule.Homog) (a : Fin 2)
    (ha : (x a).degree ≠ 0) : element x a = 0 := by
  have h0 : element x a ∈ (if (x a).degree = 0 then (⊤ : Submodule k H) else ⊥) := (x a).mem
  rw [if_neg ha] at h0
  exact (Submodule.mem_bot k).1 h0

variable (k H) in
/-- The multiplication of `H`, a map from two copies of the regular comodule to it. -/
noncomputable def mulRegular :
    MultilinearMap (𝟙 (groundAlgebra k).obj) (fun _ : Fin 2 => (regular k H).toDGModule)
      Finset.univ (regular k H).toDGModule where
  toFun x := element x 0 * element x 1
  mem' x := by
    change element x 0 * element x 1 ∈
      (if ∑ a, (x a).degree = 0 then (⊤ : Submodule k H) else ⊥)
    by_cases e0 : (x 0).degree = 0
    · by_cases e1 : (x 1).degree = 0
      · rw [Fin.sum_univ_two, if_pos (by rw [e0, e1]; rfl)]
        trivial
      · rw [element_eq_zero x 1 e1, mul_zero]
        exact zero_mem _
    · rw [element_eq_zero x 0 e0, zero_mul]
      exact zero_mem _
  congr' {x y} e := by rw [show x = y from funext fun a => e a (Finset.mem_univ a)]
  map_add' {a} _ x d u v hu hv := by
    fin_cases a
    · exact add_mul (show H from u) v (element x 1)
    · exact mul_add (element x 0) (show H from u) v
  map_smul' {a} _ x e r hr := by
    by_cases he : e = 0
    · subst he
      rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
      fin_cases a
      · exact smul_mul_assoc (show k from r) (element x 0) (element x 1)
      · exact mul_smul_comm (show k from r) (element x 0) (element x 1)
    · obtain rfl := eq_zero_of_mem_groundDeg k he hr
      refine Eq.trans ?_ (smul_eq_zero_of_right _ (zero_smul k _)).symm
      fin_cases a
      · exact mul_eq_zero_of_left (zero_smul k (element x 0)) _
      · exact mul_eq_zero_of_right _ (zero_smul k (element x 1))
  d_apply' x := by
    refine Eq.trans (show _ = (0 : H) from rfl) (Finset.sum_eq_zero fun a _ => ?_).symm
    fin_cases a
    · exact smul_eq_zero_of_right _ (zero_mul (element x 1))
    · exact smul_eq_zero_of_right _ (mul_zero (element x 0))

/-- The multiplication of `H` is equivariant for the regular coactions: the sums in the
coactions multiply out, as `Δ (x y) = Δ x Δ y`. -/
theorem isEquivariant_mulRegular :
    IsEquivariant (M := fun _ : Fin 2 => regular k H) (N := regular k H) (mulRegular k H) := by
  classical
  intro x E hE
  let z : {a // a ∈ (Finset.univ : Finset (Fin 2))} → H ⊗[k] H := fun a =>
    ∑ i, (show H from ((E a).2 i).1.1) ⊗ₜ[k] ((E a).2 i).2
  have hz : ∀ a, Coalgebra.comul (R := k) (element x a.1) = z a := fun a => by
    refine (hE a).trans ?_
    change (Submodule.subtype _).rTensor H (∑ i, ((E a).2 i).1 ⊗ₜ[k] ((E a).2 i).2) = _
    rw [map_sum]
    rfl
  have hx : element x 0 * element x 1 =
      ∏ a : {a // a ∈ (Finset.univ : Finset (Fin 2))}, element x a.1 := by
    rw [Finset.prod_coe_sort Finset.univ (element x), Fin.prod_univ_two]
  change Coalgebra.comul (R := k) (element x 0 * element x 1) = _
  rw [hx]
  refine (map_prod (Bialgebra.comulAlgHom k H) _ _).trans ?_
  rw [Finset.prod_congr rfl fun a _ => show Bialgebra.comulAlgHom k H (element x a.1) = z a from hz a,
    Finset.prod_univ_sum, valueOnExpansions]
  refine Finset.sum_congr Fintype.piFinset_univ fun c _ => ?_
  have key : ∀ (u : {a // a ∈ (Finset.univ : Finset (Fin 2))} → H)
      (v : {a // a ∈ (Finset.univ : Finset (Fin 2))} → H),
      ∏ a, u a ⊗ₜ[k] v a = (∏ a, u a) ⊗ₜ[k] ∏ a, v a := fun u v => by
    induction (Finset.univ : Finset {a // a ∈ (Finset.univ : Finset (Fin 2))}) using
      Finset.induction_on with
    | empty => simp [Algebra.TensorProduct.one_def]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, ih,
        Algebra.TensorProduct.tmul_mul_tmul]
  refine (key _ _).trans (congrArg (fun t => t ⊗ₜ[k] _) ?_)
  change ∏ a, (show H from ((E a).2 (c a)).1.1) =
    element (replaceAt x fun a => ((E a).2 (c a)).1) 0 *
      element (replaceAt x fun a => ((E a).2 (c a)).1) 1
  rw [← Fin.prod_univ_two (fun a => element (replaceAt x fun a => ((E a).2 (c a)).1) a),
    ← Finset.prod_coe_sort Finset.univ fun a => element (replaceAt x fun a => ((E a).2 (c a)).1) a]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [element, replaceAt_of_mem _ _ a.2]

variable (k H) in
/-- The counit of `H` followed by the unit, a map of the regular comodule to itself. -/
noncomputable def counitUnit :
    MultilinearMap (𝟙 (groundAlgebra k).obj) (fun _ : Fin 1 => (regular k H).toDGModule)
      Finset.univ (regular k H).toDGModule where
  toFun x := algebraMap k H (Coalgebra.counit (R := k) (show H from (x 0).val))
  mem' x := by
    change algebraMap k H (Coalgebra.counit (R := k) (show H from (x 0).val)) ∈
      (if ∑ a, (x a).degree = 0 then (⊤ : Submodule k H) else ⊥)
    by_cases e0 : (x 0).degree = 0
    · rw [Fin.sum_univ_one, if_pos e0]
      trivial
    · have h0 : (show H from (x 0).val) ∈
          (if (x 0).degree = 0 then (⊤ : Submodule k H) else ⊥) := (x 0).mem
      rw [if_neg e0] at h0
      rw [show (show H from (x 0).val) = 0 from h0, map_zero, map_zero]
      exact zero_mem _
  congr' {x y} e := by rw [show x = y from funext fun a => e a (Finset.mem_univ a)]
  map_add' {a} _ x d u v hu hv := by
    fin_cases a
    exact ((congrArg (algebraMap k H) (map_add _ (show H from u) v)).trans (map_add _ _ _))
  map_smul' {a} _ x e r hr := by
    by_cases he : e = 0
    · subst he
      rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
      fin_cases a
      change algebraMap k H (Coalgebra.counit ((show k from r) • (show H from (x 0).val))) =
        (show k from r) • algebraMap k H (Coalgebra.counit (show H from (x 0).val))
      rw [map_smul, smul_eq_mul, map_mul, Algebra.smul_def]
    · obtain rfl := eq_zero_of_mem_groundDeg k he hr
      refine Eq.trans ?_ (smul_eq_zero_of_right _ (zero_smul k _)).symm
      fin_cases a
      change algebraMap k H (Coalgebra.counit ((0 : k) • (show H from (x 0).val))) = 0
      rw [zero_smul, map_zero, map_zero]
  d_apply' x := by
    refine Eq.trans (show _ = (0 : H) from rfl) (Finset.sum_eq_zero fun a _ => ?_).symm
    fin_cases a
    refine smul_eq_zero_of_right _ ?_
    change algebraMap k H (Coalgebra.counit (R := k) (0 : H)) = 0
    rw [map_zero, map_zero]

/-- A linear map of one input need not be equivariant: `x ↦ ε x • 1` is none as soon as `H` is
more than the scalars, whether or not it has a character other than `1`. -/
theorem not_isEquivariant_counitUnit (t : H)
    (ht : t ≠ algebraMap k H (Coalgebra.counit (R := k) t)) :
    ¬ IsEquivariant (M := fun _ : Fin 1 => regular k H) (N := regular k H) (counitUnit k H) := by
  intro hf
  let x : ∀ _a : Fin 1, (regular k H).toDGModule.Homog := fun _ =>
    ⟨0, t, show t ∈ (if (0 : ℤ) = 0 then (⊤ : Submodule k H) else ⊥) by rw [if_pos rfl]; trivial⟩
  choose E hE using fun a : {a // a ∈ (Finset.univ : Finset (Fin 1))} =>
    exists_expands (regular k H) (x a.1).mem
  have h := congrArg (fun w => TensorProduct.lid k H
    ((Coalgebra.counit (R := k) (A := H)).rTensor H w)) (hf x E hE)
  refine ht (Eq.symm (Eq.trans ?_ (h.trans ?_)))
  · change _ = TensorProduct.lid k H ((Coalgebra.counit (R := k) (A := H)).rTensor H
      (Coalgebra.comul (algebraMap k H (Coalgebra.counit (R := k) t))))
    rw [Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]
  · let a₀ : {a // a ∈ (Finset.univ : Finset (Fin 1))} := ⟨0, Finset.mem_univ _⟩
    let u : Unique {a // a ∈ (Finset.univ : Finset (Fin 1))} :=
      ⟨⟨a₀⟩, fun b => Subtype.ext (Subsingleton.elim _ _)⟩
    have ht' : Coalgebra.comul (R := k) t =
        ∑ i, (show H from ((E a₀).2 i).1.1) ⊗ₜ[k] ((E a₀).2 i).2 := by
      refine (hE a₀).trans ?_
      change (Submodule.subtype _).rTensor H (∑ i, ((E a₀).2 i).1 ⊗ₜ[k] ((E a₀).2 i).2) = _
      rw [map_sum]
      rfl
    have key : t = TensorProduct.lid k H
        ((Coalgebra.counit (R := k) (A := H)).rTensor H (Coalgebra.comul t)) := by
      rw [Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]
    refine Eq.trans ?_ key.symm
    rw [ht', valueOnExpansions]
    simp only [map_sum]
    refine ((congrArg (TensorProduct.lid k H) (map_sum ((Coalgebra.counit (R := k) (A := H)).rTensor
      H) _ _)).trans (map_sum (TensorProduct.lid k H) _ _)).trans ?_
    refine Fintype.sum_equiv (@Equiv.piUnique _ u fun b => Fin (E b).1) _ _ fun c => ?_
    let := u
    rw [Fintype.prod_subsingleton _ a₀]
    refine Eq.trans ((congrArg (TensorProduct.lid k H) (LinearMap.rTensor_tmul H _ _ _)).trans
      (TensorProduct.lid_tmul _ _)) (Eq.trans ?_ ((congrArg (TensorProduct.lid k H)
        (LinearMap.rTensor_tmul H _ _ _)).trans (TensorProduct.lid_tmul _ _)).symm)
    refine congrArg (fun s : k => s • _) ?_
    change Coalgebra.counit (algebraMap k H (Coalgebra.counit
      (show H from (replaceAt x (fun a => ((E a).2 (c a)).1) 0).val))) = _
    rw [replaceAt_of_mem _ _ a₀.2, Bialgebra.counit_algebraMap]
    rfl

end regular

/-- The identity of a complex is equivariant. -/
theorem isEquivariant_identity {q : ℕ} (L : Fin q → ComoduleComplex k H) (a : Fin q) :
    IsEquivariant (M := L) (N := L a)
      (MultilinearMap.proj (fun b => (L b).toDGModule) a {a} rfl) :=
  isEquivariant_proj a rfl

/-- A composite of equivariant maps of one input is equivariant. -/
theorem isEquivariant_comp_one {P Q R : ComoduleComplex k H}
    (f : ∀ j, MultilinearMap φ (fun _ : Fin 1 => P.toDGModule)
      (fibre (fun _ : Fin 1 => some (0 : Fin 1)) j) Q.toDGModule)
    (g : MultilinearMap φ (fun _ : Fin 1 => Q.toDGModule) {0} R.toDGModule)
    (hS : IsPreimage (fun _ : Fin 1 => some (0 : Fin 1)) {0} {0})
    (hf : ∀ j, IsEquivariant (M := fun _ : Fin 1 => P) (N := Q) (f j))
    (hg : IsEquivariant (M := fun _ : Fin 1 => Q) (N := R) g) :
    IsEquivariant (M := fun _ : Fin 1 => P) (N := R) (MultilinearMap.comp f g hS) :=
  isEquivariant_comp f g hS hf hg

end DerivedGeometry.EquivariantSanity
