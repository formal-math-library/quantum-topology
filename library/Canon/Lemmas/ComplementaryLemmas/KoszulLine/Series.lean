/-
Power series with coefficients in a module over an exterior algebra.
-/
import Canon.AlgebraicGeometry.SheafTheory.NaiveKoszul

/-!
# The Koszul dual of a module over an exterior algebra

For a module `N` over the exterior algebra `Λ = k[y]`, the power series in a variable `x` of degree
`-2` with coefficients in `N` are a module over `k[x]`, with the differential `d - x y`.

## Main definitions

All names are in `ComplementaryLemmas.KoszulLine`.

* `series N p`: the `k[x]`-module of power series, or of polynomials if `p` holds.
* `seriesFunctor k p`: the functor that takes them.
* `polynomialInclusion`: the inclusion of the polynomials.
-/

universe u

open CategoryTheory DerivedGeometry

noncomputable section

namespace ComplementaryLemmas.KoszulLine

variable {k : Type u} [Field k]

attribute [local instance] scalarModule

section Operator

variable {V : Type u} [AddCommGroup V] [Module k V]

/-- The action of `k[x]` in which `x` acts by a given linear map. -/
abbrev operatorModule (X : Module.End k V) : Module (AddMonoidAlgebra k ℕ) V :=
  Module.compHom V (AddMonoidAlgebra.lift k (Module.End k V) ℕ (powersHom _ X)).toRingHom

theorem operator_smul (X : Module.End k V) (a : AddMonoidAlgebra k ℕ) (v : V) :
    (operatorModule X).smul a v = ∑ i ∈ a.coeff.support, a.coeff i • (X ^ i) v := by
  change AddMonoidAlgebra.lift k (Module.End k V) ℕ (powersHom _ X) a v = _
  rw [AddMonoidAlgebra.lift_apply, Finsupp.sum, LinearMap.sum_apply]
  rfl

variable (deg : ℤ → Submodule k V) {d X : Module.End k V}

theorem operator_smul_mem (hX : ∀ n, ∀ v ∈ deg n, X v ∈ deg (n - 2)) {m n : ℤ}
    {a : AddMonoidAlgebra k ℕ} (ha : ∀ i ∈ a.coeff.support, -2 * (i : ℤ) = m) {v : V}
    (hv : v ∈ deg n) : (operatorModule X).smul a v ∈ deg (m + n) := by
  rw [operator_smul]
  refine sum_mem fun i hi => Submodule.smul_mem _ _ ?_
  have h (j : ℕ) : (X ^ j) v ∈ deg (-2 * (j : ℤ) + n) := by
    induction j with
    | zero => simpa using hv
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply]
      convert hX _ _ ih using 2
      push_cast
      ring
  exact ha i hi ▸ h i

theorem d_operator_smul (hdX : ∀ v, d (X v) = X (d v)) (a : AddMonoidAlgebra k ℕ) (v : V) :
    d ((operatorModule X).smul a v) = (operatorModule X).smul a (d v) := by
  rw [operator_smul, operator_smul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : Commute d (X ^ i) := Commute.pow_right (LinearMap.ext hdX) i
  rw [map_smul]
  exact congrArg _ (LinearMap.congr_fun h v)

/-- A complex with an endomorphism of degree `-2`, as a module over `k[x]`. -/
def ofOperator (hdeg : DirectSum.IsInternal deg)
    (hd : ∀ n, ∀ v ∈ deg n, d v ∈ deg (n - 1)) (hdd : ∀ v, d (d v) = 0)
    (hX : ∀ n, ∀ v ∈ deg n, X v ∈ deg (n - 2)) (hdX : ∀ v, d (X v) = X (d v)) :
    DGModule (polynomialAlgebra k) where
  carrier := V
  module := operatorModule X
  deg n := (deg n).toAddSubgroup
  isInternal := hdeg
  smul_mem ha hv := operator_smul_mem deg hX ha hv
  d := d.toAddMonoidHom
  d_mem {n v} hv := hd n v hv
  d_d := hdd
  d_smul {m a} v ha := by
    let _ := operatorModule X
    have h : d ((operatorModule X).smul a v) = (operatorModule X).smul a (d v) :=
      d_operator_smul hdX a v
    change _ = (0 : AddMonoidAlgebra k ℕ) • v + (m.negOnePow : ℤ) • (operatorModule X).smul a (d v)
    rw [zero_smul, zero_add]
    refine h.trans ?_
    by_cases hm : Even m
    · rw [Int.negOnePow_even m hm, Units.val_one, one_smul]
    · have h0 : (operatorModule X).smul a (d v) = 0 := by
        refine (operator_smul X _ _).trans (Finset.sum_eq_zero fun i hi => (hm ?_).elim)
        have : -2 * (i : ℤ) = m := ha i hi
        exact ⟨-i, by omega⟩
      rw [h0, smul_zero]

theorem x_smul_ofOperator (X : Module.End k V) (v : V) :
    (operatorModule X).smul (AddMonoidAlgebra.single 1 1) v = X v := by
  change AddMonoidAlgebra.lift k (Module.End k V) ℕ (powersHom _ X) _ v = _
  rw [AddMonoidAlgebra.lift_single, one_smul]
  exact congrArg (· v) (pow_one X)

theorem scalar_smul_ofOperator (X : Module.End k V) (c : k) (v : V) :
    (operatorModule X).smul (algebraMap k (AddMonoidAlgebra k ℕ) c) v = c • v := by
  change AddMonoidAlgebra.lift k (Module.End k V) ℕ (powersHom _ X) _ v = _
  rw [AlgHom.commutes, Module.algebraMap_end_apply]

end Operator

theorem polynomial_induction {P : (polynomialAlgebra k).carrier → Prop}
    (a : (polynomialAlgebra k).carrier) (hx : ∀ i : ℕ, P (x k ^ i))
    (hadd : ∀ a b, P a → P b → P (a + b))
    (hmul : ∀ (c : k) a, P a → P (algebraMap k _ c * a)) : P a :=
  AddMonoidAlgebra.induction_on (motive := P) a
    (fun i => by
      have h : (AddMonoidAlgebra.single 1 1 : AddMonoidAlgebra k ℕ) ^ i =
          AddMonoidAlgebra.of k ℕ (Multiplicative.ofAdd i) := by
        rw [AddMonoidAlgebra.single_pow, one_pow, nsmul_one]
        rfl
      exact h ▸ hx i) hadd
    fun c a ha => by
      rw [Algebra.smul_def]
      exact hmul c a ha

/-- An additive map that commutes with the scalars and with `x` is linear over `k[x]`. -/
theorem map_smul_of_x {M N : DGModule (polynomialAlgebra k)} (φ : M.carrier →+ N.carrier)
    (hc : ∀ (c : k) (m : M.carrier), φ (c • m) = c • φ m) (hx : ∀ m, φ (x k • m) = x k • φ m)
    (a : (polynomialAlgebra k).carrier) (m : M.carrier) : φ (a • m) = a • φ m := by
  induction a using polynomial_induction generalizing m with
  | hx i =>
    induction i generalizing m with
    | zero => rw [pow_zero, one_smul, one_smul]
    | succ i ih => rw [pow_succ', mul_smul, hx, ih, mul_smul]
  | hadd a b ha hb => rw [add_smul, add_smul, map_add, ha, hb]
  | hmul c a ha =>
    rw [mul_smul, mul_smul, ← ha]
    exact hc c (a • m)

section Exterior

variable (k) in
/-- The generator `y` of `Λ`. -/
def y : (exteriorAlgebra k).carrier := TrivSqZeroExt.inr 1

theorem y_mem : y k ∈ (exteriorAlgebra k).deg 1 :=
  ⟨fun _ => TrivSqZeroExt.fst_inr k 1, fun h => (h rfl).elim⟩

variable (N : DGModule (exteriorAlgebra k))

theorem y_smul_y_smul (n : N.carrier) : y k • y k • n = 0 := by
  rw [smul_smul, show y k * y k = 0 from TrivSqZeroExt.inr_mul_inr k 1 1, zero_smul]

theorem d_y_smul (n : N.carrier) : N.d (y k • n) = -(y k • N.d n) := by
  rw [N.d_smul n y_mem, show (exteriorAlgebra k).d (y k) = 0 from rfl, zero_smul, zero_add,
    Int.negOnePow_one, Units.val_neg, Units.val_one, neg_smul, one_smul]

theorem y_smul_smul (c : k) (n : N.carrier) : y k • c • n = c • y k • n := by
  change y k • algebraMap k (exteriorAlgebra k).carrier c • n =
    algebraMap k (exteriorAlgebra k).carrier c • y k • n
  rw [smul_smul, smul_smul, Algebra.commutes]

theorem d_smul_exterior (c : k) (n : N.carrier) : N.d (c • n) = c • N.d n := by
  change N.d (algebraMap k (exteriorAlgebra k).carrier c • n) =
    algebraMap k (exteriorAlgebra k).carrier c • N.d n
  rw [N.d_smul n (SetLike.algebraMap_mem_graded (exteriorAlgebra k).deg c),
    show (exteriorAlgebra k).d _ = 0 from rfl, zero_smul, zero_add, Int.negOnePow_zero,
    Units.val_one, one_smul]

/-- An additive map that commutes with the scalars and with `y` is linear over `Λ`. -/
theorem map_smul_of_y {N N' : DGModule (exteriorAlgebra k)} (φ : N.carrier →+ N'.carrier)
    (hc : ∀ (c : k) (n : N.carrier), φ (c • n) = c • φ n) (hy : ∀ n, φ (y k • n) = y k • φ n)
    (a : (exteriorAlgebra k).carrier) (n : N.carrier) : φ (a • n) = a • φ n := by
  have h (a : DualNumber k) : a = algebraMap k (DualNumber k) a.fst +
      algebraMap k (DualNumber k) a.snd * TrivSqZeroExt.inr 1 := by
    ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
  obtain ⟨c, c', rfl⟩ : ∃ c c' : k, a = algebraMap k (exteriorAlgebra k).carrier c +
      algebraMap k (exteriorAlgebra k).carrier c' * y k := ⟨_, _, h a⟩
  rw [add_smul, add_smul, map_add, mul_smul, mul_smul, ← hy]
  exact congrArg₂ (· + ·) (hc c n) (hc c' _)

end Exterior

variable (k) in
/-- Moving the members of a sequence up by one place. -/
def shiftMap (V : Type u) [AddCommGroup V] [Module k V] : Module.End k (ℕ → V) where
  toFun f
    | 0 => 0
    | i + 1 => f i
  map_add' f g := funext fun i => by cases i <;> simp
  map_smul' c f := funext fun i => by cases i <;> simp

variable (N : DGModule (exteriorAlgebra k))

/-- The differential of power series. -/
def seriesD : Module.End k (ℕ → N.carrier) where
  toFun f i := N.d (f i) - y k • shiftMap k N.carrier f i
  map_add' f g := funext fun i => by
    simp only [map_add, Pi.add_apply, smul_add]
    abel
  map_smul' c f := funext fun i => by
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply, d_smul_exterior, y_smul_smul, smul_sub]

variable (p : Prop)

/-- The power series of degree `n` with coefficients in `N`, where the variable has degree `-2`; if
`p` holds, only the polynomials. -/
def seriesDegree (n : ℤ) : Submodule k (ℕ → N.carrier) where
  carrier := {f | (∀ i : ℕ, f i ∈ N.deg (n + 2 * i)) ∧ (p → ∃ L, ∀ i, L ≤ i → f i = 0)}
  add_mem' hf hg := ⟨fun i => add_mem (hf.1 i) (hg.1 i), fun h => by
    obtain ⟨L, hL⟩ := hf.2 h
    obtain ⟨L', hL'⟩ := hg.2 h
    exact ⟨max L L', fun i hi => by
      rw [Pi.add_apply, hL i (le_of_max_le_left hi), hL' i (le_of_max_le_right hi), add_zero]⟩⟩
  zero_mem' := ⟨fun _ => zero_mem _, fun _ => ⟨0, fun _ _ => rfl⟩⟩
  smul_mem' c f hf := ⟨fun i => scalar_smul_mem N c (hf.1 i), fun h => (hf.2 h).imp
    fun L hL i hi => by rw [Pi.smul_apply, hL i hi, smul_zero]⟩

/-- The sums of homogeneous power series. -/
def seriesCarrier : Submodule k (ℕ → N.carrier) :=
  ⨆ n, seriesDegree N p n

variable {N p} in
theorem mem_seriesCarrier {n : ℤ} {f : ℕ → N.carrier} (hf : f ∈ seriesDegree N p n) :
    f ∈ seriesCarrier N p :=
  Submodule.mem_iSup_of_mem n hf

theorem isInternal_series :
    DirectSum.IsInternal fun n => (seriesDegree N p n).comap (seriesCarrier N p).subtype := by
  let D := fun n => (seriesDegree N p n).comap (seriesCarrier N p).subtype
  have key (z : DirectSum ℤ fun n => D n) (n : ℤ) (i : ℕ) :
      N.component (n + 2 * i) ((DirectSum.coeAddMonoidHom D z).1 i) = (z n).1.1 i := by
    induction z using DirectSum.induction_on with
    | zero => simp
    | add z w hz hw =>
      rw [map_add, DirectSum.add_apply]
      exact (map_add _ _ _).trans (congrArg₂ (· + ·) hz hw)
    | of m z =>
      rw [DirectSum.coeAddMonoidHom_of]
      rcases eq_or_ne m n with rfl | h
      · rw [DirectSum.of_eq_same]
        exact N.component_of_mem (z.2.1 i)
      · rw [DirectSum.of_eq_of_ne _ _ _ h.symm]
        exact N.component_of_mem_ne (z.2.1 i) fun e => h (add_right_cancel e)
  refine ⟨fun z w h => DFinsupp.ext fun n => Subtype.ext (Subtype.ext (funext fun i => ?_)),
    fun ⟨f, hf⟩ => ?_⟩
  · exact (key z n i).symm.trans ((congrArg (fun v : seriesCarrier N p =>
      N.component (n + 2 * i) (v.1 i)) h).trans (key w n i))
  · refine Submodule.iSup_induction' (p := seriesDegree N p)
      (motive := fun f hf => ∃ z, DirectSum.coeAddMonoidHom D z = ⟨f, hf⟩) (fun n f hf => ?_)
      ⟨0, map_zero _⟩ (fun f g hf hg ⟨z, hz⟩ ⟨w, hw⟩ => ⟨z + w, ?_⟩) hf
    · exact ⟨DirectSum.of (fun n => D n) n ⟨⟨f, mem_seriesCarrier hf⟩, hf⟩,
        DirectSum.coeAddMonoidHom_of D n _⟩
    · rw [map_add, hz, hw]
      rfl

variable {N p}

theorem shiftMap_mem {n : ℤ} {f : ℕ → N.carrier} (hf : f ∈ seriesDegree N p n) :
    shiftMap k N.carrier f ∈ seriesDegree N p (n - 2) := by
  refine ⟨fun i => ?_, fun h => ?_⟩
  · cases i with
    | zero => exact zero_mem _
    | succ i =>
      rw [show n - 2 + 2 * ((i + 1 : ℕ) : ℤ) = n + 2 * i by push_cast; ring]
      exact hf.1 i
  · obtain ⟨L, hL⟩ := hf.2 h
    refine ⟨L + 1, fun i hi => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_add_left_le hi)
    exact hL j (Nat.le_of_succ_le_succ hi)

theorem seriesD_mem {n : ℤ} {f : ℕ → N.carrier} (hf : f ∈ seriesDegree N p n) :
    seriesD N f ∈ seriesDegree N p (n - 1) := by
  refine ⟨fun i => sub_mem ?_ ?_, fun h => ?_⟩
  · rw [show n - 1 + 2 * (i : ℤ) = n + 2 * i - 1 by ring]
    exact N.d_mem (hf.1 i)
  · rw [show n - 1 + 2 * (i : ℤ) = 1 + (n - 2 + 2 * i) by ring]
    exact N.smul_mem y_mem ((shiftMap_mem hf).1 i)
  · obtain ⟨L, hL⟩ := hf.2 h
    obtain ⟨L', hL'⟩ := (shiftMap_mem hf).2 h
    refine ⟨max L L', fun i hi => ?_⟩
    change N.d (f i) - y k • shiftMap k N.carrier f i = 0
    rw [hL i (le_of_max_le_left hi), hL' i (le_of_max_le_right hi), map_zero, smul_zero, sub_zero]

theorem map_mem_seriesCarrier {N' : DGModule (exteriorAlgebra k)} {p' : Prop}
    (T : (ℕ → N.carrier) →ₗ[k] ℕ → N'.carrier)
    (hT : ∀ n, ∀ f ∈ seriesDegree N p n, T f ∈ seriesCarrier N' p') (f : ℕ → N.carrier)
    (hf : f ∈ seriesCarrier N p) : T f ∈ seriesCarrier N' p' :=
  (iSup_le hT : seriesCarrier N p ≤ (seriesCarrier N' p').comap T) hf

theorem seriesD_seriesD (f : ℕ → N.carrier) : seriesD N (seriesD N f) = 0 := by
  funext i
  change N.d (N.d (f i) - y k • shiftMap k N.carrier f i) -
    y k • shiftMap k N.carrier (seriesD N f) i = 0
  rw [map_sub, N.d_d, d_y_smul, zero_sub, neg_neg]
  cases i with
  | zero =>
    change y k • N.d 0 - y k • (0 : N.carrier) = 0
    rw [map_zero, sub_self]
  | succ i =>
    change y k • N.d (f i) - y k • (N.d (f i) - y k • shiftMap k N.carrier f i) = 0
    rw [smul_sub, y_smul_y_smul, sub_zero, sub_self]

theorem seriesD_shiftMap (f : ℕ → N.carrier) :
    seriesD N (shiftMap k N.carrier f) = shiftMap k N.carrier (seriesD N f) := by
  funext i
  cases i with
  | zero =>
    change N.d 0 - y k • (0 : N.carrier) = 0
    rw [map_zero, smul_zero, sub_zero]
  | succ i => rfl

variable (N p)

/-- The power series with coefficients in a `Λ`-module `N`, as a module over `k[x]` on which `x`
acts as the variable, with the differential `d - x y`; if `p` holds, the polynomials. -/
def series : DGModule (polynomialAlgebra k) :=
  ofOperator (fun n => (seriesDegree N p n).comap (seriesCarrier N p).subtype)
    (d := (seriesD N).restrict (map_mem_seriesCarrier _ fun _ _ hf =>
      mem_seriesCarrier (seriesD_mem hf)))
    (X := (shiftMap k N.carrier).restrict (map_mem_seriesCarrier _ fun _ _ hf =>
      mem_seriesCarrier (shiftMap_mem hf)))
    (isInternal_series N p) (fun _ _ hv => seriesD_mem hv)
    (fun v => Subtype.ext (seriesD_seriesD v.1)) (fun _ _ hv => shiftMap_mem hv)
    fun v => Subtype.ext (seriesD_shiftMap v.1)

variable {N p}

theorem coe_x_smul (f : (series N p).carrier) :
    ((x k • f : (series N p).carrier) : seriesCarrier N p).1 = shiftMap k N.carrier f.1 :=
  congrArg Subtype.val (x_smul_ofOperator _ _)

theorem coe_smul (c : k) (f : (series N p).carrier) :
    ((c • f : (series N p).carrier) : seriesCarrier N p).1 = c • f.1 :=
  congrArg Subtype.val (scalar_smul_ofOperator _ _ _)

variable {N' : DGModule (exteriorAlgebra k)} {p' : Prop}

/-- The map of modules of power series that a linear map of all sequences gives if it commutes with
the shift and the differential and preserves degrees. -/
def seriesHom (T : (ℕ → N.carrier) →ₗ[k] ℕ → N'.carrier)
    (hT : ∀ n, ∀ f ∈ seriesDegree N p n, T f ∈ seriesDegree N' p' n)
    (hs : ∀ f, T (shiftMap k N.carrier f) = shiftMap k N'.carrier (T f))
    (hd : ∀ f, T (seriesD N f) = seriesD N' (T f)) : series N p ⟶ series N' p' :=
  let φ : (series N p).carrier →+ (series N' p').carrier := (T.restrict
    (map_mem_seriesCarrier T fun n f hf => mem_seriesCarrier (hT n f hf))).toAddMonoidHom
  { toLinearMap :=
      { φ with
        map_smul' := map_smul_of_x φ
          (fun c f => Subtype.ext ((congrArg T (coe_smul c f)).trans
            ((map_smul T c f.1).trans (coe_smul c (φ f)).symm)))
          fun f => Subtype.ext ((congrArg T (coe_x_smul f)).trans
            ((hs f.1).trans (coe_x_smul (φ f)).symm)) }
    map_mem := fun {n f} hf => hT n f.1 hf
    map_d := fun f => Subtype.ext (hd f.1) }

/-- A map of modules, as a map over the scalars. -/
def scalarMap {A : DGAlgCat.{u} k} {N N' : DGModule A} (φ : N ⟶ N') :
    N.carrier →ₗ[k] N'.carrier where
  toFun := φ.toLinearMap
  map_add' := map_add _
  map_smul' c n := map_smul φ.toLinearMap (algebraMap k A.carrier c) n

variable (k p) in
/-- The functor from `Λ`-modules to `k[x]`-modules that takes power series or polynomials. -/
def seriesFunctor : DGModule (exteriorAlgebra k) ⥤ DGModule (polynomialAlgebra k) where
  obj N := series N p
  map {N N'} φ := seriesHom ((scalarMap φ).compLeft ℕ)
    (fun n f hf => ⟨fun i => φ.map_mem (hf.1 i), fun h => (hf.2 h).imp fun L hL i hi =>
      (congrArg φ.toLinearMap (hL i hi)).trans (map_zero _)⟩)
    (fun f => funext fun i => by
      cases i with
      | zero => exact map_zero φ.toLinearMap
      | succ i => rfl)
    fun f => funext fun i => by
      change φ.toLinearMap (N.d (f i) - y k • shiftMap k N.carrier f i) =
        N'.d (φ.toLinearMap (f i)) - y k • shiftMap k N'.carrier (fun i => φ.toLinearMap (f i)) i
      rw [map_sub, φ.map_d, map_smul]
      cases i with
      | zero => exact congrArg (N'.d _ - y k • ·) (map_zero φ.toLinearMap)
      | succ i => rfl
  map_id N := DGModule.hom_ext fun _ => rfl
  map_comp φ ψ := DGModule.hom_ext fun _ => rfl

/-- Polynomials are power series. -/
def polynomialInclusion : seriesFunctor k True ⟶ seriesFunctor k False where
  app _ := seriesHom LinearMap.id (fun _ _ hf => ⟨hf.1, False.elim⟩) (fun _ => rfl) fun _ => rfl
  naturality _ _ _ := DGModule.hom_ext fun _ => rfl

end ComplementaryLemmas.KoszulLine
