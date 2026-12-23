/-
The character lattice of a torus is the group of its characters, a free abelian group of the rank
of the torus.
-/
import Canon.Lemmas.LinearAlgebraicGroup.CharacterLattice
import Canon.Lemmas.LinearAlgebraicGroup.ExpDensity

/-!
# The characters of a torus

The library records a character of a torus `T` by its differential, a linear form on the Lie
algebra of `T`.  Here the group of these linear forms is identified with the group `X(T)` of the
characters themselves, the homomorphisms from `T` to the multiplicative group that are regular
functions, and, for a torus isomorphic to the `d`-th power of the multiplicative group, with the
free abelian group of rank `d` of the monomials.

## Main results

* `Checks.AlgebraicGroup.exists_addEquiv_regularCharacters`: differentiation is an isomorphism
  from the group of characters to the character lattice.
* `Checks.AlgebraicGroup.exists_addEquiv_int`: the character lattice of `(ℂˣ) ^ d` is `ℤ ^ d`.
-/

open LinearAlgebraicGroup

open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace Checks.AlgebraicGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {G T : Subgroup (GL n ℂ)}

/-- The group `X(T)` of characters: the homomorphisms from `T` to the multiplicative group that are
restrictions of regular functions. -/
def regularCharacters (T : Subgroup (GL n ℂ)) : Subgroup (T →* ℂˣ) where
  carrier := {χ | ∃ f ∈ regularFunctions n ℂ, ∀ t : T, (χ t : ℂ) = f t}
  mul_mem' := by
    rintro χ ψ ⟨f, hf, hχ⟩ ⟨g, hg, hψ⟩
    exact ⟨f * g, mul_mem hf hg, fun t => by simp [hχ, hψ]⟩
  one_mem' := ⟨1, one_mem _, fun t => by simp⟩
  inv_mem' := by
    rintro χ ⟨f, hf, hχ⟩
    refine ⟨fun g => f g⁻¹, inverse_mem_regularFunctions hf, fun t => ?_⟩
    have h := hχ t⁻¹
    rw [map_inv] at h
    exact h

/-- The linear form `l` is the differential of the character `χ`: the value of `χ` at an exponential
is the exponential of the value of `l`. -/
def IsCharacterDifferential (χ : T →* ℂˣ) (l : Module.Dual ℂ (lieSubalgebra G T)) : Prop :=
  ∀ (H : lieSubalgebra G T) (t : T),
    ((t : GL n ℂ) : Matrix n n ℂ) = NormedSpace.exp ((H : lieAlgebra G) : Matrix n n ℂ) →
      (χ t : ℂ) = Complex.exp (l H)

section Closed

variable (hT : IsClosed[zariskiTopology n ℂ] (T : Set (GL n ℂ)))

include hT

/-- A character has at most one differential. -/
theorem IsCharacterDifferential.unique {χ : T →* ℂˣ} {l l' : Module.Dual ℂ (lieSubalgebra G T)}
    (h : IsCharacterDifferential χ l) (h' : IsCharacterDifferential χ l') : l = l' := by
  refine sub_eq_zero.1 (eq_zero_of_exp_eq_one _ fun H => ?_)
  let t : T := ⟨_, expUnit_mem_of_mem_lieAlgebra hT (coe_mem_lieAlgebra H)⟩
  have e := (h H t (val_expUnit _)).symm.trans (h' H t (val_expUnit _))
  rw [LinearMap.sub_apply, Complex.exp_sub, e, div_self (Complex.exp_ne_zero _)]

/-- On a connected group a regular character is determined by its differential. -/
theorem eq_of_isCharacterDifferential
    (hconn : @IsConnected _ (zariskiTopology n ℂ) (T : Set (GL n ℂ))) (hTG : T ≤ G)
    {χ ψ : T →* ℂˣ} (hχ : χ ∈ regularCharacters T) (hψ : ψ ∈ regularCharacters T)
    {l : Module.Dual ℂ (lieSubalgebra G T)} (h : IsCharacterDifferential χ l)
    (h' : IsCharacterDifferential ψ l) : χ = ψ := by
  obtain ⟨f, hf, hfχ⟩ := hχ
  obtain ⟨g, hg, hgψ⟩ := hψ
  have hcl : Subgroup.closure (expUnit '' (lieAlgebra T : Set (Matrix n n ℂ))) ≤
      (χ.eqLocus ψ).map T.subtype := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨X, hX, rfl⟩
    let H : lieSubalgebra G T := ⟨⟨X, lieAlgebra_le_lieAlgebra hTG hX⟩, hX⟩
    let t : T := ⟨_, expUnit_mem_of_mem_lieAlgebra hT hX⟩
    exact ⟨t, Units.ext ((h H t (val_expUnit _)).trans (h' H t (val_expUnit _)).symm), rfl⟩
  refine MonoidHom.ext fun t => Units.ext ?_
  rw [hfχ, hgψ]
  refine sub_eq_zero.1 (eq_zero_of_forall_mem_closure_exp hT hconn (sub_mem hf hg)
    (fun s hs => ?_) t.2)
  obtain ⟨u, hu, rfl⟩ := hcl hs
  have hu' : χ u = ψ u := hu
  rw [Pi.sub_apply, Subgroup.coe_subtype, ← hfχ, ← hgψ, hu', sub_self]

end Closed

/-- A regular character of a torus has a differential, which lies in the character lattice. -/
theorem exists_isCharacterDifferential (hT : IsTorus T) {χ : T →* ℂˣ}
    (hχ : χ ∈ regularCharacters T) :
    ∃ l ∈ characterLattice G T, IsCharacterDifferential χ l := by
  obtain ⟨hcl, -, P, hP⟩ := hT
  obtain ⟨f, hf, hfχ⟩ := hχ
  obtain ⟨c, hc⟩ := exists_sum_torusMonomial P hf
  obtain ⟨k, hk⟩ : ∃ k, torusCharacter hP k = (Units.coeHom ℂ).comp χ :=
    exists_eq_of_forall_eq_sum_mul (torusCharacter hP) c.support c _ fun t => by
      simp only [torusCharacter_apply]
      exact (hfχ t).trans (hc t (hP t t.2))
  refine ⟨∑ a, (k a : ℂ) • torusWeight G T P a, sum_mem fun a _ => ?_, fun H t ht => ?_⟩
  · rw [Int.cast_smul_eq_zsmul]
    exact zsmul_mem (torusWeight_mem_characterLattice G hP hcl a) _
  · have h1 := DFunLike.congr_fun hk t
    have h2 : (t : GL n ℂ) = expUnit ((H : lieAlgebra G) : Matrix n n ℂ) := Units.ext ht
    rw [torusCharacter_apply, h2, torusMonomial_expUnit hP hcl k (coe_mem_lieAlgebra H)] at h1
    refine h1.symm.trans (congrArg Complex.exp ?_)
    simp

/-- **The character lattice is the group of characters**: for a torus `T` in `G`, differentiation is
an isomorphism from the group `X(T)` of the characters of `T` to the character lattice. -/
theorem exists_addEquiv_regularCharacters (hT : IsTorus T) (hTG : T ≤ G) :
    ∃ D : Additive (regularCharacters T) ≃+ characterLattice G T,
      ∀ χ : regularCharacters T,
        IsCharacterDifferential (χ : T →* ℂˣ)
          (D (Additive.ofMul χ) : Module.Dual ℂ (lieSubalgebra G T)) := by
  choose D hD hχ using fun χ : regularCharacters T =>
    exists_isCharacterDifferential (G := G) hT χ.2
  let D₀ : Additive (regularCharacters T) →+ characterLattice G T :=
    { toFun := fun χ => ⟨D χ.toMul, hD _⟩
      map_zero' := Subtype.ext ((hχ 1).unique hT.1 fun H t _ => by simp)
      map_add' := fun χ ψ => Subtype.ext ((hχ (χ.toMul * ψ.toMul)).unique hT.1 fun H t ht => by
        simp [Complex.exp_add, hχ _ H t ht]) }
  have hinj : Function.Injective D₀ := fun χ ψ h => by
    have h1 : D χ.toMul = D ψ.toMul := congrArg Subtype.val h
    exact congrArg Additive.ofMul (Subtype.ext (eq_of_isCharacterDifferential hT.1 hT.2.1 hTG
      χ.toMul.2 ψ.toMul.2 (hχ χ.toMul) (h1 ▸ hχ ψ.toMul)))
  have hsurj : Function.Surjective D₀ := by
    rintro ⟨l, f, hf, g, hg, hmul, hinv, hexp⟩
    have hone : f 1 = 1 := by
      have h := hmul 1 (one_mem T) 1 (one_mem T)
      have h' := hinv 1 (one_mem T)
      rw [mul_one] at h
      have hne : f 1 ≠ 0 := fun h0 => by simp [h0] at h'
      exact (mul_eq_left₀ hne).1 h.symm
    let ψ : T →* ℂ :=
      { toFun := fun t => f t
        map_one' := hone
        map_mul' := fun s t => hmul s s.2 t t.2 }
    let χ : regularCharacters T := ⟨ψ.toHomUnits, f, hf, fun t => rfl⟩
    exact ⟨Additive.ofMul χ, Subtype.ext ((hχ χ).unique hT.1 fun H t ht => hexp H t t.2 ht)⟩
  exact ⟨AddEquiv.ofBijective D₀ ⟨hinj, hsurj⟩, hχ⟩

/-- A regular function on a group isomorphic to a power of the multiplicative group is a regular
function of the coordinates. -/
theorem exists_regular_coordinates {d : ℕ} (e : T ≃* (Fin d → ℂˣ))
    (he : ∀ i j, ∃ f ∈ regularFunctions (Fin d) ℂ, ∀ t : T,
      ((t : GL n ℂ) : Matrix n n ℂ) i j = f (diagonalUnit (e t)))
    {f : GL n ℂ → ℂ} (hf : f ∈ regularFunctions n ℂ) :
    ∃ g ∈ regularFunctions (Fin d) ℂ, ∀ t : T, f t = g (diagonalUnit (e t)) := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨⟨i, j⟩, rfl⟩ | rfl := hf
    · exact he i j
    · choose g hg h using he
      let M : Matrix n n (GL (Fin d) ℂ → ℂ) := Matrix.of fun i j s => g i j s⁻¹
      refine ⟨M.det, ?_, fun t => ?_⟩
      · rw [Matrix.det_apply]
        exact sum_mem fun σ _ => zsmul_mem (prod_mem fun i _ =>
          inverse_mem_regularFunctions (hg _ _)) _
      · have h1 : M.map (Pi.evalRingHom _ (diagonalUnit (e t))) =
            (((t⁻¹ : T) : GL n ℂ) : Matrix n n ℂ) := by
          ext i j
          rw [h, map_inv]
          rfl
        have h2 := RingHom.map_det (Pi.evalRingHom (fun _ => ℂ) (diagonalUnit (e t))) M
        rw [RingHom.mapMatrix_apply, h1] at h2
        refine Eq.trans ?_ h2.symm
        rw [InvMemClass.coe_inv, Matrix.coe_units_inv, Matrix.det_nonsing_inv,
          Ring.inverse_eq_inv']
  | algebraMap c => exact ⟨fun _ => c, const_mem_regularFunctions ℂ c, fun t => rfl⟩
  | add f f' _ _ h h' =>
    obtain ⟨g, hg, h⟩ := h
    obtain ⟨g', hg', h'⟩ := h'
    exact ⟨g + g', add_mem hg hg', fun t => by simp [h, h']⟩
  | mul f f' _ _ h h' =>
    obtain ⟨g, hg, h⟩ := h
    obtain ⟨g', hg', h'⟩ := h'
    exact ⟨g * g', mul_mem hg hg', fun t => by simp [h, h']⟩

/-- **The character lattice of `(ℂˣ) ^ d` is `ℤ ^ d`**: for a torus with coordinates `e`, the
differentials of the monomials in the coordinates form an isomorphism from the exponents to the
character lattice. -/
theorem exists_addEquiv_int (hT : IsTorus T) (hTG : T ≤ G) {d : ℕ} (e : T ≃* (Fin d → ℂˣ))
    (he : ∀ i, ∃ f ∈ regularFunctions n ℂ, ∀ t : T, (e t i : ℂ) = f t)
    (he' : ∀ i j, ∃ f ∈ regularFunctions (Fin d) ℂ, ∀ t : T,
      ((t : GL n ℂ) : Matrix n n ℂ) i j = f (diagonalUnit (e t))) :
    ∃ D : (Fin d → ℤ) ≃+ characterLattice G T,
      ∀ (k : Fin d → ℤ) (H : lieSubalgebra G T) (t : T),
        ((t : GL n ℂ) : Matrix n n ℂ) = NormedSpace.exp ((H : lieAlgebra G) : Matrix n n ℂ) →
          ∏ i, (e t i : ℂ) ^ k i =
            Complex.exp ((D k : Module.Dual ℂ (lieSubalgebra G T)) H) := by
  obtain ⟨D, hD⟩ := exists_addEquiv_regularCharacters hT hTG
  let X : Fin d → regularCharacters T := fun i =>
    ⟨(Pi.evalMonoidHom (fun _ => ℂˣ) i).comp e.toMonoidHom, he i⟩
  let M : (Fin d → ℤ) →+ Additive (regularCharacters T) :=
    { toFun := fun k => Additive.ofMul (∏ i, X i ^ k i)
      map_zero' := by simp
      map_add' := fun k l => by simp [zpow_add, Finset.prod_mul_distrib] }
  have hM : ∀ k (t : T), (((M k).toMul : T →* ℂˣ) t : ℂ) = ∏ i, (e t i : ℂ) ^ k i := fun k t => by
    simp [M, X]
  have hinj : Function.Injective M := (injective_iff_map_eq_zero M).2 fun k hk => by
    funext i
    have h := hM k (e.symm (Pi.mulSingle i (Units.mk0 2 two_ne_zero)))
    rw [hk, MulEquiv.apply_symm_apply, Finset.prod_eq_single i (fun j _ hj => by simp [hj])
      (by simp)] at h
    have h' := congrArg norm h
    simp only [toMul_zero, OneMemClass.coe_one, MonoidHom.one_apply, Units.val_one, norm_one,
      Pi.mulSingle_eq_same, Units.val_mk0, norm_zpow, Complex.norm_ofNat] at h'
    exact (zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)).1 h'.symm
  have hsurj : Function.Surjective M := fun χ => by
    obtain ⟨f, hf, hfχ⟩ := χ.toMul.2
    obtain ⟨g, hg, hgf⟩ := exists_regular_coordinates e he' hf
    obtain ⟨c, hc⟩ := exists_sum_torusMonomial 1 hg
    obtain ⟨k, hk⟩ := exists_eq_of_forall_eq_sum_mul
      (fun k => (Units.coeHom ℂ).comp ((M k).toMul : T →* ℂˣ)) c.support c
      ((Units.coeHom ℂ).comp (χ.toMul : T →* ℂˣ)) fun t => by
        have hd : ((1 * diagonalUnit (e t) * 1⁻¹ : GL (Fin d) ℂ) :
            Matrix (Fin d) (Fin d) ℂ).IsDiag := by
          rw [one_mul, inv_one, mul_one]
          exact Matrix.isDiag_diagonal _
        refine ((hfχ t).trans ((hgf t).trans (hc _ hd))).trans (Finset.sum_congr rfl fun k _ => ?_)
        rw [MonoidHom.comp_apply, Units.coeHom_apply, hM]
        simp [torusMonomial, diagEntry_apply, diagonalUnit]
    exact ⟨k, congrArg Additive.ofMul (Subtype.ext (MonoidHom.ext fun t =>
      Units.ext (DFunLike.congr_fun hk t)))⟩
  refine ⟨(AddEquiv.ofBijective M ⟨hinj, hsurj⟩).trans D, fun k H t ht => ?_⟩
  rw [← hM]
  exact hD _ H t ht

end Checks.AlgebraicGroup
