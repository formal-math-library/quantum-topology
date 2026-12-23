import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.DimensionToGrowth
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Holonomic
import Canon.Lemmas.ClassicalLanglands.Holonomic.Inequality

/-!
# Localisations of holonomic modules

Over a frame of rank `n` on a finitely generated `k`-algebra with coordinates, in characteristic
zero, a finitely generated module whose characteristic variety has dimension at most `n` has
growth `n`; growth passes to localisations at a function; and a module of growth `n` is a module
of the Weyl algebra of holonomic growth, so every submodule of it is finitely generated. Hence
the localisation of a holonomic module at a function is holonomic, and so is the direct image
from an affine open subset, a submodule of a finite product of such localisations.

## Main results

* `DifferentialFrame.HasCharDimLE.hasGrowth`
* `DifferentialFrame.HasGrowth.localization`
* `DifferentialFrame.HasGrowth.hasCharDimLE`
* `DifferentialFrame.HasCharDimLE.localization`
-/

noncomputable section

open MvPolynomial Module

namespace DifferentialFrame

variable {k R D : Type*} [Field k] [CommRing R] [Algebra k R] [Ring D] [Algebra k D]
  {n : ℕ} {Φ : DifferentialFrame R D n} {σ : Type*} {g : σ → R}
  {M : Type*} [AddCommGroup M] [Module k M] [Module D M] [IsScalarTower k D M]
  {M' : Type*} [AddCommGroup M'] [Module k M'] [Module D M'] [IsScalarTower k D M']

/-- A module whose characteristic variety has dimension at most `d` has growth `d`. -/
theorem HasCharDimLE.hasGrowth [Finite σ] (hk : ∀ c, Φ.coeff (algebraMap k R c) = algebraMap k D c)
    (hg : Algebra.adjoin k (Set.range g) = ⊤) {d : ℕ} (h : Φ.HasCharDimLE M d) :
    Φ.HasGrowth k g M d := by
  have := h.1
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule D M).FG)
  have hv : Submodule.span D (Set.range ((↑) : s → M)) = ⊤ := by
    rw [Subtype.range_coe_subtype]
    exact hs
  have hgood : (Φ.spanFiltration _ hv).IsGood := by
    have h : ∀ (S : Set M) (hS : Submodule.span D S = ⊤), S = ↑s →
        (Φ.spanFiltration S hS).IsGood := by
      rintro S hS rfl
      exact spanFiltration_isGood s hS
    exact h _ hv (by rw [Subtype.range_coe_subtype]; rfl)
  refine Φ.hasGrowth_of_spanFiltration g hk _ hv hg ?_
  rw [ringKrullDim_quotient]
  refine iSup_le fun l => ?_
  have hd := h.2 _ hgood l.head.1.asIdeal l.head.1.2 l.head.2
  refine le_trans ?_ hd
  rw [ringKrullDim_quotient]
  exact Order.LTSeries.length_le_krullDim (LTSeries.mk
    (α := PrimeSpectrum.zeroLocus (R := MvPolynomial (Fin n) R) ↑l.head.1.asIdeal) l.length
    (fun i => ⟨(l i).1, (LTSeries.head_le l i : l.head ≤ l i)⟩)
    fun a b hab => l.strictMono hab)

omit [Algebra k R] in
/-- Growth passes to submodules. -/
theorem HasGrowth.of_injective {d : ℕ} (h : Φ.HasGrowth k g M d) (f : M' →ₗ[D] M)
    (hf : Function.Injective f) : Φ.HasGrowth k g M' d := by
  obtain ⟨F, c, hF, hc⟩ := h
  have hinj : ∀ j, Function.Injective ((f.restrictScalars k).restrict
      (p := (F j).comap (f.restrictScalars k)) (q := F j) fun _ h => h) :=
    fun j a b h => Subtype.ext (hf (congrArg Subtype.val h :))
  refine ⟨fun j => (F j).comap (f.restrictScalars k), c,
    ⟨fun a b h => Submodule.comap_mono (hF.mono h),
      fun j => have := hF.finite j; Module.Finite.of_injective _ (hinj j),
      fun s j m hm => ?_, fun i j m hm => ?_, fun m => hF.exhaustive _⟩, fun j => ?_⟩
  · rw [Submodule.mem_comap, LinearMap.restrictScalars_apply, map_smul]
    exact hF.coeff_mem s j _ hm
  · rw [Submodule.mem_comap, LinearMap.restrictScalars_apply, map_smul]
    exact hF.op_mem i j _ hm
  · have := hF.finite j
    exact (LinearMap.finrank_le_finrank_of_injective (hinj j)).trans (hc j)

omit [Algebra k R] [Algebra k D] in
/-- A finite product of modules of growth `d` has growth `d`. -/
theorem HasGrowth.pi {ι : Type*} [Fintype ι] {N : ι → Type*} [∀ i, AddCommGroup (N i)]
    [∀ i, Module k (N i)] [∀ i, Module D (N i)] {d : ℕ} (h : ∀ i, Φ.HasGrowth k g (N i) d) :
    Φ.HasGrowth k g (∀ i, N i) d := by
  choose F c hF hc using h
  let e : ∀ j, Submodule.pi Set.univ (fun i => F i j) →ₗ[k] ∀ i, F i j := fun j =>
    { toFun := fun x i => ⟨x.1 i, x.2 i trivial⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he : ∀ j, Function.Injective (e j) := fun j a b hab =>
    Subtype.ext (funext fun i => congrArg Subtype.val (congrFun hab i))
  refine ⟨fun j => Submodule.pi Set.univ fun i => F i j, ∑ i, c i,
    ⟨fun a b h m hm i hi => (hF i).mono h (hm i hi),
      fun j => have := fun i => (hF i).finite j; Module.Finite.of_injective _ (he j),
      fun s j m hm i hi => (hF i).coeff_mem s j _ (hm i hi),
      fun a j m hm i hi => (hF i).op_mem a j _ (hm i hi), fun m => ?_⟩, fun j => ?_⟩
  · choose b hb using fun i => (hF i).exhaustive (m i)
    exact ⟨Finset.univ.sup b, fun i _ => (hF i).mono (Finset.le_sup (Finset.mem_univ i)) (hb i)⟩
  · have := fun i => (hF i).finite j
    refine (LinearMap.finrank_le_finrank_of_injective (he j)).trans ?_
    rw [Module.finrank_pi_fintype, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => hc i j

/-- Growth passes to the localisation at a function. -/
theorem HasGrowth.localization (hk : ∀ c, Φ.coeff (algebraMap k R c) = algebraMap k D c)
    (hg : Algebra.adjoin k (Set.range g) = ⊤) {d : ℕ} (h : Φ.HasGrowth k g M d)
    (ι : M →ₗ[D] M') (f : R) (hinj : Function.Injective fun m : M' => Φ.coeff f • m)
    (hgen : ∀ m' : M', ∃ (p : ℕ) (m : M), Φ.coeff (f ^ p) • m' = ι m) :
    Φ.HasGrowth k g M' d := by
  obtain ⟨F, c, hF, hc⟩ := h
  choose a ha using hF.exists_coeff_mem hk hg
  let δ := Finset.univ.sup fun i => a (Φ.der i f)
  set e := a f + δ + 1 with he
  let G : ℕ → Submodule k M' := fun j =>
    ((F (e * j)).map (ι.restrictScalars k)).comap (Algebra.lsmul k k M' (Φ.coeff (f ^ j) : D))
  have hG : ∀ {j m'}, m' ∈ G j ↔ ∃ m ∈ F (e * j), ι m = Φ.coeff (f ^ j) • m' := Iff.rfl
  have hpow : ∀ j, Function.Injective fun m : M' => Φ.coeff (f ^ j) • m := by
    intro j
    induction j with
    | zero => intro x y hxy; simpa using hxy
    | succ j ih =>
      intro x y hxy
      refine ih (hinj ?_)
      simpa [pow_succ', mul_smul] using hxy
  have hres : ∀ j, Function.Injective ((Algebra.lsmul k k M' (Φ.coeff (f ^ j) : D)).restrict
      (p := G j) (q := (F (e * j)).map (ι.restrictScalars k)) fun _ h => h) :=
    fun j x y hxy => Subtype.ext (hpow j (congrArg Subtype.val hxy :))
  refine ⟨G, c * e ^ d, ⟨monotone_nat_of_le_succ fun j m' hm' => ?_, fun j => ?_,
    fun s j m' hm' => ?_, fun i j m' hm' => ?_, fun m' => ?_⟩, fun j => ?_⟩
  · obtain ⟨m, hm, e1⟩ := hG.1 hm'
    refine hG.2 ⟨Φ.coeff f • m, hF.mono (by rw [Nat.mul_succ]; omega) (ha f _ m hm), ?_⟩
    rw [map_smul, e1, pow_succ', map_mul, mul_smul]
  · have := hF.finite (e * j)
    exact Module.Finite.of_injective _ (hres j)
  · obtain ⟨m, hm, e1⟩ := hG.1 hm'
    refine hG.2 ⟨Φ.coeff (g s) • Φ.coeff f • m, hF.mono (by rw [Nat.mul_succ]; omega)
      (hF.coeff_mem s _ _ (ha f _ m hm)), ?_⟩
    rw [map_smul, map_smul, e1, ← mul_smul, ← mul_smul, ← mul_smul, ← map_mul, ← map_mul,
      ← map_mul]
    congr 2
    ring
  · obtain ⟨m, hm, e1⟩ := hG.1 hm'
    refine hG.2 ⟨Φ.op i • Φ.coeff f • m - (j + 1) • Φ.coeff (Φ.der i f) • m, ?_, ?_⟩
    · refine sub_mem (hF.mono (by rw [Nat.mul_succ]; omega) (hF.op_mem i _ _ (ha f _ m hm)))
        (Submodule.smul_of_tower_mem _ _ (hF.mono ?_ (ha _ _ m hm)))
      have : a (Φ.der i f) ≤ δ :=
        Finset.le_sup (f := fun i => a (Φ.der i f)) (Finset.mem_univ i)
      rw [Nat.mul_succ]
      omega
    · have h1 : Φ.op i • Φ.coeff f • Φ.coeff (f ^ j) • m' =
          Φ.coeff (f ^ (j + 1)) • Φ.op i • m' +
            (j + 1) • Φ.coeff (Φ.der i f) • Φ.coeff (f ^ j) • m' := by
        rw [← mul_smul (Φ.coeff f), ← map_mul, ← pow_succ', ← mul_smul, Φ.op_coeff, add_smul,
          mul_smul, Derivation.leibniz_pow, Nat.add_sub_cancel, smul_eq_mul, map_nsmul,
          smul_assoc, map_mul, ← mul_smul (Φ.coeff (Φ.der i f)), ← map_mul, ← map_mul,
          mul_comm (f ^ j)]
      rw [map_sub, map_smul, map_smul, map_nsmul, map_smul, e1, h1, add_sub_cancel_right]
  · obtain ⟨p, m, e1⟩ := hgen m'
    obtain ⟨j, hj⟩ := hF.exhaustive m
    have key : ∀ q, ∃ m₁ ∈ F (j + a f * q), ι m₁ = Φ.coeff (f ^ (q + p)) • m' := by
      intro q
      induction q with
      | zero => exact ⟨m, by simpa using hj, by rw [Nat.zero_add]; exact e1.symm⟩
      | succ q ih =>
        obtain ⟨m₁, hm₁, hq⟩ := ih
        refine ⟨Φ.coeff f • m₁, hF.mono (by rw [Nat.mul_succ]; omega) (ha f _ m₁ hm₁), ?_⟩
        rw [map_smul, hq, Nat.add_right_comm, pow_succ', map_mul, mul_smul]
    obtain ⟨m₁, hm₁, hq⟩ := key j
    refine ⟨j + p, hG.2 ⟨m₁, hF.mono ?_ hm₁, hq⟩⟩
    rw [he]
    nlinarith [Nat.zero_le δ, Nat.zero_le p]
  · have := hF.finite (e * j)
    refine (LinearMap.finrank_le_finrank_of_injective (hres j)).trans
      ((Submodule.finrank_map_le _ _).trans ((hc _).trans ?_))
    rw [mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by rw [he]; nlinarith) d)

section Coordinates

variable (Φ) (hk : ∀ c, Φ.coeff (algebraMap k R c) = algebraMap k D c) (x : Fin n → R)
  (hx : ∀ i j, Φ.der i (x j) = if i = j then 1 else 0)

/-- The operators of the coordinates and of the derivations satisfy the relations of the Weyl
algebra. -/
def weylAction (M : Type*) [AddCommGroup M] [Module k M] [Module D M] [IsScalarTower k D M] :
    WeylAction k n M where
  X i := Algebra.lsmul k k M (Φ.coeff (x i) : D)
  D i := Algebra.lsmul k k M (Φ.op i : D)
  commute_X i j := Commute.map (Commute.map (Commute.all (x i) (x j)) Φ.coeff) _
  commute_D i j := Commute.map (Φ.op_commute i j) _
  commutator i j := by
    rw [← map_mul, ← map_mul, ← map_sub, Φ.op_coeff, add_sub_cancel_left, hx]
    split_ifs <;> simp

include hk hx

/-- A module of growth `n` has holonomic growth for the Weyl algebra of the coordinates. -/
theorem HasGrowth.isHolonomic_weylAction (hg : Algebra.adjoin k (Set.range g) = ⊤)
    (h : Φ.HasGrowth k g M n) : (Φ.weylAction (k := k) x hx M).IsHolonomic := by
  obtain ⟨F, c, hF, hc⟩ := h
  choose a ha using hF.exists_coeff_mem hk hg
  set e := Finset.univ.sup (fun i => a (x i)) + 1 with he
  refine ⟨fun j => F (e * j), c * e ^ n, ⟨fun p q hpq => hF.mono (Nat.mul_le_mul_left _ hpq),
    fun j => hF.finite _, fun i j m hm => hF.mono ?_ (ha _ _ m hm),
    fun i j m hm => hF.mono ?_ (hF.op_mem i _ m hm), fun m => ?_⟩, fun j => (hc _).trans ?_⟩
  · have := Finset.le_sup (f := fun i => a (x i)) (Finset.mem_univ i)
    rw [Nat.mul_succ]
    omega
  · rw [Nat.mul_succ]
    omega
  · exact (hF.exhaustive m).imp fun j hj => hF.mono (Nat.le_mul_of_pos_left j (by omega)) hj
  · rw [mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by rw [he]; nlinarith) n)

omit hk [Algebra k R] in
/-- A submodule is invariant for the Weyl action. -/
theorem isInvariant_restrictScalars (N : Submodule D M) :
    (Φ.weylAction (k := k) x hx M).IsInvariant (N.restrictScalars k) :=
  ⟨fun i _ hm => N.smul_mem (Φ.coeff (x i)) hm, fun i _ hm => N.smul_mem (Φ.op i) hm⟩

/-- A module of growth `n` is Noetherian. -/
theorem HasGrowth.isNoetherian [CharZero k] (hg : Algebra.adjoin k (Set.range g) = ⊤)
    (h : Φ.HasGrowth k g M n) : IsNoetherian D M :=
  have := (h.isHolonomic_weylAction Φ hk x hx hg).wellFoundedGT
  isNoetherian_iff'.2 <| StrictMono.wellFoundedGT
    (f := fun N : Submodule D M => (⟨N.restrictScalars k, Φ.isInvariant_restrictScalars x hx N⟩ :
      {N : Submodule k M // (Φ.weylAction (k := k) x hx M).IsInvariant N}))
    fun _ _ hlt => hlt

variable {Φ}

/-- A module of growth `n` is finitely generated with characteristic variety of dimension at most
`n`. -/
theorem HasGrowth.hasCharDimLE [CharZero k] [Finite σ]
    (hg : Algebra.adjoin k (Set.range g) = ⊤) (h : Φ.HasGrowth k g M n) : Φ.HasCharDimLE M n := by
  have := h.isNoetherian Φ hk x hx hg
  exact ⟨inferInstance, fun G hG P _ hP => le_trans (ringKrullDim_le_of_surjective
    (Ideal.Quotient.factor hP) (Ideal.Quotient.factor_surjective hP))
    (h.ringKrullDim_le hk hg hG)⟩

/-- The localisation of a holonomic module at a function is holonomic. -/
theorem HasCharDimLE.localization [CharZero k] [Finite σ]
    (hg : Algebra.adjoin k (Set.range g) = ⊤) (h : Φ.HasCharDimLE M n)
    (ι : M →ₗ[D] M') (f : R) (hinj : Function.Injective fun m : M' => Φ.coeff f • m)
    (hgen : ∀ m' : M', ∃ (p : ℕ) (m : M), Φ.coeff (f ^ p) • m' = ι m) :
    Φ.HasCharDimLE M' n :=
  ((h.hasGrowth hk hg).localization hk hg ι f hinj hgen).hasCharDimLE hk x hx hg

/-- A module embedded in finitely many localisations of a holonomic module is holonomic. This is
the form of the direct image from an affine open subset. -/
theorem HasCharDimLE.of_injective_pi_localization [CharZero k] [Finite σ]
    (hg : Algebra.adjoin k (Set.range g) = ⊤) (h : Φ.HasCharDimLE M n) {τ : Type*} [Fintype τ]
    {N : τ → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module k (N i)] [∀ i, Module D (N i)]
    [∀ i, IsScalarTower k D (N i)] (ι : ∀ i, M →ₗ[D] N i) (f : τ → R)
    (hinj : ∀ i, Function.Injective fun m : N i => Φ.coeff (f i) • m)
    (hgen : ∀ i (m' : N i), ∃ (p : ℕ) (m : M), Φ.coeff (f i ^ p) • m' = ι i m)
    (e : M' →ₗ[D] ∀ i, N i) (he : Function.Injective e) : Φ.HasCharDimLE M' n :=
  ((HasGrowth.pi fun i => (h.hasGrowth hk hg).localization hk hg (ι i) (f i) (hinj i) (hgen i)
    ).of_injective e he).hasCharDimLE hk x hx hg

end Coordinates

end DifferentialFrame
