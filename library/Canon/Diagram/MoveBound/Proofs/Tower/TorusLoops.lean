/-
Short loops generating the group of a listed torus.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.ListedPresentation
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.LowDimensionalTopology.Tower.ShortBasis

/-!
# Short loops of a listed torus

The loops at a label of a listed complex that is a torus have two generators given by closed
walks whose length is bounded in the number of labels: the abelianised short presentation has a
short basis.

## Main results

* `LowDimensionalTopology.Tower.exists_short_torus_loops`.
-/

open Manifold3 (tetrahedraSpace)
open NormalSurfaces.Conjugacy (walkVal)
open LowDimensionalTopology.ListedGroup

noncomputable section

namespace LowDimensionalTopology.Tower

variable {N : ℕ} {c : ℕ × List (List ℕ)} {v : ℕ}

/-- The exponent vector of a word. -/
def exponentHom (N : ℕ) : FreeGroup (Fin N) →* Multiplicative (Fin N → ℤ) :=
  FreeGroup.lift fun k => Multiplicative.ofAdd (Pi.single k 1)

/-- The exponents of a word are bounded by its length. -/
theorem abs_exponentHom_le (w : FreeGroup (Fin N)) (k : Fin N) :
    |(exponentHom N w).toAdd k| ≤ w.toWord.length := by
  rw [show (exponentHom N w) = exponentHom N (FreeGroup.mk w.toWord) by rw [FreeGroup.mk_toWord]]
  generalize w.toWord = L
  induction L with
  | nil => simp [← FreeGroup.one_eq_mk]
  | cons p t ih =>
    rw [show FreeGroup.mk (p :: t) = FreeGroup.mk [p] * FreeGroup.mk t from
      (FreeGroup.mul_mk (L₁ := [p]) (L₂ := t)).symm, map_mul, toAdd_mul, Pi.add_apply,
      List.length_cons]
    have h1 : |(exponentHom N (FreeGroup.mk [p])).toAdd k| ≤ 1 := by
      obtain ⟨a, _ | _⟩ := p <;> simp [exponentHom, FreeGroup.lift_mk, Pi.single_apply] <;>
        split <;> simp
    push_cast
    linarith [abs_add_le ((exponentHom N (FreeGroup.mk [p])).toAdd k)
      ((exponentHom N (FreeGroup.mk t)).toAdd k)]

/-- The word with given exponents. -/
def exponentWord (w : Fin N → ℤ) : FreeGroup (Fin N) :=
  ((List.finRange N).map fun k => FreeGroup.of k ^ w k).prod

/-- Its exponents are the given ones. -/
theorem exponentHom_exponentWord (w : Fin N → ℤ) :
    (exponentHom N (exponentWord w)).toAdd = w := by
  rw [exponentWord, map_list_prod, List.map_map, toAdd_list_sum, List.map_map]
  conv_rhs => rw [pi_eq_sum_univ' w, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  simp [exponentHom]

/-- The class has the value of a closed walk of at most `M` steps. -/
def HasWalk (hv : SameMember c v v) (M : ℕ)
    (x : FundamentalGroup (tetrahedraSpace c) (labelVertex hv)) : Prop :=
  ∃ l, isWalk c v v l ∧ l.length ≤ M + 1 ∧ loopValue hv x = walkVal (stepVal c) l

variable {hv : SameMember c v v} {M M' : ℕ}
  {x y : FundamentalGroup (tetrahedraSpace c) (labelVertex hv)}

/-- The constant loop. -/
theorem HasWalk.one : HasWalk hv M 1 :=
  ⟨[v], isWalk_singleton.2 ⟨rfl, rfl, hv⟩, by simp, (map_one _).trans rfl⟩

/-- Two loops in a row. -/
theorem HasWalk.mul (h : HasWalk hv M x) (h' : HasWalk hv M' y) : HasWalk hv (M + M') (x * y) := by
  obtain ⟨l, hl, hlM, hlx⟩ := h
  obtain ⟨l', hl', hlM', hly⟩ := h'
  obtain ⟨h3, v3⟩ := isWalk_append hl hl'
  refine ⟨_, h3, ?_, by rw [map_mul, hlx, hly, v3]⟩
  simp only [List.length_append, List.length_tail]
  omega

/-- A loop backwards. -/
theorem HasWalk.inv (h : HasWalk hv M x) : HasWalk hv M x⁻¹ := by
  obtain ⟨l, hl, hlM, hlx⟩ := h
  obtain ⟨h3, v3⟩ := isWalk_reverse hl
  exact ⟨_, h3, by rwa [List.length_reverse], by rw [map_inv, hlx, v3]⟩

/-- Powers of a loop. -/
theorem HasWalk.zpow (h : HasWalk hv M x) (z : ℤ) : HasWalk hv (z.natAbs * M) (x ^ z) := by
  have key : ∀ n : ℕ, HasWalk hv (n * M) (x ^ n) := fun n => by
    induction n with
    | zero => simpa using HasWalk.one
    | succ n ih =>
      rw [pow_succ, Nat.succ_mul]
      exact ih.mul h
  cases z with
  | ofNat n => simpa using key n
  | negSucc n =>
    rw [zpow_negSucc, Int.natAbs_negSucc]
    exact (key (n + 1)).inv

/-- The bound for the walks of the generators of a torus with labels up to `n`. -/
def torusWalkBound (n : ℕ) : ℕ :=
  shortBasisBound ((n + 1) * (n + 1)) (n + 3) * (2 * (n + 1)) + 1

/-- **Short generators of a listed torus.** -/
theorem exists_short_torus_loops (hv : SameMember c v v)
    (g : tetrahedraSpace c ≃ₜ Circle × Circle) :
    ∃ x : Fin 2 → FundamentalGroup (tetrahedraSpace c) (labelVertex hv),
      (∀ y, ∃ m n : ℤ, y = x 0 ^ m * x 1 ^ n) ∧
      (∀ m n : ℤ, x 0 ^ m * x 1 ^ n = 1 → m = 0 ∧ n = 0) ∧
      ∀ i, ∃ (l : List ℕ) (γ : Path (labelVertex hv) (labelVertex hv)),
        isWalk c v v l ∧ l.length ≤ torusWalkBound c.1 ∧
        (labelTransport c).toFun γ = walkVal (stepVal c) l ∧
        x i = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) := by
  have : PathConnectedSpace (tetrahedraSpace c) :=
    g.symm.surjective.pathConnectedSpace g.symm.continuous
  obtain ⟨φ, hφ, ⟨R, hR, hRlen⟩, -, hgen⟩ := exists_bounded_presentation hv
  set ω : FundamentalGroup (tetrahedraSpace c) (labelVertex hv) →* Multiplicative (ℤ × ℤ) :=
    (MulEquiv.prodMultiplicative ℤ ℤ).symm.toMonoidHom.comp
      ((((Circle.fundamentalGroupEquiv (g (labelVertex hv)).1).prodCongr
        (Circle.fundamentalGroupEquiv (g (labelVertex hv)).2)).toMonoidHom.comp
        (FundamentalGroup.prodMulEquiv (g (labelVertex hv)).1
          (g (labelVertex hv)).2).toMonoidHom).comp
        (FundamentalGroup.map (g : C(tetrahedraSpace c, Circle × Circle)) (labelVertex hv))) with hω
  have hbij : Function.Bijective ω := by
    rw [hω]
    simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom]
    exact ((MulEquiv.bijective _).comp ((MulEquiv.bijective _).comp (MulEquiv.bijective _))).comp
      (FundamentalGroup.map_homeomorph_bijective g _)
  -- the values of the exponent vectors
  let θ : (Fin (pairBound c) → ℤ) →+ ℤ × ℤ :=
    { toFun := fun w => ∑ k, w k • (ω (φ (FreeGroup.of k))).toAdd
      map_zero' := by simp
      map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib] }
  have hθ : ∀ y, θ (exponentHom _ y).toAdd = (ω (φ y)).toAdd := by
    have h : (AddMonoidHom.toMultiplicative θ).comp (exponentHom _) = ω.comp φ :=
      FreeGroup.ext_hom _ _ fun k => by
        simp [exponentHom, θ, Pi.single_apply]
    exact fun y => congrArg Multiplicative.toAdd (DFunLike.congr_fun h y)
  have hsurj : Function.Surjective θ := fun z => by
    obtain ⟨p, hp⟩ := hbij.2 (Multiplicative.ofAdd z)
    obtain ⟨y, rfl⟩ := hφ p
    exact ⟨_, (hθ y).trans (congrArg Multiplicative.toAdd hp)⟩
  set R' : Set (Fin (pairBound c) → ℤ) := (fun r => (exponentHom _ r).toAdd) '' R
  have hker : θ.ker = AddSubgroup.closure R' := by
    refine le_antisymm (fun w hw => ?_) ((AddSubgroup.closure_le _).2 ?_)
    · have hy : exponentWord w ∈ φ.ker := MonoidHom.mem_ker.2 (hbij.1 (by
        rw [map_one]
        refine Multiplicative.toAdd.injective ?_
        rw [← hθ, exponentHom_exponentWord, toAdd_one]
        exact hw))
      have hle : Subgroup.normalClosure R ≤
          (AddSubgroup.toSubgroup (AddSubgroup.closure R')).comap (exponentHom _) :=
        Subgroup.normalClosure_le_normal fun r hr => AddSubgroup.subset_closure ⟨r, hr, rfl⟩
      have := hle (hR ▸ hy)
      simp only [Subgroup.mem_comap] at this
      rw [← exponentHom_exponentWord w]
      exact this
    · rintro _ ⟨r, hr, rfl⟩
      show θ _ = 0
      rw [hθ, show φ r = 1 from MonoidHom.mem_ker.1 (hR ▸ Subgroup.subset_normalClosure hr),
        map_one, toAdd_one]
  obtain ⟨u, w, huB, hwB, hgenθ⟩ := exists_short_basis θ hsurj R' hker (K := c.1 + 3) (by
    rintro _ ⟨r, hr, rfl⟩ k
    exact (abs_exponentHom_le r k).trans (Nat.cast_le.2 (hRlen r hr)))
  let x : Fin 2 → FundamentalGroup (tetrahedraSpace c) (labelVertex hv) :=
    ![φ (exponentWord u), φ (exponentWord w)]
  have hx : ∀ m n : ℤ, (ω (x 0 ^ m * x 1 ^ n)).toAdd = m • θ u + n • θ w := fun m n => by
    rw [map_mul, map_zpow, map_zpow, toAdd_mul, toAdd_zpow, toAdd_zpow]
    congr 2 <;> simp [x, ← hθ, exponentHom_exponentWord]
  refine ⟨x, fun y => ?_, fun m n hmn => ?_, fun i => ?_⟩
  · obtain ⟨z, hz⟩ := hsurj (ω y).toAdd
    obtain ⟨m, n, hmn⟩ := hgenθ z
    refine ⟨m, n, hbij.1 (Multiplicative.toAdd.injective ?_)⟩
    rw [hx, ← hmn, hz]
  · have h0 : m • θ u + n • θ w = 0 := by rw [← hx, hmn, map_one, toAdd_one]
    obtain ⟨z₁, hz₁⟩ := hsurj (1, 0)
    obtain ⟨z₂, hz₂⟩ := hsurj (0, 1)
    obtain ⟨a₁, b₁, e₁⟩ := hgenθ z₁
    obtain ⟨a₂, b₂, e₂⟩ := hgenθ z₂
    rw [hz₁, Prod.ext_iff] at e₁
    rw [hz₂, Prod.ext_iff] at e₂
    rw [Prod.ext_iff] at h0
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_zero, Prod.snd_zero] at e₁ e₂ h0
    have hd : ((θ u).1 * (θ w).2 - (θ u).2 * (θ w).1) * (a₁ * b₂ - b₁ * a₂) = 1 := by
      linear_combination -(a₂ * (θ u).2 + b₂ * (θ w).2) * e₁.1 +
        (a₂ * (θ u).1 + b₂ * (θ w).1) * e₁.2 - e₂.2
    constructor
    · linear_combination (-m) * hd + (a₁ * b₂ - b₁ * a₂) * (θ w).2 * h0.1 -
        (a₁ * b₂ - b₁ * a₂) * (θ w).1 * h0.2
    · linear_combination (-n) * hd - (a₁ * b₂ - b₁ * a₂) * (θ u).2 * h0.1 +
        (a₁ * b₂ - b₁ * a₂) * (θ u).1 * h0.2
  · have key : ∀ e : Fin (pairBound c) → ℤ, ∑ k, |e k| ≤ shortBasisBound (pairBound c) (c.1 + 3) →
        HasWalk hv (torusWalkBound c.1 - 1) (φ (exponentWord e)) := by
      intro e he
      have hlist : ∀ L : List (Fin (pairBound c)), HasWalk hv
          ((L.map fun k => (e k).natAbs * (2 * (c.1 + 1))).sum)
          (φ (L.map fun k => FreeGroup.of k ^ e k).prod) := fun L => by
        induction L with
        | nil => simpa using HasWalk.one
        | cons k L ih =>
          simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul, map_zpow]
          exact (HasWalk.zpow (hgen k) (e k)).mul ih
      obtain ⟨l, hl, hlen, hlv⟩ := hlist (List.finRange (pairBound c))
      refine ⟨l, hl, hlen.trans ?_, hlv⟩
      rw [← Fin.sum_univ_def, ← Finset.sum_mul, torusWalkBound, Nat.add_sub_cancel]
      gcongr
      have : (((∑ k, (e k).natAbs : ℕ)) : ℤ) ≤ shortBasisBound (pairBound c) (c.1 + 3) := by
        simpa [Int.natCast_natAbs] using he
      exact_mod_cast this
    have hw' : HasWalk hv (torusWalkBound c.1 - 1) (x i) := by
      fin_cases i
      · exact key u huB
      · exact key w hwB
    obtain ⟨l, hl, hlen, hlv⟩ := hw'
    obtain ⟨hr, hrv⟩ := isWalk_reverse hl
    obtain ⟨γ, hγ⟩ := exists_path_of_walk hr hv hv
    refine ⟨_, γ, hr, ?_, hγ, loopValue_injective hv ?_⟩
    · rw [List.length_reverse]
      simp only [torusWalkBound] at hlen ⊢
      omega
    · rw [loopValue_mk, hγ, hrv, inv_inv, hlv]

end LowDimensionalTopology.Tower
