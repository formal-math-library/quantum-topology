import Canon.Lemmas.ComplementaryLemmas.LinearSmash.Coherence
import Mathlib.GroupTheory.Perm.Sign

/-!
# Powers for smash products given on points

The symmetric group on `n` letters acts on the power `Mⁿ = M ∧ ⋯ ∧ M` from the right: up to a fixed
isometry, `σ` takes `x₁ ∧ ⋯ ∧ xₙ` to `x_{σ 1} ∧ ⋯ ∧ x_{σ n}`.

## Main definitions

* `ComplementaryLemmas.LinearSmash.SmashData.pow`: the powers of an object, with `M⁰` the sphere.
* `ComplementaryLemmas.LinearSmash.SmashData.powAct`: the action of the symmetric groups.
-/

universe u v w

open CategoryTheory CoordinateFree

noncomputable section

namespace ComplementaryLemmas.LinearSmash

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (e : (PiLp 2 fun _ : Fin 2 => U) ≃ₗᵢ[ℝ] U)

section Vectors

/-- The vector `e(⋯ e(a₀, a₁) ⋯, aₙ)`. -/
def vec : ∀ n : ℕ, (Fin (n + 1) → U) → U
  | 0, a => a 0
  | n + 1, a => pair e (vec n fun i => a i.castSucc) (a (Fin.last _))

theorem exists_vec : ∀ (n : ℕ) (u : U), ∃ a, vec e n a = u
  | 0, u => ⟨fun _ => u, rfl⟩
  | n + 1, u => by
    obtain ⟨v, b, rfl⟩ := exists_pair e u
    obtain ⟨a, rfl⟩ := exists_vec n v
    refine ⟨Fin.snoc a b, ?_⟩
    simp only [vec, Fin.snoc_castSucc, Fin.snoc_last]

theorem isometry_ext_vec (n : ℕ) {f g : U →ₗᵢ[ℝ] U} (h : ∀ a, f (vec e n a) = g (vec e n a)) :
    f = g :=
  LinearIsometry.ext fun u => by
    obtain ⟨a, rfl⟩ := exists_vec e n u
    exact h a

end Vectors

/-- A permutation of the first letters, extended by fixing the last one. -/
def extend {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  finSuccEquivLast.symm.permCongr σ.optionCongr

@[simp]
theorem extend_castSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    extend σ i.castSucc = (σ i).castSucc := by
  simp [extend, Equiv.permCongr_apply]

@[simp]
theorem extend_last {n : ℕ} (σ : Equiv.Perm (Fin n)) : extend σ (Fin.last n) = Fin.last n := by
  simp [extend, Equiv.permCongr_apply]

theorem extend_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) : (extend σ)⁻¹ = extend σ⁻¹ := by
  rw [inv_eq_iff_mul_eq_one]
  refine Equiv.ext fun i => ?_
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

theorem extend_swap {n : ℕ} (i j : Fin n) :
    extend (Equiv.swap i j) = Equiv.swap i.castSucc j.castSucc := by
  refine Equiv.ext fun l => ?_
  refine Fin.lastCases ?_ (fun l => ?_) l
  · rw [extend_last, Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last i).ne'
      (Fin.castSucc_lt_last j).ne']
  · rw [extend_castSucc, (Fin.castSucc_injective n).swap_apply]

variable {e} {𝒜 : Type v} [Category.{w} 𝒜] {pts : 𝒜 ⥤ PointSystem U}

namespace SmashData

variable (S : SmashData e pts) {M N P : 𝒜}

variable (M) in
/-- The powers `M⁰ = S`, `M¹ = M`, `M^{n+2} = M^{n+1} ∧ M`. -/
def pow : ℕ → 𝒜
  | 0 => S.sphere
  | 1 => M
  | n + 2 => S.tensor (pow (n + 1)) M

/-- The powers of a map. -/
def powMap (f : M ⟶ N) : ∀ n, S.pow M n ⟶ S.pow N n
  | 0 => 𝟙 _
  | 1 => f
  | n + 2 => S.tensorMap (powMap f (n + 1)) f

variable (M) in
theorem powMap_id : ∀ n, S.powMap (𝟙 M) n = 𝟙 _
  | 0 => rfl
  | 1 => rfl
  | n + 2 => (congrArg (S.tensorMap · (𝟙 M)) (powMap_id (n + 1))).trans (S.tensorMap_id _ M)

theorem powMap_comp (f : M ⟶ N) (g : N ⟶ P) : ∀ n,
    S.powMap (f ≫ g) n = S.powMap f n ≫ S.powMap g n
  | 0 => (Category.id_comp _).symm
  | 1 => rfl
  | n + 2 => (congrArg (S.tensorMap · (f ≫ g)) (powMap_comp f g (n + 1))).trans
    (S.tensorMap_comp _ _ f g)

/-- The point `x₀ ∧ ⋯ ∧ xₙ`. -/
def tens : ∀ n : ℕ, (Fin (n + 1) → (pts.obj M).Point) → (pts.obj (S.pow M (n + 1))).Point
  | 0, x => x 0
  | n + 1, x => S.tmul (tens n fun i => x i.castSucc) (x (Fin.last _))

theorem ap_powMap (f : M ⟶ N) : ∀ (n : ℕ) (x : Fin (n + 1) → (pts.obj M).Point),
    ap pts (S.powMap f (n + 1)) (S.tens n x) = S.tens n fun i => ap pts f (x i)
  | 0, _ => rfl
  | n + 1, _ => (S.ap_tensorMap _ _ _ _).trans (congrArg (S.tmul · _) (ap_powMap f n _))

variable [pts.Full] [pts.Faithful]

/-- Maps out of a power that agree on the points `x₀ ∧ ⋯ ∧ xₙ` are equal. -/
theorem pow_ext : ∀ (n : ℕ) {P : 𝒜} {φ ψ : S.pow M (n + 1) ⟶ P},
    (∀ x, ap pts φ (S.tens n x) = ap pts ψ (S.tens n x)) → φ = ψ
  | 0, _, _, _, h => ap_ext fun x => h fun _ => x
  | n + 1, _, φ, ψ, h => S.homEquiv.injective (pow_ext n fun x => S.eval_injective <|
      (S.eval_homEquiv φ (S.tens n x)).trans <| (funext fun y => by
        have := h (Fin.snoc x y)
        simp only [tens, Fin.snoc_castSucc, Fin.snoc_last] at this
        exact this).trans
      (S.eval_homEquiv ψ (S.tens n x)).symm)

/-- An endomorphism of a power permutes the factors if, up to an isometry, it takes
`x₀ ∧ ⋯ ∧ xₙ` to `x_{σ 0} ∧ ⋯ ∧ x_{σ n}`. -/
def Permutes {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (ψ : S.pow M (n + 1) ⟶ S.pow M (n + 1)) :
    Prop :=
  ∃ p : U →ₗᵢ[ℝ] U, (∀ a, p (vec e n a) = vec e n fun i => a (σ⁻¹ i)) ∧
    ∀ x, ap pts ψ (S.tens n x) = (pts.obj _).act p (S.tens n fun i => x (σ i))

variable {S}

theorem Permutes.unique {n : ℕ} {σ : Equiv.Perm (Fin (n + 1))}
    {φ ψ : S.pow M (n + 1) ⟶ S.pow M (n + 1)} (hφ : S.Permutes σ φ) (hψ : S.Permutes σ ψ) :
    φ = ψ := by
  obtain ⟨p, hp, hφ⟩ := hφ
  obtain ⟨q, hq, hψ⟩ := hψ
  obtain rfl : p = q := isometry_ext_vec e n fun a => (hp a).trans (hq a).symm
  exact S.pow_ext n fun x => (hφ x).trans (hψ x).symm

omit [pts.Full] [pts.Faithful] in
theorem Permutes.one {n : ℕ} : S.Permutes (M := M) (1 : Equiv.Perm (Fin (n + 1))) (𝟙 _) :=
  ⟨1, fun _ => rfl, fun x => by rw [ap_id, (pts.obj _).act_one]; rfl⟩

omit [pts.Full] [pts.Faithful] in
theorem Permutes.mul {n : ℕ} {σ τ : Equiv.Perm (Fin (n + 1))}
    {φ ψ : S.pow M (n + 1) ⟶ S.pow M (n + 1)} (hφ : S.Permutes σ φ) (hψ : S.Permutes τ ψ) :
    S.Permutes (σ * τ) (φ ≫ ψ) := by
  obtain ⟨p, hp, hφ⟩ := hφ
  obtain ⟨q, hq, hψ⟩ := hψ
  refine ⟨p * q, fun a => ?_, fun x => ?_⟩
  · rw [LinearIsometry.coe_mul, Function.comp_apply, hq, hp, mul_inv_rev]
    rfl
  · rw [ap_comp, hφ, ap_act, hψ, ← (pts.obj _).act_mul]
    rfl

omit [pts.Full] [pts.Faithful] in
theorem Permutes.extend {n : ℕ} {σ : Equiv.Perm (Fin (n + 1))}
    {φ : S.pow M (n + 1) ⟶ S.pow M (n + 1)} (hφ : S.Permutes σ φ) :
    S.Permutes (n := n + 1) (extend σ) (S.tensorMap φ (𝟙 M)) := by
  obtain ⟨p, hp, hφ⟩ := hφ
  refine ⟨sum e p 1, fun a => ?_, fun x => ?_⟩
  · rw [extend_inv]
    simp only [vec, sum_pair, hp, extend_castSucc, extend_last, LinearIsometry.coe_one, id]
  · simp only [tens, extend_castSucc, extend_last]
    exact (S.ap_tensorMap φ (𝟙 M) _ _).trans
      ((congrArg₂ S.tmul (hφ _) (ap_id _)).trans (S.isBilinear_tmul.act_left p _ _))

variable (S M)

omit [pts.Full] [pts.Faithful] in
theorem permutes_swap_zero :
    S.Permutes (M := M) (Equiv.swap (0 : Fin 2) 1) (S.braidHom M M) := by
  refine ⟨twist e, fun a => ?_, fun x => ?_⟩
  · rw [Equiv.swap_inv]
    exact twist_pair e (a 0) (a 1)
  · exact S.ap_braidHom (x 0) (x 1)

/-- The exchange of the last two factors. -/
def swapLast (T M : 𝒜) : S.tensor (S.tensor T M) M ⟶ S.tensor (S.tensor T M) M :=
  S.assocHom T M M ≫ S.tensorMap (𝟙 T) (S.braidHom M M) ≫ S.assocInv T M M

theorem swapLast_assocHom (T M : 𝒜) : S.swapLast T M ≫ S.assocHom T M M =
    S.assocHom T M M ≫ S.tensorMap (𝟙 T) (S.braidHom M M) := by
  rw [swapLast, Category.assoc, Category.assoc, ← assocIso_inv, ← assocIso_hom, Iso.inv_hom_id,
    Category.comp_id]

variable {M}

theorem ap_swapLast {T : 𝒜} (t : (pts.obj T).Point) (x y : (pts.obj M).Point) :
    ap pts (S.swapLast T M) (S.tmul (S.tmul t x) y) =
      (pts.obj _).act (reassoc e * (sum e 1 (twist e) * reassocInv e))
        (S.tmul (S.tmul t y) x) := by
  simp only [swapLast, ap_comp, ap_assocHom, ap_act, ap_tensorMap, ap_id, ap_braidHom,
    S.isBilinear_tmul.act_right, ap_assocInv, (pts.obj _).act_mul]

variable (M)

theorem permutes_swapLast (n : ℕ) :
    S.Permutes (M := M) (Equiv.swap (Fin.last (n + 1)).castSucc (Fin.last (n + 2)))
      (S.swapLast (S.pow M (n + 1)) M) := by
  have h₀ (i : Fin (n + 1)) : Equiv.swap (Fin.last (n + 1)).castSucc (Fin.last (n + 2))
      i.castSucc.castSucc = i.castSucc.castSucc := by
    refine Equiv.swap_apply_of_ne_of_ne (fun h => ?_) (Fin.castSucc_lt_last _).ne
    exact (Fin.castSucc_lt_last i).ne (Fin.castSucc_injective _ h)
  refine ⟨reassoc e * (sum e 1 (twist e) * reassocInv e), fun a => ?_, fun x => ?_⟩
  · rw [Equiv.swap_inv]
    simp only [vec, h₀, Equiv.swap_apply_left, Equiv.swap_apply_right, LinearIsometry.coe_mul,
      Function.comp_apply, reassocInv_pair, sum_pair, twist_pair, reassoc_pair,
      LinearIsometry.coe_one, id]
  · simp only [tens, h₀, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact S.ap_swapLast _ _ _

theorem exists_permutes_swap : ∀ (n : ℕ) (i : Fin n),
    ∃ ψ, S.Permutes (M := M) (Equiv.swap i.castSucc i.succ) ψ
  | 1, 0 => ⟨_, S.permutes_swap_zero M⟩
  | n + 2, i => by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · exact ⟨_, S.permutes_swapLast M n⟩
    · obtain ⟨ψ, hψ⟩ := exists_permutes_swap (n + 1) i
      rw [← Fin.castSucc_succ, ← extend_swap]
      exact ⟨_, hψ.extend⟩

theorem exists_permutes (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) : ∃ ψ, S.Permutes (M := M) σ ψ := by
  have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) :=
    Equiv.Perm.mclosure_swap_castSucc_succ n ▸ Submonoid.mem_top σ
  induction hσ using Submonoid.closure_induction with
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h
    exact S.exists_permutes_swap M n i
  | one => exact ⟨_, .one⟩
  | mul _ _ _ _ h h' =>
    obtain ⟨φ, hφ⟩ := h
    obtain ⟨ψ, hψ⟩ := h'
    exact ⟨_, hφ.mul hψ⟩

/-- The action of the symmetric group on a power. -/
def powAct : ∀ n, Equiv.Perm (Fin n) → (S.pow M n ⟶ S.pow M n)
  | 0, _ => 𝟙 _
  | n + 1, σ => (S.exists_permutes M n σ).choose

theorem permutes_powAct (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    S.Permutes σ (S.powAct M (n + 1) σ) :=
  (S.exists_permutes M n σ).choose_spec

theorem powAct_one : ∀ n, S.powAct M n 1 = 𝟙 _
  | 0 => rfl
  | n + 1 => (S.permutes_powAct M n 1).unique .one

theorem powAct_mul : ∀ n (σ τ : Equiv.Perm (Fin n)),
    S.powAct M n (σ * τ) = S.powAct M n σ ≫ S.powAct M n τ
  | 0, _, _ => (Category.id_comp _).symm
  | n + 1, σ, τ =>
    (S.permutes_powAct M n (σ * τ)).unique ((S.permutes_powAct M n σ).mul (S.permutes_powAct M n τ))

theorem powAct_extend (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    S.powAct M (n + 2) (extend σ) = S.tensorMap (S.powAct M (n + 1) σ) (𝟙 M) :=
  (S.permutes_powAct M (n + 1) (extend σ)).unique (S.permutes_powAct M n σ).extend

variable {M}

theorem powMap_powAct (f : M ⟶ N) : ∀ n (σ : Equiv.Perm (Fin n)),
    S.powMap f n ≫ S.powAct N n σ = S.powAct M n σ ≫ S.powMap f n
  | 0, _ => rfl
  | n + 1, σ => S.pow_ext n fun x => by
    obtain ⟨p, hp, h⟩ := S.permutes_powAct M n σ
    obtain ⟨q, hq, h'⟩ := S.permutes_powAct N n σ
    obtain rfl : p = q := isometry_ext_vec e n fun a => (hp a).trans (hq a).symm
    rw [ap_comp, ap_comp, ap_powMap, h', h, ap_act, ap_powMap]

end SmashData

end ComplementaryLemmas.LinearSmash
