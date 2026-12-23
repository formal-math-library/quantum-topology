import Canon.AlgebraicGeometry.AbelianVariety.Biextension
import Canon.AlgebraicGeometry.AbelianVariety.Dual.Sanity
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.RingTheory.SimpleModule.InjectiveProjective

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite ZeroObject

universe w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {cover : MorphismProperty C} {B A G : C} [GrpObj B] [IsCommMonObj B] [GrpObj A]
  [IsCommMonObj A] [GrpObj G] [IsCommMonObj G]

namespace Biextension

omit [BraidedCategory C] [IsCommMonObj G] in
/-- `w₁ + w₂` depends only on the points. -/
theorem PartialLaw.add_congr {P Q W : C} [GrpObj Q] [RightActObj G W] {p : W ⟶ P} {q : W ⟶ Q}
    (L : PartialLaw G p q) {T : C} {w₁ w₂ w₁' w₂' : T ⟶ W} (h₁ : w₁ = w₁') (h₂ : w₂ = w₂')
    (h h') : L.add w₁ w₂ h = L.add w₁' w₂' h' := by
  subst h₁ h₂; rfl

/-- `v − u` depends only on the points. -/
theorem diff_congr (E : Biextension cover B A G) {T : C} {u u' v v' : T ⟶ E.W} (hu : u = u')
    (hv : v = v') (h h') : E.diff u v h = E.diff u' v' h' := by
  subst hu hv; rfl

/-- Torsor freeness: `w g = w` forces `g = 1`.
Catalogue: nt-def-biextension. -/
theorem eq_one_of_act_eq (E : Biextension cover B A G) {T : C} (w : T ⟶ E.W) (g : T ⟶ G)
    (h : lift w g ≫ RightActObj.act = w) : g = 1 :=
  (E.isTorsor.existsUnique w w rfl).unique h (RightActObj.act_one w)

/-- `diff` inverts the action: `(u g) − u = g`.
Catalogue: nt-con-pairing-b-n-a-n-g-induced-by-a-biextension-compatibly-with-m. -/
theorem diff_act (E : Biextension cover B A G) {T : C} (u : T ⟶ E.W) (g : T ⟶ G) (h) :
    E.diff u (lift u g ≫ RightActObj.act) h = g :=
  (E.isTorsor.existsUnique u _ h).unique (E.isTorsor.existsUnique u _ h).exists.choose_spec rfl

/-- `u − u = 0`.
Catalogue: nt-con-pairing-b-n-a-n-g-induced-by-a-biextension-compatibly-with-m. -/
theorem diff_self (E : Biextension cover B A G) {T : C} (u : T ⟶ E.W) (h) : E.diff u u h = 1 :=
  E.eq_one_of_act_eq u _ (E.isTorsor.existsUnique u u h).exists.choose_spec

/-- The zero sections agree at the origin: `e_B(0) = e_A(0)`, a consequence of (iii).
Catalogue: nt-def-biextension. -/
theorem zero_lawB_eq_zero_lawA (E : Biextension cover B A G) :
    η[B] ≫ E.lawB.zero = η[A] ≫ E.lawA.zero := by
  have oB : (1 : 𝟙_ C ⟶ B) = η[B] := by rw [Hom.one_def, toUnit_unit, Category.id_comp]
  have oA : (1 : 𝟙_ C ⟶ A) = η[A] := by rw [Hom.one_def, toUnit_unit, Category.id_comp]
  have hεB : (η[B] ≫ E.lawB.zero) ≫ E.π ≫ fst B A = η[B] := by
    rw [Category.assoc, E.lawB.zero_p, Category.comp_id]
  have hεA : (η[B] ≫ E.lawB.zero) ≫ E.π ≫ snd B A = η[A] := by
    rw [Category.assoc, E.lawB.zero_q, MonObj.comp_one, oA]
  have hε'A : (η[A] ≫ E.lawA.zero) ≫ E.π ≫ snd B A = η[A] := by
    rw [Category.assoc, E.lawA.zero_p, Category.comp_id]
  have hε'B : (η[A] ≫ E.lawA.zero) ≫ E.π ≫ fst B A = η[B] := by
    rw [Category.assoc, E.lawA.zero_q, MonObj.comp_one, oB]
  have zB : ∀ x : 𝟙_ C ⟶ E.W, x ≫ E.π ≫ fst B A = η[B] → ∀ h,
      E.lawB.add (η[B] ≫ E.lawB.zero) x h = x := fun x hx h => by
    have e : x ≫ (E.π ≫ fst B A) ≫ E.lawB.zero = η[B] ≫ E.lawB.zero := by
      rw [← Category.assoc, hx]
    exact (E.lawB.add_congr e.symm rfl h (by rw [e]; exact h)).trans (E.lawB.zero_add x _)
  have zA : ∀ x : 𝟙_ C ⟶ E.W, x ≫ E.π ≫ snd B A = η[A] → ∀ h,
      E.lawA.add (η[A] ≫ E.lawA.zero) x h = x := fun x hx h => by
    have e : x ≫ (E.π ≫ snd B A) ≫ E.lawA.zero = η[A] ≫ E.lawA.zero := by
      rw [← Category.assoc, hx]
    exact (E.lawA.add_congr e.symm rfl h (by rw [e]; exact h)).trans (E.lawA.zero_add x _)
  have h₁ := hε'B.trans hεB.symm
  have h₂ := hεB.trans hε'B.symm
  have h₄ := hε'A.trans hεA.symm
  have h₅ := hεA.trans hε'A.symm
  have h₃ : E.lawB.add _ _ h₁ ≫ E.π ≫ snd B A = E.lawB.add _ _ h₂ ≫ E.π ≫ snd B A := by
    rw [E.lawB.add_q, E.lawB.add_q, mul_comm]
  have h₆ : E.lawA.add _ _ h₄ ≫ E.π ≫ fst B A = E.lawA.add _ _ h₅ ≫ E.π ≫ fst B A := by
    rw [E.lawA.add_q, E.lawA.add_q, mul_comm]
  have key := E.add_add (η[A] ≫ E.lawA.zero) (η[B] ≫ E.lawB.zero) (η[B] ≫ E.lawB.zero)
    (η[A] ≫ E.lawA.zero) h₁ h₂ h₃ h₄ h₅ h₆
  have s₁ : E.lawB.add _ _ h₁ = η[A] ≫ E.lawA.zero :=
    (E.lawB.add_comm _ _ _).trans (zB _ hε'B _)
  have s₂ : E.lawB.add _ _ h₂ = η[A] ≫ E.lawA.zero := zB _ hε'B _
  have s₄ : E.lawA.add _ _ h₄ = η[B] ≫ E.lawB.zero := zA _ hεA _
  have s₅ : E.lawA.add _ _ h₅ = η[B] ≫ E.lawB.zero :=
    (E.lawA.add_comm _ _ _).trans (zA _ hεA _)
  have l := (E.lawA.add_congr s₁ s₂ h₃ rfl).trans (zA _ hε'A _)
  have r := (E.lawB.add_congr s₄ s₅ h₆ rfl).trans (zB _ hεB _)
  exact (l.symm.trans (key.trans r)).symm

/-- Degenerate case `n = 0`: `e_0 ≡ 1`.
Catalogue: nt-con-pairing-b-n-a-n-g-induced-by-a-biextension-compatibly-with-m. -/
theorem torsionPairing_zero (E : Biextension cover B A G) {T : C} (w : T ⟶ E.W) :
    E.torsionPairing 0 w (pow_zero _) (pow_zero _) = 1 := by
  have key : ∀ (u u' : T ⟶ E.W) (h₁ h₂), E.diff u u h₁ * (E.diff u' u' h₂)⁻¹ = 1 :=
    fun u u' h₁ h₂ => by rw [diff_self, diff_self, inv_one, _root_.mul_one]
  unfold torsionPairing
  exact key _ _ _ _

/-- Degenerate case `n = 1`: `e_1 ≡ 1` (`B_1 = A_1 = 0`), by `e_B(0) = e_A(0)`.
Catalogue: nt-con-pairing-b-n-a-n-g-induced-by-a-biextension-compatibly-with-m. -/
theorem torsionPairing_one (E : Biextension cover B A G) {T : C} (w : T ⟶ E.W) (hb ha) :
    E.torsionPairing 1 w hb ha = 1 := by
  have hb' : w ≫ E.π ≫ fst B A = 1 := by rwa [pow_one] at hb
  have ha' : w ≫ E.π ≫ snd B A = 1 := by rwa [pow_one] at ha
  have hu : w ≫ (E.π ≫ fst B A) ≫ E.lawB.zero = w ≫ (E.π ≫ snd B A) ≫ E.lawA.zero := by
    rw [← Category.assoc, hb', ← Category.assoc w, ha', Hom.one_def, Hom.one_def,
      Category.assoc, Category.assoc, E.zero_lawB_eq_zero_lawA]
  have nB : (E.lawB.nsmul w 1).1 = w := by
    simp only [PartialLaw.nsmul]; exact E.lawB.zero_add w _
  have nA : (E.lawA.nsmul w 1).1 = w := by
    simp only [PartialLaw.nsmul]; exact E.lawA.zero_add w _
  have key : ∀ (u₁ u₂ v₁ v₂ : T ⟶ E.W) (h₁ h₂), u₁ = u₂ → v₁ = v₂ →
      E.diff u₁ v₁ h₁ * (E.diff u₂ v₂ h₂)⁻¹ = 1 := by
    rintro u₁ u₂ v₁ v₂ h₁ h₂ rfl rfl; exact mul_inv_cancel _
  unfold torsionPairing
  exact key _ _ _ _ _ _ hu (nB.trans nA.symm)

/-- Degenerate case `G = 1`: a biextension by the trivial group is a subobject of `B × A`, `π`
being injective on `T`-points (two points over one point differ by the only `T`-point of `1`).
Catalogue: nt-def-biextension. -/
theorem mono_π_of_tensorUnit (E : Biextension cover B A (𝟙_ C)) : Mono E.π :=
  ⟨fun u v h => by
    obtain ⟨g, hg, -⟩ := E.isTorsor.existsUnique u v h
    rw [← hg, toUnit_unique g 1, RightActObj.act_one]⟩

/-- `v − u` is the unique `g` with `u g = v`: it exists and no other `g` translates `u` to `v`.
Catalogue: nt-con-pairing-b-n-a-n-g-induced-by-a-biextension-compatibly-with-m. -/
theorem diff_eq_iff (E : Biextension cover B A G) {T : C} (u v : T ⟶ E.W) (h) (g : T ⟶ G) :
    E.diff u v h = g ↔ lift u g ≫ RightActObj.act = v :=
  ⟨fun hg => hg ▸ (E.isTorsor.existsUnique u v h).exists.choose_spec,
    fun hg => (E.isTorsor.existsUnique u v h).unique
      (E.isTorsor.existsUnique u v h).exists.choose_spec hg⟩

/-- `v − u = g` as soon as `v = u g`.
Catalogue: nt-con-pairing-b-n-a-n-g-induced-by-a-biextension-compatibly-with-m. -/
theorem diff_eq_of_eq (E : Biextension cover B A G) {T : C} (u v : T ⟶ E.W) (g : T ⟶ G) (h)
    (hv : v = lift u g ≫ RightActObj.act) : E.diff u v h = g :=
  (E.diff_eq_iff u v h g).2 hv.symm

/-- `(v g) − u = (v − u) g`.
Catalogue: nt-con-pairing-b-n-a-n-g-induced-by-a-biextension-compatibly-with-m. -/
theorem diff_act_right (E : Biextension cover B A G) {T : C} (u v : T ⟶ E.W) (g : T ⟶ G)
    (h h') : E.diff u (lift v g ≫ RightActObj.act) h' = E.diff u v h * g :=
  E.diff_eq_of_eq _ _ _ _ (by rw [RightActObj.act_mul, (E.diff_eq_iff u v h _).1 rfl])

/-- `v' − u' = (v − u) k` when `u' = u` and `v' = v k`. -/
theorem diff_eq_diff_mul (E : Biextension cover B A G) {T : C} (u u' v v' : T ⟶ E.W)
    (k : T ⟶ G) (hu : u' = u) (hv : v' = lift v k ≫ RightActObj.act) (h h') :
    E.diff u' v' h' = E.diff u v h * k := by
  subst hu hv; exact E.diff_act_right _ v k h h'

omit [BraidedCategory C] [IsCommMonObj G] in
/-- `n (w g) = (n w) gⁿ` for a partial law whose base map is `G`-invariant.
Catalogue: nt-con-pairing-b-n-a-n-g-induced-by-a-biextension-compatibly-with-m. -/
theorem PartialLaw.nsmul_act {P Q W : C} [GrpObj Q] [RightActObj G W] {p : W ⟶ P} {q : W ⟶ Q}
    (L : PartialLaw G p q)
    (hp : ∀ {T : C} (w : T ⟶ W) (g : T ⟶ G), (lift w g ≫ RightActObj.act) ≫ p = w ≫ p)
    {T : C} (w : T ⟶ W) (g : T ⟶ G) (n : ℕ) :
    (L.nsmul (lift w g ≫ RightActObj.act) n).1 =
      lift (L.nsmul w n).1 (g ^ n) ≫ RightActObj.act := by
  induction n with
  | zero =>
    change (lift w g ≫ RightActObj.act) ≫ p ≫ L.zero = lift (w ≫ p ≫ L.zero) (g ^ 0) ≫ _
    rw [pow_zero, RightActObj.act_one, ← Category.assoc, hp, Category.assoc]
  | succ n ih =>
    change L.add _ _ _ = lift (L.add _ _ _) _ ≫ _
    rw [pow_succ]
    exact (L.add_congr ih rfl _ (by rw [hp, hp, (L.nsmul w n).2.1])).trans
      (L.act_add _ _ _ _ _ _)

/-- Milne's definition of `e_n`: if `n w = e_B(b) g_B` for `+_B` and `n w = e_A(a) g_A` for `+_A`,
then `e_n(b, a) = g_B g_A⁻¹`.
Catalogue: nt-con-pairing-b-n-a-n-g-induced-by-a-biextension-compatibly-with-m. -/
theorem torsionPairing_eq (E : Biextension cover B A G) (n : ℕ) {T : C} (w : T ⟶ E.W) (hb ha)
    (gB gA : T ⟶ G)
    (hB : (E.lawB.nsmul w n).1 = lift (w ≫ (E.π ≫ fst B A) ≫ E.lawB.zero) gB ≫ RightActObj.act)
    (hA : (E.lawA.nsmul w n).1 = lift (w ≫ (E.π ≫ snd B A) ≫ E.lawA.zero) gA ≫ RightActObj.act) :
    E.torsionPairing n w hb ha = gB * gA⁻¹ := by
  unfold torsionPairing
  rw [E.diff_eq_of_eq _ _ _ _ hB, E.diff_eq_of_eq _ _ _ _ hA]

/-- Independence of the lift: `e_n` at `w g` equals `e_n` at `w` (both `n`-fold sums pick up `gⁿ`).
Catalogue: nt-con-pairing-b-n-a-n-g-induced-by-a-biextension-compatibly-with-m. -/
theorem torsionPairing_act (E : Biextension cover B A G) (n : ℕ) {T : C} (w : T ⟶ E.W)
    (g : T ⟶ G) (hb ha hb' ha') :
    E.torsionPairing n (lift w g ≫ RightActObj.act) hb' ha' = E.torsionPairing n w hb ha := by
  have hπ : ∀ {T' : C} (x : T' ⟶ E.W) (k : T' ⟶ G),
      (lift x k ≫ RightActObj.act) ≫ E.π = x ≫ E.π := fun x k => by
    rw [Category.assoc, E.isTorsor.act_comp, lift_fst_assoc]
  have nB := E.lawB.nsmul_act (fun x k => by rw [← Category.assoc, hπ, Category.assoc]) w g n
  have nA := E.lawA.nsmul_act (fun x k => by rw [← Category.assoc, hπ, Category.assoc]) w g n
  have eB : (lift w g ≫ RightActObj.act) ≫ (E.π ≫ fst B A) ≫ E.lawB.zero =
      w ≫ (E.π ≫ fst B A) ≫ E.lawB.zero := by
    rw [← Category.assoc, ← Category.assoc, hπ]; simp only [Category.assoc]
  have eA : (lift w g ≫ RightActObj.act) ≫ (E.π ≫ snd B A) ≫ E.lawA.zero =
      w ≫ (E.π ≫ snd B A) ≫ E.lawA.zero := by
    rw [← Category.assoc, ← Category.assoc, hπ]; simp only [Category.assoc]
  have pB : (w ≫ (E.π ≫ fst B A) ≫ E.lawB.zero) ≫ E.π = (E.lawB.nsmul w n).1 ≫ E.π :=
    hom_ext _ _
      (by simp only [Category.assoc, E.lawB.zero_p, Category.comp_id, (E.lawB.nsmul w n).2.1])
      (by simp only [Category.assoc, E.lawB.zero_q, MonObj.comp_one, (E.lawB.nsmul w n).2.2, ha])
  have pA : (w ≫ (E.π ≫ snd B A) ≫ E.lawA.zero) ≫ E.π = (E.lawA.nsmul w n).1 ≫ E.π :=
    hom_ext _ _
      (by simp only [Category.assoc, E.lawA.zero_q, MonObj.comp_one, (E.lawA.nsmul w n).2.2, hb])
      (by simp only [Category.assoc, E.lawA.zero_p, Category.comp_id, (E.lawA.nsmul w n).2.1])
  unfold torsionPairing
  rw [E.diff_eq_diff_mul _ _ _ _ (g ^ n) eB nB pB, E.diff_eq_diff_mul _ _ _ _ (g ^ n) eA nA pA,
    mul_inv_rev, _root_.mul_assoc, mul_inv_cancel_left]

/-- `e_n(b, a)` does not depend on the point `w` of `W` over `(b, a)` at which it is computed.
Catalogue: nt-con-pairing-b-n-a-n-g-induced-by-a-biextension-compatibly-with-m. -/
theorem torsionPairing_eq_of_comp_π_eq (E : Biextension cover B A G) (n : ℕ) {T : C}
    (w w' : T ⟶ E.W) (h : w ≫ E.π = w' ≫ E.π) (hb ha hb' ha') :
    E.torsionPairing n w' hb' ha' = E.torsionPairing n w hb ha := by
  obtain ⟨g, rfl, -⟩ := E.isTorsor.existsUnique w w' h
  exact E.torsionPairing_act n w g hb ha hb' ha'

section Trivial

variable (B A G)

/-- The action `((b, a), g) h = ((b, a), g h)` of `G` on `(B × A) × G`. -/
@[instance_reducible]
def trivialAct : RightActObj G ((B ⊗ A) ⊗ G) where
  act := lift (fst _ G ≫ fst _ _) ((fst _ G ≫ snd _ _) * snd _ G)
  act_one x := by
    ext <;> simp [comp_lift, comp_mul]
  act_mul x g h := by
    ext <;> simp [comp_lift, comp_mul, _root_.mul_assoc]

attribute [local instance] trivialAct

omit [BraidedCategory C] [GrpObj B] [IsCommMonObj B] [GrpObj A] [IsCommMonObj A]
  [IsCommMonObj G] in
variable {B A G} in
/-- `((b, a), g) h = ((b, a), g h)` on `T`-points. -/
theorem lift_trivialAct {T : C} (x : T ⟶ (B ⊗ A) ⊗ G) (g : T ⟶ G) :
    lift x g ≫ RightActObj.act = lift (x ≫ fst _ _) ((x ≫ snd _ _) * g) := by
  change lift x g ≫ lift (fst _ G ≫ fst _ _) ((fst _ G ≫ snd _ _) * snd _ G) = _
  simp [comp_lift, comp_mul]

omit [BraidedCategory C] [GrpObj B] [IsCommMonObj B] [GrpObj A] [IsCommMonObj A] [GrpObj G]
  [IsCommMonObj G] in
/-- The fibre of `(B × A) × G ⟶ B` over a point `s` of `B` is `A × G`, through
`(a, g) ↦ ((s, a), g)`. -/
theorem isPullback_trivialFibre (s : 𝟙_ C ⟶ B) :
    IsPullback (lift (lift (toUnit _ ≫ s) (fst A G)) (snd A G)) (toUnit (A ⊗ G))
      (fst (B ⊗ A) G ≫ fst B A) s :=
  IsPullback.of_isLimit' ⟨by simp⟩ (PullbackCone.IsLimit.mk _
    (fun c => lift (c.fst ≫ fst _ _ ≫ snd _ _) (c.fst ≫ snd _ _))
    (fun c => by
      ext
      · simp only [Category.assoc, lift_fst]
        rw [← Category.assoc _ (toUnit _) s, toUnit_unique (_ ≫ toUnit _) c.snd]
        exact c.condition.symm
      · simp
      · simp)
    (fun c => toUnit_unique _ _)
    (fun c m h₁ _ => by ext <;> simp [← h₁]))

omit [GrpObj B] [IsCommMonObj B] [GrpObj A] [IsCommMonObj A] in
/-- `(B × A) × G ⟶ B × A` is a `G_{B×A}`-torsor as soon as it is a covering. -/
theorem isTorsorOver_trivial (cover : MorphismProperty C) (hcov : cover (fst (B ⊗ A) G)) :
    IsTorsorOver cover G (fst (B ⊗ A) G) where
  act_comp := by
    change lift (fst _ G ≫ fst _ _) ((fst _ G ≫ snd _ _) * snd _ G) ≫ fst _ _ = _
    simp
  existsUnique {T} u v h := by
    refine ⟨(u ≫ snd _ _)⁻¹ * (v ≫ snd _ _), ?_, fun g hg => ?_⟩
    · beta_reduce
      rw [lift_trivialAct]
      refine hom_ext _ _ ?_ ?_
      · rw [lift_fst, h]
      · rw [lift_snd, mul_inv_cancel_left]
    · beta_reduce at hg
      rw [lift_trivialAct] at hg
      have := congrArg (· ≫ snd _ _) hg
      simp only [lift_snd] at this
      exact eq_inv_mul_of_mul_eq this
  isCover := hcov

/-- `((b, a), g) +_B ((b, a'), g') = ((b, a a'), g g')`, zero `b ↦ ((b, 1), 1)`. -/
def trivialLawB :
    PartialLaw G (fst (B ⊗ A) G ≫ fst B A) (fst (B ⊗ A) G ≫ snd B A) where
  add w w' _ := lift (lift (w ≫ fst _ _ ≫ fst _ _) ((w ≫ fst _ _ ≫ snd _ _) *
    (w' ≫ fst _ _ ≫ snd _ _))) ((w ≫ snd _ _) * (w' ≫ snd _ _))
  comp_add f w w' h h' := by ext <;> simp [comp_lift, comp_mul]
  zero := lift (lift (𝟙 B) 1) 1
  zero_p := by simp
  zero_q := by simp
  add_p w w' h := by simp
  add_q w w' h := by simp
  add_comm w w' h := by
    ext
    · simpa using h
    · simp [mul_comm]
    · simp [mul_comm]
  add_assoc w w' w'' h₁ h₂ h₃ h₄ := by ext <;> simp [_root_.mul_assoc]
  zero_add w h := by ext <;> simp [comp_lift, comp_one]
  exists_add_eq_zero w := by
    refine ⟨lift (lift (w ≫ fst _ _ ≫ fst _ _) (w ≫ fst _ _ ≫ snd _ _)⁻¹) (w ≫ snd _ _)⁻¹,
      by simp, ?_⟩
    ext <;> simp [comp_lift, comp_one]
  act_add w w' g g' h h' := by
    simp only [lift_trivialAct]
    ext <;> simp [_root_.mul_mul_mul_comm]

/-- `((b, a), g) +_A ((b', a), g') = ((b b', a), g g')`, zero `a ↦ ((1, a), 1)`. -/
def trivialLawA :
    PartialLaw G (fst (B ⊗ A) G ≫ snd B A) (fst (B ⊗ A) G ≫ fst B A) where
  add w w' _ := lift (lift ((w ≫ fst _ _ ≫ fst _ _) * (w' ≫ fst _ _ ≫ fst _ _))
    (w ≫ fst _ _ ≫ snd _ _)) ((w ≫ snd _ _) * (w' ≫ snd _ _))
  comp_add f w w' h h' := by ext <;> simp [comp_lift, comp_mul]
  zero := lift (lift 1 (𝟙 A)) 1
  zero_p := by simp
  zero_q := by simp
  add_p w w' h := by simp
  add_q w w' h := by simp
  add_comm w w' h := by
    ext
    · simp [mul_comm]
    · simpa using h
    · simp [mul_comm]
  add_assoc w w' w'' h₁ h₂ h₃ h₄ := by ext <;> simp [_root_.mul_assoc]
  zero_add w h := by ext <;> simp [comp_lift, comp_one]
  exists_add_eq_zero w := by
    refine ⟨lift (lift (w ≫ fst _ _ ≫ fst _ _)⁻¹ (w ≫ fst _ _ ≫ snd _ _)) (w ≫ snd _ _)⁻¹,
      by simp, ?_⟩
    ext <;> simp [comp_lift, comp_one]
  act_add w w' g g' h h' := by
    simp only [lift_trivialAct]
    ext <;> simp [_root_.mul_mul_mul_comm]

omit [GrpObj B] [IsCommMonObj B] in
/-- The fibre embedding `(a, g) ↦ ((s, a), g)` is additive for `+_B`. -/
theorem trivialFibre_mul (s : 𝟙_ C ⟶ B) {T : C} (x y : T ⟶ A ⊗ G) (h) :
    (x * y) ≫ lift (lift (toUnit _ ≫ s) (fst A G)) (snd A G) =
      (trivialLawB B A G).add (x ≫ lift (lift (toUnit _ ≫ s) (fst A G)) (snd A G))
        (y ≫ lift (lift (toUnit _ ≫ s) (fst A G)) (snd A G)) h := by
  refine hom_ext _ _ (hom_ext _ _ ?_ ?_) ?_
  · simp [trivialLawB]
  · simp [trivialLawB, MonObj.mul_comp]
  · simp [trivialLawB, MonObj.mul_comp]

/-- The trivial biextension `(B × A) × G` of `(B, A)` by `G` (SGA 7 VII 2.5), for any covering
class containing the projection `(B × A) × G ⟶ B × A`. -/
def trivial (cover : MorphismProperty C) (hcov : cover (fst (B ⊗ A) G)) :
    Biextension cover B A G where
  W := (B ⊗ A) ⊗ G
  π := fst _ _
  isTorsor := isTorsorOver_trivial B A G cover hcov
  lawB := trivialLawB B A G
  lawA := trivialLawA B A G
  add_add w₁₁ w₁₂ w₂₁ w₂₂ h₁ h₂ h₃ h₄ h₅ h₆ := by
    simp only [trivialLawA, trivialLawB]
    ext <;> simp [_root_.mul_mul_mul_comm]

end Trivial

/-- Degenerate case: the trivial biextension `(B × A) × G` is a biextension whenever `cover`
contains the projection `(B × A) × G ⟶ B × A`.
Catalogue: nt-def-biextension. -/
theorem nonempty_of_cover_fst (hcov : cover (fst (B ⊗ A) G)) :
    Nonempty (Biextension cover B A G) :=
  ⟨trivial B A G cover hcov⟩

end Biextension

variable (cover B A G) in
/-- Isomorphic biextensions (over `B × A`, equivariant, additive for both laws) have one class.
Catalogue: nt-not-notation-biext-x-b-a-g-biext-x-fl-b-a-g-biext-x-sm-b-a-g. -/
theorem Biext.mk_eq_mk (E F : Biextension cover B A G) (e : E.W ≅ F.W) (hπ : e.hom ≫ F.π = E.π)
    (hact : ∀ {T : C} (w : T ⟶ E.W) (g : T ⟶ G),
      (lift w g ≫ RightActObj.act) ≫ e.hom = lift (w ≫ e.hom) g ≫ RightActObj.act)
    (hB : ∀ {T : C} (w w' : T ⟶ E.W) (h h'),
      E.lawB.add w w' h ≫ e.hom = F.lawB.add (w ≫ e.hom) (w' ≫ e.hom) h')
    (hA : ∀ {T : C} (w w' : T ⟶ E.W) (h h'),
      E.lawA.add w w' h ≫ e.hom = F.lawA.add (w ≫ e.hom) (w' ≫ e.hom) h') :
    (Quot.mk _ E : Biext cover B A G) = Quot.mk _ F :=
  Quot.sound ⟨e, hπ, hact, hB, hA⟩

variable (B A G) in
/-- `Biext(B, A; G)` is nonempty when the epimorphisms are the covers: the projection
`(B × A) × G ⟶ B × A` is split by `η_G`, so the trivial biextension has a class.
Catalogue: nt-not-notation-biext-x-b-a-g-biext-x-fl-b-a-g-biext-x-sm-b-a-g. -/
theorem Biext.nonempty_epimorphisms : Nonempty (Biext (MorphismProperty.epimorphisms C) B A G) :=
  have : IsSplitEpi (fst (B ⊗ A) G) := IsSplitEpi.mk' ⟨lift (𝟙 _) (toUnit _ ≫ η[G]), lift_fst _ _⟩
  ⟨Quot.mk _ (Biextension.trivial B A G _ (MorphismProperty.epimorphisms.infer_property _))⟩

variable (B A) in
/-- The isomorphism relation at work: in a balanced `C` with the epimorphisms as covers, every
biextension by the trivial group is `B × A` itself (`π` is mono and epi), so any two are isomorphic
and `Biext(B, A; 1)` has at most one element.
Catalogue: nt-not-notation-biext-x-b-a-g-biext-x-fl-b-a-g-biext-x-sm-b-a-g. -/
theorem Biext.subsingleton_tensorUnit [Balanced C] :
    Subsingleton (Biext (MorphismProperty.epimorphisms C) B A (𝟙_ C)) := by
  have hiso : ∀ E : Biextension (MorphismProperty.epimorphisms C) B A (𝟙_ C), IsIso E.π :=
    fun E => by
      have := E.mono_π_of_tensorUnit
      have : Epi E.π := E.isTorsor.isCover
      exact isIso_of_mono_of_epi _
  refine ⟨fun x y => ?_⟩
  induction x using Quot.ind with | mk E => ?_
  induction y using Quot.ind with | mk F => ?_
  apply Quot.sound
  have := hiso E; have := hiso F; have := F.mono_π_of_tensorUnit
  obtain ⟨e, he⟩ : ∃ e : E.W ≅ F.W, e.hom ≫ F.π = E.π :=
    ⟨asIso E.π ≪≫ (asIso F.π).symm, by simp⟩
  refine ⟨e, he, fun w g => ?_, fun w w' h h' => ?_, fun w w' h h' => ?_⟩
  · rw [← cancel_mono F.π]
    simp only [Category.assoc, he, E.isTorsor.act_comp, F.isTorsor.act_comp, lift_fst_assoc]
  · rw [← cancel_mono F.π, Category.assoc, he]
    ext
    · rw [Category.assoc, E.lawB.add_p, Category.assoc, F.lawB.add_p, Category.assoc,
        reassoc_of% he]
    · rw [Category.assoc, E.lawB.add_q, Category.assoc, F.lawB.add_q, Category.assoc,
        reassoc_of% he, Category.assoc, reassoc_of% he]
  · rw [← cancel_mono F.π, Category.assoc, he]
    ext
    · rw [Category.assoc, E.lawA.add_q, Category.assoc, F.lawA.add_q, Category.assoc,
        reassoc_of% he, Category.assoc, reassoc_of% he]
    · rw [Category.assoc, E.lawA.add_p, Category.assoc, F.lawA.add_p, Category.assoc,
        reassoc_of% he]

end CategoryTheory

namespace CategoryTheory.Sheaf

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory
attribute [local instance] BraidedCategory.ofCartesianMonoidalCategory

/-- `Biext_{X_fl}(B, A; G)` elaborates with ordinary instance arguments on sheaves of sets on the
big fppf site of `X` (cartesian monoidal structure at high priority, cartesian braiding), and is
nonempty: it contains the class of the trivial biextension.
Catalogue: nt-not-notation-biext-x-b-a-g-biext-x-fl-b-a-g-biext-x-sm-b-a-g. -/
theorem nonempty_biext_fppf (X : AlgebraicGeometry.Scheme.{u})
    (B A G : Sheaf (AlgebraicGeometry.Scheme.fppfTopology.over X) (Type u)) [GrpObj B]
    [IsCommMonObj B] [GrpObj A] [IsCommMonObj A] [GrpObj G] [IsCommMonObj G] :
    Nonempty (Biext (MorphismProperty.epimorphisms _) B A G) :=
  Biext.nonempty_epimorphisms B A G

end CategoryTheory.Sheaf

namespace CategoryTheory.Biextension.Carry

/-- `ℤ/2`, written multiplicatively, a commutative group object of `Type`. -/
abbrev M2 : Type := Multiplicative (ZMod 2)

/-- The monoid object structure of `ℤ/2` in `Type`. -/
@[instance_reducible]
def monObjM2 : MonObj M2 where
  one := TypeCat.ofHom fun _ => 1
  mul := TypeCat.ofHom fun p : M2 × M2 => p.1 * p.2
  one_mul := ConcreteCategory.hom_ext _ _ fun ⟨_, x⟩ => one_mul x
  mul_one := ConcreteCategory.hom_ext _ _ fun ⟨x, _⟩ => mul_one x
  mul_assoc := ConcreteCategory.hom_ext _ _ fun ⟨⟨x, y⟩, z⟩ => mul_assoc x y z

attribute [local instance] monObjM2

/-- The group object structure of `ℤ/2` in `Type`. -/
@[instance_reducible]
def grpObjM2 : GrpObj M2 where
  inv := TypeCat.ofHom fun x : M2 => x⁻¹
  left_inv := ConcreteCategory.hom_ext _ _ fun x => inv_mul_cancel x
  right_inv := ConcreteCategory.hom_ext _ _ fun x => mul_inv_cancel x

attribute [local instance] grpObjM2

/-- `ℤ/2` is commutative. -/
instance isCommMonObjM2 : IsCommMonObj M2 where
  mul_comm := ConcreteCategory.hom_ext _ _ fun ⟨x, y⟩ => mul_comm y x

/-- The carry cocycle of `ℤ/2`, scaled by `b`: `b · c(a, a')`, `c(a, a') = a a'` the carry of
`a + a'` in `{0, 1}`. -/
def tw (b a a' : M2) : M2 := Multiplicative.ofAdd (b.toAdd * a.toAdd * a'.toAdd)

attribute [local instance] Biextension.trivialAct

/-- `+_B` of the carry biextension: `((b, a), g) + ((b, a'), g') = ((b, a + a'), g + g' + b a a')`,
zero `b ↦ ((b, 0), 0)`.
Catalogue: nt-def-biextension. -/
def carryLawB :
    PartialLaw M2 (fst (M2 ⊗ M2) M2 ≫ fst M2 M2) (fst (M2 ⊗ M2) M2 ≫ snd M2 M2) where
  add w w' _ := TypeCat.ofHom fun t => (((w t).1.1, (w t).1.2 * (w' t).1.2),
    (w t).2 * (w' t).2 * tw (w t).1.1 (w t).1.2 (w' t).1.2)
  comp_add f w w' h h' := rfl
  zero := TypeCat.ofHom fun b => ((b, 1), 1)
  zero_p := rfl
  zero_q := rfl
  add_p w w' h := rfl
  add_q w w' h := rfl
  add_comm w w' h := ConcreteCategory.hom_ext _ _ fun t => by
    have hb : (w t).1.1 = (w' t).1.1 := by
      have := ConcreteCategory.congr_hom h t; exact this
    simp only [TypeCat.ofHom_apply, tw, hb]
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> dsimp only <;> first
      | rfl
      | (apply Multiplicative.toAdd.injective
         simp only [toAdd_mul, toAdd_ofAdd, toAdd_one, toAdd_inv]
         ring)
  add_assoc w w' w'' h₁ h₂ h₃ h₄ := ConcreteCategory.hom_ext _ _ fun t => by
    have hb : (w t).1.1 = (w' t).1.1 := by
      have := ConcreteCategory.congr_hom h₁ t; exact this
    simp only [TypeCat.ofHom_apply, tw, ← hb]
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> dsimp only <;> first
      | rfl
      | (apply Multiplicative.toAdd.injective
         simp only [toAdd_mul, toAdd_ofAdd, toAdd_one, toAdd_inv]
         ring)
  zero_add w h := ConcreteCategory.hom_ext _ _ fun t => by
    change ((((w t).1.1, 1 * (w t).1.2), 1 * (w t).2 * tw (w t).1.1 1 (w t).1.2)) = w t
    simp only [tw]
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> dsimp only <;> first
      | rfl
      | (apply Multiplicative.toAdd.injective
         simp only [toAdd_mul, toAdd_ofAdd, toAdd_one, toAdd_inv]
         ring)
  exists_add_eq_zero w := ⟨TypeCat.ofHom fun t => (((w t).1.1, (w t).1.2⁻¹),
      ((w t).2 * tw (w t).1.1 (w t).1.2 (w t).1.2⁻¹)⁻¹), rfl,
    ConcreteCategory.hom_ext _ _ fun t => by
      change ((((w t).1.1, (w t).1.2 * (w t).1.2⁻¹),
        (w t).2 * ((w t).2 * tw (w t).1.1 (w t).1.2 (w t).1.2⁻¹)⁻¹ *
          tw (w t).1.1 (w t).1.2 (w t).1.2⁻¹)) = (((w t).1.1, 1), 1)
      simp only [tw]
      refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> dsimp only <;> first
        | rfl
        | (apply Multiplicative.toAdd.injective
           simp only [toAdd_mul, toAdd_ofAdd, toAdd_one, toAdd_inv]
           ring)⟩
  act_add w w' g g' h h' := ConcreteCategory.hom_ext _ _ fun t => by
    simp only [Biextension.lift_trivialAct]
    change ((((w t).1.1, (w t).1.2 * (w' t).1.2),
      (w t).2 * g t * ((w' t).2 * g' t) * tw (w t).1.1 (w t).1.2 (w' t).1.2)) =
      (((w t).1.1, (w t).1.2 * (w' t).1.2),
        (w t).2 * (w' t).2 * tw (w t).1.1 (w t).1.2 (w' t).1.2 * (g t * g' t))
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> dsimp only <;> first
      | rfl
      | (apply Multiplicative.toAdd.injective
         simp only [toAdd_mul, toAdd_ofAdd, toAdd_one, toAdd_inv]
         ring)

/-- The carry-cocycle biextension of `(ℤ/2, ℤ/2)` by `ℤ/2` in `Type` (epimorphisms as covers): the
trivial torsor `(B × A) × G`, `+_B` twisted by `b · c(a, a')`, `+_A` untwisted. Its `e_2` is not
trivial (`torsionPairing_carry_two`).
Catalogue: nt-def-biextension. -/
def carry : Biextension (MorphismProperty.epimorphisms Type) M2 M2 M2 where
  W := (M2 ⊗ M2) ⊗ M2
  π := fst _ _
  isTorsor := Biextension.isTorsorOver_trivial M2 M2 M2 _ (by
    have : IsSplitEpi (fst (M2 ⊗ M2) M2) :=
      IsSplitEpi.mk' ⟨lift (𝟙 _) (toUnit _ ≫ η[M2]), lift_fst _ _⟩
    exact MorphismProperty.epimorphisms.infer_property _)
  lawB := carryLawB
  lawA := Biextension.trivialLawA M2 M2 M2
  add_add w₁₁ w₁₂ w₂₁ w₂₂ h₁ h₂ h₃ h₄ h₅ h₆ := ConcreteCategory.hom_ext _ _ fun t => by
    have e₁ : (w₁₁ t).1.1 = (w₁₂ t).1.1 := by
      have := ConcreteCategory.congr_hom h₁ t; exact this
    have e₂ : (w₂₁ t).1.1 = (w₂₂ t).1.1 := by
      have := ConcreteCategory.congr_hom h₂ t; exact this
    have e₄ : (w₁₁ t).1.2 = (w₂₁ t).1.2 := by
      have := ConcreteCategory.congr_hom h₄ t; exact this
    have e₅ : (w₁₂ t).1.2 = (w₂₂ t).1.2 := by
      have := ConcreteCategory.congr_hom h₅ t; exact this
    change ((((w₁₁ t).1.1 * (w₂₁ t).1.1, (w₁₁ t).1.2 * (w₁₂ t).1.2),
      (w₁₁ t).2 * (w₁₂ t).2 * tw (w₁₁ t).1.1 (w₁₁ t).1.2 (w₁₂ t).1.2 *
        ((w₂₁ t).2 * (w₂₂ t).2 * tw (w₂₁ t).1.1 (w₂₁ t).1.2 (w₂₂ t).1.2))) =
      ((((w₁₁ t).1.1 * (w₂₁ t).1.1, (w₁₁ t).1.2 * (w₁₂ t).1.2),
        (w₁₁ t).2 * (w₂₁ t).2 * ((w₁₂ t).2 * (w₂₂ t).2) *
          tw ((w₁₁ t).1.1 * (w₂₁ t).1.1) (w₁₁ t).1.2 (w₁₂ t).1.2))
    simp only [tw, ← e₄, ← e₅]
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> dsimp only <;> first
      | rfl
      | (apply Multiplicative.toAdd.injective
         simp only [toAdd_mul, toAdd_ofAdd, toAdd_one, toAdd_inv]
         ring)

/-- The point `((1, 1), 0)` of `W` over `(1, 1) ∈ (ℤ/2)_2 × (ℤ/2)_2`. -/
def pt : 𝟙_ Type ⟶ carry.W :=
  TypeCat.ofHom fun _ => ((Multiplicative.ofAdd 1, Multiplicative.ofAdd 1), 1)

/-- `b = 1` is `2`-torsion. -/
theorem pt_b : (pt ≫ carry.π ≫ fst M2 M2) ^ 2 = 1 := by
  rw [sq]; exact ConcreteCategory.hom_ext _ _ fun _ => by
    change Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1; decide

/-- `a = 1` is `2`-torsion. -/
theorem pt_a : (pt ≫ carry.π ≫ snd M2 M2) ^ 2 = 1 := by
  rw [sq]; exact ConcreteCategory.hom_ext _ _ fun _ => by
    change Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1; decide

/-- `2 w = e_A(1)` for `+_A` at `w = ((1, 1), 0)`: the untwisted law gives `((1 + 1, 1), 0)`.
Catalogue: nt-con-pairing-b-n-a-n-g-induced-by-a-biextension-compatibly-with-m. -/
theorem nsmulA_pt : (carry.lawA.nsmul pt 2).1 =
    lift (pt ≫ (carry.π ≫ snd M2 M2) ≫ carry.lawA.zero) (1 : 𝟙_ Type ⟶ M2) ≫
      RightActObj.act := by
  refine ConcreteCategory.hom_ext _ _ fun t => ?_
  cases t
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · change Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1
    decide
  · rfl
  · rfl

/-- `2 w = e_B(1) · 1` for `+_B` at `w = ((1, 1), 0)`: the carry of `1 + 1` contributes
`b · 1 · 1 = 1`, so `2 w = ((1, 0), 1)`, not the zero `((1, 0), 0)`.
Catalogue: nt-con-pairing-b-n-a-n-g-induced-by-a-biextension-compatibly-with-m. -/
theorem nsmulB_pt : (carry.lawB.nsmul pt 2).1 =
    lift (pt ≫ (carry.π ≫ fst M2 M2) ≫ carry.lawB.zero)
      (TypeCat.ofHom fun _ => (Multiplicative.ofAdd 1 : M2)) ≫ RightActObj.act := by
  refine ConcreteCategory.hom_ext _ _ fun t => ?_
  cases t
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · change Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1
    decide
  · rfl

/-- A non-degenerate value: `e_2(1, 1) = 1 ∈ ℤ/2` (the generator) for the carry biextension.
Catalogue: nt-con-pairing-b-n-a-n-g-induced-by-a-biextension-compatibly-with-m. -/
theorem torsionPairing_carry_two :
    carry.torsionPairing 2 pt pt_b pt_a = TypeCat.ofHom fun _ => Multiplicative.ofAdd 1 := by
  rw [carry.torsionPairing_eq 2 pt pt_b pt_a (TypeCat.ofHom fun _ => Multiplicative.ofAdd 1) 1
    nsmulB_pt nsmulA_pt, inv_one, _root_.mul_one]

/-- `e_2` of the carry biextension is not the trivial pairing.
Catalogue: nt-con-pairing-b-n-a-n-g-induced-by-a-biextension-compatibly-with-m. -/
theorem torsionPairing_carry_two_ne_one : carry.torsionPairing 2 pt pt_b pt_a ≠ 1 := by
  rw [torsionPairing_carry_two]
  intro h
  exact absurd (ConcreteCategory.congr_hom h PUnit.unit) (by decide)

/-- `2 w − e_B(1) = 1 ∈ ℤ/2` for `+_B` at `w = ((1, 1), 0)`.
Catalogue: nt-con-pairing-b-n-a-n-g-induced-by-a-biextension-compatibly-with-m. -/
theorem diff_carry (h) :
    carry.diff (pt ≫ (carry.π ≫ fst M2 M2) ≫ carry.lawB.zero) (carry.lawB.nsmul pt 2).1 h =
      TypeCat.ofHom fun _ => (Multiplicative.ofAdd 1 : M2) :=
  carry.diff_eq_of_eq _ _ _ _ nsmulB_pt

/-- `Biext(ℤ/2, ℤ/2; 1)` in `Type` (epimorphisms as covers) has at most one element.
Catalogue: nt-not-notation-biext-x-b-a-g-biext-x-fl-b-a-g-biext-x-sm-b-a-g. -/
theorem biext_tensorUnit_subsingleton :
    Subsingleton (Biext (MorphismProperty.epimorphisms Type) M2 M2 (𝟙_ Type)) :=
  Biext.subsingleton_tensorUnit M2 M2

end CategoryTheory.Biextension.Carry

namespace CategoryTheory.Biextension.PartialLaw

open AlgebraicGeometry

variable {K : Type u} [Field K] {P Q G W : Over (Spec (.of K))} [GrpObj Q] [IsCommMonObj Q]
  [GrpObj G] [IsCommMonObj G] [RightActObj G W] {p : W ⟶ P} {q : W ⟶ Q}
  {L : PartialLaw G p q} {t : 𝟙_ _ ⟶ P}

/-- Milne's `g ↦ e_B(t) · g`: a kernel point `g` of `W(t)` maps to `e(t) g` in `W`.
Catalogue: nt-con-homomorphisms-b-ext-a-g-and-a-ext-b-g-defined-by-a-biextensi. -/
theorem Restriction.incl_emb (R : L.Restriction t) {T : Over (Spec (.of K))} (g : T ⟶ G) :
    (g ≫ R.ext.incl) ≫ R.emb = lift (toUnit T ≫ t ≫ L.zero) g ≫ RightActObj.act := by
  rw [Category.assoc, R.incl_comp, ← Category.assoc, comp_lift, comp_toUnit_assoc,
    Category.comp_id]

/-- The identity of `W(t)` maps to the zero section `e(t)`.
Catalogue: nt-con-homomorphisms-b-ext-a-g-and-a-ext-b-g-defined-by-a-biextensi. -/
theorem Restriction.one_emb (R : L.Restriction t) : η[R.ext.obj] ≫ R.emb = t ≫ L.zero := by
  have h1 : (1 : 𝟙_ (Over (Spec (.of K))) ⟶ G) = η[G] := by
    rw [Hom.one_def, toUnit_unit, Category.id_comp]
  rw [← IsMonHom.one_hom R.ext.incl, R.incl_emb, toUnit_unit, Category.id_comp, ← h1,
    RightActObj.act_one]

/-- Any two restrictions `W(t)` of `L` at `t` are isomorphic extensions (both are `W ×_P {t}`,
and the comparison is additive and compatible with `G` and `Q`), so they have one class.
Catalogue: nt-con-homomorphisms-b-ext-a-g-and-a-ext-b-g-defined-by-a-biextensi. -/
theorem Restriction.mk_ext_eq (R R' : L.Restriction t) :
    (Quot.mk _ R.ext : GroupScheme.ExtOne Q G) = Quot.mk _ R'.ext := by
  let e := R.isPullback.isoIsPullback _ _ R'.isPullback
  have he : e.hom ≫ R'.emb = R.emb := R.isPullback.isoIsPullback_hom_fst _ _ R'.isPullback
  have ext' : ∀ {T} (a b : T ⟶ R'.ext.obj), a ≫ R'.emb = b ≫ R'.emb → a = b :=
    fun a b h => R'.isPullback.hom_ext h (toUnit_unique _ _)
  have hp : ∀ (S : L.Restriction t) {T} (a b : T ⟶ S.ext.obj),
      (a ≫ S.emb) ≫ p = (b ≫ S.emb) ≫ p := by
    intro S T a b
    simp only [Category.assoc, S.isPullback.w, comp_toUnit_assoc]
  have hμ : ∀ (M : Over (Spec (.of K))) [MonObj M], μ[M] = fst M M * snd M M := fun M _ => by
    rw [Hom.mul_def, lift_fst_snd, Category.id_comp]
  have : IsMonHom e.hom :=
    { one_hom := ext' _ _ (by rw [Category.assoc, he, R.one_emb, R'.one_emb])
      mul_hom := ext' _ _ (by
        rw [Category.assoc, he, hμ R.ext.obj, hμ R'.ext.obj, comp_mul, tensorHom_fst,
          tensorHom_snd, R.mul_comp _ _ (hp R _ _), R'.mul_comp _ _ (hp R' _ _)]
        exact L.add_congr (by rw [Category.assoc, he]) (by rw [Category.assoc, he]) _ _) }
  exact GroupScheme.ExtOne.mk_eq_of_iso _ _ e
    (ext' _ _ (by rw [Category.assoc, he, R.incl_comp, R'.incl_comp]))
    (by rw [← R'.comp_q, ← Category.assoc, he, R.comp_q])

/-- `t ↦ [W(t)]` does not depend on the chosen restrictions (Milne: `W(t)` is unique up to unique
isomorphism).
Catalogue: nt-con-homomorphisms-b-ext-a-g-and-a-ext-b-g-defined-by-a-biextensi. -/
theorem extClass_eq (R R' : ∀ t, L.Restriction t) (t : 𝟙_ _ ⟶ P) :
    L.extClass R t = L.extClass R' t :=
  Restriction.mk_ext_eq (R t) (R' t)

/-- `t ↦ [W(t)]` is the class of the restriction of `W` at `t`: any restriction `S` of `L` at `t`
has class `extClass R t`.
Catalogue: nt-con-homomorphisms-b-ext-a-g-and-a-ext-b-g-defined-by-a-biextensi. -/
theorem extClass_eq_mk (R : ∀ t, L.Restriction t) (S : L.Restriction t) :
    L.extClass R t = Quot.mk _ S.ext :=
  Restriction.mk_ext_eq (R t) S

end CategoryTheory.Biextension.PartialLaw

namespace CategoryTheory.Biextension.PartialLaw

open AlgebraicGeometry

section Trivial

variable {K : Type u} [Field K] (B A G : Over (Spec (.of K))) [GrpObj B] [IsCommMonObj B]
  [GrpObj A] [IsCommMonObj A] [GrpObj G] [IsCommMonObj G]

attribute [local instance] Biextension.trivialAct

/-- The restriction `W(0)` of `+_B` of the trivial biextension to the origin of `B`: the split
extension `A × G`, embedded by `(a, g) ↦ ((0, a), g)`. -/
noncomputable def Restriction.trivialOne :
    (Biextension.trivialLawB B A G).Restriction η[B] where
  ext := GroupScheme.Extension.split A G
  emb := lift (lift (toUnit _ ≫ η[B]) (fst A G)) (snd A G)
  isPullback := Biextension.isPullback_trivialFibre B A G η[B]
  comp_q := by simp [GroupScheme.Extension.split]
  incl_comp := by
    rw [Biextension.lift_trivialAct]
    refine hom_ext _ _ (hom_ext _ _ ?_ ?_) ?_
    · simp [GroupScheme.Extension.split, Biextension.trivialLawB]
    · simp [GroupScheme.Extension.split, Biextension.trivialLawB, Hom.one_def]
    · simp [GroupScheme.Extension.split, Biextension.trivialLawB]
  mul_comp x y h := Biextension.trivialFibre_mul B A G η[B] x y h

omit [IsCommMonObj B] in
/-- At the origin of the trivial biextension `t ↦ [W(t)]` is the class of the split extension
`0 → G → A × G → A → 0`, whatever restrictions are chosen.
Catalogue: nt-con-homomorphisms-b-ext-a-g-and-a-ext-b-g-defined-by-a-biextensi. -/
theorem extClass_trivialLawB_one (R : ∀ t, (Biextension.trivialLawB B A G).Restriction t) :
    (Biextension.trivialLawB B A G).extClass R η[B] =
      Quot.mk _ (GroupScheme.Extension.split A G) :=
  Restriction.mk_ext_eq (R η[B]) (Restriction.trivialOne B A G)

/-- `𝔾_m = μ_0` over `ℚ`: at the origin of the trivial biextension of `(𝔾_m, 𝔾_m)` by `𝔾_m`,
`[W(0)]` is the class of the split extension `𝔾_m × 𝔾_m`.
Catalogue: nt-con-homomorphisms-b-ext-a-g-and-a-ext-b-g-defined-by-a-biextensi. -/
theorem extClass_trivialLawB_one_gm
    (R : ∀ t, (Biextension.trivialLawB (GroupScheme.mu (Spec (.of ℚ)) 0).X
      (GroupScheme.mu (Spec (.of ℚ)) 0).X (GroupScheme.mu (Spec (.of ℚ)) 0).X).Restriction t) :
    (Biextension.trivialLawB _ _ _).extClass R η[(GroupScheme.mu (Spec (.of ℚ)) 0).X] =
      Quot.mk _ (GroupScheme.Extension.split (GroupScheme.mu (Spec (.of ℚ)) 0).X
        (GroupScheme.mu (Spec (.of ℚ)) 0).X) :=
  extClass_trivialLawB_one _ _ _ R

end Trivial

end CategoryTheory.Biextension.PartialLaw

namespace AlgebraicGeometry

/-- A morphism of schemes over `X` with a section is a flat covering (the sieve it generates
contains the identity).
Catalogue: nt-not-notation-biext-x-b-a-g-biext-x-fl-b-a-g-biext-x-sm-b-a-g. -/
theorem Scheme.flatCover_of_comp_eq_id {X : Scheme.{u}} {Y Z : Over X} (f : Y ⟶ Z) (s : Z ⟶ Y)
    (hs : s ≫ f = 𝟙 Z) : Scheme.flatCover X f := by
  have : IsSplitEpi f.left := IsSplitEpi.mk' ⟨s.left, by rw [← Over.comp_left, hs, Over.id_left]⟩
  change Sieve.generate (Presieve.singleton f.left) ∈ Scheme.fppfTopology _
  rw [Sieve.generate_of_contains_isSplitEpi f.left (Presieve.singleton_self _)]
  exact GrothendieckTopology.top_mem _ _

/-- An isomorphism of schemes over `X` is a flat covering.
Catalogue: nt-not-notation-biext-x-b-a-g-biext-x-fl-b-a-g-biext-x-sm-b-a-g. -/
theorem Scheme.flatCover_of_isIso {X : Scheme.{u}} {Y Z : Over X} (f : Y ⟶ Z) [IsIso f] :
    Scheme.flatCover X f :=
  Scheme.flatCover_of_comp_eq_id f (inv f) (IsIso.inv_hom_id f)

/-- A flat covering is surjective on points (fppf coverings are jointly surjective).
Catalogue: nt-not-notation-biext-x-b-a-g-biext-x-fl-b-a-g-biext-x-sm-b-a-g. -/
theorem Scheme.surjective_of_flatCover {X : Scheme.{u}} {Y Z : Over X} (f : Y ⟶ Z)
    (hf : Scheme.flatCover X f) : Function.Surjective f.left := by
  have h : Sieve.generate (Presieve.singleton f.left) ∈
      Scheme.jointlySurjectiveTopology Z.left := by
    rw [jointlySurjectiveTopology_eq_toGrothendieck_jointlySurjectivePretopology,
      jointlySurjectivePretopology, Precoverage.toGrothendieck_toPretopology_eq_toGrothendieck]
    exact Precoverage.toGrothendieck_mono inf_le_left _ hf
  intro z
  obtain ⟨V, u, hu, ⟨v, rfl⟩⟩ := h z
  cases hu with
  | of h =>
    obtain ⟨W', k, f', hs, rfl⟩ := h
    cases hs
    exact ⟨k v, rfl⟩

/-- A morphism from an empty scheme to a nonempty one is not a flat covering.
Catalogue: nt-not-notation-biext-x-b-a-g-biext-x-fl-b-a-g-biext-x-sm-b-a-g. -/
theorem Scheme.not_flatCover_of_isEmpty {X : Scheme.{u}} {Y Z : Over X} (f : Y ⟶ Z)
    [IsEmpty Y.left] [Nonempty Z.left] : ¬ Scheme.flatCover X f := fun hf =>
  (Scheme.surjective_of_flatCover f hf (Classical.arbitrary _)).elim fun y _ => isEmptyElim y

/-- Over `Spec ℚ`, `∅ ⟶ Spec ℚ` is not a flat covering.
Catalogue: nt-not-notation-biext-x-b-a-g-biext-x-fl-b-a-g-biext-x-sm-b-a-g. -/
theorem Scheme.not_flatCover_emptyTo :
    ¬ Scheme.flatCover (Spec (.of ℚ)) (Over.homMk (U := Over.mk (Scheme.emptyTo (Spec (.of ℚ))))
      (V := Over.mk (𝟙 (Spec (.of ℚ)))) (Scheme.emptyTo _) (by simp)) := by
  have : IsEmpty (Over.mk (Scheme.emptyTo (Spec (.of ℚ)))).left :=
    inferInstanceAs (IsEmpty (∅ : Scheme.{0}))
  have : Nonempty (Over.mk (𝟙 (Spec (.of ℚ)))).left := inferInstanceAs (Nonempty (Spec (.of ℚ)))
  exact Scheme.not_flatCover_of_isEmpty _

/-- `Biext_X(B, A; G)` is nonempty for all commutative group schemes over `X`: the projection
`(B × A) × G ⟶ B × A` has the section `η_G`, so it is a flat covering and the trivial
biextension has a class.
Catalogue: nt-not-notation-biext-x-b-a-g-biext-x-fl-b-a-g-biext-x-sm-b-a-g. -/
theorem Biext.nonempty_flatCover {X : Scheme.{u}} (B A G : Over X) [GrpObj B] [IsCommMonObj B]
    [GrpObj A] [IsCommMonObj A] [GrpObj G] [IsCommMonObj G] :
    Nonempty (Biext (Scheme.flatCover X) B A G) :=
  ⟨Quot.mk _ (Biextension.trivial B A G _
    (Scheme.flatCover_of_comp_eq_id _ (lift (𝟙 _) (toUnit _ ≫ η[G])) (lift_fst _ _)))⟩

/-- `Biext_ℚ(𝔾_m, 𝔾_m; 𝔾_m)` over `ℚ` (fppf) is inhabited: the class of the trivial biextension
`(𝔾_m × 𝔾_m) × 𝔾_m`.
Catalogue: nt-not-notation-biext-x-b-a-g-biext-x-fl-b-a-g-biext-x-sm-b-a-g. -/
theorem Biext.nonempty_gm :
    Nonempty (Biext (Scheme.flatCover (Spec (.of ℚ))) (GroupScheme.mu (Spec (.of ℚ)) 0).X
      (GroupScheme.mu (Spec (.of ℚ)) 0).X (GroupScheme.mu (Spec (.of ℚ)) 0).X) :=
  Biext.nonempty_flatCover _ _ _

open scoped TensorProduct in
/-- On a point of `Spec A ×_R Spec A`, the comultiplication sends a grouplike `a` to the
product of its two coordinates. -/
theorem appTop_comul_grouplike {R A : Type u} [CommRing R] [CommRing A]
    [Bialgebra R A] {X : Scheme.{u}}
    (W : X ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (Spec.map (CommRingCat.ofHom (algebraMap R A)))) (a : A)
    (ha : Bialgebra.comulAlgHom R A a = a ⊗ₜ a) :
    ((Scheme.ΓSpecIso (.of A)).inv ≫ (W ≫ (pullbackSpecIso R A A).hom ≫
      Spec.map (CommRingCat.ofHom (Bialgebra.comulAlgHom R A))).appTop).hom a =
      ((Scheme.ΓSpecIso (.of A)).inv ≫ (W ≫ pullback.fst _ _).appTop).hom a *
      ((Scheme.ΓSpecIso (.of A)).inv ≫ (W ≫ pullback.snd _ _).appTop).hom a := by
  have hC : (Scheme.ΓSpecIso (.of A)).inv ≫ (W ≫ (pullbackSpecIso R A A).hom ≫
      Spec.map (CommRingCat.ofHom (Bialgebra.comulAlgHom R A))).appTop =
      CommRingCat.ofHom (Bialgebra.comulAlgHom R A) ≫ (Scheme.ΓSpecIso (.of (A ⊗[R] A))).inv ≫
        (W ≫ (pullbackSpecIso R A A).hom).appTop := by
    rw [← Category.assoc W, Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc]
  have hL : CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[R] A) ≫
      (Scheme.ΓSpecIso (.of (A ⊗[R] A))).inv ≫ (W ≫ (pullbackSpecIso R A A).hom).appTop =
      (Scheme.ΓSpecIso (.of A)).inv ≫ (W ≫ pullback.fst _ _).appTop := by
    rw [Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop, Category.assoc,
      pullbackSpecIso_hom_fst]
  have hR : CommRingCat.ofHom (RingHomClass.toRingHom
      (Algebra.TensorProduct.includeRight : A →ₐ[R] A ⊗[R] A)) ≫
      (Scheme.ΓSpecIso (.of (A ⊗[R] A))).inv ≫ (W ≫ (pullbackSpecIso R A A).hom).appTop =
      (Scheme.ΓSpecIso (.of A)).inv ≫ (W ≫ pullback.snd _ _).appTop := by
    rw [Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop, Category.assoc,
      pullbackSpecIso_hom_snd]
  rw [hC, ← hL, ← hR]
  change ((Scheme.ΓSpecIso (.of (A ⊗[R] A))).inv ≫ (W ≫ (pullbackSpecIso R A A).hom).appTop).hom
      (Bialgebra.comulAlgHom R A a) =
    ((Scheme.ΓSpecIso (.of (A ⊗[R] A))).inv ≫
      (W ≫ (pullbackSpecIso R A A).hom).appTop).hom (a ⊗ₜ 1) *
    ((Scheme.ΓSpecIso (.of (A ⊗[R] A))).inv ≫
      (W ≫ (pullbackSpecIso R A A).hom).appTop).hom (1 ⊗ₜ a)
  rw [ha, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one, _root_.one_mul]

/-- `mulBy r` sends the global section `1` of `𝒪_T` to `r`.
Catalogue: nt-con-poincar-biextension. -/
theorem Scheme.Modules.mulBy_app {T : Scheme.{u}} (r : Γ(T, ⊤)) :
    (Scheme.Modules.mulBy r).val.app (op ⊤) (1 : Γ(T, ⊤)) = r := by
  change ((SheafOfModules.unit T.ringCatSheaf).unitHomEquiv (Scheme.Modules.mulBy r)).val
    (op ⊤) = r
  rw [Scheme.Modules.mulBy]
  erw [Equiv.apply_symm_apply]
  change T.presheaf.map (𝟙 _) r = r
  simp only [CategoryTheory.Functor.map_id, CommRingCat.hom_id, RingHom.id_apply]

/-- On `Spec ℚ`, `mulBy 2` sends `1` to `2`: not the identity (`1`), not zero.
Catalogue: nt-con-poincar-biextension. -/
theorem Scheme.Modules.mulBy_two_app :
    (Scheme.Modules.mulBy (2 : Γ(Spec (.of ℚ), ⊤))).val.app (op ⊤) (1 : Γ(Spec (.of ℚ), ⊤)) =
      (2 : Γ(Spec (.of ℚ), ⊤)) :=
  Scheme.Modules.mulBy_app 2

/-- `μ_0(T) ≃ Γ(T, 𝒪_T)ˣ` sends a point `y` to the image under `y` of the coordinate `t` of
`μ_0 = Spec Γ(S)[t, t⁻¹] ×_{Spec Γ(S)} S` (the generator `t`, not `t⁻¹`).
Catalogue: nt-con-poincar-biextension. -/
theorem GroupScheme.muZeroEquiv_val {S : Scheme.{u}} {T : Over S}
    (y : T ⟶ (GroupScheme.mu S 0).X) :
    (GroupScheme.muZeroEquiv T y : Γ(T.left, ⊤)) =
      ((Scheme.ΓSpecIso (.of (MonoidAlgebra Γ(S, ⊤) (Multiplicative (ZMod 0))))).inv ≫
        (y.left ≫ pullback.fst _ _).appTop).hom
        (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 0)) 1) :=
  rfl

/-- The identity point of `𝔾_m = μ_0` over `ℚ` is its coordinate `t` (the generator of
`ℚ[t, t⁻¹]`), not `t⁻¹` nor `1`.
Catalogue: nt-con-poincar-biextension. -/
theorem GroupScheme.muZeroEquiv_id :
    let y : (GroupScheme.mu (Spec (.of ℚ)) 0).X ⟶ (GroupScheme.mu (Spec (.of ℚ)) 0).X := 𝟙 _
    (GroupScheme.muZeroEquiv _ y : Γ((GroupScheme.mu (Spec (.of ℚ)) 0).X.left, ⊤)) =
      ((Scheme.ΓSpecIso (.of (MonoidAlgebra Γ(Spec (.of ℚ), ⊤) (Multiplicative (ZMod 0))))).inv ≫
        (y.left ≫ pullback.fst _ _).appTop).hom
        (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 0)) 1) :=
  GroupScheme.muZeroEquiv_val (𝟙 _)

/-- `μ_0(T) ≃ Γ(T, 𝒪_T)ˣ` is multiplicative on the underlying sections. -/
theorem GroupScheme.muZeroEquiv_val_mul {S : Scheme.{u}} {T : Over S}
    (y z : T ⟶ (GroupScheme.mu S 0).X) :
    (GroupScheme.muZeroEquiv T (y * z) : Γ(T.left, ⊤)) =
      GroupScheme.muZeroEquiv T y * GroupScheme.muZeroEquiv T z := by
  let F := Over.pullback S.toSpecΓ
  let M : Over (Spec Γ(S, ⊤)) :=
    (Spec (.of (MonoidAlgebra Γ(S, ⊤) (Multiplicative (ZMod 0))))).asOver (Spec Γ(S, ⊤))
  have hF {M₁ M₂ : Over (Spec Γ(S, ⊤))} (h : M₁ ⟶ M₂) :
      (F.map h).left ≫ pullback.fst _ _ = pullback.fst _ _ ≫ h.left := by
    simp only [F, Over.pullback_map_left]
    exact pullback.lift_fst _ _ _
  have hy : (y.left ≫ pullback.fst _ _) ≫ M.hom = T.hom ≫ S.toSpecΓ :=
    (Category.assoc _ _ _).trans ((congrArg (y.left ≫ ·) pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ S.toSpecΓ) (Over.w y))))
  have hz : (z.left ≫ pullback.fst _ _) ≫ M.hom = T.hom ≫ S.toSpecΓ :=
    (Category.assoc _ _ _).trans ((congrArg (z.left ≫ ·) pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ S.toSpecΓ) (Over.w z))))
  have hW : (lift y z).left ≫ (Functor.LaxMonoidal.μ F M M).left ≫ pullback.fst _ _ =
      pullback.lift (y.left ≫ pullback.fst _ _) (z.left ≫ pullback.fst _ _)
        (hy.trans hz.symm) := by
    apply pullback.hom_ext
    · have h2 : pullback.fst (M ⊗ M).hom S.toSpecΓ ≫ pullback.fst M.hom M.hom =
          (F.map (fst M M)).left ≫ pullback.fst M.hom S.toSpecΓ := (hF (fst M M)).symm
      have h3 := congrArg (fun q => q.left ≫ pullback.fst M.hom S.toSpecΓ)
        (Functor.Monoidal.μ_fst F M M)
      have h4 := congrArg (fun q => q.left ≫ pullback.fst M.hom S.toSpecΓ) (lift_fst y z)
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg ((lift y z).left ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg ((Functor.LaxMonoidal.μ F M M).left ≫ ·) h2).trans
        ((Category.assoc _ _ _).symm.trans h3)))).trans ?_
      exact (Category.assoc _ _ _).symm.trans (h4.trans (pullback.lift_fst _ _ _).symm)
    · have h2 : pullback.fst (M ⊗ M).hom S.toSpecΓ ≫ pullback.snd M.hom M.hom =
          (F.map (snd M M)).left ≫ pullback.fst M.hom S.toSpecΓ := (hF (snd M M)).symm
      have h3 := congrArg (fun q => q.left ≫ pullback.fst M.hom S.toSpecΓ)
        (Functor.Monoidal.μ_snd F M M)
      have h4 := congrArg (fun q => q.left ≫ pullback.fst M.hom S.toSpecΓ) (lift_snd y z)
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg ((lift y z).left ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg ((Functor.LaxMonoidal.μ F M M).left ≫ ·) h2).trans
        ((Category.assoc _ _ _).symm.trans h3)))).trans ?_
      exact (Category.assoc _ _ _).symm.trans (h4.trans (pullback.lift_snd _ _ _).symm)
  have key : (y * z).left ≫ pullback.fst _ _ =
      pullback.lift (y.left ≫ pullback.fst _ _) (z.left ≫ pullback.fst _ _)
        (hy.trans hz.symm) ≫ μ[M].left := by
    have e : (y * z).left ≫ pullback.fst M.hom S.toSpecΓ = (lift y z).left ≫
        (Functor.LaxMonoidal.μ F M M).left ≫ (F.map μ[M]).left ≫ pullback.fst M.hom S.toSpecΓ :=
      (Category.assoc _ _ _).trans (congrArg ((lift y z).left ≫ ·)
        (Category.assoc (Functor.LaxMonoidal.μ F M M).left (F.map μ[M]).left _))
    refine e.trans ?_
    refine (congrArg ((lift y z).left ≫ (Functor.LaxMonoidal.μ F M M).left ≫ ·) (hF μ[M])).trans ?_
    refine Eq.trans ?_ (congrArg (· ≫ μ[M].left) hW)
    exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm
  rw [GroupScheme.muZeroEquiv_val, GroupScheme.muZeroEquiv_val, GroupScheme.muZeroEquiv_val,
    key, mul_spec_asOver_spec_left]
  refine (appTop_comul_grouplike (R := Γ(S, ⊤))
    (A := MonoidAlgebra Γ(S, ⊤) (Multiplicative (ZMod 0))) _ _ ?_).trans ?_
  · simp
  · erw [pullback.lift_fst, pullback.lift_snd]
    rfl

/-- `μ_0(T) ≃ Γ(T, 𝒪_T)ˣ` is a group isomorphism: the product of points goes to the product of
units.
Catalogue: nt-con-poincar-biextension. -/
theorem GroupScheme.muZeroEquiv_mul {S : Scheme.{u}} {T : Over S}
    (y z : T ⟶ (GroupScheme.mu S 0).X) :
    GroupScheme.muZeroEquiv T (y * z) =
      GroupScheme.muZeroEquiv T y * GroupScheme.muZeroEquiv T z :=
  Units.ext (GroupScheme.muZeroEquiv_val_mul y z)

variable {K : Type u} [Field K] {B A : Over (Spec (.of K))} [GrpObj B] [IsCommMonObj B]
  [GrpObj A] [IsCommMonObj A] [EnoughInjectives (SheafOfModules.{u} (B ⊗ A).left.ringCatSheaf)]
  {P : (B ⊗ A).left.Modules}

omit [IsCommMonObj B] [IsCommMonObj A] in
/-- A Poincaré sheaf has `χ ≠ 0` (so `𝒪_{B×A}`, with `χ = 0` in positive dimension, is not one).
Catalogue: nt-def-poincar-bundle. -/
theorem Scheme.Modules.IsPoincare.eulerChar_ne_zero (hP : Scheme.Modules.IsPoincare B A P) :
    Scheme.Modules.eulerChar (B ⊗ A) P ≠ 0 := by
  rcases hP.2.2.2 with h | h <;> omega

omit [IsCommMonObj B] [IsCommMonObj A] in
/-- A Poincaré sheaf is trivial at the origin `(0, 0)`.
Catalogue: nt-def-poincar-bundle. -/
theorem Scheme.Modules.IsPoincare.pullback_origin (hP : Scheme.Modules.IsPoincare B A P) :
    Nonempty ((Scheme.Modules.pullback η[A].left).obj
      ((Scheme.Modules.pullback (lift (toUnit A ≫ η[B]) (𝟙 A)).left).obj P) ≅
        SheafOfModules.unit (𝟙_ (Over (Spec (.of K)))).left.ringCatSheaf) := by
  obtain ⟨e⟩ := hP.2.1
  exact ⟨(Scheme.Modules.pullback η[A].left).mapIso e ≪≫ Scheme.Modules.pullbackUnitIso _⟩

omit [IsCommMonObj B] [IsCommMonObj A] in
variable (B A) in
/-- Non-instance: the zero sheaf is never a Poincaré sheaf (`χ(0) = 0 ≠ ±1`).
Catalogue: nt-def-poincar-bundle. -/
theorem Scheme.Modules.not_isPoincare_zero :
    ¬ Scheme.Modules.IsPoincare B A (0 : SheafOfModules.{u} (B ⊗ A).left.ringCatSheaf) :=
    fun h => by
  rcases h.2.2.2 with h | h <;> rw [Scheme.Modules.eulerChar_zero] at h <;> omega

/-- Points of the Poincaré biextension exist over `t` exactly when `t^*P` is trivial.
Catalogue: nt-con-poincar-biextension. -/
theorem PoincareBiextension.nonempty_lift_iff (E : PoincareBiextension B A P)
    {T : Over (Spec (.of K))} (t : T ⟶ B ⊗ A) :
    Nonempty {w : T ⟶ E.biext.W // w ≫ E.biext.π = t} ↔
      Nonempty ((Scheme.Modules.pullback t.left).obj P ≅ SheafOfModules.unit T.left.ringCatSheaf) :=
  ⟨fun ⟨w⟩ => ⟨E.frame t w⟩, fun ⟨e⟩ => ⟨(E.frame t).symm e⟩⟩

/-- `P` is trivial at the point `e_B(0)` of `B × A`: the zero section of `W` frames it.
Catalogue: nt-con-poincar-biextension. -/
theorem PoincareBiextension.pullback_zero (E : PoincareBiextension B A P) :
    Nonempty ((Scheme.Modules.pullback (η[B] ≫ E.biext.lawB.zero ≫ E.biext.π).left).obj P ≅
      SheafOfModules.unit (𝟙_ (Over (Spec (.of K)))).left.ringCatSheaf) :=
  ⟨E.frame _ ⟨η[B] ≫ E.biext.lawB.zero, Category.assoc _ _ _⟩⟩

/-- The sign of the action on `W = Isom(𝒪, P)`: the frame `ψ_w⁻¹` of `w` is the frame of `w g`
followed by multiplication by the unit `g ∈ Γ(T, 𝒪_T)ˣ`, i.e. `ψ_{w g} = ψ_w ∘ (· g)` and
`s_{w g} = g · s_w` (with `g⁻¹` in place of `g` it would be the biextension of `P⁻¹`).
Catalogue: nt-con-poincar-biextension. -/
theorem PoincareBiextension.frame_act_hom (E : PoincareBiextension B A P)
    {T : Over (Spec (.of K))} (t : T ⟶ B ⊗ A) (w : {w : T ⟶ E.biext.W // w ≫ E.biext.π = t})
    (g : T ⟶ (GroupScheme.mu (Spec (.of K)) 0).X) :
    (E.frame t w).hom = (E.frame t ⟨lift w.1 g ≫ RightActObj.act, by
      rw [Category.assoc, E.biext.isTorsor.act_comp, ← Category.assoc, lift_fst, w.2]⟩).hom ≫
        Scheme.Modules.mulBy (GroupScheme.muZeroEquiv T g : Γ(T.left, ⊤)) :=
  (Iso.inv_comp_eq _).1 (E.frame_act t w _ g rfl)

variable (B A) in
/-- Non-instance: the zero sheaf has no Poincaré biextension (it is not a Poincaré sheaf).
Catalogue: nt-con-poincar-biextension. -/
theorem PoincareBiextension.isEmpty_zero :
    IsEmpty (PoincareBiextension B A (0 : SheafOfModules.{u} (B ⊗ A).left.ringCatSheaf)) :=
  ⟨fun E => Scheme.Modules.not_isPoincare_zero B A E.isPoincare⟩

namespace PointQ

/-- The zero-dimensional abelian variety `Spec ℚ`, the unit of `Over (Spec ℚ)`. -/
noncomputable abbrev ptQ : Over (Spec (.of ℚ)) := 𝟙_ (Over (Spec (.of ℚ)))

/-- `𝒪`-modules on isomorphic schemes are equivalent, by pushforward. -/
noncomputable def modulesEquivOfIso {X Y : Scheme.{0}} (e : X ≅ Y) : X.Modules ≌ Y.Modules :=
  CategoryTheory.Equivalence.mk (Scheme.Modules.pushforward e.hom)
    (Scheme.Modules.pushforward e.inv)
    ((Scheme.Modules.pushforwardId X).symm ≪≫ eqToIso (by rw [e.hom_inv_id]) ≪≫
      (Scheme.Modules.pushforwardComp e.hom e.inv).symm)
    (Scheme.Modules.pushforwardComp e.inv e.hom ≪≫ eqToIso (by rw [e.inv_hom_id]) ≪≫
      Scheme.Modules.pushforwardId Y)

/-- `ℚ` as a commutative ring. -/
abbrev QQ : CommRingCat.{0} := .of ℚ

theorem bijective_map_of_eq_top (M : TopCat.Sheaf (ModuleCat QQ) (Spec QQ))
    (U : (Spec QQ).Opens) (h : U = ⊤) : Function.Bijective (M.obj.map U.leTop.op).hom := by
  subst h
  rw [show (⊤ : (Spec QQ).Opens).leTop.op = 𝟙 _ from Subsingleton.elim _ _, M.obj.map_id]
  exact Function.bijective_id

/-- Every `𝒪`-module on `Spec ℚ` is localizing (`D(f)` is `⊤` or `∅`). -/
theorem isLocalizing_specQ (M : (Spec QQ).Modules) : IsLocalizing (modulesSpecToSheaf.obj M) := by
  intro f
  by_cases hf : f = 0
  · subst hf
    have hs : Subsingleton ((modulesSpecToSheaf.obj M).obj.obj
        (Opposite.op (PrimeSpectrum.basicOpen 0))) :=
      ((modulesSpecToSheaf.obj M).isTerminalOfEqEmpty PrimeSpectrum.basicOpen_zero).isZero
        |> ModuleCat.subsingleton_of_isZero
    exact
      { map_units _ := isUnit_of_subsingleton _
        surj y := ⟨(0, 1), Subsingleton.elim _ _⟩
        exists_of_eq _ := ⟨⟨0, 1, pow_one _⟩, by
          simp only [Submonoid.smul_def, zero_smul]⟩ }
  · have hb := bijective_map_of_eq_top (modulesSpecToSheaf.obj M) _
      (top_unique fun p _ => (PrimeSpectrum.mem_basicOpen _ _).2 fun h =>
        p.2.ne_top (Ideal.eq_top_of_isUnit_mem _ h (isUnit_iff_ne_zero.2 hf)))
    exact
      { map_units s := by
          obtain ⟨n, hn⟩ := s.2
          have : IsUnit (s : ℚ) := isUnit_iff_ne_zero.2 (by rw [← hn]; exact pow_ne_zero _ hf)
          exact this.map _
        surj y := by
          obtain ⟨x, rfl⟩ := hb.2 y
          exact ⟨(x, 1), one_smul _ _⟩
        exists_of_eq h := ⟨1, by rw [hb.1 h]⟩ }

instance isIso_counit_specQ : IsIso (tilde.adjunction (R := QQ)).counit := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro M
  exact (isIso_fromTildeΓ_iff_isLocalizing M).2 (isLocalizing_specQ M)

instance isIso_unit_specQ : IsIso (tilde.adjunction (R := QQ)).unit := by
  dsimp [tilde.adjunction]; infer_instance

/-- `Γ : (Spec ℚ).Modules ≌ ModuleCat ℚ`. -/
noncomputable def specQEquiv : (Spec QQ).Modules ≌ ModuleCat QQ :=
  (tilde.adjunction (R := QQ)).toEquivalence.symm

/-- `Spec ℚ × Spec ℚ ≅ Spec ℚ`, the left unitor. -/
noncomputable def ptPtIso : (ptQ ⊗ ptQ).left ≅ Spec QQ := (Over.forget _).mapIso (λ_ ptQ)

/-- Every `𝒪`-module on `Spec ℚ × Spec ℚ` is injective: `≌ ModuleCat ℚ`. -/
instance injective_ptPt (M : (ptQ ⊗ ptQ).left.Modules) : Injective M := by
  let E := (modulesEquivOfIso ptPtIso).trans specQEquiv
  have : Injective (E.functor.obj M) :=
    Module.injective_object_of_injective_module (R := QQ) (M := E.functor.obj M)
      (inj := Module.injective_of_isSemisimpleRing _ _)
  exact (E.map_injective_iff M).1 this

/-- Every module on `Spec ℚ × Spec ℚ` is its own injective presentation. -/
instance enoughInjectives_ptPt :
    EnoughInjectives (SheafOfModules.{0} (ptQ ⊗ ptQ).left.ringCatSheaf) :=
  ⟨fun M => ⟨⟨M, injective_ptPt M, 𝟙 M, inferInstance⟩⟩⟩

/-- A ring `R` with a bijective `φ : K →+* R` has `dim_K R = 1`. -/
theorem finrank_restrictScalars_of_bijective {K R : Type} [Field K] [Ring R] (φ : K →+* R)
    (hφ : Function.Bijective φ) :
    Module.finrank K ((ModuleCat.restrictScalars φ).obj (ModuleCat.of R R)) = 1 := by
  let f : K →ₗ[K] (ModuleCat.restrictScalars φ).obj (ModuleCat.of R R) :=
    { toFun := fun c => (φ c : R)
      map_add' := fun a b => map_add φ a b
      map_smul' := fun a b => by
        change φ (a * b) = φ a * φ b
        exact map_mul φ a b }
  rw [← (LinearEquiv.ofBijective f hφ).finrank_eq, Module.finrank_self]

instance isIso_ptPt_hom : IsIso (ptQ ⊗ ptQ).hom := by
  have : IsIso (λ_ ptQ).hom.left := inferInstanceAs (IsIso ((Over.forget _).map (λ_ ptQ).hom))
  rw [← Over.w (λ_ ptQ).hom]
  change IsIso ((λ_ ptQ).hom.left ≫ 𝟙 _)
  infer_instance

/-- `χ(Spec ℚ × Spec ℚ, 𝒪) = 1`. -/
theorem eulerChar_ptPt :
    Scheme.Modules.eulerChar (ptQ ⊗ ptQ) (SheafOfModules.unit (ptQ ⊗ ptQ).left.ringCatSheaf) =
      1 := by
  refine (@Scheme.Modules.eulerChar_of_injective ℚ _ (ptQ ⊗ ptQ) _ _
    (injective_ptPt _)).trans ?_
  have : IsIso (ptQ ⊗ ptQ).hom.appTop := inferInstanceAs (IsIso ((ptQ ⊗ ptQ).hom.app ⊤))
  have hb : Function.Bijective (Scheme.structureRingHom (ptQ ⊗ ptQ)) :=
    ConcreteCategory.bijective_of_isIso ((Scheme.ΓSpecIso (.of ℚ)).inv ≫ (ptQ ⊗ ptQ).hom.appTop)
  exact_mod_cast finrank_restrictScalars_of_bijective _ hb

end PointQ

open PointQ in
/-- Dimension zero: `𝒪` on `Spec ℚ × Spec ℚ` is a Poincaré sheaf (`χ(𝒪) = 1`).
Catalogue: nt-def-poincar-bundle. -/
theorem Scheme.Modules.isPoincare_unit_ptQ :
    Scheme.Modules.IsPoincare ptQ ptQ (SheafOfModules.unit (ptQ ⊗ ptQ).left.ringCatSheaf) :=
  ⟨fun _ => ⟨⊤, trivial, ⟨Scheme.Modules.restrictUnitIso _⟩⟩,
    ⟨Scheme.Modules.pullbackUnitIso _⟩, ⟨Scheme.Modules.pullbackUnitIso _⟩, Or.inl eulerChar_ptPt⟩

/-- `𝔾_m = μ_0` over `ℚ`. -/
noncomputable abbrev gmQ : Over (Spec (.of ℚ)) := (GroupScheme.mu (Spec (.of ℚ)) 0).X

/-- `X × 𝔾_m ⟶ X` is an fppf covering: it has the section `η`. -/
theorem flatCover_fst_gmQ (X : Over (Spec (.of ℚ))) :
    Scheme.flatCover (Spec (.of ℚ)) (fst X gmQ) :=
  Scheme.flatCover_of_comp_eq_id _ (lift (𝟙 _) (toUnit _ ≫ η[gmQ])) (lift_fst _ _)

attribute [local instance] Biextension.trivialAct in
/-- The trivial `𝔾_m`-torsor `(𝔾_m × 𝔾_m) × 𝔾_m ⟶ 𝔾_m × 𝔾_m` over `ℚ`, fppf topology, `𝔾_m`
acting on the last factor: the torsor of the trivial biextension of `(𝔾_m, 𝔾_m)` by `𝔾_m`
(SGA 7 VII 2.5; Milne, ADT, Appendix C, p. 316).
Catalogue: nt-def-biextension. -/
theorem isTorsorOver_gmQ :
    IsTorsorOver (Scheme.flatCover (Spec (.of ℚ))) gmQ (fst (gmQ ⊗ gmQ) gmQ) :=
  Biextension.isTorsorOver_trivial gmQ gmQ gmQ _ (flatCover_fst_gmQ _)

attribute [local instance] Biextension.trivialAct in
/-- The restriction `W(0) = W ×_B {0}` of `+_B` of the trivial biextension of `(𝔾_m, 𝔾_m)` by
`𝔾_m` over `ℚ` to the origin of `B = 𝔾_m`: the split extension `𝔾_m × 𝔾_m` of `A = 𝔾_m` by `𝔾_m`,
embedded by `(a, g) ↦ ((1, a), g)`; its class in `Ext¹_ℚ(𝔾_m, 𝔾_m)` is zero (Milne, ADT, p. 318).
Catalogue: nt-con-homomorphisms-b-ext-a-g-and-a-ext-b-g-defined-by-a-biextensi. -/
noncomputable def restrictionGmQ :
    (Biextension.trivialLawB gmQ gmQ gmQ).Restriction η[gmQ] :=
  Biextension.PartialLaw.Restriction.trivialOne gmQ gmQ gmQ

namespace PoincarePt

open GroupScheme (muZeroEquiv muZeroEquiv_mul)
open PointQ

attribute [local instance] Biextension.trivialAct

/-- The structure sheaf `𝒪_T` as a module over itself. -/
noncomputable abbrev oT (T : Scheme.{u}) : T.Modules := SheafOfModules.unit T.ringCatSheaf

/-- The global section `r|_U` of `𝒪_T`. -/
noncomputable def unitSection {T : Scheme.{u}} (r : Γ(T, ⊤)) : (oT T).sections where
  val U := T.presheaf.map (homOfLE le_top).op r
  property f := by
    change T.presheaf.map f (T.presheaf.map _ r) = _
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl

/-- Value at `⊤` on `1`. -/
noncomputable def endVal {T : Scheme.{u}} (e : oT T ⟶ oT T) : Γ(T, ⊤) :=
  e.val.app (op ⊤) (1 : Γ(T, ⊤))

/-- Multiplication by a global section `r`, an endomorphism of `𝒪_T`. -/
noncomputable def mulBy {T : Scheme.{u}} (r : Γ(T, ⊤)) : oT T ⟶ oT T :=
  (oT T).unitHomEquiv.symm (unitSection r)

theorem sections_ext {T : Scheme.{u}} {M : T.Modules} {s s' : M.sections}
    (h : s.val (op ⊤) = s'.val (op ⊤)) : s = s' := by
  ext U
  rw [← s.property (homOfLE le_top).op, ← s'.property (homOfLE le_top).op, h]

theorem unit_hom_ext {T : Scheme.{u}} {M : T.Modules} {f g : oT T ⟶ M}
    (h : f.val.app (op ⊤) (1 : Γ(T, ⊤)) = g.val.app (op ⊤) (1 : Γ(T, ⊤))) :
    f = g :=
  M.unitHomEquiv.injective (sections_ext h)

theorem mulBy_app {T : Scheme.{u}} (r : Γ(T, ⊤)) :
    (mulBy r).val.app (op ⊤) (1 : Γ(T, ⊤)) = r := by
  change ((oT T).unitHomEquiv (mulBy r)).val (op ⊤) = r
  rw [mulBy, Equiv.apply_symm_apply]
  change T.presheaf.map (𝟙 _) r = r
  simp only [CategoryTheory.Functor.map_id, CommRingCat.hom_id, RingHom.id_apply]

theorem endVal_mulBy {T : Scheme.{u}} (r : Γ(T, ⊤)) : endVal (mulBy r) = r := mulBy_app r

theorem mulBy_endVal {T : Scheme.{u}} (e : oT T ⟶ oT T) : mulBy (endVal e) = e :=
  unit_hom_ext (mulBy_app _)

theorem endVal_comp {T : Scheme.{u}} (e e' : oT T ⟶ oT T) :
    endVal (e ≫ e') = endVal e * endVal e' := by
  change (e'.val.app (op ⊤)).hom ((e.val.app (op ⊤)).hom (1 : Γ(T, ⊤))) = _
  let φ : Γ(T, ⊤) → Γ(T, ⊤) := fun x => (e'.val.app (op ⊤)).hom x
  have h : φ (endVal e * 1) = endVal e * φ 1 :=
    (e'.val.app (op ⊤)).hom.map_smul (endVal e) (1 : Γ(T, ⊤))
  rw [_root_.mul_one] at h
  exact h

theorem endVal_id {T : Scheme.{u}} : endVal (𝟙 (oT T)) = 1 := rfl

theorem mulBy_mul {T : Scheme.{u}} (r s : Γ(T, ⊤)) : mulBy r ≫ mulBy s = mulBy (r * s) := by
  rw [← mulBy_endVal (mulBy r ≫ mulBy s), endVal_comp, endVal_mulBy, endVal_mulBy]

theorem mulBy_one {T : Scheme.{u}} : mulBy (1 : Γ(T, ⊤)) = 𝟙 (oT T) := by
  rw [← endVal_id, mulBy_endVal]

/-- `Aut(𝒪_T) ≃ Γ(T, 𝒪_T)ˣ`. -/
noncomputable def autEquiv (T : Scheme.{u}) : (oT T ≅ oT T) ≃ Γ(T, ⊤)ˣ where
  toFun i := ⟨endVal i.hom, endVal i.inv, by rw [← endVal_comp, i.hom_inv_id, endVal_id],
    by rw [← endVal_comp, i.inv_hom_id, endVal_id]⟩
  invFun v := ⟨mulBy v, mulBy ↑v⁻¹, by rw [mulBy_mul, Units.mul_inv, mulBy_one],
    by rw [mulBy_mul, Units.inv_mul, mulBy_one]⟩
  left_inv i := Iso.ext (mulBy_endVal _)
  right_inv v := Units.ext (endVal_mulBy _)

/-- The adjunct of `α : f^*𝒪_T ⟶ 𝒪_{T'}`, evaluated on `1` over `⊤`. -/
noncomputable def adjVal {T T' : Scheme.{u}} (f : T' ⟶ T)
    (α : (Scheme.Modules.pullback f).obj (oT T) ⟶ oT T') : Γ(T', ⊤) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ α).val.app (op ⊤)
    (1 : Γ(T, ⊤))

theorem adjVal_injective {T T' : Scheme.{u}} (f : T' ⟶ T)
    {α β : (Scheme.Modules.pullback f).obj (oT T) ⟶ oT T'} (h : adjVal f α = adjVal f β) :
    α = β :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective (unit_hom_ext h)

theorem homEquiv_pullbackUnitIso {T T' : Scheme.{u}} (f : T' ⟶ T) :
    (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
      (Scheme.Modules.pullbackUnitIso f).hom =
        SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom :=
  Equiv.apply_symm_apply _ _

theorem adjVal_pullbackUnitIso {T T' : Scheme.{u}} (f : T' ⟶ T) :
    adjVal f (Scheme.Modules.pullbackUnitIso f).hom = 1 := by
  rw [adjVal, homEquiv_pullbackUnitIso]
  exact map_one (f.app ⊤).hom

theorem adjVal_comp {T T' : Scheme.{u}} (f : T' ⟶ T)
    (α : (Scheme.Modules.pullback f).obj (oT T) ⟶ oT T') (g : oT T' ⟶ oT T') :
    adjVal f (α ≫ g) = g.val.app (op ⊤) (adjVal f α) := by
  unfold adjVal
  rw [Adjunction.homEquiv_naturality_right]
  rfl

theorem adjVal_map_comp {T T' : Scheme.{u}} (f : T' ⟶ T) (g : oT T ⟶ oT T)
    (α : (Scheme.Modules.pullback f).obj (oT T) ⟶ oT T') :
    adjVal f ((Scheme.Modules.pullback f).map g ≫ α) =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ α).val.app (op ⊤)
        (g.val.app (op ⊤) (1 : Γ(T, ⊤))) := by
  unfold adjVal
  rw [Adjunction.homEquiv_naturality_left]
  rfl

theorem pullback_mulBy {T T' : Scheme.{u}} (f : T' ⟶ T) (r : Γ(T, ⊤)) :
    (Scheme.Modules.pullback f).map (mulBy r) ≫ (Scheme.Modules.pullbackUnitIso f).hom =
      (Scheme.Modules.pullbackUnitIso f).hom ≫ mulBy (f.appTop r) := by
  apply adjVal_injective f
  rw [adjVal_map_comp, adjVal_comp, adjVal_pullbackUnitIso, mulBy_app, homEquiv_pullbackUnitIso]
  exact (mulBy_app (f.appTop r)).symm

theorem pullbackUnitIso_comp {T T' T'' : Scheme.{u}} (h : T'' ⟶ T') (t : T' ⟶ T) :
    (Scheme.Modules.pullbackComp h t).inv.app (oT T) ≫
      (Scheme.Modules.pullback h).map (Scheme.Modules.pullbackUnitIso t).hom ≫
        (Scheme.Modules.pullbackUnitIso h).hom = (Scheme.Modules.pullbackUnitIso (h ≫ t)).hom := by
  apply adjVal_injective (h ≫ t)
  rw [adjVal_pullbackUnitIso]
  set δ := (Scheme.Modules.pullback h).map (Scheme.Modules.pullbackUnitIso t).hom ≫
    (Scheme.Modules.pullbackUnitIso h).hom
  have key : (Scheme.Modules.pullbackPushforwardAdjunction (h ≫ t)).homEquiv _ _
      ((Scheme.Modules.pullbackComp h t).inv.app (oT T) ≫ δ) =
      ((Scheme.Modules.pullbackPushforwardAdjunction t).comp
        (Scheme.Modules.pullbackPushforwardAdjunction h)).homEquiv _ _ δ ≫
        (Scheme.Modules.pushforwardComp h t).hom.app _ := by
    erw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
      ← unit_conjugateEquiv, Scheme.Modules.conjugateEquiv_pullbackComp_inv, Category.assoc,
      Category.assoc]
  have hδ : ((Scheme.Modules.pullbackPushforwardAdjunction t).comp
        (Scheme.Modules.pullbackPushforwardAdjunction h)).homEquiv _ _ δ =
      SheafOfModules.unitToPushforwardObjUnit t.toRingCatSheafHom ≫
        (Scheme.Modules.pushforward t).map
          (SheafOfModules.unitToPushforwardObjUnit h.toRingCatSheafHom) := by
    have e1 : (Scheme.Modules.pullbackPushforwardAdjunction h).homEquiv _ _ δ =
        (Scheme.Modules.pullbackUnitIso t).hom ≫
          SheafOfModules.unitToPushforwardObjUnit h.toRingCatSheafHom :=
      (Adjunction.homEquiv_naturality_left _ _ _).trans
        (congrArg _ (homEquiv_pullbackUnitIso h))
    have e2 : (Scheme.Modules.pullbackPushforwardAdjunction t).homEquiv _ _
        ((Scheme.Modules.pullbackUnitIso t).hom ≫
          SheafOfModules.unitToPushforwardObjUnit h.toRingCatSheafHom) =
        SheafOfModules.unitToPushforwardObjUnit t.toRingCatSheafHom ≫
          (Scheme.Modules.pushforward t).map
            (SheafOfModules.unitToPushforwardObjUnit h.toRingCatSheafHom) :=
      (Adjunction.homEquiv_naturality_right _ _ _).trans
        (congrArg (· ≫ _) (homEquiv_pullbackUnitIso t))
    rw [Adjunction.comp_homEquiv]
    exact (congrArg _ e1).trans e2
  unfold adjVal
  rw [key, hδ]
  change (h.app _) ((t.app ⊤) 1) = 1
  rw [map_one, map_one]

theorem frame_comp_aux {T T' S : Scheme.{u}} (h : T' ⟶ T) (t : T ⟶ S) (r : Γ(T, ⊤)) :
    (Scheme.Modules.pullbackUnitIso (h ≫ t)).hom ≫ mulBy (h.appTop r) =
      (Scheme.Modules.pullbackComp h t).inv.app (oT S) ≫
        (Scheme.Modules.pullback h).map ((Scheme.Modules.pullbackUnitIso t).hom ≫ mulBy r) ≫
          (Scheme.Modules.pullbackUnitIso h).hom := by
  set pc := (Scheme.Modules.pullbackComp h t).inv.app (oT S)
  set p := (Scheme.Modules.pullback h).map (Scheme.Modules.pullbackUnitIso t).hom
  set q := (Scheme.Modules.pullbackUnitIso h).hom
  calc _ = (pc ≫ p ≫ q) ≫ mulBy (h.appTop r) :=
        congrArg (· ≫ mulBy (h.appTop r)) (pullbackUnitIso_comp h t).symm
    _ = pc ≫ p ≫ q ≫ mulBy (h.appTop r) :=
        (Category.assoc _ _ _).trans (congrArg (pc ≫ ·) (Category.assoc _ _ _))
    _ = pc ≫ (p ≫ (Scheme.Modules.pullback h).map (mulBy r)) ≫ q :=
        congrArg (pc ≫ ·) (((Category.assoc _ _ _).trans
          (congrArg (p ≫ ·) (pullback_mulBy h r))).symm)
    _ = _ := congrArg (fun x => pc ≫ x ≫ q) (Functor.map_comp _ _ _).symm

/-- Precomposition with an isomorphism `P ≅ 𝒪_T`. -/
noncomputable def isoPrecomp {T : Scheme.{u}} {P : T.Modules} (i : P ≅ oT T) :
    (oT T ≅ oT T) ≃ (P ≅ oT T) where
  toFun a := i ≪≫ a
  invFun b := i.symm ≪≫ b
  left_inv a := by simp only [Iso.symm_self_id_assoc]
  right_inv b := by simp only [Iso.self_symm_id_assoc]

/-- Lifts of `t : T ⟶ X` through `fst : X ⊗ Y ⟶ X` are the maps `T ⟶ Y`. -/
noncomputable def fstLiftEquiv {X Y T : Over (Spec (.of ℚ))} (t : T ⟶ X) :
    {e : T ⟶ X ⊗ Y // e ≫ fst X Y = t} ≃ (T ⟶ Y) where
  toFun e := e.1 ≫ snd X Y
  invFun g := ⟨lift t g, lift_fst _ _⟩
  left_inv e := Subtype.ext (CartesianMonoidalCategory.hom_ext _ _
    (by rw [lift_fst, e.2]) (by rw [lift_snd]))
  right_inv g := lift_snd _ _

/-- The frames of the trivial `𝔾_m`-torsor `X × 𝔾_m ⟶ X`: a lift `e` of `t : T ⟶ X` is
`ψ_e : 𝒪_T ≅ 𝒪_T ≅ t^*𝒪_X`, multiplication by the unit `e ≫ snd ∈ μ_0(T)` followed by
`pullbackUnitIso⁻¹`, recorded by its frame `ψ_e⁻¹ = pullbackUnitIso ≫ (· (e ≫ snd)⁻¹)`. -/
noncomputable def gmFrame (X : Over (Spec (.of ℚ))) {T : Over (Spec (.of ℚ))} (t : T ⟶ X) :
    {e : T ⟶ X ⊗ gmQ // e ≫ fst X gmQ = t} ≃
      ((Scheme.Modules.pullback t.left).obj (oT X.left) ≅ oT T.left) :=
  (fstLiftEquiv t).trans <| (muZeroEquiv T).trans <| (Equiv.inv _).trans <|
    (autEquiv T.left).symm.trans (isoPrecomp (Scheme.Modules.pullbackUnitIso t.left))

theorem gmFrame_hom (X : Over (Spec (.of ℚ))) {T : Over (Spec (.of ℚ))} (t : T ⟶ X)
    (e : {e : T ⟶ X ⊗ gmQ // e ≫ fst X gmQ = t}) :
    (gmFrame X t e).hom = (Scheme.Modules.pullbackUnitIso t.left).hom ≫
      mulBy (↑(muZeroEquiv T (e.1 ≫ snd X gmQ))⁻¹ : Γ(T.left, ⊤)) :=
  rfl

theorem gmFrame_inv (X : Over (Spec (.of ℚ))) {T : Over (Spec (.of ℚ))} (t : T ⟶ X)
    (e : {e : T ⟶ X ⊗ gmQ // e ≫ fst X gmQ = t}) :
    (gmFrame X t e).inv = mulBy (↑(muZeroEquiv T (e.1 ≫ snd X gmQ))⁻¹⁻¹ : Γ(T.left, ⊤)) ≫
      (Scheme.Modules.pullbackUnitIso t.left).inv :=
  rfl

/-- The library's `Scheme.Modules.mulBy` is the local `mulBy`. -/
theorem mulBy_eq {T : Scheme.{u}} (r : Γ(T, ⊤)) : Scheme.Modules.mulBy r = mulBy r := rfl

/-- `μ_0(T) ≃ Γ(T, 𝒪_T)ˣ` is natural in `T`. -/
theorem muZeroEquiv_comp {S : Scheme.{u}} {T T' : Over S} (φ : T' ⟶ T)
    (y : T ⟶ (GroupScheme.mu S 0).X) :
    muZeroEquiv T' (φ ≫ y) = Units.map φ.left.appTop.hom.toMonoidHom (muZeroEquiv T y) :=
  Units.ext rfl

/-- The frame of `w g` is the frame of `w` followed by multiplication by `g⁻¹`, i.e.
`ψ_{w g} = ψ_w ∘ (· g)`. -/
theorem gmFrame_act (X : Over (Spec (.of ℚ))) {T : Over (Spec (.of ℚ))} (t : T ⟶ X)
    (w v : {e : T ⟶ X ⊗ gmQ // e ≫ fst X gmQ = t}) (g : T ⟶ gmQ)
    (hv : v.1 ≫ snd X gmQ = (w.1 ≫ snd X gmQ) * g) :
    (gmFrame X t v).inv ≫ (gmFrame X t w).hom = mulBy (muZeroEquiv T g : Γ(T.left, ⊤)) := by
  rw [gmFrame_inv, gmFrame_hom, Category.assoc, Iso.inv_hom_id_assoc, mulBy_mul, inv_inv, hv,
    muZeroEquiv_mul, ← Units.val_mul, mul_comm (muZeroEquiv T _), mul_inv_cancel_right]

/-- Degenerate witness: the Poincaré biextension of the zero-dimensional abelian varieties
`B = A = Spec ℚ`, with Poincaré sheaf `P = 𝒪` on `B × A ≅ Spec ℚ` (`χ = 1`): the trivial
biextension `W = (B × A) × 𝔾_m`, fppf topology, a lift `(t, g)` framing `t^*𝒪 ≅ 𝒪_T` by
`pullbackUnitIso` and multiplication by the unit `g⁻¹ ∈ 𝔾_m(T) = Γ(T, 𝒪_T)ˣ`.
Catalogue: nt-con-poincar-biextension. -/
noncomputable def biextPoint :
    PoincareBiextension ptQ ptQ (SheafOfModules.unit (ptQ ⊗ ptQ).left.ringCatSheaf) where
  isPoincare := Scheme.Modules.isPoincare_unit_ptQ
  biext := Biextension.trivial ptQ ptQ gmQ _ (flatCover_fst_gmQ _)
  frame t := gmFrame (ptQ ⊗ ptQ) t
  frame_comp h t e := by
    show (Scheme.Modules.pullbackUnitIso (h ≫ t).left).hom ≫
        mulBy ↑(muZeroEquiv _ ((h ≫ e.1) ≫ snd _ gmQ))⁻¹ =
      _ ≫ (Scheme.Modules.pullback h.left).map ((Scheme.Modules.pullbackUnitIso t.left).hom ≫
        mulBy ↑(muZeroEquiv _ (e.1 ≫ snd _ gmQ))⁻¹) ≫ _
    have hu : (muZeroEquiv _ ((h ≫ e.1) ≫ snd (ptQ ⊗ ptQ) gmQ))⁻¹ =
        Units.map h.left.appTop.hom.toMonoidHom (muZeroEquiv _ (e.1 ≫ snd (ptQ ⊗ ptQ) gmQ))⁻¹ :=
      (congrArg (·⁻¹) ((congrArg (muZeroEquiv _) (Category.assoc h e.1 _)).trans
        (muZeroEquiv_comp h (e.1 ≫ snd _ _)))).trans (map_inv _ _).symm
    rw [hu]
    exact frame_comp_aux h.left t.left _
  frame_act t w v g hv := by
    have H : v.1 ≫ snd (ptQ ⊗ ptQ) gmQ = (w.1 ≫ snd (ptQ ⊗ ptQ) gmQ) * g :=
      (congrArg (· ≫ snd (ptQ ⊗ ptQ) gmQ) (hv.trans (Biextension.lift_trivialAct w.1 g))).trans
        (lift_snd _ _)
    rw [mulBy_eq]
    exact gmFrame_act _ t w v g H

end PoincarePt

open PointQ in
/-- Dimension zero: `𝒪` on `Spec ℚ × Spec ℚ` has a Poincaré biextension (`PoincarePt.biextPoint`).
Catalogue: nt-con-poincar-biextension (degenerate: `B = A = Spec ℚ`). -/
theorem PoincareBiextension.nonempty_ptQ :
    Nonempty (PoincareBiextension ptQ ptQ (SheafOfModules.unit (ptQ ⊗ ptQ).left.ringCatSheaf)) :=
  ⟨PoincarePt.biextPoint⟩

end AlgebraicGeometry

