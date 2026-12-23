import Canon.AltlandZirnbauer.SymmetryClass
import Canon.Lemmas.AltlandZirnbauer.SymmetryClass
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Data.Matrix.Basic
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for the symmetry classes

Model extensions of every subgroup for every pair of signs, the squares of their lifts, the
values of the table, and extensions that are not isomorphic; the ten labels correspond bijectively
to the classes, the squares classify extensions, and an extension with an antiunitary element is
never commutative.  The symmetries of a class are turned into Kitaev's Clifford generators on the
mode space, whose signature is the degree of the class.  An electron of spin `1/2` has the class
AII.
-/

noncomputable section

namespace AltlandZirnbauer.Sanity

/-- The group is a Klein four-group in Mathlib's sense. -/
theorem isKleinFour_kleinGroup : IsKleinFour KleinGroup where
  card_four := by simp [KleinGroup]
  exponent_two := by
    refine Nat.dvd_antisymm (Monoid.exponent_dvd_of_forall_pow_eq_one (by decide)) ?_
    have h := Monoid.order_dvd_exponent timeReversal
    rwa [orderOf_eq_prime (p := 2) (by decide) (by decide)] at h

/-- The sign cocycle of the model extension with `T² = a` and `C² = b`. -/
def modelSign (a b : ℤˣ) (g h : KleinGroup) : ℤˣ :=
  (if g.1 * g.2 = -1 ∧ h.1 * h.2 = -1 then a else 1) * (if g.2 = -1 ∧ h.2 = -1 then b else 1)

theorem modelSign_cocycle (a b : ℤˣ) (g h k : KleinGroup) :
    modelSign a b g h * modelSign a b (g * h) k = modelSign a b h k * modelSign a b g (h * k) := by
  rcases g with ⟨g₁, g₂⟩; rcases h with ⟨h₁, h₂⟩; rcases k with ⟨k₁, k₂⟩
  revert a b g₁ g₂ h₁ h₂ k₁ k₂
  decide

/-- The underlying set of a model extension: a group element and a phase. -/
@[ext]
structure Model (A : Subgroup KleinGroup) (a b : ℤˣ) where
  base : A
  phase : Circle

variable {A : Subgroup KleinGroup} {a b : ℤˣ}

instance : One (Model A a b) := ⟨⟨1, 1⟩⟩

instance : Mul (Model A a b) :=
  ⟨fun x y => ⟨x.base * y.base,
    x.phase * signAct (x.base : KleinGroup).1 y.phase * signCircle (modelSign a b x.base y.base)⟩⟩

@[simp] theorem one_base : (1 : Model A a b).base = 1 := rfl

@[simp] theorem one_phase : (1 : Model A a b).phase = 1 := rfl

@[simp] theorem mul_base (x y : Model A a b) : (x * y).base = x.base * y.base := rfl

theorem mul_phase (x y : Model A a b) : (x * y).phase =
    x.phase * signAct (x.base : KleinGroup).1 y.phase *
      signCircle (modelSign a b x.base y.base) := rfl

theorem signAct_mul (s : ℤˣ) (z w : Circle) : signAct s (z * w) = signAct s z * signAct s w :=
  mul_zpow z w (s : ℤ)

theorem signAct_inv (s : ℤˣ) (z : Circle) : signAct s z⁻¹ = (signAct s z)⁻¹ :=
  inv_zpow z (s : ℤ)

theorem signAct_signCircle (s t : ℤˣ) : signAct s (signCircle t) = signCircle t := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp [signAct]
  · rcases Int.units_eq_one_or t with rfl | rfl <;> simp [signAct, signCircle]

theorem signAct_signAct (s t : ℤˣ) (z : Circle) : signAct s (signAct t z) = signAct (s * t) z := by
  simp only [signAct, Units.val_mul, ← zpow_mul, mul_comm]

theorem modelSign_one_left (g : KleinGroup) : modelSign a b 1 g = 1 := by
  simp [modelSign]

theorem modelSign_one_right (g : KleinGroup) : modelSign a b g 1 = 1 := by
  simp [modelSign]

instance : Inv (Model A a b) :=
  ⟨fun x => ⟨x.base⁻¹, signAct (x.base : KleinGroup).1⁻¹
    (x.phase⁻¹ * (signCircle (modelSign a b (x.base⁻¹ : A) x.base))⁻¹)⟩⟩

instance : Group (Model A a b) :=
  Group.ofLeftAxioms
    (fun x y z => by
      refine Model.ext (mul_assoc _ _ _) ?_
      have h : signCircle (modelSign a b x.base y.base) *
            signCircle (modelSign a b ((x.base : KleinGroup) * y.base) z.base) =
          signCircle (modelSign a b y.base z.base) *
            signCircle (modelSign a b x.base ((y.base : KleinGroup) * z.base)) := by
        rw [← map_mul, ← map_mul, modelSign_cocycle]
      simp only [mul_base, mul_phase, Subgroup.coe_mul, Prod.fst_mul, signAct_mul,
        signAct_signCircle, signAct_signAct]
      calc _ = x.phase * signAct (x.base : KleinGroup).1 y.phase *
            signAct ((x.base : KleinGroup).1 * (y.base : KleinGroup).1) z.phase *
            (signCircle (modelSign a b x.base y.base) *
              signCircle (modelSign a b ((x.base : KleinGroup) * y.base) z.base)) := by ac_rfl
        _ = _ := by rw [h]; ac_rfl)
    (fun x => by
      refine Model.ext (one_mul _) ?_
      simp [mul_phase, modelSign_one_left, signAct])
    (fun x => by
      refine Model.ext (inv_mul_cancel _) ?_
      rw [mul_phase]
      change signAct (x.base : KleinGroup).1⁻¹ _ * signAct ((x.base⁻¹ : A) : KleinGroup).1 _ *
        signCircle (modelSign a b (x.base⁻¹ : A) x.base) = 1
      simp only [Subgroup.coe_inv, Prod.fst_inv, Int.units_inv_eq_self, signAct_mul, signAct_inv,
        signAct_signCircle]
      rw [mul_right_comm (signAct _ x.phase)⁻¹, inv_mul_cancel, one_mul, inv_mul_cancel])

theorem Model.inv_base (x : Model A a b) : x⁻¹.base = x.base⁻¹ := rfl

/-- The projection of a model extension. -/
def Model.proj : Model A a b →* A where
  toFun := Model.base
  map_one' := one_base
  map_mul' := mul_base

/-- The inclusion of the circle in a model extension. -/
def Model.incl : Circle →* Model A a b where
  toFun z := ⟨1, z⟩
  map_one' := by ext <;> simp
  map_mul' z w := by
    refine Model.ext ?_ ?_
    · simp
    · simp [mul_phase, modelSign_one_left, signAct]

@[simp] theorem incl_base (z : Circle) : (Model.incl z : Model A a b).base = 1 := rfl

@[simp] theorem incl_phase (z : Circle) : (Model.incl z : Model A a b).phase = z := rfl

@[simp] theorem proj_apply (x : Model A a b) : Model.proj x = x.base := rfl

theorem mul_phase_incl (x : Model A a b) (z : Circle) :
    (x * Model.incl z).phase = x.phase * signAct (x.base : KleinGroup).1 z := by
  simp [mul_phase, modelSign_one_right]

/-- The model twisted extension with `T² = a` and `C² = b`. -/
def model (A : Subgroup KleinGroup) (a b : ℤˣ) : TwistedExtension (restrictedSign A) where
  carrier := Model A a b
  ext :=
    { inl := Model.incl
      rightHom := Model.proj
      inl_injective := fun z w h => by simpa using congrArg Model.phase h
      range_inl_eq_ker_rightHom := by
        ext x
        constructor
        · rintro ⟨z, rfl⟩; simp [MonoidHom.mem_ker]
        · intro h
          rw [MonoidHom.mem_ker, proj_apply] at h
          exact ⟨x.phase, Model.ext (by simp [h]) (by simp)⟩
      rightHom_surjective := fun g => ⟨⟨g, 1⟩, proj_apply _⟩ }
  conj_inl e z := by
    rw [mul_inv_eq_iff_eq_mul]
    refine Model.ext ?_ ?_
    · show e.base * 1 = 1 * e.base
      rw [mul_one, one_mul]
    · rw [mul_phase_incl]
      simp [mul_phase, Model.incl, Model.proj, modelSign_one_left, signAct, mul_comm]

theorem model_hasLiftSquare (A : Subgroup KleinGroup) (a b : ℤˣ) (g : A)
    (hg : (g : KleinGroup).1 = -1) :
    (model A a b).HasLiftSquare g (modelSign a b g g) := by
  intro (x : Model A a b) (hx : Model.proj x = g)
  rw [proj_apply] at hx
  subst hx
  have hsq : x.base * x.base = 1 := Subtype.ext (Prod.ext
    (by simp [Int.units_mul_self]) (by simp [Int.units_mul_self]))
  show x * x = Model.incl _
  refine Model.ext (by simp [hsq]) ?_
  rw [mul_phase, hg]
  simp [signAct]

theorem timeReversal_square (A : Subgroup KleinGroup) (a b : ℤˣ) (g : A)
    (hg : (g : KleinGroup) = timeReversal) : (model A a b).HasLiftSquare g a := by
  simpa [modelSign, hg, timeReversal] using model_hasLiftSquare A a b g (by simp [hg, timeReversal])

theorem particleHole_square (A : Subgroup KleinGroup) (a b : ℤˣ) (g : A)
    (hg : (g : KleinGroup) = particleHole) : (model A a b).HasLiftSquare g b := by
  simpa [modelSign, hg, particleHole] using model_hasLiftSquare A a b g (by simp [hg, particleHole])

theorem signCircle_neg_one : (signCircle (-1) : ℂ) = -1 := by simp [signCircle]

theorem signCircle_injective : Function.Injective signCircle := by
  intro s t h
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
    simp_all [signCircle]
  all_goals
    have := congrArg (fun z : Circle => (z : ℂ)) h
    norm_num at this

theorem liftSquare_unique {B : Type*} [Group B] {φ : B →* ℤˣ} (τ : TwistedExtension φ) (g : B)
    {ε η : ℤˣ} (h : τ.HasLiftSquare g ε) (h' : τ.HasLiftSquare g η) : ε = η := by
  obtain ⟨e, he⟩ := τ.ext.rightHom_surjective g
  exact signCircle_injective (τ.ext.inl_injective ((h e he).symm.trans (h' e he)))

theorem iso_hasLiftSquare {B : Type*} [Group B] {φ : B →* ℤˣ} {τ τ' : TwistedExtension φ}
    (h : τ.Iso τ') {g : B} {ε : ℤˣ} (hs : τ.HasLiftSquare g ε) : τ'.HasLiftSquare g ε := by
  obtain ⟨f⟩ := h
  intro e he
  obtain ⟨x, rfl⟩ := f.surjective e
  rw [← map_mul, hs x (by rw [← f.rightHom_map x]; exact he)]
  exact f.map_inl _

/-- Isomorphic extensions of the Klein group have the same lift squares at each element. -/
theorem iso_hasLiftSquare_klein (τ τ' : TwistedExtension (restrictedSign ⊤)) (h : τ.Iso τ')
    (g : (⊤ : Subgroup KleinGroup)) (ε : ℤˣ) (hs : τ.HasLiftSquare g ε) :
    τ'.HasLiftSquare g ε :=
  iso_hasLiftSquare h hs

/-- Where the circle is central, two lifts commute up to the same phase in isomorphic extensions. -/
theorem iso_commutator {B : Type} [Group B] {τ τ' : TwistedExtension (1 : B →* ℤˣ)}
    (h : τ.Iso τ') {x y : τ.carrier} {x' y' : τ'.carrier}
    (hx : τ'.ext.rightHom x' = τ.ext.rightHom x) (hy : τ'.ext.rightHom y' = τ.ext.rightHom y)
    {z : Circle} (hz : x * y = τ.ext.inl z * (y * x)) : x' * y' = τ'.ext.inl z * (y' * x') := by
  obtain ⟨f⟩ := h
  have hc (e : τ'.carrier) (c : Circle) : Commute e (τ'.ext.inl c) :=
    show _ * _ = _ by simpa [signAct, mul_inv_eq_iff_eq_mul] using τ'.conj_inl e c
  have key {u : τ.carrier} {u' : τ'.carrier} (hu : τ'.ext.rightHom u' = τ.ext.rightHom u) :
      ∃ c, u' = τ'.ext.inl c * f u := by
    have h : u' * (f u)⁻¹ ∈ τ'.ext.rightHom.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hu, f.rightHom_map, mul_inv_cancel]
    obtain ⟨c, hc⟩ := τ'.ext.range_inl_eq_ker_rightHom ▸ h
    exact ⟨c, by rw [hc, inv_mul_cancel_right]⟩
  obtain ⟨a, rfl⟩ := key hx
  obtain ⟨b, rfl⟩ := key hy
  rw [(hc _ _).mul_mul_mul_comm, (hc _ _).mul_mul_mul_comm, ← map_mul f, hz, map_mul f,
    f.map_inl, ← map_mul f, ← mul_assoc, ← mul_assoc (τ'.ext.inl z)]
  simp only [← map_mul τ'.ext.inl, mul_comm]

theorem model_iso_refl (A : Subgroup KleinGroup) (a b : ℤˣ) : (model A a b).Iso (model A a b) :=
  ⟨.refl _⟩

/-- The two extensions over time reversal with opposite squares are not isomorphic. -/
theorem model_not_iso :
    ¬ (model ⊤ 1 1).Iso (model ⊤ (-1) 1) := by
  intro h
  have h₁ := timeReversal_square ⊤ 1 1 ⟨timeReversal, trivial⟩ rfl
  exact absurd (liftSquare_unique _ _ (iso_hasLiftSquare h h₁)
    (timeReversal_square ⊤ (-1) 1 ⟨timeReversal, trivial⟩ rfl)) (by decide)

/-- Two extensions of one subgroup define the same class exactly when they are isomorphic. -/
theorem mk_eq_mk_iff {A : Subgroup KleinGroup} (τ τ' : TwistedExtension (restrictedSign A)) :
    SymmetryClass.mk A τ = SymmetryClass.mk A τ' ↔ τ.Iso τ' :=
  ⟨fun h => Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.1 h).2),
    fun h => congrArg (Sigma.mk A) (Quotient.sound h)⟩

/-- Every class is the class of an extension. -/
theorem exists_mk_eq (x : SymmetryClass) :
    ∃ (A : Subgroup KleinGroup) (τ : TwistedExtension (restrictedSign A)),
      SymmetryClass.mk A τ = x := by
  obtain ⟨A, q⟩ := x
  induction q using Quotient.inductionOn with | h τ => exact ⟨A, τ, rfl⟩

theorem model_classes_ne :
    SymmetryClass.mk ⊤ (model ⊤ 1 1) ≠ SymmetryClass.mk ⊤ (model ⊤ (-1) 1) := fun h =>
  model_not_iso (Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.1 h).2))

/-- The classes CI and DIII are different, although exchanging time reversal and particle-hole
conjugation identifies their extended groups. -/
theorem model_classes_ne_of_mulEquiv :
    SymmetryClass.mk ⊤ (model ⊤ 1 (-1)) ≠ SymmetryClass.mk ⊤ (model ⊤ (-1) 1) := by
  intro h
  have h₁ := iso_hasLiftSquare (Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.1 h).2))
    (timeReversal_square ⊤ 1 (-1) ⟨timeReversal, trivial⟩ rfl)
  exact absurd (liftSquare_unique _ _ h₁
    (timeReversal_square ⊤ (-1) 1 ⟨timeReversal, trivial⟩ rfl)) (by decide)

theorem classes_of_other_subgroups_ne :
    SymmetryClass.mk ⊥ (model ⊥ 1 1) ≠ SymmetryClass.mk ⊤ (model ⊤ 1 1) := fun h =>
  absurd ((Sigma.mk.inj_iff.1 h).1.symm ▸ Subgroup.mem_top timeReversal) (by
    simp [Subgroup.mem_bot, timeReversal, Prod.ext_iff])

/-- A twisted extension is not central: a phase fails to commute with an antiunitary lift. -/
theorem model_not_central {B : Type} [Group B] {φ : B →* ℤˣ} (τ : TwistedExtension φ)
    (e : τ.carrier) (he : φ (τ.ext.rightHom e) = -1) (z : Circle) :
    e * τ.ext.inl z * e⁻¹ = τ.ext.inl z⁻¹ := by
  rw [τ.conj_inl e z, he]
  simp [signAct]

theorem unitary_lift_commutes {B : Type*} [Group B] {φ : B →* ℤˣ} (τ : TwistedExtension φ)
    (e : τ.carrier) (he : φ (τ.ext.rightHom e) = 1) (z : Circle) :
    e * τ.ext.inl z * e⁻¹ = τ.ext.inl z := by
  rw [τ.conj_inl e z, he]
  simp [signAct]

theorem kleinGroup_generators : timeReversal * particleHole = chiral ∧
    antiunitarySign timeReversal = -1 ∧ antiunitarySign particleHole = -1 ∧
    antiunitarySign chiral = 1 ∧ hamiltonianSign timeReversal = 1 ∧
    hamiltonianSign particleHole = -1 ∧ hamiltonianSign chiral = -1 := by
  decide

theorem kleinGroup_card : Nat.card KleinGroup = 4 := by
  rw [Nat.card_eq_fintype_card]; rfl

theorem timeReversalSquare_table :
    CartanLabel.timeReversalSquare (.real .AI) = some 1 ∧
    CartanLabel.timeReversalSquare (.real .BDI) = some 1 ∧
    CartanLabel.timeReversalSquare (.real .CI) = some 1 ∧
    CartanLabel.timeReversalSquare (.real .AII) = some (-1) ∧
    CartanLabel.timeReversalSquare (.real .DIII) = some (-1) ∧
    CartanLabel.timeReversalSquare (.real .CII) = some (-1) ∧
    CartanLabel.timeReversalSquare .A = none ∧ CartanLabel.timeReversalSquare .AIII = none ∧
    CartanLabel.timeReversalSquare (.real .D) = none ∧
    CartanLabel.timeReversalSquare (.real .C) = none := by
  decide

theorem particleHoleSquare_table :
    CartanLabel.particleHoleSquare (.real .D) = some 1 ∧
    CartanLabel.particleHoleSquare (.real .BDI) = some 1 ∧
    CartanLabel.particleHoleSquare (.real .DIII) = some 1 ∧
    CartanLabel.particleHoleSquare (.real .C) = some (-1) ∧
    CartanLabel.particleHoleSquare (.real .CI) = some (-1) ∧
    CartanLabel.particleHoleSquare (.real .CII) = some (-1) ∧
    CartanLabel.particleHoleSquare .A = none ∧ CartanLabel.particleHoleSquare .AIII = none ∧
    CartanLabel.particleHoleSquare (.real .AI) = none ∧
    CartanLabel.particleHoleSquare (.real .AII) = none := by
  decide

theorem degree_table :
    CartanLabel.degree (.real .AI) = .inl 0 ∧ CartanLabel.degree (.real .BDI) = .inl 1 ∧
    CartanLabel.degree (.real .D) = .inl 2 ∧ CartanLabel.degree (.real .DIII) = .inl 3 ∧
    CartanLabel.degree (.real .AII) = .inl 4 ∧ CartanLabel.degree (.real .CII) = .inl 5 ∧
    CartanLabel.degree (.real .C) = .inl 6 ∧ CartanLabel.degree (.real .CI) = .inl 7 ∧
    CartanLabel.degree .A = .inr 0 ∧ CartanLabel.degree .AIII = .inr 1 := by
  decide

theorem degree_bijective : Function.Bijective CartanLabel.degree := by
  decide

theorem realLabel_card : Fintype.card RealLabel = 8 := rfl

theorem cartanLabel_card : Fintype.card CartanLabel = 10 := rfl

/-- On a subgroup `φ` is still `-1` at time reversal. -/
theorem restrictedSign_timeReversal : restrictedSign ⊤ ⟨timeReversal, trivial⟩ = -1 := rfl

theorem mem_zpowers_klein (g h : KleinGroup) :
    h ∈ Subgroup.zpowers g ↔ h = 1 ∨ h = g := by
  have hg : g * g = 1 := Prod.ext (Int.units_mul_self g.1) (Int.units_mul_self g.2)
  constructor
  · rintro ⟨n, rfl⟩
    obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' n
    · exact .inl (by simp [zpow_mul, pow_two, hg])
    · exact .inr (by simp [zpow_add, zpow_mul, pow_two, hg])
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact Subgroup.mem_zpowers _

theorem mem_symmetries (L : CartanLabel) :
    (timeReversal ∈ L.symmetries ↔ L.timeReversalSquare.isSome) ∧
    (particleHole ∈ L.symmetries ↔ L.particleHoleSquare.isSome) := by
  rcases L with - | - | r <;> (try cases r) <;>
    simp [CartanLabel.symmetries, CartanLabel.timeReversalSquare, CartanLabel.particleHoleSquare,
      mem_zpowers_klein, timeReversal, particleHole, chiral, Prod.ext_iff]

theorem symmetries_aiii : chiral ∈ CartanLabel.symmetries .AIII ∧
    timeReversal ∉ CartanLabel.symmetries .AIII := by
  refine ⟨Subgroup.mem_zpowers _, fun h => ?_⟩
  have := (mem_symmetries .AIII).1.1 h
  simp [CartanLabel.timeReversalSquare] at this

theorem model_describes (L : CartanLabel) :
    L.Describes L.symmetries
      (model L.symmetries (L.timeReversalSquare.getD 1) (L.particleHoleSquare.getD 1)) := by
  refine ⟨rfl, fun g ε hε hg => ?_, fun g ε hε hg => ?_⟩
  · have h := timeReversal_square L.symmetries (L.timeReversalSquare.getD 1)
      (L.particleHoleSquare.getD 1) g hg
    rwa [Option.mem_def.1 hε, Option.getD_some] at h ⊢
  · have h := particleHole_square L.symmetries (L.timeReversalSquare.getD 1)
      (L.particleHoleSquare.getD 1) g hg
    rwa [Option.mem_def.1 hε, Option.getD_some] at h ⊢

theorem not_describes_wrong_sign :
    ¬ CartanLabel.Describes (.real .DIII) ⊤ (model ⊤ 1 1) := fun h =>
  absurd (liftSquare_unique _ _
    (h.2.1 ⟨timeReversal, trivial⟩ (-1) rfl rfl)
    (timeReversal_square ⊤ 1 1 ⟨timeReversal, trivial⟩ rfl)) (by decide)

theorem not_describes_wrong_chargeSign :
    ¬ CartanLabel.Describes (.real .CII) ⊤ (model ⊤ (-1) 1) := fun h =>
  absurd (liftSquare_unique _ _
    (h.2.2 ⟨particleHole, trivial⟩ (-1) rfl rfl)
    (particleHole_square ⊤ (-1) 1 ⟨particleHole, trivial⟩ rfl)) (by decide)

theorem not_describes_wrong_subgroup :
    ¬ CartanLabel.Describes .A ⊤ (model ⊤ 1 1) := fun h =>
  absurd (h.1 ▸ Subgroup.mem_top timeReversal : timeReversal ∈ CartanLabel.symmetries .A) (by
    simp [CartanLabel.symmetries, timeReversal, Prod.ext_iff])

/-- Every twisted extension of every subgroup has exactly one label. -/
theorem existsUnique_describes (A : Subgroup KleinGroup)
    (τ : TwistedExtension (restrictedSign A)) : ∃! L : CartanLabel, L.Describes A τ :=
  CartanLabel.existsUnique_describes τ

/-- An extension with an antiunitary element is never commutative, so the direct product of the
circle with a group on which `φ ≠ 1` is no twisted extension. -/
theorem not_commutative_of_antiunitary {B : Type} [Group B] {φ : B →* ℤˣ}
    (τ : TwistedExtension φ) (g : B) (hg : φ g = -1) :
    ∃ x y : τ.carrier, x * y ≠ y * x := by
  obtain ⟨e, he⟩ := τ.ext.rightHom_surjective g
  refine ⟨e, τ.ext.inl (Circle.exp (Real.pi / 2)), fun h => ?_⟩
  have hc := τ.conj_inl e (Circle.exp (Real.pi / 2))
  rw [h, mul_inv_cancel_right, he, hg] at hc
  have hz := congrArg (fun z : Circle => (z : ℂ).im) (τ.ext.inl_injective hc)
  simp [signAct, Circle.coe_exp, Complex.exp_mul_I] at hz
  norm_num at hz

/-- The class of a label: its subgroup with the model extension having its squares. -/
def labelClass (L : CartanLabel) : SymmetryClass :=
  SymmetryClass.mk L.symmetries
    (model L.symmetries (L.timeReversalSquare.getD 1) (L.particleHoleSquare.getD 1))

/-- The ten labels correspond one to one to the symmetry classes. -/
theorem labelClass_bijective : Function.Bijective labelClass := by
  refine ⟨fun L L' h => ?_, ?_⟩
  · have key : ∀ {A A' : Subgroup KleinGroup} {τ : TwistedExtension (restrictedSign A)}
        {τ' : TwistedExtension (restrictedSign A')}, L.Describes A τ → L'.Describes A' τ' →
        SymmetryClass.mk A τ = SymmetryClass.mk A' τ' → L = L' := by
      intro A A' τ τ' h₁ h₂ he
      obtain rfl : A = A' := congrArg Sigma.fst he
      have hi : τ.Iso τ' := Quotient.exact (eq_of_heq (Sigma.mk.inj_iff.1 he).2)
      exact (CartanLabel.existsUnique_describes τ').unique (h₁.of_iso hi) h₂
    exact key (model_describes L) (model_describes L') h
  · rintro ⟨A, q⟩
    induction q using Quotient.inductionOn with | h τ => ?_
    obtain ⟨L, hL, -⟩ := CartanLabel.existsUnique_describes τ
    obtain rfl := hL.1
    exact ⟨L, congrArg (Sigma.mk _) (Quotient.sound
      (CartanLabel.iso_of_describes (model_describes L) hL))⟩

/-- There are exactly ten symmetry classes. -/
theorem symmetryClass_card : Nat.card SymmetryClass = 10 := by
  rw [← Nat.card_congr (Equiv.ofBijective _ labelClass_bijective), Nat.card_eq_fintype_card,
    cartanLabel_card]

/-- The squares classify the extensions: two twisted extensions of the same subgroup are
isomorphic exactly when one label describes both. -/
theorem iso_iff_same_label {A : Subgroup KleinGroup}
    (τ τ' : TwistedExtension (restrictedSign A)) :
    τ.Iso τ' ↔ ∃ L : CartanLabel, L.Describes A τ ∧ L.Describes A τ' := by
  refine ⟨fun h => ?_, fun ⟨L, h, h'⟩ => CartanLabel.iso_of_describes h h'⟩
  obtain ⟨L, hL, -⟩ := CartanLabel.existsUnique_describes τ
  exact ⟨L, hL, hL.of_iso h⟩

/-- The squares of the Clifford generators that anticommute with the Hamiltonian on the real mode
space of a class with `T² = a` and `C² = b`: they are `C, iC, iTC`, or `C, iC`, or, when the
Hamiltonian only commutes with `i` and `T`, the operators `i, T, iT` and a rotation on two copies
(`clifford_bdg`, `clifford_insulator`). -/
def generatorSquares : Option ℤˣ → Option ℤˣ → List ℤˣ
  | some a, some b => [b, b, -(a * b)]
  | none, some b => [b, b]
  | some a, none => [-1, a, a, -1]
  | none, none => []

/-- The number of positive generators minus the number of negative ones, modulo eight. -/
def cliffordIndex (a b : Option ℤˣ) : ZMod 8 :=
  ((generatorSquares a b).map fun e => ((e : ℤ) : ZMod 8)).sum

/-- The degree of a real class is the signature of the Clifford generators of its symmetries. -/
theorem degree_eq_cliffordIndex (r : RealLabel) :
    (CartanLabel.real r).degree = .inl (cliffordIndex (CartanLabel.real r).timeReversalSquare
      (CartanLabel.real r).particleHoleSquare) := by
  cases r <;> decide

/-- The degree of a complex class counts its one possible generator, the chiral symmetry. -/
theorem degree_complex :
    (chiral ∉ CartanLabel.symmetries .A ∧ CartanLabel.degree .A = .inr 0) ∧
    (chiral ∈ CartanLabel.symmetries .AIII ∧ CartanLabel.degree .AIII = .inr 1) := by
  refine ⟨⟨fun h => ?_, by decide⟩, Subgroup.mem_zpowers _, by decide⟩
  simp [CartanLabel.symmetries, chiral, Prod.ext_iff] at h

/-- The type `s` of a real class in the table (9.25) of Freed and Hopkins, whose division algebra
is the one of the Clifford algebra with `|s|` generators of square the sign of `s`. -/
def realType : RealLabel → ℤ
  | .D => 0
  | .DIII => -1
  | .AII => -2
  | .CII => -3
  | .C => 4
  | .CI => 3
  | .AI => 2
  | .BDI => 1

/-- The eight labels carry the page's eight types mod eight; Kitaev's index is `2 - s`, so the
signature of the generators of a class is two less the type. -/
theorem realType_table (r : RealLabel) :
    Function.Bijective (fun r => (realType r : ZMod 8)) ∧
    (CartanLabel.real r).degree = .inl (2 - (realType r : ZMod 8)) ∧
    cliffordIndex (CartanLabel.real r).timeReversalSquare
      (CartanLabel.real r).particleHoleSquare = 2 - (realType r : ZMod 8) := by
  refine ⟨by decide, ?_, ?_⟩ <;> cases r <;> decide

/-- The columns of the same table: no time reversal for the types `0` and `4`, otherwise its square
is the sign of `s`; the internal group is `{±1}`, `T` or `SU₂` (particle-hole square `+1`, none or
`-1`) as `|s| ≤ 1`, `|s| = 2` or `|s| ≥ 3`. -/
theorem realType_columns (r : RealLabel) :
    (CartanLabel.real r).timeReversalSquare =
      (if |realType r| % 4 = 0 then none else if 0 < realType r then some 1 else some (-1)) ∧
    (CartanLabel.real r).particleHoleSquare =
      (if |realType r| ≤ 1 then some 1 else if |realType r| = 2 then none else some (-1)) := by
  cases r <;> decide

section Clifford

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- With `T² = a` and `C² = b`, commuting, the operators `C, iC, iTC` square to `b, b, -ab`,
anticommute, and an additive `X` anticommutes with all three exactly when it is complex linear,
commutes with `T` and anticommutes with `C`, as a Hamiltonian does. -/
theorem clifford_bdg (T C : V →ₛₗ[starRingEnd ℂ] V) {a b : ℤˣ}
    (hT : ∀ v, T (T v) = ((a : ℤ) : ℂ) • v) (hC : ∀ v, C (C v) = ((b : ℤ) : ℂ) • v)
    (hTC : ∀ v, T (C v) = C (T v)) (X : V →+ V) :
    let e₂ := fun v => Complex.I • C v
    let e₃ := fun v => Complex.I • T (C v)
    (∀ v, e₂ (e₂ v) = ((b : ℤ) : ℂ) • v ∧ e₃ (e₃ v) = ((-(a * b) : ℤˣ) : ℤ) • v ∧
      C (e₂ v) = -e₂ (C v) ∧ C (e₃ v) = -e₃ (C v) ∧ e₂ (e₃ v) = -e₃ (e₂ v)) ∧
    ((∀ v, X (C v) = -C (X v) ∧ X (e₂ v) = -e₂ (X v) ∧ X (e₃ v) = -e₃ (X v)) ↔
      ∀ v, X (Complex.I • v) = Complex.I • X v ∧ X (T v) = T (X v) ∧ X (C v) = -C (X v)) := by
  have hCI : ∀ v, C (Complex.I • v) = -(Complex.I • C v) := fun v => by simp [map_smulₛₗ]
  have hTI : ∀ v, T (Complex.I • v) = -(Complex.I • T v) := fun v => by simp [map_smulₛₗ]
  have hII : ∀ v : V, Complex.I • Complex.I • v = -v := fun v => by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have hCs : Function.Surjective C := fun v =>
    ⟨((b : ℤ) : ℂ) • C v, by
      rcases Int.units_eq_one_or b with rfl | rfl <;> simp [hC]⟩
  refine ⟨fun v => ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨fun h v => ?_, fun h v => ⟨(h v).2.2, ?_, ?_⟩⟩⟩
  · simp [hCI, hII, hC]
  · rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
      simp [hCI, hTI, hII, hTC, hT, hC]
  · simp [hCI]
  · simp [hCI, hTC]
  · simp [hCI, hTI, hII, hTC]
  · have hI : ∀ w, X (Complex.I • w) = Complex.I • X w := fun w => by
      obtain ⟨u, rfl⟩ := hCs w
      rw [(h u).2.1, (h u).1, smul_neg]
    refine ⟨hI v, ?_, (h v).1⟩
    obtain ⟨u, rfl⟩ := hCs v
    have e := (h u).2.2
    rw [hI, ← smul_neg] at e
    have e' := smul_right_injective V Complex.I_ne_zero e
    rw [e', (h u).1, map_neg]
  · rw [(h (C v)).1, (h v).2.2, smul_neg]
  · rw [(h (T (C v))).1, (h (C v)).2.1, (h v).2.2, map_neg, smul_neg]

/-- With `T² = a` and no particle-hole symmetry, the operators `i, T, iT` exchanging two copies
and the rotation `(v, w) ↦ (w, -v)` square to `-1, a, a, -1` and anticommute with `X ⊕ -X` exactly
when `X` commutes with `i` and `T`. -/
theorem clifford_insulator (T : V →ₛₗ[starRingEnd ℂ] V) {a : ℤˣ}
    (hT : ∀ v, T (T v) = ((a : ℤ) : ℂ) • v) (X : V →+ V) :
    let e₁ := fun p : V × V => (Complex.I • p.2, Complex.I • p.1)
    let e₂ := fun p : V × V => (T p.2, T p.1)
    let e₃ := fun p : V × V => (Complex.I • T p.2, Complex.I • T p.1)
    let e₄ := fun p : V × V => (p.2, -p.1)
    let Y := fun p : V × V => (X p.1, -X p.2)
    (∀ p, e₁ (e₁ p) = -p ∧ e₂ (e₂ p) = (a : ℤ) • p ∧ e₃ (e₃ p) = (a : ℤ) • p ∧ e₄ (e₄ p) = -p ∧
      e₁ (e₂ p) = -e₂ (e₁ p) ∧ e₁ (e₃ p) = -e₃ (e₁ p) ∧ e₂ (e₃ p) = -e₃ (e₂ p) ∧
      e₁ (e₄ p) = -e₄ (e₁ p) ∧ e₂ (e₄ p) = -e₄ (e₂ p) ∧ e₃ (e₄ p) = -e₄ (e₃ p)) ∧
    ((∀ p, Y (e₁ p) = -e₁ (Y p) ∧ Y (e₂ p) = -e₂ (Y p) ∧ Y (e₃ p) = -e₃ (Y p) ∧
        Y (e₄ p) = -e₄ (Y p)) ↔
      ∀ v, X (Complex.I • v) = Complex.I • X v ∧ X (T v) = T (X v)) := by
  have hTI : ∀ v, T (Complex.I • v) = -(Complex.I • T v) := fun v => by simp [map_smulₛₗ]
  have hII : ∀ v : V, Complex.I • Complex.I • v = -v := fun v => by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  refine ⟨fun p => ?_, ⟨fun h v => ?_, fun h p => ?_⟩⟩
  · rcases Int.units_eq_one_or a with rfl | rfl <;> simp [Prod.ext_iff, hTI, hII, hT]
  · exact ⟨by simpa using congrArg Prod.fst (h (0, v)).1,
      by simpa using congrArg Prod.fst (h (0, v)).2.1⟩
  · simp [(h _).1, (h _).2]

end Clifford

/-- Kitaev's matrix `Q` of charge conservation on the four Majorana modes of two spins. -/
def chargeMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]

/-- Kitaev's matrix `T` of time reversal on the same modes. -/
def timeMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 0, -1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, -1, 0, 0]

/-- Kitaev's three symmetry types: with `p` negative generators among `T` and `QT` the degree is
`p + 2` in D (none), DIII (`T`) and AII (`T`, `QT`), and `T² = -1` in the last two. -/
theorem kitaev_negative_generators :
    let p₀ : List (Matrix (Fin 4) (Fin 4) ℤ) := []
    let p₁ := [timeMatrix]
    let p₂ := [timeMatrix, chargeMatrix * timeMatrix]
    (∀ e ∈ p₂, e * e = -1) ∧ chargeMatrix * timeMatrix = -(timeMatrix * chargeMatrix) ∧
    CartanLabel.degree (.real .D) = .inl ((p₀.length : ℕ) + 2) ∧
    CartanLabel.degree (.real .DIII) = .inl ((p₁.length : ℕ) + 2) ∧
    CartanLabel.degree (.real .AII) = .inl ((p₂.length : ℕ) + 2) ∧
    (∀ a ∈ CartanLabel.timeReversalSquare (.real .DIII),
      timeMatrix * timeMatrix = (a : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ)) ∧
    ∀ a ∈ CartanLabel.timeReversalSquare (.real .AII),
      timeMatrix * timeMatrix = (a : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  refine ⟨?_, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    decide
  all_goals intro a ha; cases Option.some.inj ha; decide

/-- Real Majorana modes: complex conjugation of the mode space is the particle-hole conjugation
of class D, which has no time reversal. -/
theorem majorana_classD (v : ℂ) :
    (∀ b ∈ CartanLabel.particleHoleSquare (.real .D),
      starRingEnd ℂ (starRingEnd ℂ v) = ((b : ℤ) : ℂ) * v) ∧
    (CartanLabel.particleHoleSquare (.real .D)).isSome ∧
    CartanLabel.timeReversalSquare (.real .D) = none := by
  refine ⟨fun b hb => ?_, by decide, by decide⟩
  cases Option.some.inj hb
  simp

/-- A class made from time reversal alone has no element that anticommutes with the
Hamiltonian. -/
theorem mk_timeReversal_commutes
    (τ : TwistedExtension (restrictedSign (Subgroup.zpowers timeReversal))) :
    ∀ g ∈ (SymmetryClass.mk _ τ).1, hamiltonianSign g = 1 := fun g hg => by
  rcases (mem_zpowers_klein timeReversal g).1 hg with rfl | rfl <;> rfl

/-- The class made from an extension keeps its squares: every extension that represents the class
has the same lift squares as the given one. -/
theorem mk_hasLiftSquare {A : Subgroup KleinGroup} (τ τ' : TwistedExtension (restrictedSign A))
    (h : (SymmetryClass.mk A τ).2 = Quotient.mk _ τ') (g : A) (ε : ℤˣ) :
    τ.HasLiftSquare g ε ↔ τ'.HasLiftSquare g ε :=
  ⟨iso_hasLiftSquare (Quotient.exact h), iso_hasLiftSquare (Quotient.exact h.symm)⟩

end AltlandZirnbauer.Sanity

end
