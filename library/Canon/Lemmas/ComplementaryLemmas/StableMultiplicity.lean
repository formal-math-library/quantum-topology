import Canon.RepresentationTheory.Endoscopy.SpectralTransfer
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# L-packets

For `GL(1)` over the complex numbers, the tempered parameters are the unitary characters, and these
form the packets of `Endoscopy.StableMultiplicity` (`glOne`). A packet with two members is `pair`.
-/

open Endoscopy Matrix

noncomputable section

namespace ComplementaryLemmas.StableMultiplicity

variable {W : Type*} [Group W] [TopologicalSpace W] {n : ℕ}
  {Ghat : Subgroup (GeneralLinearGroup (Fin n) ℂ)} {ρG : W →* MulAut Ghat}
  {L : Type*} [Group L] [TopologicalSpace L] {pr : L →* W} {irr : Set (Subgroup (Ghat ⋊[ρG] W))}
  {X : Set (LanglandsParameters ρG pr irr)} {Pt Γr : Type*} {Pt₂ : Set Pt} {Θ : Pt → Γr → ℂ}
  {st : Γr → Γr → Prop}

theorem single_pos {a b : Pt} : 0 < (Finsupp.single a 1 : Pt →₀ ℕ) b ↔ a = b := by
  classical
  rw [Finsupp.single_apply]
  split_ifs with h <;> simp [h]

/-- If stable conjugacy is equality, a bijection between the tempered parameters and the tempered
representations, which respects the discrete ones, gives packets with one member each. -/
def ofEquiv (e : ↥(temperedParameters ρG pr irr ∩ X) ≃ Pt)
    (he : ∀ φ, φ.1 ∈ discreteParameters ρG pr irr ↔ e φ ∈ Pt₂) :
    StableMultiplicity X Pt₂ Θ (· = ·) where
  d φ := .single (e φ) 1
  stable _ _ _ h := h ▸ rfl
  existsUnique π := ⟨e.symm π, single_pos.2 (e.apply_symm_apply π), fun φ h =>
    (e.symm_apply_eq.2 (single_pos.1 h).symm).symm⟩
  mem_discreteParameters φ π h := by rw [he, single_pos.1 h]
  ne_zero φ := by simp
  minimal c _ φ := ⟨c (e φ), fun π h => by rw [← single_pos.1 h]; simp⟩

/-! ### `GL(1)` over the complex numbers -/

/-- The dual group `GL(1, ℂ)`. -/
abbrev GL1 : Subgroup (GeneralLinearGroup (Fin 1) ℂ) := ⊤

/-- The Langlands parameters of `GL(1)` over `ℂ`, whose Weil group is `ℂˣ`. -/
abbrev Params : Type := LanglandsParameters (1 : ℂˣ →* MulAut GL1) (MonoidHom.id ℂˣ) ∅

/-- The tempered representations of `GL(1, ℂ) = ℂˣ`: its continuous unitary characters. -/
abbrev UnitaryCharacter : Type := {χ : ℂˣ →* ℂˣ // Continuous χ ∧ ∀ z, ‖(χ z : ℂ)‖ = 1}

/-- The character `z ↦ det φ(z)` of a parameter `φ`. -/
def paramChar (φ : ℂˣ →* GL1 ⋊[(1 : ℂˣ →* MulAut GL1)] ℂˣ) : ℂˣ →* ℂˣ where
  toFun z := GeneralLinearGroup.det (φ z).left.1
  map_one' := by simp
  map_mul' z w := by simp

/-- The parameter `z ↦ (χ(z), z)` of a character `χ`. -/
def charParam (χ : ℂˣ →* ℂˣ) : ℂˣ →* GL1 ⋊[(1 : ℂˣ →* MulAut GL1)] ℂˣ where
  toFun z := ⟨⟨GeneralLinearGroup.scalar (Fin 1) (χ z), Subgroup.mem_top _⟩, z⟩
  map_one' := SemidirectProduct.ext (Subtype.ext (by simp)) rfl
  map_mul' z w := SemidirectProduct.ext (Subtype.ext (by simp)) rfl

theorem scalar_det (g : GL1) :
    GeneralLinearGroup.scalar (Fin 1) (GeneralLinearGroup.det g.1) = g.1 := by
  ext i j
  fin_cases i
  fin_cases j
  simp

theorem charParam_paramChar {φ : ℂˣ →* GL1 ⋊[(1 : ℂˣ →* MulAut GL1)] ℂˣ}
    (h : ∀ z, (φ z).right = z) : charParam (paramChar φ) = φ :=
  MonoidHom.ext fun z => SemidirectProduct.ext (Subtype.ext (scalar_det (φ z).left)) (h z).symm

theorem paramChar_charParam (χ : ℂˣ →* ℂˣ) : paramChar (charParam χ) = χ :=
  MonoidHom.ext fun z => by simp [paramChar, charParam]

theorem isSemisimple_one (A : Matrix (Fin 1) (Fin 1) ℂ) :
    Module.End.IsSemisimple (Matrix.toLin' A) := by
  have h : Matrix.toLin' A - algebraMap ℂ (Module.End ℂ (Fin 1 → ℂ)) (A 0 0) = 0 := by
    ext i j
    fin_cases i
    fin_cases j
    simp
  rw [← Module.End.isSemisimple_sub_algebraMap_iff (μ := A 0 0), h]
  exact Module.End.isSemisimple_zero

theorem GL1_comm (g h : GL1) : g * h = h * g := by
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply, mul_comm]

theorem conj_eq (g : GL1) (x : GL1 ⋊[(1 : ℂˣ →* MulAut GL1)] ℂˣ) : .inl g * x * .inl g⁻¹ = x := by
  refine SemidirectProduct.ext ?_ (by simp)
  simp [GL1_comm g x.left]

/-- The character of a class of parameters. -/
def Params.char : Params → (ℂˣ →* ℂˣ) :=
  Quot.lift (fun φ => paramChar φ.1) fun φ ψ ⟨g, hg⟩ => by
    rw [show ψ.1 = φ.1 from MonoidHom.ext fun x => (hg x).trans (conj_eq g _)]

theorem Params.char_injective : Function.Injective Params.char := by
  rintro ⟨φ⟩ ⟨ψ⟩ h
  have h' : paramChar φ.1 = paramChar ψ.1 := h
  refine congrArg _ (Subtype.ext ?_)
  rw [← charParam_paramChar φ.2.2.1, h', charParam_paramChar ψ.2.2.1]

theorem Params.continuous_char (Φ : Params) : Continuous Φ.char := by
  obtain ⟨φ⟩ := Φ
  exact GeneralLinearGroup.continuous_det.comp (continuous_subtype_val.comp
    (continuous_fst.comp φ.2.1))

theorem continuous_scalar : Continuous (GeneralLinearGroup.scalar (Fin 1) : ℂˣ →* _) :=
  Continuous.units_map _ (by
    refine continuous_matrix fun i j => ?_
    fin_cases i
    fin_cases j
    simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, Matrix.scalar_apply]
    simp only [Fin.zero_eta, Matrix.diagonal_apply_eq]
    exact continuous_id)

theorem isLanglandsParameter_charParam {χ : ℂˣ →* ℂˣ} (h : Continuous χ) :
    IsLanglandsParameter 1 (MonoidHom.id ℂˣ) ∅ (charParam χ) :=
  ⟨((continuous_scalar.comp h).subtype_mk _).prodMk continuous_id, fun _ => rfl,
    fun _ _ => isSemisimple_one _, fun _ h => h.elim⟩

theorem continuous_toUnits : Continuous Circle.toUnits :=
  have h : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val
  Units.continuous_iff.2 ⟨h, (h.comp continuous_inv).congr fun z => by simp⟩

/-- A parameter of `GL(1)` is tempered if and only if its character is unitary. -/
theorem Params.mem_temperedParameters {Φ : Params} :
    Φ ∈ temperedParameters 1 (MonoidHom.id ℂˣ) ∅ ↔ ∀ z, ‖(Φ.char z : ℂ)‖ = 1 := by
  constructor
  · rintro ⟨φ, rfl, h⟩
    have hc : Continuous fun g : GL1 => ‖(GeneralLinearGroup.det g.1 : ℂ)‖ :=
      (Units.continuous_val.comp (GeneralLinearGroup.continuous_det.comp
        continuous_subtype_val)).norm
    obtain ⟨C, hC⟩ := (h.image hc).bddAbove
    have hle : ∀ z, ‖(paramChar φ.1 z : ℂ)‖ ≤ 1 := fun z => by
      by_contra! h1
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C h1
      refine hn.not_ge (hC ⟨(φ.1 (z ^ n)).left, subset_closure ⟨_, rfl⟩, ?_⟩)
      have := congrArg (fun u : ℂˣ => ‖(u : ℂ)‖) (map_pow (paramChar φ.1) z n)
      simpa [paramChar] using this
    intro z
    refine (hle z).antisymm ?_
    have h2 := hle z⁻¹
    rw [map_inv, Units.val_inv_eq_inv_val, norm_inv] at h2
    exact (inv_le_one₀ (norm_pos_iff.2 (Units.ne_zero _))).1 h2
  · obtain ⟨φ⟩ := Φ
    intro h
    refine ⟨φ, rfl, ?_⟩
    have hK : IsCompact (Set.range fun u : Circle =>
        (⟨GeneralLinearGroup.scalar (Fin 1) (Circle.toUnits u), Subgroup.mem_top _⟩ : GL1)) :=
      isCompact_range ((continuous_scalar.comp continuous_toUnits).subtype_mk _)
    refine hK.closure_of_subset ?_
    rintro _ ⟨z, rfl⟩
    refine ⟨⟨_, mem_sphere_zero_iff_norm.2 (h z)⟩, Subtype.ext (Eq.trans ?_
      (scalar_det (φ.1 z).left))⟩
    exact congrArg (GeneralLinearGroup.scalar (Fin 1)) (Units.ext rfl)

/-- The tempered parameters of `GL(1)` are its unitary characters. -/
def temperedEquiv :
    ↥(temperedParameters 1 (MonoidHom.id ℂˣ) ∅ ∩ Set.univ : Set Params) ≃ UnitaryCharacter :=
  .ofBijective (fun Φ => ⟨Φ.1.char, Φ.1.continuous_char, Params.mem_temperedParameters.1 Φ.2.1⟩)
    ⟨fun Φ Ψ h => Subtype.ext (Params.char_injective (congrArg Subtype.val h)), fun χ => by
      have h : Params.char (Quot.mk _ ⟨_, isLanglandsParameter_charParam χ.2.1⟩) = χ.1 :=
        paramChar_charParam χ.1
      exact ⟨⟨Quot.mk _ ⟨_, isLanglandsParameter_charParam χ.2.1⟩,
        Params.mem_temperedParameters.2 (by rw [h]; exact χ.2.2), trivial⟩, Subtype.ext h⟩⟩

theorem Params.mem_discreteParameters (Φ : Params) :
    Φ ∈ discreteParameters 1 (MonoidHom.id ℂˣ) ∅ := by
  obtain ⟨φ⟩ := Φ
  exact ⟨φ, rfl, fun s _ => ⟨Subgroup.mem_center_iff.2 fun g => GL1_comm g s,
    Subgroup.mem_iInf.2 fun _ => rfl⟩⟩

/-- For `GL(1)` over `ℂ`, the packet of a parameter consists of its character. -/
def glOne : StableMultiplicity (Set.univ : Set Params) (Set.univ : Set UnitaryCharacter)
    (fun χ z => (χ.1 z : ℂ)) (· = ·) :=
  ofEquiv temperedEquiv fun φ => iff_of_true (Params.mem_discreteParameters φ.1) trivial

theorem lPacket_glOne (φ) : glOne.lPacket φ = {temperedEquiv φ} :=
  Finsupp.support_single _ one_ne_zero

/-! ### One parameter -/

/-- The parameters of the trivial group, for a trivial Weil group. There is one. -/
abbrev OneParam : Type :=
  LanglandsParameters (1 : Unit →* MulAut (⊤ : Subgroup (GeneralLinearGroup (Fin 0) ℂ)))
    (MonoidHom.id Unit) ∅

theorem isLanglandsParameter_one : IsLanglandsParameter
    (1 : Unit →* MulAut (⊤ : Subgroup (GeneralLinearGroup (Fin 0) ℂ))) (MonoidHom.id Unit) ∅ 1 :=
  ⟨continuous_of_discreteTopology, fun _ => rfl, fun _ _ => by simp, fun _ h => h.elim⟩

theorem OneParam.eq (Φ : OneParam) : Φ = Quot.mk _ ⟨1, isLanglandsParameter_one⟩ := by
  obtain ⟨φ⟩ := Φ
  exact congrArg _ (Subtype.ext (MonoidHom.ext fun x => map_one φ.1))

/-- The parameter is tempered. -/
def oneParam : ↥(temperedParameters 1 (MonoidHom.id Unit) ∅ ∩ Set.univ : Set OneParam) :=
  ⟨Quot.mk _ ⟨1, isLanglandsParameter_one⟩, ⟨_, rfl, (Set.toFinite _).isCompact⟩, trivial⟩

theorem eq_oneParam (φ) : φ = oneParam := Subtype.ext (OneParam.eq φ.1)

/-- The parameter is discrete. -/
theorem OneParam.mem_discreteParameters (Φ : OneParam) :
    Φ ∈ discreteParameters 1 (MonoidHom.id Unit) ∅ := by
  obtain ⟨φ⟩ := Φ
  refine ⟨φ, rfl, fun s _ => ?_⟩
  rw [Subsingleton.elim s.1 1]
  exact one_mem _

/-- The packet of two representations whose characters have the values `(0, 2)` and `(1, 0)` on two
stably conjugate classes: the sum is stable if the second is counted twice. -/
def pair : StableMultiplicity (Set.univ : Set OneParam) Set.univ
    (![![0, 2], ![1, 0]] : Fin 2 → Fin 2 → ℂ) (fun _ _ => True) where
  d _ := Finsupp.equivFunOnFinite.symm ![1, 2]
  stable := by simp [Finsupp.sum_fintype, Fin.forall_fin_two]
  existsUnique π := ⟨oneParam, by fin_cases π <;> simp, fun φ _ => eq_oneParam φ⟩
  mem_discreteParameters φ _ _ := iff_of_true (OneParam.mem_discreteParameters φ.1) trivial
  ne_zero _ h := one_ne_zero (DFunLike.congr_fun h 0)
  minimal c hc _ := ⟨c 0, by
    have := hc 1 0 trivial
    simp [Finsupp.sum_fintype] at this
    simp [Fin.forall_fin_two, this]⟩

theorem lPacket_pair (φ) : pair.lPacket φ = {0, 1} := by
  ext π
  fin_cases π <;> simp [StableMultiplicity.lPacket, pair]

end ComplementaryLemmas.StableMultiplicity
