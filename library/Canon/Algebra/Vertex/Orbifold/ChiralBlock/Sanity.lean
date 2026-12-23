import Canon.Algebra.Vertex.Orbifold.ChiralBlock

open Complex Orbifold
open scoped Real UpperHalfPlane

noncomputable section

/-- One chiral sector `ℂ` of weight `h` and central charge `c`, `n ∈ Multiplicative ℤ` acting by
`2^n` (a true representation, `phase = 1`), fixing the single label.
Catalogue: qt-con-chiral-blocks-of-a-general-non-holomorphic-rcft-orbifold. -/
def doubling (h c : ℂ) : ChiralSectors (Multiplicative ℤ) Unit ℂ where
  sector _ := ⊤
  iSupIndep_sector := iSupIndep_subsingleton _
  iSup_sector := iSup_const
  L₀ := h • 1
  c := c
  le_comap_L₀ _ := by simp
  finiteDimensional _ _ := inferInstance
  iSup_eigenspace _ := by
    refine le_antisymm le_top (le_iSup_of_le h fun x _ => Submodule.mem_inf.2 ⟨trivial, ?_⟩)
    rw [Module.End.mem_eigenspace_iff]
    rfl
  perm := 1
  act n := ((2 : ℂ) ^ Multiplicative.toAdd n) • 1
  phase _ _ _ := 1
  act_one := by simp
  act_mul m n _ v _ := by
    rw [Units.val_one, one_smul, ← Module.End.mul_apply, toAdd_mul, zpow_add₀ two_ne_zero,
      smul_mul_smul_comm, one_mul]
  map_sector n _ := by
    rw [Submodule.map_top, LinearMap.range_eq_top]
    intro y
    refine ⟨((2 : ℂ) ^ Multiplicative.toAdd n)⁻¹ * y, ?_⟩
    simp [zpow_ne_zero _ (two_ne_zero : (2 : ℂ) ≠ 0)]
  commute_L₀ _ := by
    show _ * _ = _ * _
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm h, one_mul]

/-- The Pauli operator `X^a Z^b` on `ℂ²` of `g = ((-1)^a, (-1)^b) ∈ ℤˣ × ℤˣ`, with
`X (x, y) = (y, x)` and `Z (x, y) = (x, -y)`.
Catalogue: qt-con-chiral-blocks-of-a-general-non-holomorphic-rcft-orbifold. -/
def pauli (g : ℤˣ × ℤˣ) : Module.End ℂ (ℂ × ℂ) :=
  if g.1 = 1 then (LinearMap.fst ℂ ℂ ℂ).prod (((g.2 : ℤ) : ℂ) • LinearMap.snd ℂ ℂ ℂ)
  else (((g.2 : ℤ) : ℂ) • LinearMap.snd ℂ ℂ ℂ).prod (LinearMap.fst ℂ ℂ ℂ)

/-- Two sectors of different cocycle classes: `[1] = ℂ` with `ℤ₂ × ℤ₂ = ℤˣ × ℤˣ` acting
trivially (`phase = 1`) and `[φ] = ℂ²` with the Pauli action `g ↦ X^a Z^b`, whose cocycle
`phase(g, h) = (-1)^{b(g) a(h)}` is not a coboundary (the `Q₈` lift, as for the spinor sector of
`SU(2)_1/G`, §6.4.2, eq. (6.69)); `L₀ = 0`, `c = 1`, every label fixed.
Catalogue: qt-con-chiral-blocks-of-a-general-non-holomorphic-rcft-orbifold. -/
def pauliSectors : ChiralSectors (ℤˣ × ℤˣ) Bool (ℂ × (ℂ × ℂ)) where
  sector
    | false => (⊤ : Submodule ℂ ℂ).prod ⊥
    | true => (⊥ : Submodule ℂ ℂ).prod ⊤
  iSupIndep_sector := by
    rw [iSupIndep_pair (i := false) (j := true) Bool.false_ne_true (fun b => by cases b <;> simp)]
    rw [Submodule.disjoint_def]
    intro v h₀ h₁
    simp only [Submodule.mem_prod, Submodule.mem_bot] at h₀ h₁
    exact Prod.ext h₁.1 h₀.2
  iSup_sector := by
    rw [iSup_bool_eq]
    simp [Submodule.prod_sup_prod]
  L₀ := 0
  c := 1
  le_comap_L₀ _ _ _ := by simp
  finiteDimensional _ _ := inferInstance
  iSup_eigenspace i := by
    refine le_antisymm (iSup_le fun _ => inf_le_left) (le_iSup_of_le 0 fun x hx => ?_)
    exact Submodule.mem_inf.2 ⟨hx, Module.End.mem_eigenspace_iff.2 (by simp)⟩
  perm := 1
  act g := LinearMap.prodMap 1 (pauli g)
  phase b g h := if b ∧ g.2 = -1 ∧ h.1 = -1 then -1 else 1
  act_one := by
    ext <;> simp [pauli]
  act_mul g h b v hv := by
    obtain ⟨x, w⟩ := v
    obtain ⟨s, t⟩ := g
    obtain ⟨s', t'⟩ := h
    cases b
    · simp only [Submodule.mem_prod, Submodule.mem_bot] at hv
      obtain ⟨-, rfl⟩ := hv
      simp
    · simp only [Submodule.mem_prod, Submodule.mem_bot] at hv
      obtain ⟨rfl, -⟩ := hv
      rcases Int.units_eq_one_or s with rfl | rfl <;>
      rcases Int.units_eq_one_or t with rfl | rfl <;>
      rcases Int.units_eq_one_or s' with rfl | rfl <;>
      rcases Int.units_eq_one_or t' with rfl | rfl <;>
      simp [pauli]
  map_sector g b := by
    obtain ⟨s, t⟩ := g
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun v hv => ?_) fun v hv => ?_
    · cases b <;> simp only [Submodule.mem_prod, Submodule.mem_bot, Submodule.mem_top] at hv <;>
        simp [hv, pauli]
    · cases b
      · obtain ⟨x, w⟩ := v
        exact ⟨(x, w), hv, by simp_all [Submodule.mem_prod, pauli]⟩
      · refine ⟨(0, (((if s = 1 then 1 else t : ℤˣ) : ℤ) : ℂ) • pauli (s, t) v.2),
          by simp, ?_⟩
        have h₁ : v.1 = 0 := by simpa [Submodule.mem_prod] using hv
        rcases Int.units_eq_one_or s with rfl | rfl <;>
        rcases Int.units_eq_one_or t with rfl | rfl <;>
        ext <;> simp [pauli, h₁]
  commute_L₀ _ := Commute.zero_right _

/-- The chiral sectors form an internal direct sum: `W = ⊕_i [φ_i]`.
Catalogue: qt-con-chiral-blocks-of-a-general-non-holomorphic-rcft-orbifold. -/
theorem Orbifold.ChiralSectors.isInternal {G ι W : Type*} [Group G] [Finite ι] [AddCommGroup W]
    [Module ℂ W] [DecidableEq ι] (X : ChiralSectors G ι W) : DirectSum.IsInternal X.sector :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top X.iSupIndep_sector X.iSup_sector

/-- Every `act g` is invertible on each sector: `act g (act g⁻¹ v) = phase_i(g, g⁻¹)⁻¹ v` for
`v ∈ [φ_i]`.
Catalogue: qt-con-chiral-blocks-of-a-general-non-holomorphic-rcft-orbifold. -/
theorem Orbifold.ChiralSectors.act_mul_act_inv {G ι W : Type*} [Group G] [Finite ι]
    [AddCommGroup W] [Module ℂ W] (X : ChiralSectors G ι W) (g : G) (i : ι) {v : W}
    (hv : v ∈ X.sector i) :
    X.act g (X.act g⁻¹ v) = (((X.phase i g g⁻¹)⁻¹ : ℂˣ) : ℂ) • v := by
  have h := X.act_mul g g⁻¹ i v hv
  rw [mul_inv_cancel, X.act_one, Module.End.one_apply] at h
  conv_rhs => rw [h]
  rw [smul_smul, Units.inv_mul, one_smul]

/-- In `pauliSectors` no single phase function serves all of `W`: there is no
`c : G → G → ℂˣ` with `act (g h) = c(g, h) act g act h` on `ℂ ⊕ ℂ²`, since `[1]` forces
`c = 1` where `[φ]` forces `c = -1`. The cocycle must depend on the sector.
Catalogue: qt-con-chiral-blocks-of-a-general-non-holomorphic-rcft-orbifold. -/
theorem pauliSectors_not_global :
    ¬ ∃ c : ℤˣ × ℤˣ → ℤˣ × ℤˣ → ℂˣ, ∀ g h,
      pauliSectors.act (g * h) = (c g h : ℂ) • (pauliSectors.act g * pauliSectors.act h) := by
  rintro ⟨c, hc⟩
  have h := hc (1, -1) (-1, 1)
  have h0 := congrArg (fun f : Module.End ℂ (ℂ × (ℂ × ℂ)) => (f (1, (0, 0))).1) h
  have h1 := congrArg (fun f : Module.End ℂ (ℂ × (ℂ × ℂ)) => (f (0, (1, 0))).2.2) h
  simp [pauliSectors, pauli] at h0 h1
  rw [← h0] at h1
  norm_num at h1

/-- The identity acts as the identity on every weight space of every sector.
Catalogue: qt-con-chiral-blocks-of-a-general-non-holomorphic-rcft-orbifold. -/
theorem Orbifold.ChiralSectors.weightAction_one {G ι W : Type*} [Group G] [Finite ι]
    [AddCommGroup W] [Module ℂ W] (X : ChiralSectors G ι W) (i : ι) (μ : ℂ) :
    X.weightAction (i := i) (g := 1) (by rw [map_one, Equiv.Perm.one_apply]) μ = 1 := by
  ext x
  simp [ChiralSectors.weightAction, X.act_one]

/-- In `doubling h c`, the generator acts by `2` (not `2⁻¹`) on every weight space.
Catalogue: qt-con-chiral-blocks-of-a-general-non-holomorphic-rcft-orbifold. -/
theorem doubling_weightAction (h c μ : ℂ) :
    (doubling h c).weightAction (i := ()) (g := Multiplicative.ofAdd 1) rfl μ = (2 : ℂ) • 1 := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  simp only [ChiralSectors.weightAction, doubling, toAdd_ofAdd, zpow_one]
  rfl

/-- At `g = 1` the chiral block is the character `Tr_{[φ_i]} q^{L₀ - c/24}` of the sector
(`CFT.character` of `L₀` restricted to `[φ_i]`).
Catalogue: qt-con-chiral-blocks-of-a-general-non-holomorphic-rcft-orbifold. -/
theorem Orbifold.ChiralSectors.chiralBlock_one {G ι W : Type*} [Group G] [Finite ι] [AddCommGroup W]
    [Module ℂ W] (X : ChiralSectors G ι W) (i : ι) (τ : ℍ) :
    X.chiralBlock (i := i) (g := 1) (by rw [map_one, Equiv.Perm.one_apply]) τ =
      CFT.character
        (X.L₀.restrict (fun x hx => X.le_comap_L₀ i hx) : Module.End ℂ ↥(X.sector i)) X.c τ := by
  refine tsum_congr fun μ => ?_
  have := X.finiteDimensional i μ
  have hr : Module.End.eigenspace
      (X.L₀.restrict (fun x hx => X.le_comap_L₀ i hx) : Module.End ℂ ↥(X.sector i)) μ =
      (X.L₀.eigenspace μ).comap (X.sector i).subtype :=
    Module.End.genEigenspace_restrict _ _ _ _ _
  have hf : Module.finrank ℂ ↥(X.sector i ⊓ X.L₀.eigenspace μ) = Module.finrank ℂ ↥(
      Module.End.eigenspace
        (X.L₀.restrict (fun x hx => X.le_comap_L₀ i hx) : Module.End ℂ ↥(X.sector i)) μ) := by
    rw [hr, ← (Submodule.comapSubtypeEquivOfLe
        (inf_le_left : X.sector i ⊓ X.L₀.eigenspace μ ≤ _)).finrank_eq,
      Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq]
  rw [X.weightAction_one, LinearMap.trace_one]
  exact congrArg (fun n : ℕ => (n : ℂ) * cexp (2 * π * I * τ * (μ - X.c / 24))) hf

/-- In `doubling h c` the block of the generator is `2 q^{h - c/24}`: the trace of `g`, not the
dimension, at the single weight `h`.
Catalogue: qt-con-chiral-blocks-of-a-general-non-holomorphic-rcft-orbifold. -/
theorem doubling_chiralBlock (h c : ℂ) (τ : ℍ) :
    (doubling h c).chiralBlock (i := ()) (g := Multiplicative.ofAdd 1) rfl τ =
      2 * cexp (2 * π * I * τ * (h - c / 24)) := by
  have hw : ∀ μ, ((⊤ : Submodule ℂ ℂ) ⊓ (h • (1 : Module.End ℂ ℂ)).eigenspace μ) =
      if μ = h then ⊤ else ⊥ := by
    intro μ
    split_ifs with hμ
    · subst hμ
      exact eq_top_iff.2 fun x _ => Submodule.mem_inf.2 ⟨trivial,
        Module.End.mem_eigenspace_iff.2 rfl⟩
    · refine eq_bot_iff.2 fun x hx => ?_
      have hx' := Module.End.mem_eigenspace_iff.1 (Submodule.mem_inf.1 hx).2
      simp only [LinearMap.smul_apply, Module.End.one_apply, smul_eq_mul] at hx'
      exact (Submodule.mem_bot ℂ).2 ((mul_eq_mul_right_iff.1 hx').resolve_left (Ne.symm hμ))
  unfold ChiralSectors.chiralBlock
  rw [tsum_eq_single h fun μ hμ => ?_]
  · rw [doubling_weightAction, map_smul, LinearMap.trace_one]
    change (2 : ℂ) • (Module.finrank ℂ ↥((⊤ : Submodule ℂ ℂ) ⊓
      (h • (1 : Module.End ℂ ℂ)).eigenspace h) : ℂ) * _ = _
    rw [hw, if_pos rfl, finrank_top, Module.finrank_self, smul_eq_mul, Nat.cast_one, mul_one]
    rfl
  · rw [doubling_weightAction, map_smul, LinearMap.trace_one]
    change (2 : ℂ) • (Module.finrank ℂ ↥((⊤ : Submodule ℂ ℂ) ⊓
      (h • (1 : Module.End ℂ ℂ)).eigenspace μ) : ℂ) * _ = _
    rw [hw, if_neg hμ, finrank_bot, Nat.cast_zero, smul_zero, zero_mul]

