import Canon.Algebra.Homology.SpectralSequence.ExactCouple

open CategoryTheory

noncomputable section

namespace PairingWidening

/-- The test exact couple `D = ℤ`, `E = ℤ ⊕ ℤ`, `i = 0`, `j x = (x, 0)`, `k (u, v) = v`, with
differential `d¹ (u, v) = (v, 0)`. -/
abbrev shiftCouple : ExactCouple.{0, 0} ℤ where
  D := ModuleCat.of ℤ ℤ
  E := ModuleCat.of ℤ (ℤ × ℤ)
  i := 0
  j := ModuleCat.ofHom (LinearMap.inl ℤ ℤ ℤ)
  k := ModuleCat.ofHom (LinearMap.snd ℤ ℤ ℤ)
  exact_ij := fun y => by
    simp only [ModuleCat.hom_ofHom, LinearMap.inl_apply, Prod.mk_eq_zero, and_true,
      Set.mem_range, ModuleCat.hom_zero, LinearMap.zero_apply, exists_const]
    exact eq_comm
  exact_jk := by
    rintro ⟨u, v⟩
    simp only [ModuleCat.hom_ofHom, LinearMap.snd_apply, Set.mem_range, LinearMap.inl_apply,
      Prod.mk.injEq, exists_eq_left]
    exact eq_comm
  exact_ki := fun d => ⟨fun _ => ⟨(0, d), rfl⟩, fun _ => rfl⟩

/-- The pairing `x ⊗ y ↦ x₁ • (y₁, -y₂)` on `shiftCouple`. -/
abbrev twistPairing :=
  ModuleCat.ofHom (TensorProduct.lift (((LinearMap.lsmul ℤ (ℤ × ℤ) ∘ₗ LinearMap.fst ℤ ℤ ℤ).compl₂
    (LinearMap.prodMap LinearMap.id (-LinearMap.id)) :
      shiftCouple.E →ₗ[ℤ] shiftCouple.E →ₗ[ℤ] shiftCouple.E)))

/-- The family of submodules of `ℤ ⊕ ℤ` that is the line `ℤ ⊕ 0` in degree `1` and `0` in every
other degree. -/
abbrev degInl : ℤ → Submodule ℤ shiftCouple.E := fun m =>
  if m = 1 then LinearMap.range (LinearMap.inl ℤ ℤ ℤ) else ⊥

/-- The pairing `twistPairing` sends `x ⊗ y` to `x₁ • (y₁, -y₂)`. -/
theorem twistPairing_tmul (x y : ℤ × ℤ) :
    twistPairing.hom (x ⊗ₜ[ℤ] y) = x.1 • (y.1, -y.2) :=
  rfl

/-- The pairing
`x ⊗ y ↦ x₁ • (y₁, -y₂)` on `shiftCouple` satisfies condition `μ` (every `μ_n`) for the family
`degInl`.
Catalogue: ht-def-pairing-of-exact-couples. -/
theorem pairingConditionMuAll_degInl :
    shiftCouple.PairingConditionMuAll twistPairing degInl := by
  intro n m x hx y a b ha hb
  obtain ⟨t, rfl, ht⟩ : ∃ t : ℤ, x = (t, 0) ∧ (t = 0 ∨ m = 1) := by
    by_cases hm : m = 1
    · simp only [degInl, if_pos hm] at hx
      obtain ⟨t, rfl⟩ := hx
      exact ⟨t, rfl, Or.inr hm⟩
    · simp only [degInl, if_neg hm, Submodule.mem_bot] at hx
      exact ⟨0, hx, Or.inl rfl⟩
  obtain ⟨y₁, y₂⟩ := y
  rcases n with _ | n
  · rw [pow_zero, Module.End.one_apply] at ha hb
    subst ha hb
    refine ⟨_, (Module.End.one_apply _).symm.trans (by rw [pow_zero]), ?_⟩
    rw [twistPairing_tmul, twistPairing_tmul, twistPairing_tmul]
    rcases ht with rfl | rfl <;> simp
  · have hi : shiftCouple.i.hom ^ (n + 1) = 0 := by
      rw [ModuleCat.hom_zero]
      exact zero_pow n.succ_ne_zero
    rw [hi, LinearMap.zero_apply] at hb
    change y₂ = 0 at hb
    subst hb
    refine ⟨a * y₁ - t * b, ?_, ?_⟩
    · rw [hi, LinearMap.zero_apply, twistPairing_tmul]
      simp
    · rw [twistPairing_tmul, twistPairing_tmul]
      rcases ht with rfl | rfl <;> simp [sub_eq_add_neg]

/-- No grading serves the pairing `twistPairing`: for every internal direct sum decomposition
`deg` of `ℤ ⊕ ℤ`, condition `μ₀` fails. Some homogeneous `x` has `x₂ ≠ 0`, and at `y = (0, 1)`
the second coordinates of `d(xy)` and of `d(x) y ± x d(y)` are `0` and `-x₂`.
Catalogue: ht-def-pairing-of-exact-couples. -/
theorem not_pairingConditionMu_twist_of_isInternal (deg : ℤ → Submodule ℤ shiftCouple.E)
    (hdeg : DirectSum.IsInternal deg) : ¬ shiftCouple.PairingConditionMu twistPairing deg 0 := by
  intro h
  obtain ⟨m, x, hx, hx2⟩ : ∃ m, ∃ x : ℤ × ℤ, x ∈ deg m ∧ x.2 ≠ 0 := by
    by_contra hne
    simp only [not_exists, not_and, ne_eq, not_not] at hne
    have hle : ⨆ m, deg m ≤ LinearMap.ker (LinearMap.snd ℤ ℤ ℤ) :=
      iSup_le fun m x hx => LinearMap.mem_ker.2 (hne m x hx)
    rw [hdeg.submodule_iSup_eq_top] at hle
    have h1 := hle (Submodule.mem_top : ((0 : ℤ), (1 : ℤ)) ∈ ⊤)
    exact absurd h1 (by simp)
  obtain ⟨c, hc, hc'⟩ := h m x hx ((0 : ℤ), (1 : ℤ)) (shiftCouple.k.hom x) 1
    (by rw [pow_zero, Module.End.one_apply]) (by rw [pow_zero, Module.End.one_apply]; rfl)
  rw [pow_zero, Module.End.one_apply] at hc
  rw [← hc, twistPairing_tmul, twistPairing_tmul, twistPairing_tmul] at hc'
  have h2 := congrArg Prod.snd hc'
  simp at h2
  omega

/-- At this instance the source's standing assumption fails.
The family `degInl` is no internal direct sum decomposition of `ℤ ⊕ ℤ` (it spans only the line
`ℤ ⊕ 0`); here it follows from `pairingConditionMuAll_degInl` and
`not_pairingConditionMu_twist_of_isInternal`.
Catalogue: ht-def-pairing-of-exact-couples. -/
theorem not_isInternal_degInl : ¬ DirectSum.IsInternal degInl := fun h =>
  not_pairingConditionMu_twist_of_isInternal degInl h (pairingConditionMuAll_degInl 0)

/-- The main witness at one instance: some exact couple over some commutative ring (the proof takes
`ℤ`) carries a pairing that satisfies
condition `μ` for a family of submodules of `E₁` that is no internal direct sum decomposition,
while for every internal direct sum decomposition of `E₁` it fails condition `μ₀`.
Catalogue: ht-def-pairing-of-exact-couples. -/
theorem exists_pairingConditionMuAll_no_grading :
    ∃ (R : Type) (_ : CommRing R) (C : ExactCouple.{0, 0} R)
      (φ : ModuleCat.of R (TensorProduct R C.E C.E) ⟶ C.E) (deg : ℤ → Submodule R C.E),
      C.PairingConditionMuAll φ deg ∧ ¬ DirectSum.IsInternal deg ∧
        ∀ deg' : ℤ → Submodule R C.E, DirectSum.IsInternal deg' →
          ¬ C.PairingConditionMu φ deg' 0 :=
  ⟨ℤ, inferInstance, shiftCouple, twistPairing, degInl, pairingConditionMuAll_degInl,
    not_isInternal_degInl, not_pairingConditionMu_twist_of_isInternal⟩

/-- The pairing `x ⊗ y ↦ x₂ • y` on `shiftCouple`; it satisfies `d(xy) = d(x) y + x d(y)`. -/
abbrev shiftPairing :=
  ModuleCat.ofHom (TensorProduct.lift (LinearMap.lsmul ℤ (ℤ × ℤ) ∘ₗ LinearMap.snd ℤ ℤ ℤ :
    shiftCouple.E →ₗ[ℤ] shiftCouple.E →ₗ[ℤ] shiftCouple.E))

/-- The family of submodules of `ℤ ⊕ ℤ` that is everything in each even degree and `0` in each
odd degree. -/
abbrev evenDeg : ℤ → Submodule ℤ shiftCouple.E := fun m => if Even m then ⊤ else ⊥

/-- The pairing `shiftPairing` sends `x ⊗ y` to `x₂ • y`. -/
theorem shiftPairing_tmul (x y : ℤ × ℤ) :
    shiftPairing.hom (x ⊗ₜ[ℤ] y) = x.2 • y :=
  rfl

/-- For every family `deg` that is `0` in each odd degree, the pairing `x ⊗ y ↦ x₂ • y` on
`shiftCouple` satisfies condition `μ`. -/
theorem pairingConditionMuAll_of_odd_eq_bot (deg : ℤ → Submodule ℤ shiftCouple.E)
    (hdeg : ∀ m, ¬ Even m → deg m = ⊥) :
    shiftCouple.PairingConditionMuAll shiftPairing deg := by
  intro n m x hx y a b ha hb
  obtain ⟨x₁, x₂⟩ := x
  obtain ⟨y₁, y₂⟩ := y
  rcases n with _ | n
  · rw [pow_zero, Module.End.one_apply] at ha hb
    subst ha hb
    refine ⟨x₂ * y₂, ?_, ?_⟩
    · rw [pow_zero, Module.End.one_apply, shiftPairing_tmul]
      simp
    · by_cases hm : Even m
      · rw [(Int.natAbs_even.2 hm).neg_one_pow, one_smul, shiftPairing_tmul, shiftPairing_tmul]
        simp
      · rw [hdeg m hm, Submodule.mem_bot] at hx
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
        rw [shiftPairing_tmul, shiftPairing_tmul]
        simp
  · have hi : shiftCouple.i.hom ^ (n + 1) = 0 := by
      rw [ModuleCat.hom_zero]
      exact zero_pow n.succ_ne_zero
    rw [hi, LinearMap.zero_apply] at ha
    change x₂ = 0 at ha
    subst ha
    refine ⟨0, ?_, ?_⟩
    · rw [hi, LinearMap.zero_apply, shiftPairing_tmul]
      simp
    · rw [shiftPairing_tmul, shiftPairing_tmul]
      simp

/-- The pairing
`x ⊗ y ↦ x₂ • y` on `shiftCouple` satisfies condition `μ` (every `μ_n`) for the family
`evenDeg`.
Catalogue: ht-def-pairing-of-exact-couples. -/
theorem pairingConditionMuAll_evenDeg :
    shiftCouple.PairingConditionMuAll shiftPairing evenDeg :=
  pairingConditionMuAll_of_odd_eq_bot evenDeg fun _ hm => if_neg hm

/-- At this instance the source's standing assumption fails.
The family `evenDeg` is not an internal direct sum decomposition of `ℤ ⊕ ℤ` (it is everything in
degrees `0` and `2`, which are not independent), so it is no grading of `E`.
Catalogue: ht-def-pairing-of-exact-couples. -/
theorem not_isInternal_evenDeg : ¬ DirectSum.IsInternal evenDeg := by
  intro h
  have hd : Disjoint (evenDeg 0) (evenDeg 2) :=
    h.submodule_iSupIndep.pairwiseDisjoint (show (0 : ℤ) ≠ 2 by decide)
  change Disjoint (if Even (0 : ℤ) then ⊤ else ⊥) (if Even (2 : ℤ) then ⊤ else ⊥) at hd
  have he0 : Even (0 : ℤ) := ⟨0, rfl⟩
  rw [if_pos he0, if_pos even_two] at hd
  have h1 : ((0 : ℤ), (1 : ℤ)) ∈ (⊥ : Submodule ℤ shiftCouple.E) :=
    disjoint_self.1 hd ▸ Submodule.mem_top
  rw [Submodule.mem_bot] at h1
  exact absurd (congrArg Prod.snd h1) (by decide)

/-- The second witness at one instance: some exact couple over some commutative ring (the proof
takes `ℤ`) with a nonzero pairing
satisfies condition `μ` for a family of submodules of `E₁` that is no internal direct sum
decomposition.
Catalogue: ht-def-pairing-of-exact-couples. -/
theorem exists_pairingConditionMuAll_not_isInternal :
    ∃ (R : Type) (_ : CommRing R) (C : ExactCouple.{0, 0} R)
      (φ : ModuleCat.of R (TensorProduct R C.E C.E) ⟶ C.E) (deg : ℤ → Submodule R C.E),
      φ ≠ 0 ∧ C.PairingConditionMuAll φ deg ∧ ¬ DirectSum.IsInternal deg := by
  refine ⟨ℤ, inferInstance, shiftCouple, shiftPairing, evenDeg, fun h => ?_,
    pairingConditionMuAll_evenDeg, not_isInternal_evenDeg⟩
  have h1 := congrArg (fun f => f.hom (((0 : ℤ), (1 : ℤ)) ⊗ₜ[ℤ] ((1 : ℤ), (0 : ℤ)))) h
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply] at h1
  rw [shiftPairing_tmul] at h1
  exact absurd (congrArg Prod.fst h1) (by simp)

/-- The family does matter for the second witness: for the family that is everything in every
degree, condition `μ₀` fails at `x = y = (0, 1)` in degree `1`, where the sign `(-1)^1` is read
and `d(xy) = (1, 0)` while `d(x) y - x d(y) = (-1, 0)`.
Catalogue: ht-def-pairing-of-exact-couples. -/
theorem not_pairingConditionMu_top :
    ¬ shiftCouple.PairingConditionMu shiftPairing (fun _ => ⊤) 0 := by
  intro h
  obtain ⟨c, hc, hc'⟩ := h 1 ((0 : ℤ), (1 : ℤ)) Submodule.mem_top ((0 : ℤ), (1 : ℤ)) 1 1
    (by rw [pow_zero, Module.End.one_apply]; rfl) (by rw [pow_zero, Module.End.one_apply]; rfl)
  rw [pow_zero, Module.End.one_apply, shiftPairing_tmul] at hc
  rw [← hc, shiftPairing_tmul, shiftPairing_tmul] at hc'
  have h2 := congrArg Prod.fst hc'
  simp at h2

/-- The printed case back: with all of `ℤ ⊕ ℤ` in degree `0` and `0` elsewhere (an internal
direct sum decomposition, so a grading of `E`), the pairing `x ⊗ y ↦ x₂ • y` satisfies
condition `μ`.
Catalogue: ht-def-pairing-of-exact-couples. -/
theorem isInternal_and_pairingConditionMuAll_degZero :
    DirectSum.IsInternal (fun m : ℤ => if m = 0 then (⊤ : Submodule ℤ shiftCouple.E) else ⊥) ∧
      shiftCouple.PairingConditionMuAll shiftPairing
        (fun m : ℤ => if m = 0 then (⊤ : Submodule ℤ shiftCouple.E) else ⊥) := by
  refine ⟨?_, pairingConditionMuAll_of_odd_eq_bot _ fun m hm =>
    if_neg (show m ≠ 0 from fun h0 => hm (h0 ▸ ⟨0, rfl⟩))⟩
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨iSupIndep_def.2 fun i => ?_, eq_top_iff.2 (le_iSup_of_le 0 (by rw [if_pos rfl]))⟩
  by_cases hi : i = 0
  · subst hi
    rw [if_pos rfl]
    refine disjoint_bot_right.mono_right (iSup₂_le fun j hj => ?_)
    rw [if_neg hj]
  · rw [if_neg hi]
    exact disjoint_bot_left

end PairingWidening
