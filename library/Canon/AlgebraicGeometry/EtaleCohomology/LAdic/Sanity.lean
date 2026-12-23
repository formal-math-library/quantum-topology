import Canon.AlgebraicGeometry.EtaleCohomology.LAdic

universe u

open CategoryTheory Limits Opposite
open scoped TensorProduct

noncomputable section

namespace AlgebraicGeometry.Scheme

/-- On `Spec R`, `1/n ∈ 𝒪` iff `n` is a unit of `R`. Catches a definition by `n ≠ 0` in
`Γ(X, 𝒪_X)` or by a condition at one point only.
Catalogue: nt-not-notation-1-n-o-x. -/
theorem isUnitInt_Spec_iff (R : CommRingCat.{u}) (n : ℤ) :
    (Spec R).IsUnitInt n ↔ IsUnit (n : R) := by
  rw [IsUnitInt, ← isUnit_map_iff (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv, map_intCast]

/-- `1/2 ∈ 𝒪` on `Spec ℚ` (every residue characteristic is `0`). Catches a definition that is
never satisfied. Catalogue: nt-not-notation-1-n-o-x. -/
theorem isUnitInt_Spec_rat_two : (Spec (.of ℚ)).IsUnitInt 2 := by
  rw [isUnitInt_Spec_iff]
  change IsUnit ((2 : ℤ) : ℚ)
  exact isUnit_iff_ne_zero.2 (by norm_num)

/-- `1/2 ∉ 𝒪` on `Spec ℤ` (the residue field `𝔽₂` has characteristic `2`), although `2 ≠ 0`.
Catches `n ≠ 0` for `IsUnit n`, or a test at the generic point only.
Catalogue: nt-not-notation-1-n-o-x. -/
theorem not_isUnitInt_Spec_int_two : ¬ (Spec (.of ℤ)).IsUnitInt 2 := by
  rw [isUnitInt_Spec_iff]
  intro h
  change IsUnit (2 : ℤ) at h
  rcases Int.isUnit_iff.1 h with h | h <;> omega

/-- On the empty scheme `Spec 0` even `1/0 ∈ 𝒪` (the module's decision: it holds for every `n`).
Catches `n ≠ 0`, which fails in the zero ring. Catalogue: nt-not-notation-1-n-o-x. -/
theorem isUnitInt_empty_zero : (Spec (.of PUnit.{u + 1})).IsUnitInt 0 := by
  rw [isUnitInt_Spec_iff]
  exact isUnit_of_subsingleton _

/-- A limit over `ℕᵒᵖ` of `ℤ_ℓ`-modules whose terms all vanish vanishes. -/
theorem subsingleton_limit_of_subsingleton {ℓ : ℕ} [Fact ℓ.Prime]
    (D : ℕᵒᵖ ⥤ ModuleCat.{u} ℤ_[ℓ]) (h : ∀ n, Subsingleton (D.obj n)) :
    Subsingleton (limit D : ModuleCat.{u} ℤ_[ℓ]) :=
  ⟨fun x y => Concrete.limit_ext D x y fun _ => Subsingleton.elim _ _⟩

/-- `ℚ_ℓ ⊗_{ℤ_ℓ} M = 0` when `M = 0`. -/
theorem subsingleton_tensor {ℓ : ℕ} [Fact ℓ.Prime] (M : Type u) [AddCommGroup M]
    [Module ℤ_[ℓ] M] [Subsingleton M] : Subsingleton (ℚ_[ℓ] ⊗[ℤ_[ℓ]] M) :=
  subsingleton_of_forall_eq 0 fun t => t.induction_on rfl
    (fun a y => by rw [Subsingleton.elim y 0, TensorProduct.tmul_zero])
    (fun _ _ h₁ h₂ => by rw [h₁, h₂, add_zero])

/-- On an empty scheme every abelian étale sheaf is zero. -/
theorem isZero_sheaf_of_isEmpty {X : Scheme.{u}} [IsEmpty X]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) : IsZero F := by
  have htop : X.smallEtaleTopology = ⊤ := by
    rw [GrothendieckTopology.eq_top_iff]
    intro U
    have : IsEmpty U.left := ⟨fun x => isEmptyElim (show X from U.hom.base x)⟩
    have h := (ofArrows_mem_smallEtaleTopology_iff (W := U) (Z := fun _ : PEmpty.{1} => U)
      (fun e => e.elim)).2 (Set.eq_univ_of_forall fun x => isEmptyElim x)
    refine GrothendieckTopology.superset_covering _ ?_ h
    rintro V g ⟨W, a, b, ⟨e⟩, -⟩
    exact e.elim
  exact (Sheaf.isTerminalOfEqTop htop F).isZero

variable {X : Scheme.{u}} {ℓ : ℕ}

/-- The transition `Hⁱ_ét(X, Fₙ₊₁) → Hⁱ_ét(X, Fₙ)` of the inverse system is induced by
`Fₙ₊₁ → Fₙ`. -/
theorem EllAdicSystem.cohomologyDiagram_map_apply [Fact ℓ.Prime] (S : X.EllAdicSystem ℓ)
    (i n : ℕ) (y : (S.cohomologyDiagram i).obj (op (n + 1))) :
    (S.cohomologyDiagram i).map (homOfLE (n.le_add_right 1)).op y =
      (X.etaleCohomology i).map (S.π n) y := by
  unfold EllAdicSystem.cohomologyDiagram
  rw [Functor.ofOpSequence_map_homOfLE_succ]
  rfl

/-- Degenerate case: if every transition map is zero on `Hⁱ_ét`, the inverse limit is zero.
Catches the product (or the direct sum) in place of the limit.
Catalogue: nt-def-adic-cohomology. -/
theorem EllAdicSystem.cohomology_subsingleton [Fact ℓ.Prime] (S : X.EllAdicSystem ℓ) (i : ℕ)
    (h : ∀ n, (X.etaleCohomology i).map (S.π n) = 0) : Subsingleton (S.cohomology i) := by
  have key : ∀ (n : ℕ) (x : S.cohomology i), limit.π (S.cohomologyDiagram i) (op n) x = 0 := by
    intro n x
    rw [← limit.w_apply (S.cohomologyDiagram i) (homOfLE (Nat.le_add_right n 1)).op x,
      S.cohomologyDiagram_map_apply, h n]
    rfl
  exact ⟨fun x y => Concrete.limit_ext _ x y fun n => (key n.unop x).trans (key n.unop y).symm⟩

/-- Agreement with the sibling: for the constant system `(ℤ/ℓⁿ)ₙ`, `lim_n Hⁱ_ét(X, ℤ/ℓⁿ)`
built here is `etaleCohomologyEllAdic`, as `ℤ_ℓ`-modules. Catches other transition maps or another
`ℤ_ℓ`-action. For instance, it fails if `levelMap` or the constant transitions are replaced by `0`.
Catalogue: nt-def-adic-cohomology. -/
theorem constantEllAdicSystem_cohomology_iso (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) :
    Nonempty ((X.constantEllAdicSystem ℓ).cohomology i ≅ X.etaleCohomologyEllAdic ℓ i) := by
  let e : ∀ n : ℕ, ((X.constantEllAdicSystem ℓ).cohomologyDiagram i).obj (op n) ≅
      (X.etaleCohomologyZModPowModule ℓ i).obj (op n) := fun n =>
    eqToIso rfl
  have w : ∀ n : ℕ,
      ((X.constantEllAdicSystem ℓ).cohomologyDiagram i).map (homOfLE (n.le_add_right 1)).op ≫
        (e n).hom = (e (n + 1)).hom ≫
          (X.etaleCohomologyZModPowModule ℓ i).map (homOfLE (n.le_add_right 1)).op := by
    intro n
    ext y
    change ((X.constantEllAdicSystem ℓ).cohomologyDiagram i).map
        (homOfLE (n.le_add_right 1)).op y =
      (X.etaleCohomologyZModPow ℓ i).map (homOfLE (n.le_add_right 1)).op y
    rw [EllAdicSystem.cohomologyDiagram_map_apply]
    unfold etaleCohomologyZModPow
    rw [Functor.comp_map, Functor.comp_map, Functor.ofOpSequence_map_homOfLE_succ]
    rfl
  let φ := NatTrans.ofOpSequence (fun n => (e n).hom) w
  have : IsIso φ := by
    have : ∀ n, IsIso (φ.app n) := fun n => inferInstanceAs (IsIso (e n.unop).hom)
    exact NatIso.isIso_of_isIso_app φ
  exact ⟨lim.mapIso (asIso φ)⟩

/-- The transition maps `ℤ/ℓⁿ⁺¹ → ℤ/ℓⁿ` of the constant system `(ℤ/ℓⁿ)ₙ` are epimorphisms
(the system is Mittag-Leffler). Catches zero transition maps.
Catalogue: nt-def-adic-cohomology. -/
theorem epi_constantEllAdicSystem_π (X : Scheme.{u}) (ℓ n : ℕ) :
    Epi ((X.constantEllAdicSystem ℓ).π n) := by
  let φ : AddCommGrpCat.of (ULift.{u} (ZMod (ℓ ^ (n + 1)))) ⟶
      AddCommGrpCat.of (ULift.{u} (ZMod (ℓ ^ n))) :=
    AddCommGrpCat.ofHom <| (AddEquiv.ulift.symm : ZMod (ℓ ^ n) ≃+ _).toAddMonoidHom.comp <|
      (ZMod.castHom (pow_dvd_pow ℓ n.le_succ) (ZMod (ℓ ^ n))).toAddMonoidHom.comp
        AddEquiv.ulift.toAddMonoidHom
  have h : Function.Surjective φ := fun y => by
    obtain ⟨x, hx⟩ := ZMod.ringHom_surjective
      (ZMod.castHom (pow_dvd_pow ℓ n.le_succ) (ZMod (ℓ ^ n))) y.down
    exact ⟨⟨x⟩, ULift.ext _ _ hx⟩
  have : ∀ U, Epi (((Functor.const X.Etaleᵒᵖ).map φ).app U) := fun _ =>
    (AddCommGrpCat.epi_iff_surjective φ).2 h
  have := NatTrans.epi_of_epi_app ((Functor.const X.Etaleᵒᵖ).map φ)
  exact (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map_epi
    ((Functor.const X.Etaleᵒᵖ).map φ)

/-- The constant system `(ℤ/2ⁿ)ₙ` on `Spec ℚ`: an `ℓ`-adic system exists. Catalogue: nt-def-adic-cohomology. -/
theorem ellAdicSystem_nonempty : Nonempty ((Spec (.of ℚ)).EllAdicSystem 2) :=
  ⟨(Spec (.of ℚ)).constantEllAdicSystem 2⟩

/-- Degenerate case: `Hⁱ(∅, ℤ_ℓ) = 0` for every empty scheme. Catches a carrier that is not
built from the étale cohomology of `X` (for instance a constant `ℤ_ℓ`).
Catalogue: nt-def-adic-cohomology. -/
theorem ellAdicCohomology_subsingleton_of_isEmpty (X : Scheme.{u}) [IsEmpty X] (ℓ : ℕ)
    [Fact ℓ.Prime] (i : ℕ) : Subsingleton (X.ellAdicCohomology ℓ i) :=
  subsingleton_limit_of_subsingleton _ fun _ => AddCommGrpCat.subsingleton_of_isZero
    (Functor.map_isZero (X.etaleCohomology i) (isZero_sheaf_of_isEmpty _))

section CompactSupport

variable {k : Type u} [Field k] {Y : Scheme.{u}} (j : X ⟶ Y) (g : Y ⟶ Spec (.of k))
  [IsOpenImmersion j] [IsCompletion j g]
  [∀ P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}, j.etaleCompose.op.HasLeftKanExtension P]

/-- The transition maps of `(Hⁱ(X̄, j_!(ℤ/ℓⁿ)))ₙ` are the
`Hom.etaleCohomologyCompactSupport` applied to the reductions `ℤ/ℓⁿ⁺¹ → ℤ/ℓⁿ`. Catches `j_!`
or its transition maps replaced. A definition with the transition maps of `extendByZero` replaced by `0` fails here.
Catalogue: nt-def-compactly-supported-tale-cohomology. -/
theorem compactSupportCohomologyDiagram_map (ℓ : ℕ) [Fact ℓ.Prime] (i n : ℕ)
    (y : (j.etaleCohomologyCompactSupport g (f := j ≫ g) rfl i).obj
      ((X.constantEllAdicSystem ℓ).obj (n + 1))) :
    (((X.constantEllAdicSystem ℓ).extendByZero j).cohomologyDiagram i).map
        (homOfLE (n.le_add_right 1)).op y =
      (j.etaleCohomologyCompactSupport g (f := j ≫ g) rfl i).map
        ((X.constantEllAdicSystem ℓ).π n) y := by
  exact EllAdicSystem.cohomologyDiagram_map_apply ((X.constantEllAdicSystem ℓ).extendByZero j) i n y

/-- `Hⁱ_c(X, ℚ_ℓ) = 0` as soon as every `Hⁱ_c(X, ℤ/ℓⁿ)` (the
`Hom.etaleCohomologyCompactSupport`) vanishes. Catches `Hⁱ_c` built from another group, such as
the ordinary `Hⁱ(X, ℚ_ℓ)` or `Hⁱ(X̄, ℚ_ℓ)`.
Catalogue: nt-def-compactly-supported-tale-cohomology. -/
theorem compactSupportCohomology_subsingleton (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ)
    (h : ∀ n, Subsingleton ((j.etaleCohomologyCompactSupport g (f := j ≫ g) rfl i).obj
      ((X.constantEllAdicSystem ℓ).obj n))) :
    Subsingleton (compactSupportCohomology j g ℓ i) :=
  have : Subsingleton (((X.constantEllAdicSystem ℓ).extendByZero j).cohomology i) :=
    subsingleton_limit_of_subsingleton
      (((X.constantEllAdicSystem ℓ).extendByZero j).cohomologyDiagram i) fun n => h n.unop
  subsingleton_tensor (ℓ := ℓ) (((X.constantEllAdicSystem ℓ).extendByZero j).cohomology i)

/-- Degenerate case: `Hⁱ_c(∅, ℚ_ℓ) = 0`, since `j_!` of the zero sheaf is zero. Catches the
ordinary cohomology of the completion.
Catalogue: nt-def-compactly-supported-tale-cohomology. -/
theorem compactSupportCohomology_subsingleton_of_isEmpty [IsEmpty X] (ℓ : ℕ) [Fact ℓ.Prime]
    (i : ℕ) : Subsingleton (compactSupportCohomology j g ℓ i) :=
  compactSupportCohomology_subsingleton j g ℓ i fun _ =>
    AddCommGrpCat.subsingleton_of_isZero <| Functor.map_isZero (Y.etaleCohomology i) <|
      Functor.map_isZero (j.etaleExtensionByZero AddCommGrpCat.{u}) (isZero_sheaf_of_isEmpty _)

end CompactSupport

/-- `Hⁱ_c` along `j = 𝟙 X` is only admitted when `X` itself is a complete variety: the identity
is a completion only of a complete `X`. Catches the identity admitted for any `X` (then `Hⁱ_c`
would be the ordinary `Hⁱ` of a non-proper `X`).
Catalogue: nt-def-compactly-supported-tale-cohomology. -/
theorem isCompleteVariety_of_isCompletion_id {k : Type u} [Field k] (g : X ⟶ Spec (.of k))
    [h : IsCompletion (𝟙 X) g] : IsCompleteVariety g :=
  h.isCompleteVariety

variable {m : ℤ}

/-- `c • ζ^{⊗m}` depends only on `c mod n`. -/
theorem TateTwistSheaf.nsmul_gen_congr {n : ℕ} (T : X.TateTwistSheaf n m) (U : X.Etale)
    (ζ : Γ(U.left, ⊤)) (hζ : ζ ^ n = 1) (hu : ∀ k, 0 < k → k < n → IsUnit (ζ ^ k - 1))
    {c d : ℕ} (h : c ≡ d [MOD n]) : c • T.gen U ζ hζ hu = d • T.gen U ζ hζ hu := by
  have h0 : n • T.gen U ζ hζ hu = 0 := by
    have := congrArg (AddMonoidHom.mk' (fun φ : T.sheaf ⟶ T.sheaf =>
      φ.hom.app (op U) (T.gen U ζ hζ hu)) fun φ ψ => rfl) T.nsmul_id
    rw [map_nsmul, map_zero] at this
    exact this
  exact nsmul_eq_nsmul_iff_modEq.2 (h.of_dvd (addOrderOf_dvd_of_nsmul_eq_zero h0))

/-- On `(ℤ/n)(1) = μ_n` the substitution `ζ ↦ ζᵃ` acts as multiplication by `a` (the
mod-`n` cyclotomic character), for any `n`, e.g. `n = 6`. Catches the dual twist `a⁻¹`.
Catalogue: nt-def-tate-twist-2. -/
theorem TateTwistSheaf.gen_pow_one {n : ℕ} (T : X.TateTwistSheaf n 1) (U : X.Etale)
    (ζ : Γ(U.left, ⊤)) (hζ : ζ ^ n = 1) (hu : ∀ k, 0 < k → k < n → IsUnit (ζ ^ k - 1)) (a : ℕ)
    (ha : a.Coprime n) (hζ' : (ζ ^ a) ^ n = 1)
    (hu' : ∀ k, 0 < k → k < n → IsUnit ((ζ ^ a) ^ k - 1)) :
    T.gen U (ζ ^ a) hζ' hu' = a • T.gen U ζ hζ hu := by
  rw [T.gen_pow U ζ hζ hu a ha hζ' hu', zpow_one, ZMod.coe_unitOfCoprime, ZMod.val_natCast]
  exact T.nsmul_gen_congr U ζ hζ hu (Nat.mod_modEq a _)

/-- Freeness: over a nonempty `U`, `ζ^{⊗m}` is nonzero in `(ℤ/n)(m)` for `n > 1`, so the zero
sheaf is not a Tate twist. Catches the freeness law dropped.
Catalogue: nt-def-tate-twist-2. -/
theorem TateTwistSheaf.gen_ne_zero {n : ℕ} (hn : 1 < n) (T : X.TateTwistSheaf n m)
    (U : X.Etale) [Nonempty U.left] (ζ : Γ(U.left, ⊤)) (hζ : ζ ^ n = 1)
    (hu : ∀ k, 0 < k → k < n → IsUnit (ζ ^ k - 1)) : T.gen U ζ hζ hu ≠ 0 := by
  intro h
  have hd := T.dvd_of_nsmul_gen U ζ hζ hu 1 (by rw [one_smul, h])
  have := Nat.le_of_dvd one_pos hd
  omega

/-- On `(ℤ/ℓⁿ)(1)` the substitution `ζ ↦ ζᵃ` acts as multiplication by `a`. Catches the
dual twist `a⁻¹` at the levels of the system.
Catalogue: nt-def-tate-twist-2. -/
theorem TateTwist.gen_pow_one (T : X.TateTwist ℓ 1) (n : ℕ) (U : X.Etale) (ζ : Γ(U.left, ⊤))
    (hζ : ζ ^ ℓ ^ n = 1) (hu : ∀ k, 0 < k → k < ℓ ^ n → IsUnit (ζ ^ k - 1)) (a : ℕ)
    (ha : a.Coprime (ℓ ^ n)) (hζ' : (ζ ^ a) ^ ℓ ^ n = 1)
    (hu' : ∀ k, 0 < k → k < ℓ ^ n → IsUnit ((ζ ^ a) ^ k - 1)) :
    T.gen n U (ζ ^ a) hζ' hu' = a • T.gen n U ζ hζ hu :=
  (T.level n).gen_pow_one U ζ hζ hu a ha hζ' hu'

/-- Degenerate case `m = 0`: `(ℤ/ℓⁿ)(0) = ℤ/ℓⁿ`, so `ζ^{⊗0}` does not depend on `ζ`. Catches an
off-by-one twist. Catalogue: nt-def-tate-twist-2. -/
theorem TateTwist.gen_pow_zero (T : X.TateTwist ℓ 0) (n : ℕ) (U : X.Etale) (ζ : Γ(U.left, ⊤))
    (hζ : ζ ^ ℓ ^ n = 1) (hu : ∀ k, 0 < k → k < ℓ ^ n → IsUnit (ζ ^ k - 1)) (a : ℕ)
    (ha : a.Coprime (ℓ ^ n)) (hζ' : (ζ ^ a) ^ ℓ ^ n = 1)
    (hu' : ∀ k, 0 < k → k < ℓ ^ n → IsUnit ((ζ ^ a) ^ k - 1)) :
    T.gen n U (ζ ^ a) hζ' hu' = T.gen n U ζ hζ hu := by
  rw [T.gen_pow n U ζ hζ hu a ha hζ' hu', zpow_zero, Units.val_one, ZMod.val_one_eq_one_mod]
  exact ((T.level n).nsmul_gen_congr U ζ hζ hu (Nat.mod_modEq 1 _)).trans (one_smul ℕ _)

/-- Freeness on the system: for `ℓ` prime and `n > 0`, `ζ^{⊗m}` is nonzero over a nonempty `U`.
Catches the zero system. Catalogue: nt-def-tate-twist-2. -/
theorem TateTwist.gen_ne_zero [Fact ℓ.Prime] (T : X.TateTwist ℓ m) (n : ℕ) (hn : 0 < n)
    (U : X.Etale) [Nonempty U.left] (ζ : Γ(U.left, ⊤)) (hζ : ζ ^ ℓ ^ n = 1)
    (hu : ∀ k, 0 < k → k < ℓ ^ n → IsUnit (ζ ^ k - 1)) : T.gen n U ζ hζ hu ≠ 0 :=
  (T.level n).gen_ne_zero (Nat.one_lt_pow hn.ne' (Fact.out : ℓ.Prime).one_lt) U ζ hζ hu

/-- The transition `(ℤ/ℓⁿ⁺¹)(m) → (ℤ/ℓⁿ)(m)` sends `ζ^{⊗m}` to `(ζ^ℓ)^{⊗m}` (for `m = 1`, the
`ℓ`th-power map `μ_{ℓⁿ⁺¹} → μ_{ℓⁿ}`), not to `ζ^{⊗m}` (the field `π_gen` restated).
Catalogue: nt-def-tate-twist-2. -/
theorem TateTwist.π_gen_pow (T : X.TateTwist ℓ m) (n : ℕ) (U : X.Etale) (ζ : Γ(U.left, ⊤))
    (hζ : ζ ^ ℓ ^ (n + 1) = 1) (hu : ∀ k, 0 < k → k < ℓ ^ (n + 1) → IsUnit (ζ ^ k - 1))
    (hζ' : (ζ ^ ℓ) ^ ℓ ^ n = 1) (hu' : ∀ k, 0 < k → k < ℓ ^ n → IsUnit ((ζ ^ ℓ) ^ k - 1)) :
    (T.π n).hom.app (op U) (T.gen (n + 1) U ζ hζ hu) = T.gen n U (ζ ^ ℓ) hζ' hu' :=
  T.π_gen n U ζ hζ hu hζ' hu'

/-- The transition `(ℤ/ℓⁿ⁺¹)(m) → (ℤ/ℓⁿ)(m)` is nonzero on `ζ^{⊗m}` for `ℓ` prime, `n > 0` and a
nonempty `U`: it sends `ζ^{⊗m}` to `(ζ^ℓ)^{⊗m}`, which is free. Catches a transition law that
admits zero transition maps (`π_gen` with target `ζ^{⊗m}` is unsatisfiable over a nonempty
`U`, so it imposes no law). Catalogue: nt-def-tate-twist-2. -/
theorem TateTwist.π_gen_ne_zero [Fact ℓ.Prime] (T : X.TateTwist ℓ m) (n : ℕ) (hn : 0 < n)
    (U : X.Etale) [Nonempty U.left] (ζ : Γ(U.left, ⊤)) (hζ : ζ ^ ℓ ^ (n + 1) = 1)
    (hu : ∀ k, 0 < k → k < ℓ ^ (n + 1) → IsUnit (ζ ^ k - 1)) :
    (T.π n).hom.app (op U) (T.gen (n + 1) U ζ hζ hu) ≠ 0 := by
  have hℓ : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  have hζ' : (ζ ^ ℓ) ^ ℓ ^ n = 1 := by rw [← pow_mul, ← pow_succ']; exact hζ
  have hu' : ∀ k, 0 < k → k < ℓ ^ n → IsUnit ((ζ ^ ℓ) ^ k - 1) := fun k hk hk' => by
    rw [← pow_mul]
    exact hu _ (Nat.mul_pos hℓ hk) (by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left hk' hℓ)
  rw [T.π_gen n U ζ hζ hu hζ' hu']
  exact T.gen_ne_zero n hn U (ζ ^ ℓ) hζ' hu'

variable (X) (ℓ) [Fact ℓ.Prime]

/-- `bᵢ = r` when `Hⁱ(X, ℚ_ℓ) ≅ ℚ_ℓʳ`. Catches a rank over `ℤ_ℓ` of `Hⁱ(X, ℤ_ℓ)` or a
dimension of another space. Catalogue: nt-def-adic-betti-number. -/
theorem ellAdicBettiNumber_eq (i r : ℕ)
    (e : X.rationalEllAdicCohomology ℓ i ≃ₗ[ℚ_[ℓ]] (Fin r → ℚ_[ℓ])) :
    X.ellAdicBettiNumber ℓ i = r := by
  rw [ellAdicBettiNumber, e.finrank_eq, Module.finrank_fin_fun]

/-- Degenerate case: `Hⁱ(X, ℤ_ℓ) = 0` gives `bᵢ = 0`. Catches `Hⁱ(X, ℚ_ℓ)` built from the wrong
degree. Catalogue: nt-def-adic-betti-number. -/
theorem ellAdicBettiNumber_eq_zero (i : ℕ) [Subsingleton (X.ellAdicCohomology ℓ i)] :
    X.ellAdicBettiNumber ℓ i = 0 := by
  have : Subsingleton (X.rationalEllAdicCohomology ℓ i) :=
    subsingleton_tensor (ℓ := ℓ) (X.ellAdicCohomology ℓ i)
  exact Module.finrank_zero_of_subsingleton

/-- Only `b₁ = 1` nonzero gives `e = -1`: odd degrees count negatively. Catches a missing sign or
`(-1)^{i+1}`. Catalogue: nt-def-euler-characteristic-topological-l-adic. -/
theorem ellAdicEulerCharacteristic_eq_neg_one
    (h : ∀ i, X.ellAdicBettiNumber ℓ i = if i = 1 then 1 else 0) :
    X.ellAdicEulerCharacteristic ℓ = -1 := by
  change ∑ᶠ i : ℕ, (-1) ^ i * (X.ellAdicBettiNumber ℓ i : ℤ) = _
  rw [finsum_eq_single _ 1 fun i hi => by
    simp only [Int.reduceNeg, h, hi, ↓reduceIte, CharP.cast_eq_zero, mul_zero]]
  simp only [Int.reduceNeg, pow_one, h, ↓reduceIte, Nat.cast_one, mul_one]

/-- For a surface (`bᵢ = 0` for `i > 4`), `e = ∑_{i=0}^{4} (-1)ⁱ bᵢ`, the source's formula.
Catches a sum over the wrong range.
Catalogue: nt-def-euler-characteristic-topological-l-adic. -/
theorem ellAdicEulerCharacteristic_surface (h : ∀ i, 4 < i → X.ellAdicBettiNumber ℓ i = 0) :
    X.ellAdicEulerCharacteristic ℓ =
      ∑ i ∈ Finset.range 5, (-1) ^ i * (X.ellAdicBettiNumber ℓ i : ℤ) := by
  rw [ellAdicEulerCharacteristic,
    GradedObject.eulerChar_eq_sum_finSet_of_finrankSupport_subset _ _ (Finset.range 5)]
  · rfl
  · rw [GradedObject.finrankSupport_subset_iff]
    intro i hi
    simp only [Finset.coe_range, Set.mem_Iio, not_lt] at hi
    exact h i (by omega)

/-- Degenerate case: the Euler characteristic of an empty scheme is `0`. Catches a constant
offset (such as `e = 1` for a point counted on every scheme).
Catalogue: nt-def-euler-characteristic-topological-l-adic. -/
theorem ellAdicEulerCharacteristic_of_isEmpty [IsEmpty X] : X.ellAdicEulerCharacteristic ℓ = 0 := by
  have h : ∀ i, X.ellAdicBettiNumber ℓ i = 0 := fun i =>
    have := ellAdicCohomology_subsingleton_of_isEmpty X ℓ i
    ellAdicBettiNumber_eq_zero X ℓ i
  change ∑ᶠ i : ℕ, (-1) ^ i * (X.ellAdicBettiNumber ℓ i : ℤ) = 0
  simp only [h, Nat.cast_zero, mul_zero, finsum_zero]

variable {X} {k : Type u} [Field k]

/-- `1 × σ` lies over `Spec σ`. Catches `1 × 𝟙` (the identity).
Catalogue: nt-con-automorphism-1-of-the-base-changed-variety-and-diagram-relat. -/
theorem geometricBaseChangeMap_snd (f : X ⟶ Spec (.of k))
    (σ : AlgebraicClosure k →ₐ[k] AlgebraicClosure k) :
    geometricBaseChangeMap f σ ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) :=
  pullback.lift_snd _ _ _

/-- `1 × σ` is the identity on the factor `X`. Catches a map moving the `X` factor.
Catalogue: nt-con-automorphism-1-of-the-base-changed-variety-and-diagram-relat. -/
theorem geometricBaseChangeMap_fst (f : X ⟶ Spec (.of k))
    (σ : AlgebraicClosure k →ₐ[k] AlgebraicClosure k) :
    geometricBaseChangeMap f σ ≫ pullback.fst _ _ = pullback.fst _ _ :=
  (pullback.lift_fst _ _ _).trans (Category.comp_id _)

/-- Degenerate case `σ = id`: `1 × id = 𝟙`.
Catalogue: nt-con-automorphism-1-of-the-base-changed-variety-and-diagram-relat. -/
theorem geometricBaseChangeMap_id (f : X ⟶ Spec (.of k)) :
    geometricBaseChangeMap f (AlgHom.id k (AlgebraicClosure k)) = 𝟙 _ := by
  apply pullback.hom_ext <;>
    simp only [geometricBaseChangeMap, pullback.map, Category.comp_id, AlgHom.toRingHom_eq_coe,
      AlgHom.id_toRingHom, CommRingCat.ofHom_id, Spec.map_id, pullback.lift_fst_snd] <;> rfl

/-- The arithmetic Frobenius base change lies over `Spec` of `x ↦ x^q`, not of its inverse (the
geometric Frobenius). A definition with `σ` replaced by `σ⁻¹` fails here.
Catalogue: nt-con-automorphism-1-of-the-base-changed-variety-and-diagram-relat. -/
theorem arithmeticFrobeniusBaseChange_snd [Fintype k] (f : X ⟶ Spec (.of k))
    (φ : AlgebraicClosure k →+* AlgebraicClosure k) (hφ : ∀ x, φ x = x ^ Fintype.card k) :
    arithmeticFrobeniusBaseChange f ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom φ) := by
  have : (FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k) :
      AlgebraicClosure k →ₐ[k] AlgebraicClosure k).toRingHom = φ :=
    RingHom.ext fun x => by
      simp only [AlgHom.toRingHom_eq_coe, AlgEquiv.toAlgHom_toRingHom, RingHom.coe_coe,
        FiniteField.frobeniusAlgEquivOfAlgebraic_apply, hφ]
  rw [arithmeticFrobeniusBaseChange, geometricBaseChangeMap_snd, this]

end AlgebraicGeometry.Scheme
