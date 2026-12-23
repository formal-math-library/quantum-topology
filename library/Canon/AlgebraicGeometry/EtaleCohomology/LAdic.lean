import Canon.AlgebraicGeometry.EtaleCohomology.CompactSupport
import Canon.AlgebraicGeometry.Variety.Nonsingular
import Mathlib.Algebra.Homology.EulerCharacteristic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.RingHoms

universe u

open CategoryTheory Limits Opposite
open scoped TensorProduct

noncomputable section

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u})

/-- `1/n ∈ 𝒪_X`: the image of the integer `n` in `Γ(X, 𝒪_X)` is a unit, equivalently every
residue field of `X` has characteristic not dividing `n`.
Original citation: Poonen (2017), Rational points on varieties, §7.5.3.
See more: Stacks Project, chapter Brauer Groups; Gille, Introduction to reductive group schemes over
rings.
Catalogue: nt-not-notation-1-n-o-x. -/
def IsUnitInt (n : ℤ) : Prop :=
  IsUnit (n : Γ(X, ⊤))

/-- An `ℓ`-adic projective system on `X_ét`: abelian sheaves `Fₙ` with `ℓⁿ Fₙ = 0` and
transition maps `Fₙ₊₁ → Fₙ`, such as `(ℤ/ℓⁿ)ₙ` or `((ℤ/ℓⁿ)(m))ₙ`.
Original citation: Poonen (2017), Rational points on varieties, Definition 7.5.4.
See more: Stacks Project, Tags 03UM and 03UT; Kindler and Rülling, Introductory course on ℓ-adic
sheaves, arXiv:1409.6899, Definition 8.1.
Catalogue: nt-def-adic-cohomology. -/
structure EllAdicSystem (ℓ : ℕ) where
  /-- The sheaf `Fₙ`. -/
  obj : ℕ → Sheaf X.smallEtaleTopology AddCommGrpCat.{u}
  /-- The transition map `Fₙ₊₁ → Fₙ`. -/
  π : ∀ n, obj (n + 1) ⟶ obj n
  /-- `ℓⁿ` kills `Fₙ`. -/
  nsmul_id : ∀ n, ℓ ^ n • 𝟙 (obj n) = 0

namespace EllAdicSystem

variable {X} {ℓ : ℕ} (S : X.EllAdicSystem ℓ)

section NotationPlumbing

/-- `ℓⁿ⁺¹` kills `Hⁱ_ét(X, Fₙ)` (already `ℓⁿ` does): `Hⁱ_ét(X, -)` is additive.
Original citation: Poonen (2017), Rational points on varieties, Definition 7.5.4.
See more: Stacks Project, Tag 03UM.
Catalogue: nt-def-adic-cohomology. -/
theorem pow_succ_nsmul_etaleCohomology (i n : ℕ) (y : (X.etaleCohomology i).obj (S.obj n)) :
    ℓ ^ (n + 1) • y = 0 := by
  have h := congrArg (fun f => ((X.etaleCohomology i).map f).hom y) (S.nsmul_id n)
  simp only [Functor.map_nsmul, CategoryTheory.Functor.map_id, AddCommGrpCat.hom_nsmul,
    AddCommGrpCat.hom_id, AddMonoidHom.nsmul_apply, AddMonoidHom.id_apply, Functor.map_zero,
    AddCommGrpCat.hom_zero, AddMonoidHom.zero_apply] at h
  rw [pow_succ', mul_smul, h, smul_zero]

/-- The extension by zero `j_!` of étale abelian sheaves along an étale `j` is additive: it is
`a ∘ Lan ∘ forget`, and the left Kan extension is a left adjoint.
Original citation: Poonen (2017), Rational points on varieties, Remark 7.5.19.
See more: Ducros, Étale cohomology of schemes and analytic spaces, arXiv:1101.0683; Stacks Project,
Tag 0F7H.
Catalogue: nt-def-compactly-supported-tale-cohomology. -/
instance etaleExtensionByZero_additive {Y : Scheme.{u}} (j : X ⟶ Y) [AlgebraicGeometry.Etale j]
    [∀ P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}, j.etaleCompose.op.HasLeftKanExtension P] :
    (j.etaleExtensionByZero AddCommGrpCat.{u}).Additive := by
  have : (j.etaleExtensionByZeroPresheaf AddCommGrpCat.{u}).IsLeftAdjoint :=
    ⟨_, ⟨j.etaleCompose.op.lanAdjunction AddCommGrpCat.{u}⟩⟩
  have : HasBinaryBiproducts (X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) :=
    HasBinaryBiproducts.of_hasBinaryProducts
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts
    (j.etaleExtensionByZeroPresheaf AddCommGrpCat.{u})
  have : (j.etaleExtensionByZeroPresheaf AddCommGrpCat.{u}).Additive :=
    Functor.additive_of_preservesBinaryBiproducts _
  exact inferInstanceAs (sheafToPresheaf _ _ ⋙ j.etaleExtensionByZeroPresheaf _ ⋙
    presheafToSheaf _ _).Additive

end NotationPlumbing

/-- The `ℤ_ℓ`-module structure on `Hⁱ_ét(X, Fₙ)` through `ℤ_ℓ → ℤ/ℓⁿ⁺¹`, as in
`etaleCohomologyZModPowObjModule`.
Original citation: Poonen (2017), Rational points on varieties, Definition 7.5.4.
See more: Stacks Project, Tag 03UM.
Catalogue: nt-def-adic-cohomology. -/
abbrev levelModule [Fact ℓ.Prime] (i n : ℕ) :
    Module ℤ_[ℓ] ((X.etaleCohomology i).obj (S.obj n)) :=
  letI := AddCommGroup.zmodModule (S.pow_succ_nsmul_etaleCohomology i n)
  Module.compHom _ (PadicInt.toZModPow (p := ℓ) (n + 1))

/-- The `ℤ_ℓ`-linear map `Hⁱ_ét(X, Fₙ₊₁) → Hⁱ_ét(X, Fₙ)` induced by `Fₙ₊₁ → Fₙ`.
Original citation: Poonen (2017), Rational points on varieties, Definition 7.5.4.
See more: Stacks Project, Tag 03UM.
Catalogue: nt-def-adic-cohomology. -/
def levelMap [Fact ℓ.Prime] (i n : ℕ) :
    letI := S.levelModule i (n + 1)
    letI := S.levelModule i n
    (X.etaleCohomology i).obj (S.obj (n + 1)) →ₗ[ℤ_[ℓ]] (X.etaleCohomology i).obj (S.obj n) :=
  letI := S.levelModule i (n + 1)
  letI := S.levelModule i n
  have hc (k : ℕ) (c : ℤ_[ℓ]) (y : (X.etaleCohomology i).obj (S.obj k)) :
      (letI := S.levelModule i k; c • y) = (PadicInt.toZModPow (p := ℓ) (k + 1) c).val • y := by
    let _ := AddCommGroup.zmodModule (S.pow_succ_nsmul_etaleCohomology i k)
    change (PadicInt.toZModPow (k + 1) c) • y = _
    conv_lhs => rw [← ZMod.natCast_zmod_val (PadicInt.toZModPow (k + 1) c)]
    exact Nat.cast_smul_eq_nsmul _ _ _
  { toFun := (X.etaleCohomology i).map (S.π n)
    map_add' := map_add _
    map_smul' := fun c y => by
      rw [RingHom.id_apply, hc, hc, map_nsmul]
      let _ := AddCommGroup.zmodModule (S.pow_succ_nsmul_etaleCohomology i n)
      rw [← Nat.cast_smul_eq_nsmul (ZMod (ℓ ^ (n + 1))),
        ← Nat.cast_smul_eq_nsmul (ZMod (ℓ ^ (n + 1))), ZMod.natCast_zmod_val,
        ← ZMod.cast_eq_val, PadicInt.cast_toZModPow _ _ (by omega)] }

/-- The inverse system `n ↦ Hⁱ_ét(X, Fₙ)` of `ℤ_ℓ`-modules (`ℓ` prime).
Original citation: Poonen (2017), Rational points on varieties, Definition 7.5.4.
See more: Stacks Project, Tags 03UM and 03UT; Kindler and Rülling, Introductory course on ℓ-adic
sheaves, arXiv:1409.6899, Definition 8.1.
Catalogue: nt-def-adic-cohomology. -/
def cohomologyDiagram [Fact ℓ.Prime] (i : ℕ) : ℕᵒᵖ ⥤ ModuleCat.{u} ℤ_[ℓ] :=
  Functor.ofOpSequence (X := fun n =>
    letI := S.levelModule i n
    ModuleCat.of ℤ_[ℓ] ((X.etaleCohomology i).obj (S.obj n)))
    fun n =>
      letI := S.levelModule i (n + 1)
      letI := S.levelModule i n
      ModuleCat.ofHom (S.levelMap i n)

/-- `Hⁱ(X, F) = lim_n Hⁱ_ét(X, Fₙ)`, the inverse limit of `ℤ_ℓ`-modules (`ℓ` prime).
Original citation: Poonen (2017), Rational points on varieties, Definition 7.5.4.
See more: Stacks Project, Tags 03UM and 03UT; Kindler and Rülling, Introductory course on ℓ-adic
sheaves, arXiv:1409.6899, Definition 8.1.
Catalogue: nt-def-adic-cohomology. -/
def cohomology [Fact ℓ.Prime] (i : ℕ) : ModuleCat.{u} ℤ_[ℓ] :=
  limit (S.cohomologyDiagram i)

/-- `Hⁱ(X, F ⊗ ℚ_ℓ) = ℚ_ℓ ⊗_{ℤ_ℓ} Hⁱ(X, F)`, a `ℚ_ℓ`-vector space through the left factor.
Original citation: Poonen (2017), Rational points on varieties, Definition 7.5.4.
See more: Stacks Project, Tags 03UM and 03UT; Kindler and Rülling, Introductory course on ℓ-adic
sheaves, arXiv:1409.6899, Definition 8.1.
Catalogue: nt-def-adic-cohomology. -/
abbrev rationalCohomology [Fact ℓ.Prime] (i : ℕ) : Type u :=
  ℚ_[ℓ] ⊗[ℤ_[ℓ]] S.cohomology i

/-- The `ℓ`-adic system `(j_! Fₙ)ₙ` on `Y_ét` for an étale `j : X ⟶ Y` (an open immersion in
the usual setting), with `j_!` the `Hom.etaleExtensionByZero`.
Original citation: Poonen (2017), Rational points on varieties, Remark 7.5.19.
See more: Ducros, Étale cohomology of schemes and analytic spaces, arXiv:1101.0683; Stacks Project,
Tag 0F7H.
Catalogue: nt-def-compactly-supported-tale-cohomology. -/
def extendByZero {Y : Scheme.{u}} (j : X ⟶ Y) [AlgebraicGeometry.Etale j]
    [∀ P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}, j.etaleCompose.op.HasLeftKanExtension P] :
    Y.EllAdicSystem ℓ where
  obj n := (j.etaleExtensionByZero AddCommGrpCat.{u}).obj (S.obj n)
  π n := (j.etaleExtensionByZero AddCommGrpCat.{u}).map (S.π n)
  nsmul_id n := by
    rw [← CategoryTheory.Functor.map_id, ← Functor.map_nsmul, S.nsmul_id n, Functor.map_zero]

end EllAdicSystem

/-- The constant `ℓ`-adic system `(ℤ/ℓⁿ)ₙ` on `X_ét` (Mathlib's `constantSheaf`), with the
reductions `ℤ/ℓⁿ⁺¹ → ℤ/ℓⁿ` of the `etaleCohomologyZModPow` as transition maps.
Original citation: Poonen (2017), Rational points on varieties, Definition 7.5.4.
See more: Stacks Project, Tags 03UM and 03UT; Kindler and Rülling, Introductory course on ℓ-adic
sheaves, arXiv:1409.6899, Definition 8.1.
Catalogue: nt-def-adic-cohomology. -/
def constantEllAdicSystem (ℓ : ℕ) : X.EllAdicSystem ℓ where
  obj n := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj
    (.of (ULift.{u} (ZMod (ℓ ^ n))))
  π n := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map <| AddCommGrpCat.ofHom <|
    (AddEquiv.ulift.symm : ZMod (ℓ ^ n) ≃+ _).toAddMonoidHom.comp <|
      (ZMod.castHom (pow_dvd_pow ℓ n.le_succ) (ZMod (ℓ ^ n))).toAddMonoidHom.comp
        AddEquiv.ulift.toAddMonoidHom
  nsmul_id n := by
    have h : ℓ ^ n • 𝟙 (AddCommGrpCat.of (ULift.{u} (ZMod (ℓ ^ n)))) = 0 := by
      ext ⟨a⟩
      change (ℓ ^ n : ℕ) • a = 0
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rw [← CategoryTheory.Functor.map_id, ← Functor.map_nsmul, h, Functor.map_zero]

/-- The `ℓ`-adic cohomology `Hⁱ(X, ℤ_ℓ) = lim_n Hⁱ_ét(X, ℤ/ℓⁿ)`, a `ℤ_ℓ`-module: `Scheme.etaleCohomologyEllAdic`.
Original citation: Poonen (2017), Rational points on varieties, Definition 7.5.4.
See more: Stacks Project, Tags 03UM and 03UT; Kindler and Rülling, Introductory course on ℓ-adic
sheaves, arXiv:1409.6899, Definition 8.1.
Catalogue: nt-def-adic-cohomology. -/
abbrev ellAdicCohomology (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) : Type u :=
  X.etaleCohomologyEllAdic ℓ i

/-- The `ℓ`-adic cohomology `Hⁱ(X, ℚ_ℓ) = ℚ_ℓ ⊗_{ℤ_ℓ} Hⁱ(X, ℤ_ℓ)`, a `ℚ_ℓ`-vector space: the
`Scheme.etaleCohomologyEllAdicRat`.
Original citation: Poonen (2017), Rational points on varieties, Definition 7.5.4.
See more: Stacks Project, Tags 03UM and 03UT; Kindler and Rülling, Introductory course on ℓ-adic
sheaves, arXiv:1409.6899, Definition 8.1.
Catalogue: nt-def-adic-cohomology. -/
abbrev rationalEllAdicCohomology (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) : Type u :=
  X.etaleCohomologyEllAdicRat ℓ i

variable {X}

/-- Compactly supported ℓ-adic cohomology `Hⁱ_c(X, ℚ_ℓ) = ℚ_ℓ ⊗ lim_n Hⁱ(X̄_ét, j_!(ℤ/ℓⁿ))` of a
`k`-scheme `X` (structure map `j ≫ g`), for a completion `j : X ↪ X̄` over `k`: an open immersion
with dense image into a complete `k`-variety `g : X̄ → Spec k` (`IsCompletion j g`). Its `n`th
group `Hⁱ(X̄, j_!(ℤ/ℓⁿ))` is the `Hom.etaleCohomologyCompactSupport j g rfl i` at `ℤ/ℓⁿ`.
Original citation: Poonen (2017), Rational points on varieties, Remark 7.5.19.
See more: Stacks Project, More Étale Cohomology, §9, Definition 12.1; Étale Cohomology, Definition
70.1; The Trace Formula, Definition 18.8; Ducros, Étale cohomology of schemes and analytic spaces,
arXiv:1101.0683.
Catalogue: nt-def-compactly-supported-tale-cohomology. -/
abbrev compactSupportCohomology {k : Type u} [Field k] {Y : Scheme.{u}} (j : X ⟶ Y)
    (g : Y ⟶ Spec (.of k)) [IsOpenImmersion j] [IsCompletion j g]
    [∀ P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}, j.etaleCompose.op.HasLeftKanExtension P]
    (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) : Type u :=
  ((X.constantEllAdicSystem ℓ).extendByZero j).rationalCohomology i

variable (X)

/-- The Tate twist `(ℤ/n)(m)` on `X_ét` (`μ_n^{⊗m}`, or `Hom(μ_n^{⊗-m}, ℤ/n)` for `m < 0`). It is
an abelian sheaf killed by `n`, with sections `gen U ζ = ζ^{⊗m}`, one for each `ζ ∈ Γ(U, 𝒪)` that
is a primitive `n`th root of unity in every residue field (`ζⁿ = 1`, and `ζᵏ - 1` is a unit for
`0 < k < n`). The laws are `(ζᵃ)^{⊗m} = aᵐ ζ^{⊗m}` for `a` prime to `n`, compatibility with
restriction, freeness over a nonempty `U`, and local generation. A standard treatment has `n > 0` and
`1/n ∈ 𝒪_X`; these are hypotheses of statements (without `1/n ∈ 𝒪_X` there is none).
Original citation: Poonen (2017), Rational points on varieties, Definition 7.5.8.
See more: Colliot-Thélène, Skorobogatov, The Brauer–Grothendieck group (31 Oct 2019 draft), §2.3.1;
Schreieder, Unramified cohomology, algebraic cycles and rationality, arXiv:2106.01057; Anschütz,
Lecture notes on étale cohomology.
Catalogue: nt-def-tate-twist-2. -/
structure TateTwistSheaf (n : ℕ) (m : ℤ) where
  /-- The sheaf `(ℤ/n)(m)`. -/
  sheaf : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}
  /-- `n` kills it. -/
  nsmul_id : n • 𝟙 sheaf = 0
  /-- The section `ζ^{⊗m}` over `U`. -/
  gen (U : X.Etale) (ζ : Γ(U.left, ⊤)) (hζ : ζ ^ n = 1)
    (hu : ∀ k, 0 < k → k < n → IsUnit (ζ ^ k - 1)) : sheaf.obj.obj (op U)
  gen_pow (U : X.Etale) (ζ : Γ(U.left, ⊤)) hζ hu (a : ℕ) (ha : a.Coprime n) hζ' hu' :
    gen U (ζ ^ a) hζ' hu' =
      (((ZMod.unitOfCoprime a ha ^ m : (ZMod n)ˣ) : ZMod n).val • gen U ζ hζ hu)
  map_gen {U V : X.Etale} (f : V ⟶ U) (ζ : Γ(U.left, ⊤)) hζ hu hζ' hu' :
    sheaf.obj.map f.op (gen U ζ hζ hu) = gen V (f.left.appTop.hom ζ) hζ' hu'
  dvd_of_nsmul_gen (U : X.Etale) [Nonempty U.left] (ζ : Γ(U.left, ⊤)) hζ hu (c : ℕ) :
    c • gen U ζ hζ hu = 0 → n ∣ c
  generates (U : X.Etale) (s : sheaf.obj.obj (op U)) :
    ∃ R ∈ X.smallEtaleTopology U, ∀ ⦃V : X.Etale⦄ (f : V ⟶ U), R f →
      ∃ (ζ : Γ(V.left, ⊤)) (hζ : ζ ^ n = 1)
        (hu : ∀ k, 0 < k → k < n → IsUnit (ζ ^ k - 1)) (c : ℕ),
        sheaf.obj.map f.op s = c • gen V ζ hζ hu

/-- A Tate twist `((ℤ/ℓⁿ)(m))ₙ` on `X_ét`: an `ℓ`-adic system whose `n`th sheaf carries the data
and laws of `TateTwistSheaf X (ℓ ^ n) m` (`TateTwist.level`), and whose transition maps send
`ζ^{⊗m}` to `(ζ^ℓ)^{⊗m}`. Then `Hⁱ(X, ℤ_ℓ(m)) = T.cohomology i` and
`Hⁱ(X, ℚ_ℓ(m)) = T.rationalCohomology i`.
Original citation: Poonen (2017), Rational points on varieties, Definition 7.5.8.
See more: Colliot-Thélène, Skorobogatov, The Brauer–Grothendieck group (31 Oct 2019 draft), §2.3.1;
Schreieder, Unramified cohomology, algebraic cycles and rationality, arXiv:2106.01057; Anschütz,
Lecture notes on étale cohomology.
See more: deligne-bourbaki-355, §3, (3.2).
See more: deligne-weil-1, (2.13).
Catalogue: nt-def-tate-twist-2. -/
structure TateTwist (ℓ : ℕ) (m : ℤ) extends X.EllAdicSystem ℓ where
  /-- The section `ζ^{⊗m}` over `U`. -/
  gen (n : ℕ) (U : X.Etale) (ζ : Γ(U.left, ⊤)) (hζ : ζ ^ ℓ ^ n = 1)
    (hu : ∀ k, 0 < k → k < ℓ ^ n → IsUnit (ζ ^ k - 1)) : (obj n).obj.obj (op U)
  gen_pow (n : ℕ) (U : X.Etale) (ζ : Γ(U.left, ⊤)) hζ hu (a : ℕ) (ha : a.Coprime (ℓ ^ n)) hζ' hu' :
    gen n U (ζ ^ a) hζ' hu' =
      (((ZMod.unitOfCoprime a ha ^ m : (ZMod (ℓ ^ n))ˣ) : ZMod (ℓ ^ n)).val • gen n U ζ hζ hu)
  map_gen (n : ℕ) {U V : X.Etale} (f : V ⟶ U) (ζ : Γ(U.left, ⊤)) hζ hu hζ' hu' :
    (obj n).obj.map f.op (gen n U ζ hζ hu) = gen n V (f.left.appTop.hom ζ) hζ' hu'
  π_gen (n : ℕ) (U : X.Etale) (ζ : Γ(U.left, ⊤)) hζ hu hζ' hu' :
    (π n).hom.app (op U) (gen (n + 1) U ζ hζ hu) = gen n U (ζ ^ ℓ) hζ' hu'
  dvd_of_nsmul_gen (n : ℕ) (U : X.Etale) [Nonempty U.left] (ζ : Γ(U.left, ⊤)) hζ hu (c : ℕ) :
    c • gen n U ζ hζ hu = 0 → ℓ ^ n ∣ c
  generates (n : ℕ) (U : X.Etale) (s : (obj n).obj.obj (op U)) :
    ∃ R ∈ X.smallEtaleTopology U, ∀ ⦃V : X.Etale⦄ (f : V ⟶ U), R f →
      ∃ (ζ : Γ(V.left, ⊤)) (hζ : ζ ^ ℓ ^ n = 1)
        (hu : ∀ k, 0 < k → k < ℓ ^ n → IsUnit (ζ ^ k - 1)) (c : ℕ),
        (obj n).obj.map f.op s = c • gen n V ζ hζ hu

/-- The `k`th level `(ℤ/ℓᵏ)(m)` of a Tate twist system, a single twisted sheaf.
Original citation: Poonen (2017), Rational points on varieties, Definition 7.5.8.
See more: Colliot-Thélène, Skorobogatov, The Brauer–Grothendieck group (draft of 31 Oct 2019), §2.3.1;
Edixhoven, van der Geer, Moonen, Abelian Varieties (preliminary version).
Catalogue: nt-def-tate-twist-2. -/
def TateTwist.level {X : Scheme.{u}} {ℓ : ℕ} {m : ℤ} (T : X.TateTwist ℓ m) (k : ℕ) :
    X.TateTwistSheaf (ℓ ^ k) m where
  sheaf := T.obj k
  nsmul_id := T.nsmul_id k
  gen := T.gen k
  gen_pow := T.gen_pow k
  map_gen := T.map_gen k
  dvd_of_nsmul_gen := T.dvd_of_nsmul_gen k
  generates := T.generates k

/-- The `i`th ℓ-adic Betti number `bᵢ = dim_{ℚ_ℓ} Hⁱ(X, ℚ_ℓ)` (for `X` over a separably closed
field; over other fields, apply it to the base change).
Original citation: Poonen (2017), Rational points on varieties, Remark 7.5.6.
See more: Liedtke, Algebraic surfaces in positive characteristic, arXiv:0912.4291, §3.2; Poonen,
Lectures on rational points on curves.
Catalogue: nt-def-adic-betti-number. -/
def ellAdicBettiNumber (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) : ℕ :=
  Module.finrank ℚ_[ℓ] (X.rationalEllAdicCohomology ℓ i)

/-- The ℓ-adic (topological) Euler characteristic `e = ∑ᵢ (-1)ⁱ bᵢ`, Mathlib's
`GradedObject.eulerChar` of the graded `ℚ_ℓ`-vector space `i ↦ Hⁱ(X, ℚ_ℓ)` with the signs
`(-1)ⁱ` of `ComplexShape.up ℕ` (`0` when infinitely many `bᵢ` are nonzero); for a nice surface
over an algebraically closed field the sum runs over `0 ≤ i ≤ 4`.
Original citation: Poonen (2017), Rational points on varieties, §9.3.2.4.
See more: Robbin, Salamon, Introduction to Differential Topology (14 August 2018), Theorem 6.4.8.
Catalogue: nt-def-euler-characteristic-topological-l-adic. -/
def ellAdicEulerCharacteristic (ℓ : ℕ) [Fact ℓ.Prime] : ℤ :=
  GradedObject.eulerChar (ComplexShape.up ℕ) (fun i => X.etaleCohomologyEllAdicRat ℓ i)

variable {X} {k : Type u} [Field k]

/-- The morphism `1 × σ : X_{k̄} → X_{k̄}` of `X_{k̄} = X ×_k Spec k̄`, for a `k`-endomorphism `σ`
of `k̄ = AlgebraicClosure k`. It lies over `Spec σ`, and is an automorphism when `σ` is.
Original citation: Poonen (2017), Rational points on varieties, §7.5.6.
See more: Stacks Project, The Trace Formula, §3, Definition 3.8, proof of Theorem 3.9;
Colliot-Thélène, Skorobogatov, The Brauer–Grothendieck group (31 Oct 2019 draft).
Catalogue: nt-con-automorphism-1-of-the-base-changed-variety-and-diagram-relat. -/
def geometricBaseChangeMap (f : X ⟶ Spec (.of k))
    (σ : AlgebraicClosure k →ₐ[k] AlgebraicClosure k) :
    geometricBaseChange f ⟶ geometricBaseChange f :=
  pullback.map _ _ _ _ (𝟙 X) (Spec.map (CommRingCat.ofHom σ.toRingHom)) (𝟙 _)
    (by simp only [Category.id_comp, Category.comp_id])
    (by
      rw [Category.comp_id, ← Spec.map_comp]
      congr 1
      ext x
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
        Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes])

/-- The automorphism `1 × σ` of `X_{k̄}` for `k` finite and `σ` the arithmetic Frobenius
`x ↦ x^q` of `k̄`, `q = #k`.
Original citation: Poonen (2017), Rational points on varieties, §7.5.6.
See more: Stacks Project, The Trace Formula, §3, Definition 3.8, proof of Theorem 3.9;
Colliot-Thélène, Skorobogatov, The Brauer–Grothendieck group (31 Oct 2019 draft).
Catalogue: nt-con-automorphism-1-of-the-base-changed-variety-and-diagram-relat. -/
def arithmeticFrobeniusBaseChange [Fintype k] (f : X ⟶ Spec (.of k)) :
    geometricBaseChange f ⟶ geometricBaseChange f :=
  geometricBaseChangeMap f (FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k))

end AlgebraicGeometry.Scheme
