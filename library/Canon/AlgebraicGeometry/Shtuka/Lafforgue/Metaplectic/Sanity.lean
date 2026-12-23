import Canon.AlgebraicGeometry.Shtuka.Lafforgue.Metaplectic
import Canon.AlgebraicGeometry.Shtuka.Lafforgue.Cohomology.Sanity
import Mathlib.CategoryTheory.Groupoid.Discrete
import Mathlib.Algebra.Group.Action.Sigma
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.BeilinsonDrinfeld
  FunctionField ChtoucaCohomologySanity

noncomputable section

namespace MetaplecticSanity

instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- `3 ∣ 7 - 1`. -/
theorem h73 : 3 ∣ Fintype.card (ZMod 7) - 1 := by rw [ZMod.card]; decide

/-- `3 ∈ F_7^*`. -/
def u3 : (ZMod 7)ˣ := ⟨3, 5, by decide, by decide⟩

/-- `4 ∈ F_7^*`. -/
def u4 : (ZMod 7)ˣ := ⟨4, 2, by decide, by decide⟩

/-- `4 ∈ µ_3(F_7)`. -/
def z4 : rootsOfUnity 3 (ZMod 7) := ⟨u4, by rw [mem_rootsOfUnity]; decide⟩

/-- `µ_2 = ℤˣ` with the discrete topology. -/
def Mu2 : Type := ℤˣ

instance : CommGroup Mu2 := inferInstanceAs (CommGroup ℤˣ)
instance : DecidableEq Mu2 := inferInstanceAs (DecidableEq ℤˣ)
instance : HasDistribNeg Mu2 := inferInstanceAs (HasDistribNeg ℤˣ)
instance : Fintype Mu2 := inferInstanceAs (Fintype ℤˣ)
instance : TopologicalSpace Mu2 := ⊥
instance : DiscreteTopology Mu2 := ⟨rfl⟩

/-- `ζ : µ_2 ↪ ℚˣ`. -/
def ζ0 : Mu2 →* ℚˣ := Units.map (Int.castRingHom ℚ).toMonoidHom

/-- `G(F) = K_N = Ξ = 1` in `Ĝ(A) = µ_2`, no parabolic. -/
abbrev A0 : AutomorphicQuotient Mu2 :=
  ⟨⊥, inferInstance, ⊥, isOpen_discrete _, (Set.toFinite _).isCompact, ⊥, bot_le, ∅,
    fun _ h => h.elim, fun _ h => h.elim⟩

/-- `µ_2 = Ĝ(A) ↠ G(A) = 1`. -/
def ext0 : GroupExtension Mu2 Mu2 Unit where
  inl := MonoidHom.id _
  rightHom := 1
  inl_injective := fun _ _ h => h
  range_inl_eq_ker_rightHom := by ext; simp
  rightHom_surjective := fun _ => ⟨1, rfl⟩

/-- The metaplectic datum of `G = 1`, `Ĝ(A) = µ_2`. -/
abbrev D0 : MetaplecticQuotient Mu2 Unit Mu2 :=
  { A0 with
    ext := ext0
    inl_mem_center := fun _ => Subgroup.mem_center_iff.2 fun _ => mul_comm _ _
    rat_inf_range := bot_inf_eq _
    level_inf_range := by simp }

/-- The function `g ↦ g` on `µ_2`. -/
def zetaFun : Mu2 → ℚ := fun g => ((Units.val (show ℤˣ from g) : ℤ) : ℚ)

/-- The class of `1` in `Ĝ(F)\Ĝ(A)/K_N`. -/
abbrev c1 : D0.Cosets := DoubleCoset.mk D0.rat D0.level (1 : Mu2)

/-- In the datum `A0` every function is cuspidal (finite group, no parabolic). -/
theorem mem_cuspidalFunctions_A0 (f : Mu2 → ℚ) : f ∈ A0.cuspidalFunctions ℚ := by
  refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · refine (Submodule.mem_iInf _).2 fun γ => (Submodule.mem_iInf _).2 fun hγ => ?_
    rw [Subgroup.mem_bot.1 hγ, LinearMap.mem_ker]; funext g; simp
  · refine (Submodule.mem_iInf _).2 fun k => (Submodule.mem_iInf _).2 fun hk => ?_
    have hk1 : k = 1 := by simpa using hk
    rw [hk1, LinearMap.mem_ker]; funext g; simp
  · refine Submodule.mem_iSup_of_mem Finset.univ ?_
    rw [LinearMap.mem_ker]; funext x
    exact (x.2 x.1 (Finset.mem_univ _) 1 (Subgroup.one_mem _) 1 (Subgroup.one_mem _)
      (by simp)).elim
  · exact (Submodule.mem_iInf _).2 fun U => (Submodule.mem_iInf _).2 fun hU =>
      absurd hU (Set.notMem_empty U)

/-- `(refl (ι x) : M) = (refl x : M)` for the inclusion `ι : S ↪ T` of submodules. -/
theorem coe_refl_inclusion {M : Type*} [AddCommGroup M] [Module ℚ M] {S T : Submodule ℚ M}
    (h : S ≤ T) (x : S) :
    ((LinearEquiv.refl ℚ T (Submodule.inclusion h x) : T) : M) =
      ((LinearEquiv.refl ℚ S x : S) : M) :=
  rfl

/-- `a ↦ a^{-(q-1)/N}` on `F_7^* → µ_3` sends `3` to `4` (`3^{-2} = 4`, `3^2 = 2`).
Catalogue: nt-def-n-torsor-bun-hat-g-n-f-q-over-bun-g-n-f-q. -/
theorem negPowRootsOfUnity_zmod7 :
    (FiniteField.negPowRootsOfUnity (ZMod 7) h73 u3 : (ZMod 7)ˣ) = u4 := by
  show u3 ^ (-(((Fintype.card (ZMod 7) - 1) / 3 : ℕ) : ℤ)) = u4
  rw [ZMod.card]; decide

/-- In the `µ_3`-torsor of the `F_7`-line `F_7`, rescaling a trivialisation by `3` is the
action of `3^{-2} = 4`: `[(3 • t, 1)] = 4 • [(t, 1)]`.
Catalogue: nt-def-n-torsor-bun-hat-g-n-f-q-over-bun-g-n-f-q. -/
theorem metaplecticFibre_smul (t : ZMod 7 ≃ₗ[ZMod 7] ZMod 7) :
    (Quot.mk _ ((LinearEquiv.smulOfUnit u3).trans t, 1) : MetaplecticFibre h73 (ZMod 7)) =
      z4 • (show MetaplecticFibre h73 (ZMod 7) from Quot.mk _ (t, 1)) :=
  Quot.sound ⟨u3, rfl, congrArg (· * (1 : rootsOfUnity 3 (ZMod 7)))
    (Subtype.ext negPowRootsOfUnity_zmod7).symm⟩

/-- The root `M = ℚ`. -/
def M0 : Discrete PUnit.{1} ⥤ ModuleCat.{0} ℚ := (Functor.const _).obj (ModuleCat.of ℚ ℚ)

/-- The non-identity `f : Fin 2 → pt` (discrete groupoids). -/
def f1 : Discrete (Fin 2) ⥤ Discrete PUnit.{1} := Discrete.functor fun _ => ⟨⟨⟩⟩

/-- The root `M = ℚ` over `Fin 2`. -/
def M1 : Discrete (Fin 2) ⥤ ModuleCat.{0} ℚ := (Functor.const _).obj (ModuleCat.of ℚ ℚ)

/-- `c_x = x + 2 ≠ 0`. -/
theorem natCast_add_two_ne_zero (x : Fin 2) : ((x : ℕ) : ℚ) + 2 ≠ 0 := by positivity

/-- `µ_2` acts on `Ĝ(F)\Ĝ(A)/K_N = µ_2` by translation: `-1 • [1] = [-1]`.
Catalogue: nt-con-adelic-double-coset-description-of-the-n-torsor-bun-hat-g-n. -/
theorem cosets_smul :
    (-1 : Mu2) • c1 = (DoubleCoset.mk D0.rat D0.level (-1 : Mu2) :
      DoubleCoset.Quotient (D0.rat : Set Mu2) D0.level) := by
  change DoubleCoset.mk D0.rat D0.level ((-1 : Mu2) * 1) = _; rw [mul_one]

/-- The action is free: `-1 • [1] ≠ [1]`.
Catalogue: nt-con-adelic-double-coset-description-of-the-n-torsor-bun-hat-g-n. -/
theorem cosets_smul_ne : (-1 : Mu2) • c1 ≠ c1 := by
  intro h0
  rw [cosets_smul] at h0
  obtain ⟨h, hh, k, hk, e⟩ := (DoubleCoset.eq D0.rat D0.level (-1) 1).1 h0
  rw [Subgroup.mem_bot.1 hh, Subgroup.mem_bot.1 hk] at e
  exact absurd e (by decide)

/-- On `Bun^ = ⊔_α`, `-1` moves the point `[1]` of the `α = ()` term.
Catalogue: nt-con-adelic-double-coset-description-of-the-n-torsor-bun-hat-g-n. -/
theorem bunHat_smul_ne :
    (-1 : Mu2) • (show MetaplecticQuotient.bunHat (fun _ : Unit => D0) from ⟨(), c1⟩) ≠ ⟨(), c1⟩ :=
  fun h => cosets_smul_ne (eq_of_heq (Sigma.mk.inj_iff.1 h).2)

/-- Non-instance: a datum with `µ_2 ⊆ K_NΞ` is excluded (`K_NΞ` meets `µ` trivially).
Catalogue: nt-con-adelic-double-coset-description-of-the-n-torsor-bun-hat-g-n. -/
theorem level_sup_lattice_ne_top (D : MetaplecticQuotient Mu2 Unit Mu2) :
    D.level ⊔ D.lattice ≠ ⊤ := by
  intro h
  have hm : D.ext.inl (-1) ∈ (⊤ ⊓ D.ext.inl.range : Subgroup Mu2) :=
    Subgroup.mem_inf.2 ⟨Subgroup.mem_top _, MonoidHom.mem_range.2 ⟨_, rfl⟩⟩
  rw [← h, D.level_inf_range] at hm
  exact absurd (D.ext.inl_injective ((Subgroup.mem_bot.1 hm).trans (map_one _).symm))
    (by decide)

abbrev W2 : Type := Mu2 × Mu2

/-- `µ_2 ↪ µ_2 × µ_2 ↠ µ_2` (first factor in, second factor out). -/
def extW2 : GroupExtension Mu2 W2 Mu2 where
  inl := MonoidHom.inl Mu2 Mu2
  rightHom := MonoidHom.snd Mu2 Mu2
  inl_injective := fun _ _ h => congrArg Prod.fst h
  range_inl_eq_ker_rightHom := by
    ext ⟨z, x⟩
    exact ⟨fun ⟨w, hw⟩ => (congrArg Prod.snd hw).symm, fun h => ⟨z, Prod.ext rfl h.symm⟩⟩
  rightHom_surjective := fun x => ⟨((1 : Mu2), x), rfl⟩

/-- `g ↦ g` is ζ-equivariant, `f(zg) = ζ(z) f(g)`.
Catalogue: nt-con-identification-of-the-limit-metaplectic-cohomology-sheaf-wit. -/
theorem zetaFun_mem_zetaEquivariant : zetaFun ∈ D0.zetaEquivariant ℚ ζ0 := by
  refine (Submodule.mem_iInf _).2 fun z => ?_
  rw [LinearMap.mem_ker]; funext g
  change (((Units.val ((show ℤˣ from z) * (show ℤˣ from g)) : ℤ) : ℚ)) -
    ((Units.val (show ℤˣ from z) : ℤ) : ℚ) * ((Units.val (show ℤˣ from g) : ℤ) : ℚ) = 0
  rw [sub_eq_zero, ← Int.cast_mul, ← Units.val_mul]

/-- Non-instance: the constant `1` is not ζ-equivariant (`ζ(-1) = -1`).
Catalogue: nt-con-identification-of-the-limit-metaplectic-cohomology-sheaf-wit. -/
theorem one_notMem_zetaEquivariant : (1 : Mu2 → ℚ) ∉ D0.zetaEquivariant ℚ ζ0 := fun h => by
  have := congrFun (LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 h (-1))) 1
  change (1 : ℚ) - ((Units.val (-1 : ℤˣ) : ℤ) : ℚ) * 1 = 0 at this
  norm_num [Units.val_neg] at this

/-- `g ↦ g ∈ C_ζ(µ_2, ℚ)`.
Catalogue: nt-con-identification-of-the-limit-metaplectic-cohomology-sheaf-wit. -/
theorem zetaFun_mem_zetaFunctions : zetaFun ∈ D0.zetaFunctions ℚ ζ0 :=
  ⟨mem_cuspidalFunctions_A0 _, zetaFun_mem_zetaEquivariant⟩

/-- Non-instance: `1 ∉ C_ζ(µ_2, ℚ)`.
Catalogue: nt-con-identification-of-the-limit-metaplectic-cohomology-sheaf-wit. -/
theorem one_notMem_zetaFunctions : (1 : Mu2 → ℚ) ∉ D0.zetaFunctions ℚ ζ0 :=
  fun h => one_notMem_zetaEquivariant (Submodule.mem_inf.1 h).2

/-- With no parabolic every ζ-equivariant function is cuspidal: `g ↦ g ∈ C_ζ^cusp`.
Catalogue: nt-def-cuspidal-automorphic-forms-metaplectic-case. -/
theorem zetaFun_mem_cuspidalZetaFunctions : zetaFun ∈ D0.cuspidalZetaFunctions ℚ ζ0 :=
  ⟨mem_cuspidalFunctions_A0 _, zetaFun_mem_zetaEquivariant⟩

/-- Non-instance: `1 ∉ C_ζ^cusp(µ_2, ℚ)` although `1` is cuspidal.
Catalogue: nt-def-cuspidal-automorphic-forms-metaplectic-case. -/
theorem one_notMem_cuspidalZetaFunctions : (1 : Mu2 → ℚ) ∉ D0.cuspidalZetaFunctions ℚ ζ0 :=
  fun h => one_notMem_zetaEquivariant (Submodule.mem_inf.1 h).2

/-- Characterisation: `C_ζ^cusp ≤ C_ζ` (a cuspidal function is finitely supported modulo
`Ĝ(F)`, `K_NΞ`).
Catalogue: nt-def-cuspidal-automorphic-forms-metaplectic-case. -/
theorem cuspidalZetaFunctions_le_zetaFunctions {μ : Type} [CommGroup μ] {GA GAt : Type}
    [Group GA] [Group GAt] [TopologicalSpace GAt] (D : MetaplecticQuotient μ GA GAt) (E : Type)
    [Field E] [CharZero E] (ζ : μ →* Eˣ) :
    D.cuspidalZetaFunctions E ζ ≤ D.zetaFunctions E ζ := fun _ hf =>
  ⟨⟨(Submodule.mem_inf.1 (Submodule.mem_inf.1 hf).1).1, (Submodule.mem_iInf _).2 fun _ =>
    (Submodule.mem_iInf _).2 fun hU => absurd hU (Set.notMem_empty _)⟩, (Submodule.mem_inf.1 hf).2⟩

/-- The unipotent radical `U = 1 × µ_2 ⊆ Ĝ(A) = µ_2 × µ_2`. -/
def UW2 : Subgroup W2 := (⊥ : Subgroup Mu2).prod ⊤

/-- The datum `µ_2 ↪ µ_2 × µ_2 ↠ µ_2` with `Ĝ(F) = K_N = Ξ = 1` and one parabolic, of
unipotent radical `U = 1 × µ_2`. -/
abbrev DU : MetaplecticQuotient Mu2 Mu2 W2 where
  rat := ⊥
  discrete_rat := inferInstance
  level := ⊥
  isOpen_level := isOpen_discrete _
  isCompact_level := (Set.toFinite _).isCompact
  lattice := ⊥
  lattice_le_center := bot_le
  unipotentRadicals := {UW2}
  isClosed_unipotentRadical _ _ := isClosed_discrete _
  cocompact_unipotentRadical _ _ := ⟨Set.univ, Set.finite_univ.isCompact, fun u _ =>
    ⟨1, Subgroup.one_mem _, u, Set.mem_univ _, (one_mul u).symm⟩⟩
  ext := extW2
  inl_mem_center _ := Subgroup.mem_center_iff.2 fun _ => mul_comm _ _
  rat_inf_range := bot_inf_eq _
  level_inf_range := by simp

/-- `f(z, u) = ζ(z)` on `µ_2 × µ_2`, constant along `U`. -/
def fU : W2 → ℚ := fun g => zetaFun g.1

/-- Non-instance: on the datum `DU` (one parabolic, `U = 1 × µ_2`), `f(z, u) = ζ(z)` lies in `C_ζ`
but is not cuspidal: `u ↦ f(u)` is the constant `1` on `U`, and `φ ↦ Σ_{u ∈ U} φ(u)`, which kills
every coboundary `ψ - ψ(· y)`, takes the value `2` on it.
Catalogue: nt-def-cuspidal-automorphic-forms-metaplectic-case. -/
theorem fU_mem_zetaFunctions_notMem_cuspidalZetaFunctions :
    fU ∈ DU.zetaFunctions ℚ ζ0 ∧ fU ∉ DU.cuspidalZetaFunctions ℚ ζ0 := by
  refine ⟨⟨Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩,
    fun h => ?_⟩
  · refine (Submodule.mem_iInf _).2 fun γ => (Submodule.mem_iInf _).2 fun hγ => ?_
    rw [Subgroup.mem_bot.1 hγ, LinearMap.mem_ker]; funext g; simp
  · refine (Submodule.mem_iInf _).2 fun k => (Submodule.mem_iInf _).2 fun hk => ?_
    have hk1 : k = 1 := by simpa using hk
    rw [hk1, LinearMap.mem_ker]; funext g; simp
  · refine Submodule.mem_iSup_of_mem Finset.univ ?_
    rw [LinearMap.mem_ker]; funext x
    exact (x.2 x.1 (Finset.mem_univ _) 1 (Subgroup.one_mem _) 1 (Subgroup.one_mem _)
      (by simp)).elim
  · exact (Submodule.mem_iInf _).2 fun U => (Submodule.mem_iInf _).2 fun hU =>
      absurd hU (Set.notMem_empty U)
  · refine (Submodule.mem_iInf _).2 fun z => LinearMap.mem_ker.2 (funext fun g => ?_)
    exact congrFun (LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 zetaFun_mem_zetaEquivariant z))
      g.1
  classical
  have : Fintype UW2 := Fintype.ofFinite _
  let L : (UW2 → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun φ => ∑ u, φ u
      map_add' := fun _ _ => Finset.sum_add_distrib
      map_smul' := fun _ _ => by
        simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum] }
  have hspan := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1
    (Submodule.mem_inf.1 (Submodule.mem_inf.1 h).1).2 UW2) (Set.mem_singleton _)) 1
  rw [Submodule.mem_comap] at hspan
  have h0 := LinearMap.mem_ker.1 ((Submodule.span_le (p := LinearMap.ker L)).2 (by
    rintro _ ⟨ψ, y, -, -, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    change ∑ u, (ψ u - ψ (u * y)) = 0
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact (Fintype.sum_equiv (Equiv.mulRight y) _ _ fun _ => rfl).symm) hspan)
  have h1 : ∀ u : UW2, LinearMap.funLeft ℚ ℚ (fun u : UW2 => (u : W2) * 1) fU u = 1 := by
    intro u
    change zetaFun ((u : W2) * 1).1 = 1
    rw [mul_one, Subgroup.mem_bot.1 (Subgroup.mem_prod.1 u.2).1]
    change ((Units.val (1 : ℤˣ) : ℤ) : ℚ) = 1
    simp
  change ∑ u, LinearMap.funLeft ℚ ℚ (fun u : UW2 => (u : W2) * 1) fU u = 0 at h0
  rw [Finset.sum_congr rfl fun u _ => h1 u, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, Nat.cast_eq_zero] at h0
  exact Fintype.card_ne_zero h0

/-- `C_ζ^{≤µ}` for the single truncation `µ = ()` (everything). -/
abbrev T0 : Submodule ℚ (Unit → Mu2 → ℚ) :=
  Submodule.pi Set.univ (fun _ : Unit => D0.zetaFunctions ℚ ζ0) ⊓
    ⨅ α : Unit, ⨅ g ∈ (Set.univ : Set Mu2)ᶜ, LinearMap.ker ((LinearMap.proj (R := ℚ) g).comp
      (LinearMap.proj (R := ℚ) (φ := fun _ : Unit => Mu2 → ℚ) α))

/-- The identification with one truncation, `H = C_ζ`. -/
def I0 : MetaplecticQuotient.LimitIdentification ℚ ζ0 (fun _ : Unit => D0) (Λ := Unit)
    (fun _ _ => Set.univ) (fun _ => ↥T0) (fun _ _ _ => LinearMap.id) where
  trunc_mono _ _ := subset_rfl
  iUnion_trunc _ := Set.iUnion_const _
  mul_mem_trunc _ _ _ _ _ _ _ _ _ := Set.mem_univ _
  dict _ := LinearEquiv.refl ℚ _
  compat _ _ _ _ := rfl

/-- `g ↦ g` as an element of `C_ζ^{≤µ}`. -/
def x0 : ↥T0 :=
  ⟨fun _ => zetaFun, Submodule.mem_inf.2 ⟨Submodule.mem_pi.2 fun _ _ => zetaFun_mem_zetaFunctions,
    (Submodule.mem_iInf _).2 fun _ => (Submodule.mem_iInf _).2 fun g =>
      (Submodule.mem_iInf _).2 fun hg => absurd (Set.mem_univ g) hg⟩⟩

section General

variable {μ : Type} [CommGroup μ] {E : Type} [Field E] [CharZero E] {ζ : μ →* Eˣ} {ι : Type}
  [Finite ι] {GA GAt : ι → Type} [∀ α, Group (GA α)] [∀ α, Group (GAt α)]
  [∀ α, TopologicalSpace (GAt α)] {D : ∀ α, MetaplecticQuotient μ (GA α) (GAt α)} {Λ : Type}
  [Preorder Λ] [IsDirectedOrder Λ]
  [Nonempty Λ] [DecidableEq Λ] {trunc : Λ → ∀ α, Set (GAt α)} {H : Λ → Type}
  [∀ m, AddCommGroup (H m)] [∀ m, Module E (H m)] {tr : ∀ m n, m ≤ n → H m →ₗ[E] H n}

/-- Characterisation: for every identification, (14.4) sends the class of `x ∈ H µ` to its image
`dict µ x` under the dictionary (not its negative, not `0`).
Catalogue: nt-con-identification-of-the-limit-metaplectic-cohomology-sheaf-wit. -/
theorem toFun_of (I : MetaplecticQuotient.LimitIdentification E ζ D trunc H tr) (m : Λ)
    (x : H m) :
    I.toFun (Module.DirectLimit.of E Λ H tr m x) = (I.dict m x : ∀ α, GAt α → E) := by
  unfold MetaplecticQuotient.LimitIdentification.toFun
  exact Module.DirectLimit.lift_of _ _ x

end General

/-- (14.4) sends the class of `g ↦ g` at the truncation `()` to `g ↦ g`.
Catalogue: nt-con-identification-of-the-limit-metaplectic-cohomology-sheaf-wit. -/
theorem toFun_of_x0 : I0.toFun (Module.DirectLimit.of ℚ Unit (fun _ => ↥T0)
    (fun _ _ _ => LinearMap.id) () x0) = fun _ => zetaFun := by
  unfold MetaplecticQuotient.LimitIdentification.toFun
  exact Module.DirectLimit.lift_of (R := ℚ) (ι := Unit) (G := fun _ => ↥T0)
    (f := fun _ _ _ => LinearMap.id) _ I0.compat x0

section ExtByZero

variable {μ : Type} [CommGroup μ] {ι : Type} {GA GAt : ι → Type} [∀ α, Group (GA α)]
  [∀ α, Group (GAt α)] [∀ α, TopologicalSpace (GAt α)]
  (D : ∀ α, MetaplecticQuotient μ (GA α) (GAt α)) (ζ : μ →* ℚˣ)

/-- `C_ζ^{≤µ}`, the `f ∈ C_ζ` vanishing off the truncation `T`. -/
abbrev truncTarget (T : ∀ α, Set (GAt α)) : Submodule ℚ (∀ α, GAt α → ℚ) :=
  Submodule.pi Set.univ (fun α => (D α).zetaFunctions ℚ ζ) ⊓
    ⨅ α, ⨅ g ∈ (T α)ᶜ, LinearMap.ker ((LinearMap.proj (R := ℚ) g).comp
      (LinearMap.proj (R := ℚ) (φ := fun α => GAt α → ℚ) α))

/-- `C_ζ^{≤µ} ⊆ C_ζ^{≤µ'}` for `T ⊆ T'` (extension by zero). -/
theorem truncTarget_mono {T T' : ∀ α, Set (GAt α)} (h : ∀ α, T α ⊆ T' α) :
    truncTarget D ζ T ≤ truncTarget D ζ T' := by
  refine fun f hf => Submodule.mem_inf.2 ⟨(Submodule.mem_inf.1 hf).1, ?_⟩
  refine (Submodule.mem_iInf _).2 fun α => (Submodule.mem_iInf _).2 fun g =>
    (Submodule.mem_iInf _).2 fun hg => ?_
  exact (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1
    (Submodule.mem_inf.1 hf).2 α) g) fun hgT => hg (h α hgT)

variable {Λ : Type} [Preorder Λ] [IsDirectedOrder Λ] [Nonempty Λ] (trunc : Λ → ∀ α, Set (GAt α))
  (mono : ∀ {m n : Λ}, m ≤ n → ∀ α, trunc m α ⊆ trunc n α)

/-- The extension-by-zero transition `C_ζ^{≤m} ↪ C_ζ^{≤n}`. -/
def truncTr (m n : Λ) (h : m ≤ n) :
    ↥(truncTarget D ζ (trunc m)) →ₗ[ℚ] ↥(truncTarget D ζ (trunc n)) :=
  Submodule.inclusion (truncTarget_mono D ζ (mono h))

/-- (14.4) by extension by zero: `H µ = C_ζ^{≤µ}`, `tr` the inclusions, `dict = id`. -/
def ofTrunc [Finite ι] (exh : ∀ α, ⋃ m, trunc m α = Set.univ)
    (inv : ∀ m α (z : μ) {γ : GAt α}, γ ∈ (D α).rat → ∀ {g}, g ∈ trunc m α → ∀ {k},
      k ∈ (D α).level ⊔ (D α).lattice → (D α).ext.inl z * γ * g * k ∈ trunc m α) :
    MetaplecticQuotient.LimitIdentification ℚ ζ D trunc (fun m => ↥(truncTarget D ζ (trunc m)))
      (truncTr D ζ trunc mono) where
  trunc_mono h α := mono h α
  iUnion_trunc := exh
  mul_mem_trunc m α z _ hγ _ hg _ hk := inv m α z hγ hg hk
  dict _ := LinearEquiv.refl ℚ _
  compat _ _ h x := coe_refl_inclusion (truncTarget_mono D ζ (mono h)) x

end ExtByZero

/-- Agreement: the map (14.4) is `Module.DirectLimit.lift` of the dictionary (not its negative).
Catalogue: nt-con-identification-of-the-limit-metaplectic-cohomology-sheaf-wit. -/
theorem toFun_eq_lift : I0.toFun = Module.DirectLimit.lift ℚ Unit (fun _ => ↥T0)
    (fun _ _ _ => LinearMap.id) (fun _ => T0.subtype) (fun _ _ _ _ => rfl) := rfl

/-- `Ξ = ℤ` under the isogeny `n ↦ 2n` of `ℤ`. -/
def Ξ2 : DescentLattice (powMonoidHom 2 : Multiplicative ℤ →* Multiplicative ℤ) where
  carrier := ⊤
  finiteIndex := inferInstance
  injOn a _ b _ h := by
    apply Multiplicative.toAdd.injective
    have := congrArg Multiplicative.toAdd h
    simp only [powMonoidHom_apply, toAdd_pow, nsmul_eq_mul, Nat.cast_ofNat] at this
    omega

/-- The image of `Ξ = ℤ` under `n ↦ 2n` is `2ℤ`: it contains `2`, not `1`.
Catalogue: nt-con-lattice-in-bun-z-n-f-q-used-for-the-metaplectic-descent. -/
theorem image_Ξ2 : Multiplicative.ofAdd (2 : ℤ) ∈ Ξ2.image ∧
    Multiplicative.ofAdd (1 : ℤ) ∉ Ξ2.image := by
  refine ⟨⟨Multiplicative.ofAdd 1, trivial, rfl⟩, ?_⟩
  rintro ⟨x, _, hx⟩
  have := congrArg Multiplicative.toAdd hx
  simp only [powMonoidHom_apply, toAdd_pow, nsmul_eq_mul, Nat.cast_ofNat, toAdd_ofAdd] at this
  omega

/-- Non-instance: `Ξ` must inject: all of `ℤ` does not inject into `ℤ/2` under reduction.
Catalogue: nt-con-lattice-in-bun-z-n-f-q-used-for-the-metaplectic-descent. -/
theorem carrier_ne_top_mod2 (Ξ : DescentLattice (AddMonoidHom.toMultiplicative
    (Int.castAddHom (ZMod 2)))) : Ξ.carrier ≠ ⊤ := by
  intro h
  have := Ξ.injOn (show Multiplicative.ofAdd (0 : ℤ) ∈ Ξ.carrier by rw [h]; trivial)
    (show Multiplicative.ofAdd (2 : ℤ) ∈ Ξ.carrier by rw [h]; trivial) (by decide)
  exact absurd (congrArg Multiplicative.toAdd this) (by decide)

/-- Non-instance: `Ξ` must have finite index: `1 ⊆ ℤ` is not a lattice.
Catalogue: nt-con-lattice-in-bun-z-n-f-q-used-for-the-metaplectic-descent. -/
theorem carrier_ne_bot (Ξ : DescentLattice (MonoidHom.id (Multiplicative ℤ))) :
    Ξ.carrier ≠ ⊥ := by
  intro h
  have : Infinite (Multiplicative ℤ) := inferInstanceAs (Infinite ℤ)
  have := Ξ.finiteIndex.index_ne_zero
  rw [h, Subgroup.index_bot, Nat.card_eq_zero_of_infinite] at this
  exact this rfl

/-- `S = (ℚ, 0)` on `Fin 2`. -/
def S0 : modModel.D (Fin 2) := ![ratM, zeroM]

/-- The support of `id^*S` is `{0}`, where the stalk is `ℚ`.
Catalogue: nt-def-support-stack-cht-n-i-w-i1-ik-of-the-metaplectic-hecke-eigen. -/
theorem supportLocus_S0 :
    Chtouca.supportLocus (F := modModel) (TypeCat.ofHom id) S0 = {(0 : Fin 2)} := by
  ext c
  simp only [Chtouca.supportLocus, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  fin_cases c
  · simp only [Fin.zero_eta, Fin.isValue, iff_true]
    intro h
    exact zero_ne_one (@Subsingleton.elim ℚ (subsingleton_of_isZero_obj h PUnit.unit) 0 1)
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, iff_false, not_not]
    exact isZero_pointStalk (show Subsingleton PUnit from inferInstance)

/-- `ℓ : Fin 3 → Fin 2`, `0, 1 ↦ 0`, `2 ↦ 1`. -/
def ℓ3 : Fin 3 → Fin 2 := ![0, 0, 1]

/-- The support of `ℓ^*S` for `ℓ : Fin 3 → Fin 2`, `0, 1 ↦ 0`, `2 ↦ 1`, is
`ℓ⁻¹{0} = {0, 1}`.
Catalogue: nt-def-support-stack-cht-n-i-w-i1-ik-of-the-metaplectic-hecke-eigen. -/
theorem supportLocus_pull_S0 :
    Chtouca.supportLocus (F := modModel) (TypeCat.ofHom ℓ3) S0 = {(0 : Fin 3), 1} := by
  ext c
  simp only [Chtouca.supportLocus, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  fin_cases c
  · simp only [Fin.zero_eta, Fin.isValue, true_or, iff_true]
    intro h
    exact zero_ne_one (@Subsingleton.elim ℚ (subsingleton_of_isZero_obj h PUnit.unit) 0 1)
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, or_true, iff_true]
    intro h
    exact zero_ne_one (@Subsingleton.elim ℚ (subsingleton_of_isZero_obj h PUnit.unit) 0 1)
  · refine ⟨fun h => absurd (isZero_pointStalk (M := (modModel.pull (TypeCat.ofHom ℓ3)).obj S0)
      (x := 2) (show Subsingleton PUnit from inferInstance)) h, fun h => absurd h (by decide)⟩

/-- Degenerate: the support of the zero sheaf is empty.
Catalogue: nt-def-support-stack-cht-n-i-w-i1-ik-of-the-metaplectic-hecke-eigen. -/
theorem supportLocus_zero :
    Chtouca.supportLocus (F := modModel) (TypeCat.ofHom (id : Fin 2 → Fin 2))
      (fun _ => zeroM) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ h =>
    h (isZero_pointStalk (show Subsingleton PUnit from inferInstance))

/-- `F_{N,I,W,Ξ,E} = S` on `Cht/Ξ = Cht = Fin 2` (`Ξ` trivial). -/
def K0 : modModel.DescendedSheaf (TypeCat.ofHom id) (TypeCat.ofHom (id : Fin 2 → Fin 2))
    (TypeCat.ofHom id) rfl (TypeCat.ofHom id) S0 (Iso.refl _) where
  obj := S0
  iso := Iso.refl _
  compat := by simp

/-- `H~^{≤µ}` at the truncation `{1}`, off the support `{0}`, is zero.
Catalogue: nt-con-metaplectic-cohomology-sheaf-h-tilde-n-i-w-e. -/
theorem metaplecticCohomologySheaf_off_support :
    Subsingleton (car (Chtouca.metaplecticCohomologySheaf K0 (fun _ => PUnit.unit)
      {(1 : Fin 2)} PUnit.unit)) := by
  refine ⟨fun a b => funext fun x => ?_⟩
  obtain ⟨⟨_, c, ⟨hc, hc1⟩, rfl⟩, _⟩ := x
  rw [supportLocus_S0] at hc
  exact absurd (hc.symm.trans hc1) (by decide)

/-- Characterisation: at the truncation `univ`, `H~` is `R p_!` of `K` on the support `{0}` of
`S`, not on all of `Cht` (the intersection with the support matters).
Catalogue: nt-con-metaplectic-cohomology-sheaf-h-tilde-n-i-w-e. -/
theorem metaplecticCohomologySheaf_univ (p : Fin 2 → PUnit.{1}) :
    Chtouca.metaplecticCohomologySheaf K0 p Set.univ =
      (Chtouca.cohomologySheaf modModel p {(0 : Fin 2)}).obj K0.obj := by
  have h : (fun c => (TypeCat.ofHom (id : Fin 2 → Fin 2)) c) ''
      (Chtouca.supportLocus (F := modModel) (TypeCat.ofHom id) S0 ∩ Set.univ) = {0} := by
    rw [supportLocus_S0, Set.inter_univ, Set.image_singleton]; rfl
  unfold Chtouca.metaplecticCohomologySheaf
  rw [h]

/-- `H~` at the truncation `{0}`, on the support, is `ℚ`: it is not zero.
Catalogue: nt-con-metaplectic-cohomology-sheaf-h-tilde-n-i-w-e. -/
theorem metaplecticCohomologySheaf_zero_not_subsingleton :
    ¬ Subsingleton (car (Chtouca.metaplecticCohomologySheaf K0 (fun _ => PUnit.unit)
      {(0 : Fin 2)} PUnit.unit)) := by
  intro hs
  let v : car (Chtouca.metaplecticCohomologySheaf K0 (fun _ => PUnit.unit) {(0 : Fin 2)}
      PUnit.unit) := fun x => Fin.cases (motive := fun c => ↥(car (S0 c)))
        (show ↥(car (S0 0)) from (1 : ℚ)) (fun _ => 0) x.1.1
  let x0 : {x : ↥((fun c => (TypeCat.ofHom (id : Fin 2 → Fin 2)) c) ''
      (Chtouca.supportLocus (F := modModel) (TypeCat.ofHom id) S0 ∩ {0})) //
        (fun _ => PUnit.unit) x = PUnit.unit} :=
    ⟨⟨0, ⟨0, ⟨by rw [supportLocus_S0]; rfl, rfl⟩, rfl⟩⟩, rfl⟩
  have h1 := congrFun (hs.elim v 0) x0
  have h2 : v x0 = (show ↥(car (S0 0)) from (1 : ℚ)) := rfl
  have h3 : (0 : car (Chtouca.metaplecticCohomologySheaf K0 (fun _ => PUnit.unit) {(0 : Fin 2)}
      PUnit.unit)) x0 = (show ↥(car (S0 0)) from (0 : ℚ)) := rfl
  exact absurd (h2.symm.trans (h1.trans h3)) (show ¬ ((1 : ℚ) = 0) from one_ne_zero)

/-- `K_v^×/K_v^{×2} = ℤ/2 × F_3^×`, `K_v = F_3((t))`: valuation mod 2 and leading coefficient. -/
abbrev SqCl : Type := Multiplicative (ZMod 2) × (ZMod 3)ˣ

/-- The tame symbol `(a, b)_v = (-1)^{v(a)v(b)} ā^{v(b)} b̄^{-v(a)}` on `K_v^×/K_v^{×2}`
(`b̄^{-1} = b̄` in `F_3^×`). -/
def tame (a b : SqCl) : (ZMod 3)ˣ :=
  (-1) ^ ((Multiplicative.toAdd a.1).val * (Multiplicative.toAdd b.1).val) *
    a.2 ^ (Multiplicative.toAdd b.1).val * b.2 ^ (Multiplicative.toAdd a.1).val

theorem tame_mul_left : ∀ a a' b : SqCl, tame (a * a') b = tame a b * tame a' b := by decide

theorem tame_mul_right : ∀ a b b' : SqCl, tame a (b * b') = tame a b * tame a b' := by decide

theorem tame_one_left : ∀ b : SqCl, tame 1 b = 1 := by decide

theorem tame_one_right : ∀ a : SqCl, tame a 1 = 1 := by decide

theorem tame_inv_left : ∀ a b : SqCl, tame a⁻¹ b = (tame a b)⁻¹ := by decide

/-- The tame symbol of two units is trivial. -/
theorem tame_unit : ∀ a b : SqCl, a.1 = 1 → b.1 = 1 → tame a b = 1 := by decide

/-- The cover `Ĝ = F_3^× × (K_v^×/K_v^{×2})²` with the cocycle
`((x₁, x₂), (y₁, y₂)) ↦ (x₁, y₂)_v`. -/
def TameCover : Type := (ZMod 3)ˣ × (SqCl × SqCl)

instance : DecidableEq TameCover := inferInstanceAs (DecidableEq ((ZMod 3)ˣ × (SqCl × SqCl)))

instance : Fintype TameCover := inferInstanceAs (Fintype ((ZMod 3)ˣ × (SqCl × SqCl)))

/-- The constructor. -/
def TameCover.mk (z : (ZMod 3)ˣ) (x : SqCl × SqCl) : TameCover := (z, x)

/-- The central coordinate. -/
def TameCover.z (g : TameCover) : (ZMod 3)ˣ := Prod.fst g

/-- The image in `G_m²(K_v)/squares`. -/
def TameCover.x (g : TameCover) : SqCl × SqCl := Prod.snd g

instance : Mul TameCover := ⟨fun g h => (g.z * h.z * tame g.x.1 h.x.2, g.x * h.x)⟩

instance : One TameCover := ⟨(1, 1)⟩

instance : Inv TameCover := ⟨fun g => (g.z⁻¹ * tame g.x.1 g.x.2, g.x⁻¹)⟩

theorem TameCover.ext' {g h : TameCover} (h1 : g.z = h.z) (h2 : g.x = h.x) : g = h :=
  Prod.ext h1 h2

@[simp] theorem TameCover.z_mul (g h : TameCover) : (g * h).z = g.z * h.z * tame g.x.1 h.x.2 :=
  rfl

@[simp] theorem TameCover.x_mul (g h : TameCover) : (g * h).x = g.x * h.x := rfl

@[simp] theorem TameCover.z_one : (1 : TameCover).z = 1 := rfl

@[simp] theorem TameCover.x_one : (1 : TameCover).x = 1 := rfl

@[simp] theorem TameCover.z_inv (g : TameCover) : g⁻¹.z = g.z⁻¹ * tame g.x.1 g.x.2 := rfl

@[simp] theorem TameCover.x_inv (g : TameCover) : g⁻¹.x = g.x⁻¹ := rfl

instance : Group TameCover := Group.ofLeftAxioms
  (fun a b c => TameCover.ext' (by
    simp only [TameCover.z_mul, TameCover.x_mul, Prod.fst_mul, Prod.snd_mul, tame_mul_left,
      tame_mul_right]
    ac_rfl) (mul_assoc _ _ _))
  (fun a => TameCover.ext' (by simp only [TameCover.z_mul, TameCover.z_one, TameCover.x_one,
    Prod.fst_one, tame_one_left, one_mul, mul_one]) (one_mul _))
  (fun a => TameCover.ext' (by
    simp only [TameCover.z_mul, TameCover.z_inv, TameCover.x_inv, TameCover.z_one, Prod.fst_inv,
      tame_inv_left]
    rw [mul_comm a.z⁻¹, mul_assoc, mul_assoc, inv_mul_cancel_left, mul_inv_cancel])
    (inv_mul_cancel _))

instance : TopologicalSpace TameCover := ⊥

instance : DiscreteTopology TameCover := ⟨rfl⟩

/-- `µ_2(F_3) = F_3^×`. -/
theorem mem_rootsOfUnity_two : ∀ u : (ZMod 3)ˣ, u ∈ rootsOfUnity 2 (ZMod 3) := by
  intro u; rw [mem_rootsOfUnity]; revert u; decide

/-- `µ_2(F_3) ↪ Ĝ`, `z ↦ (z, 1)`. -/
def tameInl : rootsOfUnity 2 (ZMod 3) →* TameCover where
  toFun z := ((z : (ZMod 3)ˣ), 1)
  map_one' := rfl
  map_mul' z w := TameCover.ext' (by
    change (z : (ZMod 3)ˣ) * w = z * w * tame 1 1; rw [tame_one_left, mul_one]) (mul_one _).symm

/-- `Ĝ ↠ G_m²(K_v)/squares`. -/
def tameProj : TameCover →* SqCl × SqCl where
  toFun := TameCover.x
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The tame-symbol extension `µ_2(F_3) ↪ Ĝ ↠ G_m²(K_v)/squares`. -/
def tameExt : GroupExtension (rootsOfUnity 2 (ZMod 3)) TameCover (SqCl × SqCl) where
  inl := tameInl
  rightHom := tameProj
  inl_injective z w h := Subtype.ext (congrArg TameCover.z h)
  range_inl_eq_ker_rightHom := by
    ext g
    refine ⟨fun ⟨z, hz⟩ => hz ▸ rfl, fun h => ⟨⟨g.z, mem_rootsOfUnity_two _⟩, ?_⟩⟩
    exact TameCover.ext' rfl (h : g.x = 1).symm
  rightHom_surjective x := ⟨(1, x), rfl⟩

/-- The level `K = G_m²(O_v)`: the classes `(1, ((0, u₁), (0, u₂)))` of units, on which the
cocycle vanishes. -/
def tameLevel : Subgroup TameCover where
  carrier := {g | g.z = 1 ∧ g.x.1.1 = 1 ∧ g.x.2.1 = 1}
  mul_mem' {a b} ha hb := ⟨by
      change a.z * b.z * tame a.x.1 b.x.2 = 1
      rw [ha.1, hb.1, tame_unit _ _ ha.2.1 hb.2.2, one_mul, one_mul],
    by change a.x.1.1 * b.x.1.1 = 1; rw [ha.2.1, hb.2.1, one_mul],
    by change a.x.2.1 * b.x.2.1 = 1; rw [ha.2.2, hb.2.2, one_mul]⟩
  one_mem' := ⟨rfl, rfl, rfl⟩
  inv_mem' {a} ha := ⟨by
      change a.z⁻¹ * tame a.x.1 a.x.2 = 1
      rw [ha.1, tame_unit _ _ ha.2.1 ha.2.2, inv_one, one_mul],
    by change a.x.1.1⁻¹ = 1; rw [ha.2.1, inv_one],
    by change a.x.2.1⁻¹ = 1; rw [ha.2.2, inv_one]⟩

/-- The lift of `G(F) ⊇ t^ℤ`: the classes `(1, ((m, 1), 1))`, on which the cocycle vanishes. -/
def tameRat : Subgroup TameCover where
  carrier := {g | g.z = 1 ∧ g.x.1.2 = 1 ∧ g.x.2 = 1}
  mul_mem' {a b} ha hb := ⟨by
      change a.z * b.z * tame a.x.1 b.x.2 = 1
      rw [ha.1, hb.1, hb.2.2, tame_one_right, one_mul, one_mul],
    by change a.x.1.2 * b.x.1.2 = 1; rw [ha.2.1, hb.2.1, one_mul],
    by change a.x.2 * b.x.2 = 1; rw [ha.2.2, hb.2.2, one_mul]⟩
  one_mem' := ⟨rfl, rfl, rfl⟩
  inv_mem' {a} ha := ⟨by
      change a.z⁻¹ * tame a.x.1 a.x.2 = 1
      rw [ha.1, ha.2.2, tame_one_right, inv_one, one_mul],
    by change a.x.1.2⁻¹ = 1; rw [ha.2.1, inv_one],
    by change a.x.2⁻¹ = 1; rw [ha.2.2, inv_one]⟩

/-- An element of `µ_2 ⊆ Ĝ` lies over `1`. -/
theorem x_eq_one_of_mem_range {g : TameCover} (h : g ∈ tameExt.inl.range) : g.x = 1 := by
  obtain ⟨z, rfl⟩ := h; rfl

/-- `-1 = 2` is not a square in `F_3`. -/
theorem quadraticChar_zmod3_neg_one : quadraticChar (ZMod 3) (-1) = -1 := by decide

/-- — the tame-symbol `µ_2(F_3)`-cover of `G_m²(K_v)`, `K_v = F_3((t))`
(`q = 3`, `N = 2`), modulo the (split) squares: `Ĝ = µ_2 × (K_v^×/K_v^{×2})²` with the cocycle
`(x, y) ↦ (x₁, y₂)_v`, `Ĝ(F) ⊇` the lift of `t^ℤ × 1`, `K_N = G_m²(O_v)` (no `Ξ`). The extension
does not split (`tameExt_not_split`); `Bun^` has four points, two free `µ_2`-orbits. -/
def tameQuotient :
    MetaplecticQuotient (rootsOfUnity 2 (ZMod 3)) (SqCl × SqCl) TameCover where
  rat := tameRat
  discrete_rat := inferInstance
  level := tameLevel
  isOpen_level := isOpen_discrete _
  isCompact_level := (Set.toFinite _).isCompact
  lattice := ⊥
  lattice_le_center := bot_le
  unipotentRadicals := ∅
  isClosed_unipotentRadical := fun _ h => h.elim
  cocompact_unipotentRadical := fun _ h => h.elim
  ext := tameExt
  inl_mem_center z := Subgroup.mem_center_iff.2 fun g => TameCover.ext' (by
    change g.z * (z : (ZMod 3)ˣ) * tame g.x.1 1 = z * g.z * tame 1 g.x.2
    rw [tame_one_left, tame_one_right, mul_comm g.z]) ((mul_one _).trans (one_mul _).symm)
  rat_inf_range := eq_bot_iff.2 fun g hg => Subgroup.mem_bot.2
    (TameCover.ext' (Subgroup.mem_inf.1 hg).1.1 (x_eq_one_of_mem_range (Subgroup.mem_inf.1 hg).2))
  level_inf_range := eq_bot_iff.2 fun g hg => by
    obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hg
    have h1' : g ∈ tameLevel := (sup_bot_eq tameLevel) ▸ h1
    exact Subgroup.mem_bot.2 (TameCover.ext' h1'.1 (x_eq_one_of_mem_range h2))

/-- The extension `µ_2 ↪ Ĝ ↠ G` does not split: `-1 = [g, h]` is a commutator of the
lifts of `(t, 1)` and `(1, -1)` (the tame symbol `(t, -1)_v = -1`).
Catalogue: nt-con-adelic-double-coset-description-of-the-n-torsor-bun-hat-g-n. -/
theorem tameExt_not_split : ∃ g h : TameCover,
    g * h * g⁻¹ * h⁻¹ = tameQuotient.ext.inl ⟨-1, mem_rootsOfUnity_two _⟩ :=
  ⟨(1, ((Multiplicative.ofAdd 1, 1), 1)), (1, (1, (1, -1))), by decide⟩

/-- `ζ : µ_2(F_3) ≅ {±1} ⊆ ℚ^×` (the quadratic character). -/
def ζT : rootsOfUnity 2 (ZMod 3) →* ℚˣ :=
  (Units.map (Int.castRingHom ℚ).toMonoidHom).comp
    ((quadraticChar (ZMod 3)).toUnitHom.comp (rootsOfUnity 2 (ZMod 3)).subtype)

/-- The constant `-1 ∈ F_3^× ⊆ G_m(F)` in the first factor, lifted to the tame cover (it
lies in `G(F) ∩ G(O_v)`: valuation `0`). -/
def tameγc : TameCover := (1, ((1, -1), 1))

/-- The point `(1, t)` of `G_m²(K_v)`, `v(t) = 1`. -/
def tameGt : TameCover := (1, (1, (Multiplicative.ofAdd 1, 1)))

/-- `Ĝ(F) ⊇` the lift of `F^× × 1` (the constants and `t^ℤ` in the first factor): the
classes `(1, (a, 1))`, on which the cocycle vanishes. -/
def tameRatC : Subgroup TameCover where
  carrier := {g | g.z = 1 ∧ g.x.2 = 1}
  mul_mem' {a b} ha hb := ⟨by
      change a.z * b.z * tame a.x.1 b.x.2 = 1
      rw [ha.1, hb.1, hb.2, tame_one_right, one_mul, one_mul],
    by change a.x.2 * b.x.2 = 1; rw [ha.2, hb.2, one_mul]⟩
  one_mem' := ⟨rfl, rfl⟩
  inv_mem' {a} ha := ⟨by
      change a.z⁻¹ * tame a.x.1 a.x.2 = 1
      rw [ha.1, ha.2, tame_one_right, inv_one, one_mul],
    by change a.x.2⁻¹ = 1; rw [ha.2, inv_one]⟩

/-- The tame cover at empty level, `K = G_m²(O_v)`, with the constant `γc ∈ Ĝ(F)`. -/
def tameQuotientC :
    MetaplecticQuotient (rootsOfUnity 2 (ZMod 3)) (SqCl × SqCl) TameCover where
  rat := tameRatC
  discrete_rat := inferInstance
  level := tameLevel
  isOpen_level := isOpen_discrete _
  isCompact_level := (Set.toFinite _).isCompact
  lattice := ⊥
  lattice_le_center := bot_le
  unipotentRadicals := ∅
  isClosed_unipotentRadical := fun _ h => h.elim
  cocompact_unipotentRadical := fun _ h => h.elim
  ext := tameExt
  inl_mem_center := tameQuotient.inl_mem_center
  rat_inf_range := eq_bot_iff.2 fun _ hg => Subgroup.mem_bot.2
    (TameCover.ext' (Subgroup.mem_inf.1 hg).1.1 (x_eq_one_of_mem_range (Subgroup.mem_inf.1 hg).2))
  level_inf_range := tameQuotient.level_inf_range

/-- The class of `gt` in `Ĝ(F)\Ĝ(A)/K` at empty level. -/
abbrev tameClassGt : tameQuotientC.Cosets := Quotient.mk'' tameGt

/-- Non-free point at empty level: on the tame cover with `γc = (1, ((1, -1), 1)) ∈ Ĝ(F)` and
`K = G_m²(O_v)` (`γc⁻¹ ∈ K`), `-1 ∈ µ_2` fixes the class of `gt = (1, (1, (t, 1)))`, since
`γc gt γc⁻¹ = (-1, t)_v gt = -gt`; so every ζT-equivariant function in `C_ζ` vanishes at `gt`.
Catalogue: nt-con-adelic-double-coset-description-of-the-n-torsor-bun-hat-g-n. -/
theorem tameC_smul_gt_eq :
    (⟨-1, mem_rootsOfUnity_two _⟩ : rootsOfUnity 2 (ZMod 3)) • tameClassGt = tameClassGt ∧
      ∀ f ∈ tameQuotientC.zetaFunctions ℚ ζT, f tameGt = 0 := by
  have hγ : tameγc ∈ tameQuotientC.rat := ⟨rfl, rfl⟩
  have hk : tameγc⁻¹ ∈ tameQuotientC.level := by refine ⟨?_, ?_, ?_⟩ <;> decide
  have e : tameGt =
      tameγc * (tameExt.inl ⟨-1, mem_rootsOfUnity_two _⟩ * tameGt) * tameγc⁻¹ := by decide
  refine ⟨?_, fun f hf => ?_⟩
  · change DoubleCoset.mk tameRatC tameLevel (tameExt.inl ⟨-1, mem_rootsOfUnity_two _⟩ * tameGt) =
      DoubleCoset.mk tameRatC tameLevel tameGt
    exact (DoubleCoset.eq _ _ _ _).2 ⟨tameγc, hγ, tameγc⁻¹, hk, e⟩
  obtain ⟨⟨⟨⟨hl, hr⟩, -⟩, -⟩, hz⟩ := hf
  have hfl := congrFun (LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1
    ((Submodule.mem_iInf _).1 hl tameγc) hγ))
    (tameExt.inl ⟨-1, mem_rootsOfUnity_two _⟩ * tameGt)
  have hfr := congrFun (LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1
    ((Submodule.mem_iInf _).1 hr tameγc⁻¹) (Subgroup.mem_sup_left hk)))
    (tameγc * (tameExt.inl ⟨-1, mem_rootsOfUnity_two _⟩ * tameGt))
  have hfz := congrFun (LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hz
    ⟨-1, mem_rootsOfUnity_two _⟩)) tameGt
  simp only [LinearMap.sub_apply, LinearMap.funLeft_apply, LinearMap.id_apply,
    LinearMap.smul_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, sub_eq_zero] at hfl hfr hfz
  rw [← e] at hfr
  change f (tameExt.inl _ * tameGt) = ((ζT _ : ℚˣ) : ℚ) • f tameGt at hfz
  have hζ : ((ζT ⟨-1, mem_rootsOfUnity_two _⟩ : ℚˣ) : ℚ) = -1 := by
    change (((quadraticChar (ZMod 3) (-1) : ℤ) : ℚ)) = -1
    rw [quadraticChar_zmod3_neg_one]; norm_num
  rw [hζ, ← hfl, ← hfr, smul_eq_mul, neg_one_mul, eq_neg_iff_add_eq_zero] at hfz
  linarith

/-- The truncations `v(x₂)` even (two points of `Bun^`), then all four. -/
def truncT (m : ℕ) (_ : Unit) : Set TameCover := if m = 0 then {g | g.x.2.1 = 1} else Set.univ

/-- The truncations grow. -/
theorem truncT_mono {m n : ℕ} (h : m ≤ n) (α : Unit) : truncT m α ⊆ truncT n α := by
  unfold truncT
  split_ifs with h1 h2 h2
  · exact subset_rfl
  · exact Set.subset_univ _
  · exact absurd (by omega) h1
  · exact subset_rfl

/-- — (14.4) over the tame model: `ker¹ = 1`, truncations `µ ∈ ℕ` growing from
`{v(x₂) even}` to all of `Bun^`, `H µ = C_ζ^{≤µ}`, transitions the extensions by zero. -/
def tameLimit : MetaplecticQuotient.LimitIdentification ℚ ζT (fun _ : Unit => tameQuotient) truncT
    (fun m => ↥(truncTarget (fun _ : Unit => tameQuotient) ζT (truncT m)))
    (truncTr (fun _ : Unit => tameQuotient) ζT truncT truncT_mono) :=
  ofTrunc _ _ truncT truncT_mono
    (fun _ => Set.eq_univ_of_forall fun _ => Set.mem_iUnion.2 ⟨1, by simp [truncT]⟩)
    fun m _ z γ hγ g hg k hk => by
      unfold truncT at hg ⊢
      split_ifs at hg ⊢
      · have hk' : k ∈ tameLevel := (sup_bot_eq tameLevel) ▸ hk
        change ((1 : SqCl × SqCl) * γ.x * g.x * k.x).2.1 = 1
        rw [one_mul]
        change γ.x.2.1 * g.x.2.1 * k.x.2.1 = 1
        rw [show γ.x.2.1 = 1 from congrArg Prod.fst hγ.2.2, show g.x.2.1 = 1 from hg, hk'.2.2,
          one_mul, one_mul]
      · exact Set.mem_univ _

/-- `C_ζ^{≤µ}` on the tame model. -/
abbrev tameH (m : ℕ) : Type := ↥(truncTarget (fun _ : Unit => tameQuotient) ζT (truncT m))

/-- The extension-by-zero transitions of the tame model. -/
abbrev tameTr : ∀ m n : ℕ, m ≤ n → tameH m →ₗ[ℚ] tameH n :=
  truncTr (fun _ : Unit => tameQuotient) ζT truncT truncT_mono

/-- Over the tame model (truncations `{v(x₂) even} ⊊ univ`), (14.4) sends both the class
of `x ∈ C_ζ^{≤0}` at `0` and the class of its extension by zero at `1` to `x`.
Catalogue: nt-con-identification-of-the-limit-metaplectic-cohomology-sheaf-wit. -/
theorem toFun_tameLimit_two_step (x : tameH 0) :
    tameLimit.toFun (Module.DirectLimit.of ℚ ℕ tameH tameTr 1 (tameTr 0 1 zero_le_one x)) =
      (x : Unit → TameCover → ℚ) ∧
    tameLimit.toFun (Module.DirectLimit.of ℚ ℕ tameH tameTr 0 x) = (x : Unit → TameCover → ℚ) :=
  ⟨(toFun_of tameLimit 1 _).trans
      ((congrArg Subtype.val (LinearEquiv.refl_apply (R := ℚ) (tameTr 0 1 zero_le_one x))).trans
        (Submodule.coe_inclusion _ x)),
    (toFun_of tameLimit 0 x).trans (congrArg Subtype.val (LinearEquiv.refl_apply (R := ℚ) x))⟩

end MetaplecticSanity
