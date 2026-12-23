import Canon.AlgebraicGeometry.Group.Reductive.Parabolic
import Canon.AlgebraicGeometry.Group.Linear.Torus.Sanity
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.AdjoinRoot

universe u

open CategoryTheory TensorProduct AlgebraicGeometry.FunctorOfPoints
open AlgebraicGeometry.AffineGroupScheme AlgebraicGeometry.AffineGroupScheme.Example
open AlgebraicGeometry.AffineGroupScheme.ReductiveExample
open AlgebraicGeometry.AffineGroupScheme.TorusExample

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme.ParabolicExample

/-- In a one-point group any two subgroups are complements. -/
theorem isComplement'_of_subsingleton {Γ : Type*} [Group Γ] [Subsingleton Γ] (H L : Subgroup Γ) :
    H.IsComplement' L := by
  have hH : H = ⊤ :=
    (Subgroup.eq_bot_of_subsingleton H).trans (Subgroup.eq_bot_of_subsingleton ⊤).symm
  rw [hH, Subgroup.eq_bot_of_subsingleton L]
  exact Subgroup.isComplement'_top_bot

section Field

variable (K : Type u) [Field K]

local notation "K̄" => AlgebraicClosure K
local notation "res" => CommAlgCat.restrictScalarsAlgebraMap K (AlgebraicClosure K)
local notation "K̄̄" => AlgebraicClosure (AlgebraicClosure K)

/-- `1_{K̄}` and `1` over `K̄` have the same points. -/
def trivialBaseChangeIso :
    (res ⋙ trivialGroup K) ⋙ forget GrpCat ≅ trivialGroup K̄ ⋙ forget GrpCat :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

/-- `(𝔾_a)_{K̄̄}`, base changed twice, and `𝔾_a` over `K̄̄` have the same points. -/
def additiveDoubleBaseChangeIso :
    (CommAlgCat.restrictScalarsAlgebraMap K̄ K̄̄ ⋙ res ⋙ additiveGroup K) ⋙ forget GrpCat ≅
      additiveGroup K̄̄ ⋙ forget GrpCat :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

/-- `1_{K̄}` is a Borel subgroup of itself. -/
theorem isBorel_self_res_trivialGroup : (selfSub (res ⋙ trivialGroup K)).IsBorel := by
  obtain ⟨a⟩ := algEquiv_of_iso (trivialBaseChangeIso K).symm
  have hs := isSmooth_trivialGroup K̄
  have hc := isConnected_trivialGroup K̄
  have := hs.2
  exact ⟨⟨hs.1.equiv a, Algebra.IsGeometricallyReduced.of_injective a.symm.toAlgHom
      a.symm.injective⟩,
    (PrimeSpectrum.homeomorphOfRingEquiv a.toRingEquiv).connectedSpace_iff.mp hc,
    Group.isSolvable_of_comm fun a b => Subsingleton.elim (α := PUnit) a b,
    fun _ _ _ _ _ _ x _ => ⟨x, rfl⟩⟩

/-- Degenerate: the trivial group is a parabolic subgroup of itself (it is smooth, and `1_{K̄}` is
its Borel). Catches a parabolic condition failing on the trivial group (e.g. demanding a proper
subgroup).
Catalogue: nt-def-parabolic-subgroup-2. -/
theorem isParabolic_self_trivialGroup : (selfSub (trivialGroup K)).IsParabolic :=
  ⟨isSmooth_trivialGroup K, selfSub _, isBorel_self_res_trivialGroup K, fun _ x _ => ⟨x, rfl⟩⟩

/-- Non-instance: the trivial subgroup of `𝔾_a` is not parabolic: a Borel subgroup of `(𝔾_a)_{K̄}`
is all of it (`𝔾_a` is connected solvable), and `1 + ...` is not in `1`. Catches "contained in a
Borel" for ⸢contains a Borel⸣, and a Borel replaced by a maximal torus (trivial in `𝔾_a`).
Catalogue: nt-def-parabolic-subgroup-2. -/
theorem not_isParabolic_unit_additiveGroup : ¬ (unitSub (additiveGroup K)).IsParabolic := by
  rintro ⟨-, B, ⟨-, -, -, h⟩, hB⟩
  obtain ⟨a⟩ := algEquiv_of_iso (additiveDoubleBaseChangeIso K).symm
  have hs := isSmooth_additiveGroup K̄̄
  have hc := isConnected_additiveGroup K̄̄
  have := hs.2
  obtain ⟨y, hy⟩ := h (selfSub _)
    ⟨hs.1.equiv a, Algebra.IsGeometricallyReduced.of_injective a.symm.toAlgHom a.symm.injective⟩
    ((PrimeSpectrum.homeomorphOfRingEquiv a.toRingEquiv).connectedSpace_iff.mp hc)
    (Group.isSolvable_of_comm fun a b => @mul_comm (Multiplicative K̄̄) _ a b)
    (fun _ x _ => ⟨x, rfl⟩) (.of K̄̄ K̄̄) ⟨Multiplicative.ofAdd (1 : K̄̄), rfl⟩
  obtain ⟨z, hz⟩ := hB _ ⟨y, hy⟩
  exact one_ne_zero (congrArg Multiplicative.toAdd hz : (0 : K̄̄) = 1).symm

/-- Characterisation (easiest case): a smooth closed subgroup containing a parabolic one is
parabolic. Catches the inclusion reversed (`P ⊆ B`), which is closed downwards instead.
Catalogue: nt-def-parabolic-subgroup-2. -/
theorem IsParabolic.mono {G : CommAlgCat.{u} K ⥤ GrpCat.{u}} [(G ⋙ forget GrpCat).IsCorepresentable]
    {P Q : ClosedSubgroup G} (hP : P.IsParabolic) (hQ : IsSmooth Q.group)
    (hPQ : ∀ R, (P.ι.app R).hom.range ≤ (Q.ι.app R).hom.range) : Q.IsParabolic :=
  let ⟨_, B, hB, hle⟩ := hP
  ⟨hQ, B, hB, fun R => (hle R).trans (hPQ _)⟩

/-- Degenerate: the trivial group is a minimal parabolic subgroup of itself. Catches a minimality
that fails when the only parabolic is the whole group.
Catalogue: nt-def-minimal-parabolic-k-subgroup. -/
theorem isMinimalParabolic_self_trivialGroup : (selfSub (trivialGroup K)).IsMinimalParabolic :=
  ⟨isParabolic_self_trivialGroup K, fun _ _ _ _ _ _ =>
    ⟨1, @Subsingleton.elim _ (inferInstanceAs (Subsingleton PUnit)) _ _⟩⟩

/-- Non-instance: the trivial subgroup of `𝔾_a` is not a minimal parabolic subgroup, although no
closed subgroup is smaller. Catches minimality among all closed subgroups with the parabolic
condition on `P` itself dropped.
Catalogue: nt-def-minimal-parabolic-k-subgroup. -/
theorem not_isMinimalParabolic_unit_additiveGroup :
    ¬ (unitSub (additiveGroup K)).IsMinimalParabolic :=
  fun h => not_isParabolic_unit_additiveGroup K h.1

variable {K} {G : CommAlgCat.{u} K ⥤ GrpCat.{u}} [(G ⋙ forget GrpCat).IsCorepresentable]

/-- Degenerate: `P₀` is a standard parabolic subgroup for itself (`I = ∅`, `P_∅ = P₀`).
Catalogue: nt-def-base-of-the-relative-root-system-and-the-parabolic-k-subgrou. -/
theorem isStandardParabolic_self {P₀ : ClosedSubgroup G} (h : P₀.IsParabolic) :
    P₀.IsStandardParabolic P₀ :=
  ⟨h, fun _ => le_rfl⟩

/-- A smooth `G` is standard (`I = _kΔ`, `P_Δ = G`). Catches the inclusion `P₀ ⊆ P` reversed.
Catalogue: nt-def-base-of-the-relative-root-system-and-the-parabolic-k-subgrou. -/
theorem isStandardParabolic_top {P₀ : ClosedSubgroup G} (h : P₀.IsParabolic) (hG : IsSmooth G) :
    P₀.IsStandardParabolic (selfSub G) :=
  ⟨IsParabolic.mono K h hG fun _ x _ => ⟨x, rfl⟩, fun _ x _ => ⟨x, rfl⟩⟩

variable (K) in
/-- Non-instance: in `𝔾_a`, the trivial subgroup is not standard with respect to `P₀ = 𝔾_a`: it is
not parabolic, and it does not contain `P₀`. Catches a standard parabolic with no condition (the
definition `True`) and one that drops the parabolic condition together with the containment.
Catalogue: nt-def-base-of-the-relative-root-system-and-the-parabolic-k-subgrou. -/
theorem not_isStandardParabolic_unit_additiveGroup :
    ¬ (selfSub (additiveGroup K)).IsStandardParabolic (unitSub (additiveGroup K)) :=
  fun h => not_isParabolic_unit_additiveGroup K h.1

/-- Degenerate: `0 ∈ g_α` (`1 ∈ Lie(G)` in multiplicative notation) for every torus and
character. Catches a root space defined by a condition failing at `0`.
Catalogue: nt-def-the-subalgebra-g-and-the-root-subgroup-u-for-a-k-root. -/
theorem one_mem_rootSpace (S : ClosedSubgroup G) (α : characterGroup S.group) :
    (1 : lieAlgebra G) ∈ S.rootSpace α := by
  intro R s
  simp only [OneMemClass.coe_one, map_one, mul_one, mul_inv_cancel]

end Field

section AlphaP

variable (p : ℕ) [Fact p.Prime]

/-- `(a + b)^p = a^p + b^p` in every `𝔽_p`-algebra, the zero ring included. -/
theorem add_pow_eq_of_zmodAlgebra (R : Type*) [CommRing R] [Algebra (ZMod p) R] (a b : R) :
    (a + b) ^ p = a ^ p + b ^ p := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  have : CharP R p := charP_of_injective_algebraMap (algebraMap (ZMod p) R).injective p
  exact add_pow_char a b p

/-- `α_p(R) = {a ∈ R | a^p = 0}`, an additive subgroup of an `𝔽_p`-algebra `R`. -/
def alphaPPoints (R : Type*) [CommRing R] [Algebra (ZMod p) R] : AddSubgroup R where
  carrier := {a | a ^ p = 0}
  add_mem' {a b} ha hb := by
    change (a + b) ^ p = 0
    rw [add_pow_eq_of_zmodAlgebra p R, ha, hb, add_zero]
  zero_mem' := zero_pow (Fact.out : p.Prime).ne_zero
  neg_mem' {a} ha := by
    change (-a) ^ p = 0
    rw [neg_pow, (ha : a ^ p = 0), mul_zero]

/-- The group scheme `α_p` over `𝔽_p`, `R ↦ {a ∈ R | a^p = 0}` (written multiplicatively). -/
def alphaP : CommAlgCat.{0} (ZMod p) ⥤ GrpCat.{0} where
  obj R := GrpCat.of (Multiplicative (alphaPPoints p R))
  map {R S} φ := GrpCat.ofHom (AddMonoidHom.toMultiplicative
    { toFun := fun a => ⟨φ.hom (a : R), by
        change φ.hom (a : R) ^ p = 0
        rw [← map_pow, (a.2 : (a : R) ^ p = 0), map_zero]⟩
      map_zero' := Subtype.ext (map_zero φ.hom)
      map_add' := fun a b => Subtype.ext (map_add φ.hom (a : R) b) })
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `x^p = 0` in `𝔽_p[x]/(x^p)`. -/
theorem alphaP_root_pow_eq_zero :
    AdjoinRoot.root (Polynomial.X ^ p : Polynomial (ZMod p)) ^ p = 0 := by
  rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]

/-- `Spec 𝔽_p[x]/(x^p)` corepresents `α_p`: `Hom(𝔽_p[x]/(x^p), R) ≃ α_p(R)`, `f ↦ f(x)`. -/
def alphaPCorep : (alphaP p ⋙ forget GrpCat).CorepresentableBy
    (CommAlgCat.of (ZMod p) (AdjoinRoot (Polynomial.X ^ p : Polynomial (ZMod p)))) where
  homEquiv {Y} :=
    { toFun := fun f => Multiplicative.ofAdd ⟨f.hom (AdjoinRoot.root _), by
        change f.hom _ ^ p = 0
        rw [← map_pow, alphaP_root_pow_eq_zero, map_zero]⟩
      invFun := fun y => CommAlgCat.ofHom (AdjoinRoot.liftAlgHom _ (Algebra.ofId (ZMod p) Y)
        ((Multiplicative.toAdd y : alphaPPoints p Y) : Y) (by
          rw [Polynomial.eval₂_X_pow]
          exact (Multiplicative.toAdd y).2))
      left_inv := fun f => CommAlgCat.hom_ext (AdjoinRoot.algHom_ext
        (AdjoinRoot.liftAlgHom_root _ _ _ _))
      right_inv := fun y => Multiplicative.toAdd.injective (Subtype.ext
        (AdjoinRoot.liftAlgHom_root _ _ _ _)) }
  homEquiv_comp _ _ := rfl

instance : (alphaP p ⋙ forget GrpCat).IsCorepresentable :=
  (alphaPCorep p).isCorepresentable

/-- `α_p` is not smooth: `x ≠ 0` is nilpotent in `𝔽_p[x]/(x^p)`. -/
theorem not_isSmooth_alphaP : ¬ IsSmooth (alphaP p) := by
  rintro ⟨-, h⟩
  let e := CommAlgCat.algEquivOfIso (alphaPCorep p).isoCoreprX
  have := Algebra.IsGeometricallyReduced.of_injective e.toAlgHom e.injective
  have : IsReduced (AdjoinRoot (Polynomial.X ^ p : Polynomial (ZMod p))) :=
    Algebra.isReduced_of_isGeometricallyReduced (ZMod p)
  have h0 := IsReduced.eq_zero _ ⟨p, alphaP_root_pow_eq_zero p⟩
  refine AdjoinRoot.mk_ne_zero_of_degree_lt (Polynomial.monic_X_pow p) Polynomial.X_ne_zero
    ?_ (AdjoinRoot.mk_X.trans h0)
  rw [Polynomial.degree_X, Polynomial.degree_X_pow]
  exact_mod_cast (Fact.out : p.Prime).one_lt

/-- Non-instance: over `𝔽_p`, `α_p` is not a parabolic subgroup of itself, since it is not
smooth, although its trivial subgroup is a Borel subgroup of `(α_p)_{𝔽̄_p}` (every smooth closed
subgroup of `α_p` is trivial). Catches the smoothness clause dropped, under which
non-reduced subgroup schemes such as `{g ∈ GL_2 | g_10^2 = 0}` over `𝔽_2` are parabolic.
Catalogue: nt-def-parabolic-subgroup-2. -/
theorem not_isParabolic_self_alphaP : ¬ (selfSub (alphaP p)).IsParabolic :=
  fun h => not_isSmooth_alphaP p h.1

end AlphaP

/-- The identity character `t ↦ t` of `𝔾_m`. -/
def idCharacter : characterGroup (selfSub (multiplicativeGroup ℚ)).group :=
  ⟨fun R => MonoidHom.id (R : Type)ˣ, fun _ _ _ _ => rfl⟩

/-- The point `2 ∈ 𝔾_m(ℚ)`. -/
def twoUnit : (selfSub (multiplicativeGroup ℚ)).group.obj (.of ℚ ℚ) :=
  Units.mk0 (2 : ℚ) two_ne_zero

/-- `1 + ε ∈ Lie(𝔾_m)`. -/
theorem epsUnit_mem_lieAlgebra :
    (epsUnit ℚ : (multiplicativeGroup ℚ).obj (.of ℚ (DualNumber ℚ))) ∈
      lieAlgebra (multiplicativeGroup ℚ) := by
  refine MonoidHom.mem_ker.mpr (Units.ext ?_)
  change TrivSqZeroExt.fst (1 + DualNumber.eps : DualNumber ℚ) = 1
  simp

/-- Characterisation (easiest instance): over `ℚ`, a vector of `Lie(𝔾_m)` of weight `β` with
`β(2) ≠ 1` is `0` (a commutative group has only the weight `0` on its Lie algebra). Catches a
root space that ignores the character.
Catalogue: nt-def-the-subalgebra-g-and-the-root-subgroup-u-for-a-k-root. -/
theorem eq_one_of_mem_rootSpace {β : characterGroup (selfSub (multiplicativeGroup ℚ)).group}
    (hβ : ((β.1 (.of ℚ ℚ) twoUnit : ℚˣ) : ℚ) ≠ 1) {x : lieAlgebra (multiplicativeGroup ℚ)}
    (hx : x ∈ (selfSub (multiplicativeGroup ℚ)).rootSpace β) : x = 1 := by
  have h := hx (.of ℚ ℚ) twoUnit
  dsimp only at h
  have hc : ∀ a b : (DualNumber ℚ)ˣ, a * b * a⁻¹ = b := fun a b => by
    rw [mul_comm a b, mul_inv_cancel_right]
  have h' := (hc _ _).symm.trans h
  let e : DualNumber ℚ →ₐ[ℚ] DualNumber ℚ := DualNumber.lift
    ⟨(Algebra.ofId ℚ (DualNumber ℚ), DualNumber.eps), DualNumber.eps_mul_eps,
      fun _ => Commute.all _ _⟩
  let xv : DualNumber ℚ := Units.val (α := DualNumber ℚ) x.1
  let c : ℚ := ((β.1 (.of ℚ ℚ) twoUnit : ℚˣ) : ℚ)
  have h2 : (e xv).snd = (TrivSqZeroExt.map (c • LinearMap.id : ℚ →ₗ[ℚ] ℚ) (e xv)).snd :=
    congrArg (fun u : (DualNumber ℚ)ˣ => (Units.val u).snd) h'
  rw [TrivSqZeroExt.snd_map, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul] at h2
  have he : (e xv).snd = xv.snd := by
    simp only [e, DualNumber.lift_apply_apply, Algebra.ofId_apply,
      TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, DualNumber.snd_eps, smul_eq_mul, mul_one,
      DualNumber.fst_eps, MulOpposite.op_zero, smul_zero, add_zero, zero_add]
  rw [he] at h2
  have h0 : xv.fst = 1 := congrArg (fun u : ℚˣ => (u : ℚ)) (MonoidHom.mem_ker.mp x.2)
  have hb : xv.snd = 0 :=
    (mul_eq_zero.mp (by linear_combination h2 : (1 - c) * xv.snd = 0)).resolve_left
      (sub_ne_zero.mpr hβ.symm)
  apply Subtype.ext
  show (x.1 : (DualNumber ℚ)ˣ) = 1
  exact Units.ext (TrivSqZeroExt.ext h0 hb)

/-- Non-instance: `1 + ε` is not in the root space `g_t` of `𝔾_m` for its identity character
(`𝔾_m` is commutative, so only weight `0` occurs in `Lie(𝔾_m)`). Catches a root space that ignores
the character (the centraliser of `S` in `Lie(G)`), under which `1 + ε ∈ g_t`.
Catalogue: nt-def-the-subalgebra-g-and-the-root-subgroup-u-for-a-k-root. -/
theorem epsUnit_not_mem_rootSpace :
    (⟨_, epsUnit_mem_lieAlgebra⟩ : lieAlgebra (multiplicativeGroup ℚ)) ∉
      (selfSub (multiplicativeGroup ℚ)).rootSpace idCharacter := fun h =>
  epsUnit_ne_one ℚ (congrArg Subtype.val (eq_one_of_mem_rootSpace
    (by change ((Units.mk0 (2 : ℚ) two_ne_zero : ℚˣ) : ℚ) ≠ 1; norm_num) h))

section ScalarRep

variable (K : Type u) [Field K]

/-- Every vector of `R ⊗_K K` is `r • (1 ⊗ 1)`. -/
theorem eq_rid_smul (R : Type u) [CommRing R] [Algebra K R] (x : R ⊗[K] K) :
    x = (Algebra.TensorProduct.rid K R R x) • ((1 : R) ⊗ₜ[K] (1 : K)) := by
  conv_lhs => rw [← (Algebra.TensorProduct.rid K R R).symm_apply_apply x]
  rw [Algebra.TensorProduct.rid_symm_apply, smul_tmul', smul_eq_mul, mul_one]

/-- `R ≅ End_R(R ⊗_K K)`, `r ↦ r · id`. -/
def scalarEquiv (R : Type u) [CommRing R] [Algebra K R] : R ≃+* Module.End R (R ⊗[K] K) :=
  RingEquiv.ofBijective (algebraMap R (Module.End R (R ⊗[K] K))) <| by
    refine ⟨fun u v h => ?_, fun g => ?_⟩
    · have h1 : algebraMap R (Module.End R (R ⊗[K] K)) u (1 ⊗ₜ 1) =
          algebraMap R (Module.End R (R ⊗[K] K)) v (1 ⊗ₜ 1) := by rw [h]
      rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply, smul_tmul', smul_tmul',
        smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h1
      simpa using congrArg (TensorProduct.rid K R) h1
    · refine ⟨Algebra.TensorProduct.rid K R R (g (1 ⊗ₜ 1)), LinearMap.ext fun x => ?_⟩
      rw [Module.algebraMap_end_apply]
      conv_rhs => rw [eq_rid_smul K R x, map_smul]
      conv_lhs => rw [eq_rid_smul K R x]
      rw [smul_comm, ← eq_rid_smul K R (g (1 ⊗ₜ 1))]

/-- `𝔾_m ≅ GL_1`, the scalars `u ↦ u · id` on `R ⊗_K K`, natural in `R`. -/
def gmIsoGL : multiplicativeGroup K ≅ Module.generalLinearGroupFunctor K K :=
  NatIso.ofComponents (fun R => (Units.mapEquiv (scalarEquiv K R).toMulEquiv).toGrpIso)
    fun {R S} φ => GrpCat.hom_ext <| MonoidHom.ext fun x => Units.ext <| LinearMap.ext fun y => by
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul s c =>
        change algebraMap S (Module.End S (S ⊗[K] K))
            (φ.hom (Units.val (α := (R : Type u)) x)) (s ⊗ₜ c) =
          LinearMap.liftBaseChange S (φ.hom.toLinearMap.rTensor K ∘ₗ
            (algebraMap R (Module.End R (R ⊗[K] K))
              (Units.val (α := (R : Type u)) x)).restrictScalars K ∘ₗ
                TensorProduct.mk K R K 1) (s ⊗ₜ c)
        simp [smul_tmul', mul_comm]
      | add y z hy hz => rw [map_add, map_add, hy, hz]

/-- `GL_1 = GL_K` is corepresented by `K[ℤ]`, through `𝔾_m ≅ GL_1`. -/
theorem isCorepresentable_generalLinearGroupFunctor_self :
    (Module.generalLinearGroupFunctor K K ⋙ forget GrpCat).IsCorepresentable :=
  ((multiplicativeGroupCorepresentableBy K).ofIso
    (Functor.isoWhiskerRight (gmIsoGL K) (forget GrpCat))).isCorepresentable

/-- `𝔾_m` is linear: `𝔾_m ≅ GL_1` is a faithful representation on `V = K`. -/
theorem isLinear_multiplicativeGroup : IsLinear (multiplicativeGroup K) :=
  have := isCorepresentable_generalLinearGroupFunctor_self K
  ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, this, (gmIsoGL K).hom,
    isClosedEmbedding_of_comp_eq_id _ _ (gmIsoGL K).hom_inv_id⟩

end ScalarRep

section Radical

variable (p : ℕ) [Fact p.Prime]

local notation "F̄" => AlgebraicClosure (ZMod p)

/-- In an algebra over `𝔽̄_p`, a unipotent element has `p`-power order. -/
theorem exists_pow_eq_one_of_isNilpotent {E : Type} [Ring E] [Algebra F̄ E] {x : E}
    (hx : IsNilpotent (x - 1)) : ∃ m : ℕ, x ^ (p ^ m) = 1 := by
  obtain ⟨N, hN⟩ := hx
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨0, Subsingleton.elim _ _⟩
  have : CharP F̄ p := charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
  have : CharP E p := charP_of_injective_algebraMap (algebraMap F̄ E).injective p
  refine ⟨N, ?_⟩
  have hle : N ≤ p ^ N := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  have h0 : (x - 1) ^ (p ^ N) = 0 := pow_eq_zero_of_le hle hN
  rw [sub_pow_char_pow_of_commute p N (Commute.one_right x), one_pow, sub_eq_zero] at h0
  exact h0

end Radical

section RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

/-- Degenerate: `Φ_∅ = ∅` (roots are nonzero when `2 ≠ 0`): the standard Levi `M_∅ = T` has no
roots. Catches `Φ_I` defined with a closure that contains some root for `I = ∅`.
Catalogue: nt-def-levi-decomposition-levi-factor. -/
theorem rootsSpannedBy_empty [NeZero (2 : R)] : P.rootsSpannedBy ∅ = ∅ := by
  ext i
  simp only [RootPairing.rootsSpannedBy, Set.image_empty, AddSubgroup.closure_empty,
    AddSubgroup.mem_bot, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  exact P.ne_zero i

/-- Characterisation: `Φ_Δ = Φ` for a base `Δ` (`M_Δ = G`): every root, positive or negative, is
an integral combination of simple roots. Catches `Φ_I` defined with nonnegative combinations
(which misses the negative roots) or as `I` itself.
Catalogue: nt-def-levi-decomposition-levi-factor. -/
theorem rootsSpannedBy_support (b : P.Base) : P.rootsSpannedBy b.support = Set.univ := by
  ext i
  simp only [RootPairing.rootsSpannedBy, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  have hle := (AddSubmonoid.closure_le (S := (AddSubgroup.closure
    (P.root '' (b.support : Set ι))).toAddSubmonoid)).mpr AddSubgroup.subset_closure
  rcases b.root_mem_or_neg_mem i with h | h
  · exact hle h
  · have h' : -P.root i ∈ AddSubgroup.closure (P.root '' (b.support : Set ι)) := hle h
    simpa using neg_mem h'

/-- Characterisation: for `I` inside a base `Δ` and `R` of characteristic zero, `Φ_I` (integral
combinations) is the library's `Σ_I = RootPairing.rootSubsystem I` (`R`-linear combinations):
a root is an integral combination of `Δ`, and `Δ` is linearly independent. Catches `Φ_I` taken
with nonnegative combinations, or as `I` itself.
Catalogue: nt-def-levi-decomposition-levi-factor. -/
theorem rootsSpannedBy_eq_rootSubsystem [CharZero R] (b : P.Base) {I : Set ι}
    (hI : I ⊆ b.support) : P.rootsSpannedBy I = P.rootSubsystem I := by
  ext i
  simp only [RootPairing.rootsSpannedBy, RootPairing.rootSubsystem, Set.mem_ofPred_eq]
  constructor
  · intro h
    exact (AddSubgroup.closure_le (K := (Submodule.span R (P.root '' I)).toAddSubgroup)).mpr
      Submodule.subset_span h
  · intro h
    obtain ⟨f, hfs, -, hf⟩ := b.exists_root_eq_sum_int i
    obtain ⟨l, hlI, hl⟩ := (Finsupp.mem_span_image_iff_linearCombination R).mp h
    have hls : ↑l.support ⊆ (b.support : Set ι) := fun j hj => hI (hlI hj)
    have hl' : ∑ j ∈ b.support, l j • P.root j = P.root i := by
      rw [← hl, Finsupp.linearCombination_apply, Finsupp.sum,
        Finset.sum_subset (Finset.coe_subset.mp hls)]
      intro j _ hj
      rw [Finsupp.notMem_support_iff.mp hj, zero_smul]
    have h0 : ∑ j ∈ b.support, ((f j : R) - l j) • P.root j = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, Int.cast_smul_eq_zsmul, ← hf, hl', sub_self]
    have hcoef := linearIndepOn_iff'.mp b.linearIndepOn_root b.support _ subset_rfl h0
    rw [hf]
    refine AddSubgroup.sum_mem _ fun j hj => ?_
    by_cases hjI : j ∈ I
    · exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_image_of_mem _ hjI)) _
    · have hlj : l j = 0 := Finsupp.notMem_support_iff.mp fun hj' => hjI (hlI hj')
      have : (f j : R) = 0 := by simpa [hlj] using hcoef j hj
      rw [Int.cast_eq_zero.mp this, zero_smul]
      exact zero_mem _

/-- Catches `W_I`
generated by the reflections outside `I`.
Catalogue: nt-def-base-of-the-relative-root-system-and-the-parabolic-k-subgrou. -/
theorem reflection_mem_reflectionSubgroup {I : Set ι} {i : ι} (hi : i ∈ I) :
    RootPairing.weylGroup.ofIdx P i ∈ P.reflectionSubgroup I :=
  Subgroup.subset_closure ⟨i, hi, rfl⟩

end RootPairing

end AlgebraicGeometry.AffineGroupScheme.ParabolicExample
