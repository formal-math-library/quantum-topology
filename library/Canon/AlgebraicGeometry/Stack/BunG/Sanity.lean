import Canon.AlgebraicGeometry.Stack.BunG
import Canon.AlgebraicGeometry.Group.Reductive.Pinning.GL2
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

noncomputable section

universe u

open CategoryTheory
open Limits MonoidalCategory CartesianMonoidalCategory
open Opposite Coalgebra Module HopfAlgebra AlgebraicGeometry

namespace BunGSanity

section Borel

variable {K : Type*} [CommRing K]
variable {A : Type u} [CommRing A] [HopfAlgebra K A] [IsCocomm K A]
variable {I M N : Type*} [Finite I] [AddCommGroup M] [AddCommGroup N]
variable [Module.Finite ℤ M] [Module.Finite ℤ N]
variable (𝔊 : SplitReductiveGroup K A I M N) (B : 𝔊.rootDatum.Base)
variable {S : Type*} [CommRing S] [Algebra K S]

/-- If `𝔊` is commutative, conjugating by `λ(t)` does nothing: `λ(t) x λ(t)⁻¹` is the constant
Laurent family `x`. -/
lemma conjTwoRhoCheck_apply_of_isCocomm (x : Points K A S) (a : A) :
    (𝔊.conjTwoRhoCheck B x).val.ofConv a =
      LaurentPolynomial.C (x.val.ofConv a) := by
  have hconj : ∀ s y : Points K A (LaurentPolynomial S), s * y * s⁻¹ = y :=
    fun s y => mul_inv_cancel_comm s y
  dsimp only [SplitReductiveGroup.conjTwoRhoCheck]
  rw [hconj]
  change (IsScalarTower.toAlgHom K S (LaurentPolynomial S)) (x.val.ofConv a) = _
  rw [LaurentPolynomial.C_eq_algebraMap, IsScalarTower.toAlgHom_apply]

/-- When `𝔊` is commutative (so a split torus), the Borel subgroup is everything:
`B(S) = 𝔊(S)`. -/
theorem borel_eq_univ_of_isCocomm :
    𝔊.borel B S = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  refine ⟨fun a => Polynomial.C (x.val.ofConv a), fun a => ?_⟩
  rw [conjTwoRhoCheck_apply_of_isCocomm, Polynomial.toLaurent_C]

/-- When `𝔊` is commutative, its maximal unipotent subgroup has only the identity point. -/
theorem unipotentRadical_eq_one_of_isCocomm :
    𝔊.unipotentRadical B S = {1} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩
  · refine ⟨fun a => Polynomial.C (algebraMap K S (counit a)), fun a => ⟨?_, ?_⟩⟩
    · rw [Polynomial.toLaurent_C, conjTwoRhoCheck_apply_of_isCocomm]
      rfl
    · exact Polynomial.eval_C
  · rintro x ⟨φ, hφ⟩
    have hx : ∀ a, x.val.ofConv a = algebraMap K S (counit a) := by
      intro a
      obtain ⟨hfam, hlim⟩ := hφ a
      rw [conjTwoRhoCheck_apply_of_isCocomm, ← Polynomial.toLaurent_C] at hfam
      rw [← hlim, Polynomial.toLaurent_injective hfam, Polynomial.eval_C]
    exact Units.ext (WithConv.ofConv_injective (AlgHom.ext hx))

end Borel

section BorelGL2

open ReductivePinningSanity.GL2

lemma twoRhoCheck_gl2 :
    (gl2Split (k := ℚ)).twoRhoCheck gl2Base =
      ((1 : ℤ), (-1 : ℤ)) := by
  have pick : ∀ {N : Type} [AddCommMonoid N] (p : Bool → Prop) (w : Bool → N),
      (∀ e, p e ↔ e = true) → ∑ᶠ (e) (_ : p e), w e = w true := by
    intro N _ p w hp
    simp only [hp]
    exact finsum_cond_eq_left
  dsimp only [SplitReductiveGroup.twoRhoCheck]
  rw [pick]
  · rfl
  · intro e
    exact gl2Base_isPos_iff e

/-- The polynomial family `u_α(t²)` of upper unitriangular matrices; it is what `u_α(1)` becomes
after conjugation by `λ(t) = diag(t, t⁻¹)`. -/
def gl2ConjPoly :
    GL2 ℚ →ₐ[ℚ] Polynomial ℚ :=
  liftGL2
    ![![1, Polynomial.X ^ 2], ![0, 1]]
    (by simp)

open LaurentPolynomial in
lemma torusPoint_twoRhoCheck_gl2 (r c : Fin 2) :
    (torusPoint
        ((gl2Split (k := ℚ)).torus : GL2 ℚ →ₐ[ℚ] _)
        (cocharacterPoint
          ((gl2Split (k := ℚ)).rootDatum.toLinearMap.flip
            ((gl2Split (k := ℚ)).twoRhoCheck gl2Base))
          (universalUnit ℚ))).val.ofConv (x r c) =
      ![![T 1, 0], ![0, T (-1)]] r c := by
  rw [twoRhoCheck_gl2]
  change AddMonoidAlgebra.lift ℚ _ XG _ (torusAlgHom ℚ (x r c)) = _
  rw [torusAlgHom_x]
  fin_cases r <;> fin_cases c <;>
    simp [cocharacterPoint, universalUnit,
      AddMonoidAlgebra.lift_single, gl2Split]
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [IsUnit.unit_spec, ← T_add]
  simp

lemma rootPoint_one_gl2 (r c : Fin 2) :
    (pointsMap ℚ (GL2 ℚ)
        (IsScalarTower.toAlgHom ℚ ℚ (LaurentPolynomial ℚ))
        (rootPoint
          ((gl2Pinning (k := ℚ)).rootHom
            ⟨true, Finset.mem_singleton_self true⟩)
          (1 : ℚ))).val.ofConv (x r c) =
      ![![1, 1], ![0, 1]] r c := by
  change algebraMap ℚ (LaurentPolynomial ℚ)
    (Polynomial.aeval (1 : ℚ) (rootHomGL2 ℚ true (x r c))) = _
  rw [rootHomGL2_true_x]
  fin_cases r <;> fin_cases c <;> simp

open LaurentPolynomial in
lemma gl2ConjPoly_x (r c : Fin 2) :
    (Polynomial.toLaurentAlg.comp gl2ConjPoly) (x r c) =
      ![![1, T 2], ![0, 1]] r c := by
  rw [gl2ConjPoly, AlgHom.comp_apply, liftGL2_x]
  fin_cases r <;> fin_cases c <;> simp [Polynomial.toLaurent_X_pow]

lemma conj_gl2 :
    (gl2Split (k := ℚ)).conjTwoRhoCheck
        gl2Base
        (rootPoint
          ((gl2Pinning (k := ℚ)).rootHom
            ⟨true, Finset.mem_singleton_self true⟩)
          (1 : ℚ)) =
      Points.ofAlgHom ℚ (GL2 ℚ)
        (Polynomial.toLaurentAlg.comp gl2ConjPoly) := by
  dsimp only [SplitReductiveGroup.conjTwoRhoCheck]
  -- Clear the inverse, then compare the two matrix products entry by entry.
  rw [mul_inv_eq_iff_eq_mul]
  apply point_ext
  intro i j
  simp only [mul_val, ofAlgHom_val, Fin.sum_univ_two,
    torusPoint_twoRhoCheck_gl2, rootPoint_one_gl2, gl2ConjPoly_x]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add]
  rw [← LaurentPolynomial.T_add]
  norm_num

/-- Sign check for `GL₂`: with `α` the positive root, `u_α(1)` lies in `U(ℚ)`, because
`λ(t) u_α(1) λ(t)⁻¹ = u_α(t²)` tends to `1` as `t → 0`. Hence `U` and `B` contain the positive root
subgroups rather than the negative ones. -/
theorem rootPoint_pos_mem_unipotentRadical_gl2 : rootPoint
    ((gl2Pinning (k := ℚ)).rootHom ⟨true, Finset.mem_singleton_self true⟩)
    (1 : ℚ) ∈ (gl2Split (k := ℚ)).unipotentRadical gl2Base ℚ := by
  have hlim : (Polynomial.aeval (0 : ℚ)).comp gl2ConjPoly =
      Bialgebra.counitAlgHom ℚ (GL2 ℚ) := by
    refine algHom_ext fun r c => ?_
    rw [AlgHom.comp_apply, gl2ConjPoly]
    rw [liftGL2_x, counit_x]
    fin_cases r <;> fin_cases c <;> simp
  refine ⟨gl2ConjPoly, fun h => ⟨?_, ?_⟩⟩
  · rw [conj_gl2]
    rfl
  · rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, hlim]
    rfl

end BorelGL2

section Dimension

open ReductivePinningSanity.GL2

/-- `δ_{GL₂} = 4 (n - 1)` in genus `n`, since `GL₂` has dimension `4`: the rank of `ℤ²` plus the two
roots `±α`. -/
theorem dimBunG_gl2 (n : ℕ) :
    (gl2Split (k := ℚ)).dimBunG n = ((n : ℤ) - 1) * 4 := by
  have hroots : Nat.card (gl2Split (k := ℚ)).roots = 2 := by
    have hinj := (gl2Split (k := ℚ)).rootDatum.root.injective
    rw [SplitReductiveGroup.roots, Nat.card_range_of_injective hinj]
    simp
  have hrank : Module.finrank ℤ XG = 2 :=
    (Module.finrank_eq_card_basis (Basis.finTwoProd ℤ).dualBasis).trans
      (Fintype.card_fin 2)
  simp only [SplitReductiveGroup.dimBunG, hrank, hroots]
  norm_num

/-- In genus one, `δ_𝔊` vanishes whatever `𝔊` is. -/
theorem dimBunG_genus_one {K : Type*} [CommRing K]
    {A : Type u} [CommRing A] [HopfAlgebra K A]
    {I M N : Type*} [Finite I] [AddCommGroup M] [AddCommGroup N]
    [Module.Finite ℤ M] [Module.Finite ℤ N]
    (𝔊 : SplitReductiveGroup K A I M N) :
    𝔊.dimBunG 1 = 0 := by
  simp [SplitReductiveGroup.dimBunG]

/-- `δ_{N_{ρ(ω)}} = 1 - n` for `GL₂` in genus `n`, where `N = 𝔾_a` is twisted into the line bundle
`ω_X`. For `ℙ¹` the value is `dim [H¹(𝒪(-2)) / H⁰(𝒪(-2))] = 1`. -/
theorem dimBunNTwisted_gl2 (n : ℕ) :
    (gl2Split (k := ℚ)).dimBunNTwisted gl2Base n = 1 - n := by
  have pick : ∀ {N : Type} [AddCommMonoid N] (p : Bool → Prop) (w : Bool → N),
      (∀ e, p e ↔ e = true) → ∑ᶠ (e) (_ : p e), w e = w true := by
    intro N _ p w hp
    simp only [hp]
    exact finsum_cond_eq_left
  have count : ∀ p : Bool → Prop, (∀ e, p e ↔ e = true) → Nat.card {e // p e} = 1 := by
    intro p hp
    rw [Nat.card_congr (Equiv.subtypeEquivRight hp)]
    simp
  simp only [SplitReductiveGroup.dimBunNTwisted,
    SplitReductiveGroup.twoRho, SplitReductiveGroup.twoRhoCheck]
  rw [pick, pick, count, RootPairing.root_coroot_two]
  · push_cast
    ring
  all_goals
    intro e
    exact gl2Base_isPos_iff e

/-- In genus one, `δ_{N_{ρ(ω)}}` vanishes: there `ω_X` is trivial and `χ(𝒪) = 0`. -/
theorem dimBunNTwisted_genus_one {K : Type*} [CommRing K]
    {A : Type u} [CommRing A] [HopfAlgebra K A]
    {I M N : Type*} [Finite I] [AddCommGroup M] [AddCommGroup N]
    [Module.Finite ℤ M] [Module.Finite ℤ N]
    (𝔊 : SplitReductiveGroup K A I M N) (B : 𝔊.rootDatum.Base) :
    𝔊.dimBunNTwisted B 1 = 0 := by
  unfold SplitReductiveGroup.dimBunNTwisted
  simp

end Dimension

section Bun

variable {W : Scheme.{u}} {𝒦 V : Over W} [GrpObj 𝒦]

/-- The total space of a torsor is nonempty as soon as the base is. -/
theorem Scheme.Torsor.nonempty_tot (E : Scheme.Torsor 𝒦 V)
    [Nonempty V.left] : Nonempty E.tot.left := by
  obtain ⟨v⟩ := ‹Nonempty V.left›
  obtain ⟨e, _⟩ := E.surjective.surj v
  exact ⟨e⟩

/-- Any two points of a fibre differ by a group element: there is a division map
`d : E ×_V E → 𝒦` satisfying `d(e, e') e' = e`. -/
theorem Scheme.Torsor.exists_division (E : Scheme.Torsor 𝒦 V) :
    ∃ d : pullback E.proj E.proj ⟶ 𝒦,
      lift d (pullback.snd E.proj E.proj) ≫ ModObj.smul (M := 𝒦) (X := E.tot) =
        pullback.fst E.proj E.proj := by
  have hshear := E.isIso_act
  have hright : inv (pullback.lift _ _ E.smul_proj) ≫ snd 𝒦 E.tot =
      pullback.snd E.proj E.proj := by
    rw [IsIso.inv_comp_eq]
    exact (pullback.lift_snd _ _ _).symm
  have hpair : lift (inv (pullback.lift _ _ E.smul_proj) ≫ fst 𝒦 E.tot)
      (pullback.snd E.proj E.proj) = inv (pullback.lift _ _ E.smul_proj) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [hright]
  refine ⟨inv (pullback.lift _ _ E.smul_proj) ≫ fst 𝒦 E.tot, ?_⟩
  rw [hpair, IsIso.inv_comp_eq, pullback.lift_fst]

variable {U R : Scheme.{u}} {q : U ⟶ R} {𝒲 : Over U} [GrpObj 𝒲]

/-- The fibres of `Bun_𝒲` are groupoids: if a morphism lies over an isomorphism of test schemes,
then it is an isomorphism on total spaces. -/
theorem Bun.isIso_tot_of_isIso_base {P Q : Bun q 𝒲} (φ : P ⟶ Q)
    [IsIso (Bun.Hom.base φ)] : IsIso (Bun.Hom.tot φ) := by
  have hsq := Bun.Hom.isPullback φ
  exact hsq.isIso_fst_of_isIso

end Bun

section Trivial

open scoped MonObj

variable {D : Type*} [Category D] [CartesianMonoidalCategory D]
variable (A B : D) [GrpObj A]

/-- The left action of `A` on `A ⊗ B` that multiplies the `A`-factor and leaves `B` alone. -/
abbrev trivialModObj : ModObj A (A ⊗ B) where
  smul := (α_ A A B).inv ≫ μ ▷ B
  one_smul := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.mul_eq_mul,
      MonObj.comp_mul, MonObj.one_eq_one, MonObj.comp_one, leftUnitor_hom]
  mul_smul := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.mul_eq_mul,
      MonObj.comp_mul, mul_assoc]

attribute [local instance]
  trivialModObj in
lemma trivial_smul :
    ModObj.smul (M := A) (X := A ⊗ B) = (α_ A A B).inv ≫ μ ▷ B := rfl

attribute [local instance]
  trivialModObj in
lemma trivial_smul_snd :
    ModObj.smul (M := A) (X := A ⊗ B) ≫ snd A B =
      snd A (A ⊗ B) ≫ snd A B := by
  simp [trivial_smul]

attribute [local instance]
  trivialModObj in
/-- For the trivial torsor, the shear `(g, h, y) ↦ ((g h, y), (h, y))` is invertible. -/
lemma isIso_trivial_shear [HasPullbacks D] : IsIso
    (pullback.lift (ModObj.smul (M := A) (X := A ⊗ B)) (snd A (A ⊗ B))
      (trivial_smul_snd A B)) := by
  -- The inverse sends `((a, y), (h, y))` to `(a h⁻¹, h, y)`.
  refine ⟨lift ((pullback.fst (snd A B) (snd A B) ≫ fst A B) *
      (pullback.snd (snd A B) (snd A B) ≫ fst A B)⁻¹) (pullback.snd _ _), ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext <;> simp only [Category.assoc, lift_fst,
      lift_snd, MonObj.comp_mul, GrpObj.comp_inv, pullback.lift_fst_assoc,
      pullback.lift_snd_assoc, pullback.lift_snd, Category.id_comp]
    simp [MonObj.mul_eq_mul, MonObj.comp_mul, trivial_smul]
  · apply pullback.hom_ext <;> simp only [Category.assoc, pullback.lift_fst,
      pullback.lift_snd, lift_snd, Category.id_comp]
    apply CartesianMonoidalCategory.hom_ext <;> simp only [trivial_smul]
    · simp [MonObj.mul_eq_mul, MonObj.comp_mul]
    · simp [pullback.condition]

variable {W : Scheme.{u}} (𝒦 V : Over W) [GrpObj 𝒦]

lemma surjective_snd :
    Surjective (snd 𝒦 V).left := by
  rw [Over.snd_left]
  -- The unit of `𝒦` gives a section of the projection.
  let s : V.left ⟶ pullback 𝒦.hom V.hom :=
    pullback.lift (V.hom ≫ (η[𝒦]).left) (𝟙 V.left) (by simp)
  have hs : s ≫ pullback.snd 𝒦.hom V.hom = 𝟙 V.left := by
    rw [pullback.lift_snd]
  have : Surjective (s ≫ pullback.snd 𝒦.hom V.hom) := by
    rw [hs]
    infer_instance
  exact Surjective.of_comp s _

/-- The projection `𝒦 ×_W V → V` as a `𝒦`-torsor, the trivial one; `𝒦` is assumed flat and locally
of finite presentation. -/
def trivialTorsor [Flat 𝒦.hom] [LocallyOfFinitePresentation 𝒦.hom] :
    Scheme.Torsor 𝒦 V :=
  letI := trivialModObj 𝒦 V
  { tot := 𝒦 ⊗ V
    proj := snd 𝒦 V
    smul_proj := trivial_smul_snd 𝒦 V
    isIso_act := isIso_trivial_shear 𝒦 V
    flat := by
      rw [Over.snd_left]
      infer_instance
    surjective := surjective_snd 𝒦 V
    locallyOfFinitePresentation := by
      rw [Over.snd_left]
      infer_instance }

variable {U R : Scheme.{u}} (q : U ⟶ R) (𝒲 : Over U) [GrpObj 𝒲]
variable [Flat 𝒲.hom] [LocallyOfFinitePresentation 𝒲.hom]

/-- Over any test scheme `L` there is an object of `Bun_𝒲`, namely the trivial torsor on
`U ×_R L`. -/
theorem Bun.exists_base_eq (L : Over R) :
    ∃ P : Bun q 𝒲, P.base = L :=
  ⟨⟨L, trivialTorsor 𝒲 _⟩, rfl⟩

/-- `Bun_𝒲` has an object: take `L = R` and the trivial torsor over `U ×_R R = U`. -/
theorem Bun.nonempty : Nonempty (Bun q 𝒲) := by
  obtain ⟨P, _⟩ := Bun.exists_base_eq q 𝒲 (Over.mk (𝟙 R))
  exact ⟨P⟩

end Trivial

section Sheaf

attribute [local instance]
  Over.grpObjMkPullbackSnd

variable {X S G : Scheme.{u}}
variable (p : X ⟶ S) (f : G ⟶ S)
variable [GrpObj (Over.mk f)]

lemma bot_mem_topology_top (P : BunG p f) :
    (⊥ : Sieve P) ∈
      Bun.topology (p := p) (𝒢 := Over.mk (pullback.snd f p)) ⊤ P := by
  have hgen : Sieve.generate (⊥ : Presieve P) = ⊥ := by
    refine eq_bot_iff.2 ?_
    rw [Sieve.generate_le_iff]
    exact bot_le
  have hcov := Precoverage.generate_mem_toGrothendieck (X := P) (R := ⊥)
    (J := (⊤ : Precoverage (Over S)).comap Bun.toBase) (Set.mem_univ _)
  rw [hgen] at hcov
  exact hcov

/-- If every family covers, the empty one included, then a sheaf of sets on `Bun_G` cannot have two
different sections over the same object. -/
theorem automorphicSheaf_top_subsingleton
    (ℱ : AutomorphicSheaf p f ⊤ (Type u)) (P : BunG p f) :
    Subsingleton (ℱ.obj.obj (op P)) := by
  have hsh := (isSheaf_iff_isSheaf_of_type _ _).1 ℱ.property ⊥ (bot_mem_topology_top p f P)
  refine ⟨fun s₁ s₂ => ?_⟩
  exact hsh.isSeparatedFor.ext fun _ _ hbot => ((Sieve.bot_apply _).1 hbot).elim

/-- As soon as `Bun_G` has an object, the constant presheaf with value `Bool` fails to be an
automorphic sheaf for the indiscrete precoverage: its two sections would have to agree. -/
theorem not_isSheaf_const_bool
    (P : BunG p f) : ¬ Presheaf.IsSheaf
      (Bun.topology (𝒢 := Over.mk (pullback.snd f p)) (p := p) ⊤)
      ((Functor.const _).obj (ULift.{u} Bool)) := fun hconst => by
  have hbot := (isSheaf_iff_isSheaf_of_type _ _).1 hconst ⊥ (bot_mem_topology_top p f P)
  have heq := hbot.isSeparatedFor.ext (t₁ := ULift.up true) (t₂ := ULift.up false)
    fun _ _ hmem => False.elim ((Sieve.bot_apply _).1 hmem)
  exact Bool.noConfusion (congrArg ULift.down heq)

end Sheaf

end BunGSanity
