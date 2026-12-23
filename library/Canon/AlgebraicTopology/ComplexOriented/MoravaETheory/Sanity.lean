import Canon.AlgebraicTopology.ComplexOriented.MoravaETheory
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.UniversalIsomorphism
import Canon.Lemmas.ComplementaryLemmas.SingularPretheory
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.LinearCombination

noncomputable section

universe u

open CategoryTheory

namespace FormalGroup.MoravaETheorySanity

open FormalGroup

section Helpers

/-- A formal group law in `fgl(R)` is determined by its underlying formal group law. -/
theorem fgl_ext {R : Type*} [CommRing R] {F G : FGL R} (h : F.toFormalGroup = G.toFormalGroup) :
    F = G := by
  obtain ⟨F, _⟩ := F
  obtain ⟨G, _⟩ := G
  cases h
  rfl

/-- The classifying map carries the universal law to `G`. -/
theorem baseChange_classify (U : UniversalFGL.{u}) {R : Type u} [CommRing R] (G : FGL R) :
    (FGL.baseChange (U.classify G)).obj U.F = G :=
  (U.isUniversal R G).exists.choose_spec

/-- `[m]_{𝔾ₐ}(x) = m x`. -/
theorem nSeries_ga {R : Type*} [CommRing R] (m : ℕ) :
    (𝔾ₐ : FormalGroup R).nSeries m = PowerSeries.C (m : R) * PowerSeries.X := by
  induction m with
  | zero => simp [nSeries]
  | succ m ih =>
    have ha : MvPowerSeries.HasSubst ![(𝔾ₐ : FormalGroup R).nSeries m, PowerSeries.X] :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by
        fin_cases s
        · change PowerSeries.constantCoeff ((𝔾ₐ : FormalGroup R).nSeries m) = 0
          rw [ih, map_mul, PowerSeries.constantCoeff_X, mul_zero]
        · exact PowerSeries.constantCoeff_X
    show MvPowerSeries.subst _ (MvPowerSeries.X 0 + MvPowerSeries.X 1) = _
    rw [MvPowerSeries.subst_add ha, MvPowerSeries.subst_X ha, MvPowerSeries.subst_X ha]
    change (𝔾ₐ : FormalGroup R).nSeries m + PowerSeries.X = _
    rw [ih, Nat.cast_succ, map_add, map_one]
    ring

/-- `v₀ = p` for `𝔾ₐ`. -/
theorem coeff_one_nSeries_ga {R : Type*} [CommRing R] (p : ℕ) :
    PowerSeries.coeff (p ^ 0) ((𝔾ₐ : FormalGroup R).nSeries p) = p := by
  rw [nSeries_ga, pow_zero, PowerSeries.coeff_C_mul, PowerSeries.coeff_one_X, mul_one]

/-- The classifying map of `φ_* G` is `φ` composed with the classifying map of `G`. -/
theorem classify_baseChange (U : UniversalFGL.{u}) {R S : Type u} [CommRing R] [CommRing S]
    (G : FGL R) (φ : R →+* S) :
    U.classify ((FGL.baseChange φ).obj G) = φ.comp (U.classify G) := by
  refine (U.isUniversal S _).unique (baseChange_classify U _) ?_
  conv_rhs => rw [← baseChange_classify U G]
  refine fgl_ext (FormalGroup.ext ?_)
  show MvPowerSeries.map (φ.comp (U.classify G)) U.F.toFormalGroup.toPowerSeries =
    MvPowerSeries.map φ (MvPowerSeries.map (U.classify G) U.F.toFormalGroup.toPowerSeries)
  rw [MvPowerSeries.map_map]

section Postcomp

variable {C D D' : Type*} [Category* C] [Category* D] [Category* D'] [Limits.HasZeroMorphisms C]
  [Limits.HasZeroMorphisms D] [Limits.HasZeroMorphisms D'] {ι : Type*} {c : ComplexShape ι}
  (E : TopPair.HomologyPretheory.{u} C c)

/-- Postcomposing with isomorphic functors gives isomorphic theories. -/
def postcompIso {Φ Ψ : C ⥤ D} [Φ.PreservesZeroMorphisms] [Ψ.PreservesZeroMorphisms]
    (e : Φ ≅ Ψ) : E.postcomp Φ ≅ E.postcomp Ψ where
  hom :=
    { homₚ i := Functor.whiskerLeft (E.Hₚ i) e.hom
      hom i := Functor.whiskerLeft (E.H i) e.hom
      iso_comm i := by ext X; simp [TopPair.HomologyPretheory.postcomp]
      w i j := by ext X; simp [TopPair.HomologyPretheory.postcomp] }
  inv :=
    { homₚ i := Functor.whiskerLeft (E.Hₚ i) e.inv
      hom i := Functor.whiskerLeft (E.H i) e.inv
      iso_comm i := by ext X; simp [TopPair.HomologyPretheory.postcomp]
      w i j := by ext X; simp [TopPair.HomologyPretheory.postcomp] }
  hom_inv_id := by
    apply TopPair.HomologyPretheory.Hom.ext <;> funext i <;> ext X <;>
      simp [TopPair.HomologyPretheory.postcomp]
  inv_hom_id := by
    apply TopPair.HomologyPretheory.Hom.ext <;> funext i <;> ext X <;>
      simp [TopPair.HomologyPretheory.postcomp]

/-- Postcomposing with the identity functor does nothing. -/
def postcompId : E.postcomp (𝟭 C) ≅ E where
  hom :=
    { homₚ i := 𝟙 (E.Hₚ i)
      hom i := 𝟙 (E.H i)
      iso_comm i := by ext X; simp [TopPair.HomologyPretheory.postcomp]
      w i j := by ext X; simp [TopPair.HomologyPretheory.postcomp] }
  inv :=
    { homₚ i := 𝟙 (E.Hₚ i)
      hom i := 𝟙 (E.H i)
      iso_comm i := by ext X; simp [TopPair.HomologyPretheory.postcomp]
      w i j := by ext X; simp [TopPair.HomologyPretheory.postcomp] }
  hom_inv_id := by
    apply TopPair.HomologyPretheory.Hom.ext <;> funext i <;> ext X <;>
      simp [TopPair.HomologyPretheory.postcomp]
  inv_hom_id := by
    apply TopPair.HomologyPretheory.Hom.ext <;> funext i <;> ext X <;>
      simp [TopPair.HomologyPretheory.postcomp]

/-- Postcomposing twice is postcomposing with the composite. -/
def postcompComp (Φ : C ⥤ D) (Ψ : D ⥤ D') [Φ.PreservesZeroMorphisms]
    [Ψ.PreservesZeroMorphisms] : (E.postcomp Φ).postcomp Ψ ≅ E.postcomp (Φ ⋙ Ψ) where
  hom :=
    { homₚ i := 𝟙 (E.Hₚ i ⋙ Φ ⋙ Ψ)
      hom i := 𝟙 (E.H i ⋙ Φ ⋙ Ψ)
      iso_comm i := by ext X; simp [TopPair.HomologyPretheory.postcomp]
      w i j := by ext X; simp [TopPair.HomologyPretheory.postcomp] }
  inv :=
    { homₚ i := 𝟙 (E.Hₚ i ⋙ Φ ⋙ Ψ)
      hom i := 𝟙 (E.H i ⋙ Φ ⋙ Ψ)
      iso_comm i := by ext X; simp [TopPair.HomologyPretheory.postcomp]
      w i j := by ext X; simp [TopPair.HomologyPretheory.postcomp] }
  hom_inv_id := by
    apply TopPair.HomologyPretheory.Hom.ext <;> funext i <;> ext X <;>
      simp [TopPair.HomologyPretheory.postcomp]
  inv_hom_id := by
    apply TopPair.HomologyPretheory.Hom.ext <;> funext i <;> ext X <;>
      simp [TopPair.HomologyPretheory.postcomp]

end Postcomp

open ChangeOfRings in
/-- The adjoint of `h : X → f^* Y` sends `s ⊗ x` to `s • h x`. -/
theorem homEquiv_symm_tmul {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    {X : ModuleCat.{u} R} {Y : ModuleCat.{u} S} (h : X ⟶ (ModuleCat.restrictScalars f).obj Y)
    (s : S) (x : X) :
    ((ModuleCat.extendRestrictScalarsAdj f).homEquiv X Y).symm h (s ⊗ₜ[R,f] x) =
      s • (h x : Y) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
open ChangeOfRings in
/-- The coaction-then-base-change map sends `r ⊗ m` to `r φ(w) ⊗ m'` when
`ρ(m) = w ⊗ m'`. -/
theorem coactionBaseChange_tmul {U : UniversalFGL.{u}} {R : Type u} [CommRing R]
    (W : U.UniversalIso) {M : ModuleCat.{u} U.L}
    (ρ : M ⟶ (ModuleCat.restrictScalars W.ηL).obj ((ModuleCat.extendScalars W.ηR).obj M))
    {f f' : U.L →+* R} (φ : W.W →+* R) (hL : φ.comp W.ηL = f) (hR : φ.comp W.ηR = f')
    (m : M) (w : W.W) (m' : M) (hm : ρ m = w ⊗ₜ[U.L, W.ηR] m') (r : R) :
    W.coactionBaseChange ρ φ hL hR (r ⊗ₜ[U.L, f] m) = (r * φ w) ⊗ₜ[U.L, f'] m' := by
  unfold UniversalFGL.UniversalIso.coactionBaseChange
  rw [homEquiv_symm_tmul]
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hm]
  calc _ = r • ((φ w * 1) ⊗ₜ[U.L, f'] m' : (ModuleCat.extendScalars f').obj M) := rfl
    _ = _ := by rw [mul_one, ModuleCat.ExtendScalars.smul_tmul]

/-- A morphism of homology theories is determined by its relative components. -/
theorem hom_ext_homₚ {C : Type*} [Category* C] [Limits.HasZeroMorphisms C] {ι : Type*}
    {c : ComplexShape ι} {E E' : TopPair.HomologyPretheory.{u} C c} {f f' : E ⟶ E'}
    (h : ∀ i, f.homₚ i = f'.homₚ i) : f = f' := by
  apply TopPair.HomologyPretheory.Hom.ext
  · funext i
    exact h i
  · funext i
    rw [← TopPair.HomologyPretheory.iso_homₚ_inv_hom f,
      ← TopPair.HomologyPretheory.iso_homₚ_inv_hom f', h i]

/-- Coaction-then-base-change along the map classifying `g` depends only on `g`. -/
theorem coactionBaseChange_classify_congr {U : UniversalFGL.{u}} {R : Type u} [CommRing R]
    (W : U.UniversalIso) {M : ModuleCat.{u} U.L}
    (ρ : M ⟶ (ModuleCat.restrictScalars W.ηL).obj ((ModuleCat.extendScalars W.ηR).obj M))
    {G G' : FGL R} {g₁ g₂ : G ⟶ G'} (h : g₁ = g₂) :
    W.coactionBaseChange ρ (W.classify g₁) (W.isUniversal R G G' g₁).exists.choose_spec.1
        (W.isUniversal R G G' g₁).exists.choose_spec.2.1 =
      W.coactionBaseChange ρ (W.classify g₂) (W.isUniversal R G G' g₂).exists.choose_spec.1
        (W.isUniversal R G G' g₂).exists.choose_spec.2.1 := by
  subst h
  rfl

end Helpers

section MU

/-- Characterisation (Rezk Remark 6.6, Quillen's universal property): the universal law is
classified by the identity of `MU_*`. -/
theorem classify_self (U : UniversalFGL.{u}) : U.classify U.F = RingHom.id U.L :=
  (U.isUniversal U.L U.F).unique (baseChange_classify U U.F) (fgl_ext (by
    ext1
    show MvPowerSeries.map (RingHom.id U.L) U.F.toFormalGroup.toPowerSeries = _
    rw [MvPowerSeries.map_id]
    rfl))

/-- Agreement: the classifying map of `G` carries each coefficient `a_{ij}` of the universal law
to the coefficient `a_{ij}` of `G`. -/
theorem classify_coeff (U : UniversalFGL.{u}) {R : Type u} [CommRing R] (G : FGL R)
    (e : Fin 2 →₀ ℕ) : U.classify G (MvPowerSeries.coeff e U.F.toFormalGroup.toPowerSeries) =
      MvPowerSeries.coeff e G.toFormalGroup.toPowerSeries := by
  have h := congrArg (fun F : FGL R ↦ MvPowerSeries.coeff e F.toFormalGroup.toPowerSeries)
    (baseChange_classify U G)
  change MvPowerSeries.coeff e
    (MvPowerSeries.map (U.classify G) U.F.toFormalGroup.toPowerSeries) = _ at h
  rwa [MvPowerSeries.coeff_map] at h

/-- Test (Rezk Remark 6.6): under the `MU_*`-module structure on `ℤ` given by the
multiplicative law `x + y + xy`, the coefficient `a₁₁` of the universal law acts on `1` by `1`
(the coefficient of `xy`), not by `0` as for the additive law. -/
theorem a11_smul_one_gm (U : UniversalFGL.{0}) :
    letI := U.module (⟨𝔾ₘ⟩ : FGL ℤ)
    MvPowerSeries.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
      U.F.toFormalGroup.toPowerSeries • (1 : ℤ) = 1 := by
  change U.classify ⟨𝔾ₘ⟩ _ * (1 : ℤ) = 1
  have h0 : (Finsupp.single 0 1 + Finsupp.single 1 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 :=
    fun h ↦ by simpa using DFunLike.congr_fun h 1
  have h1 : (Finsupp.single 0 1 + Finsupp.single 1 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 :=
    fun h ↦ by simpa using DFunLike.congr_fun h 0
  rw [mul_one, classify_coeff]
  change MvPowerSeries.coeff _ (MvPowerSeries.X 0 + MvPowerSeries.X 1 +
    MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℤ) = 1
  simp only [map_add, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial,
    MvPowerSeries.coeff_monomial, h0, h1, if_false, if_true, one_mul]
  norm_num

end MU

section UniversalIso

/-- Characterisation (Rezk Theorem 6.2, uniqueness): the universal isomorphism
`η_L^* F → η_R^* F` is classified by the identity of `MU_*MU`. -/
theorem classify_universalIso {U : UniversalFGL.{u}} (W : U.UniversalIso) :
    W.classify W.iso = RingHom.id W.W := by
  refine (W.isUniversal W.W _ _ W.iso).unique
    (W.isUniversal W.W _ _ W.iso).exists.choose_spec ⟨?_, ?_, ?_⟩
  · rw [classify_baseChange, classify_self, RingHom.id_comp, RingHom.comp_id]
  · rw [classify_baseChange, classify_self, RingHom.id_comp, RingHom.comp_id]
  · rw [PowerSeries.map_id]
    rfl

/-- Characterisation (Rezk Theorem 6.2): the map classifying the identity of `G` equalises the
two units, both composites being the classifying map of `G`. -/
theorem classify_id_comp_ηL {U : UniversalFGL.{u}} (W : U.UniversalIso) {R : Type u}
    [CommRing R] (G : FGL R) :
    (W.classify (𝟙 G)).comp W.ηL = (W.classify (𝟙 G)).comp W.ηR :=
  (W.isUniversal R G G (𝟙 G)).exists.choose_spec.1.trans
    (W.isUniversal R G G (𝟙 G)).exists.choose_spec.2.1.symm

/-- Characterisation (Rezk Theorem 6.2): the map classifying `g` carries the power series of the
universal isomorphism to that of `g`. -/
theorem map_classify_iso {U : UniversalFGL.{u}} (W : U.UniversalIso) {R : Type u} [CommRing R]
    {G G' : FGL R} (g : G ⟶ G') :
    PowerSeries.map (W.classify g) (FormalGroup.Iso.hom W.iso) = FormalGroup.Iso.hom g :=
  (W.isUniversal R G G' g).exists.choose_spec.2.2

set_option backward.isDefEq.respectTransparency false in
open ChangeOfRings in
/-- Characterisation (counit law of the comodule `MU_*(X)`): if `ρ(m) = w ⊗ m'`, then
`ε(w) ⊗ m' = 1 ⊗ m` in `MU_* ⊗_{MU_*} MU_*(X)`, where `ε : MU_*MU → MU_*` classifies the
identity of the universal law. -/
theorem coaction_counit_tmul {U : UniversalFGL.{u}} {ι : Type*} {c : ComplexShape ι}
    {W : U.UniversalIso} {H : TopPair.HomologyPretheory.{u} (ModuleCat.{u} U.L) c}
    (ρ : UniversalFGL.Coaction W H) (i : ι) (X : TopPair.{u}) (m : (H.Hₚ i).obj X) (w : W.W)
    (m' : (H.Hₚ i).obj X) (hm : (ρ.coact i).app X m = w ⊗ₜ[U.L, W.ηR] m') :
    W.classify (𝟙 U.F) w ⊗ₜ[U.L, U.classify U.F] m' =
      (1 : U.L) ⊗ₜ[U.L, U.classify U.F] m := by
  have h := ConcreteCategory.congr_hom (ρ.counit i X) ((1 : U.L) ⊗ₜ[U.L, U.classify U.F] m)
  rw [coactionBaseChange_tmul W _ _ _ _ m w m' hm, one_mul] at h
  exact h

end UniversalIso

section Landweber

/-- Test (Landweber's condition over a `ℚ`-algebra): the additive law over `ℚ` is Landweber
exact (`v₀ = p` is a unit, after which the quotients vanish). -/
theorem ga_rat_isLandweberExact : (⟨𝔾ₐ⟩ : FGL ℚ).IsLandweberExact := by
  intro p hp k
  change IsSMulRegular (ℚ ⧸ Ideal.span ((fun i ↦ PowerSeries.coeff (p ^ i)
    ((𝔾ₐ : FormalGroup ℚ).nSeries p)) '' Set.Iio k))
    (PowerSeries.coeff (p ^ k) ((𝔾ₐ : FormalGroup ℚ).nSeries p))
  have hu : IsUnit (PowerSeries.coeff (p ^ 0) ((𝔾ₐ : FormalGroup ℚ).nSeries p)) := by
    rw [coeff_one_nSeries_ga, isUnit_iff_ne_zero]
    exact_mod_cast hp.ne_zero
  rcases k with _ | k
  · exact hu.isSMulRegular _
  · have htop : Ideal.span ((fun i ↦ PowerSeries.coeff (p ^ i)
        ((𝔾ₐ : FormalGroup ℚ).nSeries p)) '' Set.Iio (k + 1)) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _
        (Ideal.subset_span ⟨0, Set.mem_Iio.mpr (Nat.succ_pos k), rfl⟩) hu
    have := Ideal.Quotient.subsingleton_iff.mpr htop
    intro a b _
    exact Subsingleton.elim a b

/-- Non-instance: the additive law over `ℤ` is not Landweber exact: at `p = 2`, `v₁ = 0` acts
on `ℤ/2 ≠ 0` (ordinary homology is not a Landweber exact theory). -/
theorem ga_int_not_isLandweberExact : ¬ (⟨𝔾ₐ⟩ : FGL ℤ).IsLandweberExact := by
  intro h
  have h2 := h 2 Nat.prime_two 1
  change IsSMulRegular (ℤ ⧸ Ideal.span ((fun i ↦ PowerSeries.coeff (2 ^ i)
    ((𝔾ₐ : FormalGroup ℤ).nSeries 2)) '' Set.Iio 1))
    (PowerSeries.coeff (2 ^ 1) ((𝔾ₐ : FormalGroup ℤ).nSeries 2)) at h2
  have hv1 : PowerSeries.coeff (2 ^ 1) ((𝔾ₐ : FormalGroup ℤ).nSeries 2) = 0 := by
    rw [nSeries_ga, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    simp
  have hle : Ideal.span ((fun i ↦ PowerSeries.coeff (2 ^ i)
      ((𝔾ₐ : FormalGroup ℤ).nSeries 2)) '' Set.Iio 1) ≤ Ideal.span {(2 : ℤ)} := by
    rw [Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    beta_reduce
    rw [coeff_one_nSeries_ga]
    exact Ideal.subset_span (Set.mem_singleton_iff.mpr (by norm_num))
  have hne := ne_top_of_le_ne_top (by
    rw [Ne, Ideal.span_singleton_eq_top, Int.isUnit_iff]
    omega) hle
  have := Ideal.Quotient.nontrivial_iff.mpr hne
  rw [hv1] at h2
  exact IsSMulRegular.not_zero h2

/-- Agreement (Rezk Remark 6.6, `MU_* ⊗_{MU_*} MU_*(-) = MU_*(-)`): the Landweber theory of the
universal law is `H` itself. -/
theorem landweberTheory_universal (U : UniversalFGL.{u}) {ι : Type*} {c : ComplexShape ι}
    (H : TopPair.HomologyPretheory.{u} (ModuleCat.{u} U.L) c) :
    Nonempty (U.landweberTheory H U.F ≅ H) := by
  have key (f : U.L →+* U.L) (hf : f = RingHom.id U.L) :
      Nonempty (H.postcomp (ModuleCat.extendScalars f) ≅ H) := by
    subst hf
    exact ⟨postcompIso H (ModuleCat.extendScalarsId U.L) ≪≫ postcompId H⟩
  exact key _ (classify_self U)

/-- Characterisation (naturality in the ring): the Landweber theory of `φ_* G` is the base
change along `φ` of the Landweber theory of `G`. -/
theorem landweberTheory_baseChange (U : UniversalFGL.{u}) {ι : Type*} {c : ComplexShape ι}
    (H : TopPair.HomologyPretheory.{u} (ModuleCat.{u} U.L) c) {R S : Type u} [CommRing R]
    [CommRing S] (G : FGL R) (φ : R →+* S) :
    Nonempty (U.landweberTheory H ((FGL.baseChange φ).obj G) ≅
      (U.landweberTheory H G).postcomp (ModuleCat.extendScalars φ)) := by
  have key (f : U.L →+* S) (hf : f = φ.comp (U.classify G)) :
      Nonempty (H.postcomp (ModuleCat.extendScalars f) ≅
        (H.postcomp (ModuleCat.extendScalars (U.classify G))).postcomp
          (ModuleCat.extendScalars φ)) := by
    subst hf
    exact ⟨postcompIso H (ModuleCat.extendScalarsComp _ _) ≪≫ (postcompComp H _ _).symm⟩
  exact key _ (classify_baseChange U G φ)

open ChangeOfRings in
/-- Characterisation (Rezk Remark 6.6, item 2): on `r ⊗ m` with `ρ(m) = w ⊗ m'`, the
equivalence of `g` is `r φ_g(w) ⊗ m'`, where `φ_g : MU_*MU → R` classifies `g`. -/
theorem equiv_tmul {U : UniversalFGL.{u}} {ι : Type*} {c : ComplexShape ι} {W : U.UniversalIso}
    {H : TopPair.HomologyPretheory.{u} (ModuleCat.{u} U.L) c} {ρ : UniversalFGL.Coaction W H}
    {R : Type u} [CommRing R] (E : UniversalFGL.LandweberEquivalence ρ R) {F G : FGL R}
    (hF : F.IsLandweberExact) (hG : G.IsLandweberExact) (g : F ⟶ G) (i : ι) (X : TopPair.{u})
    (m : (H.Hₚ i).obj X) (w : W.W) (m' : (H.Hₚ i).obj X)
    (hm : (ρ.coact i).app X m = w ⊗ₜ[U.L, W.ηR] m') (r : R) :
    ((E.equiv hF hG g).hom.homₚ i).app X (r ⊗ₜ[U.L, U.classify F] m) =
      (r * W.classify g w) ⊗ₜ[U.L, U.classify G] m' := by
  rw [E.equiv_eq]
  exact coactionBaseChange_tmul W _ _ _ _ m w m' hm r

/-- Characterisation (Rezk Remark 6.6, functoriality; derived from `equiv_eq` and the
coassociativity of the coaction): the identity of `F` induces the identity. -/
theorem equiv_id {U : UniversalFGL.{u}} {ι : Type*} {c : ComplexShape ι} {W : U.UniversalIso}
    {H : TopPair.HomologyPretheory.{u} (ModuleCat.{u} U.L) c} {ρ : UniversalFGL.Coaction W H}
    {R : Type u} [CommRing R] (E : UniversalFGL.LandweberEquivalence ρ R) {F : FGL R}
    (hF : F.IsLandweberExact) :
    E.equiv hF hF (𝟙 F) = CategoryTheory.Iso.refl _ := by
  ext1
  refine hom_ext_homₚ fun i ↦ ?_
  refine NatTrans.ext (funext fun X ↦ ?_)
  have hidem : ((E.equiv hF hF (𝟙 F)).hom.homₚ i).app X ≫
      ((E.equiv hF hF (𝟙 F)).hom.homₚ i).app X =
        ((E.equiv hF hF (𝟙 F)).hom.homₚ i).app X := by
    rw [E.equiv_eq]
    exact (ρ.coassoc i X (𝟙 F) (𝟙 F)).symm.trans
      (coactionBaseChange_classify_congr W _ (Category.id_comp _))
  exact (cancel_epi _).mp (hidem.trans (Category.comp_id _).symm)

/-- Characterisation (Rezk Remark 6.6, functoriality; derived from `equiv_eq` and the
coassociativity of the coaction): a composite of isomorphisms induces the composite
equivalence. -/
theorem equiv_comp {U : UniversalFGL.{u}} {ι : Type*} {c : ComplexShape ι} {W : U.UniversalIso}
    {H : TopPair.HomologyPretheory.{u} (ModuleCat.{u} U.L) c} {ρ : UniversalFGL.Coaction W H}
    {R : Type u} [CommRing R] (E : UniversalFGL.LandweberEquivalence ρ R) {F G K : FGL R}
    (hF : F.IsLandweberExact) (hG : G.IsLandweberExact) (hK : K.IsLandweberExact) (g : F ⟶ G)
    (g' : G ⟶ K) :
    E.equiv hF hK (g ≫ g') = E.equiv hF hG g ≪≫ E.equiv hG hK g' := by
  ext1
  refine hom_ext_homₚ fun i ↦ ?_
  refine NatTrans.ext (funext fun X ↦ ?_)
  change _ = ((E.equiv hF hG g).hom.homₚ i).app X ≫ ((E.equiv hG hK g').hom.homₚ i).app X
  rw [E.equiv_eq, E.equiv_eq, E.equiv_eq]
  exact ρ.coassoc i X g g'

/-- Characterisation (Rezk Remark 6.6): the equivalence induced by `g⁻¹` is the inverse of the
equivalence induced by `g`. -/
theorem equiv_inv {U : UniversalFGL.{u}} {ι : Type*} {c : ComplexShape ι} {W : U.UniversalIso}
    {H : TopPair.HomologyPretheory.{u} (ModuleCat.{u} U.L) c} {ρ : UniversalFGL.Coaction W H}
    {R : Type u} [CommRing R] (E : UniversalFGL.LandweberEquivalence ρ R) {F G : FGL R}
    (hF : F.IsLandweberExact) (hG : G.IsLandweberExact) (g : F ⟶ G) :
    E.equiv hG hF (Groupoid.inv g) = (E.equiv hF hG g).symm := by
  have key : ∀ f : F ⟶ F, f = 𝟙 F → E.equiv hF hF f = CategoryTheory.Iso.refl _ := by
    rintro f rfl
    exact equiv_id E hF
  have hc := (equiv_comp E hF hG hF g (Groupoid.inv g)).symm.trans
    (key _ (Groupoid.comp_inv g))
  ext
  exact (CategoryTheory.Iso.inv_ext (congrArg CategoryTheory.Iso.hom hc)).symm

end Landweber

section StrictAut

/-- Non-instance (Rezk §4.4, `S_n ⊊ Aut`): the automorphism `[-1](x) = -x` of `𝔾ₐ` over
`ℤ` is not strict (`f'(0) = -1`). -/
theorem neg_not_mem_strictAut : ∃ γ : Aut (⟨𝔾ₐ⟩ : FGL ℤ),
    FormalGroup.Iso.hom γ.hom = -PowerSeries.X ∧ γ ∉ FGL.strictAut _ := by
  have sneg {σ : Type} (a : MvPowerSeries σ ℤ) (ha : PowerSeries.HasSubst a)
      (f : PowerSeries ℤ) : (-f).subst a = -(f.subst a) := by
    rw [← PowerSeries.coe_substAlgHom ha, map_neg]
  have hs : PowerSeries.HasSubst (-PowerSeries.X : PowerSeries ℤ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hn : (-PowerSeries.X : PowerSeries ℤ).subst (-PowerSeries.X : PowerSeries ℤ) =
      PowerSeries.X := by
    rw [sneg _ hs, PowerSeries.subst_X hs, neg_neg]
  have hm : (-PowerSeries.X : PowerSeries ℤ).subst (𝔾ₐ (R := ℤ)).toPowerSeries =
      (𝔾ₐ (R := ℤ)).toPowerSeries.subst fun i ↦
        (-PowerSeries.X : PowerSeries ℤ).subst
          (MvPowerSeries.X i : MvPowerSeries (Fin 2) ℤ) := by
    have hX (i : Fin 2) : PowerSeries.HasSubst (MvPowerSeries.X i : MvPowerSeries (Fin 2) ℤ) :=
      PowerSeries.HasSubst.X i
    have hv : MvPowerSeries.HasSubst fun i : Fin 2 ↦
        (-PowerSeries.X : PowerSeries ℤ).subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) ℤ) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦
        PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X i) _ (by simp)
    have hG := PowerSeries.HasSubst.of_constantCoeff_zero (𝔾ₐ (R := ℤ)).zero_constantCoeff
    simp only [𝔾ₐ_toPowerSeries] at hG ⊢
    rw [sneg _ hG, PowerSeries.subst_X hG, MvPowerSeries.subst_add hv,
      MvPowerSeries.subst_X hv, MvPowerSeries.subst_X hv, sneg _ (hX 0), sneg _ (hX 1),
      PowerSeries.subst_X (hX 0), PowerSeries.subst_X (hX 1), neg_add]
  refine ⟨(Groupoid.isoEquivHom _ _).symm
    (Iso.mk (-PowerSeries.X) (-PowerSeries.X) (by simp) (by simp) hn hn hm hm), rfl, ?_⟩
  intro h
  change PowerSeries.coeff 1 (-PowerSeries.X : PowerSeries ℤ) = 1 at h
  simp at h

/-- Test (Rezk §4.4, strict automorphisms are not only the identity): over `𝔽₂` the additive
polynomial `f(x) = x + x²` is a strict automorphism of `𝔾ₐ` other than the identity. -/
theorem frobenius_add_mem_strictAut : ∃ γ : Aut (⟨𝔾ₐ⟩ : FGL (ZMod 2)),
    FormalGroup.Iso.hom γ.hom = PowerSeries.X + PowerSeries.X ^ 2 ∧ γ ∈ FGL.strictAut _ ∧
      γ ≠ 1 := by
  set f : PowerSeries (ZMod 2) := PowerSeries.X + PowerSeries.X ^ 2 with hfdef
  have hf0 : f.constantCoeff = 0 := by simp [hfdef]
  have hf1 : PowerSeries.coeff 1 f = 1 := by simp [hfdef, PowerSeries.coeff_X_pow]
  have hu : IsUnit (PowerSeries.coeff 1 f) := by rw [hf1]; exact isUnit_one
  set g := f.substInvOfIsUnit hu with hgdef
  have hg0 : g.constantCoeff = 0 := PowerSeries.constantCoeff_substInvOfIsUnit f hu
  have hfs : PowerSeries.HasSubst f := PowerSeries.HasSubst.of_constantCoeff_zero' hf0
  have hgs : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg0
  have two : (2 : MvPowerSeries (Fin 2) (ZMod 2)) = 0 := by
    rw [← map_ofNat (MvPowerSeries.C (σ := Fin 2) (R := ZMod 2)) 2,
      show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, map_zero]
  have fa (a : MvPowerSeries (Fin 2) (ZMod 2)) (ha : PowerSeries.HasSubst a) :
      f.subst a = a + a ^ 2 := by
    rw [hfdef, ← PowerSeries.coe_substAlgHom ha, map_add, map_pow, PowerSeries.coe_substAlgHom,
      PowerSeries.subst_X ha]
  have fadd (a b : MvPowerSeries (Fin 2) (ZMod 2)) (ha : PowerSeries.HasSubst a)
      (hb : PowerSeries.HasSubst b) (hab : PowerSeries.HasSubst (a + b)) :
      f.subst (a + b) = f.subst a + f.subst b := by
    rw [fa _ hab, fa _ ha, fa _ hb]
    linear_combination (a * b) * two
  have hX (i : Fin 2) : PowerSeries.HasSubst (MvPowerSeries.X i : MvPowerSeries (Fin 2) (ZMod 2)) :=
    PowerSeries.HasSubst.X i
  have hS : PowerSeries.HasSubst (MvPowerSeries.X 0 + MvPowerSeries.X 1 :
      MvPowerSeries (Fin 2) (ZMod 2)) := PowerSeries.HasSubst.of_constantCoeff_zero (by simp)
  have hsub (q : PowerSeries (ZMod 2)) (hq : q.constantCoeff = 0) : MvPowerSeries.HasSubst
      fun i : Fin 2 ↦ q.subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) (ZMod 2)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦
      PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X i) _ hq
  have hga (i : Fin 2) : PowerSeries.HasSubst
      (g.subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) (ZMod 2))) :=
    PowerSeries.HasSubst.of_constantCoeff_zero
      (PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X i) _ hg0)
  have fg (a : MvPowerSeries (Fin 2) (ZMod 2)) (ha : PowerSeries.HasSubst a) :
      f.subst (g.subst a) = a := by
    rw [← PowerSeries.subst_comp_subst_apply hgs ha,
      PowerSeries.subst_substInvOfIsUnit_right f hf0 hu, PowerSeries.subst_X ha]
  have ginj (a b : MvPowerSeries (Fin 2) (ZMod 2)) (ha : PowerSeries.HasSubst a)
      (hb : PowerSeries.HasSubst b) (h : f.subst a = f.subst b) : a = b := by
    have key (c : MvPowerSeries (Fin 2) (ZMod 2)) (hc : PowerSeries.HasSubst c) :
        g.subst (f.subst c) = c := by
      rw [← PowerSeries.subst_comp_subst_apply hfs hc,
        PowerSeries.subst_substInvOfIsUnit_left f hf0 hu, PowerSeries.subst_X hc]
    rw [← key a ha, ← key b hb, h]
  have hm : f.subst (𝔾ₐ (R := ZMod 2)).toPowerSeries =
      (𝔾ₐ (R := ZMod 2)).toPowerSeries.subst fun i ↦
        f.subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) (ZMod 2)) := by
    simp only [𝔾ₐ_toPowerSeries]
    rw [MvPowerSeries.subst_add (hsub f hf0), MvPowerSeries.subst_X (hsub f hf0),
      MvPowerSeries.subst_X (hsub f hf0)]
    exact fadd _ _ (hX 0) (hX 1) hS
  have hmi : g.subst (𝔾ₐ (R := ZMod 2)).toPowerSeries =
      (𝔾ₐ (R := ZMod 2)).toPowerSeries.subst fun i ↦
        g.subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) (ZMod 2)) := by
    simp only [𝔾ₐ_toPowerSeries]
    rw [MvPowerSeries.subst_add (hsub g hg0), MvPowerSeries.subst_X (hsub g hg0),
      MvPowerSeries.subst_X (hsub g hg0)]
    have hsum : PowerSeries.HasSubst (g.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod 2))
        + g.subst (MvPowerSeries.X 1)) := PowerSeries.HasSubst.of_constantCoeff_zero (by
      rw [map_add, PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X 0) _ hg0,
        PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X 1) _ hg0,
        _root_.add_zero])
    refine ginj _ _ (PowerSeries.HasSubst.of_constantCoeff_zero
      (PowerSeries.constantCoeff_subst_eq_zero (by simp) _ hg0)) hsum ?_
    rw [fg _ hS, fadd _ _ (hga 0) (hga 1) hsum, fg _ (hX 0), fg _ (hX 1)]
  refine ⟨(Groupoid.isoEquivHom _ _).symm (Iso.mk f g hf0 hg0
    (PowerSeries.subst_substInvOfIsUnit_left f hf0 hu)
    (PowerSeries.subst_substInvOfIsUnit_right f hf0 hu) hm hmi), rfl, hf1, ?_⟩
  intro h
  have h2 := congrArg (fun γ : Aut (⟨𝔾ₐ⟩ : FGL (ZMod 2)) ↦
    PowerSeries.coeff 2 (FormalGroup.Iso.hom γ.hom)) h
  change PowerSeries.coeff 2 f = PowerSeries.coeff 2 (PowerSeries.X : PowerSeries (ZMod 2)) at h2
  simp [hfdef, PowerSeries.coeff_X, PowerSeries.coeff_X_pow] at h2

end StrictAut

section ETheory

/-- Test (Rezk Example 6.8, `E(𝔽_p, 𝔾ₘ)` is periodic `K`-theory): if the universal
deformation has underlying law `𝔾ₘ`, then `F̄(x, y) = u⁻¹ F(u x, u y) = x + y + u x y` over
`E[u^±]`. -/
theorem periodicLaw_gm {k : Type u} [Field k] {Γ : FGL k} (D : UniversalDeformation.{u, u} Γ)
    (hD : D.toDef.G = ⟨𝔾ₘ⟩) : D.periodicLaw.toFormalGroup.toPowerSeries =
      MvPowerSeries.X 0 + MvPowerSeries.X 1 +
        (LaurentPolynomial.T 1 : LaurentPolynomial D.E) •
          (MvPowerSeries.X 0 * MvPowerSeries.X 1) := by
  set u : LaurentPolynomial D.E := LaurentPolynomial.T 1
  set w : LaurentPolynomial D.E := LaurentPolynomial.T (-1)
  have hwu : w * u = 1 := by
    rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
  have hbc : (FGL.baseChange LaurentPolynomial.C).obj D.toDef.G = ⟨𝔾ₘ⟩ := by
    rw [hD]
    refine fgl_ext (FormalGroup.ext ?_)
    show MvPowerSeries.map LaurentPolynomial.C (𝔾ₘ (R := D.E)).toPowerSeries = _
    simp only [𝔾ₘ_toPowerSeries, map_add, map_mul, MvPowerSeries.map_X]
  have hsX : PowerSeries.HasSubst (u • PowerSeries.X : PowerSeries (LaurentPolynomial D.E)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hwX : PowerSeries.C w * PowerSeries.X = w • PowerSeries.X :=
    (PowerSeries.smul_eq_C_mul _ _).symm
  have hwXs : PowerSeries.HasSubst (PowerSeries.C w * PowerSeries.X) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hinv (hu : IsUnit (PowerSeries.coeff 1 (PowerSeries.C w * PowerSeries.X))) :
      PowerSeries.substInvOfIsUnit (PowerSeries.C w * PowerSeries.X) hu = u • PowerSeries.X := by
    have hfh : (PowerSeries.C w * PowerSeries.X).subst (u • PowerSeries.X) =
        (PowerSeries.X : PowerSeries (LaurentPolynomial D.E)) := by
      rw [hwX, PowerSeries.subst_smul hsX, PowerSeries.subst_X hsX, smul_smul, hwu, one_smul]
    calc _ = (PowerSeries.substInvOfIsUnit (PowerSeries.C w * PowerSeries.X) hu).subst
            ((PowerSeries.C w * PowerSeries.X).subst (u • PowerSeries.X)) := by
          rw [hfh, PowerSeries.X_subst]
      _ = _ := by
          rw [← PowerSeries.subst_comp_subst_apply hwXs hsX,
            PowerSeries.subst_substInvOfIsUnit_left _ (by simp) hu, PowerSeries.subst_X hsX]
  unfold UniversalDeformation.periodicLaw
  rw [hbc]
  show PowerSeries.subst (MvPowerSeries.subst (fun i ↦ PowerSeries.subst
    (MvPowerSeries.X i : MvPowerSeries (Fin 2) (LaurentPolynomial D.E))
      (PowerSeries.substInvOfIsUnit (PowerSeries.C w * PowerSeries.X) _))
        (𝔾ₘ : FormalGroup (LaurentPolynomial D.E)).toPowerSeries)
          (PowerSeries.C w * PowerSeries.X) = _
  rw [hinv]
  have hXi (i : Fin 2) : PowerSeries.subst
      (MvPowerSeries.X i : MvPowerSeries (Fin 2) (LaurentPolynomial D.E))
        (u • (PowerSeries.X : PowerSeries (LaurentPolynomial D.E))) =
          u • (MvPowerSeries.X i : MvPowerSeries (Fin 2) (LaurentPolynomial D.E)) := by
    rw [PowerSeries.subst_smul (PowerSeries.HasSubst.X i), PowerSeries.subst_X
      (PowerSeries.HasSubst.X i)]
  simp_rw [hXi]
  have hv : MvPowerSeries.HasSubst fun i : Fin 2 ↦
      (u • MvPowerSeries.X i : MvPowerSeries (Fin 2) (LaurentPolynomial D.E)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by simp
  rw [𝔾ₘ_toPowerSeries, MvPowerSeries.subst_add hv, MvPowerSeries.subst_add hv,
    MvPowerSeries.subst_mul hv, MvPowerSeries.subst_X hv, MvPowerSeries.subst_X hv]
  have hP : PowerSeries.HasSubst (u • MvPowerSeries.X 0 + u • MvPowerSeries.X 1 +
      u • MvPowerSeries.X 0 * u • MvPowerSeries.X 1 :
        MvPowerSeries (Fin 2) (LaurentPolynomial D.E)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp)
  rw [hwX, PowerSeries.subst_smul hP, PowerSeries.subst_X hP]
  simp only [MvPowerSeries.smul_eq_C_mul]
  have hC : MvPowerSeries.C (σ := Fin 2) w * MvPowerSeries.C u = 1 := by
    rw [← map_mul, hwu, map_one]
  linear_combination (MvPowerSeries.X 0 + MvPowerSeries.X 1 +
    MvPowerSeries.C (σ := Fin 2) u * MvPowerSeries.X 0 * MvPowerSeries.X 1) * hC

/-- Characterisation (Rezk §6.2, `F̄ = Σ a_{ij} u^{i+j-1} x^i y^j`): each coefficient of the
periodic law is `u^{i+j-1}` times the corresponding coefficient of the deformation's law, so `F̄`
is of degree `-2` when `u` has degree `2`. -/
theorem periodicLaw_coeff {k : Type u} [Field k] {Γ : FGL k} (D : UniversalDeformation.{u, u} Γ)
    (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e D.periodicLaw.toFormalGroup.toPowerSeries =
      LaurentPolynomial.T (((e 0 + e 1 : ℕ) : ℤ) - 1) *
        LaurentPolynomial.C (MvPowerSeries.coeff e D.toDef.G.toFormalGroup.toPowerSeries) := by
  set u : LaurentPolynomial D.E := LaurentPolynomial.T 1
  set w : LaurentPolynomial D.E := LaurentPolynomial.T (-1)
  set Gb := ((FGL.baseChange LaurentPolynomial.C).obj D.toDef.G).toFormalGroup.toPowerSeries
  have hwu : w * u = 1 := by
    rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
  have hsX : PowerSeries.HasSubst (u • PowerSeries.X : PowerSeries (LaurentPolynomial D.E)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hwX : PowerSeries.C w * PowerSeries.X = w • PowerSeries.X :=
    (PowerSeries.smul_eq_C_mul _ _).symm
  have hwXs : PowerSeries.HasSubst (PowerSeries.C w * PowerSeries.X) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hinv (hu : IsUnit (PowerSeries.coeff 1 (PowerSeries.C w * PowerSeries.X))) :
      PowerSeries.substInvOfIsUnit (PowerSeries.C w * PowerSeries.X) hu = u • PowerSeries.X := by
    have hfh : (PowerSeries.C w * PowerSeries.X).subst (u • PowerSeries.X) =
        (PowerSeries.X : PowerSeries (LaurentPolynomial D.E)) := by
      rw [hwX, PowerSeries.subst_smul hsX, PowerSeries.subst_X hsX, smul_smul, hwu, one_smul]
    calc _ = (PowerSeries.substInvOfIsUnit (PowerSeries.C w * PowerSeries.X) hu).subst
            ((PowerSeries.C w * PowerSeries.X).subst (u • PowerSeries.X)) := by
          rw [hfh, PowerSeries.X_subst]
      _ = _ := by
          rw [← PowerSeries.subst_comp_subst_apply hwXs hsX,
            PowerSeries.subst_substInvOfIsUnit_left _ (by simp) hu, PowerSeries.subst_X hsX]
  have hXi (i : Fin 2) : PowerSeries.subst
      (MvPowerSeries.X i : MvPowerSeries (Fin 2) (LaurentPolynomial D.E))
        (u • (PowerSeries.X : PowerSeries (LaurentPolynomial D.E))) =
          u • (MvPowerSeries.X i : MvPowerSeries (Fin 2) (LaurentPolynomial D.E)) := by
    rw [PowerSeries.subst_smul (PowerSeries.HasSubst.X i), PowerSeries.subst_X
      (PowerSeries.HasSubst.X i)]
  unfold UniversalDeformation.periodicLaw
  show MvPowerSeries.coeff e (PowerSeries.subst (MvPowerSeries.subst (fun i ↦ PowerSeries.subst
    (MvPowerSeries.X i : MvPowerSeries (Fin 2) (LaurentPolynomial D.E))
      (PowerSeries.substInvOfIsUnit (PowerSeries.C w * PowerSeries.X) _)) Gb)
        (PowerSeries.C w * PowerSeries.X)) = _
  rw [hinv]
  simp_rw [hXi]
  rw [show (fun i : Fin 2 ↦ u • (MvPowerSeries.X i : MvPowerSeries (Fin 2) _)) =
    (fun _ : Fin 2 ↦ u) • (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) _) from
      funext fun _ ↦ rfl, ← MvPowerSeries.rescale_eq_subst]
  have hP : PowerSeries.HasSubst (MvPowerSeries.rescale (fun _ : Fin 2 ↦ u) Gb) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_rescale,
        MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
        ((FGL.baseChange LaurentPolynomial.C).obj D.toDef.G).toFormalGroup.zero_constantCoeff,
        mul_zero])
  rw [hwX, PowerSeries.subst_smul hP, PowerSeries.subst_X hP, MvPowerSeries.coeff_smul,
    MvPowerSeries.coeff_rescale]
  change w • ((e.prod fun _ m ↦ u ^ m) * MvPowerSeries.coeff e
    (MvPowerSeries.map LaurentPolynomial.C D.toDef.G.toFormalGroup.toPowerSeries)) = _
  rw [MvPowerSeries.coeff_map, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
    ← pow_add, LaurentPolynomial.T_pow, smul_eq_mul, ← mul_assoc, ← LaurentPolynomial.T_add]
  congr 2
  push_cast
  ring

variable {p n : ℕ} [Fact p.Prime]

/-- Test (Rezk Example 6.8, coefficient part; `E(k, Γ)_0 = E(k, Γ)`, which is `ℤ_p` at
`(𝔽_p, 𝔾ₘ)`): if `H_0(pt) ≅ MU_*`, the degree-`0` group of `E(k, Γ)` at the point is
`E(k, Γ)`. -/
theorem oracle_coeff {U : UniversalFGL.{u}} {W : U.UniversalIso}
    {H : TopPair.HomologyPretheory.{u} (ModuleCat.{u} U.L) (ComplexShape.down ℤ)}
    {ρ : UniversalFGL.Coaction W H} {D : ∀ X : FG.{u} p n, UniversalDeformation.{u, u} X.Γ}
    {L : LubinTateFunctor D} {hD : ∀ X : FG.{u} p n, (D X).toDef.G.IsLandweberExact}
    {LE : ∀ X : FG.{u} p n, UniversalFGL.LandweberEquivalence ρ (D X).E}
    (E : MoravaETheory U ρ L hD LE) (X : FG.{u} p n)
    (hH : Nonempty ((H.H 0).obj (TopCat.of PUnit) ≅ ModuleCat.of U.L U.L)) :
    Nonempty (((E.toFunctor.obj (Opposite.op X)).H 0).obj (TopCat.of PUnit) ≅
      AddCommGrpCat.of (D X).E) := by
  obtain ⟨e⟩ := hH
  have i1 := (asIso ((E.objIso X).hom.hom 0)).app (TopCat.of PUnit)
  refine ⟨i1 ≪≫ (forget₂ (ModuleCat (D X).E) AddCommGrpCat).mapIso
    ((ModuleCat.extendScalars (U.classify (D X).toDef.G)).mapIso e) ≪≫ ?_⟩
  letI : Module U.L (D X).E := (U.classify (D X).toDef.G).toModule
  exact (TensorProduct.rid U.L (D X).E).toAddEquiv.toAddCommGrpIso

/-- Test (Rezk §6.7, `E(k, Γ)_* = E(k, Γ)[u^±]` is even): if `H_1(pt) = 0`, the degree-`1`
group of `E(k, Γ)` at the point is zero. -/
theorem oracle_coeff_one {U : UniversalFGL.{u}} {W : U.UniversalIso}
    {H : TopPair.HomologyPretheory.{u} (ModuleCat.{u} U.L) (ComplexShape.down ℤ)}
    {ρ : UniversalFGL.Coaction W H} {D : ∀ X : FG.{u} p n, UniversalDeformation.{u, u} X.Γ}
    {L : LubinTateFunctor D} {hD : ∀ X : FG.{u} p n, (D X).toDef.G.IsLandweberExact}
    {LE : ∀ X : FG.{u} p n, UniversalFGL.LandweberEquivalence ρ (D X).E}
    (E : MoravaETheory U ρ L hD LE) (X : FG.{u} p n)
    (hH : Limits.IsZero ((H.H 1).obj (TopCat.of PUnit))) :
    Limits.IsZero (((E.toFunctor.obj (Opposite.op X)).H 1).obj (TopCat.of PUnit)) :=
  Limits.IsZero.of_iso ((forget₂ (ModuleCat (D X).E) AddCommGrpCat).map_isZero
      ((ModuleCat.extendScalars (U.classify (D X).toDef.G)).map_isZero hH))
    ((asIso ((E.objIso X).hom.hom 1)).app (TopCat.of PUnit))

open ChangeOfRings in
/-- Characterisation (Rezk §6.7, `E(α)` on coefficients is the Lubin–Tate map): on `r ⊗ m`
with `m` primitive (`ρ(m) = 1 ⊗ m`), `E(α)` is `ψ(r) ⊗ m` for `ψ = L.map α`. -/
theorem map_eq_primitive {U : UniversalFGL.{u}} {W : U.UniversalIso}
    {H : TopPair.HomologyPretheory.{u} (ModuleCat.{u} U.L) (ComplexShape.down ℤ)}
    {ρ : UniversalFGL.Coaction W H} {D : ∀ X : FG.{u} p n, UniversalDeformation.{u, u} X.Γ}
    {L : LubinTateFunctor D} {hD : ∀ X : FG.{u} p n, (D X).toDef.G.IsLandweberExact}
    {LE : ∀ X : FG.{u} p n, UniversalFGL.LandweberEquivalence ρ (D X).E}
    (E : MoravaETheory U ρ L hD LE) {X Y : FG.{u} p n} (α : X ⟶ Y)
    (hψ : ((FGL.baseChange (L.map α)).obj (D Y).toDef.G).IsLandweberExact)
    (g : (D X).toDef.G ⟶ (FGL.baseChange (L.map α)).obj (D Y).toDef.G)
    (hg : PowerSeries.map (IsLocalRing.residue (D X).E) (FormalGroup.Iso.hom g) =
      PowerSeries.map (D X).toDef.i (FormalGroup.Iso.hom (FG.Hom.iso α)))
    (i : ℤ) (P : TopPair.{u}) (m : (H.Hₚ i).obj P)
    (hm : (ρ.coact i).app P m = (1 : W.W) ⊗ₜ[U.L, W.ηR] m) (r : (D Y).E) :
    (((E.objIso Y).inv ≫ E.toFunctor.map α.op ≫ (E.objIso X).hom).homₚ i).app P
        (r ⊗ₜ[U.L, U.classify (D Y).toDef.G] m) =
      L.map α r ⊗ₜ[U.L, U.classify (D X).toDef.G] m := by
  rw [E.map_eq α hψ g hg, equiv_tmul _ _ _ _ _ _ m 1 m hm, map_one, mul_one]

end ETheory

end FormalGroup.MoravaETheorySanity

namespace ComplementaryLemmas.MoravaETheory

open FormalGroup

variable {U : UniversalFGL.{u}} {ι : Type*} {c : ComplexShape ι} {W : U.UniversalIso}
  {H : TopPair.HomologyPretheory.{u} (ModuleCat.{u} U.L) c}

/-- Coaction followed by base change is natural for the maps that commute with the coactions. -/
theorem coactionBaseChange_naturality {R : Type u} [CommRing R] (W : U.UniversalIso)
    {M N : ModuleCat.{u} U.L}
    (ρM : M ⟶ (ModuleCat.restrictScalars W.ηL).obj ((ModuleCat.extendScalars W.ηR).obj M))
    (ρN : N ⟶ (ModuleCat.restrictScalars W.ηL).obj ((ModuleCat.extendScalars W.ηR).obj N))
    (h : M ⟶ N)
    (hh : h ≫ ρN =
      ρM ≫ (ModuleCat.restrictScalars W.ηL).map ((ModuleCat.extendScalars W.ηR).map h))
    {f f' : U.L →+* R} (φ : W.W →+* R) (hL : φ.comp W.ηL = f) (hR : φ.comp W.ηR = f') :
    (ModuleCat.extendScalars f).map h ≫ W.coactionBaseChange ρN φ hL hR =
      W.coactionBaseChange ρM φ hL hR ≫ (ModuleCat.extendScalars f').map h := by
  unfold UniversalFGL.UniversalIso.coactionBaseChange
  rw [← Adjunction.homEquiv_naturality_left_symm, ← Adjunction.homEquiv_naturality_right_symm]
  congr 1
  rw [reassoc_of% hh]
  simp only [Category.assoc]
  congr 1
  rw [← Functor.map_comp_assoc]
  rw [← Adjunction.homEquiv_naturality_left_symm]
  have n1 := (ModuleCat.restrictScalarsComp' W.ηL φ f hL.symm).inv.naturality
    ((ModuleCat.extendScalars f').map h)
  have n2 := (ModuleCat.restrictScalarsComp' W.ηR φ f' hR.symm).hom.naturality
    ((ModuleCat.extendScalars f').map h)
  have n3 := (ModuleCat.extendRestrictScalarsAdj f').unit.naturality h
  rw [← n1, Functor.comp_map, ← Functor.map_comp_assoc,
    ← Adjunction.homEquiv_naturality_right_symm, Category.assoc, ← Functor.comp_map, ← n2,
    ← Category.assoc h]
  erw [n3]
  rw [Category.assoc]
  rfl

/-- A coaction followed by base change is a map of homology theories: it is natural and commutes
with the boundary maps. -/
def baseChangeHom (ρ : UniversalFGL.Coaction W H) {R : Type u} [CommRing R] {f f' : U.L →+* R}
    (φ : W.W →+* R) (hL : φ.comp W.ηL = f) (hR : φ.comp W.ηR = f') :
    H.postcomp (ModuleCat.extendScalars f) ⟶ H.postcomp (ModuleCat.extendScalars f') where
  homₚ i :=
    { app X := W.coactionBaseChange ((ρ.coact i).app X) φ hL hR
      naturality X Y g := coactionBaseChange_naturality W _ _ _ ((ρ.coact i).naturality g) φ hL hR }
  w i j := by
    ext X : 2
    have h := coactionBaseChange_naturality W _ _ _ (ρ.coact_δ i j X) φ hL hR
    rw [Functor.map_comp, Functor.map_comp] at h
    have e : (ModuleCat.extendScalars f').map ((H.iso j).inv.app (TopPair.proj₂.obj X)) ≫
        (ModuleCat.extendScalars f').map ((H.iso j).hom.app (TopPair.proj₂.obj X)) = 𝟙 _ := by
      rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
    refine (cancel_mono
      ((ModuleCat.extendScalars f').map ((H.iso j).hom.app (TopPair.proj₂.obj X)))).mp ?_
    simp only [TopPair.HomologyPretheory.postcomp, NatTrans.comp_app, Functor.whiskerRight_app,
      Functor.whiskerLeft_app, Iso.trans_hom, Iso.trans_inv, Functor.isoWhiskerRight_hom,
      Functor.isoWhiskerRight_inv, Functor.associator_hom_app, Functor.associator_inv_app,
      Category.comp_id, Category.id_comp, Category.assoc]
    rw [e]
    erw [Category.comp_id]
    exact (Category.assoc _ _ _).symm.trans h

/-- The map `S ⊗_{f} M → T ⊗_{g} M`, `s ⊗ m ↦ ψ(s) ⊗ m`, for a ring map `ψ : S → T` with
`ψ ∘ f = g`. -/
def tensorMap {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] (M : ModuleCat.{u} R)
    {f : R →+* S} {g : R →+* T} (ψ : S →+* T) (h : ψ.comp f = g) :
    (ModuleCat.extendScalars f).obj M ⟶
      (ModuleCat.restrictScalars ψ).obj ((ModuleCat.extendScalars g).obj M) :=
  ((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _).symm
    ((ModuleCat.extendRestrictScalarsAdj g).unit.app M ≫
      (ModuleCat.restrictScalarsComp' f ψ g h.symm).hom.app _)

open ChangeOfRings in
theorem tensorMap_tmul {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] (M : ModuleCat.{u} R)
    {f : R →+* S} {g : R →+* T} (ψ : S →+* T) (h : ψ.comp f = g) (s : S) (m : M) :
    tensorMap M ψ h (s ⊗ₜ[R, f] m) = ψ s ⊗ₜ[R, g] m := by
  unfold tensorMap
  rw [MoravaETheorySanity.homEquiv_symm_tmul]
  calc _ = (ψ s * 1) ⊗ₜ[R, g] m := rfl
    _ = _ := by rw [mul_one]

open ChangeOfRings in
theorem tensorMap_comp {R S T V : Type u} [CommRing R] [CommRing S] [CommRing T] [CommRing V]
    (M : ModuleCat.{u} R) {f : R →+* S} {g : R →+* T} {k : R →+* V} (ψ : S →+* T) (h : ψ.comp f = g)
    (χ : T →+* V) (h' : χ.comp g = k) (h'' : (χ.comp ψ).comp f = k)
    (x : (ModuleCat.extendScalars f).obj M) :
    tensorMap M χ h' (tensorMap M ψ h x) = tensorMap M (χ.comp ψ) h'' x := by
  have e : tensorMap M ψ h ≫ (ModuleCat.restrictScalars ψ).map (tensorMap M χ h') =
      tensorMap M (χ.comp ψ) h'' ≫ (ModuleCat.restrictScalarsComp ψ χ).hom.app _ := by
    refine ModuleCat.ExtendScalars.hom_ext fun m ↦ ?_
    change tensorMap M χ h' (tensorMap M ψ h ((1 : S) ⊗ₜ[R, f] m)) =
      tensorMap M (χ.comp ψ) h'' ((1 : S) ⊗ₜ[R, f] m)
    exact ((congrArg (tensorMap M χ h') (tensorMap_tmul M ψ h 1 m)).trans
      (tensorMap_tmul M χ h' (ψ 1) m)).trans (tensorMap_tmul M (χ.comp ψ) h'' 1 m).symm
  exact ConcreteCategory.congr_hom e x

open ChangeOfRings in
/-- Coaction followed by base change sends `1 ⊗ m` to the image of the coaction of `m`. -/
theorem coactionBaseChange_one_tmul {R : Type u} [CommRing R] (W : U.UniversalIso)
    {M : ModuleCat.{u} U.L}
    (ρ : M ⟶ (ModuleCat.restrictScalars W.ηL).obj ((ModuleCat.extendScalars W.ηR).obj M))
    {f f' : U.L →+* R} (φ : W.W →+* R) (hL : φ.comp W.ηL = f) (hR : φ.comp W.ηR = f') (m : M) :
    W.coactionBaseChange ρ φ hL hR ((1 : R) ⊗ₜ[U.L, f] m) = tensorMap M φ hR (ρ m) := by
  unfold UniversalFGL.UniversalIso.coactionBaseChange
  rw [MoravaETheorySanity.homEquiv_symm_tmul, one_smul]
  rfl

open ChangeOfRings in
/-- The counit law over every ring: coaction followed by base change along the map classifying the
identity of a formal group law `F` is the identity. -/
theorem coactionBaseChange_id (ρ : UniversalFGL.Coaction W H) {R : Type u} [CommRing R]
    (F : FGL R) (i : ι) (X : TopPair.{u}) :
    W.coactionBaseChange ((ρ.coact i).app X) (W.classify (𝟙 F))
      (W.isUniversal R F F (𝟙 F)).exists.choose_spec.1
      (W.isUniversal R F F (𝟙 F)).exists.choose_spec.2.1 = 𝟙 _ := by
  have h : (W.classify (𝟙 U.F)).comp W.ηL = U.classify U.F ∧
      (W.classify (𝟙 U.F)).comp W.ηR = U.classify U.F ∧
      PowerSeries.map (W.classify (𝟙 U.F)) (FormalGroup.Iso.hom W.iso) =
        FormalGroup.Iso.hom (𝟙 U.F) :=
    (W.isUniversal U.L U.F U.F (𝟙 U.F)).exists.choose_spec
  have hc (a : U.L →+* W.W) (ha : (W.classify (𝟙 U.F)).comp a = U.classify U.F) :
      ((U.classify F).comp (W.classify (𝟙 U.F))).comp a = U.classify F := by
    rw [RingHom.comp_assoc, ha, MoravaETheorySanity.classify_self, RingHom.comp_id]
  have e : W.classify (𝟙 F) = (U.classify F).comp (W.classify (𝟙 U.F)) := by
    refine (W.isUniversal R F F (𝟙 F)).unique (W.isUniversal R F F (𝟙 F)).exists.choose_spec
      ⟨hc _ h.1, hc _ h.2.1, ?_⟩
    refine (congrArg (· (FormalGroup.Iso.hom W.iso))
      (PowerSeries.map_comp (W.classify (𝟙 U.F)) (U.classify F))).trans ?_
    exact (congrArg (PowerSeries.map (U.classify F)) h.2.2).trans (PowerSeries.map_X _)
  refine ModuleCat.ExtendScalars.hom_ext fun m ↦ ?_
  have h1 := (coactionBaseChange_one_tmul W ((ρ.coact i).app X) (W.classify (𝟙 U.F)) h.1 h.2.1
    m).symm.trans (ConcreteCategory.congr_hom (ρ.counit i X) ((1 : U.L) ⊗ₜ[U.L, U.classify U.F] m))
  have h' : (U.classify F).comp (U.classify U.F) = U.classify F := by
    rw [MoravaETheorySanity.classify_self, RingHom.comp_id]
  have key (φ : W.W →+* R) (hφ : φ = (U.classify F).comp (W.classify (𝟙 U.F)))
      (hR : φ.comp W.ηR = U.classify F) :
      tensorMap ((H.Hₚ i).obj X) φ hR ((ρ.coact i).app X m) =
        (1 : R) ⊗ₜ[U.L, U.classify F] m := by
    subst hφ
    refine (tensorMap_comp _ _ h.2.1 (U.classify F) h' hR _).symm.trans ?_
    refine (congrArg (tensorMap ((H.Hₚ i).obj X) (U.classify F) h') h1).trans ?_
    exact (tensorMap_tmul _ (U.classify F) h' 1 m).trans (by rw [map_one])
  exact (coactionBaseChange_one_tmul W ((ρ.coact i).app X) (W.classify (𝟙 F)) _ _ m).trans
    (key _ e _)

/-- Coaction followed by base change for an isomorphism, then for its inverse, is the identity. -/
theorem coactionBaseChange_comp_inv (ρ : UniversalFGL.Coaction W H) {R : Type u} [CommRing R]
    {F G : FGL R} (g : F ⟶ G) (g' : G ⟶ F) (h : g ≫ g' = 𝟙 F) (i : ι) (X : TopPair.{u}) :
    W.coactionBaseChange ((ρ.coact i).app X) (W.classify g)
        (W.isUniversal R F G g).exists.choose_spec.1
        (W.isUniversal R F G g).exists.choose_spec.2.1 ≫
      W.coactionBaseChange ((ρ.coact i).app X) (W.classify g')
        (W.isUniversal R G F g').exists.choose_spec.1
        (W.isUniversal R G F g').exists.choose_spec.2.1 = 𝟙 _ :=
  ((ρ.coassoc i X g g').symm.trans
    (MoravaETheorySanity.coactionBaseChange_classify_congr W _ h)).trans
    (coactionBaseChange_id ρ F i X)

/-- The equivalence of Landweber theories that an isomorphism `g` of formal group laws induces. -/
def landweberIso (ρ : UniversalFGL.Coaction W H) {R : Type u} [CommRing R] {F G : FGL R}
    (g : F ⟶ G) : U.landweberTheory H F ≅ U.landweberTheory H G where
  hom := baseChangeHom ρ (W.classify g) (W.isUniversal R F G g).exists.choose_spec.1
    (W.isUniversal R F G g).exists.choose_spec.2.1
  inv := baseChangeHom ρ (W.classify (Groupoid.inv g))
    (W.isUniversal R G F (Groupoid.inv g)).exists.choose_spec.1
    (W.isUniversal R G F (Groupoid.inv g)).exists.choose_spec.2.1
  hom_inv_id := MoravaETheorySanity.hom_ext_homₚ fun i ↦ NatTrans.ext (funext fun X ↦
    coactionBaseChange_comp_inv ρ g (Groupoid.inv g) (Groupoid.comp_inv g) i X)
  inv_hom_id := MoravaETheorySanity.hom_ext_homₚ fun i ↦ NatTrans.ext (funext fun X ↦
    coactionBaseChange_comp_inv ρ (Groupoid.inv g) g (Groupoid.inv_comp g) i X)

/-- Characterisation (Rezk Remark 6.6, item 2): every coaction induces equivalences of the Landweber
homology theories, in one way only. The maps it induces in the single degrees commute with the
boundary maps because the coaction does. -/
theorem nonempty_unique_landweberEquivalence (ρ : UniversalFGL.Coaction W H) (R : Type u)
    [CommRing R] : Nonempty (Unique (UniversalFGL.LandweberEquivalence ρ R)) := by
  refine ⟨⟨⟨⟨fun _ _ g ↦ landweberIso ρ g, fun _ _ _ _ _ ↦ rfl⟩⟩, fun E ↦ ?_⟩⟩
  obtain ⟨e, he⟩ := E
  congr 1
  funext F G hF hG g
  ext1
  refine MoravaETheorySanity.hom_ext_homₚ fun i ↦ NatTrans.ext (funext fun X ↦ ?_)
  exact he hF hG g i X

section Example

open ChangeOfRings

/-- `MU_*` as the Lazard ring with its universal formal group law. -/
def lazard : UniversalFGL.{0} where
  L := LazardRing
  F := ⟨universal⟩
  isUniversal _ _ G := UniversalIsomorphism.existsUnique_baseChange_universal G

/-- `MU_*MU` as the ring `L[b₀, b₁, …][b₀⁻¹]` with the isomorphism `b₀ x + b₁ x² + ⋯`. -/
def lazardIso : lazard.UniversalIso where
  W := UniversalIsomorphism.IsoRing
  ηL := UniversalIsomorphism.ηL
  ηR := UniversalIsomorphism.ηR
  iso := UniversalIsomorphism.iso
  isUniversal R _ G G' g := by
    have key (G : FGL R) (ψ : LazardRing →+* R) :
        (FGL.baseChange ψ).obj ⟨universal⟩ = G ↔ ψ = lazard.classify G :=
      ⟨fun h ↦ (lazard.isUniversal R G).unique h (MoravaETheorySanity.baseChange_classify _ G),
        fun h ↦ h ▸ MoravaETheorySanity.baseChange_classify lazard G⟩
    have h := UniversalIsomorphism.existsUnique_baseChange_iso g
    simp only [key] at h
    exact h

variable {U : UniversalFGL.{0}} (W : U.UniversalIso) {ι : Type*} {c : ComplexShape ι}
  (E : TopPair.HomologyPretheory.{0} (ModuleCat.{0} ℤ) c)

/-- The functor `MU_* ⊗ -` on abelian groups. -/
abbrev free (U : UniversalFGL.{0}) : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} U.L :=
  ModuleCat.extendScalars (Int.castRingHom U.L)

/-- The element `1 ⊗ m` of `S ⊗_R M`. -/
def unitTmul {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) {M : ModuleCat.{u} R} (m : M) :
    (ModuleCat.extendScalars f).obj M :=
  (1 : S) ⊗ₜ[R, f] m

/-- The coaction on `MU_* ⊗ A` for an abelian group `A`, at `A`. -/
def freeCoactionApp (A : ModuleCat.{0} ℤ) : (free U).obj A ⟶
    (ModuleCat.restrictScalars W.ηL).obj ((ModuleCat.extendScalars W.ηR).obj ((free U).obj A)) :=
  tensorMap A W.ηL (Subsingleton.elim _ (W.ηR.comp (Int.castRingHom U.L))) ≫
    (ModuleCat.restrictScalars W.ηL).map
      ((ModuleCat.extendScalarsComp (Int.castRingHom U.L) W.ηR).hom.app A)

theorem freeCoactionApp_unitTmul (A : ModuleCat.{0} ℤ) (a : A) :
    freeCoactionApp W A (unitTmul _ a) = unitTmul W.ηR (unitTmul (Int.castRingHom U.L) a) :=
  (congrArg ((ModuleCat.extendScalarsComp (Int.castRingHom U.L) W.ηR).hom.app A)
    ((tensorMap_tmul A W.ηL (Subsingleton.elim _ _) 1 a).trans (by rw [map_one]; rfl))).trans
      (ModuleCat.extendScalarsComp_hom_app_one_tmul _ _ A a)

/-- The coaction on `MU_* ⊗ A` for an abelian group `A`: it sends `l ⊗ a` to
`η_L(l) ⊗ (1 ⊗ a)`. -/
def freeCoaction : free U ⟶
    free U ⋙ ModuleCat.extendScalars W.ηR ⋙ ModuleCat.restrictScalars W.ηL where
  app := freeCoactionApp W
  naturality A B f := ModuleCat.ExtendScalars.hom_ext fun m ↦
    (freeCoactionApp_unitTmul W B (f m)).trans (congrArg ((ModuleCat.extendScalars W.ηR).map
      ((free U).map f)) (freeCoactionApp_unitTmul W A m)).symm

/-- Maps out of `R ⊗_{MU_*} (MU_* ⊗ A)` are determined by their values at the elements
`1 ⊗ (1 ⊗ a)`. -/
theorem free_hom_ext {R : Type} [CommRing R] {f : U.L →+* R} {A : ModuleCat.{0} ℤ}
    {N : ModuleCat.{0} R} {p q : (ModuleCat.extendScalars f).obj ((free U).obj A) ⟶ N}
    (h : ∀ a : A, p (unitTmul f (unitTmul _ a)) = q (unitTmul f (unitTmul _ a))) : p = q :=
  ((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _).injective
    (ModuleCat.ExtendScalars.hom_ext h)

/-- Coaction followed by base change fixes the elements `1 ⊗ (1 ⊗ a)`. -/
theorem coactionBaseChange_free {R : Type} [CommRing R] {f f' : U.L →+* R} (φ : W.W →+* R)
    (hL : φ.comp W.ηL = f) (hR : φ.comp W.ηR = f') (A : ModuleCat.{0} ℤ) (a : A) :
    W.coactionBaseChange (freeCoactionApp W A) φ hL hR (unitTmul f (unitTmul _ a)) =
      unitTmul f' (unitTmul _ a) := by
  refine (coactionBaseChange_one_tmul W (freeCoactionApp W A) φ hL hR (unitTmul _ a)).trans
    ((congrArg (tensorMap _ φ hR) (freeCoactionApp_unitTmul W A a)).trans
      ((tensorMap_tmul _ φ hR 1 _).trans ?_))
  rw [map_one]
  rfl

/-- The coaction of `MU_*MU` on the homology theory `MU_* ⊗ E_*(-)`. -/
def theoryCoaction : UniversalFGL.Coaction W (E.postcomp (free U)) where
  coact i := Functor.whiskerLeft (E.Hₚ i) (freeCoaction W)
  coact_δ i j X := by
    have e : ((E.postcomp (free U)).δ i j).app X ≫
        ((E.postcomp (free U)).iso j).hom.app (TopPair.proj₂.obj X) =
        (free U).map ((E.δ i j).app X ≫ (E.iso j).hom.app (TopPair.proj₂.obj X)) := by
      simp [TopPair.HomologyPretheory.postcomp]
    rw [e]
    exact (freeCoaction W).naturality _
  counit i X := free_hom_ext fun a ↦ coactionBaseChange_free W _ _ _ ((E.Hₚ i).obj X) a
  coassoc i X R _ G G' G'' g g' := free_hom_ext fun a ↦ by
    have h {R : Type} [CommRing R] {G G' : FGL R} (g : G ⟶ G') :=
      coactionBaseChange_free W (W.classify g) (W.isUniversal R G G' g).exists.choose_spec.1
        (W.isUniversal R G G' g).exists.choose_spec.2.1 ((E.Hₚ i).obj X) a
    exact (h (g ≫ g')).trans ((congrArg _ (h g)).trans (h g')).symm

/-- If a ring map `f : R → S` has a retraction, then `m ↦ 1 ⊗ m` is injective. -/
theorem unitTmul_injective {R S : Type u} [CommRing R] [CommRing S] {f : R →+* S} {g : S →+* R}
    (h : g.comp f = RingHom.id R) (M : ModuleCat.{u} R) :
    Function.Injective (unitTmul f : M → (ModuleCat.extendScalars f).obj M) := by
  have key (m : M) :
      (ModuleCat.extendScalarsId R).hom.app M (tensorMap M g h (unitTmul f m)) = m :=
    (congrArg ((ModuleCat.extendScalarsId R).hom.app M) ((tensorMap_tmul M g h 1 m).trans
      (by rw [map_one]; rfl))).trans (ModuleCat.extendScalarsId_hom_app_one_tmul M m)
  exact fun m m' hm ↦ (key m).symm.trans ((congrArg (fun x ↦
    (ModuleCat.extendScalarsId R).hom.app M (tensorMap M g h x)) hm).trans (key m'))

/-- A coaction is injective, by the counit law. So the zero map is a coaction on the zero module
only. -/
theorem coact_injective {U : UniversalFGL.{u}} {ι : Type*} {c : ComplexShape ι}
    {W : U.UniversalIso} {H : TopPair.HomologyPretheory.{u} (ModuleCat.{u} U.L) c}
    (ρ : UniversalFGL.Coaction W H) (i : ι) (X : TopPair.{u}) :
    Function.Injective ((ρ.coact i).app X) := by
  intro m m' h
  have key (m : (H.Hₚ i).obj X) := (coactionBaseChange_one_tmul W ((ρ.coact i).app X)
    (W.classify (𝟙 U.F)) (W.isUniversal U.L U.F U.F (𝟙 U.F)).exists.choose_spec.1
    (W.isUniversal U.L U.F U.F (𝟙 U.F)).exists.choose_spec.2.1 m).symm.trans
      (ConcreteCategory.congr_hom (ρ.counit i X) _)
  refine unitTmul_injective (f := U.classify U.F) (g := RingHom.id U.L)
    (MoravaETheorySanity.classify_self U) _ ?_
  exact (key m).symm.trans ((congrArg _ h).trans (key m'))

/-- Real example: singular homology with coefficients in `MU_*`. The coaction of `MU_*MU` sends
`l ⊗ a` to `η_L(l) ⊗ (1 ⊗ a)`. The boundary map of the closed interval and its two ends from degree
one to degree zero is not zero, so the compatibility with it is a condition. -/
theorem exists_coaction_singular :
    ∃ ρ : UniversalFGL.Coaction lazardIso (SingularPretheory.singular.postcomp (free lazard)),
      (∀ i X (a : (SingularPretheory.singular.Hₚ i).obj X),
        (ρ.coact i).app X (unitTmul (Int.castRingHom lazard.L) a) =
          unitTmul lazardIso.ηR (unitTmul (Int.castRingHom lazard.L) a)) ∧
      ((SingularPretheory.singular.postcomp (free lazard)).δ 1 0).app
        SingularPretheory.intervalPair ≠ 0 := by
  refine ⟨theoryCoaction lazardIso _, fun i X a ↦ freeCoactionApp_unitTmul lazardIso _ a,
    fun h ↦ SingularPretheory.singular_δ_app_intervalPair_ne_zero ?_⟩
  refine ModuleCat.hom_ext (LinearMap.ext fun a ↦ unitTmul_injective
    (f := Int.castRingHom lazard.L) (g := lazard.classify ⟨𝔾ₐ⟩) (Subsingleton.elim _ _) _ ?_)
  have := ConcreteCategory.congr_hom h (unitTmul (Int.castRingHom lazard.L) a)
  exact this.trans (TensorProduct.tmul_zero _ _).symm

end Example

end ComplementaryLemmas.MoravaETheory
