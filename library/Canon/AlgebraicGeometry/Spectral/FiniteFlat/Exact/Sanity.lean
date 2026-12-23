import Canon.AlgebraicGeometry.Spectral.FiniteFlat.Exact
import Canon.Lemmas.ComplementaryLemmas.FiniteFlat.GroupHomomorphisms
import Canon.Lemmas.ComplementaryLemmas.GroupAlgebra.Exact
import Canon.Lemmas.ComplementaryLemmas.GroupAlgebra.Free
import Canon.Lemmas.ComplementaryLemmas.FiniteFlat.SpectrumMaps
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Flat.Rank

universe u w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial

namespace AlgebraicGeometry.Spectral.FiniteFlatContext

variable {P : Operad.EInfinityPair.{u}}

open SSet in
/-- A vertex of `homSpace X a b` gives an edge `a → b` of `X`: evaluate along `Δ¹`. -/
theorem exists_edge_of_homSpace {X : SSet.{u}} {a b : X _⦋0⦌}
    (h : (homSpace X a b) _⦋0⦌) :
    ∃ e : X _⦋1⦌, X.δ 1 e = a ∧ X.δ 0 e = b := by
  unfold homSpace at h
  let x := yonedaEquiv.symm h
  have hm : const (yonedaEquiv (x ≫ pullback.fst _ _)) = x ≫ pullback.fst _ _ := by
    rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hE (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
      const v ≫ lift (𝟙 Δ[1]) (const (yonedaEquiv (x ≫ pullback.fst _ _))) =
        x ≫ pullback.fst _ _ ≫ lift (const v) (𝟙 _) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst, Category.comp_id, comp_const]
    · simp only [Category.assoc, lift_snd, Category.comp_id, comp_const]
      exact hm
  have hw := x ≫= pullback.condition
  have h0 := hw =≫ fst _ _
  have h1 := hw =≫ snd _ _
  simp only [Category.assoc, lift_fst, lift_snd, comp_const] at h0 h1
  refine ⟨yonedaEquiv (lift (𝟙 Δ[1]) (const (yonedaEquiv (x ≫ pullback.fst _ _))) ≫
    (ihom.ev Δ[1]).app X), ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, reassoc_of% (hE _), h0,
      yonedaEquiv_const]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, reassoc_of% (hE _), h1,
      yonedaEquiv_const]

end AlgebraicGeometry.Spectral.FiniteFlatContext

/-- Test (`ht-def-exact-sequence`, Mathlib's `Function.Exact`): `A →f B →g C` is exact at `B`
iff the homology of the chain complex `A → B → C` vanishes.
Catalogue: ht-def-exact-sequence. -/
theorem CategoryTheory.ShortComplex.function_exact_iff_isZero_homology
    (S : ShortComplex AddCommGrpCat.{0}) : Function.Exact S.f S.g ↔ IsZero S.homology := by
  rw [← S.ab_exact_iff_function_exact, S.exact_iff_isZero_homology]

/-- Degenerate case (non-instance): `ℤ →id ℤ →id ℤ` is not exact: `1 = id 1` lies in the image of
the first map but is not sent to `0` by the second.
Catalogue: ht-def-exact-sequence. -/
theorem Function.not_exact_id_id_int : ¬ Function.Exact (id : ℤ → ℤ) (id : ℤ → ℤ) := by
  intro h
  exact one_ne_zero ((h 1).mpr ⟨1, rfl⟩)

namespace DerivedCategory.PNilpotentSanity

attribute [local instance] HasDerivedCategory.standard

/-- `M[p⁻¹] = 0` iff every element of `M` is killed by a power of `p`. -/
theorem subsingleton_localizedModule_iff (p : ℕ) (M : Type) [AddCommGroup M] :
    Subsingleton (LocalizedModule (Submonoid.powers (p : ℤ)) M) ↔
      ∀ x : M, ∃ k : ℕ, ((p : ℤ) ^ k) • x = 0 := by
  rw [LocalizedModule.subsingleton_iff]
  exact forall_congr' fun x ↦
    ⟨fun ⟨_, ⟨k, hk⟩, h⟩ ↦ ⟨k, by subst hk; exact h⟩, fun ⟨k, h⟩ ↦ ⟨_, ⟨k, rfl⟩, h⟩⟩

/-- `H^m(Σ^d HA)` is the degree-`m` homology of the complex `A[d]`. -/
noncomputable def homologyEilenbergMacLaneIso (A : AddCommGrpCat.{0}) (d : ℕ) (m : ℤ) :
    (homologyFunctor AddCommGrpCat.{0} m).obj (eilenbergMacLane A d) ≅
      ((HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.up ℤ) (-(d : ℤ))).obj A).homology
        m :=
  (homologyFunctor AddCommGrpCat.{0} m).mapIso
      ((singleFunctorIsoCompQ AddCommGrpCat.{0} _).app A) ≪≫
    (homologyFunctorFactors AddCommGrpCat.{0} m).app _

/-- `Σ^d HA` is `p`-nilpotent iff `A` is a `p`-power torsion group. -/
theorem isPNilpotent_eilenbergMacLane_iff (p : ℕ) (A : AddCommGrpCat.{0}) (d : ℕ) :
    IsPNilpotent p (eilenbergMacLane A d) ↔ ∀ x : A, ∃ k : ℕ, ((p : ℤ) ^ k) • x = 0 := by
  let e : (homologyFunctor AddCommGrpCat.{0} (-(d : ℤ))).obj (eilenbergMacLane A d) ≃+ A :=
    (homologyEilenbergMacLaneIso A d _ ≪≫
      HomologicalComplex.singleObjHomologySelfIso _ _ _).addCommGroupIsoToAddEquiv
  constructor
  · intro h x
    obtain ⟨k, hk⟩ := (subsingleton_localizedModule_iff p _).1 (h (-(d : ℤ))) (e.symm x)
    exact ⟨k, e.symm.injective (by rw [map_zsmul, hk, map_zero])⟩
  · intro h m
    rw [subsingleton_localizedModule_iff]
    by_cases hm : m = -(d : ℤ)
    · subst hm
      intro x
      obtain ⟨k, hk⟩ := h (e x)
      exact ⟨k, e.injective (by rw [map_zsmul, hk, map_zero])⟩
    · have : Subsingleton ((homologyFunctor AddCommGrpCat.{0} m).obj (eilenbergMacLane A d)) :=
        (homologyEilenbergMacLaneIso A d m).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.2
          (AddCommGrpCat.isZero_iff_subsingleton.1
            (HomologicalComplex.isZero_single_obj_homology _ _ _ _ hm))
      exact fun x ↦ ⟨0, Subsingleton.elim _ _⟩

/-- `Σ^d H(ℤ/p^t)` is `p`-nilpotent for every `t ≥ 0`.
Catalogue: ht-def-p-nilpotent-z-module-spectrum. -/
theorem isPNilpotent_zmod_pow (p t d : ℕ) :
    IsPNilpotent p (eilenbergMacLane (AddCommGrpCat.of (ZMod (p ^ t))) d) := by
  rw [isPNilpotent_eilenbergMacLane_iff]
  intro x
  refine ⟨t, ?_⟩
  change ((p : ℤ) ^ t) • (x : ZMod (p ^ t)) = 0
  rw [zsmul_eq_mul, Int.cast_pow, Int.cast_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

/-- `Σ^d ℚ_p/ℤ_p` is `p`-nilpotent: every element of `ℚ_p/ℤ_p` is killed by a power of `p`.
Catalogue: ht-def-p-nilpotent-z-module-spectrum. -/
theorem isPNilpotent_quotPadicInt (p : ℕ) [Fact p.Prime] (d : ℕ) :
    IsPNilpotent p (eilenbergMacLane (AddCommGrpCat.of (Padic.QuotPadicInt p)) d) := by
  rw [isPNilpotent_eilenbergMacLane_iff]
  intro x
  change ∃ k : ℕ, ((p : ℤ) ^ k) • (x : Padic.QuotPadicInt p) = 0
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖y‖ hp
  refine ⟨k, ?_⟩
  rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff, Subring.mem_toAddSubgroup,
    PadicInt.mem_subring_iff, zsmul_eq_mul, norm_mul, Int.cast_pow, Int.cast_natCast, norm_pow,
    Padic.norm_p, inv_pow, inv_mul_le_iff₀ (pow_pos (by linarith) k), mul_one]
  exact hk.le

/-- Test (non-instance): `Σ^d Hℤ` is not `p`-nilpotent: `ℤ[p⁻¹] ≠ 0`.
Catalogue: ht-def-p-nilpotent-z-module-spectrum. -/
theorem not_isPNilpotent_int (p : ℕ) [Fact p.Prime] (d : ℕ) :
    ¬ IsPNilpotent p (eilenbergMacLane (AddCommGrpCat.of ℤ) d) := by
  rw [isPNilpotent_eilenbergMacLane_iff]
  intro h
  obtain ⟨k, hk⟩ := h (1 : ℤ)
  have hk' : ((p : ℤ) ^ k) * 1 = 0 := hk
  rw [mul_one] at hk'
  exact pow_ne_zero k (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) hk'

/-- Non-instance: for primes `q ≠ p`, `Σ^d H(ℤ/q)` (torsion, rationally trivial) is not
`p`-nilpotent.
Catalogue: ht-def-p-nilpotent-z-module-spectrum. -/
theorem not_isPNilpotent_zmod_of_ne (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (d : ℕ) : ¬ IsPNilpotent p (eilenbergMacLane (AddCommGrpCat.of (ZMod q)) d) := by
  rw [isPNilpotent_eilenbergMacLane_iff]
  intro h
  obtain ⟨k, hk⟩ := h (1 : ZMod q)
  have hk' : (((p ^ k : ℕ) : ℤ) : ZMod q) * 1 = 0 := by
    rw [← zsmul_eq_mul, Nat.cast_pow]
    exact hk
  rw [mul_one, Int.cast_natCast, ZMod.natCast_eq_zero_iff] at hk'
  exact hpq ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) (Fact.out : p.Prime)).1
    ((Fact.out : q.Prime).dvd_of_dvd_pow hk')).symm

variable (T : DerivedCategory AddCommGrpCat.{0} ⥤ DerivedCategory AddCommGrpCat.{0} ⥤
  DerivedCategory AddCommGrpCat.{0}) (p : ℕ) [Fact p.Prime] (n : ℕ)

/-- The target `Σⁿℚ_p/ℤ_p` of the pairings of `VPair` has `π_n = H^{-n} ≅ ℚ_p/ℤ_p`.
Catalogue: ht-con-the-category-vpair-of-pairings-of-p-finite-z-module-spectra. -/
theorem nonempty_homology_suspQuotPadicInt_iso :
    Nonempty ((homologyFunctor AddCommGrpCat.{0} (-(n : ℤ))).obj (suspQuotPadicInt p n) ≅
      AddCommGrpCat.of (Padic.QuotPadicInt p)) :=
  ⟨homologyEilenbergMacLaneIso _ n _ ≪≫ HomologicalComplex.singleObjHomologySelfIso _ _ _⟩

/-- The other homotopy groups of `Σⁿℚ_p/ℤ_p` vanish: `H^m = 0` for `m ≠ -n`.
Catalogue: ht-con-the-category-vpair-of-pairings-of-p-finite-z-module-spectra. -/
theorem isZero_homology_suspQuotPadicInt (m : ℤ) (hm : m ≠ -(n : ℤ)) :
    IsZero ((homologyFunctor AddCommGrpCat.{0} m).obj (suspQuotPadicInt p n)) :=
  IsZero.of_iso (HomologicalComplex.isZero_single_obj_homology _ _ _ _ hm)
    (homologyEilenbergMacLaneIso _ n m)

/-- Non-instance: the target `Σⁿℚ_p/ℤ_p` is not `p`-finite (`ℚ_p/ℤ_p` is infinite): if
`|ℚ_p/ℤ_p| = p^k` then `p^k` would kill the class of `p^{-(k+1)}`, whose multiple `p⁻¹ ∉ ℤ_p`.
Catalogue: ht-con-the-category-vpair-of-pairings-of-p-finite-z-module-spectra. -/
theorem not_isPFinite_suspQuotPadicInt : ¬ IsPFinite p (suspQuotPadicInt p n) := by
  rintro ⟨h, -⟩
  obtain ⟨-, k, hk⟩ := h n
  obtain ⟨e⟩ := nonempty_homology_suspQuotPadicInt_iso p n
  have hcard : Nat.card (Padic.QuotPadicInt p) = p ^ k :=
    (Nat.card_congr e.addCommGroupIsoToAddEquiv.toEquiv).symm.trans hk
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h0 : (p ^ k) • (QuotientAddGroup.mk ((p : ℚ_[p]) ^ (k + 1))⁻¹ : Padic.QuotPadicInt p) =
      0 := by
    rw [← hcard]
    exact card_nsmul_eq_zero'
  have hinv : ((p ^ k : ℕ) : ℚ_[p]) * ((p : ℚ_[p]) ^ (k + 1))⁻¹ = (p : ℚ_[p])⁻¹ := by
    rw [Nat.cast_pow, pow_succ, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hp0),
      one_mul]
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, Subring.mem_toAddSubgroup,
    PadicInt.mem_subring_iff, nsmul_eq_mul, hinv, norm_inv, Padic.norm_p, inv_inv] at h0
  exact absurd h0 (not_le.2 hp)

/-- Maps `(M, N, α) → (M', N', α')` of `VPair` are the pairs `(f, g)` with `α' ∘ (f ⊗ g) = α`.
Catalogue: ht-con-the-category-vpair-of-pairings-of-p-finite-z-module-spectra. -/
theorem PFinitePairings.nonempty_hom_iff (X Y : PFinitePairings T p n) :
    Nonempty (X ⟶ Y) ↔ ∃ h : X.left ⟶ Y.left, (pFiniteTensor T p).map h ≫ Y.hom = X.hom :=
  ⟨fun ⟨g⟩ ↦ ⟨g.left, CostructuredArrow.w g⟩, fun ⟨h, hh⟩ ↦ ⟨CostructuredArrow.homMk h hh⟩⟩

end DerivedCategory.PNilpotentSanity

namespace AlgebraicGeometry.Spectral.AlgebrasOver

open ComplementaryLemmas.CartierDuality

variable (C : AlgebrasOver.{u})

/-- The objects of `WPair` are the triples `(G, H, β)`: a pair `x = (G, H)` of finite flat group
schemes and a vertex `β` of `Fun(CAlg_E, Spcn)_{/GL₁}` come from a vertex of `WPair` iff the
source of `β` is `G ⊗ H`.
Catalogue: ht-con-the-category-wpair-of-pairings-of-finite-flat-group-schemes. -/
theorem finiteFlatPairings.exists_vertex_iff
    (x : ((C.finiteFlatGroupSchemes : SSet.{u + 1}) ⊗ (C.finiteFlatGroupSchemes : SSet.{u + 1})) _⦋0⦌)
    (β : C.unitsSlice _⦋0⦌) :
    (∃ w : C.finiteFlatPairings _⦋0⦌, (pullback.fst _ _ : C.finiteFlatPairings ⟶ _).app _ w = x ∧
        (pullback.snd _ _ : C.finiteFlatPairings ⟶ _).app _ w = β) ↔
      C.finiteFlatTensorMap.app _ x = C.unitsSliceSource.app _ β := by
  constructor
  · rintro ⟨w, rfl, rfl⟩
    have := congrArg SSet.yonedaEquiv (SSet.yonedaEquiv.symm w ≫= pullback.condition)
    rw [← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at this
    exact this
  · intro hx
    have hc : SSet.yonedaEquiv.symm x ≫ C.finiteFlatTensorMap =
        SSet.yonedaEquiv.symm β ≫ C.unitsSliceSource := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact hx
    refine ⟨SSet.yonedaEquiv (pullback.lift _ _ hc), ?_, ?_⟩
    · rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
    · rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

/-- A vertex of `WPair` is determined by its pair `(G, H)` and its pairing `β`: with
`finiteFlatPairings.exists_vertex_iff`, the fibre of `WPair → FF_E × FF_E` over `(G, H)` is the
set of `β : G ⊗ H → GL₁`.
Catalogue: ht-con-the-category-wpair-of-pairings-of-finite-flat-group-schemes. -/
theorem finiteFlatPairings.vertex_ext {w w' : C.finiteFlatPairings _⦋0⦌}
    (h₁ : (pullback.fst _ _ : C.finiteFlatPairings ⟶ _).app _ w =
      (pullback.fst _ _ : C.finiteFlatPairings ⟶ _).app _ w')
    (h₂ : (pullback.snd _ _ : C.finiteFlatPairings ⟶ _).app _ w =
      (pullback.snd _ _ : C.finiteFlatPairings ⟶ _).app _ w') : w = w' := by
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, h₁]
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, h₂]

/-- Over a terminal base `K`, the maps `K → X^K_{/x}` (the relative slice at `ι : K → L`
of the constant diagram at `x`) are the maps `L → X` sending `K` to `x`. -/
noncomputable def relativeSlicePointsEquivConst {K L X : SSet.{u}} (hK : IsTerminal K)
    (ι : K ⟶ L) (x : X _⦋0⦌) :
    (K ⟶ pullback (lift ((pre ι).app X) ((ihom L).map (hK.from X)))
      (lift (curry ((β_ K K).hom ≫ SSet.const x)) (curry (snd L K)))) ≃
      {f : L ⟶ X // ι ≫ f = SSet.const x} where
  toFun z := ⟨lift (𝟙 L) (hK.from L) ≫ uncurry (z ≫ pullback.fst _ _), by
    have h := z ≫= pullback.condition =≫ fst _ _
    simp only [Category.assoc, lift_fst] at h
    have h₂ : ι ▷ K ≫ uncurry (z ≫ pullback.fst _ _) = SSet.const x := by
      rw [← uncurry_pre_app, Category.assoc, h, uncurry_natural_left, uncurry_natural_left,
        uncurry_curry, ← Category.assoc, ← Category.assoc]
      exact SSet.comp_const _ _
    have hι : ι ≫ lift (𝟙 L) (hK.from L) = lift (𝟙 K) (𝟙 K) ≫ ι ▷ K :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (hK.hom_ext _ _)
    rw [← Category.assoc, hι, Category.assoc, h₂, SSet.comp_const]⟩
  invFun f := pullback.lift (curry (fst L K ≫ f.1)) (𝟙 K) (by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (uncurry_injective (hK.hom_ext _ _))
    simp only [Category.assoc, lift_fst, Category.id_comp, curry_pre_app]
    rw [whiskerRight_fst_assoc, f.2, SSet.comp_const, SSet.comp_const])
  left_inv z := by
    refine pullback.hom_ext ?_ (hK.hom_ext _ _)
    have : fst L K ≫ lift (𝟙 L) (hK.from L) = 𝟙 _ :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (hK.hom_ext _ _)
    rw [pullback.lift_fst, ← Category.assoc, this, Category.id_comp, curry_uncurry]
  right_inv f := Subtype.ext (by
    simp only [pullback.lift_fst, uncurry_curry, lift_fst_assoc, Category.id_comp])

/-- Evaluating the point `z` of the relative slice at `pt : K → L` gives `pt ≫ f`, where
`f : L → X` is the map corresponding to `z`. -/
theorem relativeSlicePointsEquivConst_eval {K L X : SSet.{u}} (hK : IsTerminal K)
    (ι : K ⟶ L) (x : X _⦋0⦌) (pt : K ⟶ L)
    (z : K ⟶ pullback (lift ((pre ι).app X) ((ihom L).map (hK.from X)))
      (lift (curry ((β_ K K).hom ≫ SSet.const x)) (curry (snd L K)))) :
    z ≫ pullback.fst _ _ ≫ lift (hK.from _ ≫ pt) (𝟙 _) ≫ (ihom.ev L).app X =
      pt ≫ (relativeSlicePointsEquivConst hK ι x z).1 := by
  have h : z ≫ pullback.fst _ _ ≫ lift (hK.from _ ≫ pt) (𝟙 _) =
      pt ≫ lift (𝟙 L) (hK.from L) ≫ L ◁ (z ≫ pullback.fst _ _) :=
    CartesianMonoidalCategory.hom_ext _ _ (by
      simp only [Category.assoc, lift_fst, whiskerLeft_fst]
      rw [Category.comp_id, ← Category.assoc, ← Category.assoc,
        hK.hom_ext ((z ≫ _) ≫ _) (𝟙 K), Category.id_comp]) (by
      simp only [Category.assoc, lift_snd, whiskerLeft_snd, lift_snd_assoc, Category.comp_id]
      rw [← Category.assoc pt, hK.hom_ext (pt ≫ _) (𝟙 K), Category.id_comp])
  simp only [relativeSlicePointsEquivConst, Equiv.coe_fn_mk, uncurry_eq]
  rw [← Category.assoc z, ← Category.assoc (z ≫ _), Category.assoc z, h]
  simp only [Category.assoc]

/-- The vertices of `Fun(CAlg_E, Spcn)_{/GL₁}` are the edges `y → GL₁` of the slice's model, the
maps `Δ⁰ ⋆ Δ⁰ → Fun(CAlg_E, Spcn)` sending the base to `GL₁`, and `unitsSliceSource` gives their
source `y`, the value at the cone point. Fails if the projection evaluates at the `GL₁` end.
Catalogue: ht-con-the-category-wpair-of-pairings-of-finite-flat-group-schemes. -/
theorem unitsSlice.vertices :
    ∃ e : C.unitsSlice _⦋0⦌ ≃ {f : SSet.leftCone Δ[0] ⟶ biFunctors C //
        SSet.leftConeIncl.app Δ[0] ≫ f = SSet.const ((onSmash C).app _ C.units)},
      ∀ β, C.unitsSliceSource.app _ β =
        SSet.yonedaEquiv (SSet.leftConePoint.app Δ[0] ≫ (e β).1) :=
  ⟨SSet.yonedaEquiv.symm.trans (relativeSlicePointsEquivConst _ _ _), fun β => by
    have h := SSet.yonedaEquiv_comp (SSet.yonedaEquiv.symm β) C.unitsSliceSource
    rw [Equiv.apply_symm_apply] at h
    exact h.symm.trans (congrArg SSet.yonedaEquiv
      (relativeSlicePointsEquivConst_eval _ _ _ (SSet.leftConePoint.app Δ[0]) _))⟩

/-- Every pairing gives an object of `WPair`: for `G, H ∈ FF_E` and an edge `G ⊗ H → GL₁` (a map
`Δ⁰ ⋆ Δ⁰ → Fun(CAlg_E, Spcn)` from `G ⊗ H` to `GL₁`), there is a vertex of `WPair` over `(G, H)`.
Fails if the slice projection evaluates at the `GL₁` end (then only `G ⊗ H = GL₁` is reached).
Catalogue: ht-con-the-category-wpair-of-pairings-of-finite-flat-group-schemes. -/
theorem finiteFlatPairings.exists_vertex_of_edge
    (G H : (C.finiteFlatGroupSchemes : SSet.{u + 1}) _⦋0⦌) (f : SSet.leftCone Δ[0] ⟶ biFunctors C)
    (hf : SSet.leftConeIncl.app Δ[0] ≫ f = SSet.const ((onSmash C).app _ C.units))
    (hsrc : SSet.yonedaEquiv (SSet.leftConePoint.app Δ[0] ≫ f) =
      C.finiteFlatTensorMap.app _ (G, H)) :
    ∃ w : C.finiteFlatPairings _⦋0⦌,
      (pullback.fst _ _ : C.finiteFlatPairings ⟶ _).app _ w = (G, H) := by
  let z := (relativeSlicePointsEquivConst SSet.stdSimplex.isTerminalObj₀
    (SSet.leftConeIncl.app Δ[0]) ((onSmash C).app _ C.units)).symm ⟨f, hf⟩
  have h := SSet.yonedaEquiv_comp z C.unitsSliceSource
  have hz := relativeSlicePointsEquivConst_eval _ _ _ (SSet.leftConePoint.app Δ[0]) z
  rw [Equiv.apply_symm_apply] at hz
  obtain ⟨w, hw, -⟩ := (finiteFlatPairings.exists_vertex_iff C (G, H) (SSet.yonedaEquiv z)).2
    (hsrc.symm.trans ((congrArg SSet.yonedaEquiv hz).symm.trans h))
  exact ⟨w, hw⟩

end AlgebraicGeometry.Spectral.AlgebrasOver
