import Canon.AlgebraicGeometry.EtaleCohomology.ArtinSchreier
import Mathlib.FieldTheory.Finite.Trace

open CategoryTheory Limits Polynomial AlgebraicGeometry AlgebraicGeometry.ArtinSchreier
open TensorProduct

noncomputable section

namespace ArtinSchreierSanity

variable (p : ℕ) [Fact p.Prime]

/-- The Galois action of `i ∈ ℤ/p` on the Artin–Schreier cover sends `T` to `T + i`. -/
theorem translate_root {A : Type} [CommRing A] [Algebra (ZMod p) A] (a : A) (i : ZMod p) :
    ArtinSchreier.translate p a (.ofAdd i) (AdjoinRoot.root _) =
      AdjoinRoot.root _ + algebraMap (ZMod p) (ArtinSchreier.CoverRing p a) i := by
  simp [ArtinSchreier.translate, ArtinSchreier.translateHom]

/-- On the cover `T^p - T = a`, `T^{p^f} = T + ∑_{k < f} a^{p^k}`. -/
theorem root_pow_pow {A : Type} [CommRing A] [Algebra (ZMod p) A] (a : A) (f : ℕ) :
    (AdjoinRoot.root (artinSchreier p a)) ^ p ^ f =
      AdjoinRoot.root _ + ∑ k ∈ Finset.range f, AdjoinRoot.of _ a ^ p ^ k := by
  have hr : AdjoinRoot.root (artinSchreier p a) ^ p =
      AdjoinRoot.root _ + AdjoinRoot.of _ a := by
    have : eval₂ (AdjoinRoot.of (artinSchreier p a)) (AdjoinRoot.root _) (X ^ p - X - C a) = 0 :=
      AdjoinRoot.eval₂_root _
    simp only [eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C] at this
    linear_combination this
  have hF (x : ArtinSchreier.CoverRing p a) :
      x ^ p = FiniteField.frobeniusAlgHom (ZMod p) _ x := by
    rw [FiniteField.coe_frobeniusAlgHom, ZMod.card]
  induction f with
  | zero => simp
  | succ f ih =>
    rw [pow_succ, pow_mul, ih, hF, map_add, map_sum]
    simp only [← hF, ← pow_mul, ← pow_succ, hr, Finset.sum_range_succ' _ f, pow_zero, pow_one]
    ring

/-- Deligne: at a point with value `a ∈ 𝔽_q` (`A = 𝔽_q`), the `q`-power Frobenius of
the cover is the Galois element `Tr_{𝔽_q/𝔽_p}(a)`: `F^q(T) = T + Tr(a)`. -/
theorem frobenius_eq_translate_trace (k : Type) [Field k] [Fintype k] [Algebra (ZMod p) k]
    (a : k) : FiniteField.frobeniusAlgHom k (ArtinSchreier.CoverRing p a) =
      (ArtinSchreier.translate p a (.ofAdd (Algebra.trace (ZMod p) k a))).toAlgHom := by
  apply AdjoinRoot.algHom_ext
  simp only [FiniteField.coe_frobeniusAlgHom, AlgEquiv.toAlgHom_apply]
  rw [translate_root, @Module.card_eq_pow_finrank (ZMod p) k, ZMod.card, root_pow_pow,
    IsScalarTower.algebraMap_apply (ZMod p) k, FiniteField.algebraMap_trace_eq_sum_pow,
    Nat.card_zmod, AdjoinRoot.algebraMap_eq, map_sum]
  simp [map_pow]

omit [Fact p.Prime] in
/-- Reuse: the coordinate ring is the `AdjoinRoot` of Canon's `Polynomial.artinSchreier`. -/
theorem coverRing_eq_adjoinRoot {A : Type} [CommRing A] (a : A) :
    ArtinSchreier.CoverRing p a = AdjoinRoot (artinSchreier p a) := rfl

/-- Reuse: for `A = k[X]` the cover is Canon's `artinSchreierCovering k p α` of `𝔸¹_k`. -/
theorem cover_eq_artinSchreierCovering (k : Type) [Field k] [CharP k p] [Algebra (ZMod p) k]
    (α : k[X]) : cover p α = (artinSchreierCovering k p α).hom := rfl

/-- The coordinate ring `𝔽_p[T]/(T^p - T)` of the split Artin–Schreier cover of `Spec 𝔽_p`. -/
abbrev SplitRing : Type := ArtinSchreier.CoverRing p (0 : ZMod p)

theorem exists_coord (y : PrimeSpectrum (SplitRing p)) :
    ∃ c : ZMod p, AdjoinRoot.root _ - algebraMap (ZMod p) (SplitRing p) c ∈ y.asIdeal := by
  have h1 : (X ^ Fintype.card (ZMod p) - X : (ZMod p)[X]) = ∏ c : ZMod p, (X - C c) := by
    have hm : (X ^ Fintype.card (ZMod p) - X : (ZMod p)[X]).Monic :=
      monic_X_pow_sub (by rw [degree_X]; exact_mod_cast Fintype.one_lt_card)
    have := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm (by
      rw [FiniteField.roots_X_pow_card_sub_X,
        FiniteField.X_pow_card_sub_X_natDegree_eq _ Fintype.one_lt_card]; rfl)
    rw [FiniteField.roots_X_pow_card_sub_X] at this
    exact this.symm
  have h2 := congrArg (aeval (AdjoinRoot.root (artinSchreier p (0 : ZMod p)))) h1
  rw [map_prod] at h2
  simp only [map_sub, map_pow, aeval_X, aeval_C, ZMod.card] at h2
  have h3 : eval₂ (AdjoinRoot.of (artinSchreier p (0 : ZMod p))) (AdjoinRoot.root _)
      (X ^ p - X - C 0) = 0 := AdjoinRoot.eval₂_root _
  simp only [eval₂_sub, eval₂_X_pow, eval₂_X, map_zero, sub_zero] at h3
  have h4 : ∏ c : ZMod p, (AdjoinRoot.root (artinSchreier p (0 : ZMod p)) -
      algebraMap (ZMod p) (SplitRing p) c) ∈ y.asIdeal := by
    rw [← h2, h3]; exact y.asIdeal.zero_mem
  obtain ⟨c, -, hc⟩ := Ideal.IsPrime.prod_mem_iff.1 h4
  exact ⟨c, hc⟩

theorem coord_unique (y : PrimeSpectrum (SplitRing p)) {c c' : ZMod p}
    (hc : AdjoinRoot.root _ - algebraMap (ZMod p) (SplitRing p) c ∈ y.asIdeal)
    (hc' : AdjoinRoot.root _ - algebraMap (ZMod p) (SplitRing p) c' ∈ y.asIdeal) : c = c' := by
  by_contra hne
  have hmem : algebraMap (ZMod p) (SplitRing p) (c' - c) ∈ y.asIdeal := by
    convert y.asIdeal.sub_mem hc hc' using 1; rw [map_sub]; ring
  have hu : IsUnit (algebraMap (ZMod p) (SplitRing p) (c' - c)) :=
    (IsUnit.mk0 _ (sub_ne_zero.2 (Ne.symm hne))).map _
  exact y.isPrime.ne_top (y.asIdeal.eq_top_of_isUnit_mem hmem hu)

/-- The value `T(y) ∈ 𝔽_p` at a point `y` of the split cover. -/
def splitCoord (y : PrimeSpectrum (SplitRing p)) : ZMod p := (exists_coord p y).choose

theorem splitCoord_spec (y : PrimeSpectrum (SplitRing p)) :
    AdjoinRoot.root _ - algebraMap (ZMod p) (SplitRing p) (splitCoord p y) ∈ y.asIdeal :=
  (exists_coord p y).choose_spec

theorem isLocallyConstant_splitCoord : IsLocallyConstant (splitCoord p) := by
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro c
  have : splitCoord p ⁻¹' {c} = (⋃ c' ∈ ({c}ᶜ : Set (ZMod p)), PrimeSpectrum.zeroLocus
      {AdjoinRoot.root _ - algebraMap (ZMod p) (SplitRing p) c'})ᶜ := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
      PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff, SetLike.mem_coe, not_exists]
    constructor
    · rintro rfl c' hc' hmem; exact hc' (coord_unique p y hmem (splitCoord_spec p y))
    · intro h; by_contra hne; exact h _ hne (splitCoord_spec p y)
  rw [this]
  exact ((Set.toFinite _).isClosed_biUnion fun c' _ =>
    PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl

theorem splitCoord_deck (i : ZMod p) (y : PrimeSpectrum (SplitRing p)) :
    splitCoord p ((deck p (0 : ZMod p) i).base.hom y) = splitCoord p y + i := by
  refine coord_unique p _ (splitCoord_spec p _) ?_
  change _ ∈ Ideal.comap (ArtinSchreier.translate p (0 : ZMod p) (.ofAdd i)).toAlgHom.toRingHom
    y.asIdeal
  rw [Ideal.mem_comap]
  convert splitCoord_spec p y using 1
  rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgEquiv.toAlgHom_apply, map_sub,
    translate_root, AlgEquiv.commutes, map_add]; ring

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

/-- The projection `pr₂ : U ×_{𝔽_p} X ⟶ X` to the split cover. -/
abbrev splitProj (U : (Spec (.of (ZMod p))).Etale) :
    pullback U.hom (cover p (0 : ZMod p)) ⟶ Spec (.of (SplitRing p)) :=
  pullback.snd _ _

/-- The function `y ↦ ψ(j · T(pr₂ y)) • m` on `U ×_{𝔽_p} X`, `X` the split cover. -/
def splitSection (U : (Spec (.of (ZMod p))).Etale) (ψ : AddChar (ZMod p) R) (j : ZMod p) (m : M) :
    LocallyConstant ↥(pullback U.hom (cover p (0 : ZMod p))) M :=
  (LocallyConstant.comap (splitProj p U).base.hom
    ⟨splitCoord p, isLocallyConstant_splitCoord p⟩).map fun c => ψ (j * c) • m

/-- Sign: on the split cover, `y ↦ ψ(j T(y)) m` is a section of `e_{j,ψ}`: `σ_i^*` acts on
`e_{j,ψ}` by `ψ(j i)`, so `Tr(F_x^*, e_{j,ψ}) = ψ(j Tr Q(x))`. -/
theorem splitSection_mem_sections (U : (Spec (.of (ZMod p))).Etale) (ψ : AddChar (ZMod p) R)
    (j : ZMod p) (m : M) : splitSection p U ψ j m ∈ sections p (0 : ZMod p) ψ M j U := by
  simp only [sections, Submodule.mem_iInf, LinearMap.mem_eqLocus]
  intro i
  ext y
  have key : deckBaseChange p (0 : ZMod p) U i ≫ splitProj p U =
      splitProj p U ≫ deck p (0 : ZMod p) i := pullback.lift_snd _ _ _
  have hk := congrArg (fun g => g.base.hom y) key
  simp only [Scheme.Hom.comp_base, TopCat.hom_comp, ContinuousMap.comp_apply] at hk
  show ψ (j * splitCoord p ((splitProj p U).base.hom
      ((deckBaseChange p 0 U i).base.hom y))) • m = ψ (j * i) • ψ (j * splitCoord p
      ((splitProj p U).base.hom y)) • m
  have hd := splitCoord_deck p i ((splitProj p U).base.hom y)
  rw [hk]
  rw [hd]
  rw [mul_add, AddChar.map_add_eq_mul, ← smul_smul]
  exact smul_comm _ _ _

/-- Degenerate case `j = 0`: `e_{0,ψ}` is the constant sheaf, every constant is a section. -/
theorem const_mem_sections_zero {A : Type} [CommRing A] [Algebra (ZMod p) A] (a : A)
    (U : (Spec (.of A)).Etale) (ψ : AddChar (ZMod p) R) (m : M) :
    LocallyConstant.const _ m ∈ sections p a ψ M 0 U := by
  simp only [sections, Submodule.mem_iInf, LinearMap.mem_eqLocus]
  intro i
  ext y
  simp

/-- Non-instance: a constant `m` with `ψ(j i) m ≠ m` is not a section of `e_{j,ψ}` over any `U`
with `U ×_A X` nonempty. -/
theorem const_not_mem_sections {A : Type} [CommRing A] [Algebra (ZMod p) A] (a : A)
    (U : (Spec (.of A)).Etale) (ψ : AddChar (ZMod p) R) (j i : ZMod p) (m : M)
    (hm : ψ (j * i) • m ≠ m) (y : ↥(pullback U.hom (cover p a))) :
    LocallyConstant.const _ m ∉ sections p a ψ M j U := by
  simp only [sections, Submodule.mem_iInf, LinearMap.mem_eqLocus, not_forall]
  refine ⟨i, fun h => hm ?_⟩
  have := LocallyConstant.congr_fun h y
  simpa using this.symm

/-- `e_{j,ψ}` is the sheafification of the presheaf of `ψ(j ·)`-eigenfunctions on `U ×_A X`. -/
theorem eigensheaf_isSheafification {A : Type} [CommRing A] [Algebra (ZMod p) A] (a : A)
    (ψ : AddChar (ZMod p) R) (j : ZMod p) :
    ∃ η : presheaf p a ψ M j ⟶ (eigensheaf p a ψ M j).obj,
      ∀ G : Sheaf (Spec (.of A)).smallEtaleTopology (ModuleCat R),
        Function.Bijective fun g : eigensheaf p a ψ M j ⟶ G => η ≫ g.hom := by
  refine ⟨toSheafify _ _, fun G => ?_⟩
  exact ((sheafificationAdjunction _ _).homEquiv (presheaf p a ψ M j) G).bijective

/-- An endomorphism `g` of `X ×_k X` (`k = 𝔽_q`, `X = Spec B`) lying over the `q`-Frobenius
`F` of `X` on both factors is the absolute Frobenius of `Spec (B ⊗_k B)`: it fixes every point. -/
theorem base_frobenius_pullback (k : Type) [Field k] [Fintype k] {B : Type} [CommRing B]
    [Algebra k B]
    (g : pullback (Spec.map (CommRingCat.ofHom (algebraMap k B)))
      (Spec.map (CommRingCat.ofHom (algebraMap k B))) ⟶
      pullback (Spec.map (CommRingCat.ofHom (algebraMap k B)))
      (Spec.map (CommRingCat.ofHom (algebraMap k B))))
    (h1 : g ≫ pullback.fst _ _ = pullback.fst _ _ ≫
      Spec.map (CommRingCat.ofHom (FiniteField.frobeniusAlgHom k B).toRingHom))
    (h2 : g ≫ pullback.snd _ _ = pullback.snd _ _ ≫
      Spec.map (CommRingCat.ofHom (FiniteField.frobeniusAlgHom k B).toRingHom))
    (y : ↥(pullback (Spec.map (CommRingCat.ofHom (algebraMap k B)))
      (Spec.map (CommRingCat.ofHom (algebraMap k B))))) :
    g.base y = y := by
  set e := pullbackSpecIso k B B
  have hg : g = e.hom ≫ Spec.map (CommRingCat.ofHom
      (FiniteField.frobeniusAlgHom k (B ⊗[k] B)).toRingHom) ≫ e.inv := by
    apply pullback.hom_ext
    · rw [h1, Category.assoc, Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp,
        ← pullbackSpecIso_hom_fst k B B, Category.assoc, ← Spec.map_comp]
      congr 2
      ext b
      simp [Algebra.TensorProduct.tmul_pow]
    · rw [h2, Category.assoc, Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp,
        ← pullbackSpecIso_hom_snd k B B, Category.assoc, ← Spec.map_comp]
      congr 2
      ext b
      simp [Algebra.TensorProduct.tmul_pow]
  have hF (z : PrimeSpectrum (B ⊗[k] B)) : PrimeSpectrum.comap
      (FiniteField.frobeniusAlgHom k (B ⊗[k] B)).toRingHom z = z := by
    ext x
    simp [z.isPrime.pow_mem_iff_mem _ Fintype.card_pos]
  subst hg
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Spec.map_apply]
  erw [hF]
  rw [← Scheme.Hom.comp_apply, e.hom_inv_id]
  rfl

/-- Deligne's formula at the level of sections (Frobenius trace): over `A = k = 𝔽_q`, on the
splitting étale `U = X`, the `k`-linear `q`-Frobenius `φ` of `U` acts on the sections of
`e_{j,ψ}` over `U` by `ψ(-(j · Tr_{𝔽_q/𝔽_p} a))`; equivalently the geometric Frobenius `F_x^*`
acts on `e_{j,ψ}` by `ψ(j · Tr a)`. -/
theorem presheaf_map_frobenius (k : Type) [Field k] [Fintype k] [Algebra (ZMod p) k] (a : k)
    (ψ : AddChar (ZMod p) R) (j : ZMod p) [Etale (cover p a)]
    (φ : Scheme.Etale.mk (cover p a) ⟶ Scheme.Etale.mk (cover p a))
    (hφ : φ.left = Spec.map (CommRingCat.ofHom
      (FiniteField.frobeniusAlgHom k (ArtinSchreier.CoverRing p a)).toRingHom)) :
    (presheaf p a ψ M j).map φ.op = ψ (-(j * Algebra.trace (ZMod p) k a)) • 𝟙 _ := by
  set τ := Algebra.trace (ZMod p) k a
  have hdeck : deck p a τ = Spec.map (CommRingCat.ofHom
      (FiniteField.frobeniusAlgHom k (ArtinSchreier.CoverRing p a)).toRingHom) := by
    rw [deck, frobenius_eq_translate_trace]
  have h1 : (baseChangeMap p a φ ≫ deckBaseChange p a _ τ) ≫
      pullback.fst (Scheme.Etale.mk (cover p a)).hom (cover p a) =
      pullback.fst (Scheme.Etale.mk (cover p a)).hom (cover p a) ≫ φ.left := by
    rw [baseChangeMap, deckBaseChange, Category.assoc, pullback.lift_fst, Category.comp_id,
      pullback.lift_fst]
  have h2 : (baseChangeMap p a φ ≫ deckBaseChange p a _ τ) ≫
      pullback.snd (Scheme.Etale.mk (cover p a)).hom (cover p a) =
      pullback.snd (Scheme.Etale.mk (cover p a)).hom (cover p a) ≫ deck p a τ := by
    rw [baseChangeMap, deckBaseChange, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
      Category.comp_id]
  have hfix (y : ↥(pullback (cover p a) (cover p a))) :
      (deckBaseChange p a (Scheme.Etale.mk (cover p a)) τ).base
        ((baseChangeMap p a φ).base y) = y := by
    refine base_frobenius_pullback k (baseChangeMap p a φ ≫ deckBaseChange p a _ τ) ?_ ?_ y
    · exact h1.trans (by rw [hφ]; rfl)
    · exact h2.trans (by rw [hdeck]; rfl)
  ext s
  apply Subtype.ext
  ext y
  have hs := s.2
  simp only [sections, Submodule.mem_iInf, LinearMap.mem_eqLocus] at hs
  have h := LocallyConstant.congr_fun (hs τ) ((baseChangeMap p a φ).base y)
  simp only [LocallyConstant.comapₗ_apply_apply, LinearMap.smul_apply, LinearMap.id_coe, id_eq,
    LocallyConstant.coe_smul, Pi.smul_apply] at h
  erw [hfix y] at h
  change s.val ((baseChangeMap p a φ).base y) = ψ (-(j * τ)) • s.val y
  rw [h, smul_smul, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one, one_smul]

end ArtinSchreierSanity
