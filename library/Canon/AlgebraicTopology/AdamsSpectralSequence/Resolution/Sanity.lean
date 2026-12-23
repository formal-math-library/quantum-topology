import Canon.AlgebraicTopology.AdamsSpectralSequence.Resolution
import Mathlib.Algebra.Category.Grp.Zero

universe w v u

open CategoryTheory Limits Opposite MonoidalCategory Simplicial Pretriangulated

noncomputable section

namespace SSet.SymmetricSpectrum.OrdinarySetting

variable {T : Type w} [Category.{v} T] [Preadditive T] [MonoidalCategory T]
  [MonoidalPreadditive T] [SymmetricCategory T] {p : ℕ} [Fact p.Prime]
  {S : OrdinarySetting T (ZMod p)} {X : T} (Y : S.CobarResolution X)

/-- `E₁^{0,t} = π_t(HF_p ∧ X) = H_t(X; F_p)`: the zeroth term of the cobar complex is mod-`p`
homology of `X` in degree `t`.
Catalogue: ht-con-adams-resolution-cobar-triple-resolution-by-hfp. -/
theorem e1_zero_iso_homology (t : ℤ) :
    Nonempty ((CobarResolution.e1 Y t).X 0 ≅ AddCommGrpCat.of (S.homology X t)) :=
  ⟨(preadditiveCoyoneda.obj (op (S.sphere t))).mapIso (Y.iso 0)⟩

/-- `E₁^{1,t} = π_t(HF_p ∧ HF_p ∧ X) = H_t(HF_p ∧ X; F_p)`: internal degree `t`, not `t − 1`.
Catalogue: ht-con-adams-resolution-cobar-triple-resolution-by-hfp. -/
theorem e1_one_iso_homology (t : ℤ) :
    Nonempty ((CobarResolution.e1 Y t).X 1 ≅
      AddCommGrpCat.of (S.homology (S.coeffSpectrum ⊗ X) t)) :=
  ⟨(preadditiveCoyoneda.obj (op (S.sphere t))).mapIso (Y.iso 1)⟩

/-- The Hurewicz image of `x ∈ π_t X` in `E₁^{0,t}` is a `d₁`-cocycle: `d⁰ = d¹` after the
augmentation `X → HF_p ∧ X`.
Catalogue: ht-con-adams-resolution-cobar-triple-resolution-by-hfp. -/
theorem e1_d_hurewicz (t : ℤ) (x : S.sphere t ⟶ X) :
    ((CobarResolution.e1 Y t).d 0 1).hom (x ≫ Y.augmentation) = 0 := by
  have h1 : Y.augmentation = Y.isoLeft.inv ≫ Y.toAugmented.hom.app ⦋0⦌ := by
    rw [Y.hom_eq, Monad.CosimplicialResolution.augmentation, Iso.inv_hom_id_assoc]
  have h2 : 𝟙 _ ≫ Y.toAugmented.hom.app ⦋0 + 1⦌ =
      Y.toAugmented.hom.app ⦋0⦌ ≫ Y.toAugmented.right.map (SimplexCategory.δ (0 : Fin 2)) :=
    Y.toAugmented.hom.naturality (SimplexCategory.δ (0 : Fin 2))
  have h3 : 𝟙 _ ≫ Y.toAugmented.hom.app ⦋0 + 1⦌ =
      Y.toAugmented.hom.app ⦋0⦌ ≫ Y.toAugmented.right.map (SimplexCategory.δ (1 : Fin 2)) :=
    Y.toAugmented.hom.naturality (SimplexCategory.δ (1 : Fin 2))
  have key : Y.augmentation ≫ Y.toAugmented.right.map (SimplexCategory.δ (0 : Fin 2)) =
      Y.augmentation ≫ Y.toAugmented.right.map (SimplexCategory.δ (1 : Fin 2)) := by
    rw [h1, Category.assoc, Category.assoc, ← h2, ← h3]
  have key' : ((preadditiveCoyoneda.obj (op (S.sphere t))).map
      (Y.toAugmented.right.map (SimplexCategory.δ (0 : Fin 2)))).hom (x ≫ Y.augmentation) =
      ((preadditiveCoyoneda.obj (op (S.sphere t))).map
        (Y.toAugmented.right.map (SimplexCategory.δ (1 : Fin 2)))).hom (x ≫ Y.augmentation) := by
    change (x ≫ Y.augmentation) ≫ _ = (x ≫ Y.augmentation) ≫ _
    rw [Category.assoc, Category.assoc, key]
  have hd : (CobarResolution.e1 Y t).d 0 1 = AlgebraicTopology.AlternatingCofaceMapComplex.objD
      (Y.toAugmented.right ⋙ preadditiveCoyoneda.obj (op (S.sphere t))) 0 :=
    CochainComplex.of_d
      (fun n => (Y.toAugmented.right ⋙ preadditiveCoyoneda.obj (op (S.sphere t))).obj ⦋n⦌)
      (AlgebraicTopology.AlternatingCofaceMapComplex.objD _) 0
  rw [hd]
  change (∑ i : Fin 2, ((-1 : ℤ) ^ (i : ℕ)) • (preadditiveCoyoneda.obj (op (S.sphere t))).map
    (Y.toAugmented.right.map (SimplexCategory.δ i))).hom (x ≫ Y.augmentation) = 0
  rw [Fin.sum_univ_two]
  change ((-1 : ℤ) ^ ((0 : Fin 2) : ℕ)) • ((preadditiveCoyoneda.obj (op (S.sphere t))).map
      (Y.toAugmented.right.map (SimplexCategory.δ (0 : Fin 2)))).hom (x ≫ Y.augmentation) +
    ((-1 : ℤ) ^ ((1 : Fin 2) : ℕ)) • ((preadditiveCoyoneda.obj (op (S.sphere t))).map
      (Y.toAugmented.right.map (SimplexCategory.δ (1 : Fin 2)))).hom (x ≫ Y.augmentation) = 0
  rw [key']
  simp only [Nat.reduceAdd, Int.reduceNeg, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
    pow_zero, one_smul, Nat.mod_succ, pow_one, neg_smul, add_neg_cancel]

omit [Fact p.Prime] in
/-- `H^{⊗n} ⊗ Y` is zero when `Y` is (`H ⊗ 0 ≅ 0` in a monoidal preadditive category).
Catalogue: ht-con-adams-resolution-cobar-triple-resolution-by-hfp. -/
theorem isZero_powObj_tensorLeftMonad (n : ℕ) {Z : T} (hZ : IsZero Z) :
    IsZero ((MonObj.tensorLeftMonad S.coeffSpectrum).powObj Z n) := by
  induction n with
  | zero => exact hZ
  | succ n ih => exact Functor.map_isZero (tensorLeft S.coeffSpectrum) ih

/-- Degenerate case: the cobar `E₁`-term of `X = 0` vanishes, `E₁^{s,t} = π_t(H^{(s+1)} ∧ 0) = 0`.
Catalogue: ht-con-adams-resolution-cobar-triple-resolution-by-hfp. -/
theorem e1_isZero_of_isZero (hX : IsZero X) (s : ℕ) (t : ℤ) :
    IsZero ((CobarResolution.e1 Y t).X s) := by
  have hZ : IsZero (Y.toAugmented.right.obj ⦋s⦌) :=
    IsZero.of_iso (isZero_powObj_tensorLeftMonad (s + 1) hX) (Y.iso s)
  have : Subsingleton ((CobarResolution.e1 Y t).X s : Type v) :=
    ⟨fun f g => hZ.eq_of_tgt (C := T) f g⟩
  exact AddCommGrpCat.isZero_of_subsingleton _

end SSet.SymmetricSpectrum.OrdinarySetting

namespace CategoryTheory.Pretriangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]

/-- In a minimal Adams resolution every class `x ∈ E₁^{s,n}` (`s ≥ 0`) is a `d₁`-cycle: `k x` lies
in the image of `i`, i.e. `x ∈ Z₂`, so `E₁` survives to `E₂`.
Catalogue: ht-con-adams-resolution-adams-tower. -/
theorem AdamsResolution.IsMinimal.mem_cycles_two {p : ℕ} [Fact p.Prime] {H X : C}
    {A : AdamsResolution p H X} (hA : A.IsMinimal) (s n : ℤ) (hs : 0 ≤ s)
    (x : (A.exactCouple (preadditiveCoyoneda.obj (op (𝟙_ C)))).E s n) :
    x ∈ ((A.exactCouple (preadditiveCoyoneda.obj (op (𝟙_ C)))).imageIter 1 (s + 1) (n + 1)).comap
      ((A.exactCouple (preadditiveCoyoneda.obj (op (𝟙_ C)))).k s (s + 1) rfl n (n + 1)
        rfl).hom := by
  simp only [AddSubgroup.mem_comap, ExactCouple.imageIter, AddSubgroup.mem_map,
    AddSubgroup.mem_top, true_and]
  have h : ((A.exactCouple (preadditiveCoyoneda.obj (op (𝟙_ C)))).j (s + 1) (n + 1)).hom
      (((A.exactCouple (preadditiveCoyoneda.obj (op (𝟙_ C)))).k s (s + 1) rfl n (n + 1) rfl).hom
        x) = 0 := by
    change ((A.exactCouple (preadditiveCoyoneda.obj (op (𝟙_ C)))).k s (s + 1) rfl n (n + 1) rfl ≫
      (A.exactCouple (preadditiveCoyoneda.obj (op (𝟙_ C)))).j (s + 1) (n + 1)).hom x = 0
    rw [hA s n hs]
    rfl
  exact (ShortComplex.ab_exact_iff _).1
    ((A.exactCouple (preadditiveCoyoneda.obj (op (𝟙_ C)))).exact_i_j (s + 1) (s + 1 + 1) rfl
      (n + 1)) _ h

/-- Degenerate case: an Adams resolution whose cofibres `K_s` vanish for `s ≥ 0` is minimal
(`E₁^{s,*} = π_*(K_s) = 0`, so `d₁ = 0` on it).
Catalogue: ht-con-adams-resolution-adams-tower. -/
theorem AdamsResolution.isMinimal_of_isZero_K {p : ℕ} [Fact p.Prime] {H X : C}
    (A : AdamsResolution p H X) (hK : ∀ s : ℤ, 0 ≤ s → IsZero (A.K s)) : A.IsMinimal := by
  intro s n hs
  have hE : IsZero ((A.exactCouple (preadditiveCoyoneda.obj (op (𝟙_ C)))).E s n) :=
    Functor.map_isZero ((preadditiveCoyoneda.obj (op (𝟙_ C))).shift n) (hK s hs)
  exact hE.eq_of_src _ _

/-- Quotients `Z ⧸ B` and `Z' ⧸ B'` of equal subgroups are isomorphic.
Catalogue: ht-con-adams-resolution-adams-tower. -/
theorem nonempty_iso_quotient_of_eq {G : Type v} [AddCommGroup G] {Z Z' B B' : AddSubgroup G}
    (hZ : Z = Z') (hB : B = B') :
    Nonempty (AddCommGrpCat.of (Z ⧸ B.addSubgroupOf Z) ≅
      AddCommGrpCat.of (Z' ⧸ B'.addSubgroupOf Z')) := by
  subst hZ hB
  exact ⟨Iso.refl _⟩

/-- A minimal Adams resolution has `E₂^{s,t} ≅ E₁^{s,t}` on Basic's pages for `s ≥ 0`: `d₁` vanishes
out of `E₁^{s,*}` (minimality at `s`) and into it (minimality at `s − 1`, or `Y₀ ≅ Y₋₁` at `s = 0`).
Catalogue: ht-con-adams-resolution-adams-tower. -/
theorem AdamsResolution.IsMinimal.page_two_iso {p : ℕ} [Fact p.Prime] {H X : C}
    {A : AdamsResolution p H X} (hA : A.IsMinimal) (s t : ℤ) (hs : 0 ≤ s) :
    Nonempty (A.page 2 s t ≅ A.page 1 s t) := by
  set E := A.exactCouple (preadditiveCoyoneda.obj (op (𝟙_ C))) with hE
  have hmin : ∀ s₀ s₁ (h : s₀ + 1 = s₁) n₀ n₁ (h' : n₀ + 1 = n₁), 0 ≤ s₀ →
      E.k s₀ s₁ h n₀ n₁ h' ≫ E.j s₁ n₁ = 0 := by
    rintro s₀ _ rfl n₀ _ rfl h0
    exact hA s₀ n₀ h0
  have hZ2 : (E.imageIter (2 : ℕ+).natPred (s + 1) (s - t + 1)).comap
      (E.k s (s + 1) rfl (s - t) (s - t + 1) rfl).hom = ⊤ :=
    eq_top_iff.2 fun x _ => hA.mem_cycles_two s (s - t) hs x
  have hZ1 : (E.imageIter (1 : ℕ+).natPred (s + 1) (s - t + 1)).comap
      (E.k s (s + 1) rfl (s - t) (s - t + 1) rfl).hom = ⊤ :=
    eq_top_iff.2 fun _ _ => AddSubgroup.mem_top _
  have hB1 : (E.kernelIter (1 : ℕ+).natPred s (s - t)).map (E.j s (s - t)).hom = ⊥ :=
    AddSubgroup.map_bot _
  have hB2 : (E.kernelIter (2 : ℕ+).natPred s (s - t)).map (E.j s (s - t)).hom = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨x, hx, rfl⟩
    change (E.i (s - 1) s (by omega) (s - t)).hom x ∈ (⊥ : AddSubgroup _) at hx
    rw [AddSubgroup.mem_bot] at hx ⊢
    rcases eq_or_lt_of_le hs with h0 | hpos
    · have : IsIso (A.a (s - 1) s (by omega)) := A.isIso_of_neg (s - 1) s (by omega) (by omega)
      have hi : Function.Injective (E.i (s - 1) s (by omega) (s - t)).hom :=
        (AddCommGrpCat.mono_iff_injective _).1
          (inferInstanceAs (Mono (((preadditiveCoyoneda.obj (op (𝟙_ C))).shift (s - t)).map
            (A.a (s - 1) s (by omega)))))
      rw [hi (hx.trans (map_zero _).symm), map_zero]
    · obtain ⟨y, rfl⟩ := (ShortComplex.ab_exact_iff _).1
        (E.exact_k_i (s - 1) s (by omega) (s - t - 1) (s - t) (by omega)) x hx
      exact congrArg (fun f => f.hom y)
        (hmin (s - 1) s (by omega) (s - t - 1) (s - t) (by omega) (by omega))
  exact nonempty_iso_quotient_of_eq (hZ2.trans hZ1.symm) (hB2.trans hB1.symm)

/-- Used for `cover_succ_homology_eq_zero`: the maps `Y_{s+1} → Y_s` of an Adams resolution
(`s ≥ 0`) are zero in mod-`p` homology `π_*(HF_p ∧ −)`.
Catalogue: ht-con-adams-resolution-adams-tower. -/
theorem AdamsResolution.homology_a_eq_zero [MonoidalPreadditive C] {p : ℕ} [Fact p.Prime]
    {H X : C} (A : AdamsResolution p H X) (s : ℤ) (hs : 0 ≤ s) (n : ℤ)
    (g : 𝟙_ C ⟶ (H ⊗ A.Y (s + 1))⟦n⟧) : g ≫ (H ◁ A.a s (s + 1) rfl)⟦n⟧' = 0 := by
  have hab : A.a s (s + 1) rfl ≫ A.b s = 0 :=
    comp_distTriang_mor_zero₁₂ _ (A.distinguished s (s + 1) rfl)
  apply A.monic s hs n
  rw [Category.assoc, ← Functor.map_comp, ← MonoidalCategory.whiskerLeft_comp, hab,
    MonoidalPreadditive.whiskerLeft_zero, Functor.map_zero, Limits.comp_zero]

end CategoryTheory.Pretriangulated

namespace ConnectiveKTheory.AdamsTower

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  {K : ConnectiveKTheory} {S : SymmetricSpectrum.HomotopySetting.{w} OrthogonalSpectrum.{0}}
  {γ : OrthogonalSpectrum.{0} ⥤ C} [γ.IsLocalization S.stableEquivalence]
  {sphereIso : γ.obj S.sphere ≅ 𝟙_ C} {suspIso : S.susp ⋙ γ ≅ γ ⋙ shiftFunctor C (1 : ℤ)} {H : C}

/-- `ku₀ = ku`: the `0`-th Adams cover is `ku` itself.
Catalogue: ht-def-the-adams-cover-ku-sigma-of-ku. -/
theorem cover_zero (A : K.AdamsTower S γ sphereIso suspIso H) :
    Nonempty (A.cover 0 ≅ γ.obj K.toMatrixGroupRingSpectrum.toMatrixGroupSpectrum) :=
  ⟨A.resolution.base⟩

/-- `ku_{σ+1} → ku_σ` is zero in mod-2 homology (`ku_{σ+1}` has Adams filtration one over `ku_σ`).
Catalogue: ht-def-the-adams-cover-ku-sigma-of-ku. -/
theorem cover_succ_homology_eq_zero [MonoidalPreadditive C]
    (A : K.AdamsTower S γ sphereIso suspIso H) (σ : ℕ) (n : ℤ)
    (g : 𝟙_ C ⟶ (H ⊗ A.cover (σ + 1))⟦n⟧) :
    g ≫ (H ◁ A.resolution.a σ (σ + 1) rfl)⟦n⟧' = 0 :=
  A.resolution.homology_a_eq_zero σ (Int.natCast_nonneg σ) n g

/-- Every class of `E₁^{s,n}` (`s ≥ 0`) of the Adams tower of `ku` is a `d₁`-cycle (`E₁ = E₂`).
Catalogue: ht-con-adams-resolution-adams-tower. -/
theorem mem_cycles_two (A : K.AdamsTower S γ sphereIso suspIso H) (s n : ℤ) (hs : 0 ≤ s)
    (x : (A.resolution.exactCouple (preadditiveCoyoneda.obj (op (𝟙_ C)))).E s n) :
    x ∈ ((A.resolution.exactCouple (preadditiveCoyoneda.obj (op (𝟙_ C)))).imageIter 1 (s + 1)
      (n + 1)).comap ((A.resolution.exactCouple (preadditiveCoyoneda.obj (op (𝟙_ C)))).k s
        (s + 1) rfl n (n + 1) rfl).hom :=
  A.isMinimal.mem_cycles_two s n hs x

/-- The Adams tower of `ku` is a mod-2 resolution: its unit `𝕊 → H` has order 2 (`H = HF₂`).
Catalogue: ht-con-adams-resolution-adams-tower. -/
theorem two_smul_unitH (A : K.AdamsTower S γ sphereIso suspIso H) :
    2 • A.resolution.unitH = 0 :=
  A.resolution.p_smul_unitH

/-- Degenerate case: there is no Adams tower of `ku` relative to a zero object `H`.
Catalogue: ht-con-adams-resolution-adams-tower. -/
theorem isEmpty_of_isZero (hH : IsZero H) : IsEmpty (K.AdamsTower S γ sphereIso suspIso H) :=
  ⟨fun A => A.resolution.unitH_ne_zero (hH.eq_of_tgt _ _)⟩

end ConnectiveKTheory.AdamsTower

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ] {H : C}

/-- `χ(Sq⁰) = 1`: the conjugate of `Sq⁰` is the identity (`H ≅ H[0]`).
Catalogue: ht-con-the-map-p-ko-wedge-of-shifted-integral-eilenberg-maclane-spe. -/
theorem conjugateOfSq_zero (sq : ∀ n : ℕ, H ⟶ H⟦(n : ℤ)⟧) :
    conjugateOfSq sq 0 = (shiftFunctorZero C ℤ).inv.app H := by
  rw [conjugateOfSq.eq_1]

omit [Preadditive C] in
/-- `H[j] ≅ H[j][0]`, the isomorphism `H[j + 0] ≅ H[j][0]`, is the inverse of `[0] ≅ 𝟭`.
Catalogue: ht-con-the-map-p-ko-wedge-of-shifted-integral-eilenberg-maclane-spe. -/
theorem shiftFunctorAdd'_add_zero_inv_app_eq (j : ℤ) :
    (shiftFunctorAdd' C j 0 j (add_zero j)).inv.app H =
      (shiftFunctorZero C ℤ).hom.app (H⟦j⟧) := by
  rw [← cancel_epi ((shiftFunctorAdd' C j 0 j (add_zero j)).hom.app H), Iso.hom_inv_id_app,
    shiftFunctorAdd'_add_zero_hom_app, Iso.inv_hom_id_app]
  rfl

/-- The top term `χ(Sq⁰) Sqʲ` of the recursion is `Sqʲ` (through `H[j][0] ≅ H[j]`).
Catalogue: ht-con-the-map-p-ko-wedge-of-shifted-integral-eilenberg-maclane-spe. -/
theorem conjugateOfSq_zero_comp (sq : ∀ n : ℕ, H ⟶ H⟦(n : ℤ)⟧) (j : ℕ) :
    conjugateOfSq sq 0 ≫ (sq j)⟦(0 : ℤ)⟧' ≫
      (shiftFunctorAdd' C (j : ℤ) 0 j (add_zero _)).inv.app H = sq j := by
  rw [shiftFunctorAdd'_add_zero_inv_app_eq, conjugateOfSq_zero,
    (shiftFunctorZero C ℤ).hom.naturality (sq j)]
  exact Iso.inv_hom_id_app_assoc _ _ _

/-- `χ(Sq¹) = −Sq¹` (`= Sq¹` mod 2): the conjugate is not `Sq` itself up to sign.
Catalogue: ht-con-the-map-p-ko-wedge-of-shifted-integral-eilenberg-maclane-spe. -/
theorem conjugateOfSq_one (sq : ∀ n : ℕ, H ⟶ H⟦(n : ℤ)⟧) : conjugateOfSq sq 1 = -sq 1 := by
  rw [conjugateOfSq.eq_2, Fin.sum_univ_one]
  exact congrArg Neg.neg (conjugateOfSq_zero_comp sq 1)

/-- `χ(Sq²) = Sq¹Sq¹ − Sq²` (`Sq¹` first, then `Sq¹`, through `H[1][1] ≅ H[2]`): the recursion
`Sq² + Sq¹χ(Sq¹) + χ(Sq²) = 0` with both terms, in the right order and with the right signs.
Catalogue: ht-con-the-map-p-ko-wedge-of-shifted-integral-eilenberg-maclane-spe. -/
theorem conjugateOfSq_two (sq : ∀ n : ℕ, H ⟶ H⟦(n : ℤ)⟧) :
    conjugateOfSq sq 2 =
      sq 1 ≫ (sq 1)⟦(1 : ℤ)⟧' ≫ (shiftFunctorAdd' C (1 : ℤ) 1 2 (by norm_num)).inv.app H -
        sq 2 := by
  rw [conjugateOfSq.eq_2, Fin.sum_univ_two]
  change -(conjugateOfSq sq 1 ≫ (sq 1)⟦(1 : ℤ)⟧' ≫
      (shiftFunctorAdd' C (1 : ℤ) 1 2 (by norm_num)).inv.app H +
    conjugateOfSq sq 0 ≫ (sq 2)⟦(0 : ℤ)⟧' ≫
      (shiftFunctorAdd' C ((2 : ℕ) : ℤ) 0 (2 : ℕ) (add_zero _)).inv.app H) = _
  rw [conjugateOfSq_zero_comp, conjugateOfSq_one, Preadditive.neg_comp, neg_add, neg_neg,
    sub_eq_add_neg]

/-- Degenerate case: the conjugates of the zero family vanish in positive degrees.
Catalogue: ht-con-the-map-p-ko-wedge-of-shifted-integral-eilenberg-maclane-spe. -/
theorem conjugateOfSq_zero_family (n : ℕ) :
    conjugateOfSq (fun k => (0 : H ⟶ H⟦(k : ℤ)⟧)) (n + 1) = 0 := by
  rw [conjugateOfSq.eq_2]
  simp only [Int.natCast_add, Int.cast_ofNat_Int, Functor.map_zero, zero_comp, comp_zero,
    Finset.sum_const_zero, neg_zero]

end CategoryTheory

