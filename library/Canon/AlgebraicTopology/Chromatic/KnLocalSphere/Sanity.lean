import Canon.AlgebraicTopology.Chromatic.KnLocalSphere
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Category.ModuleCat.Abelian

noncomputable section

open CategoryTheory Limits Opposite Pretriangulated FormalGroup

namespace KnLocalSphereSanity

/-- Frobenius of `𝔽_{p²}` is not the identity: `Gal(𝔽_{p²}/𝔽_p)` is not trivial. -/
theorem frobenius_galoisField_two_ne_id (p : ℕ) [hp : Fact p.Prime] :
    frobenius (GaloisField p 2) p ≠ RingHom.id _ := by
  intro hF
  classical
  have : Fintype (GaloisField p 2) := Fintype.ofFinite _
  have hne := FiniteField.X_pow_card_sub_X_ne_zero (GaloisField p 2) hp.out.one_lt
  have hroot : ∀ x : GaloisField p 2,
      x ∈ (Polynomial.X ^ p - Polynomial.X : Polynomial (GaloisField p 2)).roots := by
    intro x
    rw [Polynomial.mem_roots hne]
    have := RingHom.congr_fun hF x
    simp only [frobenius_def, RingHom.id_apply] at this
    simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      this, sub_self]
  have hle : Fintype.card (GaloisField p 2) ≤ p := by
    calc Fintype.card (GaloisField p 2) = (Finset.univ : Finset (GaloisField p 2)).card := rfl
      _ ≤ (Polynomial.X ^ p - Polynomial.X : Polynomial (GaloisField p 2)).roots.toFinset.card :=
          Finset.card_le_card (fun x _ => Multiset.mem_toFinset.2 (hroot x))
      _ ≤ (Polynomial.X ^ p - Polynomial.X : Polynomial (GaloisField p 2)).roots.card :=
          Multiset.toFinset_card_le _
      _ ≤ (Polynomial.X ^ p - Polynomial.X : Polynomial (GaloisField p 2)).natDegree :=
          Polynomial.card_roots' _
      _ = p := FiniteField.X_pow_card_sub_X_natDegree_eq _ hp.out.one_lt
  rw [Fintype.card_eq_nat_card, GaloisField.card p 2 (by norm_num)] at hle
  have h2 := hp.out.two_le
  nlinarith

/-- `Gal(𝔽_p/𝔽_p)` is trivial: every ring endomorphism of `𝔽_{p¹}` is the identity. -/
theorem galoisField_one_ringHom_eq_id (p : ℕ) [Fact p.Prime]
    (σ : GaloisField p 1 →+* GaloisField p 1) : σ = RingHom.id _ := by
  have : Fintype (GaloisField p 1) := Fintype.ofFinite _
  have hc : Fintype.card (ZMod p) = Fintype.card (GaloisField p 1) := by
    rw [ZMod.card p, Fintype.card_eq_nat_card, GaloisField.card p 1 one_ne_zero, pow_one]
  have hs : Function.Surjective (algebraMap (ZMod p) (GaloisField p 1)) :=
    ((Fintype.bijective_iff_injective_and_card (algebraMap (ZMod p) (GaloisField p 1))).mpr
      ⟨(algebraMap (ZMod p) (GaloisField p 1)).injective, hc⟩).2
  ext x
  obtain ⟨a, rfl⟩ := hs x
  exact RingHom.congr_fun (Subsingleton.elim (σ.comp (algebraMap (ZMod p) _))
    ((RingHom.id _).comp (algebraMap (ZMod p) _))) a

/-- In `O_{Dₙ}` (`n ≥ 1`), the `(0, 0)` entry of `p y` reduces to `0` in `𝔽_{pⁿ}`. -/
theorem constantCoeff_natCast_mul (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n)
    (y : hondaMaximalOrder p n) :
    WittVector.constantCoeff ((((p : hondaMaximalOrder p n) * y : hondaMaximalOrder p n) :
      Matrix (Fin n) (Fin n) (WittVector p (GaloisField p n))) ⟨0, hn⟩ ⟨0, hn⟩) = 0 := by
  rw [Subring.coe_mul, Subring.coe_natCast, ← nsmul_eq_mul, Matrix.smul_apply, map_nsmul,
    nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

section Resolution

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {G : Type*} [Group G]
  (hfp : (Subgroup G)ᵒᵖ ⥤ C)

omit [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- A spectrum isomorphic to a finite wedge of suspensions of `Eₙ^{hF}` is one. -/
theorem isFiniteFixedPointWedge_of_iso {X Y : C} (hX : IsFiniteFixedPointWedge hfp X)
    (e : X ≅ Y) : IsFiniteFixedPointWedge hfp Y := by
  obtain ⟨r, F, s, ι, hF, ⟨hc⟩⟩ := hX
  exact ⟨r, F, s, fun i => ι i ≫ e.hom, hF, ⟨hc.ofIsoColimit (Cofan.ext e fun _ => rfl)⟩⟩

omit [HasZeroObject C] [Pretriangulated C] in
/-- When every `Eₙ^{hF}` is zero, the finite wedges are exactly the zero objects (the
empty wedge is one; a nonzero spectrum is not). -/
theorem isFiniteFixedPointWedge_iff_isZero (h0 : ∀ F, IsZero (hfp.obj F)) {X : C} :
    IsFiniteFixedPointWedge hfp X ↔ IsZero X := by
  constructor
  · rintro ⟨r, F, s, ι, -, ⟨hc⟩⟩
    rw [IsZero.iff_id_eq_zero]
    exact Cofan.IsColimit.hom_ext hc _ _ fun i =>
      ((shiftFunctor C (s i)).map_isZero (h0 _)).eq_of_src _ _
  · intro hX
    exact ⟨0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      ⟨Cofan.IsColimit.mk _ (fun t => hX.to_ t.pt) (fun _ i => Fin.elim0 i)
        (fun _ _ _ => hX.eq_of_src _ _)⟩⟩

/-- Degenerate case `d = 0`: a finite resolution of length `0` of `S` exists exactly when `S` is
itself a finite wedge (`S ≅ X₀ ≅ E₀`). -/
theorem nonempty_finiteResolution_zero_iff {S : C} :
    Nonempty (FiniteResolution hfp S 0) ↔ IsFiniteFixedPointWedge hfp S := by
  constructor
  · rintro ⟨R⟩
    exact isFiniteFixedPointWedge_of_iso hfp (R.isWedge 0) (R.j₀ ≪≫ R.top)
  · intro hS
    exact ⟨{
      X := fun _ => S
      E := fun _ => S
      top := Iso.refl S
      j₀ := Iso.refl S
      j := fun k => Fin.elim0 k
      i := fun k => Fin.elim0 k
      ℓ := fun k => Fin.elim0 k
      distinguished := fun k => Fin.elim0 k
      isWedge := fun _ => hS }⟩

/-- (Barthel et al. (4.4), Example 5.5): a fiber sequence `S → A → B → ΣS` with `A`, `B`
finite wedges, such as `L_{K(1)}S⁰ → K^{hμ} --ψ-1--> K^{hμ}`, is a finite resolution of `S` of
length `1`, with `X₁ = S`, `X₀ = E₀ = A`, `E₁ = B`. -/
theorem finiteResolution_of_fiberSequence {S A B : C} (f : S ⟶ A) (g : A ⟶ B)
    (δ : B ⟶ S⟦(1 : ℤ)⟧) (hT : Triangle.mk f g δ ∈ distTriang C)
    (hA : IsFiniteFixedPointWedge hfp A) (hB : IsFiniteFixedPointWedge hfp B) :
    Nonempty (FiniteResolution hfp S 1) := by
  let j : ∀ k : Fin 1, (![A, B] k.succ)⟦-((k : ℕ) + 1 : ℤ)⟧ ⟶ ![A, S] k.succ := fun k =>
    Fin.cases (-δ⟦(-1 : ℤ)⟧' ≫ (shiftEquiv C (1 : ℤ)).unitIso.inv.app S)
      (fun i => Fin.elim0 i) k
  let im : ∀ k : Fin 1, ![A, S] k.succ ⟶ ![A, S] k.castSucc := fun k =>
    Fin.cases f (fun i => Fin.elim0 i) k
  let ℓ : ∀ k : Fin 1, ![A, S] k.castSucc ⟶ ((![A, B] k.succ)⟦-((k : ℕ) + 1 : ℤ)⟧)⟦(1 : ℤ)⟧ :=
    fun k => Fin.cases (g ≫ (shiftEquiv C (1 : ℤ)).counitIso.inv.app B) (fun i => Fin.elim0 i) k
  exact ⟨{
    X := ![A, S]
    E := ![A, B]
    top := Iso.refl S
    j₀ := Iso.refl A
    j := j
    i := im
    ℓ := ℓ
    distinguished := fun k => Fin.cases (inv_rot_of_distTriang _ hT) (fun i => Fin.elim0 i) k
    isWedge := fun k => Fin.cases hA (fun i => Fin.cases hB (fun i => Fin.elim0 i) i) k }⟩

/-- In a finite resolution consecutive maps compose to zero: `jₖ iₖ = 0` and `iₖ ℓₖ = 0`. -/
theorem FiniteResolution.comp_eq_zero {S : C} {d : ℕ} (R : FiniteResolution hfp S d)
    (k : Fin d) : R.j k ≫ R.i k = 0 ∧ R.i k ≫ R.ℓ k = 0 :=
  ⟨comp_distTriang_mor_zero₁₂ _ (R.distinguished k),
    comp_distTriang_mor_zero₂₃ _ (R.distinguished k)⟩

end Resolution

/-- `p ∈ p𝔤` and `1 ∉ p𝔤` in `O_{Dₙ}`, `n ≥ 1`. -/
theorem hondaLattice_one_test (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) :
    (p : hondaMaximalOrder p n) ∈ hondaLattice p n 1 ∧
      (1 : hondaMaximalOrder p n) ∉ hondaLattice p n 1 := by
  refine ⟨⟨1, by rw [pow_one, mul_one]⟩, ?_⟩
  rintro ⟨y, hy⟩
  have h := constantCoeff_natCast_mul p n hn y
  rw [← pow_one (p : hondaMaximalOrder p n), hy] at h
  simp at h

/-- Test (`p = 2`): `-1 ≡ 1` modulo `2`, so `-1 ∈ Sₙ¹`. -/
theorem neg_one_mem_hondaCongruenceSubgroup_two (n : ℕ) :
    (-1 : (hondaMaximalOrder 2 n)ˣ) ∈ hondaCongruenceSubgroup 2 n 1 :=
  ⟨-1, by rw [Units.val_neg, Units.val_one]; norm_num⟩

/-- Test (`p` odd, `n ≥ 1`): `-1 ≢ 1` modulo `p`, so `-1 ∉ Sₙ¹`. -/
theorem neg_one_not_mem_hondaCongruenceSubgroup (p : ℕ) [hp : Fact p.Prime] (n : ℕ)
    (hp2 : p ≠ 2) (hn : 0 < n) :
    (-1 : (hondaMaximalOrder p n)ˣ) ∉ hondaCongruenceSubgroup p n 1 := by
  rintro ⟨y, hy⟩
  have h := constantCoeff_natCast_mul p n hn y
  rw [← pow_one (p : hondaMaximalOrder p n), hy] at h
  rw [Units.val_neg, Units.val_one, AddSubgroupClass.coe_sub, Subring.coe_neg, Subring.coe_one,
    Matrix.sub_apply, Matrix.neg_apply, Matrix.one_apply_eq, map_sub, map_neg, map_one] at h
  have h2 : ((2 : ℕ) : GaloisField p n) = 0 := by push_cast; linear_combination -h
  have hdvd := (CharP.cast_eq_zero_iff (GaloisField p n) p 2).1 h2
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 hdvd)

section Spheres

variable (p : ℕ) [Fact p.Prime] (n : ℕ)
  {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasCoproductsOfShape ℕ C]

/-- The maps `φₘ : (Σ^∞₊BSₙ^m)^∧_p → S^{𝔾ₙ}` are compatible with the transfers:
`tr ≫ φₘ₊₁ = φₘ`. -/
theorem IsStabilizerSphere.transfer_comp {B : (Subgroup (hondaMaximalOrder p n)ˣ)ᵒᵖ ⥤ C}
    {Z : C} {φ : ∀ m, B.obj (op (hondaCongruenceSubgroup p n m)) ⟶ Z}
    (hZ : IsStabilizerSphere p n B Z φ) (m : ℕ) :
    B.map (homOfLE (hondaCongruenceSubgroup_succ_le p n m)).op ≫ φ (m + 1) = φ m := by
  obtain ⟨δ, hT⟩ := hZ
  have h0 : sequenceOneSubShift (X := fun k => B.obj (op (hondaCongruenceSubgroup p n k)))
      (fun k => B.map (homOfLE (hondaCongruenceSubgroup_succ_le p n k)).op) ≫ Sigma.desc φ = 0 :=
    comp_distTriang_mor_zero₁₂ _ hT
  have h1 := Sigma.ι (fun k => B.obj (op (hondaCongruenceSubgroup p n k))) m ≫= h0
  rw [← Category.assoc, ι_sequenceOneSubShift, Preadditive.sub_comp, Category.assoc,
    Sigma.ι_desc, Sigma.ι_desc, comp_zero, sub_eq_zero] at h1
  exact h1.symm

/-- Test (degenerate): if every `(Σ^∞₊BH)^∧_p` is zero, `Z` is `S^{𝔾ₙ}` exactly when `Z` is
zero. -/
theorem isStabilizerSphere_iff_isZero {B : (Subgroup (hondaMaximalOrder p n)ˣ)ᵒᵖ ⥤ C}
    (h0 : ∀ H, IsZero (B.obj H)) {Z : C} (φ : ∀ m, B.obj (op (hondaCongruenceSubgroup p n m)) ⟶ Z) :
    IsStabilizerSphere p n B Z φ ↔ IsZero Z := by
  have hS0 : IsZero (∐ fun m => B.obj (op (hondaCongruenceSubgroup p n m))) := by
    rw [IsZero.iff_id_eq_zero]
    exact Sigma.hom_ext _ _ fun m => (h0 _).eq_of_src _ _
  constructor
  · rintro ⟨δ, hT⟩
    exact Triangle.isZero₃_of_isZero₁₂ _ hT hS0 hS0
  · intro hZ
    exact ⟨0, isomorphic_distinguished _ (contractible_distinguished _) _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (hZ.iso (isZero_zero C))
        (hS0.eq_of_src _ _) (hS0.eq_of_src _ _) (hZ.eq_of_src _ _))⟩

/-- The maps `φₘ : (Σ^∞₊B(p^m𝔤))^∧_p → S^𝔤` are compatible with the transfers:
`tr ≫ φₘ₊₁ = φₘ`. -/
theorem IsAdjointSphere.transfer_comp {B : (AddSubgroup (hondaMaximalOrder p n))ᵒᵖ ⥤ C} {Z : C}
    {φ : ∀ m, B.obj (op (hondaLattice p n m)) ⟶ Z} (hZ : IsAdjointSphere p n B Z φ) (m : ℕ) :
    B.map (homOfLE (hondaLattice_succ_le p n m)).op ≫ φ (m + 1) = φ m := by
  obtain ⟨δ, hT⟩ := hZ
  have h0 : sequenceOneSubShift (X := fun k => B.obj (op (hondaLattice p n k)))
      (fun k => B.map (homOfLE (hondaLattice_succ_le p n k)).op) ≫ Sigma.desc φ = 0 :=
    comp_distTriang_mor_zero₁₂ _ hT
  have h1 := Sigma.ι (fun k => B.obj (op (hondaLattice p n k))) m ≫= h0
  rw [← Category.assoc, ι_sequenceOneSubShift, Preadditive.sub_comp, Category.assoc,
    Sigma.ι_desc, Sigma.ι_desc, comp_zero, sub_eq_zero] at h1
  exact h1.symm

/-- Test (degenerate): if every `(Σ^∞₊BL)^∧_p` is zero, `Z` is `S^𝔤` exactly when `Z` is zero. -/
theorem isAdjointSphere_iff_isZero {B : (AddSubgroup (hondaMaximalOrder p n))ᵒᵖ ⥤ C}
    (h0 : ∀ H, IsZero (B.obj H)) {Z : C} (φ : ∀ m, B.obj (op (hondaLattice p n m)) ⟶ Z) :
    IsAdjointSphere p n B Z φ ↔ IsZero Z := by
  have hS0 : IsZero (∐ fun m => B.obj (op (hondaLattice p n m))) := by
    rw [IsZero.iff_id_eq_zero]
    exact Sigma.hom_ext _ _ fun m => (h0 _).eq_of_src _ _
  constructor
  · rintro ⟨δ, hT⟩
    exact Triangle.isZero₃_of_isZero₁₂ _ hT hS0 hS0
  · intro hZ
    exact ⟨0, isomorphic_distinguished _ (contractible_distinguished _) _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (hZ.iso (isZero_zero C))
        (hS0.eq_of_src _ _) (hS0.eq_of_src _ _) (hZ.eq_of_src _ _))⟩

end Spheres

section RootOfUnity

variable (p : ℕ) [Fact p.Prime] {C : Type*} [Category* C]

/-- Test (height `1`): `Gal(𝔽_p/𝔽_p)` is trivial, so `S₁ = 𝔾₁`. -/
theorem smallSubgroup_one_eq_top {h : (FGL.honda p 1).toFormalGroup.HasHeight p 1} :
    MoravaStabilizer.smallSubgroup p 1 h = ⊤ :=
  eq_top_iff.2 fun _ _ => galoisField_one_ringHom_eq_id p _

/-- Non-instance (height `2`): a lift of Frobenius to `𝔾₂` is not in `S₂`. -/
theorem frobenius_not_mem_smallSubgroup {h : (FGL.honda p 2).toFormalGroup.HasHeight p 2}
    (g : MoravaStabilizer p 2 h) (hg : FG.Hom.ringHom g.hom = frobenius (GaloisField p 2) p) :
    g ∉ MoravaStabilizer.smallSubgroup p 2 h :=
  fun hs => frobenius_galoisField_two_ne_id p (hg.symm.trans hs)

/-- Test (height `1`): `μ_{p-1} ⊆ ℤ_p`, nothing is adjoined: `L_{K(1)}S⁰(ω) = Eₙ^{h𝔾₁}`. -/
theorem localSphereRootOfUnity_one {h : (FGL.honda p 1).toFormalGroup.HasHeight p 1}
    (hfp : (Subgroup (MoravaStabilizer p 1 h))ᵒᵖ ⥤ C) :
    MoravaStabilizer.localSphereRootOfUnity hfp = hfp.obj (op ⊤) := by
  rw [MoravaStabilizer.localSphereRootOfUnity, smallSubgroup_one_eq_top]

/-- Test (height `1`): the unit `L_{K(1)}S⁰ → L_{K(1)}S⁰(ω)` is an isomorphism. -/
theorem isIso_localSphereRootOfUnityUnit_one {h : (FGL.honda p 1).toFormalGroup.HasHeight p 1}
    (hfp : (Subgroup (MoravaStabilizer p 1 h))ᵒᵖ ⥤ C) :
    IsIso (MoravaStabilizer.localSphereRootOfUnityUnit hfp) := by
  have e : ∀ {H : Subgroup (MoravaStabilizer p 1 h)} (hH : H = ⊤),
      IsIso (hfp.map (homOfLE (le_top : H ≤ ⊤)).op) := by
    rintro H rfl
    rw [Subsingleton.elim (homOfLE (le_top : (⊤ : Subgroup (MoravaStabilizer p 1 h)) ≤ ⊤)) (𝟙 _),
      op_id, CategoryTheory.Functor.map_id]
    infer_instance
  exact e (smallSubgroup_one_eq_top p)

/-- The two Galois extensions compose to the unit
`L_{K(n)}S⁰ = Eₙ^{h𝔾ₙ} → Eₙ^{h1} = Eₙ`. -/
theorem localSphereRootOfUnityUnit_comp_toE {n : ℕ}
    {h : (FGL.honda p n).toFormalGroup.HasHeight p n}
    (hfp : (Subgroup (MoravaStabilizer p n h))ᵒᵖ ⥤ C) :
    MoravaStabilizer.localSphereRootOfUnityUnit hfp ≫
        MoravaStabilizer.localSphereRootOfUnityToE hfp =
      hfp.map (homOfLE (bot_le : (⊥ : Subgroup (MoravaStabilizer p n h)) ≤ ⊤)).op := by
  change hfp.map _ ≫ hfp.map _ = _
  rw [← CategoryTheory.Functor.map_comp]
  rfl

end RootOfUnity

section ResolutionData

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {G : Type*} [Group G]
  (hfp : (Subgroup G)ᵒᵖ ⥤ C)

/-- The finite resolution of length `1` of a fiber sequence `S → A → B → ΣS` with `A`, `B` finite
wedges (`X₁ = S`, `X₀ = E₀ = A`, `E₁ = B`), as data: the resolution behind
`finiteResolution_of_fiberSequence`.
Catalogue: ht-con-finite-resolution. -/
def finiteResolutionOfFiberSequence {S A B : C} (f : S ⟶ A) (g : A ⟶ B)
    (δ : B ⟶ S⟦(1 : ℤ)⟧) (hT : Triangle.mk f g δ ∈ distTriang C)
    (hA : IsFiniteFixedPointWedge hfp A) (hB : IsFiniteFixedPointWedge hfp B) :
    FiniteResolution hfp S 1 := by
  let j : ∀ k : Fin 1, (![A, B] k.succ)⟦-((k : ℕ) + 1 : ℤ)⟧ ⟶ ![A, S] k.succ := fun k =>
    Fin.cases (-δ⟦(-1 : ℤ)⟧' ≫ (shiftEquiv C (1 : ℤ)).unitIso.inv.app S)
      (fun i => Fin.elim0 i) k
  let im : ∀ k : Fin 1, ![A, S] k.succ ⟶ ![A, S] k.castSucc := fun k =>
    Fin.cases f (fun i => Fin.elim0 i) k
  let ℓ : ∀ k : Fin 1, ![A, S] k.castSucc ⟶ ((![A, B] k.succ)⟦-((k : ℕ) + 1 : ℤ)⟧)⟦(1 : ℤ)⟧ :=
    fun k => Fin.cases (g ≫ (shiftEquiv C (1 : ℤ)).counitIso.inv.app B) (fun i => Fin.elim0 i) k
  exact {
    X := ![A, S]
    E := ![A, B]
    top := Iso.refl S
    j₀ := Iso.refl A
    j := j
    i := im
    ℓ := ℓ
    distinguished := fun k => Fin.cases (inv_rot_of_distTriang _ hT) (fun i => Fin.elim0 i) k
    isWedge := fun k => Fin.cases hA (fun i => Fin.cases hB (fun i => Fin.elim0 i) i) k }

end ResolutionData

namespace KAbModel

/-- `K(Ab)`: cochain complexes of abelian groups up to homotopy (Mathlib's pretriangulation). -/
abbrev KAb : Type 1 := HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)

/-- `ℤ[0]` as a cochain complex. -/
def E' : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  (HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).obj (ModuleCat.of ℤ ℤ)

/-- `E = ℤ[0]` in `K(Ab)`. -/
def E : KAb := (HomotopyCategory.quotient _ _).obj E'

/-- `F ↦ E^{hF}`, constant at `E`, on the subgroups of `G = Multiplicative ℤ`. -/
def hfp : (Subgroup (Multiplicative ℤ))ᵒᵖ ⥤ KAb := (Functor.const _).obj E

/-- The Adams operation `ψ` acting on `E' = ℤ[0]` by `3`. -/
def ψ : E' ⟶ E' := (3 : ℤ) • 𝟙 E'

/-- `S = fib(ψ - 1 : E → E) = Cone(ψ - 1)⟦-1⟧`, the homotopy fixed points of `ψ` on `E`. -/
def S : KAb :=
  ((HomotopyCategory.quotient _ _).obj (CochainComplex.mappingCone (ψ - 𝟙 E')))⟦(-1 : ℤ)⟧

/-- `E` is a finite wedge: the single summand `E^{h⊥}⟦0⟧ ≅ E`. -/
theorem isFiniteFixedPointWedge_E : IsFiniteFixedPointWedge hfp E := by
  let ι₀ : (shiftFunctor KAb (0 : ℤ)).obj (hfp.obj (op ⊥)) ⟶ E :=
    (shiftFunctorZero KAb ℤ).hom.app E
  refine ⟨1, fun _ => ⊥, fun _ => 0, fun _ => ι₀, fun _ => inferInstance, ⟨Cofan.IsColimit.mk _
      (fun t => (shiftFunctorZero KAb ℤ).inv.app E ≫ t.inj 0) ?_ ?_⟩⟩
  · intro t i
    fin_cases i
    simp [ι₀, hfp]
  · intro t m hm
    rw [← hm 0]
    exact (Iso.inv_hom_id_app_assoc (shiftFunctorZero KAb ℤ) E m).symm

end KAbModel

/-- A finite resolution of length `1` of `S = fib(ψ - 1)` in `K(Ab)` (`ψ = 3` on `E = ℤ[0]`), by
the pieces `E₀ = E₁ = E`: the shape of Barthel et al. (4.4),
`L_{K(1)}S⁰ → K^{hμ} --ψ-1--> K^{hμ}`.
`E` is not zero (`H⁰(E) ≅ ℤ`), so this is not the padding by empty wedges.
Catalogue: ht-con-finite-resolution. -/
def finiteResolution_prepWitness : FiniteResolution KAbModel.hfp KAbModel.S 1 :=
  finiteResolutionOfFiberSequence KAbModel.hfp _ _ _
    (inv_rot_of_distTriang _
      (HomotopyCategory.mappingCone_triangleh_distinguished (KAbModel.ψ - 𝟙 KAbModel.E')))
    KAbModel.isFiniteFixedPointWedge_E KAbModel.isFiniteFixedPointWedge_E

/-- Non-degeneracy of `finiteResolution_prepWitness`: its piece `E₁ = ℤ[0]` is not zero (its `H⁰`
is `ℤ`), so the resolution is not built from empty wedges.
Catalogue: ht-con-finite-resolution. -/
theorem not_isZero_finiteResolution_prepWitness_E_one :
    ¬ IsZero (finiteResolution_prepWitness.E 1) := by
  show ¬ IsZero KAbModel.E
  intro h
  have h₁ :=
    (HomotopyCategory.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).map_isZero h
  have h₂ : IsZero (ModuleCat.of ℤ ℤ) :=
    (h₁.of_iso ((HomotopyCategory.homologyFunctorFactors (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)
      0).app KAbModel.E').symm).of_iso
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 (ModuleCat.of ℤ ℤ)).symm
  have := congrArg (fun f => ModuleCat.Hom.hom f (1 : ℤ)) (h₂.eq_of_src (𝟙 _) 0)
  simp at this

end KnLocalSphereSanity
