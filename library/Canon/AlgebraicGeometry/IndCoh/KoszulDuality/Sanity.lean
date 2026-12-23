import Canon.AlgebraicGeometry.IndCoh.KoszulDuality
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.RingTheory.Finiteness.Prod

open CategoryTheory TensorProduct

namespace ExteriorAlgebra.DGModule

section General

variable {R : Type} [CommRing R] {W : Type} [AddCommGroup W] [Module R W] {κ : Type} [Fintype κ]
  (b : Module.Basis κ R W)

/-- The augmentation module is bounded below. -/
theorem augmentation_isBoundedBelow : (augmentation (R := R) (W := W)).IsBoundedBelow :=
  ⟨0, fun _ hn => if_neg hn.ne⟩

/-- `End(0) = Sym(W^*[-2])`: the Koszul dual of the augmentation module has zero differential. -/
theorem koszulDual_augmentation_d : ((augmentation (R := R) (W := W)).koszulDual b).d = 0 := by
  refine AlgebraTensorModule.ext fun s m => ?_
  simp [koszulDual, augmentation, algebraMapInv]

/-- The generators `W^*` of `End(0) = Sym(W^*[-2])` sit in cohomological degree `2`. -/
theorem koszulDual_augmentation_gen_mem (φ : Module.Dual R W) :
    SymmetricAlgebra.ι R _ φ ⊗ₜ[R] (1 : R) ∈
      ((augmentation (R := R) (W := W)).koszulDual b).grade 2 :=
  Submodule.subset_span ⟨1, _, 1, by simp, by
    simp [augmentation], rfl⟩

/-- With no generators (`W = 0`) the Koszul dual is `M` itself, base-changed. -/
theorem koszulDual_of_isEmpty [IsEmpty κ] {M : Type} [AddCommGroup M] [Module R M]
    (A : DGModule R W M) : (A.koszulDual b).d = AlgebraTensorModule.map LinearMap.id A.d := by
  simp [koszulDual]

/-- Koszul duality preserves identities. -/
theorem koszulDualMap_id {M : Type} [AddCommGroup M] [Module R M] (A : DGModule R W M) :
    (koszulDualMap b (Hom.id A)).toLinearMap = LinearMap.id := by
  refine AlgebraTensorModule.ext fun s m => ?_
  simp [koszulDualMap, Hom.id]

/-- Koszul duality preserves composition. -/
theorem koszulDualMap_comp {M M' M'' : Type} [AddCommGroup M] [Module R M] [AddCommGroup M']
    [Module R M'] [AddCommGroup M''] [Module R M''] {A : DGModule R W M} {A' : DGModule R W M'}
    {A'' : DGModule R W M''} (g : A'.Hom A'') (f : A.Hom A') :
    (koszulDualMap b (g.comp f)).toLinearMap =
      (koszulDualMap b g).toLinearMap ∘ₗ (koszulDualMap b f).toLinearMap := by
  refine AlgebraTensorModule.ext fun s m => ?_
  simp [koszulDualMap, Hom.comp]

/-- Every prime is in the singular support of `0`: `End(0) = Sym(W^*)` has full support. -/
theorem singularSupport_augmentation :
    (augmentation (R := R) (W := W)).singularSupport b augmentation_isBoundedBelow = Set.univ := by
  refine Set.eq_univ_of_forall fun p => (Module.mem_support_iff_exists_annihilator).2
    ⟨Submodule.Quotient.mk ⟨1 ⊗ₜ 1, by simp [koszulDual_augmentation_d]⟩, fun s hs => ?_⟩
  rw [Submodule.mem_annihilator_span_singleton, ← Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hs
  obtain ⟨y, hy⟩ := hs
  have h0 : ((augmentation (R := R) (W := W)).koszulDual b).d y = 0 := by
    rw [koszulDual_augmentation_d]; rfl
  rw [h0] at hy
  have := congrArg (TensorProduct.rid R _) hy
  simp only [map_zero, Submodule.coe_subtype, SetLike.val_smul, smul_tmul', smul_eq_mul,
    mul_one, TensorProduct.rid_tmul, one_smul] at this
  rw [← this]; exact p.asIdeal.zero_mem

end General

section Examples

variable (R : Type) [CommRing R]

/-- The acyclic complex `R → R` (degrees `-1 → 0`, identity), `W = R` acting by zero. -/
noncomputable def acyclic : DGModule R R (R × R) where
  grade n := if n = 0 then LinearMap.range (LinearMap.inr R R R) else
    if n = -1 then LinearMap.range (LinearMap.inl R R R) else ⊥
  isInternal := ComplementaryLemmas.isInternal_pair LinearMap.isCompl_range_inl_inr.symm
  act := (Algebra.ofId R _).comp algebraMapInv
  d := LinearMap.inr R R R ∘ₗ LinearMap.fst R R R
  d_comp_d := by ext <;> simp
  d_grade n := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases h0 : n = 0
    · subst h0; obtain ⟨c, rfl⟩ := hx; simp
    · by_cases h1 : n = -1
      · subst h1; simp only [show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte] at hx
        obtain ⟨c, rfl⟩ := hx; simp
      · simp only [h0, h1, ↓reduceIte, SetLike.mem_coe, Submodule.mem_bot] at hx
        subst hx; split_ifs <;> simp
  act_grade w n := by simp [algebraMapInv]
  d_act w := by simp [algebraMapInv]

/-- The acyclic complex is bounded below. -/
theorem acyclic_isBoundedBelow : (acyclic R).IsBoundedBelow :=
  ⟨-1, fun _ hn => by dsimp only [acyclic]; rw [if_neg (by omega), if_neg (by omega)]⟩

/-- The free module `Λ(R) = R ⊕ Rε` (`1` in degree `0`, `ε` in degree `-1`). -/
noncomputable def free : DGModule R (Unit → R) (R × R) where
  grade n := if n = 0 then LinearMap.range (LinearMap.inr R R R) else
    if n = -1 then LinearMap.range (LinearMap.inl R R R) else ⊥
  isInternal := ComplementaryLemmas.isInternal_pair LinearMap.isCompl_range_inl_inr.symm
  act := ExteriorAlgebra.lift R ⟨LinearMap.toSpanSingleton R _
      (LinearMap.inl R R R ∘ₗ LinearMap.snd R R R) ∘ₗ LinearMap.proj (),
    fun w => LinearMap.ext fun x => by simp⟩
  d := 0
  d_comp_d := by simp
  d_grade n := by simp
  act_grade w n := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases h0 : n = 0
    · subst h0; obtain ⟨c, rfl⟩ := hx; simp
    · by_cases h1 : n = -1
      · subst h1; simp only [show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte] at hx
        obtain ⟨c, rfl⟩ := hx; simp
      · simp only [h0, h1, ↓reduceIte, SetLike.mem_coe, Submodule.mem_bot] at hx
        subst hx; split_ifs <;> simp
  d_act w := by simp

/-- The free module is bounded below. -/
theorem free_isBoundedBelow : (free R).IsBoundedBelow :=
  ⟨-1, fun _ hn => by dsimp only [free]; rw [if_neg (by omega), if_neg (by omega)]⟩

/-- Evaluation `Sym((R^1)^*) ⊗ M → M` at the vector `1`. -/
noncomputable def evalOne {M : Type} [AddCommGroup M] [Module R M] :
    SymmetricAlgebra R (Module.Dual R (Unit → R)) ⊗[R] M →ₗ[R] M :=
  TensorProduct.lid R M ∘ₗ TensorProduct.map
    (SymmetricAlgebra.lift (Module.Dual.eval R _ (fun _ => 1))).toLinearMap LinearMap.id

/-- The Koszul differential of `Λ(R)` sends `1 ⊗ 1` to `x ⊗ ε` (evaluated at `x = 1`: `ε`). -/
theorem koszulDual_free_d :
    evalOne R (((free R).koszulDual (Pi.basisFun R Unit)).d (1 ⊗ₜ ((0 : R), (1 : R)))) =
      ((1 : R), (0 : R)) := by
  simp [evalOne, koszulDual, free]

/-- `1 ⊗ 1` is not a Koszul cocycle of `Λ(R)`: the Koszul term is present. -/
theorem koszulDual_free_d_ne_zero [Nontrivial R] :
    ((free R).koszulDual (Pi.basisFun R Unit)).d (1 ⊗ₜ ((0 : R), (1 : R))) ≠ 0 := by
  intro h
  have := koszulDual_free_d R
  rw [h, map_zero] at this
  exact one_ne_zero (congrArg Prod.fst this).symm

/-- An acyclic bounded-below module has empty singular support, as `0` has. -/
theorem singularSupport_acyclic :
    (acyclic R).singularSupport (Module.Basis.singleton Unit R) (acyclic_isBoundedBelow R) =
      ∅ := by
  set D := ((acyclic R).koszulDual (Module.Basis.singleton Unit R)).d
  set H := AlgebraTensorModule.map (R := R) (A := SymmetricAlgebra R (Module.Dual R R))
    (M := SymmetricAlgebra R (Module.Dual R R)) LinearMap.id
    (LinearMap.inl R R R ∘ₗ LinearMap.snd R R R)
  have hDH : ∀ t, D (H t) + H (D t) = t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul s m =>
      simp [D, H, koszulDual, acyclic, algebraMapInv, ← tmul_add]
    | add x y hx hy => simp only [map_add]; rw [add_add_add_comm, hx, hy]
  refine Module.support_eq_empty_iff.2 ⟨fun a c => ?_⟩
  induction a using Submodule.Quotient.induction_on with | _ a => ?_
  induction c using Submodule.Quotient.induction_on with | _ c => ?_
  rw [Submodule.Quotient.eq]
  refine ⟨H (a.1 - c.1), ?_⟩
  have h := hDH (a.1 - c.1)
  rw [map_sub D, LinearMap.mem_ker.1 a.2, LinearMap.mem_ker.1 c.2, sub_zero, map_zero,
    add_zero] at h
  simpa using h

/-- Case `N = V`: `A-mod^{f.g.}_V = A-mod^{f.g.}`. -/
theorem isFGWithSupport_univ {W : Type} [AddCommGroup W] [Module R W] {κ : Type} [Fintype κ]
    (b : Module.Basis κ R W) {M : Type} [AddCommGroup M] [Module R M] (A : DGModule R W M)
    (hA : A.IsBoundedBelow) :
    A.IsFGWithSupport b ⟨Set.univ, ⟨∅, by simp, by simp⟩⟩ hA ↔
      Module.Finite R
        (LinearMap.ker A.d ⧸ (LinearMap.range A.d).comap (LinearMap.ker A.d).subtype) := by
  simp [IsFGWithSupport]

/-- The zero section `{0} ⊆ Spec Sym((R^1)^*)`, a conical closed subset. -/
def zeroSection : {N // SymmetricAlgebra.IsConicalClosed R (Module.Dual R (Unit → R)) N} :=
  ⟨PrimeSpectrum.zeroLocus (Set.range (SymmetricAlgebra.ι R _)),
    Set.range (SymmetricAlgebra.ι R _), fun _ ⟨v, hv⟩ => ⟨1, by
      rw [← hv, SymmetricAlgebra.sym, pow_one]; exact LinearMap.mem_range_self _ _⟩, rfl⟩

/-- For `N = 0`, the augmentation module is not in `A-mod^{f.g.}_0` (it is not perfect). -/
theorem augmentation_not_isFGWithSupport_zero [IsDomain R] :
    ¬ (augmentation (R := R) (W := Unit → R)).IsFGWithSupport (Pi.basisFun R Unit)
      (zeroSection R) augmentation_isBoundedBelow := by
  rintro ⟨-, h⟩
  rw [singularSupport_augmentation] at h
  set ev := SymmetricAlgebra.lift (Module.Dual.eval R (Unit → R) (fun _ => 1))
  have hp := h (Set.mem_univ ⟨RingHom.ker ev, RingHom.ker_isPrime _⟩)
  rw [zeroSection, PrimeSpectrum.mem_zeroLocus] at hp
  have := hp ⟨(Pi.basisFun R Unit).coord (), rfl⟩
  simp [ev] at this

/-- Example `N = 0` (positive half): the free module `Λ(R)`, which is perfect, lies in
`A-mod^{f.g.}_0`: its Koszul dual has cohomology `R = Sym(W^*)/(x)`, killed by `x`. -/
theorem free_isFGWithSupport_zero :
    (free R).IsFGWithSupport (Pi.basisFun R Unit) (zeroSection R) (free_isBoundedBelow R) := by
  refine ⟨?_, fun p hp => ?_⟩
  · refine Module.Finite.of_surjective
      ((Submodule.mkQ _) ∘ₗ LinearMap.codRestrict (LinearMap.ker (free R).d) LinearMap.id
        (fun x => by simp [free])) fun y => ?_
    induction y using Submodule.Quotient.induction_on with | _ y => ?_
    exact ⟨y.1, rfl⟩
  set D := ((free R).koszulDual (Pi.basisFun R Unit)).d
  set U := AlgebraTensorModule.map (R := R) (A := SymmetricAlgebra R (Module.Dual R (Unit → R)))
    (M := SymmetricAlgebra R (Module.Dual R (Unit → R))) LinearMap.id
    (LinearMap.inr R R R ∘ₗ LinearMap.fst R R R)
  set x := SymmetricAlgebra.ι R _ ((Pi.basisFun R Unit).coord ())
  have hDU : ∀ t, D (U t) + U (D t) = x • t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul s m =>
      simp [D, U, x, koszulDual, free, ← tmul_add, smul_tmul']
    | add y z hy hz => simp only [map_add, smul_add]; rw [add_add_add_comm, hy, hz]
  have hφ (φ : Module.Dual R (Unit → R)) : SymmetricAlgebra.ι R _ φ = φ (fun _ => 1) • x := by
    rw [← map_smul]
    congr 1
    ext i
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply, smul_eq_mul,
      Module.Basis.coord_apply, Pi.basisFun_repr]
    have h1 : (LinearMap.single R (fun _ : Unit => R) i) 1 = fun _ => 1 :=
      funext fun u => by simp [Subsingleton.elim u i]
    simp only [h1, mul_one]
  obtain ⟨m, hm⟩ := (Module.mem_support_iff_exists_annihilator).1 hp
  rw [zeroSection, PrimeSpectrum.mem_zeroLocus]
  rintro _ ⟨φ, rfl⟩
  refine hm ((Submodule.mem_annihilator_span_singleton _ _).2 ?_)
  induction m using Submodule.Quotient.induction_on with | _ z => ?_
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  refine ⟨φ (fun _ => 1) • U z.1, ?_⟩
  have h := hDU z.1
  rw [LinearMap.mem_ker.1 z.2, map_zero, add_zero] at h
  rw [LinearMap.map_smul_of_tower, h, hφ, smul_assoc]
  rfl

end Examples

end ExteriorAlgebra.DGModule

namespace ComplementaryLemmas.KoszulModule

open AlgebraicGeometry.QuasiSmooth ExteriorAlgebra.DGModule

variable {k : Type} [CommRing k] {σ τ : Type} [Fintype σ] [Fintype τ] {f : τ → MvPolynomial σ k}
  (P : RelativePointRestriction f)

section Identity

variable {M : Type} [AddCommGroup M] [Module k M] [Module (MvPolynomial σ k) M]
  [IsScalarTower k (MvPolynomial σ k) M]
  (A : KoszulModule (Fintype.linearCombination (MvPolynomial σ k) f) M)

/-- The self-intersection `pt ×_V pt` of the origin in a line `V` has a restriction to itself, at its
diagonal point. -/
theorem exists_relativePointRestriction :
    Nonempty (RelativePointRestriction (0 : Unit → MvPolynomial Empty ℤ)) :=
  ⟨⟨isEmptyElim, 0, fun _ => by simp⟩⟩

/-- For the self-intersection `Z = pt ×_V pt` of the origin the functor `i_{z,V}^!` is the identity:
the map `m ↦ 1 ⊗ m` from `M` to `i_{z,V}^! M` is bijective and keeps degrees, the differential and
the action. -/
theorem restrict_of_isEmpty [IsEmpty σ] :
    Function.Bijective (fun m : M => (1 : ExteriorAlgebra k (σ → k)) ⊗ₜ[k] m) ∧
      (∀ m, (A.restrict P).d (1 ⊗ₜ m) = 1 ⊗ₜ A.d m) ∧
      (∀ (w : τ → k) m, (A.restrict P).act (ExteriorAlgebra.ι k w) (1 ⊗ₜ m) =
        1 ⊗ₜ A.act (ExteriorAlgebra.ι _ fun j => MvPolynomial.C (w j)) m) ∧
      ∀ n, ∀ m ∈ A.grade n, 1 ⊗ₜ m ∈ (A.restrict P).grade n := by
  have hone (s : ExteriorAlgebra k (σ → k)) : ∃ r : k, algebraMap k _ r = s := by
    induction s using ExteriorAlgebra.induction with
    | algebraMap r => exact ⟨r, rfl⟩
    | ι x => exact ⟨0, by rw [map_zero, Subsingleton.elim x 0, map_zero]⟩
    | mul a b ha hb =>
      obtain ⟨⟨r, rfl⟩, t, rfl⟩ := ha, hb
      exact ⟨r * t, map_mul _ _ _⟩
    | add a b ha hb =>
      obtain ⟨⟨r, rfl⟩, t, rfl⟩ := ha, hb
      exact ⟨r + t, map_add _ _ _⟩
  refine ⟨⟨fun m m' h => ?_, fun t => ?_⟩, fun m => ?_, fun w m => ?_, fun n m hm => ?_⟩
  · simpa using congrArg ((TensorProduct.lid k M).toLinearMap ∘ₗ
      (ExteriorAlgebra.algebraMapInv (R := k) (M := σ → k)).toLinearMap.rTensor M) h
  · induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, tmul_zero _ _⟩
    | tmul s m =>
      obtain ⟨r, rfl⟩ := hone s
      exact ⟨r • m, by simp [Algebra.algebraMap_eq_smul_one, smul_tmul]⟩
    | add x y hx hy =>
      obtain ⟨⟨m, rfl⟩, m', rfl⟩ := hx, hy
      exact ⟨m + m', tmul_add _ _ _⟩
  · simp [restrict, restrictD_tmul]
  · simp [restrict, restrictAct_tmul]
  · exact Submodule.subset_span ⟨0, 1, m, by simp, by simpa using hm, rfl⟩

end Identity

section Skyscraper

/-- The skyscraper at `z`: the scalars, on which a polynomial acts by its value at `z`. -/
def Skyscraper (_P : RelativePointRestriction f) : Type := k

noncomputable instance : AddCommGroup (Skyscraper P) := inferInstanceAs (AddCommGroup k)

noncomputable instance : Module k (Skyscraper P) := inferInstanceAs (Module k k)

noncomputable instance : Module (MvPolynomial σ k) (Skyscraper P) :=
  Module.compHom k (MvPolynomial.eval P.point)

/-- The generator of the skyscraper. -/
def Skyscraper.gen : Skyscraper P := (1 : k)

omit [Fintype τ] in
theorem smul_skyscraper (p : MvPolynomial σ k) (x : Skyscraper P) :
    p • x = (MvPolynomial.eval P.point p) • x :=
  rfl

instance : IsScalarTower k (MvPolynomial σ k) (Skyscraper P) where
  smul_assoc r p x := by
    rw [smul_skyscraper, smul_skyscraper, MvPolynomial.smul_eval, mul_smul]

/-- The skyscraper at `z`, in degree `0`, as a module over the functions on `Z`. -/
noncomputable def skyscraper :
    KoszulModule (Fintype.linearCombination (MvPolynomial σ k) f) (Skyscraper P) where
  grade n := if n = 0 then ⊤ else ⊥
  isInternal := by
    simpa using isInternal_pair (isCompl_top_bot (α := Submodule
      (MvPolynomial σ k) (Skyscraper P)))
  act := (Algebra.ofId _ _).comp ExteriorAlgebra.algebraMapInv
  d := 0
  d_comp_d := by simp
  d_grade n := by simp
  act_grade w n := by simp [ExteriorAlgebra.algebraMapInv]
  d_act w := by
    have h (j : τ) : MvPolynomial.eval P.point (f j) = 0 := by simp [← P.sum_coeff]
    ext x
    simp [smul_skyscraper, Fintype.linearCombination_apply, h]

/-- On the fibre of the skyscraper at `z`, which is `Λ(k^σ)`, the functions `k^τ` on `pt ×_V pt` act
by contraction with the differential of `f` at `z`: here is the value on `Λ¹ = k^σ`. -/
theorem act_skyscraper (w : τ → k) (i : σ) :
    ((skyscraper P).restrict P).act (ExteriorAlgebra.ι k w)
        (ExteriorAlgebra.ι k (Pi.basisFun k σ i) ⊗ₜ Skyscraper.gen P) =
      -((∑ j, w j * MvPolynomial.eval P.point (MvPolynomial.pderiv i (f j))) •
        ((1 : ExteriorAlgebra k (σ → k)) ⊗ₜ Skyscraper.gen P)) := by
  classical
  have h (j : τ) : MvPolynomial.eval P.point (MvPolynomial.pderiv i (f j)) =
      MvPolynomial.eval P.point (P.coeff j i) := by
    rw [← P.sum_coeff]
    simp [MvPolynomial.pderiv_X, Pi.single_apply, apply_ite]
  have h0 (v : τ → MvPolynomial σ k) : (skyscraper P).act (ExteriorAlgebra.ι _ v) = 0 := by
    simp [skyscraper, ExteriorAlgebra.algebraMapInv]
  have hc (l : σ) : CliffordAlgebra.contractLeft (LinearMap.proj l)
      (ExteriorAlgebra.ι k (Pi.basisFun k σ i)) = if i = l then 1 else 0 := by
    rw [ExteriorAlgebra.ι, CliffordAlgebra.contractLeft_ι, LinearMap.proj_apply, Pi.basisFun_apply,
      Pi.single_apply]
    split_ifs with h₁ h₂ h₂
    exacts [map_one _, absurd h₁.symm h₂, absurd h₂.symm h₁, map_zero _]
  rw [restrict, ExteriorAlgebra.lift_ι_apply, restrictAct_tmul, h0]
  simp only [LinearMap.zero_apply, tmul_zero, zero_sub, hc, ite_tmul, smul_ite, smul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, smul_skyscraper, tmul_smul, map_sum, map_mul,
    MvPolynomial.eval_C, h]

/-- The fibre `(6.6)` of the skyscraper at `z`: the differential of `Sym(k^τ)^* ⊗ Λ(k^σ)` sends a
tangent vector of `U` at `z` to its image in `V`, up to sign. -/
theorem koszulFiber_skyscraper_d (i : σ) :
    (P.koszulFiber (skyscraper P)).d
        (1 ⊗ₜ (ExteriorAlgebra.ι k (Pi.basisFun k σ i) ⊗ₜ Skyscraper.gen P)) =
      -∑ j, MvPolynomial.eval P.point (MvPolynomial.pderiv i (f j)) •
        (SymmetricAlgebra.ι k _ ((Pi.basisFun k τ).coord j) ⊗ₜ[k]
          ((1 : ExteriorAlgebra k (σ → k)) ⊗ₜ[k] Skyscraper.gen P)) := by
  classical
  have hd : ((skyscraper P).restrict P).d
      (ExteriorAlgebra.ι k (Pi.basisFun k σ i) ⊗ₜ Skyscraper.gen P) = 0 := by
    rw [restrict, restrictD_tmul]
    simp [skyscraper, smul_skyscraper]
  have hb (j : τ) : ∑ l, Pi.basisFun k τ j l * MvPolynomial.eval P.point
      (MvPolynomial.pderiv i (f l)) = MvPolynomial.eval P.point (MvPolynomial.pderiv i (f j)) := by
    simp [Pi.single_apply]
  rw [RelativePointRestriction.koszulFiber, koszulDual]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, AlgebraTensorModule.map_tmul, hd, tmul_zero,
    zero_add, act_skyscraper, LinearMap.mul_apply', mul_one, tmul_neg, Finset.sum_neg_distrib,
    tmul_smul, hb]

end Skyscraper

section Away

variable {M : Type} [AddCommGroup M] [Module k M] [Module (MvPolynomial σ k) M]
  [IsScalarTower k (MvPolynomial σ k) M]
  (A : KoszulModule (Fintype.linearCombination (MvPolynomial σ k) f) M)

/-- The fibre at `z` of a module supported away from `z` is contractible: here one of the functions
`x_i - z_i` is invertible on the module. -/
theorem restrict_contractible (i : σ) (h : Function.Bijective fun m : M =>
    (MvPolynomial.X i - MvPolynomial.C (P.point i) : MvPolynomial σ k) • m) :
    ∃ H : ExteriorAlgebra k (σ → k) ⊗[k] M →ₗ[k] ExteriorAlgebra k (σ → k) ⊗[k] M,
      (A.restrict P).d ∘ₗ H + H ∘ₗ (A.restrict P).d = LinearMap.id := by
  classical
  let e : M ≃ₗ[MvPolynomial σ k] M := LinearEquiv.ofBijective (LinearMap.lsmul _ _
    (MvPolynomial.X i - MvPolynomial.C (P.point i))) h
  have he (m : M) : (MvPolynomial.X i - MvPolynomial.C (P.point i) : MvPolynomial σ k) •
      e.symm m = m := e.apply_symm_apply m
  have hed (m : M) : e.symm (A.d m) = A.d (e.symm m) := by
    rw [LinearEquiv.symm_apply_eq]
    conv_lhs => rw [← he m, map_smul]
    rfl
  refine ⟨TensorProduct.map (CliffordAlgebra.contractLeft (LinearMap.proj i))
    (e.symm.toLinearMap.restrictScalars k), TensorProduct.ext' fun s m => ?_⟩
  have hcon (l : σ) : CliffordAlgebra.contractLeft (LinearMap.proj i)
      (ExteriorAlgebra.ι k (Pi.basisFun k σ l) * s) = (if l = i then s else 0) -
        ExteriorAlgebra.ι k (Pi.basisFun k σ l) *
          CliffordAlgebra.contractLeft (LinearMap.proj i) s := by
    rw [ExteriorAlgebra.ι, CliffordAlgebra.contractLeft_ι_mul, LinearMap.proj_apply,
      Pi.basisFun_apply, Pi.single_apply]
    simp only [ite_smul, one_smul, zero_smul, eq_comm]
  simp only [restrict, LinearMap.add_apply, LinearMap.comp_apply, map_tmul, restrictD_tmul,
    map_add, map_sum, LinearMap.restrictScalars_apply, LinearEquiv.coe_coe, hcon, hed,
    contractLeft_involute, neg_tmul, sub_tmul, Finset.sum_sub_distrib, map_smul, ite_tmul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, he, LinearMap.id_apply]
  abel

end Away

section Functor

variable {M M' M'' : Type} [AddCommGroup M] [Module k M] [Module (MvPolynomial σ k) M]
  [IsScalarTower k (MvPolynomial σ k) M] [AddCommGroup M'] [Module k M']
  [Module (MvPolynomial σ k) M'] [IsScalarTower k (MvPolynomial σ k) M'] [AddCommGroup M'']
  [Module k M''] [Module (MvPolynomial σ k) M''] [IsScalarTower k (MvPolynomial σ k) M'']
  {A : KoszulModule (Fintype.linearCombination (MvPolynomial σ k) f) M}
  {A' : KoszulModule (Fintype.linearCombination (MvPolynomial σ k) f) M'}
  {A'' : KoszulModule (Fintype.linearCombination (MvPolynomial σ k) f) M''}

/-- The functor `(6.6)` preserves identities. -/
theorem koszulFiberMap_id {φ : A.Hom A} (h : φ.toLinearMap = LinearMap.id) :
    (P.koszulFiberMap φ).toLinearMap = LinearMap.id := by
  refine AlgebraTensorModule.ext fun s t => ?_
  simp [RelativePointRestriction.koszulFiberMap, koszulDualMap, restrictMap, h]

/-- The functor `(6.6)` preserves composition. -/
theorem koszulFiberMap_comp {φ : A.Hom A'} {ψ : A'.Hom A''} {χ : A.Hom A''}
    (h : χ.toLinearMap = ψ.toLinearMap ∘ₗ φ.toLinearMap) :
    (P.koszulFiberMap χ).toLinearMap =
      (P.koszulFiberMap ψ).toLinearMap ∘ₗ (P.koszulFiberMap φ).toLinearMap := by
  refine AlgebraTensorModule.ext fun s t => ?_
  simp [RelativePointRestriction.koszulFiberMap, koszulDualMap, restrictMap, h,
    LinearMap.lTensor_comp]

end Functor

end ComplementaryLemmas.KoszulModule

namespace AlgebraicGeometry.QuasiSmooth

variable {R : Type} [CommRing R] {E : Type} [Category.{0} E] {σ τ : Type} [Fintype τ]
  {f : τ → MvPolynomial σ R} [Preadditive E] [HasShift E ℤ]

/-- On the co-representable fibre `Hom(M, -)`, `(6.4)` is the cohomological operator on
`End^*(M)`. -/
theorem enhancedFiberAction_coyoneda [Linear R E] (d : CohomologicalOperators f E) (M : E)
    (j : τ) (n : ℤ) (φ : M ⟶ M⟦n⟧) :
    letI := d.endModule M
    DirectSum.of (fun n : ℤ => M ⟶ M⟦n⟧) (n + 2)
        ((d.enhancedFiberAction ((linearCoyoneda R E).obj (Opposite.op M)) M j n).hom φ) =
      algebraMap (MvPolynomial (σ ⊕ τ) R) (SingRing f) (MvPolynomial.X (Sum.inr j)) •
        DirectSum.of (fun n : ℤ => M ⟶ M⟦n⟧) n φ := by
  rw [d.smul_X]; rfl

/-- If `y_j` acts by zero on `IndCoh(Z)`, it acts by zero on every enhanced fibre. -/
theorem enhancedFiberAction_of_op_eq_zero (d : CohomologicalOperators f E)
    (F : E ⥤ ModuleCat R) [F.Additive] (j : τ) (h : d.op j = 0) (M : E) (n : ℤ) :
    d.enhancedFiberAction F M j n = 0 := by
  simp [CohomologicalOperators.enhancedFiberAction, h]

end AlgebraicGeometry.QuasiSmooth
