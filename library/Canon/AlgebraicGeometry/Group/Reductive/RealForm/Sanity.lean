import Canon.AlgebraicGeometry.Group.Reductive.RealForm
import Canon.AlgebraicGeometry.Group.Reductive.ChevalleyInvolution.Sanity
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section

open CategoryTheory HopfAlgebra AddMonoidAlgebra Complex

namespace RealFormSanity

section GroupAlgebra

variable {A : Type} [AddCommGroup A]

/-- The ring map `Σ a_x x ↦ Σ conj(a_x) f(x)` on `ℂ[A]`. -/
def conjMapRingHom (f : A →+ A) : AddMonoidAlgebra ℂ A →+* AddMonoidAlgebra ℂ A :=
  (mapDomainRingHom ℂ f).comp (mapRingHom A (starRingEnd ℂ))

/-- `σ_f` on a basis vector. -/
lemma conjMapRingHom_single (f : A →+ A) (x : A) (a : ℂ) :
    conjMapRingHom f (single x a) = single (f x) (starRingEnd ℂ a) := by
  simp [conjMapRingHom]

/-- `single x a = a • single x 1`. -/
lemma single_eq_smul (x : A) (a : ℂ) : (single x a : AddMonoidAlgebra ℂ A) = a • single x 1 := by
  simp [smul_single]

/-- `σ_f` as an antilinear map. -/
def conjMapₛₗ (f : A →+ A) : AddMonoidAlgebra ℂ A →ₛₗ[starRingEnd ℂ] AddMonoidAlgebra ℂ A where
  toFun := conjMapRingHom f
  map_add' := map_add _
  map_smul' c h := by
    induction h using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    | single m r => simp [conjMapRingHom_single, smul_single]

/-- `σ_f` on a basis vector. -/
@[simp] lemma conjMapₛₗ_single (f : A →+ A) (x : A) (a : ℂ) :
    conjMapₛₗ f (single x a) = single (f x) (starRingEnd ℂ a) := conjMapRingHom_single f x a

/-- The real structure `σ_f` on `ℂ[A]`, for an involutive `f`. -/
def conjMap (f : A →+ A) (hf : ∀ x, f (f x) = x) : RealStructure (AddMonoidAlgebra ℂ A) where
  toSemilinearMap := conjMapₛₗ f
  map_one := map_one (conjMapRingHom f)
  map_mul := map_mul (conjMapRingHom f)
  involutive h := by
    induction h using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single m r => simp [hf]
  comul_apply h := by
    induction h using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single m r => simp [comul_single, CommSemiring.comul_apply]
  counit_apply h := by
    induction h using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single m r => simp [CommSemiring.counit_apply]

end GroupAlgebra

/-- `μ₄ = Spec ℂ[ℤ/4]`. -/
abbrev M4 := AddMonoidAlgebra ℂ (ZMod 4)

/-- `𝔾_m = Spec ℂ[ℤ]`. -/
abbrev Gm := AddMonoidAlgebra ℂ ℤ

/-- The split real structure `t ↦ t̄` on `μ₄`. -/
def splitM4 : RealStructure M4 := conjMap (AddMonoidHom.id _) fun _ => rfl

/-- The compact real structure `t ↦ t̄⁻¹` on `μ₄`. -/
def compactM4 : RealStructure M4 := conjMap (-AddMonoidHom.id _) fun x => by simp

/-- The split real structure `t ↦ t̄` on `𝔾_m`. -/
def splitGm : RealStructure Gm := conjMap (AddMonoidHom.id _) fun _ => rfl

/-- `σ_id` on a basis vector of `ℂ[ℤ/4]`. -/
@[simp] lemma splitM4_single (x : ZMod 4) (a : ℂ) :
    splitM4 (single x a) = single x (starRingEnd ℂ a) := conjMapRingHom_single _ x a

/-- `σ_{-id}` on a basis vector of `ℂ[ℤ/4]`. -/
@[simp] lemma compactM4_single (x : ZMod 4) (a : ℂ) :
    compactM4 (single x a) = single (-x) (starRingEnd ℂ a) := conjMapRingHom_single _ x a

/-- `σ_id` on a basis vector of `ℂ[ℤ]`. -/
@[simp] lemma splitGm_single (x : ℤ) (a : ℂ) :
    splitGm (single x a) = single x (starRingEnd ℂ a) := conjMapRingHom_single _ x a

/-- Every point of `μ₄` takes fourth roots of unity on group elements. -/
lemma single_pow_four (g : M4 →ₐ[ℂ] ℂ) (x : ZMod 4) : g (single x 1) ^ 4 = 1 := by
  rw [← map_pow, single_pow, one_pow]
  have : (4 : ℕ) • x = 0 := by fin_cases x <;> rfl
  rw [this, ← one_def, map_one]

/-- On `μ₄`, `g(x⁻¹) = conj g(x)`. -/
lemma apply_single_neg (g : M4 →ₐ[ℂ] ℂ) (x : ZMod 4) :
    g (single (-x) 1) = starRingEnd ℂ (g (single x 1)) := by
  have h1 : g (single x 1) * g (single (-x) 1) = 1 := by
    rw [← map_mul, single_mul_single, add_neg_cancel, one_mul, ← one_def, map_one]
  have hn : ‖g (single x 1)‖ = 1 := by
    have := congrArg norm (single_pow_four g x)
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 this
  have h2 : g (single x 1) * starRingEnd ℂ (g (single x 1)) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num
  have hz : g (single x 1) ≠ 0 := by intro h; rw [h, zero_mul] at h1; exact zero_ne_one h1
  exact mul_left_cancel₀ hz (h1.trans h2.symm)

/-- A point of `μ₄` is determined by its value at the generator. -/
lemma coe_eq_of_apply_one (g g' : M4 →ₐ[ℂ] ℂ) (h : g (single 1 1) = g' (single 1 1)) :
    (g : M4 → ℂ) = g' := by
  funext p
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single m r =>
    have hm : (single m 1 : M4) = single 1 1 ^ m.val := by
      rw [single_pow, one_pow, nsmul_one, ZMod.natCast_zmod_val]
    rw [single_eq_smul, map_smul, map_smul, hm, map_pow, map_pow, h]

/-- `μ₄(ℂ)` is finite. -/
lemma finite_range : (Set.range fun g : M4 →ₐ[ℂ] ℂ => (g : M4 → ℂ)).Finite := by
  refine Set.Finite.of_finite_image (f := fun F : M4 → ℂ => F (single 1 1)) ?_ ?_
  · refine (Polynomial.nthRoots 4 (1 : ℂ)).toFinset.finite_toSet.subset ?_
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots (by norm_num : 0 < 4)]
    exact single_pow_four g 1
  · rintro _ ⟨g, rfl⟩ _ ⟨g', rfl⟩ h
    exact coe_eq_of_apply_one g g' h

/-- The character `t ↦ i` of `ℤ/4`. -/
def charI : Multiplicative (ZMod 4) →* ℂ where
  toFun x := I ^ (Multiplicative.toAdd x).val
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul]
    rw [ZMod.val_add, ← pow_add]
    conv_rhs => rw [← Nat.mod_add_div ((Multiplicative.toAdd a).val +
      (Multiplicative.toAdd b).val) 4, pow_add, pow_mul, I_pow_four, one_pow, mul_one]

/-- The point `t ↦ i` of `μ₄`. -/
def pointI : M4 →ₐ[ℂ] ℂ := AddMonoidAlgebra.lift ℂ ℂ (ZMod 4) charI

/-- `pointI` sends the generator to `i`. -/
lemma pointI_single_one : pointI (single 1 1) = I := by
  have : (1 : ZMod 4).val = 1 := rfl
  rw [pointI, lift_single]
  simp [charI, this]

/-- `i ≠ -i`. -/
lemma I_ne_neg_I : I ≠ -I := fun h => by
  have := congrArg Complex.im h
  norm_num at this

/-- The identity of `G(ℂ)` (the counit) is a real point of every real structure. -/
theorem counit_mem_realPoints {H : Type*} [CommRing H] [HopfAlgebra ℂ H] (σ : RealStructure H) :
    Bialgebra.counitAlgHom ℂ H ∈ realPoints (σ : H → H) := by
  simp only [realPoints, Set.mem_ofPred_eq]
  intro h
  exact σ.counit_apply h

/-- Every point of `μ₄` is real for the compact structure `t ↦ t̄⁻¹`. -/
theorem realPoints_compactM4 : realPoints (compactM4 : M4 → M4) = Set.univ := by
  ext g
  simp only [realPoints, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  intro h
  induction h using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single m r =>
    rw [compactM4_single, single_eq_smul (-m), single_eq_smul m r, map_smul, map_smul,
      apply_single_neg, smul_eq_mul, smul_eq_mul, map_mul]

/-- The point `t ↦ i` of `μ₄` is not real for the split structure `t ↦ t̄`. -/
theorem pointI_not_mem_realPoints_splitM4 : pointI ∉ realPoints (splitM4 : M4 → M4) := by
  simp only [realPoints, Set.mem_ofPred_eq, not_forall]
  refine ⟨single 1 1, ?_⟩
  rw [splitM4_single, map_one, pointI_single_one, Complex.conj_I]
  exact I_ne_neg_I

/-- `t ↦ t̄⁻¹` defines the compact real form of `μ₄` (all four points are real). -/
theorem isCompactRealForm_compactM4 : IsCompactRealForm (compactM4 : M4 → M4) := by
  unfold IsCompactRealForm IsCompactRealLocus
  refine ⟨(finite_range.subset (Set.image_subset_range _ _)).isCompact,
    fun g => ⟨g, ?_, JoinedIn.refl ⟨g, rfl⟩⟩⟩
  rw [realPoints_compactM4]; trivial

/-- Non-instance: the split form `t ↦ t̄` of `μ₄` is not compact: its real points `{±1}` miss the
components `±i`, though they are compact. -/
theorem not_isCompactRealForm_splitM4 : ¬ IsCompactRealForm (splitM4 : M4 → M4) := by
  unfold IsCompactRealForm IsCompactRealLocus
  rintro ⟨-, h⟩
  obtain ⟨u, hu, hJ⟩ := h pointI
  have hc : Continuous fun t => hJ.somePath t (single 1 1) :=
    (continuous_apply _).comp hJ.somePath.continuous
  have hmaps : Set.MapsTo (fun t => hJ.somePath t (single 1 1)) Set.univ
      ((Polynomial.nthRoots 4 (1 : ℂ)).toFinset : Set ℂ) := by
    intro t _
    obtain ⟨g, hg⟩ := hJ.somePath_mem t
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots (by norm_num : 0 < 4)]
    rw [← hg]; exact single_pow_four g 1
  have key := (isPreconnected_univ (α := unitInterval)).constant_of_mapsTo
    (Polynomial.nthRoots 4 (1 : ℂ)).toFinset.finite_toSet.isDiscrete hc.continuousOn hmaps
    (Set.mem_univ 0) (Set.mem_univ 1)
  simp only [Path.source, Path.target, pointI_single_one] at key
  have hr := hu (single 1 1)
  simp only [splitM4_single, map_one] at hr
  rw [← key, Complex.conj_I] at hr
  exact I_ne_neg_I hr

/-- The point `t ↦ r` of `𝔾_m`, `r ∈ ℝ^×`. -/
def pointReal (r : ℝ) (hr : r ≠ 0) : Gm →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ ℤ
    ((Units.coeHom ℂ).comp (zpowersHom ℂˣ (Units.mk0 (r : ℂ) (by exact_mod_cast hr))))

/-- `pointReal r` on a basis vector. -/
lemma pointReal_single (r : ℝ) (hr : r ≠ 0) (m : ℤ) (a : ℂ) :
    pointReal r hr (single m a) = a * (r : ℂ) ^ m := by
  rw [pointReal, lift_single]
  simp

/-- Real points of `𝔾_m` for `t ↦ t̄`: every `r ∈ ℝ^×`. -/
lemma pointReal_mem (r : ℝ) (hr : r ≠ 0) : pointReal r hr ∈ realPoints (splitGm : Gm → Gm) := by
  simp only [realPoints, Set.mem_ofPred_eq]
  intro h
  induction h using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single m a =>
    rw [splitGm_single, pointReal_single, pointReal_single, map_mul, map_zpow₀,
      Complex.conj_ofReal]

/-- Non-instance: the split form `ℝ^×` of `𝔾_m` is not compact (it meets the one component). -/
theorem not_isCompactRealForm_splitGm : ¬ IsCompactRealForm (splitGm : Gm → Gm) := by
  unfold IsCompactRealForm IsCompactRealLocus
  rintro ⟨hK, -⟩
  obtain ⟨C, hC⟩ :=
    (hK.image (continuous_apply (single (1 : ℤ) (1 : ℂ)))).isBounded.subset_closedBall 0
  have hn : (0 : ℝ) < ⌈C⌉₊ + 1 := by positivity
  have hmem := hC (Set.mem_image_of_mem _ (Set.mem_image_of_mem _ (pointReal_mem _ hn.ne')))
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  simp only [pointReal_single, one_mul, zpow_one] at hmem
  rw [Complex.norm_real, Real.norm_of_nonneg hn.le] at hmem
  linarith [Nat.le_ceil C]

/-- Inversion `x ↦ -x` of `μ₄`, as a bialgebra automorphism of `ℂ[ℤ/4]`. -/
def negM4 : M4 ≃ₐc[ℂ] M4 :=
  BialgEquiv.ofBialgHom (mapDomainBialgHom ℂ (-AddMonoidHom.id (ZMod 4)))
    (mapDomainBialgHom ℂ (-AddMonoidHom.id (ZMod 4)))
    (by rw [← mapDomainBialgHom_comp, show (-AddMonoidHom.id (ZMod 4)).comp
      (-AddMonoidHom.id (ZMod 4)) = AddMonoidHom.id _ by ext; simp, mapDomainBialgHom_id])
    (by rw [← mapDomainBialgHom_comp, show (-AddMonoidHom.id (ZMod 4)).comp
      (-AddMonoidHom.id (ZMod 4)) = AddMonoidHom.id _ by ext; simp, mapDomainBialgHom_id])

/-- Inversion on a basis vector. -/
@[simp] lemma negM4_single (x : ZMod 4) (a : ℂ) : negM4 (single x a) = single (-x) a := by
  show mapDomainBialgHom ℂ (-AddMonoidHom.id (ZMod 4)) (single x a) = _
  simp

/-- `θσ_split = σ_compact` on `μ₄`. -/
lemma negM4_splitM4 : (fun h => negM4 (splitM4 h)) = (compactM4 : M4 → M4) := by
  funext h
  induction h using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single m r => simp

/-- Inversion is a Cartan involution of the split form of `μ₄` (`θσ` is compact). -/
theorem isCartanInvolution_negM4 : splitM4.IsCartanInvolution negM4 where
  involutive h := by
    induction h using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single m r => simp
  comm h := by
    induction h using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single m r => simp
  isCompactRealForm := by rw [negM4_splitM4]; exact isCompactRealForm_compactM4

/-- Non-instance: the identity is not a Cartan involution of the split form of `μ₄`. -/
theorem not_isCartanInvolution_refl_splitM4 :
    ¬ splitM4.IsCartanInvolution (BialgEquiv.refl ℂ M4) :=
  fun h => not_isCompactRealForm_splitM4 h.isCompactRealForm

/-- Non-instance: the identity is not a Cartan involution of `ℝ^× ⊆ 𝔾_m` (non-compact). -/
theorem not_isCartanInvolution_refl_splitGm :
    ¬ splitGm.IsCartanInvolution (BialgEquiv.refl ℂ Gm) :=
  fun h => not_isCompactRealForm_splitGm h.isCompactRealForm

/-- `(x ↦ -x, split, compact)` is a Cartan triple for `μ₄`. -/
theorem nonempty_cartanTriple_M4 : Nonempty (CartanTriple M4) :=
  ⟨{ θ := negM4
     σ := splitM4
     τ := compactM4
     involutive := isCartanInvolution_negM4.involutive
     comm_σ := isCartanInvolution_negM4.comm
     comm_τ := fun h => by
       induction h using AddMonoidAlgebra.induction_linear with
       | zero => simp
       | add x y hx hy => simp only [map_add, hx, hy]
       | single m r => simp
     τ_eq := fun h => congrFun negM4_splitM4.symm h
     isCompactRealForm := isCompactRealForm_compactM4 }⟩

/-- Non-instance: no Cartan triple of `μ₄` has `θ = 1` and `σ` split (then `τ = σ`). -/
theorem cartanTriple_false (T : CartanTriple M4) (hθ : ∀ h, T.θ h = h)
    (hσ : ∀ h, T.σ h = splitM4 h) : False := by
  apply not_isCompactRealForm_splitM4
  convert T.isCompactRealForm using 1
  funext h
  rw [T.τ_eq, hθ, hσ]

section QuasiSplit

variable {H ι X Y : Type*} [CommRing H] [HopfAlgebra ℂ H] [Finite ι] [AddCommGroup X]
  [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y] (G : SplitReductiveGroup ℂ H ι X Y)

/-- `Int(1) = id`. -/
lemma conjAlgHom_one : conjAlgHom (1 : Points ℂ H ℂ) = AlgHom.id ℂ H := by
  simp only [conjAlgHom, map_one, one_mul, inv_one, mul_one]
  rfl

/-- Functoriality of `pointsMap`. -/
lemma pointsMap_pointsMap {R S : Type*} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (ψ : ℂ →ₐ[ℂ] R) (g : Points ℂ H ℂ) :
    pointsMap ℂ H φ (pointsMap ℂ H ψ g) = pointsMap ℂ H (φ.comp ψ) g := rfl

/-- `Int(g') ∘ Int(g)` has comorphism `Int(g)^* ∘ Int(g')^* = Int(g' g)^*`. -/
lemma conjAlgHom_comp (g g' : Points ℂ H ℂ) :
    (conjAlgHom g).comp (conjAlgHom g') = conjAlgHom (g' * g) := by
  have hu : pointsMap ℂ H (conjAlgHom g) (universalPoint ℂ H) =
      pointsMap ℂ H (Algebra.ofId ℂ H) g * universalPoint ℂ H *
        (pointsMap ℂ H (Algebra.ofId ℂ H) g)⁻¹ := Units.ext rfl
  have hι : (conjAlgHom g).comp (Algebra.ofId ℂ H) = Algebra.ofId ℂ H := Subsingleton.elim _ _
  change (pointsMap ℂ H (conjAlgHom g) (pointsMap ℂ H (Algebra.ofId ℂ H) g' *
    universalPoint ℂ H * (pointsMap ℂ H (Algebra.ofId ℂ H) g')⁻¹)).val.ofConv = _
  rw [map_mul, map_mul, map_inv, hu, pointsMap_pointsMap, hι, conjAlgHom, map_mul]
  congr 2
  group

/-- `Int(g)^*` has right inverse `Int(g⁻¹)^*`. -/
lemma conjAlgHom_comp_inv (g : Points ℂ H ℂ) :
    (conjAlgHom g).comp (conjAlgHom g⁻¹) = AlgHom.id ℂ H := by
  rw [conjAlgHom_comp, inv_mul_cancel, conjAlgHom_one]

/-- A Chevalley involution (inverting `T`, so `B ↦ B⁻`) defines a quasi-split real form. -/
theorem isQuasiSplit_of_isChevalleyInvolution {θ : H ≃ₐc[ℂ] H} (hθ : G.IsChevalleyInvolution θ) :
    G.IsQuasiSplit θ := by
  obtain ⟨-, -, -, b, -⟩ := G.exists_rootHom
  let := G.rootDatum.indexNeg
  refine ⟨hθ.involutive, 1, -AddMonoidHom.id X, b, ?_, fun i hi => ⟨-i, ?_, ?_⟩⟩
  · rw [conjAlgHom_one, AlgHom.comp_id]; exact hθ.torus_comp
  · rw [RootPairing.Base.IsPos.neg_iff_not]; exact not_not.2 hi
  · exact (G.rootDatum.root_eq_neg_iff.2 rfl).symm

/-- Non-instance: on a split reductive group with a root (not a torus), the identity does not
define a quasi-split real form (it fixes every Borel `B` instead of sending it to an opposite). -/
theorem not_isQuasiSplit_refl [Nonempty ι] : ¬ G.IsQuasiSplit (BialgEquiv.refl ℂ H) := by
  rintro ⟨-, g, f, b, hf, hpos⟩
  have hf' : ∀ x, f x = x := fun x => by
    obtain ⟨h, hh⟩ := G.torus_surjective (single x 1)
    have := congrArg (fun φ => φ (conjAlgHom g⁻¹ h)) hf
    change G.torus ((conjAlgHom g).comp (conjAlgHom g⁻¹) h) =
      mapDomainBialgHom ℂ f (G.torus ((conjAlgHom g).comp (conjAlgHom g⁻¹) h)) at this
    rw [conjAlgHom_comp_inv, AlgHom.id_apply, hh, mapDomainBialgHom_single] at this
    exact ((single_left_inj one_ne_zero).1 this).symm
  obtain ⟨i⟩ := ‹Nonempty ι›
  let := G.rootDatum.indexNeg
  obtain hi | hi := RootPairing.Base.IsPos.or_neg b i
  · obtain ⟨j, hj, hij⟩ := hpos i hi
    rw [hf', G.rootDatum.root.injective.eq_iff] at hij
    exact hj (hij ▸ hi)
  · obtain ⟨j, hj, hij⟩ := hpos _ hi
    rw [hf', G.rootDatum.root.injective.eq_iff] at hij
    exact hj (hij ▸ hi)

end QuasiSplit

open ChevalleyInvolutionSanity ReductivePinningSanity.GL2 in
/-- The Chevalley involution `g ↦ d (gᵀ)⁻¹ d⁻¹` of `GL₂` defines a quasi-split form
(the split form `GL₂(ℝ)`). -/
theorem isQuasiSplit_chevGL2 : (gl2Split (k := ℂ)).IsQuasiSplit chevGL2 :=
  isQuasiSplit_of_isChevalleyInvolution _ isChevalleyInvolution_gl2

open ReductivePinningSanity.GL2 in
/-- Non-instance: the identity of `GL₂` does not define a quasi-split form (`U(2)` is not
quasi-split). -/
theorem not_isQuasiSplit_refl_gl2 :
    ¬ (gl2Split (k := ℂ)).IsQuasiSplit (BialgEquiv.refl ℂ (GL2 ℂ)) :=
  not_isQuasiSplit_refl _

section InnerDiag

open ReductivePinningSanity.GL2

/-- The comorphism of `Int(d) : g ↦ d g d⁻¹`, `d = diag(1, -1)`: `x_{ij} ↦ ±x_{ij}`. -/
def innerDiagAlg : GL2 ℂ →ₐ[ℂ] GL2 ℂ :=
  liftGL2 (fun i j => if i = j then x i j else -x i j)
    (IsUnit.of_mul_eq_one dinv (by simpa using det_mul_dinv (k := ℂ)))

/-- `innerDiagAlg` on the coordinates. -/
lemma innerDiagAlg_x (i j : Fin 2) :
    innerDiagAlg (x i j) = if i = j then x i j else -x i j := liftGL2_x _ _ i j

/-- `innerDiagAlg` is an involution. -/
lemma innerDiagAlg_innerDiagAlg : innerDiagAlg.comp innerDiagAlg = AlgHom.id ℂ (GL2 ℂ) :=
  algHom_ext fun i j => by
    fin_cases i <;> fin_cases j <;> simp [innerDiagAlg_x]

/-- `θ₁ = Int(diag(1, -1))` on `GL₂`, as a bialgebra automorphism: the Cartan involution of
`U(1, 1)`. -/
def innerDiagGL2 : GL2 ℂ ≃ₐc[ℂ] GL2 ℂ :=
  BialgEquiv.ofAlgEquiv
    (AlgEquiv.ofAlgHom innerDiagAlg innerDiagAlg innerDiagAlg_innerDiagAlg
      innerDiagAlg_innerDiagAlg)
    (algHom_ext fun i j => by
      show Bialgebra.counitAlgHom ℂ (GL2 ℂ) (innerDiagAlg (x i j)) =
        Bialgebra.counitAlgHom ℂ (GL2 ℂ) (x i j)
      rw [innerDiagAlg_x]
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
          map_neg, counit_x, neg_zero])
    (algHom_ext fun i j => by
      show Algebra.TensorProduct.map innerDiagAlg innerDiagAlg
        (Bialgebra.comulAlgHom ℂ (GL2 ℂ) (x i j)) =
        Bialgebra.comulAlgHom ℂ _ (innerDiagAlg (x i j))
      rw [comul_x, innerDiagAlg_x]
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
          Fin.sum_univ_two, map_add, map_neg, Algebra.TensorProduct.map_tmul, innerDiagAlg_x,
          comul_x, TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg, neg_add])

/-- `innerDiagGL2` is `innerDiagAlg`. -/
lemma innerDiagGL2_apply (h : GL2 ℂ) : innerDiagGL2 h = innerDiagAlg h := rfl

/-- The point `g = [[1, 1], [1, -1]]` of `GL₂(ℂ)`: `g⁻¹ d g = [[0, 1], [1, 0]]`. -/
def gU : Points ℂ (GL2 ℂ) ℂ :=
  Points.ofAlgHom ℂ _ (liftGL2 ![![1, 1], ![1, -1]] (isUnit_iff_ne_zero.2 (by norm_num)))

/-- The point `[[1/2, 1/2], [1/2, -1/2]] = g⁻¹`. -/
def gUinv : Points ℂ (GL2 ℂ) ℂ :=
  Points.ofAlgHom ℂ _ (liftGL2 ![![2⁻¹, 2⁻¹], ![2⁻¹, -2⁻¹]] (isUnit_iff_ne_zero.2 (by norm_num)))

/-- The entries of `g`. -/
lemma gU_val (i j : Fin 2) : gU.val.ofConv (x i j) = ![![(1 : ℂ), 1], ![1, -1]] i j := by
  rw [gU, ofAlgHom_val, liftGL2_x]

/-- The entries of `g⁻¹`. -/
lemma gUinv_val (i j : Fin 2) :
    gUinv.val.ofConv (x i j) = ![![(2⁻¹ : ℂ), 2⁻¹], ![2⁻¹, -2⁻¹]] i j := by
  rw [gUinv, ofAlgHom_val, liftGL2_x]

/-- `gUinv` is the inverse of `gU`. -/
lemma gU_inv : gU⁻¹ = gUinv := by
  refine (eq_inv_of_mul_eq_one_right ?_).symm
  refine point_ext fun i j => ?_
  rw [mul_val, Units.val_one]
  change _ = algebraMap ℂ ℂ (Bialgebra.counitAlgHom ℂ (GL2 ℂ) (x i j))
  rw [counit_x]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, gU_val, gUinv_val] <;> norm_num

/-- `Int(g)^* x_{ij} = ∑ g_{il} x_{lm} (g⁻¹)_{mj}`. -/
lemma conjAlgHom_gU_x (i j : Fin 2) : conjAlgHom gU (x i j) =
    ∑ m, (∑ l, algebraMap ℂ (GL2 ℂ) (gU.val.ofConv (x i l)) * x l m) *
      algebraMap ℂ (GL2 ℂ) (gUinv.val.ofConv (x m j)) := by
  rw [conjAlgHom, ← map_inv, gU_inv]
  simp only [mul_val]
  rfl

/-- The swap `e₁ ↔ e₂` of `X = Hom(ℤ², ℤ)`: the action of `Int(w)`, `w = [[0, 1], [1, 0]]`. -/
def swapX : XG →+ XG :=
  (LinearMap.dualMap (LinearEquiv.prodComm ℤ ℤ ℤ).toLinearMap).toAddMonoidHom

/-- `swapX e₁ = e₂`. -/
lemma swapX_e₁ : swapX e₁ = e₂ := rfl

/-- `swapX e₂ = e₁`. -/
lemma swapX_e₂ : swapX e₂ = e₁ := rfl

/-- The torus `gTg⁻¹` on the coordinates. -/
lemma torus_conjAlgHom_gU (i j : Fin 2) : torusAlgHom ℂ (conjAlgHom gU (x i j)) =
    ![![single e₁ 2⁻¹ + single e₂ 2⁻¹, single e₁ 2⁻¹ - single e₂ 2⁻¹],
      ![single e₁ 2⁻¹ - single e₂ 2⁻¹, single e₁ 2⁻¹ + single e₂ 2⁻¹]] i j := by
  rw [conjAlgHom_gU_x]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_two, gU_val, gUinv_val, torusAlgHom_x, AddMonoidAlgebra.coe_algebraMap,
      single_mul_single] <;> abel

/-- Test (U(1, 1)): `θ₁ = Int(diag(1, -1))` on `GL₂` defines a quasi-split real form, although
it fixes the diagonal torus pointwise: it preserves `gTg⁻¹`, `g = [[1, 1], [1, -1]]`, acting by
`e₁ ↔ e₂`, so it sends `α` to `-α` (the Borel of the line `[1 : 1]` to its opposite). -/
theorem isQuasiSplit_innerDiagGL2 : (gl2Split (k := ℂ)).IsQuasiSplit innerDiagGL2 where
  involutive h := by
    rw [innerDiagGL2_apply, innerDiagGL2_apply, ← AlgHom.comp_apply, innerDiagAlg_innerDiagAlg,
      AlgHom.id_apply]
  exists_opposite := by
    refine ⟨gU, swapX, gl2Base, algHom_ext fun i j => ?_, fun i hi => ⟨false, ?_, ?_⟩⟩
    · change torusAlgHom ℂ (conjAlgHom gU (innerDiagAlg (x i j))) =
        mapDomainBialgHom ℂ swapX (torusAlgHom ℂ (conjAlgHom gU (x i j)))
      rw [innerDiagAlg_x]
      fin_cases i <;> fin_cases j <;>
        simp [torus_conjAlgHom_gU, mapDomainBialgHom_single, swapX_e₁, swapX_e₂] <;> abel
    · exact fun h => Bool.false_ne_true ((gl2Base_isPos_iff false).1 h)
    · rw [(gl2Base_isPos_iff i).1 hi]
      change swapX αGL = -αGL
      ext <;> simp [swapX]

end InnerDiag

open AlgebraicGeometry in
/-- Complex conjugation is a real form of `Spec ℂ` (its real form is `Spec ℝ`). -/
def specConj : Scheme.RealStructure (Spec (CommRingCat.of ℂ)) (𝟙 _) where
  α := Spec.map (CommRingCat.ofHom (starRingEnd ℂ))
  involutive := by
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext z
    simp
  comp_structure := by simp

open AlgebraicGeometry in
/-- Non-instance: the identity of `Spec ℂ` is not a complex conjugation (it is holomorphic). -/
theorem realStructure_ne_id (S : Scheme.RealStructure (Spec (CommRingCat.of ℂ)) (𝟙 _)) :
    S.α ≠ 𝟙 _ := by
  intro hS
  have h := S.comp_structure
  rw [hS, Category.id_comp, Category.id_comp, ← Spec.map_id] at h
  have h2 := congrArg (fun f : CommRingCat.of ℂ ⟶ CommRingCat.of ℂ => f.hom I)
    (Spec.map_injective h)
  simp only [CommRingCat.hom_id, RingHom.id_apply, CommRingCat.hom_ofHom, Complex.conj_I] at h2
  exact I_ne_neg_I h2

section Tannakian

variable {C : Type*} [Category C] [MonoidalCategory C] (ω : C ⥤ ModuleCat ℂ)

variable [ω.LaxMonoidal]

/-- The trivial `θ`-structure `(1, id)` on `(C, ω)`. -/
def idStructure : ω.InvolutiveStructure (RingHom.id ℂ) where
  inv := 𝟭 C
  invIso := Functor.leftUnitor (𝟭 C)
  isMonoidal_invIso := inferInstance
  φ X := LinearEquiv.refl ℂ (ω.obj X)
  naturality _ _ := rfl
  involutive X v := by simp
  tensor X Y v w := by simp
  unit c := by simp

/-- A real structure `φ_σ` is antilinear. -/
theorem InvolutiveStructure.φ_smul (S : ω.InvolutiveStructure (starRingEnd ℂ)) (X : C) (c : ℂ)
    (v : ω.obj (S.inv.obj X)) : S.φ X (c • v) = starRingEnd ℂ c • S.φ X v :=
  map_smulₛₗ _ _ _

/-- The identity of `Aut^⊗(ω)` is fixed by every twist. -/
theorem oneAut_mem (F : C ⥤ C) (ψ : ∀ X, ω.obj (F.obj X) → ω.obj X) :
    (1 : Aut (LaxMonoidalFunctor.of ω)) ∈ Functor.twistedFixedPoints ω F ψ := fun _ _ => rfl

/-- The matrix coefficients separate the points of `Aut^⊗(ω)`: the pro-analytic coordinates see
every tensor automorphism. -/
theorem matrixCoeff_injective : Function.Injective (Functor.matrixCoeff ω) := by
  intro g g' h
  apply Iso.ext
  apply LaxMonoidalFunctor.hom_ext
  ext X v
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun f => ?_
  rw [map_sub, sub_eq_zero]
  exact congrFun h ⟨X, v, f⟩

/-- Degenerate case: if `Aut^⊗(ω)` is trivial, every real structure is compact. -/
theorem isCompactPair_of_subsingleton [Subsingleton (Aut (LaxMonoidalFunctor.of ω))]
    (S : ω.InvolutiveStructure (starRingEnd ℂ)) : S.IsCompactPair := by
  unfold Functor.InvolutiveStructure.IsCompactPair IsCompactRealLocus
  refine ⟨(Set.subsingleton_of_subsingleton.image _).isCompact,
    fun g => ⟨g, ?_, JoinedIn.refl ⟨g, rfl⟩⟩⟩
  rw [Subsingleton.elim g 1]
  exact oneAut_mem ω _ _

/-- Characterisation: the trivial `θ`-structure is a Cartan involution for `(σ, φ_σ)` iff
`(σ, φ_σ)` is compact. -/
theorem isCartanInvolution_id_iff (σ : ω.InvolutiveStructure (starRingEnd ℂ)) :
    (idStructure ω).IsCartanInvolution σ
      (Functor.rightUnitor σ.inv ≪≫ (Functor.leftUnitor σ.inv).symm) ↔ σ.IsCompactPair :=
  ⟨fun h => h.isCompact, fun h => ⟨fun X v => by simp [idStructure]; rfl, h⟩⟩

/-- Characterisation: in a Cartan triple, `(θ, φ_θ)` is a Cartan involution for `(σ, φ_σ)`. -/
theorem CartanTriple.isCartanInvolution (T : ω.CartanTriple) :
    T.θ.IsCartanInvolution T.σ T.ε where
  comm := T.comm
  isCompact := by
    have hU : Functor.twistedFixedPoints ω (T.σ.inv ⋙ T.θ.inv)
        (fun X v => T.σ.φ X (T.θ.φ (T.σ.inv.obj X) v)) =
        Functor.twistedFixedPoints ω T.τ.inv (fun X => T.τ.φ X) := by
      ext g
      have nat : ∀ X v, (g.hom.hom.app (T.θ.inv.obj (T.σ.inv.obj X))).hom
          ((ω.map (T.η.hom.app X)).hom v) =
          (ω.map (T.η.hom.app X)).hom ((g.hom.hom.app (T.τ.inv.obj X)).hom v) := fun X v => by
        exact congrArg (fun k => k.hom v) (g.hom.hom.naturality (T.η.hom.app X))
      have hN : ∀ X w, (ω.map (T.η.hom.app X)).hom ((ω.map (T.η.inv.app X)).hom w) = w :=
        fun X w => by
          rw [← ModuleCat.comp_apply, ← ω.map_comp, Iso.inv_hom_id_app, ω.map_id]
          try rfl
      simp only [Functor.twistedFixedPoints, Set.mem_ofPred_eq, Functor.comp_obj]
      constructor
      · intro h X v
        erw [T.φ_τ, T.φ_τ, ← nat, h]
      · intro h X w
        obtain ⟨v, rfl⟩ : ∃ v, (ω.map (T.η.hom.app X)).hom v = w := ⟨_, hN X w⟩
        erw [nat, ← T.φ_τ, h, T.φ_τ]
    rw [hU]
    exact T.isCompactPair

end Tannakian

section DiscreteZ

open MonoidalCategory Functor.LaxMonoidal ComplexConjugate

/-- The test category `Z = Discrete ℤ`, `ℤ` written multiplicatively (`⊗` is addition). -/
abbrev Z := Discrete (Multiplicative ℤ)

/-- The constant fibre functor `ω₀ = ℂ` on `Z`. -/
abbrev ω₀ : Z ⥤ ModuleCat.{0} ℂ where
  obj _ := ModuleCat.of ℂ ℂ
  map _ := 𝟙 _

open ModuleCat.MonoidalCategory in
/-- `ω₀` is lax monoidal through the multiplication `ℂ ⊗ ℂ → ℂ`. -/
instance : ω₀.LaxMonoidal where
  ε := 𝟙 _
  μ _ _ := ModuleCat.ofHom (TensorProduct.lid ℂ ℂ).toLinearMap
  μ_natural_left _ _ := by ext : 1; apply TensorProduct.ext'; intros; rfl
  μ_natural_right _ _ := by ext : 1; apply TensorProduct.ext'; intros; rfl
  associativity _ _ _ := by
    apply tensor_ext₃'; intro (x : ℂ) (y : ℂ) (z : ℂ)
    exact (mul_assoc x y z : _)
  left_unitality _ := by apply tensor_ext; intro x y; rfl
  right_unitality _ := by apply tensor_ext; intro (x : ℂ) (y : ℂ); exact (mul_comm y x : _)

/-- Inversion `n ↦ -n` of `Z`, a tensor involution. -/
abbrev negZ : Z ⥤ Z := Discrete.monoidalFunctor (invMonoidHom : Multiplicative ℤ →* _)

/-- In `Z` all morphisms with the same ends agree, so every natural transformation between
monoidal functors `Z ⥤ Z` is monoidal. -/
lemma isMonoidal_Z {F G : Z ⥤ Z} [F.LaxMonoidal] [G.LaxMonoidal] (τ : F ⟶ G) :
    NatTrans.IsMonoidal τ :=
  ⟨Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩

/-- The split real structure `(1, conj)` on `(Z, ω₀)`; its real form of `Aut^⊗(ω₀) = ℂ^×` is
`ℝ^×`. -/
def splitZ : ω₀.InvolutiveStructure (starRingEnd ℂ) where
  inv := 𝟭 Z
  invIso := Functor.leftUnitor _
  isMonoidal_invIso := isMonoidal_Z _
  φ _ := (starLinearEquiv ℂ : ℂ ≃ₗ⋆[ℂ] ℂ)
  naturality _ _ := rfl
  involutive := fun _ (v : ℂ) => Complex.conj_conj v
  tensor := fun _ _ (v w : ℂ) => map_mul (starRingEnd ℂ) v w
  unit _ := rfl

/-- The compact real structure `(n ↦ -n, conj)` on `(Z, ω₀)`; its real form of `ℂ^×` is `U(1)`. -/
def compactZ : ω₀.InvolutiveStructure (starRingEnd ℂ) where
  inv := negZ
  invIso := Discrete.natIso fun X => eqToIso (Discrete.ext (inv_inv X.as))
  isMonoidal_invIso := isMonoidal_Z _
  φ _ := (starLinearEquiv ℂ : ℂ ≃ₗ⋆[ℂ] ℂ)
  naturality _ _ := rfl
  involutive := fun _ (v : ℂ) => Complex.conj_conj v
  tensor := fun _ _ (v w : ℂ) => map_mul (starRingEnd ℂ) v w
  unit _ := rfl

/-- The `θ`-structure `(n ↦ -n, id)` on `(Z, ω₀)`. -/
def negθZ : ω₀.InvolutiveStructure (RingHom.id ℂ) where
  inv := negZ
  invIso := Discrete.natIso fun X => eqToIso (Discrete.ext (inv_inv X.as))
  isMonoidal_invIso := isMonoidal_Z _
  φ _ := LinearEquiv.refl ℂ ℂ
  naturality _ _ := rfl
  involutive _ _ := rfl
  tensor _ _ _ _ := rfl
  unit _ := rfl

/-- The tensor automorphism `g_u` of `ω₀`, acting by `u^n` on `ω₀(n)`. -/
def autZ (u : ℂˣ) : Aut (LaxMonoidalFunctor.of ω₀) :=
  LaxMonoidalFunctor.isoOfComponents
    (fun X => LinearEquiv.toModuleIso (LinearEquiv.smulOfUnit (u ^ Multiplicative.toAdd X.as)))
    (fun {X Y} f => by
      obtain ⟨x⟩ := X; obtain ⟨y⟩ := Y; obtain ⟨⟨h⟩⟩ := f; dsimp at h; subst h; rfl)
    (by
      ext
      change (u ^ Multiplicative.toAdd (1 : Multiplicative ℤ)) • (1 : ℂ) = 1
      simp)
    (fun X Y => by
      apply ModuleCat.MonoidalCategory.tensor_ext; intro (v : ℂ) (w : ℂ)
      change (u ^ Multiplicative.toAdd (X.as * Y.as)) • (v * w) =
        (u ^ Multiplicative.toAdd X.as • v) * (u ^ Multiplicative.toAdd Y.as • w)
      simp only [Units.smul_def, toAdd_mul, zpow_add, Units.val_mul]
      ring)

/-- `g_u` on `ω₀(n)`. -/
lemma autZ_apply (u : ℂˣ) (X : Z) (v : ℂ) :
    ((autZ u).hom.hom.app X).hom v = ((u ^ Multiplicative.toAdd X.as : ℂˣ) : ℂ) * v := rfl

/-- The component `g_X : ℂ → ℂ` of a tensor automorphism `g` of `ω₀`. -/
def gapp (g : Aut (LaxMonoidalFunctor.of ω₀)) (X : Z) : ℂ →ₗ[ℂ] ℂ := (g.hom.hom.app X).hom

/-- The character `n ↦ g_n(1)` of a tensor automorphism `g` of `ω₀`. -/
def autChar (g : Aut (LaxMonoidalFunctor.of ω₀)) : Multiplicative ℤ →* ℂ where
  toFun m := gapp g ⟨m⟩ 1
  map_one' := congrArg (fun f => f.hom (1 : ℂ)) (NatTrans.IsMonoidal.unit (τ := g.hom.hom))
  map_mul' a b := by
    have := congrArg (fun f => f.hom ((1 : ℂ) ⊗ₜ (1 : ℂ)))
      (NatTrans.IsMonoidal.tensor (τ := g.hom.hom) ⟨a⟩ ⟨b⟩)
    change gapp g ⟨a * b⟩ (1 * 1) = gapp g ⟨a⟩ 1 * gapp g ⟨b⟩ 1 at this
    rwa [mul_one] at this

/-- `g_n(v) = c^n v` for `c = g_t(1)`: `Aut^⊗(ω₀) = ℂ^×`. -/
lemma gapp_eq (g : Aut (LaxMonoidalFunctor.of ω₀)) (X : Z) (v : ℂ) :
    gapp g X v = autChar g (Multiplicative.ofAdd 1) ^ Multiplicative.toAdd X.as * v := by
  have h := (gapp g X).map_smul v 1
  rw [smul_eq_mul, smul_eq_mul, mul_one] at h
  rw [h, mul_comm]
  congr 1
  have := congrArg Units.val (MonoidHom.apply_mint (f := (autChar g).toHomUnits) (n := X.as))
  have h2 : autChar g X.as = autChar g (Multiplicative.ofAdd 1) ^ Multiplicative.toAdd X.as := by
    simpa [Units.val_zpow_eq_zpow_val] using this
  exact h2

/-- `g_u` on `ω₀(n)`. -/
lemma gapp_autZ (u : ℂˣ) (X : Z) (v : ℂ) :
    gapp (autZ u) X v = ((u ^ Multiplicative.toAdd X.as : ℂˣ) : ℂ) * v := rfl

/-- `negZ` on objects. -/
@[simp] lemma negZ_obj_as (X : Z) : (negZ.obj X).as = X.as⁻¹ := rfl

/-- `g_t(1) ≠ 0`. -/
lemma autChar_ne_zero (g : Aut (LaxMonoidalFunctor.of ω₀)) :
    autChar g (Multiplicative.ofAdd 1) ≠ 0 :=
  ((autChar g).toHomUnits (Multiplicative.ofAdd 1)).ne_zero

/-- The matrix coefficients `(n, v, f) ↦ z^n f(v)` of `g_z`. -/
def coeffZ (z : ℂ) : (Σ X : Z, ω₀.obj X × (ω₀.obj X →ₗ[ℂ] ℂ)) → ℂ :=
  fun p => z ^ Multiplicative.toAdd p.1.as * p.2.2 p.2.1

/-- The matrix coefficients of `g` are those of `g_c`, `c = g_t(1)`. -/
lemma matrixCoeff_eq (g : Aut (LaxMonoidalFunctor.of ω₀)) :
    Functor.matrixCoeff ω₀ g = coeffZ (autChar g (Multiplicative.ofAdd 1)) := by
  funext ⟨X, v, f⟩
  change f (gapp g X v) = _
  rw [gapp_eq]
  exact f.map_smul _ v

/-- The matrix coefficients of `g_u`. -/
lemma matrixCoeff_autZ (u : ℂˣ) : Functor.matrixCoeff ω₀ (autZ u) = coeffZ u := by
  funext ⟨X, v, f⟩
  change f (((u ^ Multiplicative.toAdd X.as : ℂˣ) : ℂ) * v) = _
  rw [Units.val_zpow_eq_zpow_val]
  exact f.map_smul _ v

/-- `z ↦ (z^n f(v))` is continuous on `ℂ^×`. -/
lemma continuousOn_coeffZ : ContinuousOn coeffZ {0}ᶜ :=
  continuousOn_pi.2 fun _ => (continuousOn_zpow₀ _).mul continuousOn_const

/-- The points of `ℝ^× ⊆ ℂ^×` are real for `(1, conj)`. -/
lemma autZ_mem_splitZ (r : ℝ) (hr : r ≠ 0) :
    autZ (Units.mk0 (r : ℂ) (by exact_mod_cast hr)) ∈
      Functor.twistedFixedPoints ω₀ splitZ.inv fun X => splitZ.φ X := fun X (v : ℂ) => by
  change conj (gapp (autZ _) X v) = gapp (autZ _) X (conj v)
  simp [gapp_autZ, Units.val_zpow_eq_zpow_val, map_zpow₀]

/-- Non-instance: `(1, conj)` is not compact: its real form `ℝ^×` of `ℂ^×` is unbounded. -/
theorem not_isCompactPair_splitZ : ¬ splitZ.IsCompactPair := by
  rintro ⟨hK, -⟩
  let p₀ : Σ X : Z, ω₀.obj X × (ω₀.obj X →ₗ[ℂ] ℂ) :=
    ⟨⟨Multiplicative.ofAdd 1⟩, (1 : ℂ), LinearMap.id⟩
  obtain ⟨C, hC⟩ := (hK.image (continuous_apply p₀)).isBounded.subset_closedBall 0
  have hn : (0 : ℝ) < ⌈C⌉₊ + 1 := by positivity
  have hmem := hC (Set.mem_image_of_mem _ (Set.mem_image_of_mem _ (autZ_mem_splitZ _ hn.ne')))
  rw [Metric.mem_closedBall, dist_zero_right, matrixCoeff_autZ] at hmem
  change ‖((⌈C⌉₊ + 1 : ℝ) : ℂ) ^ (1 : ℤ) * 1‖ ≤ C at hmem
  rw [zpow_one, mul_one, Complex.norm_real, Real.norm_of_nonneg hn.le] at hmem
  linarith [Nat.le_ceil C]

/-- `g` is real for `(n ↦ -n, conj)` iff `|g_t(1)| = 1`. -/
lemma mem_compactZ_iff (g : Aut (LaxMonoidalFunctor.of ω₀)) :
    g ∈ Functor.twistedFixedPoints ω₀ compactZ.inv (fun X => compactZ.φ X) ↔
      ‖autChar g (Multiplicative.ofAdd 1)‖ = 1 := by
  have hc := autChar_ne_zero g
  change (∀ X v, conj (gapp g (negZ.obj X) v) = gapp g X (conj v)) ↔ _
  simp only [gapp_eq, negZ_obj_as, toAdd_inv, zpow_neg, map_mul, map_inv₀, map_zpow₀]
  set c := autChar g (Multiplicative.ofAdd 1)
  constructor
  · intro h
    have h1 := h ⟨Multiplicative.ofAdd 1⟩ 1
    simp only [toAdd_ofAdd, zpow_one, map_one, mul_one] at h1
    have : c * conj c = 1 := by rw [inv_eq_iff_eq_inv.1 h1, mul_inv_cancel₀ hc]
    rw [Complex.mul_conj, ← Complex.ofReal_one, Complex.ofReal_inj,
      Complex.normSq_eq_norm_sq] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 this
  · intro h X v
    rw [← Complex.inv_eq_conj h, inv_zpow, inv_inv]

/-- `(n ↦ -n, conj)` is compact: its real form `U(1)` of `ℂ^×` is compact and meets the
one path component. -/
theorem isCompactPair_compactZ : compactZ.IsCompactPair := by
  have himage : Functor.matrixCoeff ω₀ ''
      Functor.twistedFixedPoints ω₀ compactZ.inv (fun X => compactZ.φ X) =
      coeffZ '' Metric.sphere 0 1 := by
    ext F
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨_, by simpa using (mem_compactZ_iff g).1 hg, (matrixCoeff_eq g).symm⟩
    · rintro ⟨z, hz, rfl⟩
      have hz0 : z ≠ 0 := ne_zero_of_mem_sphere (by norm_num) ⟨z, hz⟩
      refine ⟨autZ (Units.mk0 z hz0), (mem_compactZ_iff _).2 ?_, matrixCoeff_autZ _⟩
      simpa [autChar, gapp_autZ] using hz
  refine ⟨?_, fun g => ?_⟩
  · rw [himage]
    exact (isCompact_sphere 0 1).image_of_continuousOn
      (continuousOn_coeffZ.mono fun z hz h0 => by simp_all)
  · set c := autChar g (Multiplicative.ofAdd 1)
    have hc : c ≠ 0 := autChar_ne_zero g
    have hn : ‖c‖ ≠ 0 := norm_ne_zero_iff.2 hc
    set z := c / ‖c‖ with hz
    have hz0 : z ≠ 0 := div_ne_zero hc (by exact_mod_cast hn)
    refine ⟨autZ (Units.mk0 z hz0), (mem_compactZ_iff _).2 ?_, ?_⟩
    · simp [autChar, gapp_autZ, z, hn]
    · have hJ := (isPathConnected_compl_singleton_of_one_lt_rank
        (by rw [Complex.rank_real_complex]; norm_num) (0 : ℂ)).joinedIn c hc z hz0
      rw [matrixCoeff_eq, matrixCoeff_autZ]
      refine (hJ.map_continuousOn continuousOn_coeffZ).mono ?_
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨autZ (Units.mk0 w hw), matrixCoeff_autZ _⟩

/-- `((n ↦ -n, id), (1, conj), (n ↦ -n, conj))` is a Cartan triple for `(Z, ω₀)`. -/
theorem nonempty_cartanTriple_Z : Nonempty ω₀.CartanTriple :=
  ⟨{ θ := negθZ
     σ := splitZ
     τ := compactZ
     ε := Functor.leftUnitor _ ≪≫ (Functor.rightUnitor _).symm
     η := (Functor.leftUnitor _).symm
     comm := fun _ _ => rfl
     φ_τ := fun _ _ => rfl
     isCompactPair := isCompactPair_compactZ }⟩

/-- Non-instance: no Cartan triple for `(Z, ω₀)` has `θ = (1, id)` and `σ = (1, conj)`: then
`τ ≅ σ` would be the non-compact form `ℝ^×`. -/
theorem cartanTriple_Z_false (T : ω₀.CartanTriple) (hθ : T.θ = idStructure ω₀)
    (hσ : T.σ = splitZ) : False := by
  have h := (CartanTriple.isCartanInvolution ω₀ T).isCompact
  obtain ⟨θ, σ, τ, ε, η, comm, φ_τ, hτ⟩ := T
  dsimp only at hθ hσ h
  subst hθ hσ
  exact not_isCompactPair_splitZ h

/-- Non-instance: `φ = -conj` is not a real structure on `(Z, ω₀)`, though it is natural and
squares to the identity: it is not compatible with the unit (nor with `⊗`). -/
theorem not_negConj (S : ω₀.InvolutiveStructure (starRingEnd ℂ)) :
    ¬ ∀ X (v : ℂ), S.φ X v = -conj v := fun h => by
  have hu := S.unit 1
  change S.φ (𝟙_ Z) 1 = conj 1 at hu
  rw [h, map_one] at hu
  norm_num at hu

end DiscreteZ

end RealFormSanity
