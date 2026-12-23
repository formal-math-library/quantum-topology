/-
Tests of the homology over a polynomial ring in one variable.
-/
import Canon.BorderedKnot.Complex.Sanity
import Canon.BorderedKnot.VHomology
import Canon.Lemmas.StatementNotions.BorderedKnot.OneVariableHomology
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.Data.Rat.Floor

/-!
# Tests of the homology over one variable

* Bigraded modules: a split vector space with an endomorphism that moves the pieces is one; each
  element is in one way a sum of homogeneous ones; a variable that is not of bidegree `(0, 0)`
  fixes no element but zero; the regrading of the source gives its variable the bidegree `(-2, -1)`.
* In a complex the homology is that of all cycles modulo all boundaries.
* One arrow `x ↦ v ^ k y`: the homology is `F[v] / (v ^ k)`, in the bidegree of `y`.
* The unknot: the free module over `F[U]` on a class of bidegree `(0, 0)`.
* The trefoil: a free summand and a class killed by `U`, with the bidegrees of the source before and
  after its regrading.
* The variable moves the pieces by its bidegree, and the homology is the direct sum of its pieces.
* The link with the homology over `F[U, V] / (U V)`.
* Isomorphisms: inverses and composites; free modules on classes of two bidegrees are isomorphic
  only if these are equal; two diagrams of the unknot; the trefoil is no unknot.
-/

namespace BorderedKnot

namespace VHomologySanity

open Polynomial BigradedVComplex
open KauffmanStateSanity (circle)

set_option maxSynthPendingDepth 3

/-! ### Bigraded modules -/

/-- **A split vector space with an endomorphism** that moves the pieces, the source's form of a
bigraded module, is a module over `F[U]` on which `U` acts as that endomorphism. -/
theorem exists_bigradedVModule_of_splitting : ∀ (V : Type) [AddCommGroup V] [Module (ZMod 2) V]
    (P : ℤ → ℚ → Submodule (ZMod 2) V) (U : V →ₗ[ZMod 2] V),
    DirectSum.IsInternal (fun p : ℤ × ℚ => P p.1 p.2) →
      (∀ d s, ∀ x ∈ P d s, U x ∈ P (d - 2) (s - 1)) →
        ∃ (M : BigradedVModule (-2) (-1)) (e : V ≃+ M),
          (∀ x, e (U x) = (X : (ZMod 2)[X]) • e x) ∧ ∀ d s x, e x ∈ M.piece d s ↔ x ∈ P d s :=
  fun _ _ _ P U hP hU => ⟨⟨ModuleCat.of (ZMod 2)[X] (Module.AEval' U),
    fun d s => (P d s).toAddSubgroup, hP, fun {d s x} hx => by
      rw [← sub_eq_add_neg, ← sub_eq_add_neg, show (X : (ZMod 2)[X]) • x = Module.AEval'.of U (U x)
        from Module.AEval'.X_smul_of U x]
      exact hU d s x hx⟩, (Module.AEval'.of U).toAddEquiv,
    fun x => (Module.AEval'.X_smul_of U x).symm, fun _ _ _ => Iff.rfl⟩

/-- **A bigraded module is the direct sum of its pieces**: every element is a sum of homogeneous
ones, and homogeneous elements of distinct bidegrees add up to zero only if each is zero. -/
theorem bigradedVModule_splitting : ∀ {m : ℤ} {w : ℚ} (M : BigradedVModule m w),
    (∀ x : M, x ∈ AddSubmonoid.closure (⋃ p : ℤ × ℚ, (M.piece p.1 p.2 : Set M))) ∧
      ∀ (T : Finset (ℤ × ℚ)) (x : ℤ × ℚ → M),
        (∀ p ∈ T, x p ∈ M.piece p.1 p.2) → ∑ p ∈ T, x p = 0 → ∀ p ∈ T, x p = 0 := by
  classical
  refine fun M => ⟨fun x => ?_, fun T x hx hsum q hq => ?_⟩
  · obtain ⟨y, rfl⟩ := M.isInternal.surjective x
    induction y using DirectSum.induction_on with
    | zero => simp
    | of p y =>
      rw [DirectSum.coeAddMonoidHom_of]
      exact AddSubmonoid.subset_closure (Set.mem_iUnion.2 ⟨p, y.2⟩)
    | add y z hy hz => rw [map_add]; exact add_mem hy hz
  · have h : ∑ p ∈ T.attach, DirectSum.of (fun p : ℤ × ℚ => M.piece p.1 p.2) p.1
        ⟨x p.1, hx p.1 p.2⟩ = 0 := M.isInternal.injective (by
      rw [map_sum, map_zero, ← hsum, ← Finset.sum_attach T x]
      exact Finset.sum_congr rfl fun p _ => DirectSum.coeAddMonoidHom_of _ _ _)
    have h' := congrArg (fun y => ((y q : M.piece q.1 q.2) : M)) h
    rw [DirectSum.sum_apply, AddSubmonoidClass.coe_finsetSum, Finset.sum_eq_single ⟨q, hq⟩
      (fun p _ hp => by rw [DirectSum.of_eq_of_ne _ _ _ fun e => hp (Subtype.ext e.symm)]; rfl)
      (by simp), DirectSum.of_eq_same] at h'
    exact h'

/-- **A module without a bigrading**: a variable that is not of bidegree `(0, 0)` fixes no element
but zero. -/
theorem eq_zero_of_X_smul_eq : ∀ {m : ℤ} {w : ℚ} (M : BigradedVModule m w), (m, w) ≠ (0, 0) →
    ∀ x : M, (X : (ZMod 2)[X]) • x = x → x = 0 := by
  classical
  intro m w M hmw x hx
  -- Some power of the variable moves the bidegrees of the components off themselves.
  obtain ⟨I, y, hy, rfl⟩ : ∃ (I : Finset (ℤ × ℚ)) (y : ℤ × ℚ → M),
      (∀ p, y p ∈ M.piece p.1 p.2) ∧ x = ∑ p ∈ I, y p := by
    obtain ⟨z, rfl⟩ := M.isInternal.surjective x
    exact ⟨DFinsupp.support z, fun p => z p, fun p => (z p).2,
      DirectSum.coeAddMonoidHom_eq_dfinsuppSum _ z⟩
  have hpow : ∀ (n : ℕ) p, (X ^ n : (ZMod 2)[X]) • y p ∈
      M.piece (p + n • (m, w)).1 (p + n • (m, w)).2 := by
    intro n p
    induction n with
    | zero => simpa using hy p
    | succ n ih =>
      rw [pow_succ', mul_smul, add_smul, one_smul, ← add_assoc]
      exact M.X_smul_mem ih
  have hfix : ∀ n : ℕ, (X ^ n : (ZMod 2)[X]) • ∑ p ∈ I, y p = ∑ p ∈ I, y p := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_smul, hx, ih]
  have hinj : Function.Injective fun n : ℕ => n • (m, w) :=
    (IsAddLeftRegular.all _).nsmul_injective hmw
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset
    (((I ×ˢ I).image fun p => p.2 - p.1).preimage _ hinj.injOn)
  have hdisj : Disjoint I (I.map (addRightEmbedding (n • (m, w)))) := by
    refine Finset.disjoint_left.2 fun q hq hq' => hn ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.1 hq'
    exact Finset.mem_preimage.2 (Finset.mem_image.2 ⟨(p, _), Finset.mk_mem_product hp hq, by simp⟩)
  refine Finset.sum_eq_zero fun p hp => ?_
  have h := (bigradedVModule_splitting M).2 (I ∪ I.map (addRightEmbedding (n • (m, w))))
    (fun q => if q ∈ I then y q else -((X ^ n : (ZMod 2)[X]) • y (q - n • (m, w))))
    (fun q _ => ?_) ?_ p (Finset.mem_union_left _ hp)
  · rwa [if_pos hp] at h
  · split_ifs
    · exact hy q
    · have := hpow n (q - n • (m, w))
      rw [sub_add_cancel] at this
      exact neg_mem this
  · rw [Finset.sum_union hdisj, Finset.sum_congr rfl fun q hq => if_pos hq,
      Finset.sum_congr rfl fun q hq => if_neg (Finset.disjoint_right.1 hdisj hq), Finset.sum_map]
    simp [← Finset.smul_sum, hfix]

/-- Renaming the indices of a direct sum. -/
theorem isInternal_comp {ι V : Type*} [DecidableEq ι] [AddCommGroup V] {A : ι → AddSubgroup V}
    (hA : DirectSum.IsInternal A) (σ : ι ≃ ι) : DirectSum.IsInternal fun i => A (σ i) := by
  have h := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top fun i =>
    AddSubgroup.toIntSubmodule (A i)).1 hA
  have h1 : iSupIndep fun i => AddSubgroup.toIntSubmodule (A (σ i)) := h.1.comp σ.injective
  have h2 : ⨆ i, AddSubgroup.toIntSubmodule (A (σ i)) = ⊤ :=
    (σ.surjective.iSup_comp fun i => AddSubgroup.toIntSubmodule (A i)).trans h.2
  have h3 := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top h1 h2
  exact h3

/-- The regrading `(d, s) ↦ (d - 2 s, -s)` of the source, as a permutation of all bidegrees. -/
def regrading : ℤ × ℚ ≃ ℤ × ℚ where
  toFun p := (p.1 - 2 * ⌊p.2⌋, -p.2)
  invFun p := (p.1 + 2 * ⌊-p.2⌋, -p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- **The regraded module**: a bigraded module whose variable has bidegree `(0, 1)` becomes one
whose variable has the source's bidegree `(-2, -1)`. -/
def regraded (M : BigradedVModule 0 1) : BigradedVModule (-2) (-1) where
  carrier := M.carrier
  piece d s := M.piece (regrading (d, s)).1 (regrading (d, s)).2
  isInternal := isInternal_comp M.isInternal regrading
  X_smul_mem {d s x} hx := by
    have h : regrading (d + -2, s + -1) = ((regrading (d, s)).1 + 0, (regrading (d, s)).2 + 1) := by
      refine Prod.ext ?_ ?_
      · simp [regrading, ← sub_eq_add_neg]
        ring
      · simp [regrading, add_comm]
    rw [h]
    exact M.X_smul_mem hx

/-! ### Chains and classes -/

/-- The coefficient of a basis element in the differential of a chain. -/
theorem differential_apply {w : ℚ} (C : BigradedVComplex w) (z : C.Gen →₀ (ZMod 2)[X])
    (h : C.Gen) : C.differential z h = ∑ g, z g * C.coefficient g h := by
  classical
  rw [BigradedVComplex.differential, Finsupp.linearCombination_apply,
    Finsupp.sum_fintype _ _ (by simp), Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finsupp.smul_apply, smul_eq_mul, Finsupp.finsetSum_apply,
    Finset.sum_eq_single h (fun k _ hk => by simp [hk]) (by simp), Finsupp.single_eq_same]

/-- The homogeneous component of bidegree `(d, s)` of a chain. -/
noncomputable def component {w : ℚ} (C : BigradedVComplex w) (p : ℤ × ℚ)
    (z : C.Gen →₀ (ZMod 2)[X]) : C.Gen →₀ (ZMod 2)[X] :=
  Finsupp.equivFunOnFinite.symm fun g => ∑ n ∈ (z g).support,
    if C.maslov g = p.1 ∧ C.alexander g + n * w = p.2 then monomial n ((z g).coeff n) else 0

/-- The terms of a component. -/
theorem coeff_component {w : ℚ} (C : BigradedVComplex w) (p : ℤ × ℚ)
    (z : C.Gen →₀ (ZMod 2)[X]) (g : C.Gen) (n : ℕ) :
    (component C p z g).coeff n =
      if C.maslov g = p.1 ∧ C.alexander g + n * w = p.2 then (z g).coeff n else 0 := by
  change (∑ n ∈ (z g).support, _ : (ZMod 2)[X]).coeff n = _
  rw [finsetSum_coeff, Finset.sum_eq_single n]
  · split_ifs <;> simp
  · intro k _ hk
    split_ifs
    · rw [coeff_monomial, if_neg hk]
    · simp
  · intro h
    rw [notMem_support_iff.1 h]
    split_ifs <;> simp

/-- A component is homogeneous. -/
theorem isHomogeneous_component {w : ℚ} (C : BigradedVComplex w) (p : ℤ × ℚ)
    (z : C.Gen →₀ (ZMod 2)[X]) : C.IsHomogeneous p.1 p.2 (component C p z) := by
  intro g n hn
  rw [coeff_component] at hn
  by_contra h
  exact hn (if_neg h)

/-- The differential of a complex respects the components. -/
theorem differential_component {w : ℚ} {C : BigradedVComplex w} (hC : C.IsComplex) (p : ℤ × ℚ)
    (z : C.Gen →₀ (ZMod 2)[X]) :
    C.differential (component C p z) = component C (p.1 - 1, p.2) (C.differential z) := by
  refine Finsupp.ext fun h => Polynomial.ext fun n => ?_
  rw [coeff_component, differential_apply, differential_apply, finsetSum_coeff, finsetSum_coeff,
    Finset.ite_sum_zero]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [coeff_mul, coeff_mul, Finset.ite_sum_zero]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [coeff_component]
  by_cases hc : (C.coefficient g h).coeff q.2 = 0
  · simp [hc]
  · obtain ⟨h1, h2⟩ := hC.2 g h q.2 hc
    have h3 : (n : ℚ) = q.1 + q.2 := by
      exact_mod_cast (Finset.HasAntidiagonal.mem_antidiagonal.1 hq).symm
    have h4 : (C.maslov g = p.1 ∧ C.alexander g + q.1 * w = p.2) ↔
        C.maslov h = p.1 - 1 ∧ C.alexander h + n * w = p.2 := by
      rw [h1, ← h2, h3]
      exact and_congr (by omega) (by ring_nf)
    rw [if_congr h4 rfl rfl, ite_mul, zero_mul]

/-- A chain is the sum of its components. -/
theorem exists_sum_component {w : ℚ} (C : BigradedVComplex w) (z : C.Gen →₀ (ZMod 2)[X]) :
    ∃ I : Finset (ℤ × ℚ), ∑ p ∈ I, component C p z = z := by
  classical
  refine ⟨Finset.univ.biUnion fun g =>
    (z g).support.image fun n : ℕ => (C.maslov g, C.alexander g + n * w),
    Finsupp.ext fun g => Polynomial.ext fun n => ?_⟩
  rw [Finsupp.finsetSum_apply, finsetSum_coeff]
  simp only [coeff_component]
  rw [Finset.sum_eq_single (C.maslov g, C.alexander g + n * w), if_pos ⟨rfl, rfl⟩]
  · exact fun p _ hp => if_neg fun h => hp (Prod.ext h.1.symm h.2.symm)
  · intro h
    rw [if_pos ⟨rfl, rfl⟩]
    by_contra h0
    exact h (Finset.mem_biUnion.2 ⟨g, Finset.mem_univ g,
      Finset.mem_image.2 ⟨n, mem_support_iff.2 h0, rfl⟩⟩)

/-- The cycles of a complex are the kernel of its differential. -/
theorem cycles_eq_ker {w : ℚ} {C : BigradedVComplex w} (hC : C.IsComplex) :
    C.cycles = LinearMap.ker C.differential := by
  refine le_antisymm (Submodule.span_le.2 fun z hz => hz.1) fun z hz => ?_
  obtain ⟨I, hI⟩ := exists_sum_component C z
  rw [← hI]
  refine sum_mem fun p _ => Submodule.subset_span ⟨?_, p.1, p.2, isHomogeneous_component C p z⟩
  rw [LinearMap.mem_ker, differential_component hC, LinearMap.mem_ker.1 hz]
  refine Finsupp.ext fun g => Polynomial.ext fun n => ?_
  rw [coeff_component]
  exact ite_self _

/-- The boundaries of a complex are the image of its differential. -/
theorem boundaries_eq_range {w : ℚ} {C : BigradedVComplex w} (hC : C.IsComplex) :
    C.boundaries = LinearMap.range C.differential := by
  refine le_antisymm (Submodule.span_le.2 fun z hz => hz.1) ?_
  rintro _ ⟨y, rfl⟩
  obtain ⟨I, hI⟩ := exists_sum_component C y
  rw [← hI, map_sum]
  refine sum_mem fun p _ => Submodule.subset_span ⟨⟨_, rfl⟩, p.1 - 1, p.2, ?_⟩
  rw [differential_component hC]
  exact isHomogeneous_component C (p.1 - 1, p.2) _

/-- **The homology of a complex** is that of all cycles modulo all boundaries, and its elements of
one bidegree are the classes of the cycles of that bidegree. -/
theorem exists_homology_equiv : ∀ {w : ℚ} (C : BigradedVComplex w), C.IsComplex →
    ∃ e : (LinearMap.ker C.differential ⧸
        (LinearMap.range C.differential).comap (LinearMap.ker C.differential).subtype)
          ≃ₗ[(ZMod 2)[X]] C.homology,
      ∀ d s x, e x ∈ C.homologyPiece d s ↔ ∃ z : LinearMap.ker C.differential,
        C.IsHomogeneous d s z ∧ Submodule.Quotient.mk z = x := by
  intro w C hC
  have key : ∀ Z B, C.cycles = Z → C.boundaries = B →
      ∃ e : (Z ⧸ B.comap Z.subtype) ≃ₗ[(ZMod 2)[X]] C.homology, ∀ d s x,
        e x ∈ C.homologyPiece d s ↔
          ∃ z : Z, C.IsHomogeneous d s z ∧ Submodule.Quotient.mk z = x := by
    rintro _ _ rfl rfl
    exact ⟨LinearEquiv.refl _ _, fun _ _ _ => Iff.rfl⟩
  exact key _ _ (cycles_eq_ker hC) (boundaries_eq_range hC)

/-- The class of a cycle. -/
noncomputable def classOf {w : ℚ} (C : BigradedVComplex w) :
    C.cycles →ₗ[(ZMod 2)[X]] C.homology :=
  Submodule.mkQ _

/-- Every class is that of a cycle. -/
theorem classOf_surjective {w : ℚ} (C : BigradedVComplex w) : Function.Surjective (classOf C) :=
  Submodule.mkQ_surjective _

/-- The differential of a cycle is zero. -/
theorem differential_cycle {w : ℚ} {C : BigradedVComplex w} (z : C.cycles) :
    C.differential z = 0 :=
  LinearMap.mem_ker.1 (Submodule.span_le.2 (fun _ h => h.1) z.2)

/-- A class is zero exactly when its cycle is a boundary. -/
theorem classOf_eq_zero_iff {w : ℚ} {C : BigradedVComplex w} (hC : C.IsComplex) {z : C.cycles} :
    classOf C z = 0 ↔ ∃ y, C.differential y = z := by
  refine (Submodule.Quotient.mk_eq_zero _).trans ?_
  rw [Submodule.mem_comap, boundaries_eq_range hC]
  rfl

/-- A basis element has its own bidegree. -/
theorem isHomogeneous_single {w : ℚ} (C : BigradedVComplex w) (g : C.Gen) :
    C.IsHomogeneous (C.maslov g) (C.alexander g) (Finsupp.single g 1) := by
  classical
  intro h n hn
  rw [Finsupp.single_apply] at hn
  split_ifs at hn with e
  · subst e
    rw [coeff_one] at hn
    obtain rfl : n = 0 := by
      by_contra h0
      exact hn (if_neg h0)
    simp
  · exact absurd (coeff_zero n) hn

/-- A basis element without an arrow is a cycle. -/
noncomputable def cycle {w : ℚ} (C : BigradedVComplex w) (g : C.Gen)
    (hg : ∀ h, C.coefficient g h = 0) : C.cycles :=
  ⟨Finsupp.single g 1, Submodule.subset_span ⟨LinearMap.mem_ker.2 (Finsupp.ext fun h => by
    classical
    rw [differential_apply, Finset.sum_eq_single g (fun k _ hk => by simp [hk.symm]) (by simp)]
    simp [hg]), _, _, isHomogeneous_single C g⟩⟩

/-- Its class has the bidegree of the basis element. -/
theorem classOf_cycle_mem {w : ℚ} (C : BigradedVComplex w) (g : C.Gen)
    (hg : ∀ h, C.coefficient g h = 0) {d : ℤ} {s : ℚ} (hd : C.maslov g = d)
    (hs : C.alexander g = s) : classOf C (cycle C g hg) ∈ C.homologyPiece d s := by
  subst hd hs
  exact ⟨cycle C g hg, isHomogeneous_single C g, rfl⟩

/-! ### One arrow -/

/-- Two generators `x` and `y` of bidegrees `(1, k w)` and `(0, 0)`, with `x ↦ v ^ k y`. -/
noncomputable abbrev arrow (w : ℚ) (k : ℕ) : BigradedVComplex w where
  Gen := Fin 2
  fintype := inferInstance
  maslov g := if g = 0 then 1 else 0
  alexander g := if g = 0 then k * w else 0
  coefficient g h := if g = 0 ∧ h = 1 then X ^ k else 0

/-- An arrow is a complex. -/
theorem isComplex_arrow (w : ℚ) (k : ℕ) : (arrow w k).IsComplex := by
  refine ⟨fun (g l : Fin 2) => Finset.sum_eq_zero fun (h : Fin 2) _ => ?_,
    fun (g h : Fin 2) n hn => ?_⟩
  · fin_cases h <;> simp
  · fin_cases g <;> fin_cases h <;> simp [coeff_X_pow] at hn ⊢
    exact .inl hn

/-- **One arrow**: if `x` has the image `v ^ k y`, the homology is `F[v] / (v ^ k)` on the class of
`y`, of bidegree `(0, 0)`. -/
theorem arrow_homology : ∀ (w : ℚ) (k : ℕ), ∃ y ∈ (arrow w k).homologyPiece 0 0,
    (∀ p : (ZMod 2)[X], p • y = 0 ↔ X ^ k ∣ p) ∧
      ∀ h : (arrow w k).homology, ∃ p : (ZMod 2)[X], h = p • y := by
  classical
  intro w k
  have hd : ∀ z : Fin 2 →₀ (ZMod 2)[X],
      (arrow w k).differential z = Finsupp.single (1 : Fin 2) (z 0 * X ^ k) := fun z => by
    refine Finsupp.ext fun (h : Fin 2) => (differential_apply (arrow w k) z h).trans ?_
    change ∑ g : Fin 2, _ = _
    fin_cases h <;> simp
  let y := cycle (arrow w k) (1 : Fin 2) fun _ => by simp
  refine ⟨classOf _ y, classOf_cycle_mem _ _ _ rfl rfl, fun p => ?_, fun h => ?_⟩
  · rw [← map_smul, classOf_eq_zero_iff (isComplex_arrow w k)]
    constructor
    · rintro ⟨z, hz⟩
      have h1 := DFunLike.congr_fun ((hd z).symm.trans hz) (1 : Fin 2)
      exact ⟨z (0 : Fin 2), by simpa [y, cycle, mul_comm] using h1.symm⟩
    · rintro ⟨q, rfl⟩
      refine ⟨Finsupp.single (0 : Fin 2) q, (hd _).trans ?_⟩
      simp [y, cycle, mul_comm]
  · obtain ⟨z, rfl⟩ := classOf_surjective _ h
    have h0 := (hd z).symm.trans (differential_cycle z)
    rw [Finsupp.single_eq_zero] at h0
    have h1 := (mul_eq_zero.1 h0).resolve_right (pow_ne_zero k X_ne_zero)
    refine ⟨(z : Fin 2 →₀ (ZMod 2)[X]) 1, ?_⟩
    rw [← map_smul]
    refine congrArg _ (Subtype.ext (Finsupp.ext fun (g : Fin 2) => ?_))
    fin_cases g
    · exact h1.trans (by simp [y, cycle])
    · simp [y, cycle]

/-- The target of an arrow with coefficient one is a boundary, so nothing is left. -/
theorem arrow_acyclic : ∀ w : ℚ, Subsingleton (arrow w 0).homology := by
  intro w
  obtain ⟨y, -, hy, hall⟩ := arrow_homology w 0
  refine subsingleton_of_forall_eq 0 fun h => ?_
  obtain ⟨p, rfl⟩ := hall h
  exact (hy p).2 (by simp)

/-! ### The unknot and the trefoil -/

/-- **The homology of the unknot** is free over `F[U]` on a class of bidegree `(0, 0)`. -/
theorem circle_homology :
    ∃ x ∈ circle.complex.homologyPiece 0 0, ∀ h : circle.complex.homology,
      ∃! p : (ZMod 2)[X], h = p • x := by
  obtain ⟨⟨⟨g⟩, hs⟩, hval⟩ := ComplexSanity.circle_gen
  have h0 := ComplexSanity.circle_differential.2
  have hd : ∀ z, circle.complex.differential z = 0 := fun z => Finsupp.ext fun h => by
    rw [differential_apply]
    simp [h0]
  refine ⟨_, classOf_cycle_mem _ g (h0 g) (hval g).1 (hval g).2.1, fun h => ?_⟩
  obtain ⟨z, rfl⟩ := classOf_surjective _ h
  have hz : z = (z : circle.complex.Gen →₀ (ZMod 2)[X]) g • cycle _ g (h0 g) :=
    Subtype.ext (Finsupp.ext fun k => by
      obtain rfl := hs.elim g k
      simp [cycle])
  refine ⟨(z : circle.complex.Gen →₀ (ZMod 2)[X]) g, ?_, fun p hp => ?_⟩
  · exact (congrArg _ hz).trans (map_smul _ _ _)
  · have h1 : classOf _ (z - p • cycle _ g (h0 g)) = 0 := by
      rw [map_sub, map_smul, sub_eq_zero]
      exact hp
    obtain ⟨y, hy⟩ := (classOf_eq_zero_iff (ComplexSanity.complex_even circle).1).1 h1
    rw [hd] at hy
    have h2 := DFunLike.congr_fun hy g
    simp [cycle] at h2
    exact (sub_eq_zero.1 h2.symm).symm

/-- **The homology of the trefoil**: a free summand over `F[U]` on a class of bidegree `(0, 1)`
and a class of bidegree `(-2, -1)` that is killed by `U`. -/
theorem trefoil_homology :
    ∃ x ∈ PlatTrefoil.diagram.complex.homologyPiece 0 1,
      ∃ y ∈ PlatTrefoil.diagram.complex.homologyPiece (-2) (-1),
        (X : (ZMod 2)[X]) • y = 0 ∧
        ∀ h : PlatTrefoil.diagram.complex.homology,
          ∃! p : (ZMod 2)[X] × ZMod 2, h = p.1 • x + C p.2 • y := by
  classical
  obtain ⟨a, b, c, hall, ⟨-, ma, aa⟩, ⟨-, mb, -⟩, ⟨-, mc, ac⟩, ha, hb, hc⟩ :=
    PlatTrefoil.complex_values
  have hD := (ComplexSanity.complex_even PlatTrefoil.diagram).1
  generalize PlatTrefoil.diagram.complex = D at *
  have hab : a ≠ b := fun e => by rw [e] at ma; omega
  have hac : a ≠ c := fun e => by rw [e] at ma; omega
  have hbc : b ≠ c := fun e => by rw [e] at mb; omega
  have hd : ∀ z, D.differential z = Finsupp.single c (z b * X) := fun z => Finsupp.ext fun h => by
    rw [differential_apply, Finset.sum_eq_single b (fun g _ hg => ?_) (by simp), hb,
      Finsupp.single_apply]
    · by_cases e : h = c
      · subst e
        simp
      · rw [if_neg e, if_neg (Ne.symm e), mul_zero]
    · rcases hall g with rfl | rfl | rfl
      · rw [ha, mul_zero]
      · exact absurd rfl hg
      · rw [hc, mul_zero]
  refine ⟨_, classOf_cycle_mem D a ha ma aa, _, classOf_cycle_mem D c hc mc ac, ?_, fun h => ?_⟩
  · rw [← map_smul, classOf_eq_zero_iff hD]
    refine ⟨Finsupp.single b 1, ?_⟩
    rw [hd]
    simp [cycle]
  · obtain ⟨z, rfl⟩ := classOf_surjective _ h
    have hzb : (z : D.Gen →₀ (ZMod 2)[X]) b = 0 := by
      have := differential_cycle z
      rw [hd, Finsupp.single_eq_zero] at this
      exact (mul_eq_zero.1 this).resolve_right X_ne_zero
    have key : ∀ p : (ZMod 2)[X] × ZMod 2,
        classOf D z = p.1 • classOf D (cycle D a ha) + C p.2 • classOf D (cycle D c hc) ↔
        p = ((z : D.Gen →₀ (ZMod 2)[X]) a, ((z : D.Gen →₀ (ZMod 2)[X]) c).coeff 0) := by
      intro p
      rw [← sub_eq_zero, ← map_smul, ← map_smul, ← map_add, ← map_sub, classOf_eq_zero_iff hD]
      refine ⟨?_, fun e => ⟨Finsupp.single b (divX ((z : D.Gen →₀ (ZMod 2)[X]) c)),
        Finsupp.ext fun g => ?_⟩⟩
      · rintro ⟨y, hy⟩
        rw [hd] at hy
        have h1 := DFunLike.congr_fun hy a
        have h2 := congrArg (fun q => coeff q 0) (DFunLike.congr_fun hy c)
        simp [cycle, hac, hac.symm] at h1 h2
        exact Prod.ext (sub_eq_zero.1 h1.symm).symm (sub_eq_zero.1 h2.symm).symm
      · subst e
        rw [hd]
        rcases hall g with rfl | rfl | rfl
        · simp [cycle, hac]
        · simp [cycle, hab, hzb, hbc]
        · have := divX_mul_X_add ((z : D.Gen →₀ (ZMod 2)[X]) g)
          simp [cycle, hac.symm]
          exact eq_sub_of_add_eq this
    exact ⟨_, (key _).2 rfl, fun p hp => (key p).1 hp⟩

/-! ### Bidegrees -/

/-- The variable keeps the Maslov grading of a class and raises its Alexander grading by its own
degree. -/
theorem X_smul_mem_homologyPiece : ∀ {w : ℚ} (C : BigradedVComplex w) (d : ℤ) (s : ℚ)
    (x : C.homology), x ∈ C.homologyPiece d s →
      (X : (ZMod 2)[X]) • x ∈ C.homologyPiece d (s + w) :=
  fun C d s x hx => by simpa using C.homology.X_smul_mem hx

/-- The elements of bidegree `(d, s)` after the regrading `(d, s) ↦ (d - 2 s, -s)` of the
source. -/
def regradedPiece (C : BigradedVComplex 1) (d s : ℤ) : Set C.homology :=
  C.homologyPiece (d - 2 * s) (-s)

/-- After the regrading `U` lowers the Maslov grading by two and the Alexander grading by one. -/
theorem X_smul_mem_regradedPiece : ∀ (C : BigradedVComplex 1) (d s : ℤ) (x : C.homology),
    x ∈ regradedPiece C d s → (X : (ZMod 2)[X]) • x ∈ regradedPiece C (d - 2) (s - 1) := by
  intro C d s x hx
  have h := X_smul_mem_homologyPiece C _ _ x hx
  have h1 : d - 2 - 2 * (s - 1) = d - 2 * s := by ring
  have h2 : -((s - 1 : ℤ) : ℚ) = -s + 1 := by push_cast; ring
  rw [regradedPiece, h1, h2]
  exact h

/-- **The homology after the regrading** is a bigraded module in the sense of the introduction, with
the pieces given by the source's formula. -/
theorem mem_regraded_piece : ∀ (C : BigradedVComplex 1) (d s : ℤ) (x : C.homology),
    x ∈ (regraded C.homology).piece d s ↔ x ∈ regradedPiece C d s := by
  intro C d s x
  change x ∈ C.homology.piece (d - 2 * ⌊(s : ℚ)⌋) (-s) ↔ _
  rw [Int.floor_intCast]
  rfl

/-- **The invariant of the right-handed trefoil** in the gradings of the introduction: a class of
bidegree `(0, 1)` killed by `U`, and the powers of `U` times a class of bidegree `(-2, -1)`. -/
theorem trefoil_regraded :
    ∃ x ∈ regradedPiece PlatTrefoil.diagram.complex (-2) (-1),
      ∃ y ∈ regradedPiece PlatTrefoil.diagram.complex 0 1,
        (X : (ZMod 2)[X]) • y = 0 ∧
        ∀ h : PlatTrefoil.diagram.complex.homology,
          ∃! p : (ZMod 2)[X] × ZMod 2, h = p.1 • x + C p.2 • y := by
  obtain ⟨x, hx, y, hy, h⟩ := trefoil_homology
  refine ⟨x, ?_, y, ?_, h⟩
  · rw [regradedPiece]
    norm_num
    exact hx
  · rw [regradedPiece]
    norm_num
    exact hy

/-- **The homology of a complex is the direct sum of its pieces**: every class is a sum of
homogeneous classes, and homogeneous classes of distinct bidegrees add up to zero only if each
does. -/
theorem homology_splitting : ∀ {w : ℚ} (C : BigradedVComplex w), C.IsComplex →
    (∀ x : C.homology, x ∈ AddSubmonoid.closure (⋃ p : ℤ × ℚ, C.homologyPiece p.1 p.2)) ∧
      ∀ (T : Finset (ℤ × ℚ)) (x : ℤ × ℚ → C.homology),
        (∀ p ∈ T, x p ∈ C.homologyPiece p.1 p.2) → ∑ p ∈ T, x p = 0 → ∀ p ∈ T, x p = 0 :=
  fun C _ => bigradedVModule_splitting C.homology

/-- The homology over `F[U, V] / (U V)` of the extension of scalars of a complex contains that over
one variable as a retract, linearly over `t ↦ V` and `U ↦ 0`, with the same bidegrees. -/
theorem homology_extendScalars : ∀ C : BigradedVComplex 1, C.IsComplex →
    ∃ (ι : C.homology →ₛₗ[UVRing.ofV] C.extendScalars.homology)
      (π : C.extendScalars.homology →ₛₗ[UVRing.onV] C.homology),
      (∀ x, π (ι x) = x) ∧
        ∀ d s x, ι x ∈ C.extendScalars.homologyPiece d s ↔ x ∈ C.homologyPiece d s := by
  intro C hC
  have hT : C.extendScalars.onVDifferential = C.differential := by
    refine Finsupp.lhom_ext fun g r => ?_
    rw [← Finsupp.smul_single_one g r, map_smul, map_smul, C.onVDifferential_extendScalars,
      BigradedVComplex.differential, Finsupp.linearCombination_single, one_smul]
  have key := C.exists_retract_homology
  rw [hT] at key
  obtain ⟨ι, π, h1, -, h2⟩ := key
  obtain ⟨e, he⟩ := exists_homology_equiv C hC
  refine ⟨ι.comp e.symm.toLinearMap, e.toLinearMap.comp π, fun x => by simp [h1], fun d s x => ?_⟩
  refine ((h2 d s _).trans (Iff.trans ?_ (he d s _).symm)).trans (by rw [e.apply_symm_apply])
  simp only [IsHomogeneous, mul_one]
  rfl

/-! ### Isomorphisms -/

/-- The inverse of an isomorphism of bigraded homologies is one. -/
theorem isHomologyIso_symm : ∀ {w : ℚ} {C C' : BigradedVComplex w}
    (e : C.homology ≃ₗ[(ZMod 2)[X]] C'.homology), IsHomologyIso e → IsHomologyIso e.symm := by
  intro w C C' e he d s
  rw [← he d s, Set.image_image]
  simp

/-- The identity and composites of isomorphisms of bigraded homologies are such. -/
theorem isHomologyIso_trans : ∀ {w : ℚ} {C C' C'' : BigradedVComplex w}
    (e : C.homology ≃ₗ[(ZMod 2)[X]] C'.homology) (e' : C'.homology ≃ₗ[(ZMod 2)[X]] C''.homology),
    IsHomologyIso (LinearEquiv.refl (ZMod 2)[X] C.homology) ∧
      (IsHomologyIso e → IsHomologyIso e' → IsHomologyIso (e.trans e')) := by
  refine fun e e' => ⟨fun d s => Set.image_id _, fun he he' d s => ?_⟩
  rw [← he' d s, ← he d s, Set.image_image]
  rfl

/-- A complex with one generator, of bidegree `(d, s)`. -/
noncomputable abbrev point (w : ℚ) (d : ℤ) (s : ℚ) : BigradedVComplex w :=
  ⟨Unit, inferInstance, fun _ => d, fun _ => s, fun _ _ => 0⟩

/-- A complex with one generator. -/
theorem isComplex_point (w : ℚ) (d : ℤ) (s : ℚ) : (point w d s).IsComplex :=
  ⟨fun _ _ => by simp, fun _ _ _ h => absurd (coeff_zero _) h⟩

/-- An isomorphism from the free module on a class of bidegree `(d, s)` to that on one of bidegree
`(d', s')` moves `s` to `s'` plus a natural number. -/
theorem le_of_isHomologyIso_point {d d' : ℤ} {s s' : ℚ}
    {e : (point 1 d s).homology ≃ₗ[(ZMod 2)[X]] (point 1 d' s').homology} (he : IsHomologyIso e) :
    d' = d ∧ s' ≤ s := by
  have hx : classOf _ (cycle (point 1 d s) () fun _ => rfl) ≠ 0 := fun h => by
    obtain ⟨y, hy⟩ := (classOf_eq_zero_iff (isComplex_point 1 d s)).1 h
    have := DFunLike.congr_fun hy ()
    rw [differential_apply] at this
    simp [cycle] at this
  obtain ⟨z, hz, e'⟩ := (he d s).subset ⟨_, classOf_cycle_mem (point 1 d s) () (fun _ => rfl)
    rfl rfl, rfl⟩
  have hz0 : (z : Unit →₀ (ZMod 2)[X]) () ≠ 0 := fun h => hx (e.map_eq_zero_iff.1 (by
    rw [← e', show z = 0 from Subtype.ext (Finsupp.ext fun _ => h)]
    exact map_zero (classOf _)))
  obtain ⟨n, hn⟩ := not_forall.1 fun h => hz0 (Polynomial.ext h)
  obtain ⟨h1, h2⟩ := hz () n hn
  exact ⟨h1, by rw [← h2]; simp⟩

/-- **Isomorphisms keep the bidegrees**: the free modules on one class are isomorphic only if the
classes have the same bidegree. -/
theorem exists_isHomologyIso_point : ∀ (d d' : ℤ) (s s' : ℚ),
    (∃ e : (point 1 d s).homology ≃ₗ[(ZMod 2)[X]] (point 1 d' s').homology, IsHomologyIso e) ↔
      d = d' ∧ s = s' := by
  refine fun d d' s s' => ⟨fun ⟨e, he⟩ => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := le_of_isHomologyIso_point (isHomologyIso_symm e he)
    exact ⟨h1, le_antisymm h2 (le_of_isHomologyIso_point he).2⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨LinearEquiv.refl _ _, fun _ _ => Set.image_id _⟩

/-- Renaming the basis, with gradings and coefficients, gives an isomorphism of bigraded
homologies. -/
theorem exists_isHomologyIso_of_equiv : ∀ {w : ℚ} {C C' : BigradedVComplex w} (σ : C.Gen ≃ C'.Gen),
    (∀ g, C'.maslov (σ g) = C.maslov g) → (∀ g, C'.alexander (σ g) = C.alexander g) →
      (∀ g h, C'.coefficient (σ g) (σ h) = C.coefficient g h) →
        ∃ e : C.homology ≃ₗ[(ZMod 2)[X]] C'.homology, IsHomologyIso e := by
  intro w C C' σ hM hA hc
  let φ : (C.Gen →₀ (ZMod 2)[X]) ≃ₗ[(ZMod 2)[X]] C'.Gen →₀ (ZMod 2)[X] := Finsupp.domLCongr σ
  have hφ : ∀ z g, φ z (σ g) = z g := fun z g => by simp [φ]
  have hd : ∀ z, C'.differential (φ z) = φ (C.differential z) := fun z => Finsupp.ext fun h => by
    obtain ⟨h, rfl⟩ := σ.surjective h
    rw [hφ, differential_apply, differential_apply, ← σ.sum_comp]
    exact Finset.sum_congr rfl fun g _ => by rw [hφ, hc]
  have hom : ∀ d s z, C'.IsHomogeneous d s (φ z) ↔ C.IsHomogeneous d s z := fun d s z => by
    refine σ.forall_congr_right.symm.trans ?_
    simp only [hφ, hM, hA, IsHomogeneous]
  have hspan : ∀ {P P' : Submodule (ZMod 2)[X] _}, (∀ z, φ z ∈ P' ↔ z ∈ P) →
      (Submodule.span (ZMod 2)[X] {z | z ∈ P ∧ ∃ d s, C.IsHomogeneous d s z}).map
        (φ : _ →ₗ[(ZMod 2)[X]] _) =
          Submodule.span (ZMod 2)[X] {z | z ∈ P' ∧ ∃ d s, C'.IsHomogeneous d s z} := fun h => by
    rw [Submodule.map_span]
    refine congrArg _ (Set.ext fun z => ⟨?_, fun hz => ⟨φ.symm z, ?_, φ.apply_symm_apply z⟩⟩)
    · rintro ⟨z, ⟨hz, d, s, hz'⟩, rfl⟩
      exact ⟨(h z).2 hz, d, s, (hom d s z).2 hz'⟩
    · obtain ⟨z, rfl⟩ := φ.surjective z
      obtain ⟨hz, d, s, hz'⟩ := hz
      rw [φ.symm_apply_apply]
      exact ⟨(h z).1 hz, d, s, (hom d s z).1 hz'⟩
  have hcyc : C.cycles.map (φ : _ →ₗ[(ZMod 2)[X]] _) = C'.cycles := hspan fun z => by
    rw [LinearMap.mem_ker, LinearMap.mem_ker, hd, φ.map_eq_zero_iff]
  have hbd : C.boundaries.map (φ : _ →ₗ[(ZMod 2)[X]] _) = C'.boundaries := hspan fun z => by
    refine ⟨fun ⟨y, hy⟩ => ⟨φ.symm y, φ.injective ?_⟩, fun ⟨y, hy⟩ => ⟨φ y, by rw [hd, hy]⟩⟩
    rw [← hd, φ.apply_symm_apply, hy]
  let f := φ.ofSubmodules _ _ hcyc
  refine ⟨Submodule.Quotient.equiv _ _ f ?_, fun d s => Set.ext fun x => ⟨?_, ?_⟩⟩
  · refine le_antisymm ?_ fun z hz => ⟨f.symm z, ?_, f.apply_symm_apply z⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact hbd.le ⟨z, hz, rfl⟩
    · obtain ⟨y, hy, hyz⟩ := hbd.ge hz
      rwa [← show (f.symm z : C.Gen →₀ (ZMod 2)[X]) = y from φ.injective
        ((congrArg Subtype.val (f.apply_symm_apply z)).trans hyz.symm)] at hy
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨f z, (hom d s z).2 hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨_, ⟨f.symm z, (hom d s _).1 ?_, rfl⟩, congrArg (classOf C') (f.apply_symm_apply z)⟩
    rwa [show φ (f.symm z) = z from congrArg Subtype.val (f.apply_symm_apply z)]

/-- **Two diagrams of the unknot** have isomorphic bigraded homologies: the circle and the circle
with a curl, whose one state chooses a corner. -/
theorem circle_iso_curl :
    ∃ e : circle.complex.homology ≃ₗ[(ZMod 2)[X]] ComplexSanity.curl.complex.homology,
      IsHomologyIso e := by
  obtain ⟨⟨⟨g⟩, hs⟩, hg⟩ := ComplexSanity.circle_gen
  obtain ⟨⟨g'⟩, hs', hg'⟩ := ComplexSanity.curl_gen
  have h0 := ComplexSanity.circle_differential.2
  have hC := (ComplexSanity.complex_even ComplexSanity.curl).1
  refine exists_isHomologyIso_of_equiv ⟨fun _ => g', fun _ => g, fun x => hs.elim g x,
    fun x => hs'.elim g' x⟩ (fun x => ?_) (fun x => ?_) fun x y => ?_
  · exact (hg' g').2.1.trans (hg x).1.symm
  · exact (hg' g').2.2.trans (hg x).2.1.symm
  · rw [h0]
    refine Polynomial.ext fun n => by_contra fun hn => ?_
    have h1 : _ = ComplexSanity.curl.complex.maslov g' - 1 := (hC.2 _ _ n hn).1
    exact absurd h1 (ne_of_gt (sub_one_lt _))

/-- **The homology tells the trefoil from the unknot**, even without its gradings: a class that is
not zero is killed by `U`. -/
theorem circle_not_iso_trefoil :
    IsEmpty (circle.complex.homology ≃ₗ[(ZMod 2)[X]] PlatTrefoil.diagram.complex.homology) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨x, -, hx⟩ := circle_homology
  obtain ⟨y, -, z, -, hz, hy⟩ := trefoil_homology
  obtain ⟨p, hp, -⟩ := hx (e.symm z)
  have h0 : (X : (ZMod 2)[X]) * p = 0 :=
    (hx 0).unique (by rw [mul_smul, ← hp, ← map_smul, hz, map_zero]) (zero_smul _ _).symm
  have hz0 : z = 0 := by
    rw [← e.apply_symm_apply z, hp, (mul_eq_zero.1 h0).resolve_left X_ne_zero, zero_smul, map_zero]
  have := (hy 0).unique (y₁ := (0, 1)) (y₂ := (0, 0)) (by simp [hz0]) (by simp)
  exact one_ne_zero (Prod.ext_iff.1 this).2

end VHomologySanity

end BorderedKnot
