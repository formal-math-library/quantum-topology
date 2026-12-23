import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Amplitude.FlatCokernel
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Amplitude.FreeNear
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Amplitude.SplitPairs
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Split pairs from the Tor amplitude

If the linear complex of a semifree algebra with Noetherian `H₀` stays exact above degree one
after every tensor product and its homology in degree one is finitely generated, the classes of
pairs form a projective module, so near every prime there are split pairs.

* `DerivedGeometry.Amplitude.exists_splitPairs`: the statement.
-/

universe u

open CategoryTheory TensorProduct

namespace DerivedGeometry.Amplitude

variable {k : Type u} [CommRing k] {A : CommDGAlgCat.{u} k} (G : FreeGenerators A) {n : ℕ}
  (x : Fin n → A.zeroCycles)

variable [Algebra ℚ k]

/-- The linear part of a cycle of degree zero, in the piece of degree zero. -/
noncomputable def covectorImage (i : Fin n) : G.linearPiece 0 :=
  ⟨G.linearPart (x i).1, (G.mem_linearPiece).2 fun _ hj =>
    G.linearPart_apply_eq_zero (x i).2.1 (by exact_mod_cast hj)⟩

/-- The differential of the cone on the covectors, out of degree one. -/
noncomputable def pairDiff :
    G.linearPiece 1 × (Fin n → A.zeroHomology) →ₗ[A.zeroHomology] G.linearPiece 0 :=
  (G.linearDiff 0).coprod (-Fintype.linearCombination A.zeroHomology (covectorImage G x))

theorem coe_pairDiff (q : G.linearPiece 1 × (Fin n → A.zeroHomology)) :
    (pairDiff G x q).1 = G.linearD q.1.1 - ∑ i, q.2 i • G.linearPart (x i).1 := by
  simp [pairDiff, Fintype.linearCombination_apply, covectorImage, FreeGenerators.coe_linearDiff,
    sub_eq_add_neg]

theorem mem_ker_pairDiff {q : G.linearPiece 1 × (Fin n → A.zeroHomology)} :
    q ∈ LinearMap.ker (pairDiff G x) ↔ IsPair G x q.1.1 q.2 := by
  rw [LinearMap.mem_ker, ← Subtype.coe_inj, coe_pairDiff, ZeroMemClass.coe_zero, sub_eq_zero]
  exact ⟨fun h => ⟨q.1.2, h⟩, fun h => h.2⟩

/-- If the classes of the cycles generate `H₀`, the cone has no homology in degree zero. -/
theorem surjective_pairDiff (hx : Function.Surjective (Presentation.classMap x)) :
    Function.Surjective (pairDiff G x) := by
  have key : ∀ i, G.degree i = 0 →
      ∃ q, (pairDiff G x q).1 = Finsupp.single i 1 := fun i hi => by
    obtain ⟨p, hp⟩ := hx (G.classZero (G.gen i))
    have hm : G.gen i ∈ A.obj.deg 0 := by simpa [hi] using G.gen_mem i
    obtain ⟨c, hc, hdc⟩ := (G.classZero_eq_zero_iff
      (sub_mem hm (Presentation.substitution_mem x p))).1
        (by rw [map_sub, Presentation.classZero_substitution, hp, sub_self])
    refine ⟨(⟨G.linearPart c, (G.mem_linearPiece).2 fun j hj =>
      G.linearPart_apply_eq_zero hc (by exact_mod_cast hj)⟩,
      fun l => - Presentation.classMap x (MvPolynomial.pderiv l p)), ?_⟩
    rw [coe_pairDiff, ← G.linearPart_d, hdc, map_sub, G.linearPart_gen,
      Presentation.linearPart_substitution]
    simp
  intro w
  have hw : w.1 ∈ (LinearMap.range (pairDiff G x)).map (G.linearPiece 0).subtype := by
    rw [← w.1.sum_single]
    refine Submodule.sum_mem _ fun i hi => ?_
    show Finsupp.single i (w.1 i) ∈ _
    rw [← Finsupp.smul_single_one]
    refine Submodule.smul_mem _ _ ?_
    obtain ⟨q, hq⟩ := key i (by_contra fun h =>
      Finsupp.mem_support_iff.1 hi ((G.mem_linearPiece).1 w.2 i h))
    exact ⟨pairDiff G x q, LinearMap.mem_range_self _ q, hq⟩
  obtain ⟨_, ⟨q, rfl⟩, hq⟩ := hw
  exact ⟨q, Subtype.ext hq⟩

/-- The boundaries among the pairs. -/
noncomputable def pairBoundary :
    G.linearPiece 2 →ₗ[A.zeroHomology] LinearMap.ker (pairDiff G x) :=
  ((LinearMap.inl A.zeroHomology _ (Fin n → A.zeroHomology)).comp (G.linearDiff 1)).codRestrict _
    fun η => (mem_ker_pairDiff G x).2
      ⟨(G.linearDiff 1 η).2, by simp [FreeGenerators.coe_linearDiff, G.linearD_linearD]⟩

theorem subtype_pairBoundary :
    (LinearMap.ker (pairDiff G x)).subtype.comp (pairBoundary G x) =
      (LinearMap.inl A.zeroHomology _ (Fin n → A.zeroHomology)).comp (G.linearDiff 1) :=
  LinearMap.subtype_comp_codRestrict _ _ _

/-- The module of classes of pairs. -/
abbrev PairClasses : Type u :=
  (LinearMap.ker (pairDiff G x)) ⧸ LinearMap.range (pairBoundary G x)

/-- Exactness of the tensored complex above degree one. -/
def IsExactAfterTensor : Prop :=
  ∀ (N : Type u) [AddCommGroup N] [Module A.zeroHomology N] (d : ℕ),
    Function.Exact ((G.linearDiff (d + 2)).lTensor N) ((G.linearDiff (d + 1)).lTensor N)

/-- The homology of degree one is finitely generated. -/
def IsFiniteDegreeOne : Prop :=
  ∃ (m : ℕ) (z : Fin m → G.LinearModule), (∀ j, z j ∈ G.linearPiece 1 ∧ G.linearD (z j) = 0) ∧
    ∀ w ∈ G.linearPiece 1, G.linearD w = 0 →
      ∃ (c : Fin m → A.zeroHomology) (η : G.LinearModule), η ∈ G.linearPiece 2 ∧
        w = ∑ j, c j • z j + G.linearD η

theorem finite_pairClasses [IsNoetherianRing A.zeroHomology] (hfin : IsFiniteDegreeOne G) :
    Module.Finite A.zeroHomology (PairClasses G x) := by
  obtain ⟨m, z, hz, hspan⟩ := hfin
  let cov : PairClasses G x →ₗ[A.zeroHomology] (Fin n → A.zeroHomology) :=
    Submodule.liftQ _ ((LinearMap.snd _ _ _).comp (LinearMap.ker (pairDiff G x)).subtype) (by
      rintro _ ⟨η, rfl⟩
      rfl)
  let zr : Fin m → LinearMap.ker (pairDiff G x) := fun j =>
    ⟨(⟨z j, (hz j).1⟩, 0), (mem_ker_pairDiff G x).2 ⟨(hz j).1, by simp [(hz j).2]⟩⟩
  let zc : Fin m → PairClasses G x := fun j => (LinearMap.range (pairBoundary G x)).mkQ (zr j)
  refine ⟨Submodule.fg_of_fg_map_of_fg_inf_ker cov (IsNoetherian.noetherian _) ?_⟩
  rw [top_inf_eq, show LinearMap.ker cov = Submodule.span A.zeroHomology (Set.range zc) from
    le_antisymm ?_ ?_]
  · exact Submodule.fg_span (Set.finite_range _)
  · intro q hq
    obtain ⟨⟨⟨w, v⟩, hwv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain rfl : v = 0 := hq
    have hp := (mem_ker_pairDiff G x).1 hwv
    obtain ⟨c, η, hη, hwe⟩ := hspan w.1 w.2 (by simpa using hp.2)
    have he : Submodule.Quotient.mk ⟨(w, (0 : Fin n → A.zeroHomology)), hwv⟩ =
        ∑ j, c j • zc j := by
      rw [show ∑ j, c j • zc j =
        (LinearMap.range (pairBoundary G x)).mkQ (∑ j, c j • zr j) by simp [zc]]
      refine (Submodule.Quotient.eq _).2
        (LinearMap.mem_range.2 ⟨⟨η, hη⟩, Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)⟩)
      · simp [pairBoundary, FreeGenerators.coe_linearDiff, hwe, zr, Prod.fst_sum]
      · simp [pairBoundary, Prod.snd_sum, zr]
    rw [he]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    rfl

theorem projective_ker_pairDiff (hx : Function.Surjective (Presentation.classMap x)) :
    Module.Projective A.zeroHomology (LinearMap.ker (pairDiff G x)) := by
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property (pairDiff G x) LinearMap.id
    (surjective_pairDiff G x hx)
  refine Module.Projective.of_split (LinearMap.ker (pairDiff G x)).subtype
    ((LinearMap.id - σ.comp (pairDiff G x)).codRestrict _ fun q => ?_) ?_
  · refine LinearMap.ext fun q => Subtype.ext ?_
    show q.1 - σ (pairDiff G x q.1) = q.1
    rw [LinearMap.mem_ker.1 q.2, map_zero, sub_zero]
  · rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, LinearMap.comp_apply, LinearMap.id_apply,
      ← LinearMap.comp_apply, hσ, LinearMap.id_apply, sub_self]

theorem projective_pairClasses [IsNoetherianRing A.zeroHomology]
    (hx : Function.Surjective (Presentation.classMap x)) (hexact : IsExactAfterTensor G)
    (hfin : IsFiniteDegreeOne G) : Module.Projective A.zeroHomology (PairClasses G x) := by
  have := projective_ker_pairDiff G x hx
  have := finite_pairClasses G x hfin
  have : Module.FinitePresentation A.zeroHomology (PairClasses G x) :=
    Module.finitePresentation_of_finite _ _
  refine LinearMap.projective_quotient_range_of_lTensor_exact (G.linearDiff 2) (pairBoundary G x)
    fun N _ _ c => ⟨fun hc => (hexact N 0 c).1 ?_, ?_⟩
  · have h := congrArg ((((LinearMap.fst _ _ (Fin n → A.zeroHomology)).comp
      (LinearMap.ker (pairDiff G x)).subtype)).lTensor N) hc
    rwa [map_zero, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, LinearMap.comp_assoc,
      subtype_pairBoundary, ← LinearMap.comp_assoc, LinearMap.fst_comp_inl,
      LinearMap.id_comp] at h
  · rintro ⟨e, rfl⟩
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
      show (pairBoundary G x).comp (G.linearDiff 2) = 0 from LinearMap.ext fun w => Subtype.ext <|
        Prod.ext (Subtype.ext (by
          simp [pairBoundary, FreeGenerators.coe_linearDiff, G.linearD_linearD])) (by
          simp [pairBoundary]),
      LinearMap.lTensor_zero, LinearMap.zero_apply]

/-- The untensored complex is exact above degree one. -/
theorem exists_primitive_of_exact (hexact : IsExactAfterTensor G) (d : ℕ)
    (z : G.linearPiece (d + 2)) (hz : G.linearDiff (d + 1) z = 0) :
    ∃ η, G.linearDiff (d + 2) η = z := by
  have lid : ∀ (e : ℕ) (q : A.zeroHomology ⊗[A.zeroHomology] G.linearPiece (e + 1)),
      TensorProduct.lid A.zeroHomology _ ((G.linearDiff e).lTensor A.zeroHomology q) =
        G.linearDiff e (TensorProduct.lid A.zeroHomology _ q) := fun e q => by
    induction q using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add a b ha hb => simp [ha, hb]
  obtain ⟨η, hη⟩ := (hexact A.zeroHomology d ((1 : A.zeroHomology) ⊗ₜ z)).1
    (by rw [LinearMap.lTensor_tmul, hz, tmul_zero])
  exact ⟨_, (lid (d + 2) η).symm.trans (by rw [hη]; simp)⟩

/-- Contractions of the boundaries exist in every positive degree. -/
theorem exists_contraction [IsNoetherianRing A.zeroHomology]
    (hx : Function.Surjective (Presentation.classMap x)) (hexact : IsExactAfterTensor G)
    (hfin : IsFiniteDegreeOne G) (d : ℕ) :
    ∃ h : G.linearPiece (d + 1) →ₗ[A.zeroHomology] G.linearPiece (d + 2),
      ∀ z, G.linearDiff (d + 1) (h (G.linearDiff (d + 1) z)) = G.linearDiff (d + 1) z := by
  induction d with
  | zero =>
    have := projective_pairClasses G x hx hexact hfin
    obtain ⟨σ, hσ⟩ := Module.projective_lifting_property (pairDiff G x) LinearMap.id
      (surjective_pairDiff G x hx)
    obtain ⟨j, hj⟩ := Module.projective_lifting_property
      (LinearMap.range (pairBoundary G x)).mkQ LinearMap.id (Submodule.mkQ_surjective _)
    let P : G.linearPiece 1 × (Fin n → A.zeroHomology) →ₗ[A.zeroHomology]
        LinearMap.ker (pairDiff G x) :=
      (LinearMap.id - σ.comp (pairDiff G x)).codRestrict _ fun q => by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, LinearMap.comp_apply,
          LinearMap.id_apply, ← LinearMap.comp_apply, hσ, LinearMap.id_apply, sub_self]
    let r : LinearMap.ker (pairDiff G x) →ₗ[A.zeroHomology] LinearMap.range (pairBoundary G x) :=
      (LinearMap.id - j.comp (LinearMap.range (pairBoundary G x)).mkQ).codRestrict _ fun q => by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, LinearMap.sub_apply, map_sub,
          LinearMap.comp_apply, LinearMap.id_apply, ← LinearMap.comp_apply _ j, hj,
          LinearMap.id_apply, sub_self]
    obtain ⟨h, hh⟩ := Module.projective_lifting_property (pairBoundary G x).rangeRestrict
      (r.comp (P.comp (LinearMap.inl A.zeroHomology _ (Fin n → A.zeroHomology))))
      (pairBoundary G x).surjective_rangeRestrict
    refine ⟨h, fun z => ?_⟩
    have h₁ : pairBoundary G x (h (G.linearDiff 1 z)) = pairBoundary G x z := by
      have h₂ := congrArg Subtype.val (LinearMap.congr_fun hh (G.linearDiff 1 z))
      have hP : P (G.linearDiff 1 z, 0) = pairBoundary G x z := Subtype.ext (by
        have h0 : pairDiff G x (G.linearDiff 1 z, 0) = 0 := (mem_ker_pairDiff G x).2
          ⟨(G.linearDiff 1 z).2, by simp [FreeGenerators.coe_linearDiff, G.linearD_linearD]⟩
        simp [P, h0, pairBoundary])
      simp only [LinearMap.comp_apply, LinearMap.codRestrict_apply, LinearMap.inl_apply, hP, r,
        LinearMap.sub_apply, LinearMap.id_apply, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self _ z), map_zero, sub_zero,
        LinearMap.rangeRestrict] at h₂
      exact h₂
    exact congrArg Prod.fst (congrArg Subtype.val h₁)
  | succ d ih =>
    obtain ⟨h, hh⟩ := ih
    let P : G.linearPiece (d + 2) →ₗ[A.zeroHomology] LinearMap.range (G.linearDiff (d + 2)) :=
      (LinearMap.id - h.comp (G.linearDiff (d + 1))).codRestrict _ fun q =>
        exists_primitive_of_exact G hexact d _ (by
          rw [LinearMap.sub_apply, map_sub, LinearMap.comp_apply, hh, LinearMap.id_apply,
            sub_self])
    obtain ⟨h', hh'⟩ := Module.projective_lifting_property (G.linearDiff (d + 2)).rangeRestrict P
      (G.linearDiff (d + 2)).surjective_rangeRestrict
    refine ⟨h', fun z => ?_⟩
    have h₂ := congrArg Subtype.val (LinearMap.congr_fun hh' (G.linearDiff (d + 2) z))
    have h0 : G.linearDiff (d + 1) (G.linearDiff (d + 2) z) = 0 :=
      Subtype.ext (by simp [FreeGenerators.coe_linearDiff, G.linearD_linearD])
    refine h₂.trans ?_
    show G.linearDiff (d + 2) z - h (G.linearDiff (d + 1) (G.linearDiff (d + 2) z)) = _
    rw [h0, map_zero, sub_zero]

/-- **Split pairs.** Near every prime of `H₀` there are split pairs. -/
theorem exists_splitPairs [IsNoetherianRing A.zeroHomology]
    (hx : Function.Surjective (Presentation.classMap x)) (hexact : IsExactAfterTensor G)
    (hfin : IsFiniteDegreeOne G) (p : Ideal A.zeroHomology) [p.IsPrime] :
    ∃ g ∉ p, Nonempty (SplitPairs G x g) := by
  classical
  have := projective_pairClasses G x hx hexact hfin
  have := finite_pairClasses G x hfin
  obtain ⟨g, hg, m, b, c, hbc, hgen⟩ :=
    Module.exists_dual_pairs_notMem (M := PairClasses G x) p
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property (pairDiff G x) LinearMap.id
    (surjective_pairDiff G x hx)
  choose q hq using fun j => Submodule.Quotient.mk_surjective _ (b j)
  choose h hh using exists_contraction G x hx hexact hfin
  let res : ∀ d, G.LinearModule →ₗ[A.zeroHomology] G.linearPiece d := fun d =>
    Finsupp.restrictDom A.zeroHomology A.zeroHomology {i | G.degree i = d}
  have hres : ∀ d (w : G.linearPiece d), res d w.1 = w := fun d =>
    LinearMap.congr_fun (Finsupp.restrictDom_comp_subtype {i | G.degree i = d})
  let P : G.linearPiece 1 × (Fin n → A.zeroHomology) →ₗ[A.zeroHomology]
      LinearMap.ker (pairDiff G x) :=
    (LinearMap.id - σ.comp (pairDiff G x)).codRestrict _ fun w => by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, LinearMap.comp_apply,
        LinearMap.id_apply, ← LinearMap.comp_apply, hσ, LinearMap.id_apply, sub_self]
  let e : Fin m → G.linearPiece 1 × (Fin n → A.zeroHomology) →ₗ[A.zeroHomology] A.zeroHomology :=
    fun l => (c l).comp ((LinearMap.range (pairBoundary G x)).mkQ.comp P)
  have he : ∀ (l : Fin m) (w : LinearMap.ker (pairDiff G x)),
      e l w.1 = c l (Submodule.Quotient.mk w) := fun l w => by
    have hP : P w.1 = w := Subtype.ext (by simp [P, LinearMap.mem_ker.1 w.2])
    simp [e, hP]
  have hsplit : ∀ (l : Fin m) (z : G.LinearModule) (v : Fin n → A.zeroHomology),
      e l (res 1 z, 0) + ∑ i, v i * e l (0, Pi.single i 1) = e l (res 1 z, v) := fun l z v => by
    have : (res 1 z, v) = (res 1 z, 0) + ∑ i, v i • ((0 : G.linearPiece 1), Pi.single i (1 :
        A.zeroHomology)) := by
      refine Prod.ext (by simp [Prod.fst_sum]) (funext fun i => ?_)
      simp [Prod.snd_sum, Pi.single_apply]
    rw [this, map_add, map_sum]
    simp only [map_smul, smul_eq_mul]
  refine ⟨g, hg, ⟨{
    rank := m
    ω := fun j => (q j).1.1.1
    u := fun j => (q j).1.2
    isPair := fun j => (mem_ker_pairDiff G x).1 (q j).2
    liftChain := (G.linearPiece 1).subtype.comp
      ((LinearMap.fst _ _ _).comp (σ.comp (res 0)))
    liftCovector := fun i => (LinearMap.proj i).comp ((LinearMap.snd _ _ _).comp (σ.comp (res 0)))
    liftChain_mem := fun w => (σ (res 0 w)).1.2
    linearD_lift := fun w hw => by
      have h' := congrArg Subtype.val (LinearMap.congr_fun hσ (res 0 w))
      rw [LinearMap.comp_apply, coe_pairDiff, LinearMap.id_apply] at h'
      exact h'.trans (congrArg Subtype.val (hres 0 ⟨w, hw⟩))
    coord := fun l => (e l).comp ((LinearMap.inl _ _ _).comp (res 1))
    coordCovector := fun l i => e l (0, Pi.single i 1)
    coord_basic := fun j l => ?_
    coord_boundary := fun η hη l => ?_
    exists_eq := fun z v hzv => ?_
    contract := fun d => (G.linearPiece (d + 1)).subtype.comp (match d with
      | 0 => (0 : G.LinearModule →ₗ[A.zeroHomology] G.linearPiece 1)
      | d + 1 => (h d).comp (res (d + 1)))
    contract_mem := fun d w => Subtype.prop _
    linearD_contract := fun d hd z hz => ?_
    exact := fun d hd z hz hdz => ?_ }⟩⟩
  · show e l (res 1 (q j).1.1.1, 0) + ∑ i, (q j).1.2 i * e l (0, Pi.single i 1) = _
    rw [hsplit, hres 1 (q j).1.1]
    refine (he l (q j)).trans ?_
    rw [hq, hbc]
  · have h0 := he l (pairBoundary G x ⟨η, hη⟩)
    rw [(Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self _ _), map_zero] at h0
    show e l (res 1 (G.linearD η), 0) = 0
    rwa [show res 1 (G.linearD η) = G.linearDiff 1 ⟨η, hη⟩ from hres 1 (G.linearDiff 1 ⟨η, hη⟩)]
  · let w : LinearMap.ker (pairDiff G x) :=
      ⟨(⟨z, hzv.1⟩, v), (mem_ker_pairDiff G x).2 hzv⟩
    have hmk : Submodule.Quotient.mk (g • w) =
        (Submodule.Quotient.mk (∑ l, c l (Submodule.Quotient.mk w) • q l) : PairClasses G x) := by
      rw [Submodule.Quotient.mk_smul, hgen]
      simp only [← Submodule.mkQ_apply, map_sum, map_smul]
      exact Finset.sum_congr rfl fun l _ => by rw [Submodule.mkQ_apply, Submodule.mkQ_apply, hq]
    obtain ⟨cw, hcw⟩ : ∃ cw : Fin m → A.zeroHomology,
        ∀ l, c l (Submodule.Quotient.mk w) = cw l := ⟨_, fun _ => rfl⟩
    simp only [hcw] at hmk
    obtain ⟨η, hη⟩ := (Submodule.Quotient.eq _).1 hmk
    have hc : ∀ l, e l (res 1 z, 0) + ∑ i, v i * e l (0, Pi.single i 1) = cw l := fun l => by
      rw [hsplit, hres 1 ⟨z, hzv.1⟩]
      exact (he l w).trans (hcw l)
    refine ⟨η.1, η.2, ?_, fun i => ?_⟩
    · have := congrArg (fun r => (r : LinearMap.ker (pairDiff G x)).1.1.1) hη
      simp only [LinearMap.comp_apply, LinearMap.inl_apply, hc]
      simp [pairBoundary, FreeGenerators.coe_linearDiff, Prod.fst_sum, w] at this
      rw [this]
      abel
    · have := congrArg (fun r => (r : LinearMap.ker (pairDiff G x)).1.2 i) hη
      simp only [LinearMap.comp_apply, LinearMap.inl_apply, hc]
      simp [pairBoundary, Prod.snd_sum, w, Finset.sum_apply] at this
      linear_combination -this
  · obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    have := congrArg Subtype.val (hh d ⟨z, hz⟩)
    simp only [FreeGenerators.coe_linearDiff] at this
    show G.linearD (h d (res (d + 1) (G.linearD z))).1 = G.linearD z
    rwa [show res (d + 1) (G.linearD z) = G.linearDiff (d + 1) ⟨z, hz⟩ from
      hres (d + 1) (G.linearDiff (d + 1) ⟨z, hz⟩)]
  · obtain ⟨d, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
    obtain ⟨η, hη⟩ := exists_primitive_of_exact G hexact d ⟨z, hz⟩ (Subtype.ext hdz)
    exact ⟨η.1, η.2, (congrArg Subtype.val hη).symm⟩

end DerivedGeometry.Amplitude
