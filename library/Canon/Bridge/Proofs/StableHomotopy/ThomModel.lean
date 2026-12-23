import Canon.AlgebraicTopology.StableHomotopy.MadsenTillmann
import Canon.Bridge.Proofs.StableHomotopy.Spectrum
import Canon.Bridge.Proofs.StableHomotopy.ThomChart
import Canon.Lemmas.StableHomotopy.HomotopicHomeomorph
import Canon.Other.Proofs.StableHomotopy.ThomContraction

/-!
# The two models of Thom spectra

A Thom spectrum of discs over frames, for a group `Γ`, is compared with a Thom spectrum of the
other part of the library, of one-point compactified fibres, for a group `K`: the coordinates are matched by
an equivalence, the added ones in reverse order, and a vector inside the ball goes to the
projection of the field `gain` to the complement of the frame. This commutes strictly with the
structure maps. On every level it is homotopic to the map by the radial field, which is a
homeomorphism when the groups and the universal spaces agree.

## Main definitions

* `StiefelThom.Comparison`: the data of the comparison; `StiefelThom.Comparison.Section`: the
  data of its inverse.
* `StiefelThom.Comparison.spectrumMap`: the map of spectra.

## Main statements

* `StiefelThom.Comparison.weakEquivalences_spectrumMap`: it is a weak equivalence when there is
  a section.
-/

noncomputable section

open CategoryTheory OnePoint Topology Filter Matrix
open scoped unitInterval

open Canon.StableHomotopy (Ambient Frame ThomDatum UniversalSpace ballClass gain frameProj
  raiseBall)

namespace StiefelThom

variable {ι : Type} {N q : ℕ}

/-- The coordinates of the two models, the added ones in reverse order. -/
def coordEquiv (e : ι ≃ Fin N) (q : ℕ) : ι ⊕ Fin q ≃ Fin q ⊕ Fin N :=
  (Equiv.sumCongr e Fin.revPerm).trans (Equiv.sumComm _ _)

@[simp]
theorem coordEquiv_inl (e : ι ≃ Fin N) (i : ι) :
    coordEquiv e q (Sum.inl i) = Sum.inr (e i) :=
  rfl

@[simp]
theorem coordEquiv_inr (e : ι ≃ Fin N) (a : Fin q) :
    coordEquiv e q (Sum.inr a) = Sum.inl a.rev :=
  rfl

/-- A vector in the coordinates of the other model. -/
def reindex (e : ι ≃ Fin N) (u : Fin q ⊕ Fin N → ℝ) : Ambient ι q :=
  u ∘ coordEquiv e q

variable [Fintype ι]

theorem reindex_dotProduct (e : ι ≃ Fin N) (u v : Fin q ⊕ Fin N → ℝ) :
    reindex e u ⬝ᵥ reindex e v = u ⬝ᵥ v :=
  (coordEquiv e q).sum_comp fun k => u k * v k

variable [DecidableEq ι] {P : Type} {e : ι ≃ Fin N}

/-- The frame of a point of a disc bundle, in the other model. -/
def reindexFrame (e : ι ≃ Fin N) (x : Disc P true q N N) : Frame ι q :=
  ⟨fun i => reindex e (x.1.2.1ᵀ (e i)), fun i j => by
    refine (reindex_dotProduct e _ _).trans ?_
    refine ((congrFun (congrFun x.2.1 (e i)) (e j))).trans ?_
    rw [Matrix.one_apply]
    exact if_congr e.injective.eq_iff rfl rfl⟩

theorem reindexFrame_dotProduct (x : Disc P true q N N) (i : ι) :
    (reindexFrame e x).1 i ⬝ᵥ reindex e x.1.2.2 = 0 :=
  (reindex_dotProduct e _ _).trans (congrFun (x.2.2.1 rfl) (e i))

theorem continuous_reindexFrame [TopologicalSpace P] :
    Continuous (reindexFrame e : Disc P true q N N → Frame ι q) :=
  Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun k =>
    (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).matrix_elem _ _) _

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_reindex [TopologicalSpace P] :
    Continuous fun x : Disc P true q N N => reindex e x.1.2.2 :=
  continuous_pi fun k => (continuous_apply _).comp
    (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))

end StiefelThom

namespace Canon.StableHomotopy

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ}

/-- The projection to the complement of the plane of a frame depends only on the plane. -/
theorem frameProj_smul (A : Matrix.orthogonalGroup ι ℝ) (f : Frame ι q) (w : Ambient ι q) :
    frameProj (A • f) w = frameProj f w := by
  refine congrArg (w - ·) ?_
  have h : ∀ i k, ∑ j, (A : Matrix ι ι ℝ) j i * (A : Matrix ι ι ℝ) j k =
      if i = k then 1 else 0 := fun i k => by
    simpa [Matrix.mul_apply, Matrix.one_apply] using
      congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' ι ℝ).1 A.2) i) k
  calc ∑ j, ((A • f).1 j ⬝ᵥ w) • (A • f).1 j
      = ∑ j, ∑ i, ∑ k, ((A : Matrix ι ι ℝ) j i * (A : Matrix ι ι ℝ) j k) •
          (f.1 i ⬝ᵥ w) • f.1 k := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Frame.smul_coe, sum_dotProduct, smul_dotProduct, smul_eq_mul, Finset.sum_smul,
          Finset.smul_sum, Finset.sum_mul, smul_smul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by congr 1; ring
    _ = ∑ i, (f.1 i ⬝ᵥ w) • f.1 i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm, Finset.sum_eq_single i (fun k _ hk => ?_) (by simp)]
        · rw [← Finset.sum_smul, h, if_pos rfl, one_smul]
        · rw [← Finset.sum_smul, h, if_neg (Ne.symm hk), zero_smul]

/-- The field in between the projection of `gain` and the radial field. -/
def fieldAt (τ : unitInterval) (f : Frame ι q) (u : Ambient ι q) : Ambient ι q :=
  (1 - (τ : ℝ)) • frameProj f (gain u) + (τ : ℝ) • (√(1 - u ⬝ᵥ u))⁻¹ • u

theorem fieldAt_zero (f : Frame ι q) (u : Ambient ι q) :
    fieldAt 0 f u = frameProj f (gain u) := by
  simp [fieldAt]

theorem fieldAt_smul (τ : unitInterval) (A : Matrix.orthogonalGroup ι ℝ) (f : Frame ι q)
    (u : Ambient ι q) : fieldAt τ (A • f) u = fieldAt τ f u := by
  rw [fieldAt, frameProj_smul, fieldAt]

theorem dotProduct_fieldAt (τ : unitInterval) (f : Frame ι q) {u : Ambient ι q}
    (hu : ∀ i, f.1 i ⬝ᵥ u = 0) (i : ι) : f.1 i ⬝ᵥ fieldAt τ f u = 0 := by
  simp [fieldAt, dotProduct_add, dotProduct_smul, dotProduct_frameProj, hu]

omit [DecidableEq ι] in
/-- A field that stretches a new height commutes with the suspension. -/
theorem ballClass_raise (t : unitInterval) (W Φ : Ambient ι q) {Φ' : Ambient ι (q + 1)}
    (h : (2 * (t : ℝ) - 1) ^ 2 < 1 → W ⬝ᵥ W < 1 →
      Φ' = Sum.elim (fun i => Φ (Sum.inl i))
        (Fin.cons ((2 * (t : ℝ) - 1) / (1 - |2 * (t : ℝ) - 1|)) fun a => Φ (Sum.inr a))) :
    ballClass (raiseBall (2 * (t : ℝ) - 1) W) Φ' = suspendVector q (t, ballClass W Φ) := by
  have hr : (2 * (t : ℝ) - 1) ^ 2 ≤ 1 := by nlinarith [t.2.1, t.2.2]
  have hd := raiseBall_dotProduct hr W
  by_cases hin : W ⬝ᵥ W < 1 ∧ t ≠ 0 ∧ t ≠ 1
  · obtain ⟨hW, h0, h1⟩ := hin
    have hr' : (2 * (t : ℝ) - 1) ^ 2 < 1 := by
      have ht : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun e => h0 (Subtype.ext e.symm)
      have ht' : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun e => h1 (Subtype.ext e)
      nlinarith
    rw [ballClass_of_lt (by rw [hd]; nlinarith), ballClass_of_lt hW, h hr' hW]
    let y := (splitFirst q).symm ((2 * (t : ℝ) - 1) / (1 - |2 * (t : ℝ) - 1|), Φ)
    have hy : suspensionChart q y = (t, ((Φ : Ambient ι q) : OnePoint (Ambient ι q))) := by
      simp [suspensionChart, y, intervalChart_stretch h0 h1]
    rw [suspendVector, ← hy, collapseMap,
      (isOpenEmbedding_suspensionChart q).injective.extend_apply]
    rfl
  · rw [ballClass_of_not_lt, suspendVector_collapse]
    · by_cases hW : W ⬝ᵥ W < 1
      · exact (em (t = 0)).imp id fun h0 => Or.inl (by_contra fun h1 => hin ⟨hW, h0, h1⟩)
      · exact Or.inr (Or.inr (ballClass_of_not_lt hW _))
    · rw [hd]
      intro hlt
      refine hin ⟨by nlinarith, ?_, ?_⟩ <;> rintro rfl <;> norm_num at hlt

end Canon.StableHomotopy

open Canon.StableHomotopy (fieldAt fieldAt_zero fieldAt_smul dotProduct_fieldAt continuous_ballClass
  exists_bound_convex exists_bound_gain exists_bound_div_sqrt dotProduct_frameProj_of_orthogonal)

namespace StiefelThom

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : Type} [Group Γ] {N : ℕ}

/-- The data of a comparison of a Thom spectrum of discs with one of the other model: matched
coordinates, a homomorphism under which the representations agree, an equivariant map to the
universal space, and an element of the group for each sign of a point, by which the image is
translated. -/
structure Comparison (ρ : Γ →* orthogonalGroup (Fin N) ℝ) (P : Type) [TopologicalSpace P]
    [MulAction Γ P] (D : ThomDatum ι) where
  /-- The matching of the coordinates. -/
  e : ι ≃ Fin N
  /-- The homomorphism. -/
  hom : Γ →* D.K
  ρ_hom : ∀ γ i j, (D.ρ (hom γ)).1 i j = (ρ γ).1 (e i) (e j)
  /-- The map to the universal space. -/
  toSpace : C(P, UniversalSpace D.K)
  toSpace_smul : ∀ γ p, toSpace (γ • p) = hom γ • toSpace p
  /-- The sign of a point. -/
  sgn : C(P, ℤˣ)
  /-- The translation of a sign. -/
  shift : ℤˣ → D.K
  shift_mem : ∀ γ p, shift (sgn (γ • p)) * hom γ * (shift (sgn p))⁻¹ ∈ D.N

namespace Comparison

variable {ρ : Γ →* orthogonalGroup (Fin N) ℝ} {P : Type} [TopologicalSpace P] [MulAction Γ P]
  {D : ThomDatum ι} (C : Comparison ρ P D) {q : ℕ}

theorem reindexFrame_smul (γ : Γ) (x : Disc P true q N N) :
    reindexFrame C.e (Disc.smul ρ γ x) = D.ρ (C.hom γ) • reindexFrame C.e x := by
  refine Subtype.ext (funext fun i => funext fun k => ?_)
  rw [Frame.smul_coe, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, C.ρ_hom]
  show (x.1.2.1 * (ρ γ⁻¹).1) (coordEquiv C.e q k) (C.e i) = _
  rw [Matrix.mul_apply, map_inv]
  refine Eq.trans ?_ (C.e.sum_comp fun c =>
    (ρ γ).1 (C.e i) c * x.1.2.1 (coordEquiv C.e q k) c).symm
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

/-- The point before translation. -/
def plainPoint (τ : I) (x : Disc P true q N N) : D.Point q :=
  ⟨(C.toSpace x.1.1, reindexFrame C.e x, ballClass (reindex C.e x.1.2.2)
    (fieldAt τ (reindexFrame C.e x) (reindex C.e x.1.2.2))), fun w hw i => by
    obtain ⟨-, rfl⟩ := Canon.StableHomotopy.ballClass_eq_coe hw
    exact dotProduct_fieldAt τ _ (reindexFrame_dotProduct x) i⟩

/-- The image of a point. -/
def point (τ : I) (x : Disc P true q N N) : D.Point q :=
  C.shift (C.sgn x.1.1) • C.plainPoint τ x

theorem point_infty (τ : I) {x : Disc P true q N N} (h : x.1.2.2 ⬝ᵥ x.1.2.2 = 1) :
    (C.point τ x).1.2.2 = ∞ :=
  Canon.StableHomotopy.ballClass_of_not_lt (by rw [reindex_dotProduct, h]; exact lt_irrefl 1) _

theorem plainPoint_smul (τ : I) (γ : Γ) (x : Disc P true q N N) :
    C.plainPoint τ (Disc.smul ρ γ x) = C.hom γ • C.plainPoint τ x := by
  refine Subtype.ext (Prod.ext (C.toSpace_smul γ x.1.1)
    (Prod.ext (C.reindexFrame_smul γ x) ?_))
  show ballClass (reindex C.e x.1.2.2)
    (fieldAt τ (reindexFrame C.e (Disc.smul ρ γ x)) (reindex C.e x.1.2.2)) = _
  rw [C.reindexFrame_smul, fieldAt_smul]
  rfl

theorem continuous_point :
    Continuous fun z : I × Disc P true q N N => C.point z.1 z.2 := by
  have hF : Continuous fun z : I × Disc P true q N N => reindexFrame C.e z.2 :=
    continuous_reindexFrame.comp continuous_snd
  have hu : Continuous fun z : I × Disc P true q N N => reindex C.e z.2.1.2.2 :=
    continuous_reindex.comp continuous_snd
  have hv : Continuous fun z : I × Disc P true q N N =>
      ballClass (reindex C.e z.2.1.2.2)
        (fieldAt z.1 (reindexFrame C.e z.2) (reindex C.e z.2.1.2.2)) := by
    refine continuous_ballClass hu ?_ (exists_bound_convex (fun z => z.1.2) (fun M => ?_)
      fun M => ?_)
    · refine ((continuousOn_const.sub
        (continuous_subtype_val.comp continuous_fst).continuousOn).smul ?_).add
          ((continuous_subtype_val.comp continuous_fst).continuousOn.smul ((ContinuousOn.inv₀
            (Real.continuous_sqrt.comp (continuous_const.sub (hu.dotProduct hu))).continuousOn
            fun z hz => (Real.sqrt_pos.2 (sub_pos.2 hz)).ne').smul hu.continuousOn))
      exact Canon.StableHomotopy.continuous_frameProj.comp_continuousOn (hF.continuousOn.prodMk
        (Canon.StableHomotopy.continuousOn_gain.comp hu.continuousOn fun z hz => hz))
    · obtain ⟨b, hb, h⟩ := exists_bound_gain (ι := ι) q M
      refine ⟨b, hb, fun z hz hM => h _ hz ?_⟩
      rwa [dotProduct_frameProj_of_orthogonal _ (reindexFrame_dotProduct z.2)] at hM
    · obtain ⟨b, hb, h⟩ := exists_bound_div_sqrt M
      refine ⟨b, hb, fun z hz hM => h _ (Finset.sum_nonneg fun k _ => mul_self_nonneg _) hz ?_⟩
      rwa [dotProduct_smul, smul_eq_mul, mul_comm, ← div_eq_mul_inv] at hM
  have hp : Continuous fun z : I × Disc P true q N N => C.plainPoint z.1 z.2 :=
    Continuous.subtype_mk ((C.toSpace.continuous.comp
      ((continuous_fst.comp continuous_subtype_val).comp continuous_snd)).prodMk (hF.prodMk hv)) _
  have hs : Continuous fun z : ℤˣ × D.Point q => C.shift z.1 • z.2 :=
    continuous_prod_of_discrete_left.2 fun g => (D.continuous_smul_point (C.shift g) : _)
  exact hs.comp ((C.sgn.continuous.comp
    ((continuous_fst.comp continuous_subtype_val).comp continuous_snd)).prodMk hp)

theorem rel_point (τ : I) (a b : Disc P true q N N ⊕ Unit) (h : Rel ρ a b) :
    (D.thomSetoid q) (Sum.elim (C.point τ)
        (fun _ => ⟨(UniversalSpace.point, Frame.standard ι q, ∞),
          fun w hw => absurd hw.symm (coe_ne_infty w)⟩) a)
      (Sum.elim (C.point τ)
        (fun _ => ⟨(UniversalSpace.point, Frame.standard ι q, ∞),
          fun w hw => absurd hw.symm (coe_ne_infty w)⟩) b) := by
  rcases h with h | ⟨γ, rfl⟩
  · refine Or.inl ⟨?_, ?_⟩
    · rcases a with x | u
      exacts [C.point_infty τ h.1, rfl]
    · rcases b with x | u
      exacts [C.point_infty τ h.2, rfl]
  · rcases a with x | u
    · refine Or.inr ⟨_, C.shift_mem γ x.1.1, ?_⟩
      show _ • (C.shift _ • C.plainPoint τ x) = C.shift _ • C.plainPoint τ (Disc.smul ρ γ x)
      rw [C.plainPoint_smul, smul_smul, smul_smul, inv_mul_cancel_right]
      rfl
    · exact Or.inl ⟨rfl, rfl⟩

/-- The map of Thom spaces at a stage of the homotopy to the radial field. -/
def classFun (τ : I) : Space ρ P true N q → D.ThomSpace q :=
  Quotient.map' (Sum.elim (C.point τ) fun _ => ⟨(UniversalSpace.point, Frame.standard ι q, ∞),
    fun w hw => absurd hw.symm (coe_ne_infty w)⟩) (C.rel_point τ)

theorem continuous_classFun :
    Continuous fun z : Space ρ P true N q × I => C.classFun z.2 z.1 := by
  refine isQuotientMap_quotient_mk'.continuous_lift_prod_left ?_
  have h' : Continuous (Sum.elim (fun p : Disc P true q N N × I => C.point p.2 p.1)
      (fun _ : Unit × I => (⟨(UniversalSpace.point, Frame.standard ι q, ∞),
        fun w hw => absurd hw.symm (coe_ne_infty w)⟩ : D.Point q)) ∘
        (Homeomorph.sumProdDistrib : (Disc P true q N N ⊕ Unit) × I ≃ₜ _)) :=
    ((C.continuous_point.comp continuous_swap).sumElim continuous_const).comp
      (Homeomorph.continuous _)
  refine (continuous_quotient_mk'.comp h').congr ?_
  rintro ⟨x | u, t⟩ <;> rfl

theorem continuous_classFun_apply (τ : I) :
    Continuous fun z : Space ρ P true N q => C.classFun τ z := by
  have h : Continuous fun z : Space ρ P true N q => (z, τ) := continuous_id.prodMk continuous_const
  exact Continuous.comp (f := fun z : Space ρ P true N q => (z, τ))
    (g := fun w : Space ρ P true N q × I => C.classFun w.2 w.1) C.continuous_classFun h

theorem classFun_mk (τ : I) (x : Disc P true q N N) :
    C.classFun τ (Space.mk ρ x) = Quotient.mk (D.thomSetoid q) (C.point τ x) :=
  rfl

theorem classFun_base (τ : I) : C.classFun τ (Space.base ρ) = D.basePoint q :=
  rfl

theorem reindexFrame_raise (t : I) (x : Disc P true q N N) :
    reindexFrame C.e (Disc.raise t x) = (reindexFrame C.e x).raise := by
  refine Subtype.ext (funext fun i => funext fun k => ?_)
  rcases k with j | a
  · exact snocRow_inr _ _ _
  · induction a using Fin.cases with
    | zero => simp [reindexFrame, reindex, Frame.raise, Disc.raise, Fin.rev_zero]
    | succ a => simp [reindexFrame, reindex, Frame.raise, Disc.raise, Fin.rev_succ]

theorem reindex_raise (t : I) (x : Disc P true q N N) :
    reindex C.e (Disc.raise t x).1.2.2 = raiseBall (2 * (t : ℝ) - 1) (reindex C.e x.1.2.2) := by
  funext k
  rcases k with j | a
  · rfl
  · induction a using Fin.cases with
    | zero => simp [reindex, raiseBall, Disc.raise, Fin.rev_zero]
    | succ a => simp [reindex, raiseBall, Disc.raise, Fin.rev_succ]

/-- The comparison commutes with the structure maps. -/
theorem plainPoint_raise (t : I) (x : Disc P true q N N) :
    C.plainPoint 0 (Disc.raise t x) = D.suspendPoint (t, C.plainPoint 0 x) := by
  refine Subtype.ext (Prod.ext rfl (Prod.ext (C.reindexFrame_raise t x) ?_))
  show ballClass (reindex C.e (Disc.raise t x).1.2.2) (fieldAt 0 (reindexFrame C.e (Disc.raise t x))
      (reindex C.e (Disc.raise t x).1.2.2)) = _
  rw [C.reindexFrame_raise, C.reindex_raise, fieldAt_zero]
  refine (Canon.StableHomotopy.ballClass_raise t _ _ fun hr _ => ?_).trans rfl
  rw [Canon.StableHomotopy.gain_raiseBall hr, Canon.StableHomotopy.frameProj_raise, fieldAt_zero]

/-- The comparison commutes with the structure maps. -/
theorem classFun_structFun (t : I) (z : Space ρ P true N q) :
    C.classFun 0 (Space.structFun ρ (t, z)) = D.suspendClass (t, C.classFun 0 z) := by
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · show C.classFun 0 (Space.structFun ρ (t, Space.mk ρ x)) =
        D.suspendClass (t, C.classFun 0 (Space.mk ρ x))
      rw [Space.structFun_mk, C.classFun_mk, C.classFun_mk]
      refine congrArg (Quotient.mk _) ?_
      show C.shift (C.sgn x.1.1) • C.plainPoint 0 (Disc.raise t x) =
        D.suspendPoint (t, C.shift (C.sgn x.1.1) • C.plainPoint 0 x)
      rw [C.plainPoint_raise, D.smul_suspendPoint]
    · show C.classFun 0 (Space.structFun ρ (t, Space.base ρ)) =
        D.suspendClass (t, C.classFun 0 (Space.base ρ))
      rw [Space.structFun_base, C.classFun_base, C.classFun_base]
      exact Quotient.sound (Or.inl ⟨rfl, D.suspendPoint_infty (Or.inr (Or.inr rfl))⟩)

/-- The map of Thom spectra. -/
def spectrumMap : spectrum ρ P true N ⟶ SequentialSpectrum.ofOther.obj D.madsenTillmann where
  app _ := ⟨C.classFun 0, C.continuous_classFun_apply 0⟩
  app_base _ := C.classFun_base 0
  app_structMap _ t z := C.classFun_structFun t z

/-- The data of an inverse of the radial comparison. -/
structure Section (C : Comparison ρ P D) where
  /-- The map back from the universal space. -/
  inv : C(UniversalSpace D.K, P)
  toSpace_inv : ∀ y, C.toSpace (inv y) = y
  shift_inv : ∀ y, C.shift (C.sgn (inv y)) = 1
  exists_of_mem : ∀ n ∈ D.N, ∀ y, ∃ γ, C.hom γ = n ∧ inv (n • y) = γ • inv y
  exists_shift : ∀ p, ∃ γ, C.hom γ = C.shift (C.sgn p) ∧
    γ • p = inv (C.shift (C.sgn p) • C.toSpace p)

/-- The matrix of a frame of the other model. -/
def frameMatrix (F : Frame ι q) : Matrix (Fin q ⊕ Fin N) (Fin N) ℝ :=
  Matrix.of fun r c => F.1 (C.e.symm c) ((coordEquiv C.e q).symm r)

/-- The vector of the disc of a finite vector. -/
def discVector (w : Ambient ι q) : Fin q ⊕ Fin N → ℝ :=
  ((√(1 + w ⬝ᵥ w))⁻¹ • w) ∘ (coordEquiv C.e q).symm

theorem reindex_discVector (w : Ambient ι q) :
    reindex C.e (C.discVector w) = (√(1 + w ⬝ᵥ w))⁻¹ • w := by
  funext k
  simp [reindex, discVector]

theorem discVector_dotProduct (w : Ambient ι q) :
    C.discVector w ⬝ᵥ C.discVector w = w ⬝ᵥ w / (1 + w ⬝ᵥ w) := by
  have hw : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun k _ => mul_self_nonneg _
  rw [← reindex_dotProduct C.e, C.reindex_discVector, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt (by linarith),
    inv_mul_eq_div]

theorem transpose_frameMatrix_mul (F : Frame ι q) :
    (C.frameMatrix F)ᵀ * C.frameMatrix F = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  refine ((coordEquiv C.e q).symm.sum_comp fun k =>
    F.1 (C.e.symm a) k * F.1 (C.e.symm b) k).trans ((F.sum_mul _ _).trans ?_)
  exact if_congr C.e.symm.injective.eq_iff rfl rfl

variable (S : Section C)

/-- The disc point over a finite point. -/
def backPoint (y : UniversalSpace D.K) (F : Frame ι q) (u : Fin q ⊕ Fin N → ℝ)
    (h : ∀ i, F.1 i ⬝ᵥ reindex C.e u = 0) (h1 : u ⬝ᵥ u ≤ 1) : Disc P true q N N :=
  ⟨(S.inv y, C.frameMatrix F, u), C.transpose_frameMatrix_mul F, fun _ => funext fun c => by
    refine Eq.trans ?_ (h (C.e.symm c))
    refine ((coordEquiv C.e q).sum_comp fun r => C.frameMatrix F r c * u r).symm.trans ?_
    exact Finset.sum_congr rfl fun k _ => by simp [frameMatrix, reindex], h1⟩

theorem discVector_orthogonal {F : Frame ι q} {w : Ambient ι q} (h : ∀ i, F.1 i ⬝ᵥ w = 0) (i : ι) :
    F.1 i ⬝ᵥ reindex C.e (C.discVector w) = 0 := by
  rw [C.reindex_discVector, dotProduct_smul, h, smul_zero]

theorem discVector_le_one (w : Ambient ι q) : C.discVector w ⬝ᵥ C.discVector w ≤ 1 := by
  have hw : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun k _ => mul_self_nonneg _
  rw [C.discVector_dotProduct, div_le_one (by linarith)]
  linarith

/-- The inverse of the radial comparison on points. -/
def backFun (a : D.Point q) : Space ρ P true N q :=
  match h : a.1.2.2 with
  | ∞ => Space.base ρ
  | (w : Ambient ι q) => Space.mk ρ (C.backPoint S a.1.1 a.1.2.1 (C.discVector w)
      (C.discVector_orthogonal (a.2 w h)) (C.discVector_le_one w))

theorem backFun_infty {a : D.Point q} (h : a.1.2.2 = ∞) : C.backFun S a = Space.base ρ := by
  unfold backFun
  split
  · rfl
  · next w hw => exact absurd (hw.symm.trans h) (coe_ne_infty w)

theorem backFun_coe {a : D.Point q} {w : Ambient ι q} (h : a.1.2.2 = (w : OnePoint _)) :
    C.backFun S a = Space.mk ρ (C.backPoint S a.1.1 a.1.2.1 (C.discVector w)
      (C.discVector_orthogonal (a.2 w h)) (C.discVector_le_one w)) := by
  unfold backFun
  split
  · next hw => exact absurd (h.symm.trans hw) (coe_ne_infty w)
  · next w' hw =>
    obtain rfl := OnePoint.coe_injective (hw.symm.trans h)
    rfl

theorem continuous_backFun : Continuous (C.backFun S : D.Point q → Space ρ P true N q) := by
  have := Canon.StableHomotopy.ThomDatum.Contraction.isCompact_frame ι q
  let L := {x : Frame ι q × (Fin q ⊕ Fin N → ℝ) //
    (∀ i, x.1.1 i ⬝ᵥ reindex C.e x.2 = 0) ∧ x.2 ⬝ᵥ x.2 ≤ 1}
  let b : UniversalSpace D.K × L → Space ρ P true N q := fun z =>
    Space.mk ρ (C.backPoint S z.1 z.2.1.1 z.2.1.2 z.2.2.1 z.2.2.2)
  have hb : Continuous b := continuous_quotient_mk'.comp (continuous_inl.comp
    (Continuous.subtype_mk (((S.inv.continuous.comp continuous_fst)).prodMk
      ((continuous_pi fun r => continuous_pi fun c => (Frame.continuous_coord _ _).comp
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))) _))
  have hL : IsCompact (Set.univ : Set L) := by
    refine (isCompact_iff_compactSpace (s := {x : Frame ι q × (Fin q ⊕ Fin N → ℝ) |
      (∀ i, x.1.1 i ⬝ᵥ reindex C.e x.2 = 0) ∧ x.2 ⬝ᵥ x.2 ≤ 1}).1 ?_).isCompact_univ
    refine (isCompact_univ.prod (isCompact_univ_pi fun _ : Fin q ⊕ Fin N =>
      isCompact_Icc (a := (-1 : ℝ)) (b := 1))).of_isClosed_subset ?_ fun x hx =>
        ⟨trivial, fun k _ => abs_le.1
          (Canon.StableHomotopy.abs_le_one_of_dotProduct_le_one hx.2 k)⟩
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_iInter fun i => isClosed_eq ?_ continuous_const).inter
      (isClosed_le (continuous_snd.dotProduct continuous_snd) continuous_const)
    exact (continuous_pi fun k => (Frame.continuous_coord i k).comp continuous_fst).dotProduct
      (continuous_pi fun k => (continuous_apply _).comp continuous_snd)
  refine continuous_iff_continuousAt.2 fun a => ?_
  have hvec : Continuous fun a : D.Point q => a.1.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
  induction ha : a.1.2.2 using OnePoint.rec with
  | coe w =>
    have hO : IsOpen {a : D.Point q | a.1.2.2 ≠ ∞} := isOpen_compl_singleton.preimage hvec
    have hval : Continuous fun a : {a : D.Point q // a.1.2.2 ≠ ∞} => a.1.1 :=
      continuous_subtype_val.comp continuous_subtype_val
    choose g hg using fun a : {a : D.Point q // a.1.2.2 ≠ ∞} => ne_infty_iff_exists.1 a.2
    have hgc : Continuous g := by
      rw [OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff]
      exact (hval.snd.snd).congr fun a => (hg a).symm
    have hw : Continuous fun a => C.discVector (g a) := by
      refine continuous_pi fun r => (continuous_apply _).comp ?_
      refine Continuous.smul ((Real.continuous_sqrt.comp
        (continuous_const.add (hgc.dotProduct hgc))).inv₀ fun a => ?_) hgc
      exact (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg one_pos
        (Finset.sum_nonneg fun k _ => mul_self_nonneg _))).ne'
    have hon : Continuous fun a : {a : D.Point q // a.1.2.2 ≠ ∞} => C.backFun S a.1 := by
      refine (hb.comp (hval.fst.prodMk ((hval.snd.fst.prodMk hw).subtype_mk fun a =>
        ⟨C.discVector_orthogonal (a.1.2 _ (hg a).symm), C.discVector_le_one _⟩))).congr fun a => ?_
      exact (C.backFun_coe S (hg a).symm).symm
    exact ((continuousOn_iff_continuous_domRestrict.2 hon).continuousAt
      (hO.mem_nhds (by simp [ha])))
  | infty =>
    show Tendsto _ (𝓝 a) (𝓝 (C.backFun S a))
    rw [C.backFun_infty S ha, tendsto_nhds]
    intro U hU hUb
    obtain ⟨O₁, O, hO₁, hO, ha₁, hsub, hOU⟩ := generalized_tube_lemma
      (isCompact_singleton (x := a.1.1))
      ((hL.inter_right (isClosed_le continuous_const
        ((continuous_snd.comp continuous_subtype_val).dotProduct
          (continuous_snd.comp continuous_subtype_val)))) :
        IsCompact (Set.univ ∩ {x : L | 1 ≤ x.1.2 ⬝ᵥ x.1.2}))
      (hU.preimage hb) (by
        rintro ⟨y, x⟩ ⟨rfl, -, hx⟩
        show Space.mk ρ (C.backPoint S a.1.1 x.1.1 x.1.2 x.2.1 x.2.2) ∈ U
        rw [Space.mk_eq_base (le_antisymm x.2.2 (show 1 ≤ x.1.2 ⬝ᵥ x.1.2 from hx) :)]
        exact hUb)
    obtain ⟨β, hβ1, hβ⟩ : ∃ β < (1 : ℝ), ∀ x : L, x ∉ O → x.1.2 ⬝ᵥ x.1.2 ≤ β := by
      rcases (Set.univ ∩ Oᶜ : Set L).eq_empty_or_nonempty with h | h
      · exact ⟨0, one_pos, fun x hx => absurd h (Set.Nonempty.ne_empty ⟨x, trivial, hx⟩)⟩
      · obtain ⟨x, hx, hmax⟩ := (hL.inter_right hO.isClosed_compl).exists_isMaxOn h
          (((continuous_snd.comp continuous_subtype_val).dotProduct
            (continuous_snd.comp continuous_subtype_val)).continuousOn
              (f := fun x : L => x.1.2 ⬝ᵥ x.1.2))
        exact ⟨_, lt_of_le_of_ne x.2.2 fun e => hx.2 (hsub ⟨trivial, e.ge⟩),
          fun z hz => hmax ⟨trivial, hz⟩⟩
    let K : Set (Ambient ι q) := {w | w ⬝ᵥ w ≤ β / (1 - β)}
    have hKc : IsClosed K := isClosed_le (continuous_id.dotProduct continuous_id) continuous_const
    have hK : IsCompact K := by
      refine (isCompact_univ_pi fun _ : ι ⊕ Fin q => isCompact_Icc
        (a := -√(β / (1 - β))) (b := √(β / (1 - β)))).of_isClosed_subset hKc fun w hw k _ => ?_
      exact abs_le.1 (Real.abs_le_sqrt ((sq (w k)).le.trans
        ((Finset.single_le_sum (fun i _ => mul_self_nonneg (w i)) (Finset.mem_univ k)).trans hw)))
    have hn : {z : D.Point q | z.1.1 ∈ O₁ ∧ z.1.2.2 ∈ ((↑) '' K : Set (OnePoint _))ᶜ} ∈ 𝓝 a := by
      refine ((hO₁.preimage (continuous_fst.comp continuous_subtype_val)).inter
        ((OnePoint.isOpen_compl_image_coe.2 ⟨hKc, hK⟩).preimage hvec)).mem_nhds ⟨ha₁ rfl, ?_⟩
      show a.1.2.2 ∉ _
      rw [ha]
      exact fun ⟨w, _, hw⟩ => coe_ne_infty w hw
    refine mem_of_superset hn fun z ⟨hz₁, hz⟩ => ?_
    show C.backFun S z ∈ U
    induction hzw : z.1.2.2 using OnePoint.rec with
    | infty => rw [C.backFun_infty S hzw]; exact hUb
    | coe w =>
      rw [C.backFun_coe S hzw]
      refine @hOU (z.1.1, ⟨(z.1.2.1, C.discVector w),
        C.discVector_orthogonal (z.2 w hzw), C.discVector_le_one w⟩) ⟨hz₁, by_contra fun hO' => ?_⟩
      have h := hβ _ hO'
      have hw : β / (1 - β) < w ⬝ᵥ w := not_le.1 fun hwK => hz (hzw ▸ ⟨w, hwK, rfl⟩)
      have hw0 : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun k _ => mul_self_nonneg _
      simp only [C.discVector_dotProduct, div_le_iff₀ (show 0 < 1 + w ⬝ᵥ w by linarith)] at h
      rw [div_lt_iff₀ (by linarith)] at hw
      linarith

theorem backFun_smul {n : D.K} (hn : n ∈ D.N) (a : D.Point q) :
    C.backFun S (n • a) = C.backFun S a := by
  induction h : a.1.2.2 using OnePoint.rec with
  | infty => rw [C.backFun_infty S (a := n • a) h, C.backFun_infty S h]
  | coe w =>
    rw [C.backFun_coe S (a := n • a) h, C.backFun_coe S h]
    obtain ⟨γ, hγ, hinv⟩ := S.exists_of_mem n hn a.1.1
    refine (congrArg (Space.mk ρ) ?_).trans (Space.mk_smul γ _)
    refine Subtype.ext (Prod.ext hinv (Prod.ext ?_ rfl))
    let x := C.backPoint S a.1.1 a.1.2.1 (C.discVector w)
      (C.discVector_orthogonal (a.2 w h)) (C.discVector_le_one w)
    have hx : reindexFrame C.e x = a.1.2.1 := Subtype.ext (funext fun i => funext fun k => by
      simp [reindexFrame, reindex, x, backPoint, frameMatrix])
    have hF := C.reindexFrame_smul γ x
    rw [hx, hγ] at hF
    show C.frameMatrix (D.ρ n • a.1.2.1) = _
    rw [← hF]
    ext r c
    simp [frameMatrix, reindexFrame, reindex, x]

theorem backFun_point (x : Disc P true q N N) : C.backFun S (C.point 1 x) = Space.mk ρ x := by
  by_cases hu : x.1.2.2 ⬝ᵥ x.1.2.2 < 1
  · have hu' : reindex C.e x.1.2.2 ⬝ᵥ reindex C.e x.1.2.2 < 1 := by rwa [reindex_dotProduct]
    have hv : (C.point 1 x).1.2.2 =
        (((√(1 - reindex C.e x.1.2.2 ⬝ᵥ reindex C.e x.1.2.2))⁻¹ • reindex C.e x.1.2.2 :
          Ambient ι q) : OnePoint (Ambient ι q)) := by
      refine (Canon.StableHomotopy.ballClass_of_lt hu' _).trans ?_
      simp [fieldAt]
    rw [C.backFun_coe S hv]
    obtain ⟨γ, hγ, hinv⟩ := S.exists_shift x.1.1
    refine Eq.trans (congrArg (Space.mk ρ) ?_) (Space.mk_smul γ x)
    refine Subtype.ext (Prod.ext hinv.symm (Prod.ext ?_ ?_))
    · show C.frameMatrix (D.ρ (C.shift (C.sgn x.1.1)) • reindexFrame C.e x) = _
      rw [← hγ, ← C.reindexFrame_smul]
      ext r c
      simp [frameMatrix, reindexFrame, reindex]
    · show C.discVector _ = x.1.2.2
      refine funext fun r => ?_
      obtain ⟨k, rfl⟩ := (coordEquiv C.e q).surjective r
      refine (congrFun (C.reindex_discVector _) k).trans ?_
      set w := reindex C.e x.1.2.2
      have h0 : 0 < 1 - w ⬝ᵥ w := sub_pos.2 hu'
      have h1 : 1 + ((√(1 - w ⬝ᵥ w))⁻¹ • w) ⬝ᵥ ((√(1 - w ⬝ᵥ w))⁻¹ • w) = (1 - w ⬝ᵥ w)⁻¹ := by
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
          Real.mul_self_sqrt h0.le]
        field_simp
        ring
      rw [h1, Real.sqrt_inv, inv_inv, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 h0).ne', one_smul]
      rfl
  · rw [C.backFun_infty S (C.point_infty 1 (le_antisymm x.2.2.2 (not_lt.1 hu)))]
    exact (Space.mk_eq_base (le_antisymm x.2.2.2 (not_lt.1 hu))).symm

theorem classFun_backFun (a : D.Point q) :
    C.classFun 1 (C.backFun S a) = Quotient.mk _ a := by
  induction h : a.1.2.2 using OnePoint.rec with
  | infty =>
    rw [C.backFun_infty S h, C.classFun_base]
    exact Quotient.sound (Or.inl ⟨rfl, h⟩)
  | coe w =>
    rw [C.backFun_coe S h, C.classFun_mk]
    refine congrArg (Quotient.mk _) ?_
    show C.shift (C.sgn (S.inv a.1.1)) • C.plainPoint 1 _ = a
    rw [S.shift_inv, one_smul]
    refine Subtype.ext (Prod.ext (S.toSpace_inv _)
      (Prod.ext (Subtype.ext (funext fun i => funext fun k => ?_)) ?_))
    · simp [plainPoint, reindexFrame, reindex, backPoint, frameMatrix]
    · have hw : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun k _ => mul_self_nonneg _
      have hlt : (C.discVector w) ⬝ᵥ (C.discVector w) < 1 := by
        rw [C.discVector_dotProduct, div_lt_one (by linarith)]
        linarith
      refine (Canon.StableHomotopy.ballClass_of_lt (by rwa [reindex_dotProduct]) _).trans ?_
      rw [h, OnePoint.coe_eq_coe, fieldAt, Set.Icc.coe_one, sub_self, zero_smul, zero_add,
        one_smul]
      show (√(1 - reindex C.e (C.discVector w) ⬝ᵥ reindex C.e (C.discVector w)))⁻¹ •
        reindex C.e (C.discVector w) = w
      rw [reindex_dotProduct, C.discVector_dotProduct, C.reindex_discVector,
        one_sub_div (by linarith), add_sub_cancel_right, one_div, Real.sqrt_inv, inv_inv,
        smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 (by linarith)).ne', one_smul]

/-- The radial comparison is a homeomorphism when there is a section. -/
def radialHomeomorph : Space ρ P true N q ≃ₜ D.ThomSpace q where
  toFun := C.classFun 1
  invFun := Quotient.lift (C.backFun S) fun a b h => by
    rcases h with ⟨ha, hb⟩ | ⟨n, hn, rfl⟩
    · rw [C.backFun_infty S ha, C.backFun_infty S hb]
    · exact (C.backFun_smul S hn a).symm
  left_inv z := by
    induction z using Quotient.inductionOn with
    | _ a =>
      rcases a with x | u
      · show Quotient.lift (C.backFun S) _ (C.classFun 1 (Space.mk ρ x)) = Space.mk ρ x
        rw [C.classFun_mk, Quotient.lift_mk]
        exact C.backFun_point S x
      · show Quotient.lift (C.backFun S) _ (C.classFun 1 (Space.base ρ)) = Space.base ρ
        rw [C.classFun_base, ThomDatum.basePoint, Quotient.lift_mk]
        exact C.backFun_infty S rfl
  right_inv z := by
    induction z using Quotient.inductionOn with
    | _ a => exact C.classFun_backFun S a
  continuous_toFun := C.continuous_classFun_apply 1
  continuous_invFun := (C.continuous_backFun S).quotient_lift _

include S in
/-- The comparison of the two models is a weak equivalence when there is a section. -/
theorem weakEquivalences_spectrumMap : SequentialSpectrum.weakEquivalences C.spectrumMap :=
  SequentialSpectrum.weakEquivalences_of_homotopic_homeomorph _
    (fun _ => C.radialHomeomorph S) (fun _ => ⟨_, C.continuous_classFun⟩)
    (fun _ _ => rfl) (fun _ _ => rfl) fun _ t => C.classFun_base t

end Comparison

end StiefelThom

end
