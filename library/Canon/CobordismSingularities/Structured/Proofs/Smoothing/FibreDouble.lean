import Canon.CobordismSingularities.Structured.Datum
import Canon.CobordismSingularities.Structured.Proofs.Extend.WallFacts.Link
import Canon.CobordismSingularities.Proofs.Excision.AffineSlice
import Canon.Bridge.Proofs.HigherBord.SmoothFamily.Submanifold
import Canon.Lemmas.Bordism.Higher.Calculus

/-!
# The doubles of the strata of the fibres of a datum

A stratum of the fibre of a datum over a label is a manifold with corners in `ℝ^∞`; folded out
along the radial coordinates it is a closed manifold, its double.  Read through a frame it is, times
a slab in the times, the double of the stratum of the cylinder, so it is a compact submanifold of
every `ℝ^N` that contains it, whose tangent vectors are the vectors of the stratum.

## Main definitions

* `CobordismSingularities.StrataSmoothing.foldSeq c`: the absolute values of the first `c`
  coordinates.
* `CobordismSingularities.StrataSmoothing.fibreDouble`: the double in `ℝ^N`.

## Main results

* `exists_fibreCylinder`: the cylinder of a stratum of a fibre, without frame.
* `isFibrewiseSubmanifold_fibreDouble`: its double is a compact submanifold.
-/

open Set Filter Bundle Module HigherBord Canon.Bordism
open scoped ContDiff Topology

namespace CobordismSingularities.StrataSmoothing

/-- The sequence with the absolute values of its first `c` coordinates in their places. -/
noncomputable def foldSeq (c : ℕ) (e : ℕ → ℝ) : ℕ → ℝ := fun p ↦ if p < c then |e p| else e p

variable {n k : ℕ} (X : StructuredShape n k) (i : Fin k) (j : Fin ((i : ℕ) + 1))

/-- The double in `ℝ^N` of the stratum `j` of the fibre over `x`. -/
def fibreDouble (N : ℕ) (x : (X.bundle i.succ).Base) : Set (Fin N → ℝ) :=
  {e | (x, (foldSeq ((i : ℕ) - (j : ℕ)) (extendZero N e), (0 : ℕ → ℝ))) ∈ X.linkVectors i j}

/-- A time of the slab of a link. -/
def IsSlabTime (t : Fin n → ℝ) : Prop :=
  (∀ s, (t, s) ∈ boxFamily (linkIntervals n i)) ∧ ∀ d : Fin n, (d : ℕ) < i → t d = 1 / 2

/-- The cylinder of a stratum of a fibre: a symmetric bordism whose part in the orthant consists
of the points of the stratum over the slab, with the vectors of the stratum. -/
theorem exists_fibreCylinder {x : (X.bundle i.succ).Base}
    (hX : ∀ α, X.IsLinkFibre i α) :
    ∃ (r : ℕ) (σ : PBordSimplex r (n - (j : ℕ)) n (fun d ↦ (morphismIndex n i d).len) 0),
      σ.I = linkIntervals n i ∧ IsWallSymmetric σ.M ((i : ℕ) - (j : ℕ)) ∧
      (∀ q, (x, q) ∈ X.linkVectors i j → ∀ t, IsSlabTime i t → ∀ s, ∃ (e u : Fin r → ℝ)
        (v : Fin n → ℝ), q = (extendZero r e, extendZero r u) ∧ (e, t, s) ∈ σ.M ∧
          (∀ p : Fin r, (p : ℕ) < (i : ℕ) - (j : ℕ) → 0 ≤ e p) ∧
          (u, v) ∈ verticalSpace σ.M (e, t, s)) ∧
      ∀ z ∈ σ.M, (∀ p : Fin r, (p : ℕ) < (i : ℕ) - (j : ℕ) → 0 ≤ z.1 p) →
        IsSlabTime i z.2.1 ∧ ∀ w ∈ verticalSpace σ.M z,
          (∀ d : Fin n, (d : ℕ) < i → w.2 d = 0) ∧
            (x, (extendZero r z.1, extendZero r w.1)) ∈ X.linkVectors i j := by
  obtain ⟨α, rfl⟩ := Extend.exists_frame (X.bundle i.succ) x
  obtain ⟨r, σ, -, hσ⟩ := (hX α).1 j
  obtain ⟨hI, hsym, F, -, -, hG⟩ := hσ 0
  replace hG : X.frameCylinder i α j = _ := hG
  refine ⟨r, σ 0, hI, hsym, ?_, fun z hz hpos ↦ ?_⟩
  · rintro q ⟨zE, hzE, he⟩ t ht s
    obtain ⟨⟨p, b, ⟨y, w⟩⟩, val⟩ := zE
    obtain ⟨hy, rfl⟩ := Prod.mk.inj he
    change y = α.proj at hy
    subst hy
    have hmem : (((p.1, (t, s)), (p.2, linkDirection n i b (α.basis.repr w))), val) ∈
        X.frameCylinder i α j := by
      refine ⟨ht.1 s, ht.2, b, α.basis.repr w, rfl, ?_⟩
      rw [LinearIsometryEquiv.symm_apply_apply]
      exact hzE
    rw [hG] at hmem
    obtain ⟨q', hq'⟩ := hmem
    have h1 := congrArg (fun z ↦ z.1.1) hq'
    have h2 := congrArg (fun z ↦ z.1.2) hq'
    have hts : q'.1.1.2 = (t, s) := congrArg Prod.snd h1
    have hx : q'.1.1 = (q'.1.1.1, t, s) := Prod.ext rfl hts
    refine ⟨q'.1.1.1, q'.1.2.1, q'.1.2.2, Prod.ext (congrArg Prod.fst h1).symm
      (congrArg Prod.fst h2).symm, hx ▸ q'.2.1.1, fun p hp ↦ q'.2.2 p hp, hx ▸ q'.2.1.2⟩
  · have hcyl : ∀ w : (Fin r → ℝ) × (Fin n → ℝ), ∀ hw : w ∈ verticalSpace (σ 0).M z,
        ((z.toInf, (extendZero r w.1, w.2)), F ⟨(z, w), ⟨hz, hw⟩, hpos⟩) ∈
          X.frameCylinder i α j := fun w hw ↦ hG ▸ ⟨⟨(z, w), ⟨hz, hw⟩, hpos⟩, rfl⟩
    obtain ⟨hbox, hslab, -⟩ := hcyl 0 (zero_mem _)
    refine ⟨⟨fun s ↦ ?_, hslab⟩, fun w hw ↦ ?_⟩
    · rw [Subsingleton.elim s z.2.2]
      exact hbox
    obtain ⟨-, -, b, v, hbv, hlink⟩ := hcyl w hw
    refine ⟨fun d hd ↦ ?_, ⟨_, hlink, rfl⟩⟩
    rw [show w.2 = linkDirection n i b v from hbv]
    simp [linkDirection, hd.not_gt, hd.ne]

/-- The time in the middle of the slab. -/
noncomputable def slabTime : Fin n → ℝ := fun d ↦ if (d : ℕ) = i then 7 / 8 else 1 / 2

/-- The middle time lies in the slab, and so do the nearby times that agree with it in the looped
directions. -/
theorem isSlabTime_slabTime_add {δ : Fin n → ℝ} (hδ : ∀ d, |δ d| < 1 / 16)
    (hδ0 : ∀ d : Fin n, (d : ℕ) < i → δ d = 0) : IsSlabTime i (slabTime i + δ) := by
  refine ⟨fun s d ↦ ?_, fun d hd ↦ ?_⟩
  · have h := abs_lt.1 (hδ d)
    simp only [linkIntervals, Pi.add_apply, slabTime]
    rcases lt_trichotomy (d : ℕ) i with hd | hd | hd
    · have hlen : (morphismIndex n i d).len = 1 := by rw [morphismIndex_of_lt hd]
      simp only [if_pos hd, endIntervals, Fin.val_zero, if_true, Fin.val_last, hlen,
        Nat.one_ne_zero, if_false, if_neg hd.ne]
      constructor <;> linarith
    · simp only [if_neg hd.ge.not_gt, if_pos hd, upperInterval]
      constructor <;> linarith
    · simp only [if_neg hd.not_gt, if_neg hd.ne', IntSimplex.unitFamily]
      constructor <;> linarith
  · simp [slabTime, hδ0 d hd, hd.ne]

/-- The vectors of `ℝ^r` as those of `ℝ^R`, cut off or extended by zero. -/
def padTo (r R : ℕ) : (Fin r → ℝ) →L[ℝ] (Fin R → ℝ) :=
  ContinuousLinearMap.pi fun p ↦
    if h : (p : ℕ) < r then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) ⟨p, h⟩
    else 0

/-- Padding reads the sequence of a vector at the new indices. -/
theorem padTo_apply {r R : ℕ} (v : Fin r → ℝ) (p : Fin R) : padTo r R v p = extendZero r v p := by
  simp only [padTo, ContinuousLinearMap.pi_apply, extendZero]
  split_ifs <;> rfl

/-- Padding keeps the sequence of a vector that vanishes beyond the new length. -/
theorem extendZero_padTo {r R : ℕ} {v : Fin r → ℝ} (hv : ∀ p, R ≤ p → extendZero r v p = 0) :
    extendZero R (padTo r R v) = extendZero r v := by
  funext p
  rcases lt_or_ge p R with h | h
  · simp only [extendZero, dif_pos h, padTo_apply]
  · simp only [extendZero, dif_neg h.not_gt]
    exact (hv p h).symm

/-- Padding to a greater length keeps the sequence of a vector. -/
theorem extendZero_padTo_of_le {r R : ℕ} (h : r ≤ R) (v : Fin r → ℝ) :
    extendZero R (padTo r R v) = extendZero r v :=
  extendZero_padTo fun p hp ↦ by simp [extendZero, (h.trans hp).not_gt]

/-- Padding to a greater length and cutting back is the identity. -/
theorem padTo_padTo {r R : ℕ} (h : r ≤ R) (v : Fin r → ℝ) : padTo R r (padTo r R v) = v := by
  funext p
  rw [padTo_apply, extendZero_padTo_of_le h]
  simp [extendZero]

/-- The sequence of the zero vector is zero. -/
theorem extendZero_zero_vector (r : ℕ) : extendZero r (0 : Fin r → ℝ) = 0 :=
  funext fun p ↦ by simp [extendZero]

/-- Folding the sequence of a vector folds its first coordinates. -/
theorem foldSeq_extendZero (c r : ℕ) (e : Fin r → ℝ) :
    foldSeq c (extendZero r e) =
      extendZero r fun p ↦ if (p : ℕ) < c then |e p| else e p := by
  funext p
  rcases lt_or_ge p r with h | h
  · simp [foldSeq, extendZero, h]
  · simp [foldSeq, extendZero, h.not_gt]

/-- Folding keeps a sequence whose first coordinates are not negative. -/
theorem foldSeq_of_nonneg {c : ℕ} {e : ℕ → ℝ} (h : ∀ p < c, 0 ≤ e p) : foldSeq c e = e := by
  funext p
  simp only [foldSeq]
  split_ifs with hp
  · exact abs_of_nonneg (h p hp)
  · rfl

/-- A set that is symmetric in the first `c` coordinates sees only their absolute values. -/
theorem mem_iff_foldFin_mem {r n l c : ℕ} {M : Set (Total r n l)} (h : IsWallSymmetric M c)
    (z : Total r n l) :
    z ∈ M ↔ ((fun p : Fin r ↦ if (p : ℕ) < c then |z.1 p| else z.1 p), z.2) ∈ M := by
  suffices key : ∀ A : Finset (Fin r), z ∈ M ↔
      ((fun p : Fin r ↦ if p ∈ A ∧ (p : ℕ) < c then |z.1 p| else z.1 p), z.2) ∈ M by
    simpa using key Finset.univ
  intro A
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    rw [ih]
    set f : Fin r → ℝ := fun p ↦ if p ∈ A ∧ (p : ℕ) < c then |z.1 p| else z.1 p
    have hfa : f a = z.1 a := if_neg fun h ↦ ha h.1
    have hins : (fun p ↦ if p ∈ insert a A ∧ (p : ℕ) < c then |z.1 p| else z.1 p) =
        if (a : ℕ) < c ∧ z.1 a < 0 then Function.update f a (-(f a)) else f := by
      funext p
      by_cases hp : p = a
      · subst hp
        split_ifs with h1 h2 h2
        · simp [hfa, abs_of_neg h2.2]
        · rw [hfa, abs_of_nonneg (not_lt.1 fun h ↦ h2 ⟨h1.2, h⟩)]
        · exact absurd ⟨Finset.mem_insert_self _ _, h2.1⟩ h1
        · exact hfa.symm
      · have : ∀ (q : Prop) [Decidable q],
            (if q then Function.update f a (-(f a)) else f) p = f p := fun q _ ↦ by
          split_ifs <;> simp [hp]
        rw [this]
        simp [f, hp]
    rw [hins]
    split_ifs with hs
    · refine ⟨fun hm ↦ h _ hm a hs.1, fun hm ↦ ?_⟩
      simpa using h _ hm a hs.1
    · rfl

/-- The spanned tangent spaces of the image of a set under a linear map with a left inverse. -/
theorem span_tangentConeAt_image {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ι : E →L[ℝ] F) (ρ : F →L[ℝ] E)
    (hρ : ∀ e, ρ (ι e) = e) (A : Set E) (a : E) :
    Submodule.span ℝ (tangentConeAt ℝ (ι '' A) (ι a)) =
      (Submodule.span ℝ (tangentConeAt ℝ A a)).map ι.toLinearMap := by
  rw [← Submodule.span_image]
  congr 1
  refine Subset.antisymm (fun v hv ↦ ?_) ?_
  · have h1 := (ρ.hasFDerivAt.hasFDerivWithinAt (s := ι '' A) (x := ι a)).mapsTo_tangent_cone hv
    rw [hρ, ← image_comp, show ρ ∘ ι = id from funext hρ, image_id] at h1
    refine ⟨ρ v, h1, ?_⟩
    have h2 := ((ι.comp ρ - ContinuousLinearMap.id ℝ F).hasFDerivAt.hasFDerivWithinAt
      (s := ι '' A) (x := ι a)).mapsTo_tangent_cone hv
    have h3 : (ι.comp ρ - ContinuousLinearMap.id ℝ F) '' (ι '' A) ⊆ {0} := by
      rintro _ ⟨_, ⟨y, -, rfl⟩, rfl⟩
      simp [hρ]
    rw [show (ι.comp ρ - ContinuousLinearMap.id ℝ F) (ι a) = 0 by simp [hρ]] at h2
    have h4 := tangentConeAt_mono h3 h2
    exact sub_eq_zero.1 (tangentConeAt_subset_zero (fun h ↦ by
      rw [accPt_principal_iff_nhdsWithin] at h
      exact h.ne (by simp)) h4 :)
  · rintro _ ⟨v, hv, rfl⟩
    exact (ι.hasFDerivAt.hasFDerivWithinAt (s := A) (x := a)).mapsTo_tangent_cone hv

variable {N : ℕ} {x : (X.bundle i.succ).Base}

/-- The cylinder of the double in `ℝ^r` of a stratum, about the middle time of the slab. -/
def slabDouble (r : ℕ) (x : (X.bundle i.succ).Base) :
    Set (((Fin r → ℝ) × (Fin n → ℝ)) × ExtSimplex 0) :=
  {q | IsSlabTime i (slabTime i + q.1.2) ∧ q.1.1 ∈ fibreDouble X i j r x}

/-- In some `ℝ^r` the cylinder of the double is a submanifold, compact over the middle time, with
the time directions of the slab and the vectors of the stratum as tangent vectors; every double
lies in this `ℝ^r`. -/
theorem exists_slabDouble (hX : ∀ α, X.IsLinkFibre i α) (x : (X.bundle i.succ).Base) :
    ∃ r, IsFibrewiseSubmanifold (n - (j : ℕ)) (slabDouble X i j r x) ∧
      IsCompact (fibreDouble X i j r x) ∧
      (∀ N, ∀ e ∈ fibreDouble X i j N x, ∀ p, r ≤ p → extendZero N e p = 0) ∧
      ∀ e ∈ fibreDouble X i j r x, ∀ s,
        (∀ δ : Fin n → ℝ, (∀ d : Fin n, (d : ℕ) < i → δ d = 0) →
          ((0, δ) : (Fin r → ℝ) × (Fin n → ℝ)) ∈ Submodule.span ℝ
            (tangentConeAt ℝ {y | (y, s) ∈ slabDouble X i j r x} (e, 0))) ∧
        ((∀ p : Fin r, (p : ℕ) < (i : ℕ) - (j : ℕ) → 0 ≤ e p) → ∀ q : ℕ → ℝ,
          (x, (extendZero r e, q)) ∈ X.linkVectors i j ↔ ∃ u, q = extendZero r u ∧
            ((u, 0) : (Fin r → ℝ) × (Fin n → ℝ)) ∈ Submodule.span ℝ
              (tangentConeAt ℝ {y | (y, s) ∈ slabDouble X i j r x} (e, 0))) := by
  obtain ⟨r, σ, hI, hsym, hfwd, hbwd⟩ := exists_fibreCylinder X i j hX (x := x)
  set c := (i : ℕ) - (j : ℕ)
  have hmem : ∀ z, z ∈ σ.M ↔ IsSlabTime i z.2.1 ∧ z.1 ∈ fibreDouble X i j r x := by
    intro z
    rw [mem_iff_foldFin_mem hsym z]
    constructor
    · intro hz
      obtain ⟨h1, h2⟩ := hbwd _ hz fun p hp ↦ (abs_nonneg (z.1 p)).trans_eq (if_pos hp).symm
      refine ⟨h1, ?_⟩
      have := (h2 0 (zero_mem _)).2
      rw [← foldSeq_extendZero] at this
      simpa [fibreDouble, extendZero_zero_vector] using this
    · rintro ⟨h1, h2⟩
      obtain ⟨e, u, v, he, hM, -⟩ := hfwd _ h2 _ h1 z.2.2
      have : (fun p : Fin r ↦ if (p : ℕ) < c then |z.1 p| else z.1 p) = e :=
        extendZero_injective r ((foldSeq_extendZero c r z.1).symm.trans (congrArg Prod.fst he))
      exact this ▸ hM
  have ht₀ : IsSlabTime (n := n) i (slabTime i) := by
    simpa using isSlabTime_slabTime_add (n := n) i (δ := 0) (by norm_num) fun _ _ ↦ rfl
  let F₀ := (Fin r → ℝ) × (Fin n → ℝ)
  let a : F₀ := (0, slabTime i)
  obtain ⟨hS, hT⟩ := Excision.isFibrewiseSubmanifold_affineSlice (E := F₀)
    (G := Fin 0 → ℝ) (d' := n - (j : ℕ)) (isFibrewiseSubmanifold_of_submersion σ.submersion) a
    (ContinuousLinearMap.id ℝ F₀) (ContinuousLinearMap.id ℝ F₀) (fun _ ↦ rfl) 0 rfl (fun _ ↦ rfl)
    isOpen_univ (fun q _ _ _ ↦ add_sub_cancel _ _) (fun _ _ _ ↦ mem_univ _)
    (fun _ _ _ w ↦ ⟨0, zero_mem _, Subsingleton.elim _ _⟩) (by simp)
  have hiff : ∀ y s, (a + ContinuousLinearMap.id ℝ F₀ y, s) ∈ bundleSet σ.M ↔
      (y, s) ∈ slabDouble X i j r x := fun y s ↦ by
    show (0 + y.1, slabTime i + y.2, s) ∈ σ.M ↔ _
    rw [hmem, zero_add]
    rfl
  refine ⟨r, ?_, ?_, fun N e he p hp ↦ ?_, fun e he s ↦ ?_⟩
  · convert hS using 1
    exact Set.ext fun q ↦ (hiff q.1 q.2).symm
  · let s₀ : ExtSimplex 0 := ExtSimplex.vertex 0
    have hK := σ.proper ({(slabTime i, s₀)} : Set ((Fin n → ℝ) × ExtSimplex 0))
      (singleton_subset_iff.2 (hI ▸ ht₀.1 s₀)) isCompact_singleton
    convert hK.image (f := fun z ↦ z.1) continuous_fst using 1
    ext e
    exact ⟨fun he ↦ ⟨(e, slabTime i, s₀), ⟨(hmem _).2 ⟨ht₀, he⟩, rfl⟩, rfl⟩,
      fun ⟨z, ⟨hz, _⟩, hze⟩ ↦ hze ▸ ((hmem z).1 hz).2⟩
  · obtain ⟨e', u, v, he', -⟩ := hfwd _ he _ ht₀ (ExtSimplex.vertex 0)
    have := congrFun (congrArg Prod.fst he') p
    replace this : foldSeq c (extendZero N e) p = 0 := this.trans (dif_neg hp.not_gt)
    simp only [foldSeq] at this
    split_ifs at this
    · exact abs_eq_zero.1 this
    · exact this
  have hline : ∀ δ : Fin n → ℝ, (∀ d : Fin n, (d : ℕ) < i → δ d = 0) →
      ((0, δ) : F₀) ∈ Submodule.span ℝ
        (tangentConeAt ℝ {y | (y, s) ∈ slabDouble X i j r x} (e, 0)) := by
    intro δ hδ
    let b : ℝ := (1 / 16) / (1 + ‖δ‖)
    have hb : 0 < b := by positivity
    have hseg : segment ℝ ((e, 0) : F₀) ((e, 0) + b • (0, δ)) ⊆
        {y | (y, s) ∈ slabDouble X i j r x} := by
      rw [segment_eq_image']
      rintro _ ⟨θ, hθ, rfl⟩
      have heq : ((e, 0) : F₀) + θ • (((e, 0) : F₀) + b • (0, δ) - (e, 0)) = (e, θ • b • δ) := by
        refine Prod.ext ?_ ?_
        · show e + θ • (e + b • (0 : Fin r → ℝ) - e) = e
          simp
        · show 0 + θ • (0 + b • δ - 0) = θ • b • δ
          simp
      show ((e, 0) : F₀) + θ • (((e, 0) : F₀) + b • (0, δ) - (e, 0)) ∈ _
      rw [heq]
      refine ⟨?_, he⟩
      refine isSlabTime_slabTime_add i (fun d ↦ ?_) fun d hd ↦ ?_
      · have h1 : |δ d| ≤ ‖δ‖ := norm_le_pi_norm δ d
        have h2 : b * ‖δ‖ < 1 / 16 := by
          show (1 / 16) / (1 + ‖δ‖) * ‖δ‖ < 1 / 16
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          linarith [norm_nonneg δ]
        have h3 : |θ * (b * δ d)| = θ * (b * |δ d|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hθ.1, abs_of_pos hb]
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [h3]
        nlinarith [hθ.2, mul_nonneg hb.le (abs_nonneg (δ d))]
      · simp [hδ d hd]
    have hv := mem_tangentConeAt_of_segment_subset hseg
    rw [add_sub_cancel_left] at hv
    have := Submodule.smul_mem _ b⁻¹ (Submodule.subset_span (R := ℝ) hv)
    rwa [smul_smul, inv_mul_cancel₀ hb.ne', one_smul] at this
  refine ⟨hline, fun hpos q ↦ ?_⟩
  have hzM : (e, slabTime i, s) ∈ σ.M := (hmem _).2 ⟨ht₀, he⟩
  have hvert : ∀ w : F₀, w ∈ Submodule.span ℝ
      (tangentConeAt ℝ {y | (y, s) ∈ slabDouble X i j r x} (e, 0)) ↔
        w ∈ verticalSpace σ.M (e, slabTime i, s) := fun w ↦ by
    have h0 : ((e, 0) : F₀) ∈ {y | (y, s) ∈ slabDouble X i j r x} := ⟨by simpa using ht₀, he⟩
    have hset : {y : F₀ | (a + ContinuousLinearMap.id ℝ F₀ y, s) ∈ bundleSet σ.M} =
        {y | (y, s) ∈ slabDouble X i j r x} := Set.ext fun y ↦ hiff y s
    rw [← hset, (hT _ s ((hiff _ s).2 h0)).1, Submodule.mem_comap,
      ← span_tangentConeAt_eq_verticalSpace hzM (σ.submersion _ hzM),
      show a + ContinuousLinearMap.id ℝ F₀ (e, 0) = ((e, slabTime i) : F₀) from
        Prod.ext (zero_add _) (add_zero _)]
    rfl
  constructor
  · intro hu
    obtain ⟨e', u', v, heu, hM, hpos', hv⟩ := hfwd _ hu _ ht₀ s
    obtain rfl : e = e' := extendZero_injective r (congrArg Prod.fst heu)
    refine ⟨u', congrArg Prod.snd heu, ?_⟩
    have hv0 : ∀ d : Fin n, (d : ℕ) < i → v d = 0 := ((hbwd _ hM hpos').2 _ hv).1
    have h1 := Submodule.sub_mem _ ((hvert (u', v)).2 hv) (hline v hv0)
    rw [show ((u', 0) : F₀) = (u', v) - (0, v) from Prod.ext (sub_zero _).symm (sub_self _).symm]
    exact h1
  · rintro ⟨u, rfl, hu⟩
    exact ((hbwd _ hzM hpos).2 _ ((hvert _).1 hu)).2

/-- The double of a stratum of a fibre in `ℝ^N`, when it lies there, is a compact submanifold, and
its tangent vectors at a point of the stratum are the vectors of the stratum. -/
theorem isFibrewiseSubmanifold_fibreDouble (hX : ∀ α, X.IsLinkFibre i α) (hn : (i : ℕ) < n)
    (hN : ∀ q, (x, q) ∈ X.linkVectors i j → ∀ p, N ≤ p → q.1 p = 0 ∧ q.2 p = 0) :
    IsCompact (fibreDouble X i j N x) ∧
      IsFibrewiseSubmanifold ((i : ℕ) - (j : ℕ))
        {q : (Fin N → ℝ) × ExtSimplex 0 | q.1 ∈ fibreDouble X i j N x} ∧
      ∀ e ∈ fibreDouble X i j N x,
        (∀ p : Fin N, (p : ℕ) < (i : ℕ) - (j : ℕ) → 0 ≤ e p) → ∀ u : Fin N → ℝ,
          (u ∈ Submodule.span ℝ (tangentConeAt ℝ (fibreDouble X i j N x) e) ↔
            (x, (extendZero N e, extendZero N u)) ∈ X.linkVectors i j) := by
  obtain ⟨r, hS₁, hcpt, hrN, hfacts⟩ := exists_slabDouble X i j hX x
  set c := (i : ℕ) - (j : ℕ)
  have hbig : ∀ e ∈ fibreDouble X i j r x, ∀ p, N ≤ p → extendZero r e p = 0 := by
    intro e he p hp
    have : foldSeq c (extendZero r e) p = 0 := (hN _ he p hp).1
    simp only [foldSeq] at this
    split_ifs at this
    · exact abs_eq_zero.1 this
    · exact this
  have hdown : ∀ e ∈ fibreDouble X i j N x, padTo N r e ∈ fibreDouble X i j r x := fun e he ↦ by
    unfold fibreDouble at he ⊢
    rw [Set.mem_ofPred_eq] at he ⊢
    rwa [extendZero_padTo (hrN N e he)]
  have hup : ∀ e ∈ fibreDouble X i j r x, padTo r N e ∈ fibreDouble X i j N x := fun e he ↦ by
    unfold fibreDouble at he ⊢
    rw [Set.mem_ofPred_eq] at he ⊢
    rwa [extendZero_padTo (hbig e he)]
  refine ⟨?_, ?_⟩
  · convert hcpt.image (padTo r N).continuous using 1
    refine Set.ext fun e ↦ ⟨fun he ↦ ⟨_, hdown e he, extendZero_injective N ?_⟩, ?_⟩
    · rw [extendZero_padTo (hbig _ (hdown e he)), extendZero_padTo (hrN N e he)]
    · rintro ⟨e', he', rfl⟩
      exact hup e' he'
  let L := max r N
  let F₀ := (Fin r → ℝ) × (Fin n → ℝ)
  let F := (Fin L → ℝ) × (Fin n → ℝ)
  let ι₀ : F₀ →L[ℝ] F := (padTo r L).prodMap (ContinuousLinearMap.id ℝ (Fin n → ℝ))
  let ρ₀ : F →L[ℝ] F₀ := (padTo L r).prodMap (ContinuousLinearMap.id ℝ (Fin n → ℝ))
  have hρ₀ : ∀ e, ρ₀ (ι₀ e) = e := fun e ↦ Prod.ext (padTo_padTo (le_max_left _ _) _) rfl
  have hS₂ := hS₁.image_of_retraction ι₀ ρ₀ hρ₀
  set S₂ : Set (F × ExtSimplex 0) := Prod.map ι₀ id '' slabDouble X i j r x
  have hS₂slice : ∀ s, {y | (y, s) ∈ S₂} = ι₀ '' {y | (y, s) ∈ slabDouble X i j r x} := fun s ↦ by
    ext y
    constructor
    · rintro ⟨⟨y', s'⟩, h, he⟩
      obtain ⟨rfl, hs : s' = s⟩ := Prod.mk.inj he
      exact ⟨y', hs ▸ h, rfl⟩
    · rintro ⟨y', h, rfl⟩
      exact ⟨(y', s), h, rfl⟩
  let ι : (Fin N → ℝ) →L[ℝ] F :=
    (ContinuousLinearMap.inl ℝ (Fin L → ℝ) (Fin n → ℝ)).comp (padTo N L)
  let ρ : F →L[ℝ] (Fin N → ℝ) := (padTo L N).comp (ContinuousLinearMap.fst ℝ _ _)
  let τ : F →L[ℝ] (Fin (n - (i : ℕ)) → ℝ) :=
    (ContinuousLinearMap.pi fun m : Fin (n - (i : ℕ)) ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨(i : ℕ) + m, by omega⟩).comp
      (ContinuousLinearMap.snd ℝ _ _)
  have heq : ∀ (a : Fin r → ℝ) (b : Fin N → ℝ),
      padTo r L a = padTo N L b ↔ extendZero r a = extendZero N b := fun a b ↦ by
    rw [← (extendZero_injective L).eq_iff, extendZero_padTo_of_le (le_max_left _ _),
      extendZero_padTo_of_le (le_max_right _ _)]
  have hι : ∀ e ∈ fibreDouble X i j N x, (0 : F) + ι e = ι₀ (padTo N r e, 0) := fun e he ↦ by
    rw [zero_add]
    exact Prod.ext ((heq _ _).2 (extendZero_padTo (hrN N e he))).symm rfl
  have hmem₂ : ∀ e s, ((0 : F) + ι e, s) ∈ S₂ ↔ e ∈ fibreDouble X i j N x := by
    intro e s
    constructor
    · rintro ⟨⟨y, s'⟩, hy, he⟩
      rw [zero_add] at he
      have h2 : extendZero r y.1 = extendZero N e :=
        (heq _ _).1 (congrArg Prod.fst (congrArg Prod.fst he) :)
      show (x, (foldSeq c (extendZero N e), (0 : ℕ → ℝ))) ∈ X.linkVectors i j
      rw [← h2]
      exact hy.2
    · intro he
      rw [hι e he]
      refine ⟨((padTo N r e, 0), s), ⟨?_, hdown e he⟩, rfl⟩
      simpa using isSlabTime_slabTime_add (n := n) i (δ := 0) (by norm_num) fun _ _ ↦ rfl
  have hUS : ∀ q ∈ S₂, q ∈ (univ : Set (F × ExtSimplex 0)) → τ q.1 = 0 →
      0 + ι (ρ (q.1 - 0)) = q.1 := by
    rintro q ⟨⟨y, s⟩, ⟨hslab, hye⟩, rfl⟩ - hτ
    have ht : y.2 = 0 := by
      funext d
      rcases lt_or_ge (d : ℕ) i with hd | hd
      · simpa [slabTime, hd.ne] using hslab.2 d hd
      · have h : y.2 ⟨(i : ℕ) + ((d : ℕ) - i), by omega⟩ = 0 :=
          congrFun hτ ⟨(d : ℕ) - i, by omega⟩
        simpa [Nat.add_sub_cancel' hd] using h
    rw [zero_add, sub_zero]
    refine Prod.ext ?_ ht.symm
    show padTo N L (padTo L N (padTo r L y.1)) = padTo r L y.1
    refine ((heq y.1 _).2 ?_).symm
    rw [extendZero_padTo fun p hp ↦ ?_, extendZero_padTo_of_le (le_max_left _ _)]
    rw [extendZero_padTo_of_le (le_max_left _ _)]
    exact hbig _ hye p hp
  have hτT : ∀ e s, ((0 : F) + ι e, s) ∈ S₂ → ∀ w, ∃ v ∈ Submodule.span ℝ
      (tangentConeAt ℝ {y | (y, s) ∈ S₂} ((0 : F) + ι e)), τ v = w := by
    intro e s he w
    have he' := (hmem₂ e s).1 he
    let δ : Fin n → ℝ := fun d ↦ if h : (i : ℕ) ≤ d then w ⟨(d : ℕ) - i, by omega⟩ else 0
    refine ⟨ι₀ (0, δ), ?_, ?_⟩
    · rw [hι e he', hS₂slice, span_tangentConeAt_image ι₀ ρ₀ hρ₀]
      exact Submodule.mem_map_of_mem
        ((hfacts _ (hdown e he') s).1 δ fun d hd ↦ dif_neg hd.not_ge)
    · funext m
      show δ ⟨(i : ℕ) + m, _⟩ = w m
      simp [δ]
  obtain ⟨hS₃, hT₃⟩ := Excision.isFibrewiseSubmanifold_affineSlice (E := Fin N → ℝ)
    (G := Fin (n - (i : ℕ)) → ℝ) (d' := (i : ℕ) - (j : ℕ)) hS₂ 0 ι ρ
    (fun e ↦ padTo_padTo (le_max_right _ _) e) τ (map_zero τ) (fun e ↦ rfl) isOpen_univ hUS
    (fun _ _ _ ↦ mem_univ _) hτT (by rw [finrank_fin_fun]; omega)
  refine ⟨?_, fun e he hpos u ↦ ?_⟩
  · convert hS₃ using 1
    exact Set.ext fun q ↦ (hmem₂ q.1 q.2).symm
  let s₀ : ExtSimplex 0 := ExtSimplex.vertex 0
  have hT := (hT₃ e s₀ ((hmem₂ e s₀).2 he)).1
  rw [show {y | ((0 : F) + ι y, s₀) ∈ S₂} = fibreDouble X i j N x from
    Set.ext fun y ↦ hmem₂ y s₀] at hT
  have hpad : extendZero r (padTo N r e) = extendZero N e := extendZero_padTo (hrN N e he)
  have hepos : ∀ p : Fin r, (p : ℕ) < c → 0 ≤ padTo N r e p := fun p hp ↦ by
    rw [padTo_apply]
    simp only [extendZero]
    split_ifs with h
    · exact hpos ⟨p, h⟩ hp
    · exact le_rfl
  rw [hT, hι e he, hS₂slice, span_tangentConeAt_image ι₀ ρ₀ hρ₀, Submodule.mem_comap,
    Submodule.mem_map, ← hpad, (hfacts _ (hdown e he) s₀).2 hepos]
  constructor
  · rintro ⟨w, hw, hwu⟩
    have hw2 : w.2 = 0 := congrArg Prod.snd hwu
    refine ⟨w.1, ((heq _ _).1 (congrArg Prod.fst hwu :)).symm, ?_⟩
    rwa [show w = (w.1, 0) from Prod.ext rfl hw2] at hw
  · rintro ⟨u', hu', hmem⟩
    exact ⟨(u', 0), hmem, Prod.ext ((heq _ _).2 hu'.symm) rfl⟩

end CobordismSingularities.StrataSmoothing
