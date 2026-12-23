import Canon.Lemmas.BandInsulator.BandPath

/-!
# Bands model graded twisted bundles

Over a compact Hausdorff base every graded twisted bundle is the bundle of a band with a Hermitian
odd field, a triple is one with two Hermitian fields up to the relations of Karoubi's group, and
homotopic gradations give isomorphic graded bundles.

## Main results

* `KTheory.GradedTwistedBundle.exists_band`, `KTheory.GradationTriple.exists_band`: the models.
* `KTheory.GradationTriple.exists_band_hermitian`: both fields made Hermitian.
* `KTheory.GradedTwistedBundle.iso_of_path`: homotopic gradations give isomorphic bundles.
-/

noncomputable section

open Matrix Bundle AltlandZirnbauer
open scoped unitInterval

namespace KTheory

open FreeFermion (cj cjVec sgn)

variable {τ : EquivariantTwist}

namespace TwistedBundle

/-- A gradation carried along an isomorphism. -/
def IsIsoMap.push {E F : TwistedBundle τ} {f : ∀ x, E.bundle.E x ≃ₗ[ℂ] F.bundle.E x}
    (hf : E.IsIsoMap F f) (η : E.Gradation) : F.Gradation where
  toFun x := (f x).toLinearMap.comp ((η.toFun x).comp (f x).symm.toLinearMap)
  toFun_toFun x v := by simp [η.toFun_toFun]
  continuous_toFun := hf.continuous.comp (η.continuous_toFun.comp hf.continuous_symm)
  op_toFun e {x y} h v := by simp [← hf.map_op, η.op_toFun, hf.symm.map_op]

/-- A continuous family of gradations stays continuous when pushed forward. -/
lemma IsIsoMap.continuous_push {E F : TwistedBundle τ}
    {f : ∀ x, E.bundle.E x ≃ₗ[ℂ] F.bundle.E x} (hf : E.IsIsoMap F f) {a : I → E.Gradation}
    (ha : Continuous fun p : I × TotalSpace ℂ E.bundle.E =>
      (⟨p.2.proj, (a p.1).toFun p.2.proj p.2.snd⟩ : TotalSpace ℂ E.bundle.E)) :
    Continuous fun p : I × TotalSpace ℂ F.bundle.E =>
      (⟨p.2.proj, (hf.push (a p.1)).toFun p.2.proj p.2.snd⟩ : TotalSpace ℂ F.bundle.E) :=
  hf.continuous.comp (ha.comp (continuous_fst.prodMk (hf.continuous_symm.comp continuous_snd)))

end TwistedBundle

namespace BandFrame

variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] (B : BandFrame τ n)

/-- The band with renamed basis. -/
def reindex (e : n ≃ m) : BandFrame τ m where
  P := ⟨fun x => (B.P x).submatrix e.symm e.symm, B.P.continuous.matrix_submatrix _ _⟩
  U g := ⟨fun x => (B.U g x).submatrix e.symm e.symm, (B.U g).continuous.matrix_submatrix _ _⟩
  herm x := (B.herm x).submatrix _
  idem x := by simp [submatrix_mul_equiv, B.idem]
  proj_mul g x := by simp [submatrix_mul_equiv, B.proj_mul]
  mul_proj g x := by simp [FreeFermion.cj_submatrix, submatrix_mul_equiv, B.mul_proj]
  isometry g x := by
    simp [FreeFermion.cj_submatrix, conjTranspose_submatrix, submatrix_mul_equiv, B.isometry]
  mul g g' x := by simp [FreeFermion.cj_submatrix, submatrix_mul_equiv, B.mul]
  inl z x := by ext i j; simp [B.inl]
  lift k x := by ext i j; simp [B.lift]

/-- An odd field with renamed basis. -/
lemma IsOddField.reindex {B : BandFrame τ n} {A : τ.space → Matrix n n ℂ} (h : B.IsOddField A)
    (e : n ≃ m) : (B.reindex e).IsOddField fun x => (A x).submatrix e.symm e.symm where
  continuous := h.continuous.matrix_submatrix _ _
  proj_mul x := by simp [BandFrame.reindex, submatrix_mul_equiv, h.proj_mul]
  mul_proj x := by simp [BandFrame.reindex, submatrix_mul_equiv, h.mul_proj]
  equiv g x := by
    simp [BandFrame.reindex, FreeFermion.cj_submatrix, submatrix_mul_equiv, h.equiv,
      Matrix.submatrix_smul]

/-- Renaming the basis is an isomorphism. -/
theorem exists_reindex_iso (e : n ≃ m) :
    ∃ f, B.twisted.IsIsoMap (B.reindex e).twisted f ∧
      ∀ x (v : B.twisted.bundle.E x), (f x v).1 = v.1 ∘ e.symm := by
  have hR : B.Intertwines (B.reindex e) fun x => (B.P x).submatrix e.symm id :=
    ⟨B.P.continuous.matrix_submatrix _ _,
      fun x => by simp [BandFrame.reindex, submatrix_mul_equiv, B.idem],
      fun x => by
        show (B.P x).submatrix e.symm id * (B.P x).submatrix id id = _
        rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, B.idem],
      fun g x => by
        simp only [BandFrame.reindex, ContinuousMap.coe_mk, FreeFermion.cj_submatrix,
          submatrix_mul_equiv, B.mul_proj]
        rw [← submatrix_id_id (B.U g x), submatrix_submatrix,
          ← submatrix_mul _ _ _ _ _ Function.bijective_id, B.proj_mul]
        simp⟩
  have hl : ∀ x, ((B.P x).submatrix e.symm id)ᴴ * (B.P x).submatrix e.symm id = B.P x := fun x => by
    rw [conjTranspose_submatrix, (B.herm x).eq, submatrix_mul_equiv, B.idem]
    simp
  have hr : ∀ x, (B.P x).submatrix e.symm id * ((B.P x).submatrix e.symm id)ᴴ =
      (B.reindex e).P x := fun x => by
    rw [conjTranspose_submatrix, (B.herm x).eq,
      ← submatrix_mul _ _ _ _ _ Function.bijective_id, B.idem]
    rfl
  refine ⟨isoMap hR hR.adjoint hl hr, isIsoMap_isoMap hR hR.adjoint hl hr, fun x v => funext
    fun i => ?_⟩
  exact congrFun ((FreeFermion.mem_range_mulVecLin_iff (B.idem x)).1 v.2) (e.symm i)

/-- The field of a gradation of the bundle of a band. -/
def gradationField (η : B.twisted.Gradation) : τ.space → Matrix n n ℂ :=
  fieldOf B B η.toFun

/-- It is odd. -/
lemma isOddField_gradationField (η : B.twisted.Gradation) :
    B.IsOddField (B.gradationField η) := by
  refine B.isOddField_iff.2 (intertwines_fieldOf (B' := B.flip) η.toFun η.continuous_toFun
    fun e {x y} h v => ?_)
  have key := congrArg (fun u => (sgn (τ.parity e) : ℂ) • u) (η.op_toFun e h v)
  simp only [smul_smul] at key
  change _ = (sgn (τ.parity e) * sgn (τ.parity e)) • _ at key
  rw [FreeFermion.sgn_mul_self, one_smul] at key
  refine key.symm.trans (Subtype.ext ?_)
  show sgn (τ.parity e) • (B.U e x *ᵥ cjVec _ (η.toFun x v).1) =
    (sgn (τ.parity e) • B.U e x) *ᵥ cjVec _ (η.toFun x v).1
  rw [smul_mulVec]

/-- It squares to the projection. -/
lemma gradationField_sq (η : B.twisted.Gradation) (x : τ.space) :
    B.gradationField η x * B.gradationField η x = B.P x :=
  Matrix.ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec, gradationField, fieldOf_mulVec _ x (Pi.single i 1), fieldOf_mulVec_coe]
    exact congrArg Subtype.val (η.toFun_toFun x _)

/-- The gradation of the field of a gradation. -/
lemma gradation_gradationField (η : B.twisted.Gradation) :
    B.gradation (B.isOddField_gradationField η) (B.gradationField_sq η) = η :=
  TwistedBundle.Gradation.ext_toFun fun x v => Subtype.ext (fieldOf_mulVec_coe η.toFun x v)

/-- Gradations of a continuous path of fields depend continuously on the parameter. -/
lemma continuous_gradation_path {F : I → τ.space → Matrix n n ℂ}
    (hc : Continuous fun p : I × τ.space => F p.1 p.2) (hF : ∀ t, B.IsOddField (F t))
    (hs : ∀ t x, F t x * F t x = B.P x) :
    Continuous fun p : I × TotalSpace ℂ B.twisted.bundle.E =>
      (⟨p.2.proj, (B.gradation (hF p.1) (hs p.1)).toFun p.2.proj p.2.snd⟩ :
        TotalSpace ℂ B.twisted.bundle.E) := by
  have d := FreeFermion.rangeBundle_isInducing (P := B.P) (hc := B.P.continuous) (hP := B.idem)
  exact d.continuous_iff.2 ((continuous_fst.comp (d.continuous.comp continuous_snd)).prodMk
    ((hc.comp (continuous_fst.prodMk (continuous_fst.comp (d.continuous.comp
      continuous_snd)))).matrix_mulVec (continuous_snd.comp (d.continuous.comp continuous_snd))))

/-- The fields of a continuous family of gradations are jointly continuous. -/
lemma continuous_gradationField_path (η : I → B.twisted.Gradation)
    (hη : Continuous fun p : I × TotalSpace ℂ B.twisted.bundle.E =>
      (⟨p.2.proj, (η p.1).toFun p.2.proj p.2.snd⟩ : TotalSpace ℂ B.twisted.bundle.E)) :
    Continuous fun p : I × τ.space => B.gradationField (η p.1) p.2 := by
  refine continuous_matrix fun i j => ?_
  have d := FreeFermion.rangeBundle_isInducing (P := B.P) (hc := B.P.continuous) (hP := B.idem)
  have hs : Continuous fun p : I × τ.space =>
      (⟨p.2, (B.P p.2).mulVecLin.rangeRestrict (Pi.single j 1)⟩ :
        TotalSpace ℂ B.twisted.bundle.E) :=
    d.continuous_iff.2 (continuous_snd.prodMk
      ((B.P.continuous.comp continuous_snd).matrix_mulVec continuous_const))
  refine ((continuous_apply i).comp (continuous_snd.comp (d.continuous.comp
    (hη.comp (continuous_fst.prodMk hs))))).congr fun p => ?_
  show ((η p.1).toFun p.2 _).1 i = _
  rw [gradationField, ← fieldOf_mulVec, mulVec_single_one]
  rfl

/-- A path of fields joins homotopic triples. -/
lemma mk_triple_path {F : I → τ.space → Matrix n n ℂ}
    (hc : Continuous fun p : I × τ.space => F p.1 p.2) (hF : ∀ t, B.IsOddField (F t))
    (hs : ∀ t x, F t x * F t x = B.P x) {A : τ.space → Matrix n n ℂ} (hA : B.IsOddField A)
    (hA2 : ∀ x, A x * A x = B.P x) :
    KaroubiK.mk (B.triple hA hA2 (hF 0) (hs 0)) =
      KaroubiK.mk (B.triple hA hA2 (hF 1) (hs 1)) :=
  KaroubiK.mk_of_homotopic ⟨B.twisted, fun _ => B.gradation hA hA2,
    fun t => B.gradation (hF t) (hs t), (B.gradation hA hA2).continuous_toFun.comp continuous_snd,
    B.continuous_gradation_path hc hF hs, rfl, rfl⟩

end BandFrame

/-- Every graded twisted bundle over a compact Hausdorff base is a band with a Hermitian field. -/
theorem GradedTwistedBundle.exists_band [CompactSpace τ.space] [T2Space τ.space]
    [Fintype (τ.sym ⧸ τ.kernel)]
    (T : GradedTwistedBundle τ (.trivial τ)) :
    ∃ (N : ℕ) (B : BandFrame τ (Fin N)) (A : τ.space → Matrix (Fin N) (Fin N) ℂ)
      (hA : B.IsOddField A) (hs : ∀ x, A x * A x = B.P x),
      (∀ x, (A x).IsHermitian) ∧ T.Iso (B.graded hA hs) := by
  classical
  obtain ⟨n, _, _, M, G, e, hG, hG2, hGo, he, heη, hP, hc⟩ :=
    exists_graded_embedding (E := T.toTwistedBundle) T.grading
  set B := M.band hP (fun x => (e.isProjTo_proj x).herm) fun x => (e.isProjTo_proj x).idem
  have hA : B.IsOddField fun x => G * e.proj x := M.isOddField_band hP _ _ hGo hc
  have hs : ∀ x, G * e.proj x * (G * e.proj x) = B.P x := fun x => by
    show _ = e.proj x
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (e.proj x), ← hc, Matrix.mul_assoc,
      (e.isProjTo_proj x).idem, ← Matrix.mul_assoc, hG2, Matrix.one_mul]
  let r := Fintype.equivFin n
  obtain ⟨f, hf, hfv⟩ := B.exists_reindex_iso r
  refine ⟨_, B.reindex r, _, hA.reindex r, fun x => ?_, fun x => ?_,
    GradedTwistedBundle.Iso.trans (Q := B.graded hA hs)
      ⟨fun x => e.rangeEquiv x, ⟨e.continuous_rangeEquiv.1, e.continuous_rangeEquiv.2,
        band_op_rangeEquiv M e hP he⟩, fun x v => Subtype.ext ?_⟩
      ⟨f, hf, fun x v => Subtype.ext ?_⟩⟩
  · simp [BandFrame.reindex, submatrix_mul_equiv, hs]
  · exact Matrix.IsHermitian.submatrix ((hG.commute_iff (e.isProjTo_proj x).herm).1 (hc x)) _
  · show (e.rangeEquiv x (T.grading.toFun x v)).1 = (G * e.proj x) *ᵥ (e.rangeEquiv x v).1
    rw [e.rangeEquiv_coe, e.rangeEquiv_coe, heη, ← mulVec_mulVec,
      ((e.isProjTo_proj x).fixed (e.map x v)).2 ⟨v, rfl⟩]
  · show (f x _).1 = (G * e.proj x).submatrix r.symm r.symm *ᵥ (f x v).1
    rw [hfv, hfv, submatrix_mulVec_equiv]
    simp [Function.comp_assoc]
    rfl

/-- Every triple over a compact Hausdorff base is a band with two fields, the first Hermitian. -/
theorem GradationTriple.exists_band [CompactSpace τ.space] [T2Space τ.space]
    [Fintype (τ.sym ⧸ τ.kernel)]
    (T : GradationTriple τ) :
    ∃ (N : ℕ) (B : BandFrame τ (Fin N)) (A A' : τ.space → Matrix (Fin N) (Fin N) ℂ)
      (hA : B.IsOddField A) (hs : ∀ x, A x * A x = B.P x) (hA' : B.IsOddField A')
      (hs' : ∀ x, A' x * A' x = B.P x),
      (∀ x, (A x).IsHermitian) ∧ T.Iso (B.triple hA hs hA' hs') := by
  obtain ⟨N, B, A, hA, hs, hh, f, hf, hg⟩ :=
    GradedTwistedBundle.exists_band (.ofGradation T.first)
  refine ⟨N, B, A, _, hA, hs, B.isOddField_gradationField (hf.push T.second),
    B.gradationField_sq _, hh, f, hf, hg, fun x v => ?_⟩
  show _ = (B.gradation (B.isOddField_gradationField (hf.push T.second))
    (B.gradationField_sq _)).toFun x (f x v)
  rw [B.gradation_gradationField]
  simp [TwistedBundle.IsIsoMap.push]

/-- Up to the relations both fields of a triple may be taken Hermitian. -/
theorem GradationTriple.exists_band_hermitian [CompactSpace τ.space] [T2Space τ.space]
    [Fintype (τ.sym ⧸ τ.kernel)]
    (T : GradationTriple τ) :
    ∃ (N : ℕ) (B : BandFrame τ (Fin N)) (A A' : τ.space → Matrix (Fin N) (Fin N) ℂ)
      (hA : B.IsOddField A) (hs : ∀ x, A x * A x = B.P x) (hA' : B.IsOddField A')
      (hs' : ∀ x, A' x * A' x = B.P x), (∀ x, (A x).IsHermitian) ∧
      (∀ x, (A' x).IsHermitian) ∧ KaroubiK.mk T = KaroubiK.mk (B.triple hA hs hA' hs') := by
  obtain ⟨N, B, A, A', hA, hs, hA', hs', hh, hi⟩ := T.exists_band
  obtain ⟨F, hc, hF, hF2, h0, h1⟩ := B.exists_path_hermitian hA' hs'
  refine ⟨N, B, A, F 1, hA, hs, hF 1, hF2 1, hh, h1, ?_⟩
  rw [KaroubiK.mk_iso hi, ← B.mk_triple_path hc hF hF2 hA hs]
  obtain rfl : F 0 = A' := funext h0
  rfl

/-- Homotopic gradations on one bundle give isomorphic graded bundles. -/
theorem GradedTwistedBundle.iso_of_path [CompactSpace τ.space] [T2Space τ.space]
    [Fintype (τ.sym ⧸ τ.kernel)]
    (E : TwistedBundle τ) (a : I → E.Gradation)
    (ha : Continuous fun p : I × TotalSpace ℂ E.bundle.E =>
      (⟨p.2.proj, (a p.1).toFun p.2.proj p.2.snd⟩ : TotalSpace ℂ E.bundle.E)) :
    GradedTwistedBundle.Iso (.ofGradation (a 0)) (.ofGradation (a 1)) := by
  obtain ⟨N, B, A₀, hA₀, hs₀, -, f, hf, -⟩ :=
    GradedTwistedBundle.exists_band (.ofGradation (a 0))
  let η := fun t => hf.push (a t)
  have hc : Continuous fun p : I × τ.space => B.gradationField (η p.1) p.2 :=
    B.continuous_gradationField_path η (hf.continuous_push ha)
  obtain ⟨R, R', hR, hR', hl, hr, hconj⟩ := B.exists_conj_of_path hc
    (fun t => B.isOddField_gradationField (η t)) fun t x => B.gradationField_sq (η t) x
  have hi : ∀ t x v, f x ((a t).toFun x v) = (η t).toFun x (f x v) := fun t x v => by
    simp [η, TwistedBundle.IsIsoMap.push]
  refine ⟨_, (hf.trans (BandFrame.isIsoMap_isoMap hR hR' hl hr)).trans hf.symm, fun x v => ?_⟩
  refine (f x).injective ?_
  simp only [LinearEquiv.trans_apply, hi, LinearEquiv.apply_symm_apply]
  refine Subtype.ext ?_
  show R x *ᵥ ((η 0).toFun x (f x v)).1 = ((η 1).toFun x _).1
  rw [← BandFrame.fieldOf_mulVec_coe, mulVec_mulVec,
    ← BandFrame.fieldOf_mulVec_coe (f := (η 1).toFun)]
  show _ = B.gradationField (η 1) x *ᵥ (R x *ᵥ (f x v).1)
  rw [mulVec_mulVec]
  exact congrFun (congrArg _ (hconj x).symm) _

end KTheory

end
