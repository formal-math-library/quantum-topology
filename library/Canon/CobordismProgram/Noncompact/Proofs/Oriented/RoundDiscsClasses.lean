import Canon.CobordismLow.Structured.Proofs.Continuous.Comparison
import Canon.CobordismProgram.CalabiYau
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.FrameParams

/-!
# The data of a round disc over a family of frames

At each parameter a round disc has a plane, a tilt and a frame of one fibre, determined up to a
common orthogonal matrix.  So a continuous family of frames over the base points fixes the vectors
and the tilts, which are then continuous, as they are read off the classes at the centres.  The
classes at all points of the disc are those of the frame and the coordinate vectors.

## Main definitions

* `CobordismProgram.Oriented.IsDiscData`: frames, vectors and tilts presenting a disc.
* `CobordismProgram.Oriented.discPoint`, `discFrame`: points of a disc and their vectors.

## Main results

* `CobordismProgram.Oriented.IsDiscData.unique`
* `CobordismProgram.Oriented.classAt_disc`
* `CobordismProgram.Oriented.continuous_discData`
-/

open CategoryTheory Simplicial Opposite Set Bundle Canon Canon.Bordism HigherCat HigherBord
open CobordismLow
open scoped Topology

noncomputable section

namespace CobordismProgram.Oriented

/-- The point of a tilted disc in the plane of `v` under `w`. -/
def discPoint (v : StableTuple 2) (c w : Fin 2 → ℝ) : Bordism.Ambient 2 :=
  (w 0 • v 0 + w 1 • v 1, ![c 0 * w 0 + c 1 * w 1, -(w 0 ^ 2 + w 1 ^ 2)])

/-- The coordinate vectors of a tilted disc under `w`. -/
def discFrame (v : StableTuple 2) (c w : Fin 2 → ℝ) (j : Fin 2) : Bordism.Ambient 2 :=
  (v j, ![c j, -(2 * w j)])

/-- A combination of the coordinate vectors. -/
theorem sum_smul_discFrame (v : StableTuple 2) (c w a : Fin 2 → ℝ) :
    ∑ j, a j • discFrame v c w j = (a 0 • v 0 + a 1 • v 1,
      ![c 0 * a 0 + c 1 * a 1, -(2 * (w 0 * a 0 + w 1 * a 1))]) := by
  refine Prod.ext (by simp [discFrame, Fin.sum_univ_two]) (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
  · simp [discFrame, Fin.sum_univ_two]
    ring
  · simp [discFrame, Fin.sum_univ_two]
    ring

/-- The centre of a disc. -/
theorem discPoint_zero (v : StableTuple 2) (c : Fin 2 → ℝ) : discPoint v c 0 = 0 :=
  Prod.ext (by simp [discPoint]) (funext (Fin.forall_fin_two.2 ⟨by simp [discPoint],
    by simp [discPoint]⟩))

/-- An orthonormal pair is independent. -/
theorem _root_.CobordismProgram.IsOrthonormalPair.linearIndependent {v : StableTuple 2}
    (h : IsOrthonormalPair v) : LinearIndependent ℝ v := by
  obtain ⟨N, -, hdot⟩ := h
  refine Fintype.linearIndependent_iff.2 fun a ha i ↦ ?_
  have hr : ∀ r, a 0 * v 0 r + a 1 * v 1 r = 0 := fun r ↦ by
    simpa [Fin.sum_univ_two] using congrFun ha r
  have h0 : a 0 * (∑ r ∈ Finset.range N, v 0 r * v i r) +
      a 1 * (∑ r ∈ Finset.range N, v 1 r * v i r) = 0 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    linear_combination v i r * hr r
  rw [hdot, hdot] at h0
  fin_cases i <;> simpa using h0

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {l : ℕ} {k : Fin 2 → ℕ}
  {p : StableStrTuple (EuclideanSpace ℝ (Fin 2)) E 2 2 1 k l}

variable (p) in
/-- A frame over one point, vectors and a tilt present the disc of a tuple over a parameter. -/
def IsDiscData (s : ExtSimplex l) (β : OrthonormalFrameB 2 E) (v : StableTuple 2)
    (c : Fin 2 → ℝ) : Prop :=
  IsOrthonormalPair v ∧ c 0 ^ 2 + c 1 ^ 2 ≤ 1 ∧
    ∀ z : GraphInf (EuclideanSpace ℝ (Fin 2)) E (1 + 1) l, z.1.1.2.2 = s →
      (z ∈ p.1.2 0 ↔ ∃ w a : Fin 2 → ℝ, w 0 ^ 2 + w 1 ^ 2 < 4 ∧
        z = roundPoint E v c β.proj β.basis s w a)

section Data

variable {s : ExtSimplex l} {β β' : OrthonormalFrameB 2 E} {v v' : StableTuple 2}
  {c c' : Fin 2 → ℝ}

/-- The points of the disc lie on the tuple, with their vectors and the frame. -/
theorem IsDiscData.mem (h : IsDiscData p s β v c) {w : Fin 2 → ℝ}
    (hw : w 0 ^ 2 + w 1 ^ 2 < 4) (a : Fin 2 → ℝ) :
    ((FramedTuple.pointInf (discPoint v c w, s), ∑ j, a j • discFrame v c w j),
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) β.proj (∑ j, a j • β.basis j)) ∈ p.1.2 0 := by
  refine (h.2.2 _ rfl).2 ⟨w, a, hw, ?_⟩
  rw [sum_smul_discFrame, Fin.sum_univ_two]
  rfl

/-- The frame and the coordinate vectors represent the class of the tuple on the disc. -/
theorem IsDiscData.isRepAt (h : IsDiscData p s β v c) {w : Fin 2 → ℝ}
    (hw : w 0 ^ 2 + w 1 ^ 2 < 4) :
    IsRepAt p (discPoint v c w, s) (β, discFrame v c w) :=
  ⟨0, h.mem hw⟩

/-- The points of the disc are points of the underlying family. -/
theorem IsDiscData.mem_total (h : IsDiscData p s β v c) {w : Fin 2 → ℝ}
    (hw : w 0 ^ 2 + w 1 ^ 2 < 4) : (discPoint v c w, s) ∈ p.forget.toFamily.total :=
  mem_iUnion.2 ⟨0, _, h.mem hw 0, rfl⟩

/-- The points over a parameter are those of the disc. -/
theorem IsDiscData.exists_of_mem_total (h : IsDiscData p s β v c) {e : Bordism.Ambient 2}
    (he : (e, s) ∈ p.forget.toFamily.total) :
    ∃ w : Fin 2 → ℝ, w 0 ^ 2 + w 1 ^ 2 < 4 ∧ discPoint v c w = e := by
  obtain ⟨i, z, hz, hze⟩ := mem_iUnion.1 he
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain ⟨w, a, hw, rfl⟩ := (h.2.2 z (congrArg (fun y : TotalInf 2 l ↦ y.2.2) hze :)).1 hz
  exact ⟨w, hw, Prod.ext (congrArg Prod.fst hze :)
    (congrArg (fun y : TotalInf 2 l ↦ y.2.1) hze :)⟩

/-- All frames of a disc lie over one point. -/
theorem IsDiscData.proj_eq (h : IsDiscData p s β v c) (h' : IsDiscData p s β' v' c') :
    β.proj = β'.proj := by
  obtain ⟨w, a, -, e⟩ := (h'.2.2 _ rfl).1 (h.mem (w := 0) (by norm_num) 0)
  exact (congrArg (fun z : GraphInf (EuclideanSpace ℝ (Fin 2)) E (1 + 1) l ↦ z.2.proj) e :)

/-- **A frame determines the vectors and the tilt.** -/
theorem IsDiscData.unique (h : IsDiscData p s β v c) (h' : IsDiscData p s β v' c') :
    v = v' ∧ c = c' := by
  have key : ∀ j, v j = v' j ∧ c j = c' j := fun j ↦ by
    obtain ⟨w, a, -, e⟩ :=
      (h'.2.2 _ rfl).1 (h.mem (w := 0) (by norm_num) (Pi.single j 1))
    have hpt : (0 : ℕ → ℝ) = w 0 • v' 0 + w 1 • v' 1 :=
      (congrArg Prod.fst (discPoint_zero v c)).symm.trans
        (congrArg (fun z : GraphInf (EuclideanSpace ℝ (Fin 2)) E (1 + 1) l ↦ z.1.1.1) e :)
    have hw : w = 0 := funext (Fintype.linearIndependent_iff.1 h'.1.linearIndependent w
      (by simpa [Fin.sum_univ_two] using hpt.symm))
    have ha : a = Pi.single j 1 := eq_of_sum_smul_eq β.basis <| by
      have he := TotalSpace.mk_inj.1
        (congrArg Prod.snd e : TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) β.proj _ = _)
      exact ((Fin.sum_univ_two _).trans he.symm)
    have hvec : (∑ i, (Pi.single j 1 : Fin 2 → ℝ) i • discFrame v c 0 i) =
        ∑ i, (Pi.single j 1 : Fin 2 → ℝ) i • discFrame v' c' 0 i := by
      conv_rhs => rw [sum_smul_discFrame, ← ha, ← hw]
      exact (congrArg (fun z : GraphInf (EuclideanSpace ℝ (Fin 2)) E (1 + 1) l ↦ z.1.2) e :)
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at hvec
    exact ⟨congrArg Prod.fst hvec, congrFun (congrArg Prod.snd hvec) 0⟩
  exact ⟨funext fun j ↦ (key j).1, funext fun j ↦ (key j).2⟩

/-- Coefficients of a combination of turned vectors. -/
theorem smul_frameSMul_add {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : Matrix.orthogonalGroup (Fin 2) ℝ) (u : Fin 2 → V) (a : Fin 2 → ℝ) :
    a 0 • Canon.frameSMul g u 0 + a 1 • Canon.frameSMul g u 1 =
      Matrix.vecMul a g.1 0 • u 0 + Matrix.vecMul a g.1 1 • u 1 := by
  simp only [Canon.frameSMul, Fin.sum_univ_two, Matrix.vecMul, dotProduct, smul_add, smul_smul,
    add_smul]
  abel

/-- Turning preserves products. -/
theorem vecMul_inner (g : Matrix.orthogonalGroup (Fin 2) ℝ) (a w : Fin 2 → ℝ) :
    Matrix.vecMul a g.1 0 * Matrix.vecMul w g.1 0 + Matrix.vecMul a g.1 1 * Matrix.vecMul w g.1 1 =
      a 0 * w 0 + a 1 * w 1 := by
  have hg := (Matrix.mem_orthogonalGroup_iff _ _).mp g.2
  have h : ∀ i k, g.1 i 0 * g.1 k 0 + g.1 i 1 * g.1 k 1 =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) i k := fun i k ↦ by
    have e := congrFun (congrFun (show g.1 * g.1.transpose = 1 from hg) i) k
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using e
  have h00 := h 0 0
  have h01 := h 0 1
  have h11 := h 1 1
  simp at h00 h01 h11
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  linear_combination (a 0 * w 0) * h00 + (a 0 * w 1 + a 1 * w 0) * h01 + (a 1 * w 1) * h11

/-- Turned vectors of an orthonormal pair form one. -/
theorem _root_.CobordismProgram.IsOrthonormalPair.frameSMul {v : StableTuple 2}
    (h : IsOrthonormalPair v) (g : Matrix.orthogonalGroup (Fin 2) ℝ) :
    IsOrthonormalPair (Canon.frameSMul g v) := by
  obtain ⟨N, hN, hdot⟩ := h
  refine ⟨N, fun i r hr ↦ by simp [Canon.frameSMul, hN _ r hr], fun i j ↦ ?_⟩
  have hg := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff _ _).mp g.2) i) j
  rw [Matrix.one_apply] at hg
  rw [← hg]
  simp only [Canon.frameSMul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two,
    Matrix.mul_apply]
  have h00 := hdot 0 0
  have h01 := hdot 0 1
  have h11 := hdot 1 1
  simp only [if_true, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, if_false] at h00 h01 h11
  refine Eq.trans (b := g.1 i 0 * g.1 j 0 * (∑ r ∈ Finset.range N, v 0 r * v 0 r) +
    (g.1 i 0 * g.1 j 1 + g.1 i 1 * g.1 j 0) * (∑ r ∈ Finset.range N, v 0 r * v 1 r) +
    g.1 i 1 * g.1 j 1 * (∑ r ∈ Finset.range N, v 1 r * v 1 r)) ?_ ?_
  · simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  · rw [h00, h01, h11]
    simp

/-- Turned data present the same disc. -/
theorem IsDiscData.turn (h : IsDiscData p s β v c) (g : Matrix.orthogonalGroup (Fin 2) ℝ) :
    IsDiscData p s (g • β) (Canon.frameSMul g v) (Canon.frameSMul g c) := by
  have hb : ⇑(g • β).basis = Canon.frameSMul g ⇑β.basis :=
    funext fun j ↦ rotateBasis_apply g β.basis j
  have hc : ∀ a : Fin 2 → ℝ, Canon.frameSMul g c 0 * a 0 + Canon.frameSMul g c 1 * a 1 =
      c 0 * Matrix.vecMul a g.1 0 + c 1 * Matrix.vecMul a g.1 1 := fun a ↦ by
    have := smul_frameSMul_add g c a
    simp only [smul_eq_mul] at this
    linear_combination this
  have hpoint : ∀ w a, roundPoint E (Canon.frameSMul g v) (Canon.frameSMul g c) β.proj
      (Canon.frameSMul g ⇑β.basis) s w a =
        roundPoint E v c β.proj β.basis s (Matrix.vecMul w g.1) (Matrix.vecMul a g.1) :=
    fun w a ↦ by
    simp only [roundPoint, smul_frameSMul_add, hc, vecMul_inner g w a]
    simp only [pow_two, vecMul_inner g w w]
  refine ⟨h.1.frameSMul g, ?_, fun z hz ↦ (h.2.2 z hz).trans ⟨?_, ?_⟩⟩
  · refine le_of_eq_of_le ?_ h.2.1
    have h0 := hc (Canon.frameSMul g c)
    have hv : Matrix.vecMul (Canon.frameSMul g c) g.1 = c := by
      have hg := (Matrix.mem_orthogonalGroup_iff' _ _).mp g.2
      rw [show Canon.frameSMul g c = Matrix.mulVec g.1 c from funext fun j ↦ by
        simp [Canon.frameSMul, Matrix.mulVec, dotProduct], ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec]
      exact (congrArg (Matrix.mulVec · c) hg).trans (Matrix.one_mulVec c)
    rw [hv] at h0
    linear_combination h0
  · rintro ⟨w, a, hw, rfl⟩
    have hvec : ∀ u : Fin 2 → ℝ, Matrix.vecMul (Matrix.vecMul u g.1.transpose) g.1 = u := fun u ↦ by
      have hg := (Matrix.mem_orthogonalGroup_iff' _ _).mp g.2
      rw [Matrix.vecMul_vecMul, show g.1.transpose * g.1 = 1 from hg, Matrix.vecMul_one]
    refine ⟨Matrix.vecMul w g.1.transpose, Matrix.vecMul a g.1.transpose, ?_, ?_⟩
    · have := vecMul_inner g (Matrix.vecMul w g.1.transpose) (Matrix.vecMul w g.1.transpose)
      rw [hvec] at this
      linarith
    · refine Eq.symm ((congrArg (fun b ↦ roundPoint E _ _ β.proj b s _ _) hb).trans ?_)
      rw [hpoint, hvec, hvec]
  · rintro ⟨w, a, hw, rfl⟩
    refine ⟨_, _, ?_, (congrArg (fun b ↦ roundPoint E _ _ β.proj b s w a) hb).trans (hpoint w a)⟩
    have := vecMul_inner g w w
    linarith

/-- Every frame over the point of a disc presents it. -/
theorem IsDiscData.exists_data (h : IsDiscData p s β v c) (hβ : β'.proj = β.proj) :
    ∃ v' c', IsDiscData p s β' v' c' := by
  obtain ⟨x, b⟩ := β
  obtain ⟨x', b'⟩ := β'
  obtain rfl : x' = x := hβ
  refine ⟨Canon.frameSMul (frameMatrix b b') v, Canon.frameSMul (frameMatrix b b') c, ?_⟩
  have e : frameMatrix b b' • OrthonormalFrameB.mk x' b = OrthonormalFrameB.mk x' b' :=
    congrArg (OrthonormalFrameB.mk x') (rotateBasis_frameMatrix b b')
  exact (congrArg (IsDiscData p s · _ _) e).mp (h.turn (frameMatrix b b'))

variable [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]

/-- **The class at a point of the disc.** -/
theorem classAt_disc (h : IsDiscData p s β v c) {q : p.forget.toFamily.total} {w : Fin 2 → ℝ}
    (hw : w 0 ^ 2 + w 1 ^ 2 < 4) (hq : (discPoint v c w, s) = q.1) :
    classAt p q = Quotient.mk _ (β, discFrame v c w) :=
  classAt_eq_of_isRepAt q (hq ▸ h.isRepAt hw)

/-- A family of round discs has data at every parameter. -/
theorem exists_isDiscData (h : IsRoundDiscFamily E p.1.1 (p.1.2 0)) (s : ExtSimplex l) :
    ∃ β v c, IsDiscData p s β v c := by
  obtain ⟨v, c, x, b, hv, hc, hb, hiff⟩ := h.2 s
  obtain ⟨b₀⟩ := nonempty_fibreBasis (n := 2) (E := E) x
  have hspan : ⊤ ≤ Submodule.span ℝ (range b) :=
    (hb.linearIndependent.span_eq_top_of_card_eq_finrank
      (Module.finrank_eq_card_basis b₀.toBasis).symm).ge
  refine ⟨OrthonormalFrameB.mk x (OrthonormalBasis.mk hb hspan), v, c, hv, hc, fun z hz ↦ ?_⟩
  rw [show ⇑(OrthonormalFrameB.mk x (OrthonormalBasis.mk hb hspan)).basis = b from
    OrthonormalBasis.coe_mk hb hspan]
  exact hiff z hz

end Data

section Continuity

variable [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]

/-- Vectors whose classes with continuous frames are continuous are continuous. -/
theorem continuous_of_continuous_mk {Y : Type*} [TopologicalSpace Y] {β : Y → OrthonormalFrameB 2 E}
    {F : Y → Fin 2 → Bordism.Ambient 2} (hβ : Continuous β)
    (hF : Continuous fun y ↦ (Quotient.mk _ (β y, F y) : FrameClass 2 E)) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun y₀ ↦ ?_
  obtain ⟨U, hU, hy₀, S, hS⟩ :=
    OrthonormalFrameB.exists_continuousOn_frames (n := 2) (E := E) (β y₀).proj
  have hproj : Continuous fun y ↦ (β y).proj := OrthonormalFrameB.continuous_proj.comp hβ
  refine ContinuousOn.continuousAt (s := (fun y ↦ (β y).proj) ⁻¹' U) ?_
    ((hU.preimage hproj).mem_nhds hy₀)
  refine continuousOn_iff_continuous_domRestrict.2 ?_
  let W := (fun y ↦ (β y).proj) ⁻¹' U
  let Φ : FrameClass 2 E → Fin 2 → Bordism.Ambient 2 := Quotient.lift
    (fun z : OrthonormalFrameB 2 E × (Fin 2 → Bordism.Ambient 2) ↦
      Canon.frameSMul (frameMatrix z.1.basis (S z.1.proj)) z.2)
    fun _ _ h ↦ frameSMul_frameMatrix_congr S h
  have hΦ : Continuous fun y : W ↦
      Canon.frameSMul (frameMatrix (β y).basis (S (β y).proj)) (F y) :=
    continuous_iff_continuousAt.2 fun y ↦ ContinuousAt.comp
      (g := Φ) (f := fun y : W ↦ (Quotient.mk _ (β y.1, F y.1) : FrameClass 2 E))
      (continuousAt_frameSMul_frameMatrix S hU hS (β y.1, F y.1) y.2)
      (hF.comp continuous_subtype_val).continuousAt
  refine Continuous.congr (f := fun y : W ↦ Canon.frameSMul
    (frameMatrix (S (β y).proj) (β y).basis)
    (Canon.frameSMul (frameMatrix (β y).basis (S (β y).proj)) (F y))) ?_ fun y ↦ ?_
  · refine continuous_pi fun j ↦ ?_
    show Continuous fun y : W ↦ ∑ i, (frameMatrix (S (β y).proj) (β y).basis).1 j i • _
    refine continuous_finsetSum _ fun i _ ↦ Continuous.smul
      (f := fun y : W ↦ (frameMatrix (S (β y).proj) (β y.1).basis).1 j i)
      (g := fun y : W ↦ Canon.frameSMul (frameMatrix (β y.1).basis (S (β y).proj)) (F y) i)
      ?_ ((continuous_apply i).comp hΦ)
    exact Continuous.inner_bundle (F := EuclideanSpace ℝ (Fin 2)) (E := E)
      (b := fun y : W ↦ (β y.1).proj) (v := fun y ↦ S (β y.1).proj i)
      (w := fun y ↦ (β y.1).basis j)
      ((hS i).comp_continuous (hproj.comp continuous_subtype_val) fun y ↦ y.2)
      ((OrthonormalFrameB.continuous_basis_apply j).comp (hβ.comp continuous_subtype_val))
  · rw [← Canon.frameSMul_mul, show frameMatrix (S (β y).proj) (β y.1).basis *
      frameMatrix (β y.1).basis (S (β y).proj) = 1 from rotateBasis_injective (β y.1).basis (by
        show rotateBasis _ _ = rotateBasis 1 _
        rw [rotateBasis_mul, rotateBasis_frameMatrix, rotateBasis_frameMatrix, rotateBasis_one]),
      Canon.frameSMul_one]
    rfl

variable {β : ExtSimplex l → OrthonormalFrameB 2 E} {v : ExtSimplex l → StableTuple 2}
  {c : ExtSimplex l → Fin 2 → ℝ}

/-- **Vectors and tilts of discs along continuous frames are continuous.** -/
theorem continuous_discData (hβ : Continuous β) (h : ∀ s, IsDiscData p s (β s) (v s) (c s)) :
    Continuous v ∧ Continuous c := by
  have hmem : ∀ s, ((0 : Bordism.Ambient 2), s) ∈ p.forget.toFamily.total := fun s ↦
    discPoint_zero (v s) (c s) ▸ (h s).mem_total (w := 0) (by norm_num)
  have hF : Continuous fun s ↦ discFrame (v s) (c s) 0 := by
    refine continuous_of_continuous_mk hβ (Continuous.congr
      ((continuous_classAt p).comp ((continuous_const.prodMk continuous_id).subtype_mk hmem)) ?_)
    exact fun s ↦ classAt_disc (h s) (w := 0) (by norm_num)
      (Prod.ext (discPoint_zero (v s) (c s)) rfl)
  exact ⟨continuous_pi fun j ↦ (continuous_apply j).comp hF |>.fst, continuous_pi fun j ↦
    ((continuous_apply (0 : Fin 2)).comp ((continuous_apply j).comp hF).snd).congr fun s ↦ rfl⟩

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] in
/-- Discs along frames lie in one finite-dimensional space. -/
theorem exists_forall_discData_eq_zero (h : ∀ s, IsDiscData p s (β s) (v s) (c s)) :
    ∃ N, ∀ s j r, N ≤ r → v s j r = 0 := by
  obtain ⟨r₀, σ, -, hG, -⟩ := exists_strSimplex p 0
  refine ⟨r₀, fun s j r hr ↦ ?_⟩
  obtain ⟨x, w, hz⟩ := mem_graphInf_iff.1 (hG.symm ▸ (h s).mem (w := 0) (by norm_num)
    (Pi.single j 1))
  have := congrArg (fun z : GraphInf (EuclideanSpace ℝ (Fin 2)) E (1 + 1) l ↦ z.1.2.1 r) hz
  simpa [discFrame, inclLinear, not_lt.2 hr, Pi.single_apply, Finset.sum_ite_eq'] using this

end Continuity

end CobordismProgram.Oriented

end
