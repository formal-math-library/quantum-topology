/-
The Madsen–Tillmann spectrum `MTO(m)` by frames and by planes.
-/
import Canon.AlgebraicTopology.StableHomotopy.MadsenTillmannOrthogonal
import Canon.Lemmas.Checks.Spectra.ThomCompactification

/-!
# The spectrum `MTO(m)` by frames and by planes

The spectrum `SequentialSpectrum.madsenTillmannOrthogonal m` is made of orthonormal frames modulo
the orthogonal group, and `CobordismProgram.madsenTillmann θ` of the planes of a map `θ` to the
infinite Grassmannian.  For the identity of the Grassmannian the span of a frame identifies them.

## Main results

* `Checks.ThomFrames.exists_iso_madsenTillmann`: the isomorphism of the two spectra.
-/

open Matrix CategoryTheory CobordismProgram CobordismProgram.MadsenTillmann Set TopCat

noncomputable section

namespace Checks.ThomFrames

variable {m q : ℕ}

/-- The disc bundle over the orthonormal frames of `m` vectors of `ℝ^q`. -/
abbrev FrameDisc (m q : ℕ) : Type :=
  StiefelThom.Disc Unit true q 0 m

/-- The disc bundle over the planes of dimension `m` of `ℝ^q`. -/
abbrev PlaneDisc (m q : ℕ) : Type :=
  Disc (ContinuousMap.id (infiniteGrassmannian m)) q

/-- The columns of the matrix of a frame are orthonormal vectors. -/
def columns (x : FrameDisc m q) :
    {v : Fin m → EuclideanSpace ℝ (Fin q) // Orthonormal ℝ v} :=
  ⟨fun k => WithLp.toLp 2 fun i => x.1.2.1 (Sum.inl i) k, orthonormal_iff_ite.2 fun i j => by
    simpa [Matrix.mul_apply, Matrix.one_apply, PiLp.inner_apply, mul_comm] using
      congrFun₂ x.2.1 i j⟩

/-- The plane of a frame, with the same vector orthogonal to it. -/
def span (x : FrameDisc m q) : PlaneDisc m q :=
  ⟨(Theta.plane m q (columns x), WithLp.toLp 2 fun i => x.1.2.2 (Sum.inl i)),
    Submodule.span_le.2 (range_subset_iff.2 fun i => LinearMap.mem_range_self _ _), fun w hw => by
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨k, rfl⟩ := hw
        simpa [finiteCoordinates_apply, columns, Matrix.mulVec, dotProduct, mul_comm] using
          congrFun (x.2.2.1 rfl) k
      | zero => simp
      | add w w' _ _ h h' => simp [mul_add, Finset.sum_add_distrib, h, h']
      | smul r w _ h => simp [mul_left_comm _ r, ← Finset.mul_sum, h], by
      have h := x.2.2.2
      rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
      simpa [dotProduct, sq] using h⟩

/-- The plane depends continuously on the frame. -/
theorem continuous_span : Continuous (span : FrameDisc m q → PlaneDisc m q) := by
  have h : Continuous fun x : FrameDisc m q => x.1.2 :=
    continuous_snd.comp continuous_subtype_val
  have h' (i : Fin q) (k : Fin m) :
      Continuous fun x : FrameDisc m q => x.1.2.1 (Sum.inl i) k :=
    h.fst.matrix_elem _ _
  refine Continuous.subtype_mk (((Theta.continuous_plane q).comp (Continuous.subtype_mk
    (continuous_pi fun k => (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => h' i k))
      _)).prodMk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))) _
  exact (continuous_apply (Sum.inl i)).comp h.snd

/-- Every plane with a vector comes from a frame. -/
theorem surjective_span :
    Function.Surjective (span : FrameDisc m q → PlaneDisc m q) := by
  rintro ⟨⟨W, v⟩, hW, hv, hn⟩
  have hV := Submodule.map_comap_eq_self (show W.1 ≤ LinearMap.range (finiteCoordinates q) from hW)
  set V := W.1.comap (finiteCoordinates q)
  have hd : Module.finrank ℝ V = m := by
    rw [← Theta.finrank_eq W, ← hV]
    exact (Submodule.equivMapOfInjective _ (finiteCoordinates_injective q) V).finrank_eq
  let b := (stdOrthonormalBasis ℝ V).reindex (finCongr hd)
  have hb : Orthonormal ℝ fun k => (b k : EuclideanSpace ℝ (Fin q)) :=
    b.orthonormal.comp_linearIsometry V.subtypeₗᵢ
  refine ⟨⟨((), Matrix.of (Sum.elim (fun i k => (b k : EuclideanSpace ℝ (Fin q)) i) Fin.elim0),
    Sum.elim v Fin.elim0), ?_, fun _ => ?_, ?_⟩, Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)⟩
  · ext i j
    simpa [Matrix.mul_apply, Matrix.one_apply, PiLp.inner_apply, mul_comm] using
      orthonormal_iff_ite.1 hb i j
  · ext k
    simpa [finiteCoordinates_apply, Matrix.mulVec, dotProduct, mul_comm] using
      hv (finiteCoordinates q (b k)) (b k).2
  · have h := (sq_le_one_iff₀ (norm_nonneg _)).2 hn
    rw [EuclideanSpace.real_norm_sq_eq] at h
    simpa [dotProduct, sq] using h
  · change Submodule.span ℝ (range (finiteCoordinates q ∘ V.subtype ∘ b)) = W.1
    rw [range_comp, range_comp, ← Submodule.map_span, ← Submodule.map_span, ← b.coe_toBasis,
      b.toBasis.span_eq, Submodule.map_top, Submodule.range_subtype, hV]

/-- Frames of the same plane differ by an orthogonal matrix. -/
theorem exists_smul_eq {x y : FrameDisc m q} (h : span x = span y) :
    ∃ g : orthogonalGroup (Fin m) ℝ, StiefelThom.Disc.smul (MonoidHom.id _) g x = y := by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (Subtype.ext_iff.1 h)
  have hc (k : Fin m) : ∃ c : Fin m → ℝ, ∑ j, c j • finiteCoordinates q ((columns x).1 j) =
      finiteCoordinates q ((columns y).1 k) :=
    (Submodule.mem_span_range_iff_exists_fun ℝ).1
      ((congrArg Subtype.val h₁).ge (Submodule.subset_span ⟨k, rfl⟩))
  choose c hc using hc
  have hM : x.1.2.1 * (Matrix.of c)ᵀ = y.1.2.1 := by
    ext (i | i) k
    · simpa [Matrix.mul_apply, finiteCoordinates_apply, columns, mul_comm] using
        DFunLike.congr_fun (hc k) (i : ℕ)
    · exact i.elim0
  let g : orthogonalGroup (Fin m) ℝ := ⟨(Matrix.of c)ᵀ, (mem_orthogonalGroup_iff' _ _).2 (by
    change (Matrix.of c)ᵀᵀ * (Matrix.of c)ᵀ = 1
    rw [← y.2.1, ← hM, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ x.1.2.1,
      x.2.1, Matrix.one_mul])⟩
  refine ⟨g⁻¹, Subtype.ext (Prod.ext rfl (Prod.ext ?_ (funext ?_)))⟩
  · exact (congrArg (fun g : orthogonalGroup (Fin m) ℝ => x.1.2.1 * g.1) (inv_inv g)).trans hM
  · rintro (i | i)
    · exact congrFun (congrArg WithLp.ofLp h₂) i
    · exact i.elim0

/-- The frames with a vector form a compact space. -/
theorem compactSpace_disc : CompactSpace (FrameDisc m q) := by
  have hb {ι : Type} [Fintype ι] {v : ι → ℝ} (hv : v ⬝ᵥ v ≤ 1) (i : ι) : v i ∈ Icc (-1) 1 :=
    abs_le.1 (abs_le_one_iff_mul_self_le_one.2 ((Finset.single_le_sum
      (fun i _ => mul_self_nonneg (v i)) (Finset.mem_univ i)).trans hv))
  have hK : IsCompact ((univ : Set Unit) ×ˢ
      ((univ.pi fun _ => univ.pi fun _ => Icc (-1) 1 : Set (Matrix (Fin q ⊕ Fin 0) (Fin m) ℝ)) ×ˢ
        (univ.pi fun _ => Icc (-1) 1 : Set (Fin q ⊕ Fin 0 → ℝ)))) :=
    isCompact_univ.prod ((isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_Icc))
  refine isCompact_iff_compactSpace.1 (hK.of_isClosed_subset (IsClosed.and (isClosed_eq
    (by fun_prop) (by fun_prop)) (IsClosed.and ?_ (isClosed_le (by fun_prop) (by fun_prop))))
      fun x hx => ⟨mem_univ _, fun i _ k _ => ?_, fun i _ => hb hx.2.2 i⟩)
  · simpa using isClosed_eq (by fun_prop) (by fun_prop)
  · refine hb (v := fun i => x.2.1 i k) (le_of_eq ?_) i
    simpa [Matrix.mul_apply, dotProduct] using congrFun₂ hx.1 k k

/-- The span commutes with the passage to the next dimension. -/
theorem span_raise (t : unitInterval) (x : FrameDisc m q) :
    span (StiefelThom.Disc.raise t x) = raise _ t (span x) := by
  refine Subtype.ext (Prod.ext (Subtype.ext (congrArg (Submodule.span ℝ) (congrArg range
    (funext fun k => Finsupp.ext fun i => ?_)))) (congrArg (WithLp.toLp 2) (funext fun i => ?_)))
  · rw [finiteCoordinates_apply, finiteCoordinates_apply]
    obtain h | rfl | h := lt_trichotomy i q
    · rw [dif_pos h, dif_pos (h.trans q.lt_succ_self)]
      exact StiefelThom.snocRow_inl_castSucc x.1.2.1 ⟨i, h⟩ k
    · rw [dif_neg (lt_irrefl i), dif_pos i.lt_succ_self]
      exact StiefelThom.snocRow_last x.1.2.1 k
    · rw [dif_neg h.not_gt, dif_neg (by omega)]
  · induction i using Fin.lastCases with
    | last => simp [StiefelThom.Disc.raise]
    | cast i => simp [StiefelThom.Disc.raise, span]

/-- An orthogonal matrix does not change the plane of a frame. -/
theorem span_smul (g : orthogonalGroup (Fin m) ℝ) (x : FrameDisc m q) :
    span (StiefelThom.Disc.smul (MonoidHom.id _) g x) = span x := by
  have := Theta.finiteDimensional (span x).1.1
  refine Subtype.ext (Prod.ext (Subtype.ext (Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.2 (range_subset_iff.2 fun k => ?_))
      ((Theta.finrank_eq _).trans (Theta.finrank_eq _).symm))) rfl)
  refine (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨fun j => (g⁻¹).1 j k, ?_⟩
  ext i
  by_cases h : i < q <;>
    simp [finiteCoordinates_apply, h, columns, StiefelThom.Disc.smul, Matrix.mul_apply, mul_comm]

/-- The length of the vector is the same in both models. -/
theorem norm_span_eq_one_iff (x : FrameDisc m q) :
    ‖(span x).1.2‖ = 1 ↔ x.1.2.2 ⬝ᵥ x.1.2.2 = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, span, sq]

/-- The span as a bijection of the Thom spaces. -/
def spanEquiv (m q : ℕ) :
    StiefelThom.Space (MonoidHom.id (orthogonalGroup (Fin m) ℝ)) Unit true 0 q ≃
      ThomSpace (ContinuousMap.id (infiniteGrassmannian m)) q where
  toFun := Quotient.lift
    (Sum.elim (fun x => ThomSpace.mk _ (span x)) fun _ => ThomSpace.base _ q) (by
      have h : ∀ a : FrameDisc m q ⊕ Unit, StiefelThom.IsCollapsed a →
          Sum.elim (fun x => ThomSpace.mk _ (span x)) (fun _ => ThomSpace.base _ q) a =
            ThomSpace.base (ContinuousMap.id (infiniteGrassmannian m)) q := by
        rintro (x | u) hx
        · exact ThomSpace.mk_eq_base _ ((norm_span_eq_one_iff x).2 hx)
        · rfl
      rintro a b (⟨ha, hb⟩ | ⟨g, rfl⟩)
      · exact (h a ha).trans (h b hb).symm
      · obtain x | u := a
        · exact congrArg (ThomSpace.mk _) (span_smul g x).symm
        · rfl)
  invFun := Quot.lift
    (Sum.elim (fun p => StiefelThom.Space.mk _ (Function.surjInv surjective_span p))
      fun _ => StiefelThom.Space.base _) (by
        rintro _ _ ⟨p, rfl, rfl, hp⟩
        exact StiefelThom.Space.mk_eq_base ((norm_span_eq_one_iff _).1
          ((congrArg (fun p : PlaneDisc m q => ‖p.1.2‖) (Function.surjInv_eq _ p)).trans hp)))
  left_inv := by
    rintro ⟨x | u⟩
    · obtain ⟨g, hg⟩ := exists_smul_eq (Function.surjInv_eq surjective_span (span x))
      exact (StiefelThom.Space.mk_smul g _).symm.trans (congrArg (StiefelThom.Space.mk _) hg)
    · rfl
  right_inv := by
    rintro ⟨p | u⟩
    · exact congrArg (ThomSpace.mk _) (Function.surjInv_eq surjective_span p)
    · rfl

/-- The Thom spaces of the planes are Hausdorff. -/
theorem t2Space_thomSpace (m q : ℕ) :
    T2Space ((madsenTillmann (ContinuousMap.id (infiniteGrassmannian m))).space q) := by
  have := Theta.t2Space (d := m)
  have hc := ThomCompactification.isCompact_stage_id (d := m) q
  obtain ⟨e, -⟩ := ThomCompactification.exists_homeomorph_onePoint _ q hc
  have := ThomCompactification.compactSpace_disc _ q hc
  have : T2Space (PlaneDisc m q) :=
    inferInstanceAs (T2Space {p : infiniteGrassmannian m × EuclideanSpace ℝ (Fin q) // _})
  have := (ThomCompactification.isOpenEmbedding_shrink
    (ContinuousMap.id (infiniteGrassmannian m)) q).locallyCompactSpace
  exact e.symm.t2Space

/-- The span as a homeomorphism of the Thom spaces. -/
def spanHomeo (m q : ℕ) :
    (SequentialSpectrum.madsenTillmannOrthogonal m).space q ≃ₜ
      (madsenTillmann (ContinuousMap.id (infiniteGrassmannian m))).space q :=
  have := compactSpace_disc (m := m) (q := q)
  have : CompactSpace ((SequentialSpectrum.madsenTillmannOrthogonal m).space q) :=
    Quotient.compactSpace
  have := t2Space_thomSpace m q
  Continuous.homeoOfEquivCompactToT2 (f := spanEquiv m q)
    (continuous_quot_lift _ ((continuous_quot_mk.comp
      (continuous_inl.comp continuous_span)).sumElim continuous_const))

/-- The homeomorphisms commute with the structure maps. -/
theorem spanHomeo_structMap (m q : ℕ) (t : unitInterval)
    (z : (SequentialSpectrum.madsenTillmannOrthogonal m).space q) :
    spanHomeo m (q + 1) ((SequentialSpectrum.madsenTillmannOrthogonal m).structMap q (t, z)) =
      (madsenTillmann (ContinuousMap.id (infiniteGrassmannian m))).structMap q
        (t, spanHomeo m q z) := by
  obtain ⟨x | u⟩ := z
  · exact congrArg (ThomSpace.mk _) (span_raise t x)
  · rfl

/-- **The two models of `MTO(m)` agree.** The span of a frame identifies the spectrum made of
orthonormal frames with that of the identity of the infinite Grassmannian. -/
theorem exists_iso_madsenTillmann (m : ℕ) :
    ∃ e : SequentialSpectrum.madsenTillmannOrthogonal m ≅
        madsenTillmann (ContinuousMap.id (infiniteGrassmannian m)),
      ∀ (q : ℕ) (x : FrameDisc m q),
        SequentialSpectrum.Hom.app e.hom q (StiefelThom.Space.mk _ x) = ThomSpace.mk _ (span x) :=
  ⟨{ hom := ⟨fun q => ⟨spanHomeo m q, (spanHomeo m q).continuous⟩, fun _ => rfl,
        spanHomeo_structMap m⟩
     inv := ⟨fun q => ⟨(spanHomeo m q).symm, (spanHomeo m q).symm.continuous⟩, fun _ => rfl,
        fun q t z => (spanHomeo m (q + 1)).injective (by simp [spanHomeo_structMap])⟩
     hom_inv_id := SequentialSpectrum.hom_ext fun q => (spanHomeo m q).symm_apply_apply
     inv_hom_id := SequentialSpectrum.hom_ext fun q => (spanHomeo m q).apply_symm_apply },
    fun _ _ => rfl⟩

end Checks.ThomFrames
