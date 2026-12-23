import Canon.CobordismSingularities.Structured.Bord
import Canon.CobordismSingularities.Structured.Proofs.Excision.Shape
import Canon.Topology.OrthonormalFrameBundle

/-!
# The shape for excision of a structured shape

The frames of a structured shape are the orthonormal frames of its bundles.  Over a point of a
link a representative is a frame of the bundle of the stratum with the vectors of the cylinder on
the link that the link takes to it, read through the frame at the label, and the identifications
of the walls inside the link as offsets from the point.

## Main definitions

* `CobordismSingularities.Structured.Excision.fibreWalls`: the walls inside a link at a point.
* `CobordismSingularities.Structured.Excision.fibreLink`: a stratum of a link with representatives.
* `CobordismSingularities.Structured.Excision.ofShape`: the shape for excision.

## Main results

* `CobordismSingularities.Structured.Excision.boxComb_padSMul`: combinations of rotated vectors.
* `CobordismSingularities.Structured.Excision.rotBox_linkDirection`: rotated box components.
-/

open Bundle Set Canon Canon.Bordism

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n c : ℕ}

/-! ### Rotations -/

/-- A sum over `Fin n` splits off the directions from `c` on. -/
theorem sum_eq_sum_low_add_sum_high {A : Type*} [AddCommMonoid A] (f : Fin n → A) :
    ∑ d, f d = (∑ d : Fin n, if (d : ℕ) < c then f d else 0) +
      ∑ q : Fin (n - c), f ⟨q + c, by omega⟩ := by
  have h : ∀ d : Fin n, f d = (if (d : ℕ) < c then f d else 0) +
      (if c ≤ (d : ℕ) then f d else 0) := fun d ↦ by
    by_cases hd : (d : ℕ) < c
    · simp [hd, Nat.not_le.2 hd]
    · simp [hd, Nat.not_lt.1 hd]
  rw [Finset.sum_congr rfl fun d _ ↦ h d, Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_filter]
  refine (Finset.sum_nbij (fun q : Fin (n - c) ↦ (⟨q + c, by omega⟩ : Fin n))
    (fun q _ ↦ by simp) (fun q _ q' _ e ↦ ?_) (fun d hd ↦ ?_) fun q _ ↦ rfl).symm
  · exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val e))
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at hd
    exact ⟨⟨d - c, by omega⟩, Finset.mem_coe.2 (Finset.mem_univ _),
      Fin.ext (Nat.sub_add_cancel hd)⟩

/-- Combinations of rotated vectors are combinations with components rotated back. -/
theorem sum_smul_frameSMul {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : Matrix.orthogonalGroup (Fin r) ℝ) (a : Fin r → ℝ) (v : Fin r → V) :
    ∑ d, a d • frameSMul g v d = ∑ q, frameSMul g⁻¹ a q • v q := by
  simp only [frameSMul, Finset.smul_sum, smul_smul, Finset.sum_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  congr 1
  rw [show ((g⁻¹ : Matrix.orthogonalGroup (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) q d =
    (g : Matrix (Fin r) (Fin r) ℝ) d q from rfl, mul_comm]

/-- The combination of the box vectors of a rotated frame is that of the frame with the components
rotated back. -/
theorem boxComb_padSMul (g : Matrix.orthogonalGroup (Fin (n - c)) ℝ) (v : Fin n → Ambient n)
    (a : Fin n → ℝ) : boxComb c (padSMul g v) a = boxComb c v (rotBox g⁻¹ a) := by
  rw [boxComb, boxComb, sum_eq_sum_low_add_sum_high (c := c),
    sum_eq_sum_low_add_sum_high (c := c) (f := fun d ↦ rotBox g⁻¹ a d • boxFrame c v d)]
  congr 1
  · refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs with hd
    · have h1 : rotBox g⁻¹ a d = a d := dif_neg (Nat.not_le.2 hd)
      rw [h1]
      congr 1
      simp only [boxFrame, if_neg (Nat.not_le.2 hd)]
      split_ifs
      · exact dif_neg (lt_irrefl _)
      · rfl
    · rfl
  · have h1 : ∀ (u : Fin n → Ambient n) (q : Fin (n - c)),
        boxFrame c u ⟨q + c, by omega⟩ = u (q.castLE (Nat.sub_le n c)) := fun u q ↦
      (if_pos (Nat.le_add_left c q)).trans (congrArg u (Fin.ext (Nat.add_sub_cancel _ _)))
    have h2 : ∀ q : Fin (n - c), rotBox g⁻¹ a ⟨q + c, by omega⟩ =
        frameSMul g⁻¹ (fun q' : Fin (n - c) ↦ a ⟨q' + c, by omega⟩) q := fun q ↦
      (dif_pos (Nat.le_add_left c q)).trans
        (congrArg (frameSMul g⁻¹ _) (Fin.ext (Nat.add_sub_cancel _ _)))
    simp only [h1, h2]
    refine Eq.trans (Finset.sum_congr rfl fun q _ ↦ ?_)
      (sum_smul_frameSMul g (fun q' : Fin (n - c) ↦ a ⟨q' + c, by omega⟩)
        fun q' ↦ v (q'.castLE (Nat.sub_le n c)))
    exact congrArg _ (dif_pos q.isLt)

/-- Rotation keeps the components before the rotated directions. -/
theorem rotBox_of_lt (g : Matrix.orthogonalGroup (Fin (n - c)) ℝ) (a : Fin n → ℝ) {d : Fin n}
    (hd : (d : ℕ) < c) : rotBox g a d = a d :=
  dif_neg (Nat.not_le.2 hd)

/-- Rotation of components is linear. -/
theorem rotBox_sum {ι : Type*} [Fintype ι] (g : Matrix.orthogonalGroup (Fin (n - c)) ℝ)
    (a : ι → ℝ) (u : ι → Fin n → ℝ) :
    rotBox g (∑ q, a q • u q) = ∑ q, a q • rotBox g (u q) := by
  funext d
  simp only [rotBox, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with hd
  · simp only [frameSMul, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  · rfl

/-- Rotating the box components of a vector of a link rotates its frame part. -/
theorem rotBox_linkDirection {i : ℕ} (g : Matrix.orthogonalGroup (Fin (n - (i + 1))) ℝ) (b : ℝ)
    (v : EuclideanSpace ℝ (Fin (n - (i + 1)))) :
    rotBox g (linkDirection n i b v) =
      linkDirection n i b (WithLp.toLp 2 (frameSMul g v.ofLp)) := by
  funext d
  by_cases hd : i < (d : ℕ)
  · have h : (fun q : Fin (n - (i + 1)) ↦ linkDirection n i b v ⟨q + (i + 1), by omega⟩) =
        v.ofLp := funext fun q ↦
      (dif_pos (show i < (q : ℕ) + (i + 1) by omega)).trans
        (congrArg v.ofLp (Fin.ext (Nat.add_sub_cancel _ _)))
    rw [rotBox, dif_pos (show i + 1 ≤ (d : ℕ) from hd), h, linkDirection, dif_pos hd]
  · rw [rotBox, dif_neg (show ¬i + 1 ≤ (d : ℕ) from hd), linkDirection, linkDirection,
      dif_neg hd, dif_neg hd]

/-! ### The links of a structured shape -/

variable {k : ℕ} (X : StructuredShape n k)

/-- The walls inside the link at the label `x` over its point `e` in the stratum `j`, with the
vectors `vec` of a representative: to a point and a vector of the link of that stratum, whose
components in the box are combined by `vec`, the offset from `e` and from the combination of what
the identification of the link gives. -/
def fibreWalls (i : Fin k) (x : (X.bundle i.succ).Base) (e : ℕ → ℝ) (j : ℕ)
    (vec : Fin n → Ambient n) : Walls n :=
  fun j' ↦ {w | (∀ d : Fin n, (d : ℕ) + 1 < j → w.1.2.2 d = 0) ∧
    ∃ (i' : Fin (i : ℕ)) (j'' : Fin ((i' : ℕ) + 1)), (i' : ℕ) + 1 = j ∧ (j'' : ℕ) = j' ∧
      (((x, (e, (boxComb j vec w.1.2.2).1)), (w.1.1, w.1.2.1)),
        (e + w.2.1, (boxComb j vec w.1.2.2).1 + w.2.2)) ∈ X.linkWall i i' j''}

/-- The walls inside a link depend on the spatial parts of the vectors alone. -/
theorem fibreWalls_congr {i : Fin k} (x : (X.bundle i.succ).Base) (e : ℕ → ℝ) (j : ℕ)
    {vec vec' : Fin n → Ambient n} (h : ∀ d, (vec' d).1 = (vec d).1) :
    fibreWalls X i x e j vec' = fibreWalls X i x e j vec := by
  have hc : ∀ a, (boxComb j vec' a).1 = (boxComb j vec a).1 := fun a ↦ by
    simp only [boxComb, Prod.fst_sum, Prod.smul_fst]
    refine Finset.sum_congr rfl fun d _ ↦ congrArg (a d • ·) ?_
    simp only [boxFrame]
    split_ifs
    · exact h _
    · exact h _
    · rfl
  funext j'
  ext w
  simp only [fibreWalls, mem_ofPred_eq, hc]

/-- The walls inside a link seen with rotated vectors are the rotated walls. -/
theorem fibreWalls_padSMul {i : Fin k} (x : (X.bundle i.succ).Base) (e : ℕ → ℝ) {j : ℕ}
    (g : Matrix.orthogonalGroup (Fin (n - j)) ℝ) (vec : Fin n → Ambient n) :
    fibreWalls X i x e j (padSMul g vec) = rotWalls g (fibreWalls X i x e j vec) := by
  funext j'
  ext w
  have h : ∀ d : Fin n, (d : ℕ) + 1 < j → rotBox g⁻¹ w.1.2.2 d = w.1.2.2 d := fun d hd ↦
    rotBox_of_lt _ _ (Nat.lt_of_succ_lt hd)
  show _ ↔ ((w.1.1, (w.1.2.1, rotBox g⁻¹ w.1.2.2)), w.2) ∈ fibreWalls X i x e j vec j'
  simp only [fibreWalls, mem_ofPred_eq, boxComb_padSMul]
  exact and_congr_left' ⟨fun hw d hd ↦ (h d hd).trans (hw d hd),
    fun hw d hd ↦ (h d hd).symm.trans (hw d hd)⟩

/-- The stratum `j` of the link at the label of a frame, with representatives: a frame of the
bundle of the stratum and, for it, vectors of the cylinder on the link whose combinations the
link, read through the frame at the label, takes to the combinations of the frame. -/
def fibreLink (i : Fin k) (f : OrthonormalFrameB (n - (i.succ : ℕ)) (X.bundle i.succ).Fiber)
    (j : Fin ((i : ℕ) + 1)) :
    Set ((ℕ → ℝ) × Rep (OrthonormalFrameB (n - (j : ℕ))
      (X.bundle (j.castLE (Nat.succ_le_succ i.isLt.le))).Fiber) n j) :=
  {p | (∀ d : Fin n, n - (j : ℕ) ≤ d → p.2.vec d = 0) ∧
    p.2.walls = fibreWalls X i f.proj p.1 j p.2.vec ∧
    ∀ a : Fin (n - (j : ℕ)) → ℝ, ∃ b v,
      (∑ q, a q • p.2.vec (q.castLE (Nat.sub_le _ _))).2 = linkDirection n i b v ∧
        (((p.1, (∑ q, a q • p.2.vec (q.castLE (Nat.sub_le _ _))).1),
          (b, (⟨f.proj, f.basis.repr.symm v⟩ : (X.bundle i.succ).Total))),
          (⟨p.2.frame.proj, ∑ q, a q • p.2.frame.basis q⟩ :
            (X.bundle (j.castLE (Nat.succ_le_succ i.isLt.le))).Total)) ∈ X.link i j}

/-- Any representative may be taken. -/
theorem smul_mem_fibreLink {i : Fin k}
    (f : OrthonormalFrameB (n - (i.succ : ℕ)) (X.bundle i.succ).Fiber) {j : Fin ((i : ℕ) + 1)}
    (g : Matrix.orthogonalGroup (Fin (n - (j : ℕ))) ℝ) {e : ℕ → ℝ}
    {r : Rep (OrthonormalFrameB (n - (j : ℕ))
      (X.bundle (j.castLE (Nat.succ_le_succ i.isLt.le))).Fiber) n j}
    (h : (e, r) ∈ fibreLink X i f j) : (e, g • r) ∈ fibreLink X i f j := by
  obtain ⟨h0, hw, hr⟩ := h
  refine ⟨fun d hd ↦ (dif_neg (Nat.not_lt.2 hd)).trans (h0 d hd), ?_, fun a ↦ ?_⟩
  · show rotWalls g r.walls = fibreWalls X i f.proj e j (padSMul g r.vec)
    rw [fibreWalls_padSMul, hw]
  · obtain ⟨b, v, h2, h3⟩ := hr (frameSMul g⁻¹ a)
    have hvec : (∑ q, a q • (g • r).vec (q.castLE (Nat.sub_le _ _))) =
        ∑ q, frameSMul g⁻¹ a q • r.vec (q.castLE (Nat.sub_le _ _)) :=
      (Finset.sum_congr rfl fun q _ ↦ congrArg (a q • ·)
        (dif_pos (show ((q.castLE (Nat.sub_le _ _)) : ℕ) < n - (j : ℕ) from q.isLt))).trans
          (sum_smul_frameSMul g a fun q ↦ r.vec (q.castLE (Nat.sub_le _ _)))
    have hbasis : (∑ q, a q • (g • r).frame.basis q) =
        ∑ q, frameSMul g⁻¹ a q • r.frame.basis q :=
      (Finset.sum_congr rfl fun q _ ↦
        congrArg (a q • ·) (rotateBasis_apply g r.frame.basis q)).trans
        (sum_smul_frameSMul g a r.frame.basis)
    refine ⟨b, v, (congrArg Prod.snd hvec).trans h2, ?_⟩
    simp only [hvec, hbasis]
    exact h3

/-- The link read through a rotated frame has rotated components in the box. -/
theorem mem_fibreLink_smul {i : Fin k}
    (f : OrthonormalFrameB (n - (i.succ : ℕ)) (X.bundle i.succ).Fiber) {j : Fin ((i : ℕ) + 1)}
    (g : Matrix.orthogonalGroup (Fin (n - (i.succ : ℕ))) ℝ) {e : ℕ → ℝ}
    {r : Rep (OrthonormalFrameB (n - (j : ℕ))
      (X.bundle (j.castLE (Nat.succ_le_succ i.isLt.le))).Fiber) n j}
    (h : (e, r) ∈ fibreLink X i f j) :
    (e, (⟨r.frame, fun d ↦ ((r.vec d).1, rotBox g (r.vec d).2), r.walls⟩ :
      Rep (OrthonormalFrameB (n - (j : ℕ))
        (X.bundle (j.castLE (Nat.succ_le_succ i.isLt.le))).Fiber) n j)) ∈
      fibreLink X i (g • f) j := by
  obtain ⟨h0, hw, hr⟩ := h
  refine ⟨fun d hd ↦ ?_, hw.trans (fibreWalls_congr X f.proj e j (vec := r.vec)
    (vec' := fun d ↦ ((r.vec d).1, rotBox g (r.vec d).2)) fun d ↦ rfl).symm, fun a ↦ ?_⟩
  · show ((r.vec d).1, rotBox g (r.vec d).2) = 0
    rw [h0 d hd]
    refine Prod.ext rfl (funext fun q ↦ ?_)
    simp [rotBox, frameSMul]
  · obtain ⟨b, v, h2, h3⟩ := hr a
    have hsnd : (∑ q, a q • ((r.vec (q.castLE (Nat.sub_le _ _))).1,
        rotBox g (r.vec (q.castLE (Nat.sub_le _ _))).2)).2 =
        linkDirection n i b (WithLp.toLp 2 (frameSMul g v.ofLp)) := by
      have h2' : (∑ q, a q • (r.vec (q.castLE (Nat.sub_le _ _))).2) =
          linkDirection n i b v := Prod.snd_sum.symm.trans h2
      simp only [Prod.snd_sum, Prod.smul_snd, ← rotBox_sum, h2']
      exact rotBox_linkDirection g b v
    have hfst : (∑ q, a q • ((r.vec (q.castLE (Nat.sub_le _ _))).1,
        rotBox g (r.vec (q.castLE (Nat.sub_le _ _))).2)).1 =
        (∑ q, a q • r.vec (q.castLE (Nat.sub_le _ _))).1 := by
      simp only [Prod.fst_sum, Prod.smul_fst]
    have hv : (g • f).basis.repr.symm (WithLp.toLp 2 (frameSMul g v.ofLp)) =
        f.basis.repr.symm v := by
      rw [← OrthonormalBasis.sum_repr_symm, ← OrthonormalBasis.sum_repr_symm]
      refine (Finset.sum_congr rfl fun q _ ↦
        congrArg (frameSMul g v.ofLp q • ·) (rotateBasis_apply g f.basis q)).trans ?_
      refine (sum_smul_frameSMul g _ f.basis).trans (Finset.sum_congr rfl fun q _ ↦ ?_)
      rw [← frameSMul_mul, inv_mul_cancel, frameSMul_one]
    refine ⟨b, WithLp.toLp 2 (frameSMul g v.ofLp), hsnd, ?_⟩
    simp only [hfst]
    exact hv.symm ▸ h3

/-- **The shape for excision of a structured shape**: its orthonormal frames, and its links read
through them. -/
def ofShape : ConfigShape n k where
  Frame j := OrthonormalFrameB (n - (j : ℕ)) (X.bundle j).Fiber
  topology _ := inferInstance
  action _ := inferInstance
  continuous_smul _ g := continuous_const_smul g
  link i f j := fibreLink X i f j
  smul_mem_link _ f _ g _ _ h := smul_mem_fibreLink X f g h
  mem_link_smul _ f _ g _ _ h := mem_fibreLink_smul X f g h

end CobordismSingularities.Structured.Excision
