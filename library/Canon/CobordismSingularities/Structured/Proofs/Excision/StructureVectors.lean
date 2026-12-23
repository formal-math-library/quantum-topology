import Canon.CobordismSingularities.Structured.Proofs.Excision.OfShape
import Canon.Lemmas.Topology.OrthonormalFrameBases

/-!
# Vectors over a frame in a graph with structure, and walls read through them

At a point of the graph of a structure in a bundle every orthonormal frame at the label has
preimages, one for each vector, and these determine all vectors of the graph over the point.  An
identification of a wall over the point is read through them as offsets.

## Main definitions

* `CobordismSingularities.Structured.Excision.IsVecAt G q α v`: the preimages of a frame.
* `CobordismSingularities.Structured.Excision.readWalls c v o R`: a wall read as offsets.

## Main results

* `CobordismSingularities.Structured.Excision.IsVecAt.mem_iff`: the vectors over the point.
* `CobordismSingularities.Structured.Excision.readWalls_padSMul`: the reading follows rotations.
-/

open Bundle Set HigherBord Canon Canon.Bordism

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {r n j c l : ℕ} {K : Fin n → ℕ} {B : Type} {E : B → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]

/-- A vector of the double in the ambient space of graphs, linearly. -/
def inclVec (n r : ℕ) : ((Fin r → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] Canon.Bordism.Ambient n :=
  (Canon.Bordism.inclLinear n r).toLinearMap

/-- The linear inclusion pads with zeros. -/
theorem inclVec_apply (w : (Fin r → ℝ) × (Fin n → ℝ)) :
    inclVec n r w = (extendZero r w.1, w.2) :=
  inclLinear_eq w

section

/-- At the point `q` the graph has the label of the frame `α` and takes, for `d < n - j`, the
vector `v d` to the vector `d` of the frame; the other vectors are zero. -/
def IsVecAt (G : Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)) (q : TotalInf n l)
    (α : OrthonormalFrameB (n - j) E) (v : Fin n → Canon.Bordism.Ambient n) : Prop :=
  (∃ z ∈ G, z.1.1 = q ∧ z.2.proj = α.proj) ∧
    ∀ d : Fin n, if hd : (d : ℕ) < n - j then
        ((q, v d), ⟨α.proj, α.basis ⟨d, hd⟩⟩) ∈ G
      else v d = 0

variable {G G' : Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)} {q : TotalInf n l}
  {α : OrthonormalFrameB (n - j) E} {v v' : Fin n → Canon.Bordism.Ambient n}

/-- The preimages in a larger graph. -/
theorem IsVecAt.mono (h : IsVecAt G q α v) (hG : G ⊆ G') : IsVecAt G' q α v := by
  obtain ⟨⟨z, hz, hzq⟩, hd⟩ := h
  refine ⟨⟨z, hG hz, hzq⟩, fun d ↦ ?_⟩
  have := hd d
  split_ifs with hd'
  · rw [dif_pos hd'] at this
    exact hG this
  · rwa [dif_neg hd'] at this

/-- The preimages of the vectors of a frame, as a vector for every index. -/
theorem IsVecAt.apply_mem (h : IsVecAt G q α v) (i : Fin (n - j)) :
    ((q, v (i.castLE (Nat.sub_le _ _))), ⟨α.proj, α.basis i⟩) ∈ G := by
  have := h.2 (i.castLE (Nat.sub_le _ _))
  rwa [dif_pos (show ((i.castLE (Nat.sub_le _ _) : Fin n) : ℕ) < n - j from i.2)] at this

variable [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E)]

variable {σ : PBordSimplex r (n - j) n K l}

/-- The vectors over a point of a graph: the images of a linear injection of the fibre. -/
theorem exists_linearMap (hG : IsBundleGraph σ c G)
    {z : GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l} (hz : z ∈ G) :
    ∃ T : E z.2.proj →ₗ[ℝ] Canon.Bordism.Ambient n, Function.Injective T ∧
      ∀ e (b : TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E),
        ((z.1.1, e), b) ∈ G ↔ ∃ w, b = ⟨z.2.proj, w⟩ ∧ e = T w := by
  obtain ⟨F, -, hlin, rfl⟩ := hG
  obtain ⟨⟨zx, ze⟩, zb⟩ := z
  obtain ⟨p, hp⟩ := hz
  obtain ⟨a, f, hf⟩ := hlin p.1.1 p.2.1.1 p.2.2
  obtain rfl : p.1.1.toInf = zx := (congrArg (fun z ↦ z.1.1) hp :)
  obtain rfl :
      (⟨a, f ⟨p.1.2, p.2.1.2⟩⟩ : TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E) = zb :=
    ((hf p rfl).symm.trans (congrArg Prod.snd hp :) :)
  refine ⟨inclVec n r ∘ₗ (verticalSpace σ.M p.1.1).subtype ∘ₗ f.symm.toLinearMap, ?_,
    fun e b ↦ ⟨?_, ?_⟩⟩
  · intro w w' h
    have h' := congrArg (Canon.Bordism.projLinear n r) h
    simp only [inclVec, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      Canon.Bordism.projLinear_inclLinear, LinearEquiv.coe_coe, Submodule.coe_subtype] at h'
    exact f.symm.injective (Subtype.ext h')
  · rintro ⟨p', hp'⟩
    have hx : p'.1.1 = p.1.1 := Total.toInf_injective (congrArg (fun z ↦ z.1.1) hp' :)
    refine ⟨f ⟨p'.1.2, hx ▸ p'.2.1.2⟩, ((congrArg Prod.snd hp').symm.trans (hf p' hx) :), ?_⟩
    refine (congrArg (fun z ↦ z.1.2) hp' :).symm.trans ?_
    simp [inclVec_apply]
  · rintro ⟨w, rfl, rfl⟩
    refine ⟨⟨(p.1.1, (f.symm w).1), ⟨p.2.1.1, (f.symm w).2⟩, p.2.2⟩,
      Prod.ext (Prod.ext rfl (inclVec_apply _).symm) ?_⟩
    exact (hf ⟨(p.1.1, (f.symm w).1), ⟨p.2.1.1, (f.symm w).2⟩, p.2.2⟩ rfl).trans
      (congrArg (TotalSpace.mk a) (f.apply_symm_apply w))

/-- The preimages are the images of the frame under the linear map of the point. -/
theorem IsVecAt.exists_linearMap (hG : IsBundleGraph σ c G) (h : IsVecAt G q α v) :
    ∃ T : E α.proj →ₗ[ℝ] Canon.Bordism.Ambient n, Function.Injective T ∧
      (∀ i : Fin (n - j), v (i.castLE (Nat.sub_le _ _)) = T (α.basis i)) ∧
      ∀ e (b : TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E),
        ((q, e), b) ∈ G ↔ ∃ w, b = ⟨α.proj, w⟩ ∧ e = T w := by
  obtain ⟨z, hz, hzq, hzp⟩ := h.1
  have h' := Excision.exists_linearMap hG hz
  rw [hzp, hzq] at h'
  obtain ⟨T, hT, hiff⟩ := h'
  refine ⟨T, hT, fun i ↦ ?_, hiff⟩
  obtain ⟨w, hw, hwe⟩ := (hiff _ _).1 (h.apply_mem i)
  rw [TotalSpace.mk_inj] at hw
  rw [hw]
  exact hwe

/-- **The vectors over a point with preimages of a frame**: their combinations. -/
theorem IsVecAt.mem_iff (hG : IsBundleGraph σ c G) (h : IsVecAt G q α v)
    (e : Canon.Bordism.Ambient n) (b : TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E) :
    ((q, e), b) ∈ G ↔ ∃ w, b = ⟨α.proj, w⟩ ∧
      e = ∑ i, α.basis.repr w i • v (i.castLE (Nat.sub_le _ _)) := by
  obtain ⟨T, -, hv, hiff⟩ := h.exists_linearMap hG
  rw [hiff]
  refine exists_congr fun w ↦ and_congr_right fun _ ↦ ?_
  have hw : ∑ i, α.basis.repr w i • v (i.castLE (Nat.sub_le _ _)) = T w := by
    simp only [hv, ← map_smul, ← map_sum, α.basis.sum_repr]
  rw [hw]

/-- A frame has one tuple of preimages at a point. -/
theorem IsVecAt.unique (hG : IsBundleGraph σ c G) (h : IsVecAt G q α v) (h' : IsVecAt G q α v') :
    v = v' := by
  obtain ⟨T, -, hv, hiff⟩ := h.exists_linearMap hG
  funext d
  by_cases hd : (d : ℕ) < n - j
  · obtain ⟨w, hw, hwe⟩ := (hiff _ _).1 (h'.apply_mem ⟨d, hd⟩)
    rw [TotalSpace.mk_inj] at hw
    rw [← hw, ← hv] at hwe
    exact hwe.symm
  · have h1 := h.2 d
    have h2 := h'.2 d
    rw [dif_neg hd] at h1 h2
    rw [h1, h2]

/-- A frame at the label of a point has preimages. -/
theorem exists_isVecAt (hG : IsBundleGraph σ c G)
    {z : GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l} (hz : z ∈ G)
    (α : OrthonormalFrameB (n - j) E) (hα : α.proj = z.2.proj) : ∃ v, IsVecAt G z.1.1 α v := by
  obtain ⟨T, -, hiff⟩ := Excision.exists_linearMap hG hz
  obtain ⟨a, b⟩ := α
  obtain rfl : a = z.2.proj := hα
  refine ⟨fun d ↦ if hd : (d : ℕ) < n - j then T (b ⟨d, hd⟩) else 0, ⟨z, hz, rfl, rfl⟩,
    fun d ↦ ?_⟩
  by_cases hd : (d : ℕ) < n - j
  · rw [dif_pos hd]
    exact (hiff _ _).2 ⟨b ⟨d, hd⟩, rfl, dif_pos hd⟩
  · rw [dif_neg hd]
    exact dif_neg hd

/-- The first `n - j` preimages are independent. -/
theorem IsVecAt.linearIndependent (hG : IsBundleGraph σ c G) (h : IsVecAt G q α v) :
    LinearIndependent ℝ fun i : Fin (n - j) ↦ v (i.castLE (Nat.sub_le _ _)) := by
  obtain ⟨T, hT, hv, -⟩ := h.exists_linearMap hG
  simp only [hv]
  exact α.basis.orthonormal.linearIndependent.map' T (LinearMap.ker_eq_bot.2 hT)

/-- The preimages of a rotated frame are the rotated preimages. -/
theorem IsVecAt.smul (hG : IsBundleGraph σ c G) (h : IsVecAt G q α v)
    (g : Matrix.orthogonalGroup (Fin (n - j)) ℝ) : IsVecAt G q (g • α) (padSMul g v) := by
  obtain ⟨T, -, hv, hiff⟩ := h.exists_linearMap hG
  refine ⟨h.1, fun d ↦ ?_⟩
  split_ifs with hd
  · let w : E α.proj := Bundle.rotateBasis g α.basis ⟨d, hd⟩
    show ((q, padSMul g v d),
      (⟨α.proj, w⟩ : TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E)) ∈ G
    refine (hiff _ _).2 ⟨w, rfl, ?_⟩
    simp only [w, Bundle.rotateBasis_apply, padSMul, dif_pos hd, frameSMul]
    refine Eq.symm ((map_sum T _ _).trans (Finset.sum_congr rfl fun i _ ↦ ?_))
    rw [map_smul, hv]
  · rw [padSMul, dif_neg hd]
    simpa [hd] using h.2 d

end

/-! ### Walls read through vectors -/

/-- An identification of a wall over a point with coordinates `o` and preimages `v` of a frame of
codimension `c`, given by its graph on pairs of a vector at the point and a vector of the link,
read as offsets: at a vector of the link and components of the box, the offset from `o` and from
the spatial part of their combination. -/
def readWalls (c : ℕ) (v : Fin n → Canon.Bordism.Ambient n) (o : ℕ → ℝ)
    (R : Set ((Canon.Bordism.Ambient n × PointVector) × PointVector)) :
    Set (((ℕ → ℝ) × Canon.Bordism.Ambient n) × ((ℕ → ℝ) × (ℕ → ℝ))) :=
  {w | (∀ d : Fin n, (d : ℕ) + 1 < c → w.1.2.2 d = 0) ∧
    ((boxComb c v w.1.2.2, (w.1.1, w.1.2.1)),
      (o + w.2.1, (boxComb c v w.1.2.2).1 + w.2.2)) ∈ R}

/-- The walls read through rotated preimages are the rotated walls. -/
theorem readWalls_padSMul (g : Matrix.orthogonalGroup (Fin (n - c)) ℝ)
    (v : Fin n → Canon.Bordism.Ambient n) (o : ℕ → ℝ)
    (R : Set ((Canon.Bordism.Ambient n × PointVector) × PointVector))
    (w : ((ℕ → ℝ) × Canon.Bordism.Ambient n) × ((ℕ → ℝ) × (ℕ → ℝ))) :
    w ∈ readWalls c (padSMul g v) o R ↔
      ((w.1.1, (w.1.2.1, rotBox g⁻¹ w.1.2.2)), w.2) ∈ readWalls c v o R := by
  simp only [readWalls, Set.mem_ofPred_eq, boxComb_padSMul]
  refine and_congr_left fun _ ↦ forall_congr' fun d ↦ imp_congr_right fun hd ↦ ?_
  rw [rotBox, dif_neg (show ¬c ≤ (d : ℕ) by omega)]

end CobordismSingularities.Structured.Excision
