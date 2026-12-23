import Canon.CobordismSingularities.Structured.Proofs.Collar.ConfigRotation
import Canon.CobordismSingularities.Structured.Proofs.Collar.ShapeRotation
import Canon.CobordismSingularities.Proofs.Excision.EncodeConfig

/-!
# Encoding commutes with the rotations

Let a shape of length `k + 1` keep its products with cones when all framings are rotated by
`diag(g, 1)`.  The bordisms of the shape then carry the action of `O(n - (k + 1))` on every value
of their diagram, and encoding into configurations is equivariant: the frame of a rotated graph is
the rotated frame.

## Main definitions

* `CobordismSingularities.Collar.shapeModObj hM i`: the action on the diagram of bordisms.

## Main results

* `CobordismSingularities.Collar.isFrameAt_rotate`: the frames of a rotated graph.
* `CobordismSingularities.Collar.encodeFields_rotateShapeTuple`: encoded rotated bordisms.
* `CobordismSingularities.Collar.encodeConfigIsModHom`: the encoding is equivariant.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Bundle Canon Canon.Bordism HigherCat
  HigherBord
open CobordismLow CobordismLow.Opens
open CobordismSingularities.Excision

noncomputable section

namespace CobordismSingularities.Collar

variable {n k d j l c r m : ℕ} {L : Type} {K : Fin n → ℕ} {a : SimplexCategory}

/-- The frame of a rotated graph is the rotated frame. -/
theorem isFrameAt_rotate {σ : PBordSimplex r (n - j) n K l} {G : Set (StratumGraph n j L l)}
    (hG : IsFramedGraph σ c G) {q : TotalInf n l}
    {v : WithDiscreteTopology L × (Fin n → Canon.Bordism.Ambient n)} (h : IsFrameAt G q v)
    (hd : d ≤ n - j) (γ : ExtSimplex l → Matrix.orthogonalGroup (Fin d) ℝ) :
    IsFrameAt (rotateStratumGraph (fun s ↦ blockMatrix hd (γ s)) '' G) q
      (v.1, frameSMul (blockMatrix (hd.trans (Nat.sub_le n j)) (γ q.2.2)) v.2) := by
  refine ⟨?_, fun p ↦ ?_⟩
  · obtain ⟨z, hz, hzq, hza⟩ := h.1
    exact ⟨_, ⟨z, hz, rfl⟩, hzq, hza⟩
  split_ifs with hp
  · let B := blockMatrix hd (γ q.2.2)
    let e : Canon.Bordism.Ambient n :=
      frameSMul (blockMatrix (hd.trans (Nat.sub_le n j)) (γ q.2.2)) v.2 p
    have he : e = ∑ i : Fin (n - j),
        (B : Matrix (Fin (n - j)) (Fin (n - j)) ℝ) ⟨p, hp⟩ i •
          v.2 (i.castLE (Nat.sub_le _ _)) :=
      (frameSMul_blockMatrix _ _ v.2 p).trans
        (frameSMul_blockMatrix hd (γ q.2.2)
          (fun i : Fin (n - j) ↦ v.2 (i.castLE (Nat.sub_le _ _))) ⟨p, hp⟩).symm
    refine ⟨((q, e), ⟨v.1, orthogonalLinearEquiv B⁻¹
      (EuclideanSpace.single (⟨p, hp⟩ : Fin (n - j)) (1 : ℝ))⟩), (h.mem_iff hG _ _).2 ⟨rfl, ?_⟩, ?_⟩
    · have hw : ∀ i : Fin (n - j),
          orthogonalLinearEquiv B⁻¹ (EuclideanSpace.single (⟨p, hp⟩ : Fin (n - j)) (1 : ℝ)) i =
            (B : Matrix (Fin (n - j)) (Fin (n - j)) ℝ) ⟨p, hp⟩ i := fun i ↦ by
        simp [orthogonalLinearEquiv_apply, Matrix.mulVec_single]
      simp only [hw]
      rw [he]
      exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
    · refine Prod.ext rfl (TotalSpace.ext rfl (heq_of_eq ?_))
      show orthogonalLinearEquiv B (orthogonalLinearEquiv B⁻¹ _) = _
      rw [← orthogonalLinearEquiv_mul, mul_inv_cancel, orthogonalLinearEquiv_one]
  · have h0 := h.2 p
    rw [dif_neg hp] at h0
    exact ((frameSMul_blockMatrix _ _ v.2 p).trans
      (dif_neg fun hlt ↦ hp (lt_of_lt_of_le hlt hd))).trans h0

section Mod

variable {X : SingularityShape n k}
  {M : ∀ j : Fin (k + 1),
    Matrix.orthogonalGroup (Fin d) ℝ →ₜ* Matrix.orthogonalGroup (Fin (n - (j : ℕ))) ℝ}
  (hM : IsRotationStableGraphs X M)

/-- The action of the simplicial group of `O(d)` on the diagram of bordisms of the shape. -/
abbrev shapeModObj (i : Local.Index n) :
    ModObj (extComplex (Matrix.orthogonalGroup (Fin d) ℝ))
      ((Functor.uncurry.obj X.bord).obj i) :=
  (((shapeMod X hM).obj i.1).obj i.2).mod

end Mod

variable {X : SingularityShape n (k + 1)} {h : ∀ j : Fin (k + 1 + 1), n - (k + 1) ≤ n - (j : ℕ)}
  (hM : IsRotationStableGraphs X (strataBlock h)) (hk : k + 1 ≤ n)

/-- **Encoding a rotated bordism** rotates the values. -/
theorem encodeFields_rotateShapeTuple
    (γ : C(ExtSimplex a.len, Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ))
    (p : X.Tuple m K a.len) :
    encodeFields hk (rotateShapeTuple hM γ p) =
      rotateConfig (stdRestrict γ) (encodeFields hk p) := by
  have htuple : encodeTuple hk (rotateShapeTuple hM γ p) = encodeTuple hk p := by
    refine Subtype.ext (Prod.ext rfl (funext fun β ↦ Set.ext fun x ↦ ?_))
    show x ∈ encSet (fun j ↦ rotateStratumGraph _ '' p.1.2 j β) ↔ x ∈ encSet fun j ↦ p.1.2 j β
    simp only [mem_encSet, exists_mem_image]
    rfl
  refine StructuredFamily.eq_of_value_eq (bordismFamily_toOfDim_injective ?_) fun q hq hq' ↦ ?_
  · exact (encodeFields_family hk _).trans
      ((congrArg _ htuple).trans (encodeFields_family hk p).symm)
  · refine encodeValue_eq hk _ _ ?_
    let q' : (encodeTuple hk p).toFamily.total :=
      ⟨(q.1, stdToExt q.2), FramedParamFamily.mem_total_of_mem_pull (g := stdIncl a.len) hq'⟩
    obtain ⟨j, b, hv, hst, hfr⟩ := isEncodedValue_encodeValue hk p q'
    obtain ⟨rτ, τ, -, -, hG⟩ := exists_double (p.2.1 j)
    refine ⟨j, b, hv, hst, ?_⟩
    have := isFrameAt_rotate hG hfr (h j) γ
    rw [Set.image_iUnion] at this
    exact this

/-- **Encoding into configurations commutes with the rotations.** -/
theorem encodeConfigIsModHom (hX : IsRotationStable X) (hlink : ∀ i x, X.IsLink i x)
    (i : Local.Index n) :
    @IsModHom _ _ _ _ _ _ _ _ _ _ (shapeModObj hM i) (configModObj hX i)
      ((encodeConfig X hk hlink).app i) := by
  let _ := shapeModObj hM i
  let _ := configModObj hX i
  exact ⟨by
    ext L z
    exact Subtype.ext (encodeFields_rotateShapeTuple hM hk z.1 z.2)⟩

end CobordismSingularities.Collar
