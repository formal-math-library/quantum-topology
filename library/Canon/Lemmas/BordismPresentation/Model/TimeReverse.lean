/-
The time-reversal of a bordism between bordisms.
-/
import Canon.Bordism.TwoClass
import Canon.Lemmas.Bordism.CollarRelabel
import Canon.Lemmas.Manifold.IccCollar
import Canon.Lemmas.Manifold.Orientation.Neg

/-!
# Time-reversal of bordisms between bordisms

A bordism `W` from the bordism `S` to the bordism `T`, with the opposite orientation and read
backwards in the segment, is a bordism from `T` to `S`: the collars of the source and of the
target are exchanged and the two sides are parametrised through the flip `(u, x) ↦ (1 - u, x)` of
the cylinders over the ends.

## Main definitions

* `BordismPresentation.segmentFlip`: the diffeomorphism `u ↦ 1 - u` of `[0, 1]`.
* `BordismPresentation.cylinderFlip M`: the diffeomorphism `(u, x) ↦ (1 - u, x)` of the cylinder
  over `M`.
* `BordismPresentation.timeReverse W`, `BordismPresentation.classTimeReverse a`: the time-reversal
  of a bordism between bordisms and of a class.

## Main results

* `BordismPresentation.equiv_timeReverse_timeReverse`,
  `BordismPresentation.classTimeReverse_classTimeReverse`: time-reversal is an involution.
-/

open scoped Manifold ContDiff
open Set Function BordismB

noncomputable section

namespace BordismPresentation

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- The flip `u ↦ 1 - u` of the segment `[0, 1]`. -/
def segmentFlip : Icc (0 : ℝ) 1 ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Icc (0 : ℝ) 1 where
  toFun u := projIcc (0 : ℝ) 1 zero_le_one (1 - (u : ℝ))
  invFun u := projIcc (0 : ℝ) 1 zero_le_one (1 - (u : ℝ))
  left_inv u := by
    apply Subtype.ext
    simp only
    rw [projIcc_of_mem zero_le_one (x := 1 - (u : ℝ)) ⟨by linarith [u.2.2], by linarith [u.2.1]⟩]
    simp
  right_inv u := by
    apply Subtype.ext
    simp only
    rw [projIcc_of_mem zero_le_one (x := 1 - (u : ℝ)) ⟨by linarith [u.2.2], by linarith [u.2.1]⟩]
    simp
  contMDiff_toFun := Manifold.contMDiff_projIcc_comp_val (contDiff_const.sub contDiff_id)
    fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  contMDiff_invFun := Manifold.contMDiff_projIcc_comp_val (contDiff_const.sub contDiff_id)
    fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- The flip of the segment sends `u` to `1 - u`. -/
@[simp]
theorem coe_segmentFlip (u : Icc (0 : ℝ) 1) : (segmentFlip u : ℝ) = 1 - u := by
  show ((projIcc (0 : ℝ) 1 zero_le_one (1 - (u : ℝ))) : ℝ) = 1 - u
  rw [projIcc_of_mem zero_le_one (x := 1 - (u : ℝ)) ⟨by linarith [u.2.2], by linarith [u.2.1]⟩]

/-- The flip `(u, x) ↦ (1 - u, x)` of the cylinder over `M`. -/
def cylinderFlip (M : ClosedOrientedManifold m) :
    (cylinder M).carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ (cylinder M).carrier :=
  ((cylinderDiffeomorph M).trans (segmentFlip.prodCongr (Diffeomorph.refl (𝓡 m) M.carrier ∞))).trans
    (cylinderDiffeomorph M).symm

/-- The flip of the cylinder carries the collar of the incoming end to that of the outgoing
end. -/
theorem cylinderFlip_inCollar (p : EuclideanHalfSpace 1 × M.carrier) :
    cylinderFlip M ((cylinder M).inCollar p) = (cylinder M).outCollar p := by
  show ((segmentFlip (cylinderInCollar M.carrier p).1, p.2) : Icc (0 : ℝ) 1 × M.carrier) =
    cylinderOutCollar M.carrier p
  refine Prod.ext (Subtype.ext ?_) rfl
  rw [coe_segmentFlip, cylinderInCollar_fst, cylinderOutCollar_fst]

/-- The flip of the cylinder carries the collar of the outgoing end to that of the incoming
end. -/
theorem cylinderFlip_outCollar (p : EuclideanHalfSpace 1 × M.carrier) :
    cylinderFlip M ((cylinder M).outCollar p) = (cylinder M).inCollar p := by
  show ((segmentFlip (cylinderOutCollar M.carrier p).1, p.2) : Icc (0 : ℝ) 1 × M.carrier) =
    cylinderInCollar M.carrier p
  refine Prod.ext (Subtype.ext ?_) rfl
  rw [coe_segmentFlip, cylinderInCollar_fst, cylinderOutCollar_fst]
  ring

/-- The flip of the cylinder is an involution. -/
theorem cylinderFlip_cylinderFlip (q : (cylinder M).carrier) :
    cylinderFlip M (cylinderFlip M q) = q := by
  show ((segmentFlip (segmentFlip (cylinderDiffeomorph M q).1), (cylinderDiffeomorph M q).2) :
    Icc (0 : ℝ) 1 × M.carrier) = cylinderDiffeomorph M q
  exact Prod.ext (Subtype.ext (by simp)) rfl

variable {S T : BordismB M N}

/-- The **time-reversal** of a bordism `W` from `S` to `T`: the same manifold with the opposite
orientation, a bordism from `T` to `S`. -/
def timeReverse (W : TwoBordism S T) : TwoBordism T S where
  carrier := W.carrier
  orientation := -W.orientation
  sourceCollar := W.targetCollar
  targetCollar := W.sourceCollar
  inCollar := W.inCollar ∘ Prod.map id (cylinderFlip M)
  outCollar := W.outCollar ∘ Prod.map id (cylinderFlip N)
  isLocalDiffeomorph_sourceCollar := W.isLocalDiffeomorph_targetCollar
  injective_sourceCollar := W.injective_targetCollar
  preserves_sourceCollar := W.reverses_targetCollar
  isLocalDiffeomorph_targetCollar := W.isLocalDiffeomorph_sourceCollar
  injective_targetCollar := W.injective_sourceCollar
  reverses_targetCollar := Manifold.Orientation.reverses_neg_iff.2 W.preserves_sourceCollar
  isLocalDiffeomorph_inCollar :=
    isLocalDiffeomorph_collar_comp (cylinderFlip M) W.isLocalDiffeomorph_inCollar
  injective_inCollar := injective_collar_comp (cylinderFlip M).toEquiv W.injective_inCollar
  isLocalDiffeomorph_outCollar :=
    isLocalDiffeomorph_collar_comp (cylinderFlip N) W.isLocalDiffeomorph_outCollar
  injective_outCollar := injective_collar_comp (cylinderFlip N).toEquiv W.injective_outCollar
  disjoint_range_sourceCollar_targetCollar := W.disjoint_range_sourceCollar_targetCollar.symm
  disjoint_range_inCollar_outCollar :=
    (range_collar_comp (c := W.inCollar) (cylinderFlip M).toEquiv).symm ▸
      (range_collar_comp (c := W.outCollar) (cylinderFlip N).toEquiv).symm ▸
        W.disjoint_range_inCollar_outCollar
  exists_sourceCollar_inCollar := by
    obtain ⟨ε, hε, h⟩ := W.exists_targetCollar_inCollar
    refine ⟨ε, hε, fun s t x hs ht => (h s t x hs ht).trans ?_⟩
    exact congrArg (fun q => W.inCollar (t, q)) (cylinderFlip_inCollar (s, x)).symm
  exists_sourceCollar_outCollar := by
    obtain ⟨ε, hε, h⟩ := W.exists_targetCollar_outCollar
    refine ⟨ε, hε, fun s t y hs ht => (h s t y hs ht).trans ?_⟩
    exact congrArg (fun q => W.outCollar (t, q)) (cylinderFlip_inCollar (s, y)).symm
  exists_targetCollar_inCollar := by
    obtain ⟨ε, hε, h⟩ := W.exists_sourceCollar_inCollar
    refine ⟨ε, hε, fun s t x hs ht => (h s t x hs ht).trans ?_⟩
    exact congrArg (fun q => W.inCollar (t, q)) (cylinderFlip_outCollar (s, x)).symm
  exists_targetCollar_outCollar := by
    obtain ⟨ε, hε, h⟩ := W.exists_sourceCollar_outCollar
    refine ⟨ε, hε, fun s t y hs ht => (h s t y hs ht).trans ?_⟩
    exact congrArg (fun q => W.outCollar (t, q)) (cylinderFlip_outCollar (s, y)).symm
  boundary_eq := by
    rw [W.boundary_eq, Set.union_comm (W.sourceCollar '' _) (W.targetCollar '' _)]
    exact congrArg₂ _ rfl (congrArg₂ _
      (image_collar_comp (c := W.inCollar) (cylinderFlip M).toEquiv).symm
      (image_collar_comp (c := W.outCollar) (cylinderFlip N).toEquiv).symm)

/-- Equivalent bordisms have equivalent time-reversals, by the same diffeomorphism. -/
theorem timeReverse_equiv {W W' : TwoBordism S T} (h : W.Equiv W') :
    (timeReverse W).Equiv (timeReverse W') := by
  obtain ⟨ψ, hψ, ε, hε, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨ψ, Manifold.Orientation.preserves_neg_neg_iff.2 hψ, ε, hε, h₂, h₁,
    fun p hp => h₃ (p.1, cylinderFlip M p.2) hp, fun p hp => h₄ (p.1, cylinderFlip N p.2) hp⟩

/-- Reversing twice gives the bordism back. -/
theorem equiv_timeReverse_timeReverse (W : TwoBordism S T) :
    (timeReverse (timeReverse W)).Equiv W := by
  refine ⟨Diffeomorph.refl _ W.carrier ∞, ?_, 1, one_pos, fun _ _ => rfl, fun _ _ => rfl,
    fun p _ => congrArg (fun q => W.inCollar (p.1, q)) (cylinderFlip_cylinderFlip p.2),
    fun p _ => congrArg (fun q => W.outCollar (p.1, q)) (cylinderFlip_cylinderFlip p.2)⟩
  show (-(-W.orientation)).Preserves W.orientation id
  rw [Manifold.Orientation.neg_neg]
  exact fun x => W.orientation.preservesAt_id x

/-- The time-reversal of a class of bordisms between bordisms. -/
def classTimeReverse (a : TwoBordism.Class S T) : TwoBordism.Class T S :=
  Quotient.map (sa := TwoBordism.setoid S T) (sb := TwoBordism.setoid T S) timeReverse
    (fun _ _ h => timeReverse_equiv h) a

/-- The time-reversal of the class of a bordism is the class of its time-reversal. -/
@[simp]
theorem classTimeReverse_mk (W : TwoBordism S T) :
    classTimeReverse (TwoBordism.Class.mk W) = TwoBordism.Class.mk (timeReverse W) :=
  rfl

/-- Time-reversal of classes is an involution. -/
@[simp]
theorem classTimeReverse_classTimeReverse (a : TwoBordism.Class S T) :
    classTimeReverse (classTimeReverse a) = a := by
  obtain ⟨W, rfl⟩ := a.exists_rep
  exact TwoBordism.Class.mk_eq_mk_iff.2 (equiv_timeReverse_timeReverse W)

end BordismPresentation
