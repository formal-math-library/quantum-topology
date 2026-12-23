/-
Classes of bordisms of closed surfaces as classes of bordisms between bordisms.
-/
import Canon.Lemmas.Bordism.SignatureBall
import Canon.Lemmas.Bordism.TwoClosed
import Canon.Lemmas.BordismPresentation.Generation.Translation.Surface

/-!
# The translation of bordisms of closed surfaces

Let `S` and `T` be bordisms between one-manifolds without points.  A bordism from the closed
surface of `S` to that of `T`, charted over the product of the half line and the half plane, is a
bordism between the bordisms `S` and `T`: the points, the orientation and the collars are the
same.  Equivalent bordisms have equivalent translations, and conversely.

## Main definitions

* `BordismPresentation.Generation.toTwo`: the translation of a bordism.
* `BordismPresentation.Generation.toClass`: the translation of a class.

## Main results

* `BordismPresentation.Generation.toTwo_equiv_iff`,
  `BordismPresentation.Generation.toClass_injective`.
-/

open scoped Manifold ContDiff
open Set Function Manifold BordismB

noncomputable section

namespace BordismPresentation

namespace Generation

variable {L L' : ClosedOrientedManifold 2}

/-- The points of a 3-dimensional bordism, charted over the product of the half line and the half
plane. -/
abbrev TwoCarrier (W : BordismB L L') : Type :=
  ModelChange SignatureBall.modelMap W.carrier fun _ => SignatureBall.mem_source _

/-- The re-charted bordism is a smooth manifold. -/
instance (W : BordismB L L') : IsManifold ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ (TwoCarrier W) :=
  ModelChange.isManifold _ _ (SignatureBall.contMDiffOn_modelMap ∞)
    (SignatureBall.contMDiffOn_modelMap_symm ∞) _ _

/-- The identity of the points, onto the re-charted bordism. -/
def twoCarrierEquiv (W : BordismB L L') :
    W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ TwoCarrier W :=
  ModelChange.diffeomorph _ _ (SignatureBall.contMDiffOn_modelMap ∞)
    (SignatureBall.contMDiffOn_modelMap_symm ∞) _ _

/-- The orientation of the re-charted bordism. -/
def twoOrientation (W : BordismB L L') :
    Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) (TwoCarrier W) :=
  ModelChange.orientation (SignatureBall.contMDiffOn_modelMap 1)
    (SignatureBall.contMDiffOn_modelMap_symm 1) W.orientation

/-- The identity of the points preserves orientation. -/
theorem preserves_twoCarrierEquiv (W : BordismB L L') :
    W.orientation.Preserves (twoOrientation W) (twoCarrierEquiv W) :=
  ModelChange.preserves_equiv _ _ _

/-- The inverse of the identity of the points preserves orientation. -/
theorem preserves_twoCarrierEquiv_symm (W : BordismB L L') :
    (twoOrientation W).Preserves W.orientation (twoCarrierEquiv W).symm :=
  (ModelChange.preserves_equiv_symm (SignatureBall.contMDiffOn_modelMap 1)
    (SignatureBall.contMDiffOn_modelMap_symm 1) W.orientation
    (h := fun _ => SignatureBall.mem_source _) :)

variable {M N : ClosedOrientedManifold 1} [IsEmpty M.carrier] [IsEmpty N.carrier]

/-- A collar of the surface of `S` in a bordism, as a collar of `S` in the re-charted bordism. -/
def twoCollar (W : BordismB L L') (S : BordismB M N)
    (c : EuclideanHalfSpace 1 × (toSurface S).carrier → W.carrier) :
    EuclideanHalfSpace 1 × S.carrier → TwoCarrier W :=
  twoCarrierEquiv W ∘ c ∘ collarEquiv S

variable {W : BordismB L L'} {S : BordismB M N}
  {c : EuclideanHalfSpace 1 × (toSurface S).carrier → W.carrier}

/-- The collar in the re-charted bordism is a local diffeomorphism. -/
theorem isLocalDiffeomorph_twoCollar
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c) :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞
      (twoCollar W S c) :=
  (Diffeomorph.isLocalDiffeomorph_diffeomorph_comp_iff (twoCarrierEquiv W)).2
    ((Diffeomorph.isLocalDiffeomorph_comp_diffeomorph_iff (collarEquiv S)).2 hc)

/-- The collar in the re-charted bordism is injective. -/
theorem injective_twoCollar (hc : Injective c) : Injective (twoCollar W S c) :=
  (twoCarrierEquiv W).injective.comp (hc.comp (collarEquiv S).injective)

/-- A collar which preserves orientation does so after re-charting. -/
theorem preserves_twoCollar (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c)
    (ho : (BordismB.halfLine.prod (toSurface S).orientation).Preserves W.orientation c) :
    (BordismB.halfLine.prod S.orientation).Preserves (twoOrientation W) (twoCollar W S c) :=
  fun p => Manifold.Orientation.PreservesAt.comp (g := twoCarrierEquiv W) (f := c ∘ collarEquiv S)
    (preserves_twoCarrierEquiv W _)
    (Manifold.Orientation.PreservesAt.comp (g := c) (f := collarEquiv S) (ho _)
      (preserves_collarEquiv S p) ((hc _).mdifferentiableAt (by simp))
      ((collarEquiv S).mdifferentiable (by simp) _))
    ((twoCarrierEquiv W).mdifferentiable (by simp) _)
    ((hc _).mdifferentiableAt (by simp) |>.comp p ((collarEquiv S).mdifferentiable (by simp) p))

/-- A collar which reverses orientation does so after re-charting. -/
theorem reverses_twoCollar (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c)
    (ho : (BordismB.halfLine.prod (toSurface S).orientation).Reverses W.orientation c) :
    (BordismB.halfLine.prod S.orientation).Reverses (twoOrientation W) (twoCollar W S c) :=
  fun p => Manifold.Orientation.PreservesAt.comp (g := twoCarrierEquiv W) (f := c ∘ collarEquiv S)
    (preserves_twoCarrierEquiv W _).neg
    (Manifold.Orientation.PreservesAt.comp (g := c) (f := collarEquiv S) (ho _)
      (preserves_collarEquiv S p) ((hc _).mdifferentiableAt (by simp))
      ((collarEquiv S).mdifferentiable (by simp) _))
    ((twoCarrierEquiv W).mdifferentiable (by simp) _)
    ((hc _).mdifferentiableAt (by simp) |>.comp p ((collarEquiv S).mdifferentiable (by simp) p))

/-- The boundary points on a collar correspond. -/
theorem image_twoCollar :
    twoCollar W S c '' {p | p.1.1 0 = 0} = twoCarrierEquiv W '' (c '' {p | p.1.1 0 = 0}) := by
  rw [image_image]
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨collarEquiv S p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨(collarEquiv S).symm p, hp, ?_⟩
    show twoCarrierEquiv W (c (collarEquiv S ((collarEquiv S).symm p))) = _
    rw [(collarEquiv S).apply_symm_apply]

variable {T : BordismB M N}

/-- The translation of a bordism between the surfaces of `S` and `T`: a bordism between `S` and
`T` with the same points. -/
def toTwo (W : BordismB (toSurface S) (toSurface T)) : TwoBordism S T :=
  haveI := isEmpty_cylinder_carrier M
  haveI := isEmpty_cylinder_carrier N
  { carrier := TwoCarrier W
    orientation := twoOrientation W
    sourceCollar := twoCollar W S W.inCollar
    targetCollar := twoCollar W T W.outCollar
    inCollar := fun p => isEmptyElim p.2
    outCollar := fun p => isEmptyElim p.2
    isLocalDiffeomorph_sourceCollar := isLocalDiffeomorph_twoCollar W.isLocalDiffeomorph_inCollar
    injective_sourceCollar := injective_twoCollar W.injective_inCollar
    preserves_sourceCollar :=
      preserves_twoCollar W.isLocalDiffeomorph_inCollar W.preserves_inCollar
    isLocalDiffeomorph_targetCollar := isLocalDiffeomorph_twoCollar W.isLocalDiffeomorph_outCollar
    injective_targetCollar := injective_twoCollar W.injective_outCollar
    reverses_targetCollar :=
      reverses_twoCollar W.isLocalDiffeomorph_outCollar W.reverses_outCollar
    isLocalDiffeomorph_inCollar := fun p => isEmptyElim p.2
    injective_inCollar := fun p => isEmptyElim p.2
    isLocalDiffeomorph_outCollar := fun p => isEmptyElim p.2
    injective_outCollar := fun p => isEmptyElim p.2
    disjoint_range_sourceCollar_targetCollar := by
      rw [Set.disjoint_left]
      rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
      exact W.inCollar_ne_outCollar _ _ ((twoCarrierEquiv W).injective hq).symm
    disjoint_range_inCollar_outCollar := Set.disjoint_left.2 fun _ ⟨p, _⟩ => isEmptyElim p.2
    exists_sourceCollar_inCollar := ⟨1, one_pos, fun _ _ x => isEmptyElim x⟩
    exists_sourceCollar_outCollar := ⟨1, one_pos, fun _ _ x => isEmptyElim x⟩
    exists_targetCollar_inCollar := ⟨1, one_pos, fun _ _ x => isEmptyElim x⟩
    exists_targetCollar_outCollar := ⟨1, one_pos, fun _ _ x => isEmptyElim x⟩
    boundary_eq := by
      rw [ModelChange.boundary_eq (SignatureBall.contMDiffOn_modelMap ∞)
        (SignatureBall.contMDiffOn_modelMap_symm ∞) (by simp) W.carrier
        fun _ => SignatureBall.mem_source _, W.boundary_eq, image_twoCollar, image_twoCollar,
        ← image_union]
      have he : ∀ (K : ClosedOrientedManifold 1) [IsEmpty (BordismB.cylinder K).carrier]
          (f : EuclideanHalfSpace 1 × (BordismB.cylinder K).carrier → TwoCarrier W),
          f '' {p | p.1.1 0 = 0} = ∅ := fun K _ f =>
        image_eq_empty.2 (eq_empty_of_forall_notMem fun p => isEmptyElim p.2)
      rw [he M, he N, union_empty, union_empty]
      rfl }

/-- **Equivalences are the same before and after translation.** -/
theorem toTwo_equiv_iff {W W' : BordismB (toSurface S) (toSurface T)} :
    (toTwo W).Equiv (toTwo W') ↔ W.Equiv W' := by
  have := isEmpty_cylinder_carrier M
  have := isEmpty_cylinder_carrier N
  constructor
  · rintro ⟨ψ', hψ', ε, hε, hs', ht', -, -⟩
    let ψ : TwoCarrier W ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ TwoCarrier W' :=
      ψ'
    have hψ : (twoOrientation W).Preserves (twoOrientation W') ψ := hψ'
    have hs := hs'
    have ht := ht'
    refine ⟨((twoCarrierEquiv W).trans ψ).trans (twoCarrierEquiv W').symm, fun x => ?_,
      ⟨ε, hε, fun p hp => ?_⟩, ε, hε, fun p hp => ?_⟩
    · exact Manifold.Orientation.PreservesAt.comp (g := (twoCarrierEquiv W').symm)
        (f := (twoCarrierEquiv W).trans ψ) (preserves_twoCarrierEquiv_symm W' _)
        (Manifold.Orientation.PreservesAt.comp (g := ψ) (f := twoCarrierEquiv W) (hψ _)
          (preserves_twoCarrierEquiv W x) (ψ.mdifferentiable (by simp) _)
          ((twoCarrierEquiv W).mdifferentiable (by simp) _))
        ((twoCarrierEquiv W').symm.mdifferentiable (by simp) _)
        (((twoCarrierEquiv W).trans ψ).mdifferentiable (by simp) _)
    · have h := hs ((collarEquiv S).symm p) hp
      change ψ (twoCarrierEquiv W (W.inCollar (collarEquiv S ((collarEquiv S).symm p)))) =
        twoCarrierEquiv W' (W'.inCollar (collarEquiv S ((collarEquiv S).symm p))) at h
      rw [(collarEquiv S).apply_symm_apply] at h
      exact (congrArg (twoCarrierEquiv W').symm h).trans
        ((twoCarrierEquiv W').symm_apply_apply _)
    · have h := ht ((collarEquiv T).symm p) hp
      change ψ (twoCarrierEquiv W (W.outCollar (collarEquiv T ((collarEquiv T).symm p)))) =
        twoCarrierEquiv W' (W'.outCollar (collarEquiv T ((collarEquiv T).symm p))) at h
      rw [(collarEquiv T).apply_symm_apply] at h
      exact (congrArg (twoCarrierEquiv W').symm h).trans
        ((twoCarrierEquiv W').symm_apply_apply _)
  · rintro ⟨φ, hφ, ⟨ε₁, hε₁, hs⟩, ε₂, hε₂, ht⟩
    refine ⟨((twoCarrierEquiv W).symm.trans φ).trans (twoCarrierEquiv W'), fun x => ?_,
      min ε₁ ε₂, lt_min hε₁ hε₂,
      fun p hp => ?_, fun p hp => ?_, fun p => isEmptyElim p.2, fun p => isEmptyElim p.2⟩
    · let x' : TwoCarrier W := x
      have h : (twoOrientation W).PreservesAt (twoOrientation W')
          (twoCarrierEquiv W' ∘ (twoCarrierEquiv W).symm.trans φ) x' :=
        Manifold.Orientation.PreservesAt.comp (g := twoCarrierEquiv W')
          (f := (twoCarrierEquiv W).symm.trans φ) (preserves_twoCarrierEquiv W' _)
          (Manifold.Orientation.PreservesAt.comp (g := φ) (f := (twoCarrierEquiv W).symm) (hφ _)
            (preserves_twoCarrierEquiv_symm W x') (φ.mdifferentiable (by simp) _)
            ((twoCarrierEquiv W).symm.mdifferentiable (by simp) _))
          ((twoCarrierEquiv W').mdifferentiable (by simp) _)
          (((twoCarrierEquiv W).symm.trans φ).mdifferentiable (by simp) _)
      exact h
    · exact congrArg (twoCarrierEquiv W') ((congrArg φ
        ((twoCarrierEquiv W).symm_apply_apply _)).trans 
        (hs (collarEquiv S p) (lt_of_lt_of_le hp (min_le_left _ _))))
    · exact congrArg (twoCarrierEquiv W') ((congrArg φ
        ((twoCarrierEquiv W).symm_apply_apply _)).trans 
        (ht (collarEquiv T p) (lt_of_lt_of_le hp (min_le_right _ _))))

/-- **The translation of classes**, from bordisms of the closed surfaces of `S` and `T` to
bordisms between `S` and `T`. -/
def toClass (x : BordismB.Hom (toSurface S) (toSurface T)) : TwoBordism.Class S T :=
  Quotient.liftOn x (fun W => TwoBordism.Class.mk (toTwo W)) fun _ _ h =>
    TwoBordism.Class.mk_eq_mk_iff.2 (toTwo_equiv_iff.2 h)

/-- The translation of the class of a bordism is the class of its translation. -/
theorem toClass_mk (W : BordismB (toSurface S) (toSurface T)) :
    toClass (BordismB.Hom.mk W) = TwoBordism.Class.mk (toTwo W) :=
  rfl

/-- The translation of classes is injective. -/
theorem toClass_injective :
    Injective (toClass : BordismB.Hom (toSurface S) (toSurface T) → TwoBordism.Class S T) := by
  intro x y h
  obtain ⟨W, rfl⟩ := x.exists_rep
  obtain ⟨W', rfl⟩ := y.exists_rep
  exact Quotient.sound (toTwo_equiv_iff.1 (TwoBordism.Class.mk_eq_mk_iff.1 h))

end Generation

end BordismPresentation
