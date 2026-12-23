/-
Unoriented bordisms as Moore bordisms for a sign type with one value.
-/
import Canon.Bordism.Unoriented.CollarDiffeo
import Canon.Bridge.Proofs.Bord2.Geometry.EmbedBordism
import Canon.Bridge.Proofs.Bord2.Geometry.EmbedSquareSurface
import Canon.Bridge.Proofs.Bord2.Geometry.Equivalence

/-!
# Bordisms without orientations in the Moore model

For a sign type with one value the Moore model has no more data than the underlying manifolds:
every closed zero-manifold is a set of points of `ℓ²`, every collared bordism between such sets
is the slab of a Moore bordism, and every bordism with corners between slabs is the square of a
2-bordism.  These are the essential surjectivity and fullness of the comparison with bordisms
without orientations.

## Main results

* `Bridge.Bord2.exists_points_of_unique`: objects.
* `Bridge.Bord2.nonempty_collarDiffeo_slab`: 1-morphisms.
* `Bridge.Bord2.squareClass_surjective`: 2-morphisms.
-/

open Set Filter Topology Module Function
open scoped Manifold ContDiff

noncomputable section

namespace Bridge.Bord2

open Canon

variable {ε : Type} [InvolutiveNeg ε] [Unique ε] {P Q : BordismPoints ε}
  {M N : Unoriented.BordismB.ClosedManifold 0}

variable (ε) in
/-- Every closed zero-manifold is a set of points of `ℓ²`. -/
theorem exists_points_of_unique (M : Unoriented.BordismB.ClosedManifold 0) :
    ∃ X : BordismPoints ε, Nonempty (M.carrier ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ X.toSubmanifold.Space) := by
  obtain ⟨F, hF, hemb⟩ := exists_embedding_bordismAmbient M.carrier
  obtain ⟨P, hP, e, -⟩ := SignedSubmanifold.exists_of_isEmbedding_of_unique (ε := ε)
    finrank_euclideanSpace_fin hF hemb (fun x => Function.injective_of_subsingleton _)
    (fun x => BoundarylessManifold.isInteriorPoint)
  exact ⟨⟨P, hP ▸ isCompact_range hF.continuous⟩, ⟨e⟩⟩

/-- Every collared bordism between point sets is the slab of a Moore bordism. -/
theorem exists_moore_of_unique (W : Unoriented.BordismB M N)
    (eM : M.carrier ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ P.toSubmanifold.Space)
    (eN : N.carrier ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ Q.toSubmanifold.Space) :
    ∃ (Mo : MooreBordism P Q) (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Slab Mo),
      (∃ η > 0, ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < η →
        ψ (W.inCollar p) = slabInCollar Mo (p.1, eM p.2)) ∧
      ∃ η > 0, ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < η →
        ψ (W.outCollar p) = slabOutCollar Mo (p.1, eN p.2) := by
  obtain ⟨F, h, δ, b, hs⟩ := exists_slab_map W
    (P.toSubmanifold.contMDiff_incl.comp eM.contMDiff)
    (P.toSubmanifold.incl_injective.comp eM.injective)
    (Q.toSubmanifold.contMDiff_incl.comp eN.contMDiff)
    (Q.toSubmanifold.incl_injective.comp eN.injective)
  let Wi : TopologicalSpace.Opens W.carrier :=
    ⟨(𝓡∂ 1).interior W.carrier, ModelWithCorners.isOpen_interior (n := ∞) (by simp)⟩
  obtain ⟨Pm, hPm, -⟩ := SignedSubmanifold.exists_of_isEmbedding_of_unique (ε := ε)
    finrank_euclideanSpace_fin (hs.contMDiff.comp (contMDiff_subtype_val (U := Wi)))
    (hs.isClosedEmbedding.isEmbedding.comp IsEmbedding.subtypeVal)
    (fun x => by
      show Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ × BordismAmbient) (F ∘ Subtype.val) x)
      rw [mfderiv_comp x (hs.contMDiff.mdifferentiableAt (by simp))
        (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)),
        Manifold.mfderiv_opens_subtype_val]
      exact hs.injective_mfderiv _)
    (fun x => ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 x.2)
  have hPm' : ∀ q : ℝ × BordismAmbient, q.1 ∈ Ioo 0 1 → (q ∈ Pm.carrier ↔ q ∈ range F) := by
    intro q hq
    rw [hPm]
    exact ⟨fun ⟨x, hx⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨⟨x, hs.isInteriorPoint (hx ▸ hq)⟩, hx⟩⟩
  obtain ⟨Mo, ψ, -, -, -, -, hcin, hcout⟩ := exists_moore_of_agreeOn eM eN hs hPm'
    (SignedSubmanifold.agreeOn_of_mem
      ((isOpen_Iio.prod isOpen_univ).inter (isOpen_Ioo.prod isOpen_univ))
      fun q hq => (hs.mem_cylinder_left hq.2.1.1.le hq.1.1).trans (hPm' q hq.2.1).symm)
    (SignedSubmanifold.agreeOn_of_mem
      ((isOpen_Ioi.prod isOpen_univ).inter (isOpen_Ioo.prod isOpen_univ))
      fun q hq => (hs.mem_cylinder_right hq.1.1 hq.2.1.2.le).trans (hPm' q hq.2.1).symm)
  exact ⟨Mo, ψ, hcin, hcout⟩

/-- A bordism between bordisms whose faces are slabs of Moore bordisms is the square of a
2-bordism between these. -/
theorem exists_twoBordism_of_unique {Mo No : MooreBordism P Q}
    (eM : M.carrier ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ P.toSubmanifold.Space)
    (eN : N.carrier ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ Q.toSubmanifold.Space) {S T : Unoriented.BordismB M N}
    (W : Unoriented.BordismB.TwoBordism S T)
    (ψS : S.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Slab Mo)
    (hinS : ∃ η > 0, ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < η →
      ψS (S.inCollar p) = slabInCollar Mo (p.1, eM p.2))
    (houtS : ∃ η > 0, ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < η →
      ψS (S.outCollar p) = slabOutCollar Mo (p.1, eN p.2))
    (ψT : T.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Slab No)
    (hinT : ∃ η > 0, ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < η →
      ψT (T.inCollar p) = slabInCollar No (p.1, eM p.2))
    (houtT : ∃ η > 0, ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < η →
      ψT (T.outCollar p) = slabOutCollar No (p.1, eN p.2)) :
    ∃ (R : Canon.TwoBordism Mo No)
      (Φ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯ Square R) (η : ℝ), 0 < η ∧
        (∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < η →
          Φ (W.sourceCollar p) = squareSourceCollar R (p.1, ψS p.2)) ∧
        (∀ p : EuclideanHalfSpace 1 × T.carrier, p.1.1 0 < η →
          Φ (W.targetCollar p) = squareTargetCollar R (p.1, ψT p.2)) ∧
        (∀ p : EuclideanHalfSpace 1 × (Unoriented.BordismB.cylinder M).carrier, p.1.1 0 < η →
          Φ (W.inCollar p) = squareInCollar R (p.1, sideDiffeomorph eM p.2)) ∧
        ∀ p : EuclideanHalfSpace 1 × (Unoriented.BordismB.cylinder N).carrier, p.1.1 0 < η →
          Φ (W.outCollar p) = squareOutCollar R (p.1, sideDiffeomorph eN p.2) := by
  obtain ⟨F, δ, c, hs⟩ := exists_square_map W
    (P.toSubmanifold.contMDiff_incl.comp eM.contMDiff)
    (P.toSubmanifold.incl_injective.comp eM.injective)
    (Q.toSubmanifold.contMDiff_incl.comp eN.contMDiff)
    (Q.toSubmanifold.incl_injective.comp eN.injective)
    (isStripEmbedding_slabVal eM eN ψS hinS houtS) (isStripEmbedding_slabVal eM eN ψT hinT houtT)
  let Wi : TopologicalSpace.Opens W.carrier := ⟨((𝓡∂ 1).prod (𝓡∂ 1)).interior W.carrier,
    ModelWithCorners.isOpen_interior (n := ∞) (by simp)⟩
  obtain ⟨Pm, hPm, -⟩ := SignedSubmanifold.exists_of_isEmbedding_of_unique (ε := ε) (d := 2)
    (by rw [finrank_prod, finrank_euclideanSpace_fin])
    (hs.contMDiff.comp (contMDiff_subtype_val (U := Wi)))
    (hs.isClosedEmbedding.isEmbedding.comp IsEmbedding.subtypeVal)
    (fun x => by
      show Injective (mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, SurfaceAmbient) (F ∘ Subtype.val) x)
      rw [mfderiv_comp x (hs.contMDiff.mdifferentiableAt (by simp))
        (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)),
        Manifold.mfderiv_opens_subtype_val]
      exact hs.injective_mfderiv _)
    (fun x => ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 x.2)
  have hPm' : ∀ q ∈ openSquare, (q ∈ Pm.carrier ↔ ∃ x, F x = q) := fun q hq => by
    rw [hPm]
    exact ⟨fun ⟨x, hx⟩ => ⟨x, hx⟩,
      fun ⟨x, hx⟩ => ⟨⟨x, hs.isInteriorPoint (hx ▸ hq.1) (hx ▸ hq.2)⟩, hx⟩⟩
  have hO : IsOpen openSquare := (isOpen_Ioo.preimage continuous_fst).inter
    (isOpen_Ioo.preimage (continuous_fst.comp continuous_snd))
  obtain ⟨R, Θ, -, -, -, η, hsurf, -⟩ := exists_square_surface_of_agreeOn eM eN ψS ψT hs hPm'
    (SignedSubmanifold.agreeOn_of_mem ((isOpen_lt continuous_fst continuous_const).inter hO)
      fun q hq => (hs.mem_cylinder_source hq.2.1.1.le hq.1 (Ioo_subset_Icc_self hq.2.2)).trans
        (hPm' q hq.2).symm)
    (SignedSubmanifold.agreeOn_of_mem ((isOpen_lt continuous_const continuous_fst).inter hO)
      fun q hq => (hs.mem_cylinder_target hq.2.1.2.le hq.1 (Ioo_subset_Icc_self hq.2.2)).trans
        (hPm' q hq.2).symm)
  obtain ⟨Φ, -, η', hη', hc⟩ := exists_diffeomorph_square hsurf
  exact ⟨R, Φ, η', hη', hc⟩

/-- Every bordism between point sets is isomorphic to the slab of a Moore bordism. -/
theorem nonempty_collarDiffeo_slab
    (W : Unoriented.BordismB (pointManifold P) (pointManifold Q)) :
    ∃ Mo : MooreBordism P Q, Nonempty (Unoriented.BordismB.CollarDiffeo W (slab Mo)) := by
  obtain ⟨Mo, ψ, ⟨η, hη, hi⟩, η', hη', ho⟩ := exists_moore_of_unique W
    (Diffeomorph.refl (𝓡 0) P.toSubmanifold.Space ∞)
    (Diffeomorph.refl (𝓡 0) Q.toSubmanifold.Space ∞)
  exact ⟨Mo, ⟨⟨ψ, ⟨η, hη, hi⟩, ⟨η', hη', ho⟩⟩⟩⟩

/-- Every class of bordisms with corners between slabs is that of a 2-cell. -/
theorem squareClass_surjective (Mo No : MooreBordism P Q) :
    Surjective (squareClass (M := Mo) (N := No)) := fun a => by
  obtain ⟨W, rfl⟩ := a.exists_rep
  obtain ⟨R, Φ, η, hη, hs, ht, hi, ho⟩ := exists_twoBordism_of_unique (M := pointManifold P)
    (N := pointManifold Q) (Diffeomorph.refl (𝓡 0) P.toSubmanifold.Space ∞)
    (Diffeomorph.refl (𝓡 0) Q.toSubmanifold.Space ∞) W
    (Diffeomorph.refl (𝓡∂ 1) (Slab Mo) ∞) ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun _ _ => rfl⟩
    (Diffeomorph.refl (𝓡∂ 1) (Slab No) ∞) ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun _ _ => rfl⟩
  refine ⟨TwoCell.mk R, (Unoriented.BordismB.TwoBordism.Class.mk_eq_mk_iff.2
    ⟨Φ, η, hη, hs, ht, fun p hp => ?_, fun p hp => ?_⟩).symm⟩
  · exact (hi p hp).trans (congrArg (squareInCollar R)
      (Prod.ext rfl (sideDiffeomorph_refl P p.2)))
  · exact (ho p hp).trans (congrArg (squareOutCollar R)
      (Prod.ext rfl (sideDiffeomorph_refl Q p.2)))

end Bridge.Bord2
