/-
The branched double cover along a spanning surface that need not be connected: proof.
-/
import Canon.Knot.GordonLitherland.Proofs.BranchedCover
import Canon.Lemmas.FurtherTheorems.GordonLitherland.Proofs.EmptySurface
import Canon.Lemmas.FurtherTheorems.GordonLitherland.Proofs.HomologySignature
import Canon.FurtherTheorems.GordonLitherland.Proofs.Signature
import Canon.FurtherTheorems.GordonLitherland.Statements

/-!
# The branched double cover along a spanning surface that need not be connected

The intersection form of the double cover of the ball branched along a pushed-in spanning surface is
the Gordon–Litherland form of the surface.  So the signature of the cover is that of the surface.

## Main results

* `intersectionForm_branchedDoubleCover_eq_gordonLitherlandForm_proved`: the theorem.
-/

open scoped Manifold ContDiff
open AlgebraicTopology Knot Knot.GordonLitherland

noncomputable section

namespace FurtherTheorems.GordonLitherland

/-- Every double cover of the ball branched along a push-in of a spanning surface has one
intersection form, which is the Gordon–Litherland form of the surface. -/
theorem exists_addEquiv_of_cover {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))} (hF : L.IsSpanningSurface F)
    {G : LinearMap.BilinForm ℤ (SingularHomology.integralH1 F)} (hG : IsGordonLitherlandForm F G)
    {F' : Set (EuclideanSpace ℝ (Fin 4))} (hF' : L.IsPushedIn F F') {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) 1 M]
    {o : Manifold.Orientation (𝓡∂ 4) M} {π : M → EuclideanSpace ℝ (Fin 4)}
    (hπ : Manifold.IsBranchedDoubleCoverOfBall o π F') :
    ∃ Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)),
      (∀ Q', Manifold.IsHomologyIntersectionForm o Q' ↔ Q' = Q) ∧
      ∃ φ : SingularHomology.integralH1 F ≃+ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)), ∀ a b, Q (φ a) (φ b) = G a b := by
  obtain rfl | hne := F.eq_empty_or_nonempty
  · obtain ⟨f, -, -, -, -, rfl⟩ := hF'
    rw [Set.image_empty] at hπ
    obtain ⟨Q, hQ, hu⟩ := existsUnique_intersectionForm_of_cover_empty hπ
    have := subsingleton_singularHomology_of_cover_empty hπ
    exact ⟨Q, fun Q' => ⟨hu Q', fun h => h ▸ hQ⟩, (0 : _ ≃ₗ[ℤ] _).toAddEquiv, fun a b => by
      simp [Subsingleton.elim a 0]⟩
  · obtain ⟨Q, hQ, hu, -, h⟩ := exists_addEquiv_intersectionForm_eq_of_cover hF hne hG hF' M o π hπ
    exact ⟨Q, fun Q' => ⟨hu Q', fun h => h ▸ hQ⟩, h⟩

/-- **The branched double cover.**  The proof of
`FurtherTheorems.GordonLitherland.intersectionForm_branchedDoubleCover_eq_gordonLitherlandForm`.

Route: the source gives this result without proof, by reference to Theorem 3 of Gordon and
Litherland.  The first homology of the surface has a finite basis carried by loops
(`exists_loop_basis`) and one form (`exists_isGordonLitherlandForm`,
`isGordonLitherlandForm_unique`).  A push-in and a cover along it exist
(`Link.IsSpanningSurface.exists_isPushedIn`, `Link.IsPushedIn.exists_isBranchedDoubleCoverOfBall`).
The forms correspond by `exists_addEquiv_intersectionForm_eq_of_cover`: over the ball cut along the
trace of the push the cover is two sheets, and a cycle of the surface goes to the difference of the
cones over it in the sheets.  The cover along the empty surface has no second homology
(`subsingleton_singularHomology_of_cover_empty`).  The signature of the cover is that of the matrix
of the intersection form in the image of the basis (`isSignature_iff_toMatrix`).
Departures: intersection numbers are cup products of cocycles built from linking numbers, in place
of transverse intersections of chains. -/
theorem intersectionForm_branchedDoubleCover_eq_gordonLitherlandForm_proved {n : ℕ}
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (F : Set (EuclideanSpace ℝ (Fin 3)))
    (hF : L.IsSpanningSurface F) :
    ∃ (G : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of F))) (k : ℤ),
      (∀ G', IsGordonLitherlandForm F G' ↔ G' = G) ∧ (∀ k', IsSurfaceSignature F k' ↔ k' = k) ∧
      (∃ F' : Set (EuclideanSpace ℝ (Fin 4)), L.IsPushedIn F F') ∧
      ∀ F' : Set (EuclideanSpace ℝ (Fin 4)), L.IsPushedIn F F' →
        (∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 4) M)
          (_ : IsManifold (𝓡∂ 4) ∞ M) (o : Manifold.Orientation (𝓡∂ 4) M)
          (π : M → EuclideanSpace ℝ (Fin 4)), Manifold.IsBranchedDoubleCoverOfBall o π F') ∧
        ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
          [IsManifold (𝓡∂ 4) ∞ M] (o : Manifold.Orientation (𝓡∂ 4) M)
          (π : M → EuclideanSpace ℝ (Fin 4)), Manifold.IsBranchedDoubleCoverOfBall o π F' →
            (∃ Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
                (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)),
              (∀ Q', Manifold.IsHomologyIntersectionForm o Q' ↔ Q' = Q) ∧
              ∃ φ : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
                    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of F)) ≃+
                  (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
                    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)),
                ∀ a b, Q (φ a) (φ b) = G a b) ∧
            ∀ k', Manifold.IsSignature 1 o k' ↔ k' = k := by
  obtain ⟨G, hG⟩ := exists_isGordonLitherlandForm hF
  obtain ⟨r, v, -⟩ := exists_loop_basis hF
  refine ⟨G, _, fun G' => ⟨isGordonLitherlandForm_unique hF hG, fun h => h ▸ hG⟩,
    fun k' => isSurfaceSignature_iff_eq hF hG v, hF.exists_isPushedIn, fun F' hF' =>
    ⟨hF'.exists_isBranchedDoubleCoverOfBall hF, fun M _ _ _ o π hπ => ?_⟩⟩
  have : T2Space M := hπ.1
  have : CompactSpace M := hπ.2.1
  obtain ⟨Q, hQ, φ, hφ⟩ := exists_addEquiv_of_cover hF hG hF' hπ
  refine ⟨⟨Q, hQ, φ, hφ⟩, fun k' => ?_⟩
  rw [isSignature_iff_toMatrix ((hQ Q).2 rfl) (v.map φ.toIntLinearEquiv)]
  congr! 4
  ext i j
  simp [LinearMap.BilinForm.toMatrix_apply, hφ]

end FurtherTheorems.GordonLitherland
