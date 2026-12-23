/-
The intersection form of the branched double cover is the Gordon–Litherland form: proof.
-/
import Canon.Bridge.Proofs.GordonLitherland.BranchedCoverForm
import Canon.Bridge.Proofs.GordonLitherland.BranchedCoverPush
import Canon.Bridge.Proofs.GordonLitherland.BranchedCoverSheet
import Canon.Bridge.Proofs.GordonLitherland.HomologyForm
import Canon.Knot.GordonLitherland.Statements
import Canon.Lemmas.GordonLitherland.Branched.ConeSurjective
import Canon.Lemmas.GordonLitherland.Branched.Doubling
import Canon.Lemmas.GordonLitherland.Branched.Existence
import Canon.Lemmas.GordonLitherland.Branched.InteriorLoops
import Canon.Lemmas.Knot.GordonLitherland.PushIn

/-!
# The Gordon–Litherland form as an intersection form

The intersection form of a double cover of the ball branched along a pushed-in spanning surface
is the Gordon–Litherland form of the surface, which is therefore symmetric.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology Filter

noncomputable section

namespace Knot

open GordonLitherland

/-- Every double cover of the ball branched along a push-in of a surface, connected or not, has the
Gordon–Litherland form as its intersection form. -/
theorem exists_addEquiv_intersectionForm_eq_of_cover {n : ℕ} {L : Link (𝓡 3) E3 n} {F : Set E3}
    (hF : L.IsSpanningSurface F) (hne : F.Nonempty)
    {G : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of F))}
    (hG : IsGordonLitherlandForm F G) {F' : Set E4} (hF' : L.IsPushedIn F F')
    (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) 1 M] (o : Manifold.Orientation (𝓡∂ 4) M) (π : M → E4)
    (hπ : Manifold.IsBranchedDoubleCoverOfBall o π F') :
    ∃ Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)),
      Manifold.IsHomologyIntersectionForm o Q ∧
      (∀ Q', Manifold.IsHomologyIntersectionForm o Q' → Q' = Q) ∧
      G.IsSymm ∧
      ∃ φ : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of F)) ≃+
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)),
        ∀ a b, Q (φ a) (φ b) = G a b := by
  obtain ⟨f, -, hf, rfl⟩ := exists_isDepth hF hF'
  have : T2Space M := hπ.1
  have : CompactSpace M := hπ.2.1
  obtain ⟨D⟩ := exists_branchFrame hF hne hf hπ.isBranchedCover
  exact exists_addEquiv_form D hF hπ.2.2.2.2.1.ge hG
    (fun x hx => D.exists_isConeClass_cycleClass hx)
    (fun K hK i => exists_singularCocycles_of_sheet D hπ K hK i)
    (fun b hb hbC => exists_relativeCocycle_curveOf D b hb hbC)
    fun b hb hbC ν hν =>
      D.eventually_disc_sub_eq_two_mul_lift (fun _ => rfl) hb hbC hν

/-- **The intersection form of the branched double cover is the Gordon–Litherland form.**

Route: the cited pages give this result without proof, by reference to Theorem 3 of Gordon and
Litherland.  The first homology is free of finite rank and carries one form
(`Link.IsSpanningSurface.free_abelianization`, `Link.IsSpanningSurface.finite_abelianization`,
`Link.IsSpanningSurface.exists_isBasedForm`,
`Link.IsSpanningSurface.isGordonLitherlandForm_comp_symm`,
`Link.IsSpanningSurface.isGordonLitherlandForm_unique`, read at a base point through the Hurewicz
isomorphism `GordonLitherland.baseEquiv`).  A push-in and a cover along it exist
(`Link.IsSpanningSurface.exists_isPushedIn`,
`Link.IsPushedIn.exists_isBranchedDoubleCoverOfBall`).  Over the ball cut along the trace of the
push the cover is two sheets (`GordonLitherland.exists_branchFrame`), and the difference of the
cones in the sheets over a cycle of the surface is a homomorphism onto the second homology
(`BranchFrame.exists_coneHom`, `BranchFrame.exists_isConeClass_cycleClass`).  It is injective
because linking numbers detect the first homology
(`Link.IsSpanningSurface.eq_zero_of_windingHom_solidAngleAt`).  The disc in a sheet over a knot off
the surface has a dual cocycle with the linking numbers as values on the cones
(`exists_singularCocycles_of_sheet`, by `linearCombination_cup_eq_loopChain`), a loop of the
surface has a cocycle with the linking numbers as values on the discs
(`exists_relativeCocycle_curveOf`), and the two push-offs of a loop double its cone
(`BranchFrame.eventually_disc_sub_eq_two_mul_lift`); `exists_addEquiv_form` combines these.
Departures: intersection numbers are cup products of cocycles built from linking numbers,
evaluated on a fundamental cycle, instead of transverse intersections of chains; neither a
Mayer–Vietoris sequence nor Lefschetz duality is used; a fundamental cycle and the uniqueness of
the intersection form are proved (`Manifold.exists_isFundamentalCycle_halfSpace`,
`Manifold.existsUnique_isHomologyIntersectionForm_halfSpace`); the symmetry of the form follows
from that of the intersection form. -/
theorem exists_addEquiv_intersectionForm_eq_gordonLitherlandForm_proved {n : ℕ} (hn : 0 < n)
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (F : Set (EuclideanSpace ℝ (Fin 3)))
    (hF : L.IsSpanningSurface F) (hconn : IsConnected F) :
    Module.Free ℤ
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of F)) ∧
    Module.Finite ℤ
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of F)) ∧
    ∃ G : LinearMap.BilinForm ℤ
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of F)),
      IsGordonLitherlandForm F G ∧ G.IsSymm ∧
      (∀ G', IsGordonLitherlandForm F G' → G' = G) ∧
      (∃ F' : Set (EuclideanSpace ℝ (Fin 4)), L.IsPushedIn F F') ∧
      ∀ F' : Set (EuclideanSpace ℝ (Fin 4)), L.IsPushedIn F F' →
        (∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 4) M)
          (_ : IsManifold (𝓡∂ 4) ∞ M) (o : Manifold.Orientation (𝓡∂ 4) M)
          (π : M → EuclideanSpace ℝ (Fin 4)),
            Manifold.IsBranchedDoubleCoverOfBall o π F') ∧
        ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
          [IsManifold (𝓡∂ 4) ∞ M] (o : Manifold.Orientation (𝓡∂ 4) M)
          (π : M → EuclideanSpace ℝ (Fin 4)),
            Manifold.IsBranchedDoubleCoverOfBall o π F' →
              ∃ Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
                  (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)),
                Manifold.IsHomologyIntersectionForm o Q ∧
                (∀ Q', Manifold.IsHomologyIntersectionForm o Q' → Q' = Q) ∧
                ∃ φ : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
                      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of F)) ≃+
                    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
                      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)),
                  ∀ a b, Q (φ a) (φ b) = G a b := by
  have := hF.pathConnectedSpace hconn
  let x₀ : F := ⟨_, hF.apply_mem ⟨0, hn⟩ 0⟩
  obtain ⟨G, hG⟩ := hF.exists_isBasedForm hconn x₀
  have hG₁ := hF.isGordonLitherlandForm_comp_symm hG
  obtain ⟨F₀, hF₀⟩ := hF.exists_isPushedIn
  obtain ⟨M₀, _, _, _, o₀, π₀, hπ₀⟩ := hF₀.exists_isBranchedDoubleCoverOfBall hF
  obtain ⟨-, -, -, hsymm, -⟩ :=
    exists_addEquiv_intersectionForm_eq_of_cover hF hconn.nonempty hG₁ hF₀ M₀ o₀ π₀ hπ₀
  have := hF.free_abelianization hconn hn x₀
  have := hF.finite_abelianization hconn x₀
  refine ⟨Module.Free.of_equiv (baseEquiv x₀), Module.Finite.equiv (baseEquiv x₀), _, hG₁,
    hsymm, fun G' hG' => hF.isGordonLitherlandForm_unique hconn hG₁ hG',
    ⟨F₀, hF₀⟩, fun F' hF' => ⟨hF'.exists_isBranchedDoubleCoverOfBall hF, ?_⟩⟩
  intro M _ _ _ o π hπ
  obtain ⟨Q, hQ, huniq, -, hφ⟩ :=
    exists_addEquiv_intersectionForm_eq_of_cover hF hconn.nonempty hG₁ hF' M o π hπ
  exact ⟨Q, hQ, huniq, hφ⟩

end Knot
