import Canon.Bridge.Proofs.Hyperbolic.Endgame.TruncationGroup
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.Hyperbolic.IrreducibleQuotient
import Canon.Lemmas.Hyperbolic.StructureHausdorff
import Canon.Other.Proofs.Lemmas.Manifold.Irreducible
import Canon.Other.Proofs.Lemmas.Manifold.HakenTransport
import Canon.Other.Proofs.Lemmas.Manifold.IncompressibleTransport
import Canon.Other.Proofs.Lemmas.Manifold.SufficientlyLarge.Injective
import Canon.Other.Proofs.Lemmas.Manifold.SufficientlyLarge.SmoothModel
import Canon.Other.Proofs.Manifold.ThreeManifold.Haken
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

/-!
# A horoball truncation is Haken

The interior of a truncation is a complete hyperbolic manifold, so it is irreducible and so is
the truncation; the tori are `π₁`-injective, so a truncation of an orientable manifold with a cusp
is sufficiently large.

Route: balls in the interior; the parallel copy of the boundary.

## Main results

* `Canon.isIrreducible_of_manifoldInterior`: irreducibility from the interior.
* `Canon.IsHoroballTruncationBy.isHaken`: truncations are Haken.
-/

noncomputable section

open Set Metric Topology Function
open scoped MatrixGroups

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The collar of a sphere lies in the interior: it is a copy of an open shell. -/
theorem mem_manifoldInterior_of_collar {M A : Type*} [TopologicalSpace M] [TopologicalSpace A]
    (g : A ≃ₜ sphere (0 : E3) 1) {c : A × Ioo (-1 : ℝ) 1 → M} (hc : IsOpenEmbedding c)
    (z : A × Ioo (-1 : ℝ) 1) : c z ∈ manifoldInterior 3 M := by
  let shift : Ioo (-1 : ℝ) 1 → Ioi (0 : ℝ) := fun t =>
    ⟨2 + t, show (0 : ℝ) < 2 + t by linarith [t.2.1]⟩
  have hshift : IsOpenEmbedding shift := by
    refine IsOpenEmbedding.of_comp shift isOpen_Ioi.isOpenEmbedding_subtypeVal ?_
    exact (Homeomorph.addLeft (2 : ℝ)).isOpenEmbedding.comp isOpen_Ioo.isOpenEmbedding_subtypeVal
  have hψ : IsOpenEmbedding fun z : A × Ioo (-1 : ℝ) 1 =>
      (((homeomorphUnitSphereProd E3).symm (g z.1, shift z.2) : ({0}ᶜ : Set E3)) : E3) :=
    (isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp
      (homeomorphUnitSphereProd E3).symm.isOpenEmbedding).comp (g.isOpenEmbedding.prodMap hshift)
  have : Nonempty (A × Ioo (-1 : ℝ) 1) := ⟨z⟩
  refine ⟨(hc.toOpenPartialHomeomorph c).symm.trans (hψ.toOpenPartialHomeomorph _), ?_⟩
  simp

/-- A manifold with irreducible interior is irreducible. -/
theorem isIrreducible_of_manifoldInterior {M : Type*} [TopologicalSpace M]
    (hM : IsTopologicalManifoldWithBoundary 3 M) (h : IsIrreducible (manifoldInterior 3 M)) :
    IsIrreducible M := by
  refine ⟨hM, fun S hS hc => ?_⟩
  obtain ⟨c, hc, hc0⟩ := hc
  set O := manifoldInterior 3 M
  have hmem : ∀ z, c z ∈ O := fun z => mem_manifoldInterior_of_collar hS.some hc z
  have hsub : S ⊆ O := fun x hx => by
    have h1 := hmem (⟨x, hx⟩, ⟨0, by simp⟩)
    rwa [hc0] at h1
  let v : ↥((Subtype.val : O → M) ⁻¹' S) ≃ₜ S :=
    (IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr
      (Subtype.image_preimage_coe O S |>.trans (inter_eq_right.2 hsub)))
  obtain ⟨f, hf, hfS⟩ := h.2 ((Subtype.val : O → M) ⁻¹' S) ⟨v.trans hS.some⟩
    ⟨fun z => ⟨c (v z.1, z.2), hmem _⟩,
      IsOpenEmbedding.of_comp _ isOpen_manifoldInterior.isOpenEmbedding_subtypeVal
        (hc.comp (v.isOpenEmbedding.prodMap IsOpenEmbedding.id)),
      fun x => Subtype.ext (hc0 (v x))⟩
  refine ⟨fun x => (f x : M), IsEmbedding.subtypeVal.comp hf, ?_⟩
  rw [show (fun x => (f x : M)) = Subtype.val ∘ f from rfl, image_comp, hfS,
    Subtype.image_preimage_coe, inter_eq_right.2 hsub]

namespace IsHoroballTruncationBy

variable {M : Type} [TopologicalSpace M] {n : ℕ}
  {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : Fin n → SL(2, ℂ)} {h : Fin n → ℝ}
  {a b : Fin n → ℂ} {j : M → MulAction.orbitRel.Quotient Γ UpperHalfSpace3}
  {e : Fin n → Torus → M} (H : IsHoroballTruncationBy Γ g h a b j e)

include H in
/-- No component of the boundary of a truncation is a sphere. -/
theorem isEmpty_component_homeomorph_sphere (x : M) (hx : x ∈ manifoldBoundary 3 M) :
    IsEmpty (connectedComponentIn (manifoldBoundary 3 M) x ≃ₜ sphere (0 : E3) 1) := by
  refine ⟨fun χ => ?_⟩
  obtain ⟨η, E, hE⟩ := H.exists_cuspEnds
  obtain ⟨-, -, hbd⟩ := H.isManifold_and_manifoldInterior_eq hE
  obtain ⟨i, z₀, hz₀⟩ := mem_iUnion.1 (hbd.symm.subset hx)
  set C := connectedComponentIn (manifoldBoundary 3 M) x
  have hec : Continuous (e i) := H.isEmbedding_torus.continuous.comp (continuous_sigmaMk (i := i))
  have : PreconnectedSpace Circle :=
    (Circle.exp_surjective.connectedSpace Circle.exp.continuous).toPreconnectedSpace
  have hsub : range (e i) ⊆ C := (isPreconnected_range hec).subset_connectedComponentIn
    ⟨z₀, hz₀⟩ (hbd.symm ▸ subset_iUnion (fun i => range (e i)) i)
  -- the coordinates of the tori retract the component onto a torus
  let P := H.isEmbedding_torus.toHomeomorph
  have hmem : ∀ y : C, (y : M) ∈ range fun w : (_ : Fin n) × Torus => e w.1 w.2 := fun y => by
    obtain ⟨k, z, hz⟩ := mem_iUnion.1 (hbd.symm.subset (connectedComponentIn_subset _ _ y.2))
    exact ⟨⟨k, z⟩, hz⟩
  let r : C(C, Torus) := ⟨fun y => (P.symm ⟨y, hmem y⟩).2,
    (continuous_sigma fun _ => continuous_id).comp
      (P.symm.continuous.comp (continuous_subtype_val.subtype_mk _))⟩
  let f : C(Torus, C) := ⟨fun z => ⟨e i z, hsub (mem_range_self z)⟩, hec.subtype_mk _⟩
  have hrf : ∀ z, r (f z) = z := fun z =>
    congrArg (fun w : (_ : Fin n) × Torus => w.2) (P.symm_apply_apply ⟨i, z⟩)
  have : SimplyConnectedSpace (sphere (0 : E3) 1) :=
    simplyConnectedSpace_sphere (E := E3) (by simp)
  have : SimplyConnectedSpace C := χ.toHomotopyEquiv.simplyConnectedSpace
  have := (FundamentalGroup.torusEquiv 1 1).toEquiv.nontrivial
  suffices h1 : Subsingleton (FundamentalGroup (Circle × Circle) (1, 1)) from
    false_of_nontrivial_of_subsingleton (FundamentalGroup (Circle × Circle) (1, 1))
  refine ⟨fun δ δ' => ?_⟩
  induction δ using Quotient.inductionOn with | _ l =>
  induction δ' using Quotient.inductionOn with | _ l' =>
  have e1 : ∀ l : Path ((1, 1) : Torus) (1, 1), l =
      ((l.map f.continuous).map r.continuous).cast (hrf _).symm (hrf _).symm := fun l =>
    Path.ext (funext fun t => (hrf (l t)).symm)
  show Path.Homotopic.Quotient.mk l = Path.Homotopic.Quotient.mk l'
  rw [e1 l, e1 l', Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_cast]
  exact congrArg (fun q => Path.Homotopic.Quotient.cast q (hrf _).symm (hrf _).symm)
    (congrArg (fun q : Path.Homotopic.Quotient (f (1, 1)) (f (1, 1)) => q.map r)
      (Subsingleton.elim (Path.Homotopic.Quotient.mk (l.map f.continuous))
        (Path.Homotopic.Quotient.mk (l'.map f.continuous))))

include H in
/-- **A truncation of an orientable manifold with a cusp is Haken.** -/
theorem isHaken (i₀ : Fin n) (hΓ : ∀ γ : Γ, ∃ A : SL(2, ℂ), ∀ p : UpperHalfSpace3, γ • p = A • p)
    {X : Type} [TopologicalSpace X] (S : Hyperbolic.CompleteStructure X)
    (φ : X ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace3) :
    IsHaken M := by
  have := H.compactSpace
  have := H.pathConnectedSpace_truncation
  obtain ⟨η, E, hE⟩ := H.exists_cuspEnds
  obtain ⟨hman, -, hbd⟩ := H.isManifold_and_manifoldInterior_eq hE
  obtain ⟨ψ, -⟩ := H.exists_interior_homeomorph
  have hint : IsTopologicalManifoldWithBoundary 3 (manifoldInterior 3 M) :=
    hman.of_isOpenEmbedding isOpen_manifoldInterior.isOpenEmbedding_subtypeVal
  have := (Hyperbolic.CompleteStructure.t2Space_and_secondCountableTopology S).1
  have hor := (H.isCuspedHyperbolicManifold hΓ).2
  have hirr := isIrreducible_of_manifoldInterior hman
    (((Manifold3.isIrreducible_iff_other (.ofOther (hint.of_homeomorph
      (φ.trans ψ.symm).symm))).1 S.isIrreducible).of_homeomorph (φ.trans ψ.symm))
  refine ⟨inferInstance, inferInstance, hor, hirr, ?_⟩
  have hinj : IsPi1Injective (manifoldBoundary 3 M) :=
    (TopManifold.IsTopologicalManifold.ofOther hman).boundary_eq_other ▸
      H.exists_peripheralMulEquiv.1
  obtain ⟨Y, _, _, _, ⟨f⟩⟩ := hirr.exists_halfSpaceModel hor
  have := f.compactSpace
  refine (isSufficientlyLarge_of_isPi1Injective_boundary (hor.of_homeomorph f) ?_ ?_
    (image_manifoldBoundary f ▸ hinj.image f)).of_homeomorph f.symm
  · exact image_manifoldBoundary f ▸
      Set.Nonempty.image f (⟨e i₀ 1, hbd ▸ mem_iUnion.2 ⟨i₀, 1, rfl⟩⟩ : (manifoldBoundary 3 M).Nonempty)
  · intro y hy
    rw [← image_manifoldBoundary f] at hy ⊢
    obtain ⟨x, hx, rfl⟩ := hy
    rw [← f.image_connectedComponentIn hx]
    exact ⟨fun χ => (H.isEmpty_component_homeomorph_sphere x hx).false ((f.image _).trans χ)⟩

end IsHoroballTruncationBy

end Canon

end
