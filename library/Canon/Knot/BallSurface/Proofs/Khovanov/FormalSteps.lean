/-
Elementary cobordisms without deaths pull dots back.
-/
import Canon.Bridge.Proofs.BarNatan.CircleReading
import Canon.Bridge.Proofs.BarNatan.CircleValue
import Canon.Bridge.Proofs.Knot.Movie.Circle
import Canon.Bridge.Proofs.Knot.Movie.CircleTracks
import Canon.Bridge.Proofs.Knot.Movie.Isotopy
import Canon.Bridge.Proofs.Knot.Movie.Reidemeister
import Canon.Bridge.Proofs.Knot.Movie.SaddleEuler
import Canon.Bridge.Proofs.LevineZemke.BirthPullback
import Canon.Bridge.Proofs.LevineZemke.ColourValues
import Canon.Bridge.Proofs.LevineZemke.MorseDots
import Canon.Bridge.Proofs.LevineZemke.SaddlePlaces
import Canon.Bridge.Proofs.LevineZemke.SaddleRoundTrip
import Canon.Knot.BallSurface.Proofs.Khovanov.FormalPullback
import Canon.Knot.BallSurface.Proofs.Khovanov.Steps
import Canon.Lemmas.Knot.Cobordism.StepReverse
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.MorseChains
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.StepColour
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence

/-!
# Elementary cobordisms without deaths pull dots back

The formal value of an isotopy step takes the dot of each component to that of the component that
it becomes, a birth and a saddle followed by their reverses give the dots at the new circle and at
the ends of the band.  So pulling back is closed under the movies without deaths.

## Main results

* `TopologicalFour.BallSurfaces.isMovieClosed_isPulledBack`.
-/

noncomputable section

open CategoryTheory Set
open scoped Manifold ContDiff
open Canon Canon.LinkHomology
open Canon.BarNatan (toKobUpToSign)
open Canon.LinkCobordism (drawnBracket)
open Sum (inl inr)
open Knot Knot.LinkCobordism

attribute [local instance] Mat_.linear

namespace TopologicalFour.BallSurfaces

section birth

open Sum UnorientedVirtualTangleDiagram

variable {R : Type*} [CommRing R] {L₀ L L₁ : Canon.Link} {D D' : Canon.LinkDiagram}
  {V : D.Drawing L₀} {W : D.addCircle.Drawing L} {U : D'.Drawing L₁}
  {M : D.addCircle.Relabelling D'} {M' : D'.Relabelling D.addCircle}
  (hkβ : ∀ p, windingColour ⟨L, _, W⟩ (keptPoint D p) = windingColour ⟨L₀, D, V⟩ p)
  (hkρ : ∀ p, windingColour ⟨L₁, D', U⟩ (M.point p) = windingColour ⟨L, _, W⟩ p)

include hkβ hkρ

/-- **A birth with a relabelling, and the death that undoes it, pull back along the birth of a
component.** -/
theorem eqOnHomology_birth_pullback (e : Fin L₁.numComponents ≃ Fin L₀.numComponents ⊕ Unit)
    (hold : ∀ p, e (pointComponent ⟨L₁, D', U⟩ (M.point (keptPoint D p))) =
      .inl (pointComponent ⟨L₀, D, V⟩ p))
    (hnew : e (pointComponent ⟨L₁, D', U⟩ (M.point (inr (Fin.last D.numFreeCircles)))) = .inr ())
    (hinv : relabelChains R M' ∘ₗ relabelChains R M = LinearMap.id)
    {ψ : Chains R D →ₗ[R] Chains R D'} {ψ' : Chains R D' →ₗ[R] Chains R D}
    (hψ : ψ = relabelChains R M ∘ₗ birthChains R D)
    (hψ' : ψ' = deathChains R D ∘ₗ relabelChains R M')
    (hd : khovanovDifferential R D' ∘ₗ ψ = ψ ∘ₗ khovanovDifferential R D)
    (hd' : khovanovDifferential R D ∘ₗ ψ' = ψ' ∘ₗ khovanovDifferential R D')
    (q : MvPolynomial (Fin L₁.numComponents) ℤ) :
    EqOnHomology R
      ((if windingColour ⟨L₁, D', U⟩ (M.point (inr (Fin.last D.numFreeCircles))) then -1 else 1 :
        ℤ) • (ψ' ∘ₗ componentAction R ⟨L₁, D', U⟩ q ∘ₗ ψ))
      (componentAction R ⟨L₀, D, V⟩ (SaddleGraph.bornCoeff _ Unit (MvPolynomial.rename e q))) := by
  set q₁ := M.point (inr (Fin.last D.numFreeCircles)) with hq₁
  have hX := eqOnHomology_componentAction_X R (⟨L₁, D', U⟩ : DrawnDiagram)
  have hσ : ((if windingColour ⟨L₁, D', U⟩ q₁ then -1 else 1 : ℤ) : R) *
      ((if windingColour ⟨L₁, D', U⟩ q₁ then -1 else 1 : ℤ) : R) = 1 := by
    split_ifs <;> simp
  -- a dot carried through the birth
  have hpush : ∀ p, pointDot R D' (M.point p) ∘ₗ ψ =
      relabelChains R M ∘ₗ pointDot R D.addCircle p ∘ₗ birthChains R D := fun p => by
    rw [hψ, ← LinearMap.comp_assoc,
      ← relabelChains_comp_pointDot M W.isPlanar_ofLinkDiagram U.isPlanar_ofLinkDiagram p]
    rfl
  have hback : ∀ φ : Chains R D →ₗ[R] Chains R D.addCircle,
      ψ' ∘ₗ relabelChains R M ∘ₗ φ = deathChains R D ∘ₗ φ := fun φ =>
    LinearMap.ext fun v => by
      rw [hψ']
      exact congrArg (deathChains R D) (LinearMap.congr_fun hinv (φ v))
  rw [← Int.cast_smul_eq_zsmul R]
  refine eqOnHomology_pullback_birth (Z := ⟨L₀, D, V⟩) (W := ⟨L₁, D', U⟩) e hd hd'
    (fun i => ?_) ?_ ?_ ?_ q
  · obtain ⟨p, rfl⟩ := pointComponent_surjective ⟨L₀, D, V⟩ i
    rw [← hold p, Equiv.symm_apply_apply]
    refine ((hX _).comp_right hd).trans (EqOnHomology.trans (EqOnHomology.of_eq ?_)
      ((eqOnHomology_componentAction_X R ⟨L₀, D, V⟩ p).symm.comp_left hd))
    simp only [signedDot, hkρ, hkβ, LinearMap.smul_comp, LinearMap.comp_smul]
    rw [hpush, ← birthChains_comp_pointDot, hψ, LinearMap.comp_assoc]
  · rw [hψ, hback, deathChains_comp_birthChains]
    exact EqOnHomology.refl _
  · rw [← hnew, Equiv.symm_apply_apply]
    refine ((((hX q₁).comp_right hd).comp_left hd').smul _).trans (EqOnHomology.of_eq ?_)
    simp only [signedDot, LinearMap.smul_comp, LinearMap.comp_smul]
    rw [← Int.cast_smul_eq_zsmul R, smul_smul, hσ, one_smul, hq₁, hpush, hback]
    exact deathChains_comp_pointDot_comp_birthChains (R := R) D
  · rw [← hnew, Equiv.symm_apply_apply]
    refine ((hX q₁).comp_right (khovanovDifferential_comp_componentAction R ⟨L₁, D', U⟩ _)).trans
      (((hX q₁).comp_left (khovanovDifferential_comp_signedDot R ⟨L₁, D', U⟩ q₁)).trans
        (EqOnHomology.of_eq ?_))
    rw [signedDot, LinearMap.smul_comp, LinearMap.comp_smul, ← Module.End.mul_eq_comp,
      pointDot_mul_self, smul_zero, smul_zero]

end birth

section saddle

variable {R : Type*} [CommRing R] {D D' C C' : Canon.LinkDiagram} {b : C.SaddleBand}
  {b' : C'.SaddleBand} {pre : D.Relabelling C} {post : (C.saddle b).Relabelling D'}
  {pre' : D'.Relabelling C'} {post' : (C'.saddle b').Relabelling D}

/-- A dressed saddle followed by one whose band undoes it is the sum of the dots at the ends:
conjugate the round trip of the bands by the first relabelling. -/
theorem comp_dressedChains
    (h : IsReversedBand b b' (LinkDiagram.Relabelling.between pre' post.inverse)
      (LinkDiagram.Relabelling.between pre post'.inverse))
    (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
    (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)
    (hC : (VirtualTangleDiagram.ofLinkDiagram C).IsPlanar)
    (hS : (VirtualTangleDiagram.ofLinkDiagram (C.saddle b)).IsPlanar)
    (hC' : (VirtualTangleDiagram.ofLinkDiagram C').IsPlanar)
    (hS' : (VirtualTangleDiagram.ofLinkDiagram (C'.saddle b')).IsPlanar) :
    (relabelChains R post' ∘ₗ saddleChains R 0 0 b' ∘ₗ relabelChains R pre') ∘ₗ
        relabelChains R post ∘ₗ saddleChains R 0 0 b ∘ₗ relabelChains R pre =
      pointDot R D (pre.inverse.point b.ends.1) + pointDot R D (pre.inverse.point b.ends.2) := by
  have hround := h.comp_saddleChains (R := R) hC hS hC' hS'
  rw [← relabelChains_comp_of_isPlanar (R := R) (fun _ => rfl) (fun _ => rfl) hS' hD hC,
    ← relabelChains_comp_of_isPlanar (R := R) (fun _ => rfl) (fun _ => rfl) hS hD' hC'] at hround
  have hinv := relabelChains_inverse_comp (R := R) pre hD hC
  have hdot : ∀ p, relabelChains R pre.inverse ∘ₗ pointDot R C p ∘ₗ relabelChains R pre =
      pointDot R D (pre.inverse.point p) := fun p => by
    conv_lhs => rw [← pre.point_point_inverse p,
      ← relabelChains_comp_pointDot (R := R) pre hD hC, ← LinearMap.comp_assoc, hinv,
      LinearMap.id_comp]
  conv_lhs => rw [← LinearMap.id_comp (relabelChains R post'), ← hinv]
  rw [← hdot, ← hdot, ← LinearMap.comp_add, ← LinearMap.add_comp, ← hround]
  simp only [LinearMap.comp_assoc]

/-- A map of a dressed saddle takes the variable of a place to that of the place to which the dot
there goes, if the colour is kept. -/
theorem eqOnHomology_componentAction_dressed {L L₁ : Link} {V : D.Drawing L}
    {V₁ : D'.Drawing L₁} {φ : Chains R D →ₗ[R] Chains R D'}
    (hφ : φ = relabelChains R post ∘ₗ saddleChains R 0 0 b ∘ₗ relabelChains R pre)
    (hd : khovanovDifferential R D' ∘ₗ φ = φ ∘ₗ khovanovDifferential R D)
    (hC : (VirtualTangleDiagram.ofLinkDiagram C).IsPlanar)
    (hS : (VirtualTangleDiagram.ofLinkDiagram (C.saddle b)).IsPlanar)
    {p : MarkedPoint D.toUnorientedDiagram} {q : MarkedPoint (C.saddle b).toUnorientedDiagram}
    (hdot : saddleChains R 0 0 b ∘ₗ pointDot R C (pre.point p) =
      pointDot R (C.saddle b) q ∘ₗ saddleChains R 0 0 b)
    (hcol : windingColour ⟨L₁, D', V₁⟩ (post.point q) = windingColour ⟨L, D, V⟩ p) :
    EqOnHomology R
      (componentAction R ⟨L₁, D', V₁⟩
        (MvPolynomial.X (pointComponent ⟨L₁, D', V₁⟩ (post.point q))) ∘ₗ φ)
      (φ ∘ₗ componentAction R ⟨L, D, V⟩
        (MvPolynomial.X (pointComponent ⟨L, D, V⟩ p))) := by
  have hslide : pointDot R D' (post.point q) ∘ₗ φ = φ ∘ₗ pointDot R D p := by
    rw [hφ, ← LinearMap.comp_assoc,
      ← relabelChains_comp_pointDot post hS V₁.isPlanar_ofLinkDiagram q, LinearMap.comp_assoc,
      ← LinearMap.comp_assoc (relabelChains R pre) (saddleChains R 0 0 b), ← hdot,
      LinearMap.comp_assoc, ← relabelChains_comp_pointDot pre V.isPlanar_ofLinkDiagram hC p]
    simp only [LinearMap.comp_assoc]
  refine ((eqOnHomology_componentAction_X R (⟨L₁, D', V₁⟩ : DrawnDiagram) _).comp_right hd).trans
    (EqOnHomology.trans (EqOnHomology.of_eq ?_)
      ((eqOnHomology_componentAction_X R ⟨L, D, V⟩ p).symm.comp_left hd))
  simp only [signedDot, hcol, LinearMap.smul_comp, LinearMap.comp_smul, hslide]

/-- Without births, the pullback multiplies the moved polynomial by the sums of the ends of the
edges. -/
theorem pullback_of_noBirths {ι ι' : Type*} (E : Multiset (ι × ι)) (r : ι' → ι)
    (q : MvPolynomial ι' ℤ) :
    SaddleGraph.pullback
        (⟨Empty, inferInstance, E.map fun e => (.inl e.1, .inl e.2), fun j => .inl (r j)⟩ :
          SaddleGraph ι ι') q =
      (E.map fun e => MvPolynomial.X e.1 + MvPolynomial.X e.2).prod * MvPolynomial.rename r q := by
  have h := SaddleGraph.bornCoeff_rename_mul (β := Empty)
    ((E.map fun e => MvPolynomial.X e.1 + MvPolynomial.X e.2).prod * MvPolynomial.rename r q) 1
  simpa [SaddleGraph.pullback, SaddleGraph.poly, MvPolynomial.rename_rename, Function.comp_def,
    map_multiset_prod, MvPolynomial.coeff_one, Subsingleton.elim _ (0 : Empty →₀ ℕ)] using h

/-- Maps that intertwine the variables along `r` and compose to the signed dots at two points pull
back along the edge between their components: the polynomial moves to the lower end by induction,
where it meets the round trip. -/
theorem eqOnHomology_pullback_edge {Z W : Canon.DrawnDiagram}
    {ψ : Chains GaussianInt Z.diagram →ₗ[GaussianInt] Chains GaussianInt W.diagram}
    {ψ' : Chains GaussianInt W.diagram →ₗ[GaussianInt] Chains GaussianInt Z.diagram}
    (hd' : khovanovDifferential GaussianInt Z.diagram ∘ₗ ψ' =
      ψ' ∘ₗ khovanovDifferential GaussianInt W.diagram)
    (r : Fin W.link.numComponents → Fin Z.link.numComponents)
    (hr : ∀ j, EqOnHomology GaussianInt (componentAction GaussianInt W (MvPolynomial.X j) ∘ₗ ψ)
      (ψ ∘ₗ componentAction GaussianInt Z (MvPolynomial.X (r j))))
    {p₁ p₂ : MarkedPoint Z.diagram.toUnorientedDiagram} {u : GaussianInt}
    (hu : u = windingSign (windingColour Z p₁))
    (hp₂ : windingColour Z p₂ = windingColour Z p₁)
    (hψ : ψ' ∘ₗ ψ = pointDot GaussianInt Z.diagram p₁ + pointDot GaussianInt Z.diagram p₂)
    (q : MvPolynomial (Fin W.link.numComponents) ℤ) :
    EqOnHomology GaussianInt (u • (ψ' ∘ₗ componentAction GaussianInt W q ∘ₗ ψ))
      (componentAction GaussianInt Z
        ((MvPolynomial.X (pointComponent Z p₁) + MvPolynomial.X (pointComponent Z p₂)) *
          MvPolynomial.rename r q)) := by
  have hcomm := khovanovDifferential_comp_componentAction GaussianInt
  have hq : EqOnHomology GaussianInt (componentAction GaussianInt W q ∘ₗ ψ)
      (ψ ∘ₗ componentAction GaussianInt Z (MvPolynomial.rename r q)) := by
    induction q using MvPolynomial.induction_on with
    | C a => exact EqOnHomology.of_eq (LinearMap.ext fun v => by
        simp [← MvPolynomial.algebraMap_eq, -zsmul_eq_mul])
    | add _ _ h₁ h₂ =>
      simpa only [map_add, LinearMap.add_comp, LinearMap.comp_add] using h₁.add h₂
    | mul_X p j hp =>
      simp only [map_mul, MvPolynomial.rename_X, Module.End.mul_eq_comp, LinearMap.comp_assoc]
      exact ((hr j).comp_left (hcomm W p)).trans (by
        simpa only [LinearMap.comp_assoc] using hp.comp_right (hcomm Z _))
  have hdots : u • (ψ' ∘ₗ ψ) =
      signedDot GaussianInt Z p₁ + signedDot GaussianInt Z p₂ := by
    rw [hψ, hu, signedDot, signedDot, hp₂, smul_add, windingSign, Int.cast_smul_eq_zsmul,
      Int.cast_smul_eq_zsmul]
  refine ((hq.comp_left hd').smul u).trans ?_
  rw [← LinearMap.comp_assoc, ← LinearMap.smul_comp, hdots, map_mul, map_add,
    Module.End.mul_eq_comp]
  exact (((eqOnHomology_componentAction_X GaussianInt Z p₁).symm.add
    (eqOnHomology_componentAction_X GaussianInt Z p₂).symm)).comp_right (hcomm Z _)

end saddle

/-- Maps that slide operators compose. -/
theorem eqOnHomology_slide {R : Type*} [CommRing R] {D₀ D₁ U : Canon.LinkDiagram}
    {φ : Chains R D₀ →ₗ[R] Chains R D₁} {φ' : Chains R D₁ →ₗ[R] Chains R U}
    {a : Chains R D₀ →ₗ[R] Chains R D₀} {b : Chains R D₁ →ₗ[R] Chains R D₁}
    {c : Chains R U →ₗ[R] Chains R U}
    (hd : khovanovDifferential R D₁ ∘ₗ φ = φ ∘ₗ khovanovDifferential R D₀)
    (hd' : khovanovDifferential R U ∘ₗ φ' = φ' ∘ₗ khovanovDifferential R D₁)
    (h : EqOnHomology R (b ∘ₗ φ) (φ ∘ₗ a)) (h' : EqOnHomology R (c ∘ₗ φ') (φ' ∘ₗ b)) :
    EqOnHomology R (c ∘ₗ φ' ∘ₗ φ) ((φ' ∘ₗ φ) ∘ₗ a) :=
  (h'.comp_right hd).trans (h.comp_left hd')

/-- A curve on a link runs on one component. -/
theorem exists_range_subset {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    {f : ℝ → EuclideanSpace ℝ (Fin 3)} (hf : Continuous f) (hL : ∀ a, f a ∈ L.carrier) :
    ∃ i, range f ⊆ range (L i) := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hL 0)
  refine ⟨i, by_contra fun hne => ?_⟩
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := not_subset.1 hne
  have hc : ∀ j, IsClosed (range (L j)) := fun j => (L.isCompact_range_component j).isClosed
  have hcov : range f ⊆ range (L i) ∪ ⋃ j ∈ {j | j ≠ i}, range (L j) := by
    rintro _ ⟨b, rfl⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hL b)
    rcases eq_or_ne j i with rfl | hji
    exacts [.inl hj, .inr (mem_biUnion (x := j) hji hj)]
  obtain ⟨_, -, ⟨u, rfl⟩, hy⟩ := isPreconnected_closed_iff.1 (isPreconnected_range hf) _ _ (hc i)
    ((Set.toFinite _).isClosed_biUnion fun j _ => hc j) hcov ⟨f 0, ⟨0, rfl⟩, hi⟩
    ⟨f a, ⟨a, rfl⟩, (hcov ⟨a, rfl⟩).resolve_left ha⟩
  obtain ⟨j, hji, v, hv⟩ := mem_iUnion₂.1 hy
  exact hji (L.injective hv).1

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : Knot.LinkCobordism F.link G.link} {s : Knot.MovieStep X Y}

/-- A component off the region of a birth or a saddle is a component after it. -/
theorem exists_range_eq_of_off {W : Set (EuclideanSpace ℝ (Fin 3))} (hW : IsClosed W)
    (hsame : ∀ x ∉ W, x ∈ F.link.carrier ↔ x ∈ G.link.carrier) {i : Fin F.n}
    (hi : ∀ θ, F.link i θ ∉ W) :
    ∃ j, range (G.link j) = range (F.link i) := by
  obtain ⟨j, hj⟩ := exists_range_subset G.link (F.link.contDiff i).continuous fun θ =>
    (hsame _ (hi θ)).1 (mem_iUnion.2 ⟨i, θ, rfl⟩)
  refine ⟨j, Subset.antisymm (range_subset_iff.2 fun u => ?_) hj⟩
  have hc : Continuous (G.link j) := (G.link.contDiff j).continuous
  have hcl : ∀ i, IsClosed (range (F.link i)) := fun i =>
    (F.link.isCompact_range_component i).isClosed
  have hS : {u | G.link j u ∈ range (F.link i)} = (G.link j ⁻¹' W)ᶜ ∩
      (G.link j ⁻¹' ⋃ i' ∈ {i' | i' ≠ i}, range (F.link i'))ᶜ := by
    ext u
    refine ⟨fun hu => ⟨?_, fun hu' => ?_⟩, fun hu => ?_⟩
    · obtain ⟨θ, hθ⟩ := hu
      exact fun hu' => hi θ (hθ.symm ▸ hu')
    · obtain ⟨θ, hθ⟩ := hu
      obtain ⟨i', hne, θ', hθ'⟩ := mem_iUnion₂.1 hu'
      exact hne (F.link.injective (hθ'.trans hθ.symm)).1
    · obtain ⟨i', hi'⟩ := mem_iUnion.1 ((hsame _ hu.1).2 (mem_iUnion.2 ⟨j, u, rfl⟩))
      by_contra hne
      exact hu.2 (mem_biUnion (x := i') (fun e => hne (e ▸ hi')) hi')
  have huniv := IsClopen.eq_univ (s := {u | G.link j u ∈ range (F.link i)})
    ⟨(hcl i).preimage hc, hS ▸ (hW.preimage hc).isOpen_compl.inter
      (((Set.toFinite _).isClosed_biUnion fun i' _ => hcl i').preimage hc).isOpen_compl⟩ (by
    obtain ⟨u, hu⟩ := hj ⟨0, rfl⟩
    exact ⟨u, ⟨0, hu.symm⟩⟩)
  exact huniv.symm.subset (mem_univ u)

/-- **The circles after a birth**: those of the old circles, and the one at the new point, which
leaves the old link. -/
theorem exists_componentEquiv_of_birth (h : IsBirthStep F G E s)
    {M : (X.1.toLinkDiagram X.2).addCircle.Relabelling (Y.1.toLinkDiagram Y.2)}
    (hcp : ∀ k : Fin (X.1.toLinkDiagram X.2).numCrossings,
      G.toDrawing.crossingPoint (M.crossing k) = F.toDrawing.crossingPoint k)
    (hcirc : ∀ k : Fin (X.1.toLinkDiagram X.2).numFreeCircles,
      range (G.link.toPeriodOne.curve (G.toDrawing.freeCircle (M.circle
        (k.castSucc : Fin ((X.1.toLinkDiagram X.2).numFreeCircles + 1)))).1) =
      range (F.link.toPeriodOne.curve (F.toDrawing.freeCircle k).1)) :
    ∃ e : Fin G.n ≃ Fin F.n ⊕ Unit,
      (∀ p, e (pointComponent G.drawnDiagram (M.point (keptPoint _ p))) =
        .inl (pointComponent F.drawnDiagram p)) ∧
      e (pointComponent G.drawnDiagram
        (M.point (inr (Fin.last (X.1.toLinkDiagram X.2).numFreeCircles)))) = .inr () ∧
      (∀ j i, e j = .inl i → ∃ θ, G.link j θ ∈ range (F.link i)) ∧
      ∀ j b, e j = .inr b → ∃ θ, G.link j θ ∉ F.link.carrier := by
  obtain ⟨c, r, z, τ, ρ, -, hτ0, -, hout, hin, hρ, -⟩ := h
  have hW : IsClosed (vertCylinder (Metric.closedBall c r)) :=
    Metric.isClosed_closedBall.preimage Diagram.vertProjL.continuous
  have hav : ∀ i θ, F.link i θ ∉ vertCylinder (Metric.closedBall c r) := fun i θ hm => by
    have h0 := ((hin 0 (left_mem_Icc.2 zero_le_one) _ hm).1 ((mem_image_zero_iff E _).1
      (F.link.image_toPeriodOne.symm ▸ mem_iUnion.2 ⟨i, θ, rfl⟩))).2
    linarith [(hρ 0 (left_mem_Icc.2 zero_le_one)).1 hτ0,
      sq_nonneg ‖Diagram.vertProj (F.link i θ) - c‖]
  obtain ⟨ε, hε, htop⟩ := E.top'
  choose t ht using fun i => exists_range_eq_of_off hW (fun x hx =>
    (hout 1 (right_mem_Icc.2 zero_le_one) x hx).symm.trans ((htop 1 (by linarith)).1 x)) (hav i)
  -- each point of an old circle is one of the circle that continues it
  have hlift : ∀ i u, ∃ v, G.link.toPeriodOne.curve (t i) v = F.link.toPeriodOne.curve i u := by
    intro i u
    obtain ⟨v, hv⟩ := (ht i).superset ⟨2 * Real.pi * u, rfl⟩
    refine ⟨v / (2 * Real.pi), ?_⟩
    show G.link (t i) (2 * Real.pi * (v / (2 * Real.pi))) = _
    rw [mul_div_cancel₀ v (by positivity : (2 * Real.pi) ≠ 0), hv]
    rfl
  have hcomp : ∀ p, pointComponent G.drawnDiagram (M.point (keptPoint _ p)) =
      t (pointComponent F.drawnDiagram p) := by
    rintro (⟨k, a⟩ | k)
    · obtain ⟨u, hu⟩ := hlift _ (F.toDrawing.strand (k, true)).2
      obtain ⟨v, hv⟩ := hlift _ (F.toDrawing.strand (k, false)).2
      have hs := G.toDrawing.sameParam_strand (c := M.crossing k)
        (a := (t (F.toDrawing.strand (k, true)).1, u))
        (b := (t (F.toDrawing.strand (k, false)).1, v))
        ((congrArg (fun y : EuclideanSpace ℝ (Fin 3) => (y 0, y 1)) hu).trans (hcp k).symm)
        ((congrArg (fun y : EuclideanSpace ℝ (Fin 3) => (y 0, y 1)) hv).trans
          ((F.toDrawing.meets k).symm.trans (hcp k).symm))
        ((congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) hv).trans_lt
          ((F.toDrawing.higher k).trans_eq (congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2)
            hu).symm))
      have hb : ∀ b, (G.toDrawing.strand (M.crossing k, b)).1 =
          t (F.toDrawing.strand (k, b)).1 := by
        rintro (_ | _)
        exacts [hs.2.1, hs.1.1]
      exact hb (LinkDiagram.isUpper (k, a))
    · obtain ⟨u, hu⟩ := hlift (F.toDrawing.freeCircle k).1 0
      obtain ⟨v, hv⟩ := (hcirc k).superset ⟨0, rfl⟩
      exact (G.link.toPeriodOne.eq_imp _ _ _ _ (hv.trans hu.symm)).1
  set last := (inr (Fin.last (X.1.toLinkDiagram X.2).numFreeCircles) :
    MarkedPoint (X.1.toLinkDiagram X.2).addCircle.toUnorientedDiagram)
  have hnew : ∀ i, t i ≠ pointComponent G.drawnDiagram (M.point last) := fun i hi => by
    obtain ⟨p, rfl⟩ := pointComponent_surjective F.drawnDiagram i
    rw [← hcomp p] at hi
    rcases p with x | k
    · exact (G.toDrawing.freeCircle (M.circle (Fin.last _))).2 _ hi
    · exact (Fin.castSucc_lt_last k).ne (M.circle.injective
        (G.toDrawing.freeCircle.injective (Subtype.ext hi)))
  have hbij : Function.Bijective
      (Sum.elim t fun _ : Unit => pointComponent G.drawnDiagram (M.point last)) := by
    constructor
    · rintro (i | u) (i' | u') he
      · obtain ⟨θ, hθ⟩ := ((ht i).symm.trans ((congrArg (fun j => range (G.link j)) he).trans
          (ht i'))).subset ⟨0, rfl⟩
        exact congrArg Sum.inl (F.link.injective hθ.symm).1
      exacts [absurd he (hnew i), absurd he.symm (hnew i'), rfl]
    · intro j
      obtain ⟨q, rfl⟩ := pointComponent_surjective G.drawnDiagram j
      rcases q with ⟨k, a⟩ | k
      · exact ⟨.inl (pointComponent F.drawnDiagram (inl (M.crossing.symm k, a))),
          (hcomp _).symm.trans (congrArg (pointComponent G.drawnDiagram)
            (congrArg inl (Prod.ext (M.crossing.apply_symm_apply k) rfl)))⟩
      · obtain ⟨k, rfl⟩ := M.circle.surjective k
        revert k
        show ∀ k : Fin ((X.1.toLinkDiagram X.2).numFreeCircles + 1), _
        intro k
        induction k using Fin.lastCases with
        | last => exact ⟨.inr (), rfl⟩
        | cast k => exact ⟨.inl (pointComponent F.drawnDiagram (inr k)), (hcomp (inr k)).symm⟩
  refine ⟨(Equiv.ofBijective _ hbij).symm,
    fun p => (Equiv.symm_apply_eq (Equiv.ofBijective _ hbij)).2 (hcomp p),
    (Equiv.symm_apply_eq (Equiv.ofBijective _ hbij)).2 rfl, fun j i hj => ⟨0, ?_⟩,
    fun j b hj => ⟨0, fun h0 => ?_⟩⟩
  · obtain rfl : j = t i := (Equiv.symm_apply_eq (Equiv.ofBijective _ hbij)).1 hj
    exact (ht i).subset ⟨0, rfl⟩
  · obtain rfl : j = pointComponent G.drawnDiagram (M.point last) :=
      (Equiv.symm_apply_eq (Equiv.ofBijective _ hbij)).1 hj
    obtain ⟨i, hi⟩ := mem_iUnion.1 h0
    obtain ⟨θ, hθ⟩ := (ht i).symm.subset hi
    exact hnew i (G.link.injective hθ).1

/-- Between matched drawings a product has a formal value that takes each variable to itself. -/
theorem exists_value_of_isMatched {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    {D D' : Canon.LinkDiagram} {V : D.Drawing L.toPeriodOne} {V' : D'.Drawing L.toPeriodOne}
    (M : D.Relabelling D') (hM : V.IsMatched V' M.crossing M.circle) :
    ∃ ρ, (Canon.LinkHomology.MovieStep.relabel M).IsFormalStepMap ℤ V.isPlanar_ofLinkDiagram
        V'.isPlanar_ofLinkDiagram ρ ∧
      ∀ i, EqOnHomology GaussianInt
        (componentAction GaussianInt ⟨_, D', V'⟩ (MvPolynomial.X i) ∘ₗ formalChains GaussianInt ρ)
        (formalChains GaussianInt ρ ∘ₗ
          componentAction GaussianInt ⟨_, D, V⟩ (MvPolynomial.X i)) := by
  set T := (Knot.LinkCobordism.cylinder L).toSlab with hT
  have hslice : ∀ τ ∈ Icc (0 : ℝ) 1, T.IsSliceAt τ L.toPeriodOne := fun τ hτ => by
    rw [hT, (isCylinder_toSlab L).eq_product]
    exact Canon.LinkCobordism.isSliceAt_product _ hτ
  have hw : (Canon.LinkHomology.MovieStep.relabel M).IsSweptOut T 0 1 V V' :=
    Canon.LinkCobordism.isPlanarIsotopyPiece_of_forall_isSliceAt zero_le_one hslice
      (fun c => by simp only [Canon.LinkDiagram.Drawing.crossingPoint, hM.1 c true]) hM.2
  obtain ⟨ρ, hρ⟩ := Canon.LinkHomology.MovieStep.exists_isFormalStepMap (k := ℤ)
    V.isPlanar_ofLinkDiagram V'.isPlanar_ofLinkDiagram (.relabel M)
  refine ⟨ρ, hρ, fun i => ?_⟩
  obtain ⟨j, hl, he⟩ := Canon.LinkHomology.MovieStep.IsSweptOut.carriesDots (step := .relabel M)
    hw trivial GaussianInt zero_lt_one subset_rfl T.slice_zero T.slice_one hρ i
  obtain rfl : j = i := eq_of_isLinked (E := Knot.LinkCobordism.cylinder L) (Φ := fun _ => L)
    (e := Equiv.refl _) (fun i => (L.contDiff i).comp contDiff_snd) rfl (fun _ _ => rfl)
    (fun _ _ _ => Iff.rfl) hl
  exact he

/-- **An isotopy of the plane pulls back.** -/
theorem isPulledBack_of_isotopyStep (h : IsIsotopyStep F G E s) : IsPulledBack F G E := by
  obtain ⟨M, hw, -⟩ := h.exists_relabelling
  obtain ⟨Φ, e, htr, -⟩ := h
  obtain ⟨ρ, hρ⟩ := Canon.LinkHomology.MovieStep.exists_isFormalStepMap (k := ℤ)
    F.toDrawing.isPlanar_ofLinkDiagram G.toDrawing.isPlanar_ofLinkDiagram (.relabel M)
  exact isPulledBack_of_trace htr
    (Canon.LinkCobordism.IsFormalValue.of_step (.refl E.toSlab) (.relabel M) hw hρ)
    (Canon.LinkHomology.MovieStep.IsSweptOut.carriesDots (step := .relabel M) hw trivial
      GaussianInt zero_lt_one subset_rfl E.toSlab.slice_zero E.toSlab.slice_one hρ)

/-- **A Reidemeister move pulls back.** -/
theorem isPulledBack_of_reidemeisterStep (h : IsReidemeisterStep F G E s) :
    IsPulledBack F G E := by
  obtain ⟨D, D', step, V, V', hiso, hw⟩ : ∃ (D D' : Canon.LinkDiagram)
      (step : Canon.LinkHomology.MovieStep D D') (V : D.Drawing F.link.toPeriodOne)
      (V' : D'.Drawing G.link.toPeriodOne),
      step.IsIsotopyStep ∧ step.IsSweptOut E.toSlab 0 1 V V' := by
    obtain ⟨c, r, D, D', m, e, hpiece, hdrawn, -⟩ := h.exists_sweptOut
    rcases hdrawn with ⟨V, V', hm, -⟩ | ⟨V, V', hm, -⟩
    exacts [⟨D, D', .move m, V, V', trivial, c, r, hpiece, hm⟩,
      ⟨D', D, .unmove m, V, V', trivial, c, r, hpiece, hm⟩]
  obtain ⟨Φ, e, _, _, _, _, htr, -⟩ := h
  obtain ⟨pre, hpre⟩ := F.toDrawing.exists_isMatched V
  obtain ⟨post, hpost⟩ := V'.exists_isMatched G.toDrawing
  obtain ⟨φ₀, hφ₀, hd₀⟩ := exists_value_of_isMatched F.link pre hpre
  obtain ⟨χ, hχ⟩ := step.exists_isFormalStepMap (k := ℤ) V.isPlanar_ofLinkDiagram
    V'.isPlanar_ofLinkDiagram
  obtain ⟨φ₂, hφ₂, hd₂⟩ := exists_value_of_isMatched G.link post hpost
  have hv := isFormalValue_changeDrawings
    (Canon.LinkCobordism.IsFormalValue.of_step (.refl E.toSlab) step hw hχ) pre hpre post hpost
    hφ₀ hφ₂
  have hv' : E.toSlab.IsFormalValue F.toDrawing G.toDrawing
      ((toKobUpToSign ℤ).map (φ₀ ≫ χ ≫ φ₂)) := by
    rw [Functor.map_comp, Functor.map_comp]
    exact hv
  refine isPulledBack_of_trace htr hv' fun i => ?_
  obtain ⟨j, hj, he⟩ := hw.carriesDots hiso GaussianInt zero_lt_one subset_rfl
    E.toSlab.slice_zero E.toSlab.slice_one hχ i
  refine ⟨j, hj, ?_⟩
  have h₀ := khovanovDifferential_comp_formalChains (Z := F.drawnDiagram) (W := ⟨_, _, V⟩) φ₀
  have h₁ := khovanovDifferential_comp_formalChains (Z := ⟨_, _, V⟩) (W := ⟨_, _, V'⟩) χ
  have h₂ := khovanovDifferential_comp_formalChains (Z := ⟨_, _, V'⟩) (W := G.drawnDiagram) φ₂
  have h₁₂ := eqOnHomology_slide (U := Y.1.toLinkDiagram Y.2) h₁ h₂ he (hd₂ j)
  have hd₁₂ : khovanovDifferential GaussianInt G.drawnDiagram.diagram ∘ₗ
      (formalChains GaussianInt φ₂ ∘ₗ formalChains GaussianInt χ) =
      (formalChains GaussianInt φ₂ ∘ₗ formalChains GaussianInt χ) ∘ₗ
        khovanovDifferential GaussianInt D :=
    ((LinearMap.comp_assoc _ _ _).symm.trans (congrArg (· ∘ₗ formalChains GaussianInt χ) h₂)).trans
      ((LinearMap.comp_assoc _ _ _).trans ((congrArg (formalChains GaussianInt φ₂ ∘ₗ ·) h₁).trans
        (LinearMap.comp_assoc _ _ _).symm))
  have hfin := eqOnHomology_slide (U := Y.1.toLinkDiagram Y.2) h₀ hd₁₂ (hd₀ i) h₁₂
  have ec : formalChains GaussianInt (φ₀ ≫ χ ≫ φ₂) =
      (formalChains GaussianInt φ₂ ∘ₗ formalChains GaussianInt χ) ∘ₗ
        formalChains GaussianInt φ₀ :=
    (formalChains_comp _ _).trans
      (congrArg (· ∘ₗ formalChains GaussianInt φ₀) (formalChains_comp _ _))
  exact ec ▸ hfin

/-- **The birth of a circle pulls back.** -/
theorem isPulledBack_of_birthStep (h : IsBirthStep F G E s) : IsPulledBack F G E := by
  obtain ⟨T, b, L, W, M, hT, hb0, hb1, hsl, hw₁, hw₂, hcp, hcirc⟩ := h.exists_movie
  obtain ⟨T', a, L', W', M', hT', ha0, ha1, hsl', hw₁', hw₂', hcp', hcirc'⟩ :=
    h.reverse.exists_movie
  obtain ⟨e, hold, hnew, hinl, hinr⟩ := exists_componentEquiv_of_birth h hcp hcirc
  refine ⟨⟨Unit, inferInstance, 0, e⟩, h.isLabelledBy () (fun _ => rfl) hinl hinr,
    fun v => ⟨e.symm v, congrArg _ (e.apply_symm_apply v)⟩, ?_, ?_⟩
  · rw [h.eulerCharacteristic_eq]
    rfl
  -- the second relabelling undoes the first
  have hMc : ∀ c, M'.crossing (M.crossing c) = c := fun c =>
    F.toDrawing.crossingPoint_injective ((hcp' (M.crossing c)).trans (hcp c))
  have hMk : ∀ k, M'.circle (M.circle k) = k := by
    have hcast : ∀ k : Fin (X.1.toLinkDiagram X.2).numFreeCircles, M'.circle (M.circle
        (k.castSucc : Fin ((X.1.toLinkDiagram X.2).numFreeCircles + 1))) =
          (k.castSucc : Fin ((X.1.toLinkDiagram X.2).numFreeCircles + 1)) :=
      fun k => by
        refine M'.circle.eq_symm_apply.1 ?_
        refine G.toDrawing.freeCircle.injective (Subtype.ext ?_)
        obtain ⟨u, hu⟩ := ((hcirc k).trans (hcirc' k).symm).subset ⟨0, rfl⟩
        exact (G.link.toPeriodOne.eq_imp _ _ _ _ hu).1.symm
    show ∀ k : Fin ((X.1.toLinkDiagram X.2).numFreeCircles + 1), _
    intro k
    induction k using Fin.lastCases with
    | cast k => exact hcast k
    | last =>
      by_contra hne
      obtain ⟨k, hk⟩ := Fin.exists_castSucc_eq.2 hne
      exact (Fin.castSucc_lt_last k).ne (M.circle.injective (M'.circle.injective
        ((hcast k).trans hk)))
  have hMp : ∀ p, M'.point (M.point p) = p := by
    rintro (⟨c, i⟩ | k)
    exacts [congrArg inl (Prod.ext (hMc c) rfl), congrArg inr (hMk k)]
  -- the steps and their values
  obtain ⟨β, hβ⟩ := Canon.LinkHomology.MovieStep.exists_isFormalStepMap (k := ℤ)
    F.toDrawing.isPlanar_ofLinkDiagram W.isPlanar_ofLinkDiagram
    (.birth (X.1.toLinkDiagram X.2))
  obtain ⟨ρ, hρ⟩ := Canon.LinkHomology.MovieStep.exists_isFormalStepMap (k := ℤ)
    W.isPlanar_ofLinkDiagram G.toDrawing.isPlanar_ofLinkDiagram (.relabel M)
  obtain ⟨ρ', hρ'⟩ := Canon.LinkHomology.MovieStep.exists_isFormalStepMap (k := ℤ)
    G.toDrawing.isPlanar_ofLinkDiagram W'.isPlanar_ofLinkDiagram (.relabel M')
  obtain ⟨δ, hδ⟩ := Canon.LinkHomology.MovieStep.exists_isFormalStepMap (k := ℤ)
    W'.isPlanar_ofLinkDiagram F.toDrawing.isPlanar_ofLinkDiagram
    (.death (X.1.toLinkDiagram X.2))
  have hv : E.toSlab.IsFormalValue F.toDrawing G.toDrawing ((toKobUpToSign ℤ).map (β ≫ ρ)) := by
    refine ⟨T, ((Canon.LinkHomology.Movie.nil F.toDrawing).cons _ hb0 hsl hw₁).cons _ hb1
      T.slice_one hw₂, β ≫ ρ, hT, ?_, rfl⟩
    refine (Canon.LinkHomology.Movie.isFormalMovieMap_cons_iff ℤ _ _ _ _ _ _ _ _).2
      ⟨W.isPlanar_ofLinkDiagram, β, ρ, ?_, hρ, rfl⟩
    exact (Canon.LinkHomology.Movie.isFormalMovieMap_cons_iff ℤ _ _ _ _ _ _ _ _).2
      ⟨F.toDrawing.isPlanar_ofLinkDiagram, 𝟙 _, β,
        by rw [Canon.LinkHomology.Movie.IsFormalMovieMap],
        hβ, (Category.id_comp β).symm⟩
  have hv' : E.reverse.toSlab.IsFormalValue G.toDrawing F.toDrawing
      ((toKobUpToSign ℤ).map (ρ' ≫ δ)) := by
    refine ⟨T', ((Canon.LinkHomology.Movie.nil G.toDrawing).cons _ ha0 hsl' hw₁').cons _ ha1
      T'.slice_one hw₂', ρ' ≫ δ, hT', ?_, rfl⟩
    refine (Canon.LinkHomology.Movie.isFormalMovieMap_cons_iff ℤ _ _ _ _ _ _ _ _).2
      ⟨W'.isPlanar_ofLinkDiagram, ρ', δ, ?_, hδ, rfl⟩
    exact (Canon.LinkHomology.Movie.isFormalMovieMap_cons_iff ℤ _ _ _ _ _ _ _ _).2
      ⟨G.toDrawing.isPlanar_ofLinkDiagram, 𝟙 _, ρ',
        by rw [Canon.LinkHomology.Movie.IsFormalMovieMap],
        hρ', (Category.id_comp ρ').symm⟩
  -- the colours along the steps
  have hkβ : ∀ p, windingColour ⟨L, _, W⟩ (keptPoint (X.1.toLinkDiagram X.2) p) =
      windingColour F.drawnDiagram p :=
    hw₁.keepsColours_windingColour hb0 (Icc_subset_Icc le_rfl hb1.le) T.slice_zero hsl
  have hkρ : ∀ p, windingColour G.drawnDiagram (M.point p) = windingColour ⟨L, _, W⟩ p :=
    hw₂.keepsColours_windingColour hb1 (Icc_subset_Icc hb0.le le_rfl) hsl T.slice_one
  let σ : ℤˣ := if windingColour G.drawnDiagram
    (M.point (inr (Fin.last (X.1.toLinkDiagram X.2).numFreeCircles))) then -1 else 1
  refine ⟨β ≫ ρ, ρ' ≫ δ, σ, hv, hv', fun q => ?_⟩
  have hpull := eqOnHomology_birth_pullback (R := GaussianInt) (V := F.toDrawing)
    (U := G.toDrawing) (M' := M') hkβ hkρ e hold hnew
    ((relabelChains_comp_of_isPlanar (P := identityRelabelling _) (fun c => (hMc c).symm)
      (fun k => (hMk k).symm) W.isPlanar_ofLinkDiagram G.toDrawing.isPlanar_ofLinkDiagram
      W.isPlanar_ofLinkDiagram).trans (relabelChains_identityRelabelling W.isPlanar_ofLinkDiagram))
    (ψ := formalChains GaussianInt (β ≫ ρ)) (ψ' := formalChains GaussianInt (ρ' ≫ δ))
    (by rw [formalChains_comp,
      Canon.LinkHomology.MovieStep.formalChains_relabel (R := GaussianInt) M hρ,
      Canon.LinkHomology.MovieStep.formalChains_birth (R := GaussianInt) hβ])
    (by rw [formalChains_comp,
      Canon.LinkHomology.MovieStep.formalChains_relabel (R := GaussianInt) M' hρ',
      Canon.LinkHomology.MovieStep.formalChains_death (R := GaussianInt) hδ])
    (khovanovDifferential_comp_formalChains (Z := F.drawnDiagram) (W := G.drawnDiagram) (β ≫ ρ))
    (khovanovDifferential_comp_formalChains (Z := G.drawnDiagram) (W := F.drawnDiagram) (ρ' ≫ δ)) q
  have hσ : (σ : ℤ) = if windingColour G.drawnDiagram
      (M.point (inr (Fin.last (X.1.toLinkDiagram X.2).numFreeCircles))) then -1 else 1 := by
    simp only [σ]; split_ifs <;> rfl
  refine EqOnHomology.trans (EqOnHomology.of_eq ?_) (hpull.trans (EqOnHomology.of_eq
    (congrArg _ ?_)))
  · rw [hσ]
  · simp [SaddleGraph.pullback, SaddleGraph.poly]
    rfl

/-- **A saddle pulls back.** -/
theorem isPulledBack_of_saddleStep (hk : s.kind = .saddle) (h : IsSaddleStep F G E s) :
    IsPulledBack F G E := by
  obtain ⟨A, T, a₀, c₀, C, b, L, L', V, V', pre, post,
    ⟨-, ha, hac, hc, hL, hL', hw₁, hw₂, hw₃⟩, hund, hA, hag, hFG, hoff, hF, hG, hout⟩ :=
    h.exists_movie_places hk
  obtain ⟨T', a₁, c₁, C', b', M, M', U, U', pre', post', -, -, -, -, -, -,
    -, -, -, hund'⟩ := h.reverse.exists_underlies (by rw [s.kind_reverse, hk]; rfl)
  obtain ⟨φ, hv, hφ⟩ := exists_isFormalValue_of_isSaddleStep hk h hund
  obtain ⟨φ', hv', hφ'⟩ := exists_isFormalValue_of_isSaddleStep (by rw [s.kind_reverse, hk]; rfl)
    h.reverse hund'
  have hrev := DressedStep.isReversedBand hund hund' (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
    (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
  have hV₀ := V.isPlanar_ofLinkDiagram
  have hV₁ := V'.isPlanar_ofLinkDiagram
  have hend₁ : b.IsEndPlace (pre.point (pre.inverse.point b.ends.1)) := by
    rw [pre.point_point_inverse]; exact (b.isEndPlace_iff _).2 (.inl (.inl rfl))
  have hend₂ : b.IsEndPlace (pre.point (pre.inverse.point b.ends.2)) := by
    rw [pre.point_point_inverse]; exact (b.isEndPlace_iff _).2 (.inr (.inl rfl))
  have hd := khovanovDifferential_comp_formalChains φ
  -- the colours
  have k₁ := Canon.LinkHomology.MovieStep.IsSweptOut.keepsColours_windingColour hw₁ ha
    (Icc_subset_Icc le_rfl (hac.trans hc).le) T.slice_zero hL
  have k₂ := Canon.LinkHomology.MovieStep.IsSweptOut.keepsColours_windingColour hw₂ hac
    (Icc_subset_Icc ha.le hc.le) hL hL'
  have k₃ := Canon.LinkHomology.MovieStep.IsSweptOut.keepsColours_windingColour hw₃ hc
    (Icc_subset_Icc (ha.trans hac).le le_rfl) hL' T.slice_one
  have hkeep : ∀ p, windingColour G.drawnDiagram (post.point (b.point (pre.point p))) =
      windingColour F.drawnDiagram p := fun p =>
    (k₃ _).trans ((k₂ _ _ (.inl rfl)).trans (k₁ p))
  have hcol : ∀ p q, b.IsEndPlace (pre.point p) → b.IsSidePlace q →
      windingColour G.drawnDiagram (post.point q) = windingColour F.drawnDiagram p ∧
      windingColour F.drawnDiagram p =
        windingColour F.drawnDiagram (pre.inverse.point b.ends.1) := fun p q hp hq => by
    set kV := windingColour ⟨L, C, V⟩
    set kV' := windingColour ⟨L', C.saddle b, V'⟩
    have hV : ∀ p q, C.SamePlace p q → kV p = kV q := by
      rintro p q (rfl | ⟨z, rfl, rfl⟩)
      exacts [rfl, windingColour_edge ⟨L, C, V⟩ z]
    have hV' : ∀ p q, (C.saddle b).SamePlace p q → kV' p = kV' q := by
      rintro p q (rfl | ⟨z, rfl, rfl⟩)
      exacts [rfl, windingColour_edge ⟨L', C.saddle b, V'⟩ z]
    have hend : kV b.ends.1 = windingColour F.drawnDiagram (pre.inverse.point b.ends.1) :=
      (congrArg kV (pre.point_point_inverse b.ends.1).symm).trans (k₁ _)
    have h₁₁ : kV' b.newEnds.1 = kV b.ends.1 := k₂ _ _ (.inr ⟨.inl rfl, .inl rfl⟩)
    have h₁₂ : kV' b.newEnds.1 = kV b.ends.2 := k₂ _ _ (.inr ⟨.inr rfl, .inl rfl⟩)
    have h₂₁ : kV' b.newEnds.2 = kV b.ends.1 := k₂ _ _ (.inr ⟨.inl rfl, .inr rfl⟩)
    have hp' : windingColour F.drawnDiagram p = kV b.ends.1 :=
      (k₁ p).symm.trans (((b.isEndPlace_iff _).1 hp).elim
        (fun h => (hV _ _ h).symm) fun h => (hV _ _ h).symm.trans (h₁₂.symm.trans h₁₁))
    have hq' : kV' q = kV b.ends.1 := ((b.isSidePlace_iff _).1 hq).elim
      (fun h => (hV' _ _ h).symm.trans h₁₁) fun h => (hV' _ _ h).symm.trans h₂₁
    exact ⟨((k₃ q).trans hq').trans hp'.symm, hp'.trans hend⟩
  -- each component after the saddle and its vertex
  have hvertex : ∀ j : Fin G.n, ∃ i : Fin F.n,
      (∃ θ, (((G.link j θ) 0, (G.link j θ) 1) ∈ A ∧
          i = pointComponent F.drawnDiagram (pre.inverse.point b.ends.1)) ∨
        G.link j θ ∈ range (F.link i)) ∧
      EqOnHomology GaussianInt
        (componentAction GaussianInt G.drawnDiagram (MvPolynomial.X j) ∘ₗ
          formalChains GaussianInt φ)
        (formalChains GaussianInt φ ∘ₗ
          componentAction GaussianInt F.drawnDiagram (MvPolynomial.X i)) := fun j => by
    obtain ⟨r, rfl⟩ := pointComponent_surjective G.drawnDiagram j
    obtain ⟨q, rfl⟩ := post.exists_point_eq r
    by_cases hq : b.IsSidePlace q
    · refine ⟨_, ?_, eqOnHomology_componentAction_dressed (V := F.toDrawing) (V₁ := G.toDrawing)
        hφ hd hV₀ hV₁ (saddleChains_comp_pointDot_of_isEndPlace b (isPlanar_of_ofLinkDiagram hV₀)
          (isPlanar_of_ofLinkDiagram hV₁) hend₁ hq) (hcol _ q hend₁ hq).1⟩
      obtain ⟨⟨j, t⟩, hlies, ht⟩ := (hG q).2 hq
      obtain rfl : j = _ := LinkDiagram.Drawing.LiesOn.fst_eq_pointComponent hlies
      exact ⟨2 * Real.pi * t, .inl ⟨ht, rfl⟩⟩
    · obtain ⟨p, rfl, θ, hθ⟩ := h.exists_meet hund hag hFG hoff hF hq
      exact ⟨_, ⟨θ, .inr hθ⟩, eqOnHomology_componentAction_dressed (V := F.toDrawing)
        (V₁ := G.toDrawing) hφ hd hV₀ hV₁ (saddleChains_comp_pointDot b
          (isPlanar_of_ofLinkDiagram hV₀) (isPlanar_of_ofLinkDiagram hV₁) (.inl (pre.point p)))
        (hkeep p)⟩
  choose r hr hrX using hvertex
  set v₁ := pointComponent F.drawnDiagram (pre.inverse.point b.ends.1)
  set v₂ := pointComponent F.drawnDiagram (pre.inverse.point b.ends.2)
  refine ⟨⟨Empty, inferInstance, {(.inl v₁, .inl v₂)}, fun j => .inl (r j)⟩, ?_, ?_, ?_, ?_⟩
  · refine E.isLabelledBy_of_window (W := {y | (y 0, y 1) ∈ A}) (hA.preimage (by fun_prop))
      (.inl v₁) hout (fun i θ hi => ?_) (fun b' => b'.elim) fun j => ?_
    · have hsh : F.link.toPeriodOne.shadow i (θ / (2 * Real.pi)) ∈ A := by
        show ((F.link i (2 * Real.pi * (θ / (2 * Real.pi)))) 0,
          (F.link i (2 * Real.pi * (θ / (2 * Real.pi)))) 1) ∈ A
        rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0)]
        exact hi
      rcases F.toDrawing.eq_or_eq_of_shadow_mem hoff hF hsh with rfl | rfl
      exacts [rfl, (Quot.sound (Multiset.mem_singleton_self _)).symm]
    · obtain ⟨θ, ⟨hθ, hi⟩ | hθ⟩ := hr j
      exacts [⟨θ, .inl ⟨hθ, congrArg _ (congrArg Sum.inl hi)⟩⟩, ⟨θ, .inr ⟨r j, hθ, rfl⟩⟩]
  · have hside : b.IsSidePlace b.newEnds.1 := (b.isSidePlace_iff _).2 (.inl (.inl rfl))
    rintro (i | b'')
    swap; · exact b''.elim
    set g : SaddleGraph (Fin F.n) (Fin G.n) :=
      ⟨Empty, inferInstance, {(.inl v₁, .inl v₂)}, fun j => .inl (r j)⟩
    have hsame : ∀ x ∉ {y : EuclideanSpace ℝ (Fin 3) | (y 0, y 1) ∈ A},
        x ∈ F.link.carrier ↔ x ∈ G.link.carrier := fun x hx => by
      rw [← F.link.image_toPeriodOne, ← G.link.image_toPeriodOne]
      exact hag.same x hx
    have he : g.component (.inl v₁) = g.component (.inl v₂) :=
      Quot.sound (Multiset.mem_singleton_self _)
    by_cases hiA : ∃ θ, ((F.link i θ) 0, (F.link i θ) 1) ∈ A
    · -- an end of the band
      obtain ⟨θ, hθ⟩ := hiA
      have hsh : F.link.toPeriodOne.shadow i (θ / (2 * Real.pi)) ∈ A := by
        show ((F.link i (2 * Real.pi * (θ / (2 * Real.pi)))) 0,
          (F.link i (2 * Real.pi * (θ / (2 * Real.pi)))) 1) ∈ A
        rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0)]
        exact hθ
      refine ⟨pointComponent G.drawnDiagram (post.point b.newEnds.1), ?_⟩
      have hi' : g.component (.inl i) = g.component (.inl v₁) := by
        rcases F.toDrawing.eq_or_eq_of_shadow_mem hoff hF hsh with e | e
        exacts [congrArg _ (congrArg _ e), (congrArg _ (congrArg _ e)).trans he.symm]
      refine Eq.trans ?_ hi'.symm
      obtain ⟨⟨j, t⟩, hlies, ht⟩ := (hG b.newEnds.1).2 hside
      obtain rfl : j = _ := LinkDiagram.Drawing.LiesOn.fst_eq_pointComponent hlies
      obtain ⟨θ', ⟨-, hi⟩ | ⟨φ', hθ'⟩⟩ :=
        hr (pointComponent G.drawnDiagram (post.point b.newEnds.1))
      · exact congrArg _ (congrArg Sum.inl hi)
      · -- the vertex is met by a component that is in the region
        set i₁ := r (pointComponent G.drawnDiagram (post.point b.newEnds.1))
        by_cases hrA : ∃ θ, ((F.link i₁ θ) 0, (F.link i₁ θ) 1) ∈ A
        · obtain ⟨θ₂, hθ₂⟩ := hrA
          have hsh₂ : F.link.toPeriodOne.shadow i₁ (θ₂ / (2 * Real.pi)) ∈ A := by
            show ((F.link _ (2 * Real.pi * (θ₂ / (2 * Real.pi)))) 0,
              (F.link _ (2 * Real.pi * (θ₂ / (2 * Real.pi)))) 1) ∈ A
            rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0)]
            exact hθ₂
          rcases F.toDrawing.eq_or_eq_of_shadow_mem hoff hF hsh₂ with e | e
          exacts [congrArg _ (congrArg _ e), (congrArg _ (congrArg _ e)).trans he.symm]
        · push Not at hrA
          obtain ⟨j', hj'⟩ := exists_range_eq_of_off (W := {y | (y 0, y 1) ∈ A})
            (hA.preimage (by fun_prop)) hsame hrA
          obtain ⟨w, hw⟩ := hj'.symm.subset ⟨φ', hθ'⟩
          rw [(G.link.injective hw).1] at hj'
          obtain ⟨w', hw'⟩ := hj'.subset ⟨2 * Real.pi * t, rfl⟩
          exact absurd ((congrArg (fun y : EuclideanSpace ℝ (Fin 3) => (y 0, y 1)) hw').symm ▸ ht :
            ((F.link i₁ w') 0, (F.link i₁ w') 1) ∈ A) (hrA w')
    · push Not at hiA
      obtain ⟨j, hj⟩ := exists_range_eq_of_off (W := {y | (y 0, y 1) ∈ A})
        (hA.preimage (by fun_prop)) hsame hiA
      refine ⟨j, congrArg _ (congrArg Sum.inl ?_)⟩
      obtain ⟨θ, ⟨hθ, -⟩ | ⟨θ', hθ⟩⟩ := hr j
      · obtain ⟨w, hw⟩ := hj.subset ⟨θ, rfl⟩
        rw [← hw] at hθ
        exact absurd hθ (hiA w)
      · obtain ⟨w, hw⟩ := hj.subset ⟨θ, rfl⟩
        exact (F.link.injective (hθ.trans hw.symm)).1
  · rw [h.eulerCharacteristic_eq]
    rfl
  let σ : ℤˣ := if windingColour F.drawnDiagram (pre.inverse.point b.ends.1) then -1 else 1
  refine ⟨φ, φ', σ, hv, hv', fun q => ?_⟩
  have hσ : ((σ : ℤ) : GaussianInt) =
      windingSign (windingColour F.drawnDiagram (pre.inverse.point b.ends.1)) := by
    simp only [σ, windingSign]; split_ifs <;> rfl
  refine EqOnHomology.trans (EqOnHomology.of_eq (Int.cast_smul_eq_zsmul GaussianInt _ _).symm) ?_
  refine EqOnHomology.trans (eqOnHomology_pullback_edge (khovanovDifferential_comp_formalChains φ')
    r hrX hσ (hcol _ _ hend₂ ((b.isSidePlace_iff b.newEnds.1).2 (.inl (.inl rfl)))).2 ?_ q)
    (EqOnHomology.of_eq (congrArg _ ((pullback_of_noBirths {(v₁, v₂)} r q).trans
      (by rw [Multiset.map_singleton, Multiset.prod_singleton]; rfl)).symm))
  rw [hφ, hφ']
  exact comp_dressedChains hrev F.toDrawing.isPlanar_ofLinkDiagram
    G.toDrawing.isPlanar_ofLinkDiagram hV₀ hV₁ U.isPlanar_ofLinkDiagram U'.isPlanar_ofLinkDiagram

/-- **Pulling back is closed under the movies without deaths.** -/
theorem isMovieClosed_isPulledBack :
    IsMovieClosed (fun F G S => IsPulledBack F G S) False where
  isotopic h hp := hp.of_isotopicB h
  stack h h' := h.stack h'
  step {X Y F G E s} h hdeath _ := by
    unfold Knot.MovieStep.IsRealizedBy at h
    rcases hk : s.kind with _ | _ | _ | _ | _ <;> rw [hk] at h
    exacts [isPulledBack_of_isotopyStep h, isPulledBack_of_reidemeisterStep h,
      isPulledBack_of_birthStep h, (hdeath hk).elim, isPulledBack_of_saddleStep hk h]

end TopologicalFour.BallSurfaces

end
