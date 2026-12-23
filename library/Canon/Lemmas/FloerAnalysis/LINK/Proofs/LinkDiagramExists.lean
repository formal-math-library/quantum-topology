/-
Every link in the three-sphere has an admissible diagram with one pair of basepoints on each
component.
-/
import Canon.Bridge.Proofs.Heegaard.SmallModel
import Canon.Lemmas.FloerAnalysis.Diag.Assembly
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.GenericStructureExists
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.KnotRigid
import Canon.Lemmas.FloerAnalysis.Grid.DiagramDiffeomorph
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.LinkArcs
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.LinkSystem
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Manifold.Orientation.Pullback

/-!
# Diagrams of links exist

A link of the three-sphere with at least one component has a tube with tunnels whose surface
carries an admissible diagram compatible with a link isotopic to it; an ambient diffeomorphism
carries the diagram to one of the link itself, and the surface is given a complex structure
(Manolescu, Ozsváth and Sarkar, Section 2).

## Main results

* `FloerAnalysis.Diag.IsSmoothDiagram.exists_map_diffeomorph`: smooth diagrams are carried along
  diffeomorphisms.
* `FloerAnalysis.Link.exists_tubeDiagram`: the diagram of a link on the surface of tubes;
* `FloerAnalysis.Link.exists_admissible_linkDiagram`: the diagram of a link with a complex
  structure.
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace FloerAnalysis.Diag.IsSmoothDiagram

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]
  {o : Manifold.Orientation (𝓡 3) M} {g k : ℕ} {oX : Manifold.Orientation (𝓡 2) X}
  {C : X × ℝ → M} {H₁ H₂ : Set M} {a b : Fin (g + k - 1) → Circle → X} {w : Fin k → X}

/-- A diffeomorphism carries a smooth diagram to a smooth diagram, the surface oriented anew. -/
theorem exists_map_diffeomorph (h : IsSmoothDiagram o g k oX C H₁ H₂ a b w)
    (e : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (o' : Manifold.Orientation (𝓡 3) N) :
    ∃ oX' : Manifold.Orientation (𝓡 2) X,
      IsSmoothDiagram o' g k oX' (e ∘ C) (e '' H₁) (e '' H₂) a b w := by
  have : ConnectedSpace X := h.isOfType.connectedSpace
  have hC : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (e ∘ C) :=
    e.isLocalDiffeomorph_diffeomorph_comp_iff.2 h.isLocalDiffeomorph
  obtain ⟨oX', hoX⟩ := exists_orientation_preserves_collar oX o' hC
  refine ⟨oX', h.isOfType, hC, e.injective.comp h.injective, hoX,
    fun p t => e.injective.mem_set_image.trans (h.mem_fst_iff p t),
    fun p t => e.injective.mem_set_image.trans (h.mem_snd_iff p t), ?_,
    h.lower_isSmoothEmbedding, h.upper_isSmoothEmbedding, h.exists_chart,
    h.isPointed.map_homeomorph e.toHomeomorph⟩
  rw [← image_inter (f := ⇑e) e.injective, ← h.range_eq, ← range_comp]
  rfl

end FloerAnalysis.Diag.IsSmoothDiagram

namespace FloerAnalysis.Link

open Diag (level)

/-- **Every link in the three-sphere has an admissible diagram on tubes**: the surface contains
bands about a meridian and a parallel of every tube, the meridian is a lower circle and the other
lower circles miss the tube, the upper circles miss a square about the common point of meridian and
parallel, and the two basepoints lie on the parallel on either side of the meridian. -/
theorem exists_tubeDiagram {l : ℕ}
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l) (hl : 1 ≤ l) :
    ∃ (g : ℕ) (H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (X : Type)
      (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X)
      (_ : IsManifold (𝓡 2) ∞ X) (oX : Manifold.Orientation (𝓡 2) X)
      (C : X × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (α β : Fin (g + l - 1) → Circle → X)
      (w : Fin l → X) (L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l)
      (T : Knot.Tube L') (a θ : Fin l → ℝ) (ε : ℝ),
      Diag.IsSmoothDiagram (Manifold.sphereOrientation 3) g l oX C H₁ H₂ α β w ∧
      Manifold3.IsLinkDiagram g l H₁ H₂ (fun k => level C ∘ α k) (fun k => level C ∘ β k)
        (level C ∘ w) (fun i => T i (a i + ε, (Circle.exp (θ i) : ℂ))) L ∧
      (∀ i, level C (w i) ∈ range (L i) ∧
        T i (a i + ε, (Circle.exp (θ i) : ℂ)) ∈ range (L i)) ∧
      Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) (fun k => level C ∘ α k) (fun k => level C ∘ β k)
        (range (level C ∘ w)) ∧
      0 < ε ∧ 2 * ε < 1 ∧ (∀ i, level C (w i) = T i (a i - ε, (Circle.exp (θ i) : ℂ))) ∧
      (∀ i s u, |s - a i| ≤ 2 * ε ∨ |u| ≤ 2 * ε →
        T i (s, (Circle.exp (θ i + u) : ℂ)) ∈ range (level C)) ∧
      (∀ i, ∃ k, range (level C ∘ α k) = (range fun u : Circle => T i (a i, (u : ℂ))) ∧
        ∀ k', k' ≠ k → Disjoint (range (level C ∘ α k')) (T.boundaryTorus i)) ∧
      ∀ i s u, |s - a i| ≤ 2 * ε → |u| ≤ 2 * ε →
        T i (s, (Circle.exp (θ i + u) : ℂ)) ∉ Manifold3.circleSet fun k => level C ∘ β k := by
  obtain ⟨N, ⟨e⟩⟩ := Bridge.exists_closedOrientedManifold_diffeomorph
    (Manifold.sphereOrientation 3)
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
    inferInstance
  have : ConnectedSpace N.carrier := e.symm.surjective.connectedSpace e.symm.contMDiff.continuous
  have : IsManifold (𝓡 3) 1 N.carrier := .of_le (n := ∞) (by simp)
  obtain ⟨T₀⟩ := Knot.Tube.nonempty_sphere L
  set T : Knot.Tube (L.mapDiffeo e.symm) := T₀.map e.symm e.symm.contMDiff e.symm.injective
    fun x => (e.symm.mfderivToContinuousLinearEquiv (by simp) x).injective
  set o := (Manifold.sphereOrientation 3).comap e (e.contMDiff.of_le (by simp))
    fun x => (e.mfderivToContinuousLinearEquiv (by simp) x).bijective
  obtain ⟨g, t, φ, a, θ, ε, P, X, tX, cX, mX, oX, C, α, β, w, hφ, hε, hε1, hP, hbody, hPa, hfeet,
    hsys, hwl, hα, hmer, hβ, hadm⟩ := exists_linkSystem o T hl
  obtain ⟨L', hiso, hdiag, hmem⟩ := exists_isLinkDiagram_bumpedLink T hφ hε (by linarith) hP hbody
    hPa (fun i s => by simpa using hfeet i s 0 (Or.inr (by simp [hε.le]))) hsys.isPointed hwl hα
    fun i s hs => by simpa using hβ i s 0 (by linarith) (by simp [hε.le])
  have hiso' : L.IsotopicB (L'.mapDiffeo e) := by
    have h := hiso.mapDiffeo e
    rwa [show (L.mapDiffeo e.symm).mapDiffeo e = L from
      Knot.Link.ext fun i s => e.apply_symm_apply _] at h
  obtain ⟨ψ, -, -, hψ⟩ := hiso'.exists_diffeomorph_family_sphere
  set F : N.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := e.trans (ψ 1).symm
  have hF : ∀ i s, F (L' i s) = L i s := fun i s => by
    show (ψ 1).symm (e (L' i s)) = L i s
    rw [show e (L' i s) = ψ 1 (L i s) from (hψ i s).symm, (ψ 1).symm_apply_apply]
  have hr : ∀ i, range (L i) = F '' range (L' i) := fun i => by
    rw [← range_comp]
    exact congrArg range (funext fun s => (hF i s).symm)
  have hlev : ∀ {c : Circle → X}, range (level (F ∘ C) ∘ c) = F '' range (level C ∘ c) :=
    fun {c} => range_comp F (level C ∘ c)
  have hFd : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) F x) := fun x =>
    (F.mfderivToContinuousLinearEquiv (by simp) x).injective
  obtain ⟨oX', hsys'⟩ := hsys.exists_map_diffeomorph F (Manifold.sphereOrientation 3)
  refine ⟨g, F '' _, F '' _, X, tX, cX, mX, oX', F ∘ C, α, β, w, _,
    T.map F F.contMDiff F.injective hFd, a, θ, ε, hsys', hdiag.map_homeomorph F.toHomeomorph hF,
    fun i => ?_, ?_, hε, hε1, fun i => congrArg F (hwl i), fun i s u h => ?_, fun i => ?_,
    fun i s u hs hu h => ?_⟩
  · rw [hr]
    exact ⟨mem_image_of_mem _ (hmem i).1, mem_image_of_mem _ (hmem i).2⟩
  · have h := Manifold3.IsAdmissibleDiagram.image F.toHomeomorph.isEmbedding
      (hadm fun u => ?_)
    · rwa [← range_comp, image_inter F.toHomeomorph.injective] at h
    have h := (Diag.isNull_sphere_three (u.comp ⟨e.symm, e.symm.contMDiff.continuous⟩)).comp
      ⟨e, e.contMDiff.continuous⟩
    rwa [show (u.comp ⟨e.symm, e.symm.contMDiff.continuous⟩).comp ⟨e, e.contMDiff.continuous⟩ = u
      from ContinuousMap.ext fun x => congrArg u (e.symm_apply_apply x)] at h
  · have hx := apply_mem_frontier_linkBody hφ (hfeet i s u h)
    rw [frontier_eq_closure_inter_closure, (isCompact_linkBody hφ).isClosed.closure_eq,
      ← hsys.range_eq] at hx
    obtain ⟨x, hx⟩ := hx
    exact ⟨x, congrArg F hx⟩
  · obtain ⟨k, hk, hk'⟩ := hmer i
    refine ⟨k, ?_, fun k' h => ?_⟩
    · rw [hlev, hk, ← range_comp]
      rfl
    · rw [hlev, T.boundaryTorus_map]
      exact disjoint_image_of_injective F.injective (hk' k' h)
  · obtain ⟨k, hk⟩ := mem_iUnion.1 h
    rw [hlev] at hk
    exact hβ i s u hs hu (mem_iUnion.2 ⟨k, (F.injective.mem_set_image).1 hk⟩)

/-- **Every link in the three-sphere has an admissible diagram** with one pair of basepoints on
every component and a complex structure on its surface. -/
theorem exists_admissible_linkDiagram {l : ℕ}
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l) (hl : 1 ≤ l) :
    ∃ (g : ℕ) (H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (α β : Fin (g + l - 1) → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (w z : Fin l → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Manifold3.IsLinkDiagram g l H₁ H₂ α β w z L ∧
      (∀ i, w i ∈ range (L i) ∧ z i ∈ range (L i)) ∧
      Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) α β (range w) ∧
      ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S)
        (_ : IsManifold 𝓘(ℂ) ω S) (ι : S → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        HeegaardFloer.IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) g l H₁ H₂ α β w
          ι := by
  obtain ⟨g, H₁, H₂, X, tX, cX, mX, oX, C, α, β, w, L', T, a, θ, ε, hsys, hdiag, hmem, hadm, -⟩ :=
    exists_tubeDiagram L hl
  have : CompactSpace X := hsys.isOfType.compactSpace
  have : T2Space X := hsys.isOfType.t2Space
  obtain ⟨S, tS, cS, rS, hT, hne, hcpt, hconn, oS, Φ, hoS, -, hΦ, -⟩ :=
    Diag.exists_generic_complexStructure hsys.isOfType oX (finite_empty (α := X))
  exact ⟨g, H₁, H₂, _, _, _, _, hdiag, hmem, hadm, S, tS, cS, inferInstance, _,
    hsys.isComplexHeegaardDiagram hoS hΦ⟩

end FloerAnalysis.Link
