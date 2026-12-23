/-
Tests for the chain maps of moves and their composites.
-/
import Canon.FloerAnalysis.Naturality.ChainSystem
import Canon.FloerAnalysis.Naturality.Deformation.Sanity
import Canon.Lemmas.FloerTheory.Naturality.ContinuationGenusZero
import Canon.FloerAnalysis.Naturality.Continuation.Sanity
import Canon.FloerAnalysis.Naturality.System.Sanity
import Canon.Lemmas.FloerTheory.GenusOneExample.Witnesses.BothLenses
import Canon.Lemmas.FloerTheory.GenusOneExample.Witnesses.Values
import Canon.Lemmas.FloerTheory.ChainSystemTests.HomogeneousPart
import Canon.Lemmas.FloerTheory.ChainSystemTests.VariableCommutes
import Canon.Lemmas.FloerTheory.StabilisedVertexValues
import Canon.Lemmas.FloerTheory.Naturality.StabilisationEdge
import Canon.Lemmas.FloerTheory.Naturality.System.TurnedEnd
import Canon.Lemmas.FloerTheory.TriangleChainMaps.GenusZero
import Canon.Lemmas.HeegaardFloer.GenericPathIntersection
import Canon.Lemmas.HeegaardFloer.GenusZeroVertex
import Canon.Lemmas.FloerAnalysis.Flavours.LevelExact
import Canon.Lemmas.FloerAnalysis.SpinClass.SphereVectorField
import Canon.Lemmas.FloerAnalysis.TRI.FamilyTaming
import Canon.Lemmas.FurtherNotions.SignedEdges.GenericConstant
import Canon.Models.FloerApplications.ContactIndependence.SphereStabilisation
import Canon.Models.FurtherNotions.GenusOneTriangles.ChainMaps
import Canon.Models.FurtherNotions.GenusOneTriangles.Strips
import Canon.Models.FurtherNotions.GenusOneTriangles.Vertices
import Canon.Models.FurtherNotions.LensVertex
import Canon.Models.FurtherNotions.MovedPath
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram.Sanity
import Canon.FloerAnalysis.Naturality.TriangleStep.Sanity
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Tactic

/-!
# Tests for the system of Floer complexes

* The complex at a vertex has the Floer group of the vertex as homology.
* Equivariant homotopy is an equivalence of chain maps compatible with composition; homotopic
  maps induce one map of homology; on a complex of two elements whose differential is the
  variable the identity is homotopic to zero but not equivariantly.
* Equivariant chain maps, homotopies and homotopy inverses are those of Mathlib's complexes of
  modules over `R[X]`; between complexes graded modulo `d` a homotopy can be chosen of degree one.
* The identity is assigned to the move of a vertex to itself and induces its map; chain maps of
  the moves by identification and of changes of analytic data induce the maps of Floer groups of
  these moves.
* The maps assigned to moves and their composites are chain maps, and composites are nothing but
  composites of the moves; where the moves induce their isomorphisms, a composite induces on
  Floer groups an isomorphism compatible with the module of the manifold.
* On a diagram of genus one of the three-sphere with three crossings the differential has the
  coefficient one from one crossing to another and not backwards; the whole complex of the three
  crossings is that of the two lenses between them, of which one covers the basepoint.
* A disc of multiplicity one at the basepoint lowers the level by one.
* A coefficient that is not zero comes from a disc of Maslov index one, and the coefficients of
  `∂ ∂` count pairs of discs; the complexes of the flavours form the exact sequence
  `0 → CF⁻ → CF^∞ → CF⁺ → 0`.
* In genus zero the triangle maps are the maps homotopic to the identification of the generators,
  at level difference zero.
* On the torus one holomorphic triangle leads from the crossing of the standard circles to that of
  one of them with a finger of the other; it misses the basepoint, and the triangle maps of the
  finger moves are the maps that carry `[x, i]` to `[v, i]`.
* The triangle maps of a move are one class of maps up to homotopy.
* A stabilisation map of complexes keeps the lower handlebody near the basepoint; where the
  stretched path is that of the second vertex it is `[x, i] ↦ [x × {c}, i]`, for any number of
  generators.
* On the sphere two moves lead from the turned diagram of genus zero to the stabilisation of the
  diagram, and no single move does.
* The changes of path and of data and the triangle moves of the sphere have the identity and not
  zero as chain maps.
* A map homotopic to a continuation map is one, also where no family of structures counts it.
* On the three-sphere the identity is a continuation map of the vertices of genus zero and one,
  and `[x, i] ↦ [x × {c}, i]` is the one map of complexes of the stabilisation from the one to the
  other.
* Where the variable vanishes an acyclic complex is contractible; at a vertex of genus zero with a
  generator the identity is not homotopic to zero.
-/

namespace FloerAnalysis.ChainSystemSanity

open HeegaardFloer
open scoped Manifold ContDiff Polynomial

section Algebra

variable {R M M' M'' : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M'] [AddCommGroup M''] [Module R M''] {U δ : Module.End R M} {U' δ' : Module.End R M'}
  {U'' δ'' : Module.End R M''} {φ ψ χ : M →ₗ[R] M'}

/-- An equivariant chain map is homotopic to itself. -/
theorem homotopic_refl (h : IsEquivariantChainMap U δ U' δ' φ) :
    AreEquivariantlyHomotopic U δ U' δ' φ φ :=
  ⟨h, h, 0, by simp, by simp⟩

/-- The identity is an equivariant chain map. -/
theorem isEquivariantChainMap_id (U δ : Module.End R M) :
    IsEquivariantChainMap U δ U δ LinearMap.id :=
  ⟨rfl, rfl⟩

/-- Equivariant chain maps compose. -/
theorem isEquivariantChainMap_comp {ξ : M' →ₗ[R] M''} (h : IsEquivariantChainMap U δ U' δ' φ)
    (h' : IsEquivariantChainMap U' δ' U'' δ'' ξ) :
    IsEquivariantChainMap U δ U'' δ'' (ξ ∘ₗ φ) :=
  ⟨by rw [LinearMap.comp_assoc, h.1, ← LinearMap.comp_assoc, h'.1, LinearMap.comp_assoc],
    by rw [LinearMap.comp_assoc, h.2, ← LinearMap.comp_assoc, h'.2, LinearMap.comp_assoc]⟩

/-- Homotopy is symmetric. -/
theorem homotopic_symm (h : AreEquivariantlyHomotopic U δ U' δ' φ ψ) :
    AreEquivariantlyHomotopic U δ U' δ' ψ φ := by
  obtain ⟨h₁, h₂, H, hU, hH⟩ := h
  refine ⟨h₂, h₁, -H, by rw [LinearMap.neg_comp, LinearMap.comp_neg, hU], ?_⟩
  rw [LinearMap.neg_comp, LinearMap.comp_neg, ← neg_add, ← hH, neg_sub]

/-- Homotopy is transitive. -/
theorem homotopic_trans (h : AreEquivariantlyHomotopic U δ U' δ' φ ψ)
    (h' : AreEquivariantlyHomotopic U δ U' δ' ψ χ) :
    AreEquivariantlyHomotopic U δ U' δ' φ χ := by
  obtain ⟨h₁, -, H, hU, hH⟩ := h
  obtain ⟨-, h₂, H', hU', hH'⟩ := h'
  refine ⟨h₁, h₂, H + H', by rw [LinearMap.add_comp, LinearMap.comp_add, hU, hU'], ?_⟩
  rw [LinearMap.add_comp, LinearMap.comp_add,
    show φ - χ = (φ - ψ) + (ψ - χ) from (sub_add_sub_cancel φ ψ χ).symm, hH, hH']
  abel

/-- Composing with a chain map keeps homotopy. -/
theorem homotopic_comp {ξ : M' →ₗ[R] M''} (h : AreEquivariantlyHomotopic U δ U' δ' φ ψ)
    (h' : IsEquivariantChainMap U' δ' U'' δ'' ξ) :
    AreEquivariantlyHomotopic U δ U'' δ'' (ξ ∘ₗ φ) (ξ ∘ₗ ψ) := by
  obtain ⟨h₁, h₂, H, hU, hH⟩ := h
  refine ⟨isEquivariantChainMap_comp h₁ h', isEquivariantChainMap_comp h₂ h', ξ ∘ₗ H,
    by rw [LinearMap.comp_assoc, hU, ← LinearMap.comp_assoc, h'.1, LinearMap.comp_assoc], ?_⟩
  rw [← LinearMap.comp_sub, hH, LinearMap.comp_add, ← LinearMap.comp_assoc, h'.2,
    LinearMap.comp_assoc, LinearMap.comp_assoc]

/-- A chain map that goes first keeps homotopy. -/
theorem homotopic_precomp {ξ : M'' →ₗ[R] M} (h : AreEquivariantlyHomotopic U δ U' δ' φ ψ)
    (h' : IsEquivariantChainMap U'' δ'' U δ ξ) :
    AreEquivariantlyHomotopic U'' δ'' U' δ' (φ ∘ₗ ξ) (ψ ∘ₗ ξ) := by
  obtain ⟨h₁, h₂, H, hU, hH⟩ := h
  refine ⟨isEquivariantChainMap_comp h' h₁, isEquivariantChainMap_comp h' h₂, H ∘ₗ ξ,
    by rw [LinearMap.comp_assoc, h'.1, ← LinearMap.comp_assoc, hU, LinearMap.comp_assoc], ?_⟩
  rw [← LinearMap.sub_comp, hH, LinearMap.add_comp, LinearMap.comp_assoc, LinearMap.comp_assoc,
    LinearMap.comp_assoc, h'.2]

/-- An equivariant chain map as a map of modules over the polynomial ring. -/
noncomputable def asLinear (h : φ ∘ₗ U = U' ∘ₗ φ) :
    Module.AEval' U →ₗ[R[X]] Module.AEval' U' :=
  LinearMap.ofAEval _ ((Module.AEval'.of U').toLinearMap ∘ₗ φ) fun v => by
    change Module.AEval'.of U' (φ (U v)) = Polynomial.X • Module.AEval'.of U' (φ v)
    rw [Module.AEval'.X_smul_of]
    exact congrArg _ (LinearMap.congr_fun h v)

/-- An equivariant chain map carries stable cycles to stable cycles. -/
theorem mem_stableCycles_map (h : IsEquivariantChainMap U δ U' δ' φ) {v : M}
    (hv : Module.AEval'.of U v ∈ stableCycles U δ) :
    Module.AEval'.of U' (φ v) ∈ stableCycles U' δ' := by
  intro P
  rw [show Module.AEval'.of U' (φ v) = asLinear h.1 (Module.AEval'.of U v) from rfl, ← map_smul]
  change δ' (φ ((Module.AEval'.of U).symm (P • Module.AEval'.of U v))) = 0
  rw [← LinearMap.comp_apply, ← h.2, LinearMap.comp_apply, hv P, map_zero]

/-- Homotopic maps have one class at every stable cycle. -/
theorem cls_eq_of_homotopic (h : AreEquivariantlyHomotopic U δ U' δ' φ ψ) {v : M}
    (hv : Module.AEval'.of U v ∈ stableCycles U δ) :
    (Submodule.Quotient.mk (⟨_, mem_stableCycles_map h.1 hv⟩ : stableCycles U' δ') :
        polynomialHomology U' δ') = Submodule.Quotient.mk ⟨_, mem_stableCycles_map h.2.1 hv⟩ := by
  obtain ⟨-, -, H, -, hH⟩ := h
  refine (Submodule.Quotient.eq _).2 ?_
  change Module.AEval'.of U' (φ v) - Module.AEval'.of U' (ψ v) ∈
    Submodule.span R[X] (Module.AEval'.of U' '' (LinearMap.range δ' : Set M'))
  rw [← map_sub]
  refine Submodule.subset_span ⟨_, ⟨H v, ?_⟩, rfl⟩
  have h0 : δ v = 0 := by simpa using hv 1
  simpa [h0] using (LinearMap.congr_fun hH v).symm

/-- Non-example: on the complex with two basis elements whose differential is also the variable,
the identity is homotopic to zero by a map that does not commute with the variable, and by no
equivariant one. -/
theorem not_homotopic_id_zero :
    let e : Module.End (ZMod 2) (ZMod 2 × ZMod 2) :=
      LinearMap.inl (ZMod 2) (ZMod 2) (ZMod 2) ∘ₗ LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2)
    (∃ H : Module.End (ZMod 2) (ZMod 2 × ZMod 2),
        (1 : Module.End (ZMod 2) (ZMod 2 × ZMod 2)) - 0 = e ∘ₗ H + H ∘ₗ e) ∧
      ¬ AreEquivariantlyHomotopic e e e e (1 : Module.End (ZMod 2) (ZMod 2 × ZMod 2)) 0 := by
  refine ⟨⟨LinearMap.inr (ZMod 2) (ZMod 2) (ZMod 2) ∘ₗ
    LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2), ?_⟩, ?_⟩
  · refine LinearMap.ext fun ⟨a, b⟩ => ?_
    simp
  · rintro ⟨-, -, H, hU, hH⟩
    have := LinearMap.congr_fun hH (1, 1)
    have key : ∀ x : ZMod 2 × ZMod 2, x + x = 0 := by decide
    rw [hU] at this
    simp only [LinearMap.add_apply, Module.End.one_apply, sub_zero, key] at this
    simp at this

/-- Zero is no homotopy inverse of zero on a module without differential that is not zero. -/
theorem not_isEquivariantHomotopyInverse_zero :
    ¬ IsEquivariantHomotopyInverse (1 : Module.End (ZMod 2) (ZMod 2)) 0
      (1 : Module.End (ZMod 2) (ZMod 2)) 0 0 0 := by
  rintro ⟨-, -, ⟨-, -, H, -, hH⟩, -⟩
  simpa using LinearMap.congr_fun hH 1

/-- Non-example: a map of modules that commutes with the differentials but not with the variables
is no chain map. -/
theorem not_isEquivariantChainMap_id :
    ¬ IsEquivariantChainMap (1 : Module.End (ZMod 2) (ZMod 2)) 0
      (0 : Module.End (ZMod 2) (ZMod 2)) 0 LinearMap.id := by
  rintro ⟨h, -⟩
  simpa using LinearMap.congr_fun h 1

/-- Homotopy inverses are homotopy inverses of each other. -/
theorem isEquivariantHomotopyInverse_symm {ψ : M' →ₗ[R] M}
    (h : IsEquivariantHomotopyInverse U δ U' δ' φ ψ) :
    IsEquivariantHomotopyInverse U' δ' U δ ψ φ :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-- Two homotopy inverses of one map are homotopic. -/
theorem isEquivariantHomotopyInverse_unique {ξ ξ' : M' →ₗ[R] M}
    (h : IsEquivariantHomotopyInverse U δ U' δ' φ ξ)
    (h' : IsEquivariantHomotopyInverse U δ U' δ' φ ξ') :
    AreEquivariantlyHomotopic U' δ' U δ ξ ξ' := by
  have h₁ := homotopic_comp h'.2.2.2 h.2.1
  rw [LinearMap.comp_id, ← LinearMap.comp_assoc] at h₁
  obtain ⟨-, -, H, hU, hH⟩ := h.2.2.1
  refine homotopic_trans (homotopic_symm h₁)
    ⟨isEquivariantChainMap_comp h'.2.1 (isEquivariantChainMap_comp h.1 h.2.1), h'.2.1, H ∘ₗ ξ',
      ?_, ?_⟩
  · rw [LinearMap.comp_assoc, h'.2.1.1, ← LinearMap.comp_assoc, hU, LinearMap.comp_assoc]
  · calc (ξ ∘ₗ φ) ∘ₗ ξ' - ξ' = (ξ ∘ₗ φ - LinearMap.id) ∘ₗ ξ' := by
          rw [LinearMap.sub_comp, LinearMap.id_comp]
      _ = δ ∘ₗ (H ∘ₗ ξ') + (H ∘ₗ ξ') ∘ₗ δ' := by
          rw [hH, LinearMap.add_comp, LinearMap.comp_assoc, LinearMap.comp_assoc,
            LinearMap.comp_assoc, h'.2.1.2]

/-- Homotopy inverses compose, in the opposite order. -/
theorem isEquivariantHomotopyInverse_comp {ξ : M' →ₗ[R] M''} {g : M' →ₗ[R] M} {k : M'' →ₗ[R] M'}
    (h : IsEquivariantHomotopyInverse U δ U' δ' φ g)
    (h' : IsEquivariantHomotopyInverse U' δ' U'' δ'' ξ k) :
    IsEquivariantHomotopyInverse U δ U'' δ'' (ξ ∘ₗ φ) (g ∘ₗ k) := by
  obtain ⟨hφ, hg, hgφ, hφg⟩ := h
  obtain ⟨hξ, hk, ⟨-, -, H, hHU, hH⟩, ⟨-, -, -⟩⟩ := id h'
  refine ⟨isEquivariantChainMap_comp hφ hξ, isEquivariantChainMap_comp hk hg,
    homotopic_trans ⟨isEquivariantChainMap_comp (isEquivariantChainMap_comp hφ hξ)
      (isEquivariantChainMap_comp hk hg), isEquivariantChainMap_comp hφ hg,
      g ∘ₗ H ∘ₗ φ, ?_, ?_⟩ hgφ, ?_⟩
  · rw [LinearMap.comp_assoc, LinearMap.comp_assoc, hφ.1, ← LinearMap.comp_assoc φ U' H, hHU,
      LinearMap.comp_assoc φ H U', ← LinearMap.comp_assoc (H ∘ₗ φ) U' g, hg.1,
      LinearMap.comp_assoc]
  · calc (g ∘ₗ k) ∘ₗ ξ ∘ₗ φ - g ∘ₗ φ = g ∘ₗ (k ∘ₗ ξ - LinearMap.id) ∘ₗ φ := by
          simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.id_comp,
            LinearMap.comp_assoc]
      _ = δ ∘ₗ g ∘ₗ H ∘ₗ φ + (g ∘ₗ H ∘ₗ φ) ∘ₗ δ := by
          rw [hH]
          simp only [LinearMap.add_comp, LinearMap.comp_add, ← LinearMap.comp_assoc, hg.2]
          simp only [LinearMap.comp_assoc, hφ.2]
  · obtain ⟨-, -, H', hHU', hH'⟩ := hφg
    refine homotopic_trans ⟨isEquivariantChainMap_comp (isEquivariantChainMap_comp hk hg)
      (isEquivariantChainMap_comp hφ hξ), isEquivariantChainMap_comp hk hξ,
      ξ ∘ₗ H' ∘ₗ k, ?_, ?_⟩ h'.2.2.2
    · rw [LinearMap.comp_assoc, LinearMap.comp_assoc, hk.1, ← LinearMap.comp_assoc k U' H', hHU',
        LinearMap.comp_assoc k H' U', ← LinearMap.comp_assoc (H' ∘ₗ k) U' ξ, hξ.1,
        LinearMap.comp_assoc]
    · calc (ξ ∘ₗ φ) ∘ₗ g ∘ₗ k - ξ ∘ₗ k = ξ ∘ₗ (φ ∘ₗ g - LinearMap.id) ∘ₗ k := by
            simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.id_comp,
              LinearMap.comp_assoc]
        _ = δ'' ∘ₗ ξ ∘ₗ H' ∘ₗ k + (ξ ∘ₗ H' ∘ₗ k) ∘ₗ δ'' := by
            rw [hH']
            simp only [LinearMap.add_comp, LinearMap.comp_add, ← LinearMap.comp_assoc, hξ.2]
            simp only [LinearMap.comp_assoc, hk.2]

/-- A homotopy inverse takes the class of the image of a stable cycle back to the class; with
`cls_comp_homotopyInverse`, a map with a homotopy inverse is bijective on classes. -/
theorem cls_homotopyInverse_comp {ψ : M' →ₗ[R] M}
    (h : IsEquivariantHomotopyInverse U δ U' δ' φ ψ) {v : M}
    (hv : Module.AEval'.of U v ∈ stableCycles U δ) :
    (Submodule.Quotient.mk
        (⟨_, mem_stableCycles_map (isEquivariantChainMap_comp h.1 h.2.1) hv⟩ : stableCycles U δ) :
        polynomialHomology U δ) = Submodule.Quotient.mk ⟨_, hv⟩ :=
  cls_eq_of_homotopic h.2.2.1 hv

/-- The map takes the class of the image under a homotopy inverse back to the class. -/
theorem cls_comp_homotopyInverse {ψ : M' →ₗ[R] M}
    (h : IsEquivariantHomotopyInverse U δ U' δ' φ ψ) {v : M'}
    (hv : Module.AEval'.of U' v ∈ stableCycles U' δ') :
    (Submodule.Quotient.mk
        (⟨_, mem_stableCycles_map (isEquivariantChainMap_comp h.2.1 h.1) hv⟩ : stableCycles U' δ') :
        polynomialHomology U' δ') = Submodule.Quotient.mk ⟨_, hv⟩ :=
  cls_eq_of_homotopic h.2.2.2 hv

/-- Example: a complex with a summand `V → V` by the identity is homotopy equivalent to the rest,
the variable acting on all three copies of `V`, though the two complexes are not isomorphic by
these maps: the inclusion after the projection is not the identity. -/
theorem isEquivariantHomotopyInverse_projection {V : Type*} [AddCommGroup V] [Module R V]
    [Nontrivial V] (u : Module.End R V) :
    let δ₃ : Module.End R (V × V × V) :=
      LinearMap.inr R V (V × V) ∘ₗ LinearMap.inl R V V ∘ₗ LinearMap.fst R V (V × V)
    let p : V × V × V →ₗ[R] V := LinearMap.snd R V V ∘ₗ LinearMap.snd R V (V × V)
    let i : V →ₗ[R] V × V × V := LinearMap.inr R V (V × V) ∘ₗ LinearMap.inr R V V
    IsEquivariantHomotopyInverse (u.prodMap (u.prodMap u)) δ₃ u 0 p i ∧ i ∘ₗ p ≠ LinearMap.id := by
  intro δ₃ p i
  have hp : IsEquivariantChainMap (u.prodMap (u.prodMap u)) δ₃ u 0 p :=
    ⟨LinearMap.ext fun x => by simp [p], LinearMap.ext fun x => by simp [p, δ₃]⟩
  have hi : IsEquivariantChainMap u 0 (u.prodMap (u.prodMap u)) δ₃ i :=
    ⟨LinearMap.ext fun x => by simp [i], LinearMap.ext fun x => by simp [i, δ₃, Prod.ext_iff]⟩
  have hpi : p ∘ₗ i = LinearMap.id := LinearMap.ext fun x => by simp [p, i]
  refine ⟨⟨hp, hi, ⟨isEquivariantChainMap_comp hp hi, isEquivariantChainMap_id _ _,
    -(LinearMap.inl R V (V × V) ∘ₗ LinearMap.fst R V V ∘ₗ LinearMap.snd R V (V × V)), ?_, ?_⟩,
    hpi ▸ homotopic_refl (isEquivariantChainMap_id _ _)⟩, fun e => ?_⟩
  · exact LinearMap.ext fun x => by simp [Prod.ext_iff]
  · exact LinearMap.ext fun x => by simp [p, i, δ₃, Prod.ext_iff]
  · obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact hv (by simpa [p, i] using (congrArg Prod.fst (LinearMap.congr_fun e (v, 0, 0))).symm)

/-- Non-example: without differentials the inclusion of a summand has a left inverse, which is no
homotopy inverse. -/
theorem not_isEquivariantHomotopyInverse_inl :
    LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2) ∘ₗ LinearMap.inl (ZMod 2) (ZMod 2) (ZMod 2) =
        LinearMap.id ∧
      ¬ IsEquivariantHomotopyInverse (1 : Module.End (ZMod 2) (ZMod 2)) 0
        (1 : Module.End (ZMod 2) (ZMod 2 × ZMod 2)) 0
        (LinearMap.inl (ZMod 2) (ZMod 2) (ZMod 2)) (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2)) := by
  refine ⟨LinearMap.ext fun x => rfl, ?_⟩
  rintro ⟨-, -, -, -, -, H, -, hH⟩
  simpa using congrArg Prod.snd (LinearMap.congr_fun hH ((0 : ZMod 2), (1 : ZMod 2)))

/-- Example: on the acyclic complex with two basis elements and the variable zero the identity is
homotopic to zero, both terms `δ H` and `H δ` being needed. -/
theorem homotopic_id_zero_of_trivial_variable :
    let e : Module.End (ZMod 2) (ZMod 2 × ZMod 2) :=
      LinearMap.inl (ZMod 2) (ZMod 2) (ZMod 2) ∘ₗ LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2)
    AreEquivariantlyHomotopic 0 e 0 e (1 : Module.End (ZMod 2) (ZMod 2 × ZMod 2)) 0 := by
  refine ⟨⟨LinearMap.ext fun _ => rfl, LinearMap.ext fun _ => rfl⟩, ⟨by simp, by simp⟩,
    LinearMap.inr (ZMod 2) (ZMod 2) (ZMod 2) ∘ₗ LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2),
    by simp, ?_⟩
  refine LinearMap.ext fun ⟨a, b⟩ => ?_
  simp

/-- Non-example: from an acyclic complex to the same module without differential the identity
commutes with the variable and not with the differentials, so it is no chain map and is not
homotopic even to itself. -/
theorem not_chainMap_id_of_differential :
    let e : Module.End (ZMod 2) (ZMod 2 × ZMod 2) :=
      LinearMap.inl (ZMod 2) (ZMod 2) (ZMod 2) ∘ₗ LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2)
    ¬ IsEquivariantChainMap 0 e 0 0 (LinearMap.id : Module.End (ZMod 2) (ZMod 2 × ZMod 2)) ∧
      ¬ AreEquivariantlyHomotopic 0 e 0 0 (LinearMap.id : Module.End (ZMod 2) (ZMod 2 × ZMod 2))
        LinearMap.id := by
  intro e
  have h : ¬ IsEquivariantChainMap 0 e 0 0
      (LinearMap.id : Module.End (ZMod 2) (ZMod 2 × ZMod 2)) := fun h => by
    simpa [e] using congrArg Prod.fst (LinearMap.congr_fun h.2 ((0 : ZMod 2), (1 : ZMod 2)))
  exact ⟨h, fun h' => h h'.1⟩

/-- The identity is its own homotopy inverse. -/
theorem isEquivariantHomotopyInverse_id (U δ : Module.End R M) :
    IsEquivariantHomotopyInverse U δ U δ LinearMap.id LinearMap.id :=
  ⟨isEquivariantChainMap_id U δ, isEquivariantChainMap_id U δ,
    homotopic_refl (isEquivariantChainMap_id U δ), homotopic_refl (isEquivariantChainMap_id U δ)⟩

/-- With variable zero the acyclic complex of two integers is contractible: its identity is
homotopic to zero, and zero is a homotopy inverse of zero. -/
theorem contractible_int :
    let e : Module.End ℤ (ℤ × ℤ) := LinearMap.inl ℤ ℤ ℤ ∘ₗ LinearMap.snd ℤ ℤ ℤ
    AreEquivariantlyHomotopic 0 e 0 e (1 : Module.End ℤ (ℤ × ℤ)) 0 ∧
      IsEquivariantHomotopyInverse 0 e 0 e (0 : Module.End ℤ (ℤ × ℤ)) 0 := by
  intro e
  have h : AreEquivariantlyHomotopic 0 e 0 e (1 : Module.End ℤ (ℤ × ℤ)) 0 :=
    ⟨⟨by simp, rfl⟩, ⟨by simp, by simp⟩, LinearMap.inr ℤ ℤ ℤ ∘ₗ LinearMap.fst ℤ ℤ ℤ, by simp,
      LinearMap.ext fun v => by simp [e]⟩
  exact ⟨h, h.2.1, h.2.1, homotopic_symm h, homotopic_symm h⟩

/-- For complexes graded modulo `d` and maps of degree zero an equivariant homotopy can be chosen of
degree one. -/
theorem homotopic_iff_graded {d : ℕ} (𝒜 : ZMod d → Submodule R M) (ℬ : ZMod d → Submodule R M')
    [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℬ] (hU : ∀ i, ∀ v ∈ 𝒜 i, U v ∈ 𝒜 (i + -2))
    (hδ : ∀ i, ∀ v ∈ 𝒜 i, δ v ∈ 𝒜 (i + -1)) (hU' : ∀ i, ∀ v ∈ ℬ i, U' v ∈ ℬ (i + -2))
    (hδ' : ∀ i, ∀ v ∈ ℬ i, δ' v ∈ ℬ (i + -1)) (hφ : ∀ i, ∀ v ∈ 𝒜 i, φ v ∈ ℬ i)
    (hψ : ∀ i, ∀ v ∈ 𝒜 i, ψ v ∈ ℬ i) :
    AreEquivariantlyHomotopic U δ U' δ' φ ψ ↔
      IsEquivariantChainMap U δ U' δ' φ ∧ IsEquivariantChainMap U δ U' δ' ψ ∧
        ∃ H : M →ₗ[R] M', (∀ i, ∀ v ∈ 𝒜 i, H v ∈ ℬ (i + 1)) ∧ H ∘ₗ U = U' ∘ₗ H ∧
          φ - ψ = δ' ∘ₗ H + H ∘ₗ δ :=
  ⟨fun h => ⟨h.1, h.2.1, exists_homogeneous_homotopy hU hδ hU' hδ' hφ hψ h⟩,
    fun ⟨h, h', H, _, hH⟩ => ⟨h, h', H, hH⟩⟩

end Algebra

section Complexes

open CategoryTheory

universe u v

variable {R : Type u} {M M' : Type v} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M'] {U δ : Module.End R M} {U' δ' : Module.End R M'} {φ ψ : M →ₗ[R] M'}

/-- A differential that commutes with the variable as a complex of modules over `R[X]`. -/
noncomputable abbrev complex (h : δ ∘ₗ U = U ∘ₗ δ) (hδ : δ ∘ₗ δ = 0) :
    HomologicalComplex (ModuleCat R[X]) (ComplexShape.refl Unit) where
  X _ := ModuleCat.of R[X] (Module.AEval' U)
  d _ _ := ModuleCat.ofHom (asLinear h)
  shape _ _ h := (h rfl).elim
  d_comp_d' _ _ _ _ _ := ModuleCat.hom_ext (LinearMap.ext fun v => LinearMap.congr_fun hδ v)

variable {h : δ ∘ₗ U = U ∘ₗ δ} {hδ : δ ∘ₗ δ = 0} {h' : δ' ∘ₗ U' = U' ∘ₗ δ'} {hδ' : δ' ∘ₗ δ' = 0}

/-- An equivariant chain map as a map of complexes. -/
noncomputable def asHom (hφ : IsEquivariantChainMap U δ U' δ' φ) :
    complex h hδ ⟶ complex h' hδ' where
  f _ := ModuleCat.ofHom (asLinear hφ.1)
  comm' _ _ _ := ModuleCat.hom_ext (LinearMap.ext fun v => (LinearMap.congr_fun hφ.2 v).symm)

/-- A linear map over the polynomial ring is one that commutes with the variables. -/
theorem exists_asLinear (F : Module.AEval' U →ₗ[R[X]] Module.AEval' U') :
    ∃ (φ : M →ₗ[R] M') (hφ : φ ∘ₗ U = U' ∘ₗ φ), asLinear hφ = F := by
  refine ⟨(Module.AEval'.of U').symm.toLinearMap ∘ₗ F.restrictScalars R ∘ₗ
    (Module.AEval'.of U).toLinearMap, LinearMap.ext fun v => ?_, LinearMap.ext fun v => rfl⟩
  have := F.map_smul Polynomial.X (Module.AEval'.of U v)
  rw [Module.AEval'.X_smul_of] at this
  exact (congrArg (Module.AEval'.of U').symm this).trans (Module.AEval'.of_symm_X_smul _ _)

/-- Equivariant chain maps are the maps of complexes over the polynomial ring. -/
theorem bijective_asHom : Function.Bijective fun φ : {φ // IsEquivariantChainMap U δ U' δ' φ} =>
    (asHom φ.2 : complex h hδ ⟶ complex h' hδ') := by
  refine ⟨fun φ ψ e => Subtype.ext (LinearMap.ext fun v => ?_), fun F => ?_⟩
  · exact LinearMap.congr_fun (congrArg (fun g : complex h hδ ⟶ complex h' hδ' => (g.f ()).hom) e)
      (Module.AEval'.of U v)
  · obtain ⟨φ, hφ, e⟩ := exists_asLinear (U := U) (U' := U') (F.f ()).hom
    refine ⟨⟨φ, hφ, LinearMap.ext fun v => ?_⟩, HomologicalComplex.hom_ext _ _ fun _ =>
      ModuleCat.hom_ext e⟩
    have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (F.comm () ())) v
    have h2 : (F.f ()).hom v = φ v := (LinearMap.congr_fun e v).symm
    have h3 : (F.f ()).hom (δ v) = φ (δ v) := (LinearMap.congr_fun e (δ v)).symm
    exact (h3.symm.trans h1.symm).trans (congrArg δ' h2)

/-- Equivariant homotopy is homotopy of these maps of complexes. -/
theorem homotopic_iff_homotopy (hφ : IsEquivariantChainMap U δ U' δ' φ)
    (hψ : IsEquivariantChainMap U δ U' δ' ψ) :
    AreEquivariantlyHomotopic U δ U' δ' φ ψ ↔
      Nonempty (Homotopy (asHom hφ : complex h hδ ⟶ complex h' hδ') (asHom hψ)) := by
  constructor
  · rintro ⟨-, -, H, hH, e⟩
    refine ⟨⟨fun _ _ => ModuleCat.ofHom (asLinear hH), fun _ _ hr => (hr rfl).elim, fun _ => ?_⟩⟩
    rw [dNext_eq _ (i' := ()) rfl, prevD_eq _ (j' := ()) rfl]
    refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    have h1 := LinearMap.congr_fun e v
    refine (sub_eq_iff_eq_add.1 h1).trans ?_
    exact congrArg (· + ψ v) (add_comm _ _)
  · rintro ⟨H⟩
    obtain ⟨K, hK, e⟩ := exists_asLinear (U := U) (U' := U') (H.hom () ()).hom
    refine ⟨hφ, hψ, K, hK, LinearMap.ext fun v => sub_eq_iff_eq_add.2 ?_⟩
    have h1 := H.comm ()
    rw [dNext_eq _ (i' := ()) rfl, prevD_eq _ (j' := ()) rfl,
      show H.hom () () = ModuleCat.ofHom (asLinear hK) from ModuleCat.hom_ext e.symm] at h1
    refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h1) v).trans ?_
    exact congrArg (· + ψ v) (add_comm _ _)

/-- Homotopy inverses are those of homotopy equivalences of complexes. -/
theorem isEquivariantHomotopyInverse_iff {ξ : M' →ₗ[R] M} (hφ : IsEquivariantChainMap U δ U' δ' φ)
    (hξ : IsEquivariantChainMap U' δ' U δ ξ) :
    IsEquivariantHomotopyInverse U δ U' δ' φ ξ ↔
      ∃ e : HomotopyEquiv (complex h hδ) (complex h' hδ'), e.hom = asHom hφ ∧ e.inv = asHom hξ := by
  have h1 := homotopic_iff_homotopy (h := h) (hδ := hδ) (h' := h) (hδ' := hδ)
    (isEquivariantChainMap_comp hφ hξ) (isEquivariantChainMap_id U δ)
  have h2 := homotopic_iff_homotopy (h := h') (hδ := hδ') (h' := h') (hδ' := hδ')
    (isEquivariantChainMap_comp hξ hφ) (isEquivariantChainMap_id U' δ')
  constructor
  · rintro ⟨-, -, a, b⟩
    exact ⟨⟨asHom hφ, asHom hξ, (h1.1 a).some, (h2.1 b).some⟩, rfl, rfl⟩
  · rintro ⟨⟨f, g, a, b⟩, rfl, rfl⟩
    exact ⟨hφ, hξ, h1.2 ⟨a⟩, h2.2 ⟨b⟩⟩

end Complexes

namespace FlavourLevels

variable {R G : Type*} [CommRing R] {L L' : Set ℤ} {c : G → G → ℤ → R}

variable (R G) in
open Classical in
/-- The map that sends `[x, i]` to `[x, i + e]`, or to zero when that is no level of the target. -/
private noncomputable def levelShift (e : ℤ) (L L' : Set ℤ) : (G × L →₀ R) →ₗ[R] (G × L' →₀ R) :=
  Finsupp.linearCombination R fun p : G × L =>
    if h : (p.2 : ℤ) + e ∈ L' then Finsupp.single (p.1, ⟨(p.2 : ℤ) + e, h⟩) 1 else 0

open Classical in
/-- A coordinate of a shifted chain. -/
private theorem levelShift_apply (e : ℤ) (v : G × L →₀ R) (x : G) (k : L') :
    levelShift R G e L L' v (x, k) =
      if h : (k : ℤ) - e ∈ L then v (x, ⟨(k : ℤ) - e, h⟩) else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]; split_ifs <;> simp
  | single p r =>
    obtain ⟨u, i⟩ := p
    simp only [levelShift, Finsupp.linearCombination_single]
    by_cases he : (i : ℤ) + e = k
    · have hk : (k : ℤ) - e ∈ L := by rw [← he, add_sub_cancel_right]; exact i.2
      have hi : (i : ℤ) + e ∈ L' := he ▸ k.2
      have e₁ : (⟨(i : ℤ) + e, hi⟩ : L') = k := Subtype.ext he
      have e₂ : (⟨(k : ℤ) - e, hk⟩ : L) = i := Subtype.ext (show (k : ℤ) - e = i by omega)
      rw [dif_pos hi, dif_pos hk, e₁, e₂, Finsupp.smul_single, smul_eq_mul, mul_one]
      simp [Finsupp.single_apply]
    · have hL : (if h : (k : ℤ) - e ∈ L then Finsupp.single (u, i) r (x, ⟨(k : ℤ) - e, h⟩)
          else 0) = 0 := by
        split_ifs with h
        · refine Finsupp.single_eq_of_ne fun h' => he ?_
          have : (k : ℤ) - e = i := congrArg (fun p : G × L => (p.2 : ℤ)) h'
          omega
        · rfl
      rw [hL]
      split_ifs with h
      · rw [Finsupp.smul_single, Finsupp.single_eq_of_ne]
        exact fun h' => he (congrArg (fun p : G × L' => (p.2 : ℤ)) h').symm
      · simp

/-- `U` is the shift by minus one. -/
private theorem lowerLevel_eq : lowerLevel R G L = levelShift R G (-1) L L := by
  refine Finsupp.lhom_ext fun p r => ?_
  simp only [lowerLevel, levelShift, Finsupp.linearCombination_single]
  by_cases h : (p.2 : ℤ) - 1 ∈ L
  · rw [dif_pos h, dif_pos (show (p.2 : ℤ) + -1 ∈ L by rwa [← sub_eq_add_neg])]
    rfl
  · rw [dif_neg h, dif_neg (show (p.2 : ℤ) + -1 ∉ L by rwa [← sub_eq_add_neg])]

/-- A coordinate of the differential on a generator. -/
private theorem levelDifferential_single_apply [Finite G]
    (hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite) (x : G) (i : L) (r : R)
    (y : G) (k : L) :
    levelDifferential c L (Finsupp.single (x, i) r) (y, k) = r * c x y ((i : ℤ) - k) := by
  have hs : (Function.support fun p : G × L =>
      Finsupp.single p (c x p.1 ((i : ℤ) - p.2))).Finite := by
    refine Set.Finite.subset ((((Set.finite_univ (α := G)).prod
      (Set.finite_iUnion fun y => hfin x y i i.2))).preimage
        (f := fun p : G × L => (p.1, (p.2 : ℤ))) ?_) fun p hp =>
      ⟨trivial, Set.mem_iUnion.2 ⟨p.1, p.2.2, fun e => hp (by simp [e])⟩⟩
    exact fun p _ q _ e => Prod.ext (congrArg Prod.fst e :) (Subtype.ext (congrArg Prod.snd e :))
  simp only [levelDifferential, Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul]
  congr 1
  have := (Finsupp.applyAddHom (y, k)).map_finsum hs
  simp only [Finsupp.applyAddHom_apply] at this
  rw [this, finsum_eq_single _ (y, k) fun p hp => Finsupp.single_eq_of_ne hp.symm,
    Finsupp.single_eq_same]

/-- Finitely many multiplicities make the sums of the differential finite on any levels. -/
private theorem finite_of_finite (hf : ∀ x y, {n | c x y n ≠ 0}.Finite) (L : Set ℤ) (x y : G)
    (i : ℤ) : {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite :=
  ((hf x y).image fun n => i - n).subset fun k hk => ⟨i - k, hk.2, sub_sub_cancel _ _⟩

/-- On levels bounded below the sums of the differential are finite. -/
private theorem finite_of_bddBelow (hneg : ∀ x y n, n < 0 → c x y n = 0) (hL : BddBelow L)
    (x y : G) (i : ℤ) : {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite := by
  obtain ⟨m, hm⟩ := hL
  refine (Set.finite_Icc m i).subset fun k hk => ⟨hm hk.1, ?_⟩
  by_contra h
  have hlt : i - k < 0 := by omega
  exact hk.2 (hneg x y _ hlt)

open Classical in
/-- A shift is a chain map when no arrow runs from a discarded level to a kept one. -/
private theorem levelShift_levelDifferential [Finite G]
    (hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite)
    (hfin' : ∀ x y, ∀ i ∈ L', {k | k ∈ L' ∧ c x y (i - k) ≠ 0}.Finite)
    (hneg : ∀ x y n, n < 0 → c x y n = 0) (e : ℤ)
    (hL : ∀ i ∈ L, ∀ k ∈ L', (k - e ∈ L ↔ i + e ∈ L') ∨ i + e < k) (v : G × L →₀ R) :
    levelShift R G e L L' (levelDifferential c L v) =
      levelDifferential c L' (levelShift R G e L L' v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    obtain ⟨x, i⟩ := p
    refine Finsupp.ext fun q => ?_
    obtain ⟨y, k⟩ := q
    have hS : levelShift R G e L L' (Finsupp.single (x, i) r) =
        if h : (i : ℤ) + e ∈ L' then Finsupp.single (x, ⟨(i : ℤ) + e, h⟩) r else 0 := by
      simp only [levelShift, Finsupp.linearCombination_single]
      split_ifs <;> simp
    rw [levelShift_apply, hS]
    by_cases hk : (k : ℤ) - e ∈ L
    · by_cases hi : (i : ℤ) + e ∈ L'
      · rw [dif_pos hk, dif_pos hi, levelDifferential_single_apply hfin,
          levelDifferential_single_apply hfin']
        have h0 : (i : ℤ) - ((k : ℤ) - e) = (i : ℤ) + e - k := by ring
        change r * c x y ((i : ℤ) - ((k : ℤ) - e)) = r * c x y ((i : ℤ) + e - k)
        rw [h0]
      · rw [dif_pos hk, dif_neg hi, map_zero, Finsupp.zero_apply,
          levelDifferential_single_apply hfin]
        have hlt : (i : ℤ) + e < k :=
          (hL i i.2 k k.2).resolve_left fun h => hi (h.1 hk)
        have h0 : c x y ((i : ℤ) - ((k : ℤ) - e)) = 0 := hneg x y _ (by omega)
        change r * c x y ((i : ℤ) - ((k : ℤ) - e)) = 0
        rw [h0, mul_zero]
    · by_cases hi : (i : ℤ) + e ∈ L'
      · rw [dif_neg hk, dif_pos hi, levelDifferential_single_apply hfin']
        have hlt : (i : ℤ) + e < k :=
          (hL i i.2 k k.2).resolve_left fun h => hk (h.2 hi)
        have h0 : c x y ((i : ℤ) + e - k) = 0 := hneg x y _ (by omega)
        change 0 = r * c x y ((i : ℤ) + e - k)
        rw [h0, mul_zero]
      · rw [dif_neg hk, dif_neg hi, map_zero, Finsupp.zero_apply]

end FlavourLevels

section Vertices

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}

/-- The homology of the complex at a vertex is its Floer group. -/
theorem floerGroup_eq (n : FloerVertex X f s) :
    n.floerGroup = polynomialHomology n.chainU n.chainDifferential :=
  rfl

/-- Values: the variable lowers the level by one, and kills the lowest level of a flavour that has
one. -/
theorem chainU_single (n : FloerVertex X f s) (x : n.diagram.spinGenerators s) (i : f.levels) :
    (∀ j : f.levels, (j : ℤ) = i - 1 →
        n.chainU (Finsupp.single (x, i) 1) = Finsupp.single (x, j) 1) ∧
      ((i : ℤ) - 1 ∉ f.levels → n.chainU (Finsupp.single (x, i) 1) = 0) :=
  ⟨fun j hj => FlavourSanity.lowerLevel_single x i j hj,
    fun h => FlavourSanity.lowerLevel_single_eq_zero x i h 1⟩

/-- Values: the differential does not raise the level, as holomorphic discs meet the basepoint
non-negatively. -/
theorem chainDifferential_apply_eq_zero (n : FloerVertex X f s)
    (x y : n.diagram.spinGenerators s) (i j : f.levels) (hij : (i : ℤ) < j) :
    let v : n.diagram.spinGenerators s × f.levels →₀ ZMod 2 :=
      n.chainDifferential (Finsupp.single (x, i) 1)
    v (y, j) = 0 := by
  change (levelDifferential _ f.levels (Finsupp.single (x, i) (1 : ZMod 2))) (y, j) = 0
  rw [levelDifferential, Finsupp.linearCombination_single, one_smul]
  refine finsum_induction (p := fun v : n.diagram.spinGenerators s × f.levels →₀ ZMod 2 =>
    v (y, j) = 0) rfl (fun u v hu hv => by simp [hu, hv]) fun p => ?_
  by_cases h : p = (y, j)
  · subst h
    rw [Finsupp.single_eq_same, levelCount, if_pos (by show (i : ℤ) - j < 0; omega)]
  · exact Finsupp.single_eq_of_ne (Ne.symm h)

/-- Value: in genus zero the differential vanishes, in every flavour. -/
theorem chainDifferential_eq_zero_of_genus_zero (n : FloerVertex X f s)
    (hn : n.diagram.genus = 0) : n.chainDifferential = 0 :=
  SphereDiagram.levelDifferential_levelCount_eq_zero n.diagram hn n.path _ f.levels

/-- Formula: where the sums are finite, the coefficient of `∂ [x, i]` at `[y, j]` is the count of
index one discs from `x` to `y` of multiplicity `i - j`. -/
theorem chainDifferential_single_apply (n : FloerVertex X f s)
    (hfin : ∀ x y : n.diagram.spinGenerators s, ∀ i ∈ f.levels, {k | k ∈ f.levels ∧
      levelCount SymmetricProductSpace.mk (Set.range ∘ n.diagram.lower)
        (Set.range ∘ n.diagram.upper) n.diagram.basepoint n.path x.1.1 y.1.1 (i - k) ≠ 0}.Finite)
    (x y : n.diagram.spinGenerators s) (i j : f.levels) :
    (show n.diagram.spinGenerators s × f.levels →₀ ZMod 2 from
        n.chainDifferential (Finsupp.single (x, i) 1)) (y, j) =
      levelCount SymmetricProductSpace.mk (Set.range ∘ n.diagram.lower)
        (Set.range ∘ n.diagram.upper) n.diagram.basepoint n.path x.1.1 y.1.1 ((i : ℤ) - j) := by
  have := AnalyticDiagramSanity.finite_generator n.diagram
  exact (FlavourLevels.levelDifferential_single_apply hfin x i 1 y j).trans (one_mul _)

/-- The number modulo two of the index one discs from `x` to `y` of multiplicity `k`. -/
noncomputable abbrev discCount (n : FloerVertex X f s) (x y : n.diagram.spinGenerators s) (k : ℤ) :
    ZMod 2 :=
  levelCount SymmetricProductSpace.mk (Set.range ∘ n.diagram.lower) (Set.range ∘ n.diagram.upper)
    n.diagram.basepoint n.path x.1.1 y.1.1 k

/-- The sums of the differential are finite. -/
abbrev HasFiniteSums (n : FloerVertex X f s) : Prop :=
  ∀ x y : n.diagram.spinGenerators s, ∀ i ∈ f.levels,
    {k | k ∈ f.levels ∧ discCount n x y (i - k) ≠ 0}.Finite

/-- Only if there is a holomorphic disc from `x` to `y` in a class of Maslov index one, with the
multiplicity `i - j` at the basepoint, does `[y, j]` occur in `∂ [x, i]`. -/
theorem exists_disc_of_chainDifferential_ne_zero (n : FloerVertex X f s) (hfin : HasFiniteSums n)
    (x y : n.diagram.spinGenerators s) (i j : f.levels)
    (h : (show n.diagram.spinGenerators s × f.levels →₀ ZMod 2 from
      n.chainDifferential (Finsupp.single (x, i) 1)) (y, j) ≠ 0) :
    ∃ φ : WhitneyClass (torus (Set.range ∘ n.diagram.lower)) (torus (Set.range ∘ n.diagram.upper))
        x.1.1 y.1.1,
      IsMaslovIndex (Set.range ∘ n.diagram.lower) (Set.range ∘ n.diagram.upper) φ 1 ∧
      IsClassMultiplicity (Set.range ∘ n.diagram.lower) (Set.range ∘ n.diagram.upper)
        n.diagram.basepoint φ ((i : ℤ) - j) ∧
      (moduliSpace 𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ) n.path
        (torus (Set.range ∘ n.diagram.lower)) (torus (Set.range ∘ n.diagram.upper))
        x.1.1 y.1.1 φ).Nonempty := by
  have := AnalyticDiagramSanity.finite_generator n.diagram
  have h' := fun h0 => h ((FlavourLevels.levelDifferential_single_apply hfin x i 1 y j).trans
    ((one_mul _).trans h0))
  rw [discCount, levelCount] at h'
  split_ifs at h' with hn
  · exact absurd rfl h'
  obtain ⟨φ, hφ⟩ := not_forall.1 fun h0 => h' (finsum_eq_zero_of_forall_eq_zero h0)
  split_ifs at hφ with hc
  · refine ⟨φ, hc.1, (hc.2.2 _).2 rfl, ?_⟩
    by_contra hne
    have he : unparametrizedModuli 𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ) n.path
        (torus (Set.range ∘ n.diagram.lower)) (torus (Set.range ∘ n.diagram.upper))
        x.1.1 y.1.1 φ = ∅ :=
      Set.eq_empty_of_forall_notMem fun O ⟨u, hu, _⟩ => hne ⟨u, hu⟩
    exact hφ ((congrArg (fun S => ((Set.ncard S : ℕ) : ZMod 2)) he).trans (by simp))
  · exact absurd rfl hφ

/-- Formula: the coefficient of `∂ ∂ [x, i]` at `[w, k]` is the number of broken discs, pairs of a
disc from `x` to `y` and one from `y` to `w` with multiplicities `i - j` and `j - k`. -/
theorem chainDifferential_comp_self_apply (n : FloerVertex X f s) (hfin : HasFiniteSums n)
    (x w : n.diagram.spinGenerators s) (i k : f.levels) :
    (show n.diagram.spinGenerators s × f.levels →₀ ZMod 2 from
        n.chainDifferential (n.chainDifferential (Finsupp.single (x, i) 1))) (w, k) =
      ∑ᶠ p : n.diagram.spinGenerators s × f.levels,
        discCount n x p.1 (i - p.2) * discCount n p.1 w (p.2 - k) := by
  have := AnalyticDiagramSanity.finite_generator n.diagram
  let c : n.diagram.spinGenerators s → n.diagram.spinGenerators s → ℤ → ZMod 2 := fun x y =>
    levelCount SymmetricProductSpace.mk (Set.range ∘ n.diagram.lower)
      (Set.range ∘ n.diagram.upper) n.diagram.basepoint n.path x.1.1 y.1.1
  have h1 : ∀ (x y : n.diagram.spinGenerators s) (i k : f.levels) (r : ZMod 2),
      levelDifferential c f.levels (Finsupp.single (x, i) r) (y, k) = r * c x y ((i : ℤ) - k) :=
    fun x y i k r => FlavourLevels.levelDifferential_single_apply hfin x i r y k
  set v : n.diagram.spinGenerators s × f.levels →₀ ZMod 2 :=
    levelDifferential c f.levels (Finsupp.single (x, i) 1) with hv
  change levelDifferential c f.levels v (w, k) =
    ∑ᶠ p : n.diagram.spinGenerators s × f.levels, c x p.1 ((i : ℤ) - p.2) * c p.1 w ((p.2 : ℤ) - k)
  have hvp : ∀ p, v p = c x p.1 ((i : ℤ) - p.2) := fun p => (h1 x p.1 i p.2 1).trans (one_mul _)
  conv_lhs => rw [← Finsupp.sum_single v, map_finsuppSum, Finsupp.sum, Finsupp.finsetSum_apply]
  rw [finsum_eq_sum_of_support_subset (s := v.support)]
  · exact Finset.sum_congr rfl fun p _ => (h1 p.1 w p.2 k _).trans (by rw [hvp])
  · exact fun p hp => Finsupp.mem_support_iff.2 fun h0 => hp (by simp only [← hvp, h0, zero_mul])

/-- The sums of the differential are finite on levels bounded below, in the hat and plus flavours
as there are finitely many generators and no negative multiplicities. -/
theorem finite_sums_of_bddBelow (n : FloerVertex X f s) (hf : BddBelow f.levels)
    (x y : n.diagram.spinGenerators s) (i : ℤ) :
    {k | k ∈ f.levels ∧ levelCount SymmetricProductSpace.mk (Set.range ∘ n.diagram.lower)
      (Set.range ∘ n.diagram.upper) n.diagram.basepoint n.path x.1.1 y.1.1 (i - k) ≠ 0}.Finite :=
  FlavourLevels.finite_of_bddBelow
    (c := fun x y : n.diagram.spinGenerators s => levelCount SymmetricProductSpace.mk
      (Set.range ∘ n.diagram.lower) (Set.range ∘ n.diagram.upper) n.diagram.basepoint n.path
      x.1.1 y.1.1)
    (fun _ _ _ h => by rw [levelCount, if_pos h]) hf x y i

/-- The differential commutes with the variable, `U ∂ = ∂ U`, wherever its sums are finite. -/
theorem chainU_comp_chainDifferential (n : FloerVertex X f s)
    (hfin : ∀ x y : n.diagram.spinGenerators s, ∀ i ∈ f.levels, {k | k ∈ f.levels ∧
      levelCount SymmetricProductSpace.mk (Set.range ∘ n.diagram.lower)
        (Set.range ∘ n.diagram.upper) n.diagram.basepoint n.path x.1.1 y.1.1 (i - k) ≠ 0}.Finite) :
    n.chainU ∘ₗ n.chainDifferential = n.chainDifferential ∘ₗ n.chainU := by
  have := AnalyticDiagramSanity.finite_generator n.diagram
  have hL : ∀ i ∈ f.levels, ∀ k ∈ f.levels,
      (k - (-1 : ℤ) ∈ f.levels ↔ i + (-1 : ℤ) ∈ f.levels) ∨ i + (-1 : ℤ) < k := by
    intro i hi k hk
    rcases f.levels_eq with e | e | e | e <;> simp [e] at hi hk ⊢ <;> omega
  have key : ∀ v : n.diagram.spinGenerators s × f.levels →₀ ZMod 2,
      lowerLevel (ZMod 2) (n.diagram.spinGenerators s) f.levels
          (levelDifferential (fun x y : n.diagram.spinGenerators s =>
            levelCount SymmetricProductSpace.mk (Set.range ∘ n.diagram.lower)
              (Set.range ∘ n.diagram.upper) n.diagram.basepoint n.path x.1.1 y.1.1) f.levels v) =
        levelDifferential (fun x y : n.diagram.spinGenerators s =>
            levelCount SymmetricProductSpace.mk (Set.range ∘ n.diagram.lower)
              (Set.range ∘ n.diagram.upper) n.diagram.basepoint n.path x.1.1 y.1.1) f.levels
          (lowerLevel (ZMod 2) (n.diagram.spinGenerators s) f.levels v) := by
    intro v
    rw [FlavourLevels.lowerLevel_eq]
    exact FlavourLevels.levelShift_levelDifferential hfin hfin
      (fun _ _ _ h => by rw [levelCount, if_pos h]) (-1) hL v
  exact LinearMap.ext key

/-- On levels bounded below, those of the hat and plus flavours, the differential commutes with
the variable at every vertex. -/
theorem chainU_comp_chainDifferential_of_bddBelow (n : FloerVertex X f s) (hf : BddBelow f.levels) :
    n.chainU ∘ₗ n.chainDifferential = n.chainDifferential ∘ₗ n.chainU :=
  FloerTheory.ChainSystemTests.chainU_comm_of_bddBelow n hf

/-- The vertex of the flavour `g` on the diagram and the path of another one. -/
abbrev withFlavour (n : FloerVertex X f s) (g : Flavour) (hg : n.diagram.IsAdmissibleFor g s) :
    FloerVertex X g s :=
  ⟨n.diagram, n.path, n.inclusion_basepoint, hg, n.mem_generic⟩

/-- Lemma 4.4 and Theorem 4.15 of Ozsváth and Szabó: on a strongly admissible diagram `CF⁻` is a
subcomplex of `CF^∞` with quotient `CF⁺`, so `[x, i] ↦ [x, i]` gives an exact sequence
`0 → CF⁻ → CF^∞ → CF⁺ → 0` of complexes of modules over `F₂[U]`. -/
theorem exists_exact_minus_infinity_plus (n : FloerVertex X Flavour.infinity s)
    (hm : n.diagram.IsAdmissibleFor Flavour.minus s) (hp : n.diagram.IsAdmissibleFor Flavour.plus s)
    (hfin : ∀ x y : n.diagram.spinGenerators s, {k | discCount n x y k ≠ 0}.Finite) :
    ∃ (ι : (withFlavour n Flavour.minus hm).Chains →ₗ[ZMod 2] n.Chains)
      (π : n.Chains →ₗ[ZMod 2] (withFlavour n Flavour.plus hp).Chains),
      (Function.Injective ι ∧ Function.Exact ι π ∧ Function.Surjective π) ∧
      (∀ (x : n.diagram.spinGenerators s) (i : Flavour.minus.levels),
        ι (Finsupp.single (x, i) 1) = Finsupp.single (x, ⟨i, trivial⟩) 1) ∧
      (∀ (x : n.diagram.spinGenerators s) (i : Flavour.plus.levels),
        π (Finsupp.single (x, ⟨i, trivial⟩) 1) = Finsupp.single (x, i) 1) ∧
      IsEquivariantChainMap (withFlavour n Flavour.minus hm).chainU
        (withFlavour n Flavour.minus hm).chainDifferential n.chainU n.chainDifferential ι ∧
      IsEquivariantChainMap n.chainU n.chainDifferential (withFlavour n Flavour.plus hp).chainU
        (withFlavour n Flavour.plus hp).chainDifferential π := by
  classical
  have := AnalyticDiagramSanity.finite_generator n.diagram
  let G := n.diagram.spinGenerators s
  let c : G → G → ℤ → ZMod 2 := fun x y =>
    levelCount SymmetricProductSpace.mk (Set.range ∘ n.diagram.lower)
      (Set.range ∘ n.diagram.upper) n.diagram.basepoint n.path x.1.1 y.1.1
  have hneg : ∀ x y k, k < 0 → c x y k = 0 := fun _ _ _ h => if_pos h
  have hf := fun (L : Set ℤ) (x y : G) (i : ℤ) (_ : i ∈ L) =>
    FlavourLevels.finite_of_finite (c := c) hfin L x y i
  have mM : ∀ i : ℤ, i ∈ Flavour.minus.levels ↔ i < 0 := fun i => Iff.rfl
  have mP : ∀ i : ℤ, i ∈ Flavour.plus.levels ↔ 0 ≤ i := fun i => Iff.rfl
  have mI : ∀ i : ℤ, i ∈ Flavour.infinity.levels := fun i => trivial
  let ι := FlavourLevels.levelShift (ZMod 2) G 0 Flavour.minus.levels Flavour.infinity.levels
  let π := FlavourLevels.levelShift (ZMod 2) G 0 Flavour.infinity.levels Flavour.plus.levels
  have hι : ∀ (v : G × Flavour.minus.levels →₀ ZMod 2) x k, ι v (x, k) =
      if h : (k : ℤ) < 0 then v (x, ⟨k, h⟩) else 0 := fun v x k => by
    simpa [mM] using FlavourLevels.levelShift_apply (L' := Flavour.infinity.levels) 0 v x k
  have hπ : ∀ (v : G × Flavour.infinity.levels →₀ ZMod 2) x k, π v (x, k) = v (x, ⟨k, mI k⟩) :=
    fun v x k => by
      simpa [mI] using FlavourLevels.levelShift_apply (L' := Flavour.plus.levels) 0 v x k
  have hU : ∀ (L : Set ℤ) (v : G × L →₀ ZMod 2) x k, lowerLevel (ZMod 2) G L v (x, k) =
      if h : (k : ℤ) + 1 ∈ L then v (x, ⟨k + 1, h⟩) else 0 := fun L v x k => by
    rw [FlavourLevels.lowerLevel_eq]
    simpa using FlavourLevels.levelShift_apply (L' := L) (-1) v x k
  refine ⟨ι, π, And.symm ⟨⟨fun x i => ?_, fun x i => ?_,
    ⟨LinearMap.ext fun v => Finsupp.ext fun ⟨x, k⟩ => ?_,
      LinearMap.ext fun v => FlavourLevels.levelShift_levelDifferential (hf _) (hf _) hneg 0
        (fun i hi k hk => ?_) v⟩,
    ⟨LinearMap.ext fun v => Finsupp.ext fun ⟨x, k⟩ => ?_,
      LinearMap.ext fun v => FlavourLevels.levelShift_levelDifferential (hf _) (hf _) hneg 0
        (fun i hi k hk => ?_) v⟩⟩, fun v w h => ?_, fun v => ⟨fun h => ?_, ?_⟩, fun v => ?_⟩⟩
  · refine Finsupp.ext fun ⟨y, k⟩ => (hι _ y k).trans ?_
    split_ifs with h
    · simp only [Finsupp.single_apply, Prod.mk.injEq, Subtype.ext_iff]
    · rw [Finsupp.single_eq_of_ne]
      rintro h'
      exact h ((congrArg (fun p : G × Flavour.infinity.levels => (p.2 : ℤ)) h').symm ▸ i.2)
  · refine Finsupp.ext fun ⟨y, k⟩ => (hπ _ y k).trans ?_
    simp only [Finsupp.single_apply, Prod.mk.injEq, Subtype.ext_iff]
  · refine (hι _ x k).trans (Eq.trans ?_ ((hU _ _ x k).trans (dif_pos (mI _))).symm)
    refine Eq.trans ?_ (hι v x ⟨k + 1, mI _⟩).symm
    by_cases h : (k : ℤ) + 1 < 0
    · rw [dif_pos (show (k : ℤ) < 0 by omega), dif_pos h]
      exact (hU _ v x _).trans (dif_pos h)
    · rw [dif_neg h]
      split_ifs with h'
      · exact (hU _ v x _).trans (dif_neg h)
      · rfl
  · simp only [mM, mI, iff_true] at hi ⊢
    omega
  · have hk : 0 ≤ (k : ℤ) := k.2
    refine (hπ _ x k).trans (((hU _ v x _).trans (dif_pos (mI _))).trans ?_)
    exact (((hU _ _ x k).trans (dif_pos ((mP _).2 (by omega)))).trans (hπ v x _)).symm
  · simp only [mP, mI, true_iff] at hk ⊢
    omega
  · refine Finsupp.ext fun ⟨x, k⟩ => ?_
    have h' := ((hι v x ⟨k, mI k⟩).symm.trans (DFunLike.congr_fun
      (F := G × Flavour.infinity.levels →₀ ZMod 2) h (x, ⟨k, mI k⟩))).trans (hι w x ⟨k, mI k⟩)
    exact ((dif_pos ((mM k).1 k.2)).symm.trans h').trans (dif_pos ((mM k).1 k.2))
  · refine ⟨FlavourLevels.levelShift (ZMod 2) G 0 Flavour.infinity.levels Flavour.minus.levels v,
      Finsupp.ext fun ⟨x, k⟩ => (hι _ x k).trans ?_⟩
    split_ifs with hk
    · simpa [mI] using FlavourLevels.levelShift_apply (L' := Flavour.minus.levels) 0 v x ⟨k, hk⟩
    · exact ((hπ v x ⟨k, not_lt.1 hk⟩).symm.trans (DFunLike.congr_fun
        (F := G × Flavour.plus.levels →₀ ZMod 2) h (x, ⟨k, not_lt.1 hk⟩))).symm
  · rintro ⟨w, rfl⟩
    exact Finsupp.ext fun ⟨x, k⟩ =>
      (hπ _ x k).trans ((hι w x _).trans (dif_neg (not_lt.2 ((mP k).1 k.2))))
  · refine ⟨FlavourLevels.levelShift (ZMod 2) G 0 Flavour.plus.levels Flavour.infinity.levels v,
      Finsupp.ext fun ⟨x, k⟩ => (hπ _ x k).trans ?_⟩
    simpa using FlavourLevels.levelShift_apply (L' := Flavour.infinity.levels) 0 v x ⟨k, mI k⟩

/-- Value: for every flavour the three-sphere has a vertex with three generators `x 0`, `x 1`, `x 2`
whose complex is `∂ [x 1, k] = [x 2, k] + [x 0, k - 1]` and `∂ [x 0, k] = ∂ [x 2, k] = 0`.  Between
two of them there is at most one class of discs; those from `x 1` to the others have Maslov index
one, and the one to `x 0` has multiplicity one at the basepoint. -/
theorem exists_chainDifferential_lenses (f : Flavour) :
    ∃ (X : BasedThreeManifold) (s : Manifold.VectorFieldClass (𝓡 3) X.carrier)
      (n : FloerVertex X f s) (x : Fin 3 → n.diagram.spinGenerators s), Function.Bijective x ∧
      (∀ (i j : Fin 3) (k l : f.levels), (show n.diagram.spinGenerators s × f.levels →₀ ZMod 2 from
        n.chainDifferential (Finsupp.single (x i, k) 1)) (x j, l) =
          if i = 1 ∧ (j = 2 ∧ (l : ℤ) = k ∨ j = 0 ∧ (l : ℤ) = k - 1) then 1 else 0) ∧
      (∀ i j, ∀ φ ψ : WhitneyClass (torus (Set.range ∘ n.diagram.lower))
        (torus (Set.range ∘ n.diagram.upper)) (x i).1.1 (x j).1.1, φ = ψ) ∧
      ∀ i j, ∀ φ : WhitneyClass (torus (Set.range ∘ n.diagram.lower))
          (torus (Set.range ∘ n.diagram.upper)) (x i).1.1 (x j).1.1,
        (∀ μ, IsMaslovIndex (Set.range ∘ n.diagram.lower) (Set.range ∘ n.diagram.upper) φ μ ↔
          μ = ![0, 1, 0] i - ![0, 1, 0] j) ∧
        ∀ k, IsClassMultiplicity (Set.range ∘ n.diagram.lower) (Set.range ∘ n.diagram.upper)
          n.diagram.basepoint φ k ↔ k = ![1, 0, 0] j - ![1, 0, 0] i := by
  let s₀ : Manifold.VectorFieldClass (𝓡 3) FloerTheory.GenusOneExample.basedSphere.carrier :=
    Manifold.VectorFieldClass.mk _ Manifold3.isRelativeVectorField_quatFrame_single
  obtain ⟨n, x, hx, huniq, hclass, hcount⟩ := FurtherNotions.LensVertex.exists_vertex f s₀
  have := AnalyticDiagramSanity.finite_generator n.diagram
  refine ⟨_, s₀, n, x, hx, fun i j k l => ?_, huniq, hclass⟩
  let c : n.diagram.spinGenerators s₀ → n.diagram.spinGenerators s₀ → ℤ → ZMod 2 := fun p q =>
    levelCount SymmetricProductSpace.mk (Set.range ∘ n.diagram.lower)
      (Set.range ∘ n.diagram.upper) n.diagram.basepoint n.path p.1.1 q.1.1
  refine ((FlavourLevels.levelDifferential_single_apply (c := c) (L := f.levels)
    (fun p q i _ => FlavourLevels.finite_of_finite (c := c) (fun p q =>
      ((Set.finite_singleton (1 : ℤ)).insert 0).subset fun m hm => ?_) f.levels p q i)
    (x i) k 1 (x j) l).trans (one_mul _)).trans ((hcount i j _).trans (if_congr ?_ rfl rfl))
  · obtain ⟨p, rfl⟩ := hx.2 p
    obtain ⟨q, rfl⟩ := hx.2 q
    by_contra hne
    refine hm ((hcount _ _ m).trans (if_neg ?_))
    rintro ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ <;> simp at hne
  · refine and_congr_right' (or_congr (and_congr_right' ?_) (and_congr_right' ?_)) <;> omega

/-- Value: for every flavour, on a diagram of genus one of the three-sphere the coefficient of
`∂ [x, k]` at `[y, k]` is one for two crossings `x`, `y` with one disc counted from `x` to `y`
and none back; so the differential is not zero and runs from the start of a disc to its end. -/
theorem exists_chainDifferential_apply_eq_one (f : Flavour) :
    ∃ (X : BasedThreeManifold) (s : Manifold.VectorFieldClass (𝓡 3) X.carrier)
      (n : FloerVertex X f s) (x y : n.diagram.spinGenerators s),
      Finite (n.diagram.spinGenerators s) ∧
      levelCount SymmetricProductSpace.mk (Set.range ∘ n.diagram.lower)
        (Set.range ∘ n.diagram.upper) n.diagram.basepoint n.path x.1.1 y.1.1 0 = 1 ∧
      levelCount SymmetricProductSpace.mk (Set.range ∘ n.diagram.lower)
        (Set.range ∘ n.diagram.upper) n.diagram.basepoint n.path y.1.1 x.1.1 0 = 0 ∧
      ∀ k : f.levels, (show n.diagram.spinGenerators s × f.levels →₀ ZMod 2 from
        n.chainDifferential (Finsupp.single (x, k) 1)) (y, k) = 1 := by
  open FloerTheory.GenusOneExample in
  let s₀ : Manifold.VectorFieldClass (𝓡 3) basedSphere.carrier :=
    Manifold.VectorFieldClass.mk _ Manifold3.isRelativeVectorField_quatFrame_single
  exact ⟨basedSphere, s₀, vertex f s₀, spinGenerator f s₀ 1, spinGenerator f s₀ 2,
    finite_spinGenerators f s₀, levelCount_free (path_odd f s₀),
    (levelCount_vertex f s₀ 2 1 0).trans (by simp), fun k => chainDifferential_middle_apply f s₀ k⟩

/-- Value: for every flavour, on a diagram of genus one of the three-sphere the coefficient of
`∂ [x, k]` at `[y, k - 1]` is one for two crossings with one disc of multiplicity one at the
basepoint counted from `x` to `y`; so a disc over the basepoint lowers the level by that
multiplicity. -/
theorem exists_chainDifferential_lowers_level (f : Flavour) :
    ∃ (X : BasedThreeManifold) (s : Manifold.VectorFieldClass (𝓡 3) X.carrier)
      (n : FloerVertex X f s) (x y : n.diagram.spinGenerators s),
      Finite (n.diagram.spinGenerators s) ∧
      levelCount SymmetricProductSpace.mk (Set.range ∘ n.diagram.lower)
        (Set.range ∘ n.diagram.upper) n.diagram.basepoint n.path x.1.1 y.1.1 1 = 1 ∧
      ∀ k l : f.levels, (l : ℤ) = k - 1 → (show n.diagram.spinGenerators s × f.levels →₀ ZMod 2 from
        n.chainDifferential (Finsupp.single (x, k) 1)) (y, l) = 1 := by
  open FloerTheory.GenusOneExample in
  let s₀ : Manifold.VectorFieldClass (𝓡 3) basedSphere.carrier :=
    Manifold.VectorFieldClass.mk _ Manifold3.isRelativeVectorField_quatFrame_single
  obtain ⟨n, x, y, -, hfin, hmult, hy, -⟩ := FloerTheory.GenusOneExample.exists_vertex_both f s₀
  refine ⟨_, s₀, n, x, y, hfin, hy, fun k l hl => ?_⟩
  let c : n.diagram.spinGenerators s₀ → n.diagram.spinGenerators s₀ → ℤ → ZMod 2 := fun p q =>
    levelCount SymmetricProductSpace.mk (Set.range ∘ n.diagram.lower)
      (Set.range ∘ n.diagram.upper) n.diagram.basepoint n.path p.1.1 q.1.1
  have key := FlavourLevels.levelDifferential_single_apply (c := c) (L := f.levels)
    (fun p q i _ => FlavourLevels.finite_of_finite (c := c) (fun p q =>
      ((Set.finite_singleton (1 : ℤ)).insert 0).subset fun m hm => hmult p q m hm) f.levels p q i)
    x k 1 y l
  refine key.trans ((one_mul _).trans ?_)
  rw [show (k : ℤ) - l = 1 by omega]
  exact hy

/-- On the flavour `∞` the variable is invertible. -/
theorem chainU_bijective (n : FloerVertex X Flavour.infinity s) :
    Function.Bijective n.chainU :=
  FlavourSanity.lowerLevel_infinity_bijective

/-- On the flavour `+` the variable is onto and kills exactly the chains at level zero, those of
the hat flavour: `0 → ĈF → CF⁺ → CF⁺ → 0`. -/
theorem chainU_plus (n : FloerVertex X Flavour.plus s) :
    Function.Surjective n.chainU ∧ ∀ v : n.Chains, n.chainU v = 0 ↔
      ∀ p : n.diagram.spinGenerators s × Flavour.plus.levels, (p.2 : ℤ) ≠ 0 →
        (show n.diagram.spinGenerators s × Flavour.plus.levels →₀ ZMod 2 from v) p = 0 := by
  have hU : ∀ (v : n.diagram.spinGenerators s × Flavour.plus.levels →₀ ZMod 2) x
      (k : Flavour.plus.levels),
      lowerLevel (ZMod 2) _ Flavour.plus.levels v (x, k) =
        v (x, ⟨(k : ℤ) + 1, show (0 : ℤ) ≤ (k : ℤ) + 1 from
          add_nonneg (show (0 : ℤ) ≤ k from k.2) zero_le_one⟩) := fun v x k => by
    rw [FlavourLevels.lowerLevel_eq, FlavourLevels.levelShift_apply,
      dif_pos (show (k : ℤ) - -1 ∈ Flavour.plus.levels from
        show (0 : ℤ) ≤ (k : ℤ) - -1 from
          (add_nonneg (show (0 : ℤ) ≤ k from k.2) zero_le_one).trans_eq (sub_neg_eq_add _ _).symm)]
    exact congrArg (fun j => v (x, j)) (Subtype.ext (sub_neg_eq_add _ _))
  suffices key : Function.Surjective
      (lowerLevel (ZMod 2) (n.diagram.spinGenerators s) Flavour.plus.levels) ∧
      ∀ v, lowerLevel (ZMod 2) (n.diagram.spinGenerators s) Flavour.plus.levels v = 0 ↔
        ∀ p, (p.2 : ℤ) ≠ 0 → v p = 0 from key
  refine ⟨fun v => ⟨FlavourLevels.levelShift (ZMod 2) _ 1 Flavour.plus.levels Flavour.plus.levels v,
    Finsupp.ext fun ⟨x, k⟩ => ?_⟩, fun v => ⟨fun h ⟨x, k⟩ hk => ?_, fun h =>
      Finsupp.ext fun ⟨x, k⟩ => ?_⟩⟩
  · rw [hU, FlavourLevels.levelShift_apply,
      dif_pos (show (k : ℤ) + 1 - 1 ∈ Flavour.plus.levels by rw [add_sub_cancel_right]; exact k.2)]
    exact congrArg (fun j => v (x, j)) (Subtype.ext (add_sub_cancel_right _ _))
  · have h1 : (1 : ℤ) ≤ k := lt_of_le_of_ne (show (0 : ℤ) ≤ k from k.2) (Ne.symm hk)
    have := congrArg (fun w => w (x, (⟨(k : ℤ) - 1, show (0 : ℤ) ≤ (k : ℤ) - 1 from
      sub_nonneg.2 h1⟩ : Flavour.plus.levels))) h
    simp only [hU, Finsupp.coe_zero, Pi.zero_apply] at this
    exact (congrArg (fun j => v (x, j)) (Subtype.ext (sub_add_cancel _ _).symm)).trans this
  · rw [hU, Finsupp.coe_zero, Pi.zero_apply]
    exact h _ (add_pos_of_nonneg_of_pos (show (0 : ℤ) ≤ k from k.2) zero_lt_one).ne'

/-- The map of complexes of a family over the strip commutes with the variable, at every vertex
and in each flavour. -/
theorem continuationChainMap_comp_chainU (n : FloerVertex X f s)
    {U : Set (EndomorphismField 𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace n.diagram.Surface (n.diagram.genus + 1 - 1)))}
    {J' : n.diagram.StructurePath} {T : ℝ}
    {K : StripFamily 𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace n.diagram.Surface (n.diagram.genus + 1 - 1))}
    (hK : IsStripFamily (Set.range ∘ n.diagram.lower) (Set.range ∘ n.diagram.upper) n.diagram.marked
      n.diagram.nearDiagonal n.diagram.metric U n.path J' T K) :
    continuationChainMap n.diagram f s K ∘ₗ n.chainU =
      n.chainU ∘ₗ continuationChainMap n.diagram f s K :=
  FloerTheory.ContinuationU.continuationChainMap_comp_lowerLevel n.diagram f s hK

/-- Homotopic maps of complexes at vertices induce one map of Floer groups. -/
theorem inducesOnHomology_of_homotopic {n n' : FloerVertex X f s}
    {φ ψ : n.Chains →ₗ[ZMod 2] n'.Chains} (h : n.AreHomotopic n' φ ψ)
    {m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup}
    (hm : InducesOnHomology ψ m) : InducesOnHomology φ m := by
  refine ⟨h.1.2, h.1.1, fun v hv => ⟨mem_stableCycles_map h.1 hv, ?_⟩⟩
  obtain ⟨_, e⟩ := hm.2.2 v hv
  exact e.trans (cls_eq_of_homotopic h hv).symm

/-- Example: at a vertex of genus zero with a generator the identity is not homotopic to zero,
as the differential is zero. -/
theorem not_areHomotopic_id_zero (n : FloerVertex X f s) (hn : n.diagram.genus = 0)
    (x : n.diagram.spinGenerators s) (i : f.levels) :
    ¬ n.AreHomotopic n LinearMap.id 0 := by
  rintro ⟨-, -, H, -, hH⟩
  have h0 : n.chainDifferential = 0 :=
    SphereDiagram.levelDifferential_levelCount_eq_zero n.diagram hn n.path _ f.levels
  rw [h0, LinearMap.zero_comp, LinearMap.comp_zero, add_zero, sub_zero] at hH
  have h1 : (Finsupp.single (x, i) (1 : ZMod 2) : n.diagram.spinGenerators s × f.levels →₀ ZMod 2)
      = 0 := LinearMap.congr_fun hH (Finsupp.single (x, i) 1)
  simp at h1

/-- The chain maps assigned to the move of a vertex to itself by a diffeomorphism that fixes every
point are the maps homotopic to the identity. -/
theorem isChainMap_tautological_self (n : FloerVertex X f s) (d : BasedDiffeomorphism X X)
    (hid : ∀ x, d.toDiffeomorph x = x) (hd : d.IsIsotopicToId) (t : n.IsImage d n)
    (φ : n.Chains →ₗ[ZMod 2] n.Chains) :
    (ElementaryMove.tautological n n d hd t).IsChainMap φ ↔
      n.AreHomotopic n φ LinearMap.id := by
  have hrefl : d.toDiffeomorph = Diffeomorph.refl (𝓡 3) X.carrier ∞ := Diffeomorph.ext hid
  have hcoef : levelMap (pointCoefficient fun x y : n.diagram.spinGenerators s =>
      Carries id x.1.1 y.1.1) f.levels = LinearMap.id := by
    rw [show (fun x y : n.diagram.spinGenerators s => Carries id x.1.1 y.1.1) = fun x y => x = y
      from funext fun x => funext fun y => propext ((DiagramImageSanity.carries_id_iff _ _).trans
        ⟨fun h => Subtype.ext (Subtype.ext h.symm), fun h => by rw [h]⟩)]
    exact DiagramImageSanity.levelMap_pointCoefficient_eq _
  constructor
  · rintro ⟨h, ht, hφ⟩
    rw [hrefl] at ht
    obtain rfl := DiagramImageSanity.image_unique ht.1 (DiagramImageSanity.isImageDiagram_id _)
    exact (congrArg (n.AreHomotopic n φ) hcoef).mp hφ
  · intro hφ
    refine ⟨_, hrefl ▸ DiagramImageSanity.isTransport_id n.diagram n.path, ?_⟩
    exact (congrArg (n.AreHomotopic n φ) hcoef).mpr hφ

/-- The identity is assigned to the move of a vertex to itself, and so is every map homotopic to
it. -/
theorem exists_move_self (n : FloerVertex X f s) :
    ∃ μ : ElementaryMove n n, ∀ φ : n.Chains →ₗ[ZMod 2] n.Chains,
      μ.IsChainMap φ ↔ n.AreHomotopic n φ LinearMap.id :=
  ⟨.tautological n n (BasedDiffeomorphism.refl X) (BasedDiffeomorphism.isIsotopicToId_refl X)
    (SystemSanity.isImage_refl n), fun φ => isChainMap_tautological_self n _ (fun _ => rfl) _ _ φ⟩

/-- Every move by identification of generators has a chain map. -/
theorem exists_isChainMap_tautological {n n' : FloerVertex X f s} {d : BasedDiffeomorphism X X}
    (hd : d.IsIsotopicToId) (t : n.IsImage d n') :
    ∃ φ, (ElementaryMove.tautological n n' d hd t).IsChainMap φ :=
  let ⟨_, ⟨_, h, ht, hm⟩, _⟩ := exists_isTautologicalMap
    (FloerTheory.NaturalitySystem.pushesForward_of_isIsotopicToId hd s) t
  ⟨_, h, ht, homotopic_refl ⟨hm.2.1, hm.1⟩⟩

/-- Chain maps of the moves by identification of generators induce the maps of these moves on
Floer groups, the diffeomorphism carrying the `Spin^c` structure to itself. -/
theorem isMap_of_isChainMap_tautological {n n' : FloerVertex X f s}
    {d : BasedDiffeomorphism X X} (hd : d.IsIsotopicToId) (hs : d.PushesForward s s)
    (t : n.IsImage d n')
    {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
    (hφ : (ElementaryMove.tautological n n' d hd t).IsChainMap φ)
    {m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup} (hm : InducesOnHomology φ m) :
    (ElementaryMove.tautological n n' d hd t).IsMap m :=
  let ⟨h, ht, hh⟩ := hφ
  ⟨hs, h, ht, inducesOnHomology_of_homotopic (homotopic_symm hh) hm⟩

/-- The chain map of a change of analytic data induces the map of this change on Floer groups. -/
theorem isMap_of_isChainMap_deformation {n n' : FloerVertex X f s}
    (joined : IsJoinedByDeformation n.diagram n.path n'.diagram n'.path)
    {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
    (hφ : (ElementaryMove.deformation n n' joined).IsChainMap φ)
    {m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup} (hm : InducesOnHomology φ m) :
    (ElementaryMove.deformation n n' joined).IsMap m :=
  let ⟨T, E, F, F', K, hK, hh⟩ := hφ
  ⟨T, E, F, F', K, hK, inducesOnHomology_of_homotopic (homotopic_symm hh) hm⟩

/-- Where the chain map of a stabilisation is homotopic to `x ↦ x × {c}` followed by the strips of
one family, it induces the stabilisation map followed by the map of that family. -/
theorem inducesOnHomology_of_stabilisation {n n' : FloerVertex X f s}
    {J' : n'.diagram.StructurePath} {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
    {A : n.Chains →ₗ[ZMod 2] n'.Chains} {B : n'.Chains →ₗ[ZMod 2] n'.Chains}
    (hh : n.AreHomotopic n' φ (B ∘ₗ A))
    {σ : n.floerGroup →ₗ[(ZMod 2)[X]] n'.diagram.homology J' f (n'.diagram.spinGenerators s)}
    {c : n'.diagram.homology J' f (n'.diagram.spinGenerators s) →ₗ[(ZMod 2)[X]] n'.floerGroup}
    (hσ : InducesOnHomology A σ) (hc : InducesOnHomology B c) :
    InducesOnHomology φ (c ∘ₗ σ) :=
  inducesOnHomology_of_homotopic hh (LevelMapSanity.inducesOnHomology_comp hσ hc)

/-- Non-example: at a vertex of genus zero with a generator the zero maps are no homotopy inverses
of each other, though they are chain maps. -/
theorem not_isHomotopyInverse_zero (n : FloerVertex X f s) (hn : n.diagram.genus = 0)
    (x : n.diagram.spinGenerators s) (i : f.levels) : ¬ n.IsHomotopyInverse n 0 0 := by
  rintro ⟨-, -, h, -⟩
  rw [LinearMap.comp_zero] at h
  exact not_areHomotopic_id_zero n hn x i (homotopic_symm h)

/-- A map homotopic to a stabilisation map of complexes is one. -/
theorem isStabilisationChainMap_of_homotopic {n n' : FloerVertex X f s}
    {K : StabilisationDatum n.diagram n.path} {ε : ℝ} {J' : n'.diagram.StructurePath}
    {φ ψ : n.Chains →ₗ[ZMod 2] n'.Chains} (h : IsStabilisationChainMap n n' K ε J' φ)
    (hψ : n.AreHomotopic n' ψ φ) : IsStabilisationChainMap n n' K ε J' ψ := by
  obtain ⟨hε, e, A, σ, he, hA, hσ, T, F, hF, hr, hφ⟩ := h
  exact ⟨hε, e, A, σ, he, hA, hσ, T, F, hF, hr, homotopic_trans hψ hφ⟩

/-- A stabilisation map of complexes has its neck parameter between zero and a quarter. -/
theorem not_isStabilisationChainMap_of_half {n n' : FloerVertex X f s}
    {K : StabilisationDatum n.diagram n.path} {J' : n'.diagram.StructurePath}
    {φ : n.Chains →ₗ[ZMod 2] n'.Chains} : ¬ IsStabilisationChainMap n n' K (1 / 2) J' φ := by
  rintro ⟨hε, -⟩
  exact absurd hε.2 (by norm_num)

/-- A stabilisation map of Floer groups followed by a continuation map is induced by a stabilisation
map of complexes, whose strips run from the stretched path to that of the second vertex. -/
theorem exists_isStabilisationChainMap_of_edgeMap {n n' : FloerVertex X f s}
    {K : StabilisationDatum n.diagram n.path} {ε : ℝ} {J' : n'.diagram.StructurePath}
    {m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup} (hm : IsStabilisationEdgeMap n n' K ε J' m) :
    ∃ φ, IsStabilisationChainMap n n' K ε J' φ ∧ InducesOnHomology φ m := by
  obtain ⟨σ, c, ⟨-, hε, e, he, hσ⟩, ⟨T, F, hF, hr, hc⟩, rfl⟩ := hm
  have h := LevelMapSanity.inducesOnHomology_comp hσ hc
  exact ⟨_, ⟨hε, e, _, σ, he, rfl, hσ, T, F, hF, hr, homotopic_refl ⟨h.2.1, h.1⟩⟩, h⟩

/-- **Where the stretched path is that of the second vertex, `x ↦ x × {c}` itself is a stabilisation
map of complexes**: however many generators there are, they correspond by a bijection `e`, and
`[x, i]` goes to `[e x, i]` alone. -/
theorem exists_isStabilisationChainMap_single {n n' : FloerVertex X f s}
    {K : StabilisationDatum n.diagram n.path} {ε : ℝ}
    {σ : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup}
    (hσ : IsStabilisationMap K ε f s n'.diagram n'.path σ) :
    ∃ (φ : n.Chains →ₗ[ZMod 2] n'.Chains) (e : n.diagram.Generator ≃ n'.diagram.Generator),
      IsStabilisationChainMap n n' K ε n'.path φ ∧ InducesOnHomology φ σ ∧
        ∀ x y (i : f.levels), e x.1 = y.1 →
          φ (Finsupp.single (x, i) 1) = Finsupp.single (y, i) (1 : ZMod 2) := by
  obtain ⟨-, hε, h, hp, hm⟩ := hσ
  obtain ⟨e, he⟩ := FloerTheory.NaturalityStabilisation.exists_generatorEquiv hp
  have hK := (NaturalityContinuationSanity.isStripFamily_const_iff (T := 1)
    n'.diagram.exists_isNearlySymmetric.choose_spec.1).2
    (⟨n'.mem_generic.1, fun _ _ => trivial⟩ : n'.path ∈ nearlySymmetricPaths
      SymmetricProductSpace.mk n'.diagram.nearDiagonal n'.diagram.metric Set.univ)
  have hid := FloerTheory.ContinuationTests.continuationChainMap_const n'.mem_generic.1.1
    (FurtherNotions.SignedEdges.constantInIndexZero_of_mem_genericPaths n'.mem_generic) f s
  refine ⟨_, e, ⟨hε, h, _, σ, hp, rfl, hm, 1, fun r _ => n'.path r, hK,
    FurtherNotions.SignedEdges.isRegularStripFamily_const n'.mem_generic, ?_⟩, hm, fun x y i hxy => ?_⟩
  · rw [hid]
    exact homotopic_refl ⟨hm.2.1, hm.1⟩
  · have key : levelMap (pointCoefficient fun (x : n.diagram.spinGenerators s)
        (y : n'.diagram.spinGenerators s) => K.AppendsCrossing ⟨ε, hε⟩ h x.1.1 y.1.1) f.levels
        (Finsupp.single (x, i) 1) = Finsupp.single (y, i) (1 : ZMod 2) := by
      rw [levelMap, Finsupp.linearCombination_single, one_smul, finsum_eq_single _ (y, i)]
      · exact congrArg _ (if_pos ⟨sub_self _, (he _ _).2 hxy.symm⟩)
      · rintro ⟨y', j⟩ hne
        rw [pointCoefficient, if_neg, Finsupp.single_zero]
        exact fun ⟨hij, hy'⟩ => hne (Prod.ext (Subtype.ext (((he _ _).1 hy').trans hxy))
          (Subtype.ext (sub_eq_zero.1 hij).symm))
    exact key

/-- A continuation map of complexes induces the continuation map of Floer groups of a neighbourhood
as in the theorem on boundary degenerations. -/
theorem isContinuationMap_of_isContinuationChainMap (n : FloerVertex X f s)
    (J : n.diagram.StructurePath)
    (hP : J ∈ GenericPaths n.diagram)
    {φ : n.Chains →ₗ[ZMod 2]
      FloerVertex.Chains ({ n with path := J, mem_generic := hP } :
        FloerVertex X f s)}
    (h : IsContinuationChainMap n J hP φ)
    {m : n.diagram.homology n.path f (n.diagram.spinGenerators s) →ₗ[(ZMod 2)[X]]
      n.diagram.homology J f (n.diagram.spinGenerators s)}
    (hm : InducesOnHomology φ m) :
    ∃ U, GenericPaths.IsNeighbourhoodFor n.diagram U ∧
      IsContinuationMap n.diagram U f s n.path J m := by
  obtain ⟨U, hU, T, K, hK, hr, hφ⟩ := h
  exact ⟨U, hU, T, K, hK, hr, inducesOnHomology_of_homotopic (homotopic_symm hφ) hm⟩

/-- Families over the strip of structures on the symmetric product of a diagram. -/
abbrev Family (D : AnalyticDiagram X.orientation) : Type :=
  StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
    (SymmetricProductSpace D.Surface (D.genus + 1 - 1))

/-- The family `K` leads from the path `J` to `J'`, is regular, and stays in the set `U`. -/
abbrev IsRegularIn {D : AnalyticDiagram X.orientation}
    (U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace D.Surface (D.genus + 1 - 1)))) (J J' : D.StructurePath)
    (K : Family D) : Prop :=
  (∃ T, IsStripFamily (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.marked D.nearDiagonal
    D.metric U J J' T K) ∧ IsRegularStripFamily (Set.range ∘ D.lower) (Set.range ∘ D.upper) K

/-- The map (14) of Ozsváth and Szabó, of a regular family in a set `U` as in their Theorem 3.15, is
a continuation map where it is a chain map. -/
theorem isContinuationChainMap_continuationChainMap (n : FloerVertex X f s)
    {J : n.diagram.StructurePath} (hP : J ∈ GenericPaths n.diagram) {K : Family n.diagram}
    (hK : ∃ U, GenericPaths.IsNeighbourhoodFor n.diagram U ∧ IsRegularIn U n.path J K)
    (hc : IsEquivariantChainMap n.chainU n.chainDifferential
      ({ n with path := J, mem_generic := hP } : FloerVertex X f s).chainU
      ({ n with path := J, mem_generic := hP } : FloerVertex X f s).chainDifferential
      (continuationChainMap n.diagram f s K)) :
    IsContinuationChainMap n J hP (continuationChainMap n.diagram f s K) := by
  obtain ⟨U, hU, ⟨T, hK⟩, hr⟩ := hK
  exact ⟨U, hU, T, K, hK, hr, homotopic_refl hc⟩

/-- A continuation map of complexes is an equivariant chain map. -/
theorem isEquivariantChainMap_of_isContinuationChainMap (n : FloerVertex X f s)
    (J : n.diagram.StructurePath) (hP : J ∈ GenericPaths n.diagram)
    {φ : n.Chains →ₗ[ZMod 2]
      FloerVertex.Chains ({ n with path := J, mem_generic := hP } : FloerVertex X f s)}
    (h : IsContinuationChainMap n J hP φ) :
    IsEquivariantChainMap n.chainU n.chainDifferential
      ({ n with path := J, mem_generic := hP } : FloerVertex X f s).chainU
      ({ n with path := J, mem_generic := hP } : FloerVertex X f s).chainDifferential φ := by
  obtain ⟨_, -, _, _, -, -, hφ⟩ := h
  exact hφ.1

/-- A map of complexes homotopic to a continuation map is one. -/
theorem isContinuationChainMap_of_homotopic (n : FloerVertex X f s)
    (J : n.diagram.StructurePath) (hP : J ∈ GenericPaths n.diagram)
    {φ ψ : n.Chains →ₗ[ZMod 2]
      FloerVertex.Chains ({ n with path := J, mem_generic := hP } : FloerVertex X f s)}
    (h : IsContinuationChainMap n J hP φ)
    (hψ : FloerVertex.AreHomotopic n { n with path := J, mem_generic := hP } ψ φ) :
    IsContinuationChainMap n J hP ψ := by
  obtain ⟨U, hU, T, K, hK, hr, hφ⟩ := h
  exact ⟨U, hU, T, K, hK, hr, homotopic_trans hψ hφ⟩

/-- **At every vertex the identity is a continuation map of complexes from the path to itself**: the
constant family is regular and its strips of index zero are constant. -/
theorem isContinuationChainMap_id (n : FloerVertex X f s) :
    IsContinuationChainMap n n.path n.mem_generic LinearMap.id := by
  obtain ⟨U, hU, hJU⟩ := n.mem_generic.2.1
  have hK := (NaturalityContinuationSanity.isStripFamily_const_iff (T := 1)
    n.diagram.exists_isNearlySymmetric.choose_spec.1).2
    (⟨n.mem_generic.1, hJU⟩ : n.path ∈ nearlySymmetricPaths
      SymmetricProductSpace.mk n.diagram.nearDiagonal n.diagram.metric U)
  refine ⟨U, hU, 1, fun r _ => n.path r, hK,
    FurtherNotions.SignedEdges.isRegularStripFamily_const n.mem_generic, ?_⟩
  rw [FloerTheory.ContinuationTests.continuationChainMap_const n.mem_generic.1.1
    (FurtherNotions.SignedEdges.constantInIndexZero_of_mem_genericPaths n.mem_generic) f s]
  exact homotopic_refl (isEquivariantChainMap_id _ _)

/-- **Continuation maps are taken up to homotopy**: on the three-sphere a vertex of the flavour `∞`
has a continuation map of complexes from its path to itself with `[x, k] ↦ [x, k] + [x, k - 1]` for
a generator `x`, though every class of discs from `x` to itself misses the basepoint. -/
theorem exists_isContinuationChainMap_lenses :
    ∃ (X : BasedThreeManifold) (s : Manifold.VectorFieldClass (𝓡 3) X.carrier)
      (n : FloerVertex X Flavour.infinity s) (x : n.diagram.spinGenerators s)
      (φ : n.Chains →ₗ[ZMod 2] n.Chains),
      IsContinuationChainMap n n.path n.mem_generic φ ∧
      (∀ k l : Flavour.infinity.levels, (l : ℤ) = k - 1 →
        φ (Finsupp.single (x, k) 1) = Finsupp.single (x, k) 1 + Finsupp.single (x, l) 1) ∧
      ∀ (ψ : WhitneyClass (torus (Set.range ∘ n.diagram.lower))
        (torus (Set.range ∘ n.diagram.upper)) x.1.1 x.1.1) (k : ℤ),
        IsClassMultiplicity (Set.range ∘ n.diagram.lower) (Set.range ∘ n.diagram.upper)
          n.diagram.basepoint ψ k → k = 0 := by
  classical
  obtain ⟨X, s, n, x, hx, hval, -, hclass⟩ := exists_chainDifferential_lenses Flavour.infinity
  let t (i : Fin 3) (k : Flavour.infinity.levels) : n.Chains := Finsupp.single (x i, k) (1 : ZMod 2)
  let d (k : Flavour.infinity.levels) : Flavour.infinity.levels := ⟨k - 1, trivial⟩
  let H : n.Chains →ₗ[ZMod 2] n.Chains := Finsupp.linearCombination (ZMod 2)
    fun p : n.diagram.spinGenerators s × Flavour.infinity.levels => if p.1 = x 0 then t 1 p.2 else 0
  have hH (i k) : H (t i k) = if i = 0 then t 1 k else 0 := by
    refine (Finsupp.linearCombination_single _ _ _).trans ((one_smul _ _).trans ?_)
    exact if_congr hx.1.eq_iff rfl rfl
  have hU (i k) : n.chainU (t i k) = t i (d k) := (chainU_single n (x i) k).1 _ rfl
  have hD (i k) : n.chainDifferential (t i k) = if i = 1 then t 2 k + t 0 (d k) else 0 := by
    refine Finsupp.ext fun ⟨y, l⟩ => ?_
    obtain ⟨j, rfl⟩ := hx.2 y
    refine (hval i j k l).trans ?_
    have ht (a : Fin 3) (m : Flavour.infinity.levels) : (show n.diagram.spinGenerators s ×
        Flavour.infinity.levels →₀ ZMod 2 from t a m) (x j, l) =
          if j = a ∧ (l : ℤ) = m then 1 else 0 := by
      refine Finsupp.single_apply.trans (if_congr ?_ rfl rfl)
      rw [Prod.mk.injEq, hx.1.eq_iff, Subtype.ext_iff, eq_comm, @eq_comm ℤ]
    by_cases hi : i = 1
    · rw [if_pos hi]
      refine Eq.trans ?_ (congrArg₂ (· + ·) (ht 2 k) (ht 0 (d k))).symm
      fin_cases j <;> simp [hi, d]
    · rw [if_neg hi, if_neg fun h => hi h.1]
      rfl
  have hext {A B : n.Chains →ₗ[ZMod 2] n.Chains} (h : ∀ i k, A (t i k) = B (t i k)) : A = B := by
    refine Finsupp.lhom_ext' fun ⟨y, k⟩ => LinearMap.ext_ring ?_
    obtain ⟨i, rfl⟩ := hx.2 y
    exact h i k
  let φ : n.Chains →ₗ[ZMod 2] n.Chains :=
    LinearMap.id + (n.chainDifferential ∘ₗ H + H ∘ₗ n.chainDifferential)
  have hφ (i k) : φ (t i k) = t i k + (n.chainDifferential (H (t i k)) +
    H (n.chainDifferential (t i k))) := rfl
  have hhom : n.AreHomotopic n φ LinearMap.id := by
    refine ⟨⟨hext fun i k => ?_, hext fun i k => ?_⟩, isEquivariantChainMap_id _ _, H,
      hext fun i k => ?_, add_sub_cancel_left _ _⟩
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, hU, hφ, hφ]
      fin_cases i <;> simp [hD, hU, hH]
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, hφ, hD]
      fin_cases i <;> simp [hD, hφ, hH, add_assoc]
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, hU, hH, hH]
      fin_cases i <;> simp [hU]
  refine ⟨X, s, n, x 1, φ, isContinuationChainMap_of_homotopic n n.path n.mem_generic
    (isContinuationChainMap_id n) hhom, fun k l hl => ?_, fun ψ k hk => ?_⟩
  · obtain rfl : l = d k := Subtype.ext hl
    refine (hφ 1 k).trans (congrArg (t 1 k + ·) ?_)
    change _ = t 1 (d k)
    simp [hD, hH]
  · simpa using ((hclass 1 1 ψ).2 k).1 hk

/-- Where every family counts one strip at multiplicity zero on at most one generator and the
constant family at the path is regular, the continuation maps of complexes from the path to itself
are the maps homotopic to the identity. -/
theorem isContinuationChainMap_self_iff (n : FloerVertex X f s)
    [Subsingleton (n.diagram.spinGenerators s)]
    (hr : IsRegularStripFamily (Set.range ∘ n.diagram.lower) (Set.range ∘ n.diagram.upper)
      fun r _ => n.path r)
    (hc : ∀ U T K, IsStripFamily (Set.range ∘ n.diagram.lower) (Set.range ∘ n.diagram.upper)
        n.diagram.marked n.diagram.nearDiagonal n.diagram.metric U n.path n.path T K →
      ∀ (x y : n.diagram.spinGenerators s) k, continuationCount (Set.range ∘ n.diagram.lower)
        (Set.range ∘ n.diagram.upper) n.diagram.basepoint K x.1.1 y.1.1 k = if k = 0 then 1 else 0)
    (φ : n.Chains →ₗ[ZMod 2] n.Chains) :
    IsContinuationChainMap n n.path n.mem_generic φ ↔ n.AreHomotopic n φ LinearMap.id := by
  constructor
  · rintro ⟨U, -, T, K, hK, -, hφ⟩
    rwa [NaturalityContinuationSanity.continuationChainMap_eq_id _ f s K (hc U T K hK)] at hφ
  · intro hφ
    obtain ⟨U, hU, hJU⟩ := n.mem_generic.2.1
    have hK := (NaturalityContinuationSanity.isStripFamily_const_iff (T := 1)
      n.diagram.exists_isNearlySymmetric.choose_spec.1).2
      (⟨n.mem_generic.1, hJU⟩ : n.path ∈ nearlySymmetricPaths
        SymmetricProductSpace.mk n.diagram.nearDiagonal n.diagram.metric U)
    refine ⟨U, hU, 1, fun r _ => n.path r, hK, hr, ?_⟩
    rwa [NaturalityContinuationSanity.continuationChainMap_eq_id _ f s _ (hc _ _ _ hK)]

/-- A triangle map of complexes of a move of the upper circles induces its map of Floer groups. -/
theorem isMap_of_isUpperChainMap {n n' : FloerVertex X f s}
    {σ : UpperTriangleStep f s n.diagram n.path n'.diagram n'.path}
    {φ : n.Chains →ₗ[ZMod 2] n'.Chains} (h : IsUpperChainMap n n' σ φ)
    {m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup} (hm : InducesOnHomology φ m) :
    σ.IsMap m := by
  obtain ⟨G, h₁, h₂, h₃⟩ := h
  refine ⟨G, h₁, h₂, fun J hJ => ⟨(h₃ J hJ).1, fun θ hθ T hT => ?_⟩⟩
  obtain ⟨hK, 𝒢, g₁, g₂, g₃⟩ := (h₃ J hJ).2 θ hθ T hT
  exact ⟨hK, 𝒢, g₁, g₂, fun K hKG =>
    inducesOnHomology_of_homotopic (homotopic_symm (g₃ K hKG)) hm⟩

/-- A triangle map of complexes of a move of the lower circles induces its map of Floer groups. -/
theorem isMap_of_isLowerChainMap {n n' : FloerVertex X f s}
    {σ : LowerTriangleStep f s n.diagram n.path n'.diagram n'.path}
    {φ : n.Chains →ₗ[ZMod 2] n'.Chains} (h : IsLowerChainMap n n' σ φ)
    {m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup} (hm : InducesOnHomology φ m) :
    σ.IsMap m := by
  obtain ⟨G, h₁, h₂, h₃⟩ := h
  refine ⟨G, h₁, h₂, fun J hJ => ⟨(h₃ J hJ).1, fun θ hθ T hT => ?_⟩⟩
  obtain ⟨hK, 𝒢, g₁, g₂, g₃⟩ := (h₃ J hJ).2 θ hθ T hT
  exact ⟨hK, 𝒢, g₁, g₂, fun K hKG =>
    inducesOnHomology_of_homotopic (homotopic_symm (g₃ K hKG)) hm⟩

/-- A map of complexes homotopic to a triangle map of a move of the upper circles is one. -/
theorem isUpperChainMap_of_homotopic {n n' : FloerVertex X f s}
    {σ : UpperTriangleStep f s n.diagram n.path n'.diagram n'.path}
    {φ ψ : n.Chains →ₗ[ZMod 2] n'.Chains} (h : IsUpperChainMap n n' σ φ)
    (hψ : n.AreHomotopic n' ψ φ) : IsUpperChainMap n n' σ ψ := by
  obtain ⟨G, h₁, h₂, h₃⟩ := h
  refine ⟨G, h₁, h₂, fun J hJ => ⟨(h₃ J hJ).1, fun θ hθ T hT => ?_⟩⟩
  obtain ⟨hK, 𝒢, g₁, g₂, g₃⟩ := (h₃ J hJ).2 θ hθ T hT
  exact ⟨hK, 𝒢, g₁, g₂, fun K hKG => homotopic_trans hψ (g₃ K hKG)⟩

/-- A map of complexes homotopic to a triangle map of a move of the lower circles is one. -/
theorem isLowerChainMap_of_homotopic {n n' : FloerVertex X f s}
    {σ : LowerTriangleStep f s n.diagram n.path n'.diagram n'.path}
    {φ ψ : n.Chains →ₗ[ZMod 2] n'.Chains} (h : IsLowerChainMap n n' σ φ)
    (hψ : n.AreHomotopic n' ψ φ) : IsLowerChainMap n n' σ ψ := by
  obtain ⟨G, h₁, h₂, h₃⟩ := h
  refine ⟨G, h₁, h₂, fun J hJ => ⟨(h₃ J hJ).1, fun θ hθ T hT => ?_⟩⟩
  obtain ⟨hK, 𝒢, g₁, g₂, g₃⟩ := (h₃ J hJ).2 θ hθ T hT
  exact ⟨hK, 𝒢, g₁, g₂, fun K hKG => homotopic_trans hψ (g₃ K hKG)⟩

/-- The triangle map of complexes of a move of the upper circles is unique up to homotopy. -/
theorem areHomotopic_of_isUpperChainMap {n n' : FloerVertex X f s}
    {σ : UpperTriangleStep f s n.diagram n.path n'.diagram n'.path}
    {φ ψ : n.Chains →ₗ[ZMod 2] n'.Chains} (h : IsUpperChainMap n n' σ φ)
    (h' : IsUpperChainMap n n' σ ψ) : n.AreHomotopic n' φ ψ := by
  have := n.diagram.isDiagram.complexStructure.compactSpace
  obtain ⟨J, ⟨⟨θ, hθ⟩, h⟩, -, h'⟩ := (h.and_of_compactSpace h').exists_path
  obtain ⟨N, h₁, h₂, -⟩ := σ.exists_isNearlySymmetric
  have := baireSpace_isTriangleFamily (Jab := n.path) (Jbc := J) (Jac := σ.output) (T := 1)
    h₁.1 h₂.1
  obtain ⟨⟨K₀, hK₀⟩, 𝒢, g₁, g₂, g₃⟩ := h θ hθ 1 le_rfl
  obtain ⟨-, 𝒢', g₁', g₂', g₃'⟩ := h' θ hθ 1 le_rfl
  obtain ⟨K, hK, hK'⟩ := (g₂.inter_of_Gδ g₁ g₁' g₂').nonempty_iff.2 ⟨⟨K₀, hK₀⟩⟩
  exact homotopic_trans (g₃ K hK) (homotopic_symm (g₃' K hK'))

/-- The triangle map of complexes of a move of the lower circles is unique up to homotopy. -/
theorem areHomotopic_of_isLowerChainMap {n n' : FloerVertex X f s}
    {σ : LowerTriangleStep f s n.diagram n.path n'.diagram n'.path}
    {φ ψ : n.Chains →ₗ[ZMod 2] n'.Chains} (h : IsLowerChainMap n n' σ φ)
    (h' : IsLowerChainMap n n' σ ψ) : n.AreHomotopic n' φ ψ := by
  have := n.diagram.isDiagram.complexStructure.compactSpace
  obtain ⟨J, ⟨⟨θ, hθ⟩, h⟩, -, h'⟩ := (h.and_of_compactSpace h').exists_path
  obtain ⟨N, h₁, -, h₃⟩ := σ.exists_isNearlySymmetric
  have := baireSpace_isTriangleFamily (Jab := J) (Jbc := n.path) (Jac := σ.output) (T := 1)
    h₃.1 h₁.1
  obtain ⟨⟨K₀, hK₀⟩, 𝒢, g₁, g₂, g₃⟩ := h θ hθ 1 le_rfl
  obtain ⟨-, 𝒢', g₁', g₂', g₃'⟩ := h' θ hθ 1 le_rfl
  obtain ⟨K, hK, hK'⟩ := (g₂.inter_of_Gδ g₁ g₁' g₂').nonempty_iff.2 ⟨⟨K₀, hK₀⟩⟩
  exact homotopic_trans (g₃ K hK) (homotopic_symm (g₃' K hK'))

/-- The composites are the only maps of chains: a family of chain maps that contains the
identities, is closed under homotopy inverses and composition and contains the maps of the moves
has every composite; for the family of all chain maps this says that composites are chain maps. -/
theorem composite_induction (C : ∀ n n' : FloerVertex X f s,
      (n.Chains →ₗ[ZMod 2] n'.Chains) → Prop)
    (hid : ∀ n, C n n LinearMap.id)
    (hmove : ∀ (n n' : FloerVertex X f s) (μ : ElementaryMove n n') φ,
      μ.IsChainMap φ → C n n' φ)
    (hinv : ∀ n n' φ ψ, C n n' φ → n.IsHomotopyInverse n' φ ψ → C n' n ψ)
    (hcomp : ∀ n n' n'' φ φ', C n n' φ → C n' n'' φ' → C n n'' (φ' ∘ₗ φ))
    {n n' : FloerVertex X f s} {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
    (h : IsChainMoveComposite n n' φ) : C n n' φ := by
  induction h with
  | refl n => exact hid n
  | move μ φ hφ => exact hmove _ _ μ φ hφ
  | symm _ ψ hψ ih => exact hinv _ _ _ ψ ih hψ
  | trans _ _ ih ih' => exact hcomp _ _ _ _ _ ih ih'

/-- A move with a map gives a composite, forwards and back a composite from a vertex to itself
that is homotopic to the identity. -/
theorem composite_loop {n n' : FloerVertex X f s} {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
    (μ : ElementaryMove n n') (hφ : μ.IsChainMap φ)
    {ψ : n'.Chains →ₗ[ZMod 2] n.Chains} (hψ : n.IsHomotopyInverse n' φ ψ) :
    IsChainMoveComposite n n (ψ ∘ₗ φ) ∧ n.AreHomotopic n (ψ ∘ₗ φ) LinearMap.id :=
  ⟨(IsChainMoveComposite.move μ φ hφ).trans ((IsChainMoveComposite.move μ φ hφ).symm ψ hψ),
    hψ.2.2.1⟩

/-- The choice of representatives does no harm: a map homotopic to a composite with a homotopy
inverse is itself a composite. -/
theorem composite_of_homotopic {n n' : FloerVertex X f s} {φ φ' : n.Chains →ₗ[ZMod 2] n'.Chains}
    {ψ : n'.Chains →ₗ[ZMod 2] n.Chains} (h : IsChainMoveComposite n n' φ)
    (hψ : n.IsHomotopyInverse n' φ ψ) (hφ' : n.AreHomotopic n' φ' φ) :
    IsChainMoveComposite n n' φ' :=
  (h.symm ψ hψ).symm φ' ⟨hψ.2.1, hφ'.1, homotopic_trans (homotopic_precomp hφ' hψ.2.1) hψ.2.2.2,
    homotopic_trans (homotopic_comp hφ' hψ.2.1) hψ.2.2.1⟩

/-- Every map assigned to a move is an equivariant chain map. -/
theorem isEquivariantChainMap_of_isChainMap {n n' : FloerVertex X f s}
    (μ : ElementaryMove n n') {φ : n.Chains →ₗ[ZMod 2] n'.Chains} (h : μ.IsChainMap φ) :
    IsEquivariantChainMap n.chainU n.chainDifferential n'.chainU n'.chainDifferential φ := by
  cases μ with
  | tautological =>
    obtain ⟨_, -, hφ⟩ := h
    exact hφ.1
  | continuation =>
    obtain ⟨_, -, _, _, -, -, hφ⟩ := h
    exact hφ.1
  | deformation =>
    obtain ⟨_, _, _, _, _, -, hφ⟩ := h
    exact hφ.1
  | upper _ _ σ =>
    change IsUpperChainMap _ _ σ φ at h
    unfold IsUpperChainMap at h
    obtain ⟨_, -, -, ⟨θ, hθ⟩, hφ⟩ :=
      GenericPathSanity.exists_of_holdsForGenericPath_mk (U := ⊤) h
    obtain ⟨⟨K, hK⟩, 𝒢, -, hd', hP⟩ := hφ θ hθ 1 le_rfl
    obtain ⟨K', hK'⟩ := hd'.nonempty_iff.2 ⟨⟨K, hK⟩⟩
    exact (hP K' hK').1
  | lower _ _ σ =>
    change IsLowerChainMap _ _ σ φ at h
    unfold IsLowerChainMap at h
    obtain ⟨_, -, -, ⟨θ, hθ⟩, hφ⟩ :=
      GenericPathSanity.exists_of_holdsForGenericPath_mk (U := ⊤) h
    obtain ⟨⟨K, hK⟩, 𝒢, -, hd', hP⟩ := hφ θ hθ 1 le_rfl
    obtain ⟨K', hK'⟩ := hd'.nonempty_iff.2 ⟨⟨K, hK⟩⟩
    exact (hP K' hK').1
  | stabilisation =>
    obtain ⟨_, _, _, _, -, -, -, _, _, -, -, hφ⟩ := h
    exact hφ.1
  | destabilisation =>
    obtain ⟨_, -, hφ⟩ := h
    exact hφ.2.1

/-- Every composite along chains of moves is an equivariant chain map. -/
theorem composite_isChainMap {n n' : FloerVertex X f s} {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
    (h : IsChainMoveComposite n n' φ) :
    IsEquivariantChainMap n.chainU n.chainDifferential n'.chainU n'.chainDifferential φ :=
  composite_induction
    (fun n n' φ => IsEquivariantChainMap n.chainU n.chainDifferential n'.chainU
      n'.chainDifferential φ)
    (fun n => isEquivariantChainMap_id n.chainU n.chainDifferential)
    (fun _ _ μ _ hφ => isEquivariantChainMap_of_isChainMap μ hφ)
    (fun _ _ _ _ _ hψ => hψ.2.1)
    (fun _ _ _ _ _ h h' => isEquivariantChainMap_comp h h') h

/-- If the chain maps of moves have homotopy inverses, every composite has one, and so composites
are homotopy equivalences. -/
theorem composite_homotopyEquivalence
    (hmove : ∀ (n n' : FloerVertex X f s) (μ : ElementaryMove n n') φ, μ.IsChainMap φ →
      ∃ ψ, n.IsHomotopyInverse n' φ ψ)
    {n n' : FloerVertex X f s} {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
    (h : IsChainMoveComposite n n' φ) : ∃ ψ, n.IsHomotopyInverse n' φ ψ :=
  composite_induction (fun n n' φ => ∃ ψ, n.IsHomotopyInverse n' φ ψ)
    (fun _ => ⟨LinearMap.id, isEquivariantChainMap_id _ _, isEquivariantChainMap_id _ _,
      homotopic_refl (isEquivariantChainMap_id _ _), homotopic_refl (isEquivariantChainMap_id _ _)⟩)
    hmove (fun _ _ φ _ _ hψ => ⟨φ, isEquivariantHomotopyInverse_symm hψ⟩)
    (fun _ _ _ _ _ ⟨φ', hφ⟩ ⟨χ', hχ⟩ => ⟨φ' ∘ₗ χ', isEquivariantHomotopyInverse_comp hφ hχ⟩) h

/-- Property. If the chain maps of moves induce isomorphisms assigned to these moves, a composite
induces an isomorphism of Floer groups that carries the value of every family of the module of the
manifold at the first vertex to its value at the last, as the composites along paths of edges do. -/
theorem composite_inducesOnHomology
    (hmove : ∀ (n n' : FloerVertex X f s) (μ : ElementaryMove n n') φ, μ.IsChainMap φ →
      ∃ e : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup,
        InducesOnHomology φ e.toLinearMap ∧ μ.IsMap e.toLinearMap)
    {n n' : FloerVertex X f s} {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
    (h : IsChainMoveComposite n n' φ) :
    ∃ e : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup, InducesOnHomology φ e.toLinearMap ∧
      ∀ x ∈ floerModule f s, e (x n) = x n' := by
  refine composite_induction (fun n n' φ => ∃ e : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup,
    InducesOnHomology φ e.toLinearMap ∧ ∀ x ∈ floerModule f s, e (x n) = x n') ?_ ?_ ?_ ?_ h
  · exact fun n => ⟨LinearEquiv.refl _ _, LevelMapSanity.inducesOnHomology_id, fun _ _ => rfl⟩
  · intro n n' μ φ hφ
    obtain ⟨e, he, hm⟩ := hmove n n' μ φ hφ
    exact ⟨e, he, fun _ hx => hx _ _ _ (.move μ e hm)⟩
  · rintro n n' φ ψ ⟨e, he, hx⟩ hψ
    obtain ⟨m, hm, -⟩ := LevelMapSanity.existsUnique_inducesOnHomology hψ.2.1.2 hψ.2.1.1
    have h1 := LevelMapSanity.inducesOnHomology_unique (LevelMapSanity.inducesOnHomology_comp he hm)
      (inducesOnHomology_of_homotopic hψ.2.2.1 LevelMapSanity.inducesOnHomology_id)
    have h2 : m = e.symm.toLinearMap := LinearMap.ext fun a =>
      (congrArg m (e.apply_symm_apply a).symm).trans (LinearMap.congr_fun h1 (e.symm a))
    exact ⟨e.symm, h2 ▸ hm, fun x hx' => e.symm_apply_eq.2 (hx x hx').symm⟩
  · rintro n n' n'' φ φ' ⟨e, he, hx⟩ ⟨e', he', hx'⟩
    exact ⟨e.trans e', LevelMapSanity.inducesOnHomology_comp he he', fun x h =>
      (congrArg e' (hx x h)).trans (hx' x h)⟩

section Sphere

open StabilisationExample (baseSphere)
open FloerTheory.StabilisedVertexValues (vertex)

/-- Example: at the vertex of genus zero of the sphere the continuation maps of complexes from the
path to itself are the maps homotopic to the identity; zero is none. -/
theorem exists_isContinuationChainMap :
    ∃ n : FloerVertex baseSphere Flavour.minus SphereVertices.frameClass,
      n.diagram.genus = 0 ∧ Nonempty (n.diagram.spinGenerators SphereVertices.frameClass) ∧
      (ElementaryMove.continuation n n.path n.mem_generic).IsChainMap LinearMap.id ∧
      (∀ φ, IsContinuationChainMap n n.path n.mem_generic φ ↔ n.AreHomotopic n φ LinearMap.id) ∧
      ¬ IsContinuationChainMap n n.path n.mem_generic 0 := by
  have : PreconnectedSpace SphereDiagram.analyticDiagram.Surface :=
    inferInstanceAs (PreconnectedSpace (OnePoint ℂ))
  obtain ⟨J, hJ⟩ := GenericPaths.nonempty_of_genus_eq_zero SphereDiagram.analyticDiagram rfl
  let n : FloerVertex baseSphere Flavour.minus SphereVertices.frameClass :=
    ⟨SphereDiagram.analyticDiagram, J, rfl,
      SphereVertices.isAdmissibleFor_of_genus_eq_zero _ rfl _ _, hJ⟩
  have hsub := SphereDiagram.subsingleton_symmetricProduct (OnePoint ℂ)
  have : Subsingleton (n.diagram.spinGenerators SphereVertices.frameClass) :=
    ⟨fun p q => Subtype.ext (Subtype.ext (hsub.elim _ _))⟩
  let x : n.diagram.spinGenerators SphereVertices.frameClass :=
    ⟨_, SphereDiagram.spinGenerators_nonempty.some_mem⟩
  have h := isContinuationChainMap_self_iff n
    (NaturalityContinuationSanity.isRegularStripFamily_point
      (S := SphereDiagram.analyticDiagram.Surface) _ _ _)
    fun _ T K _ x y k => NaturalityContinuationSanity.continuationCount_point
      (S := SphereDiagram.analyticDiagram.Surface) _ _ _ K x.1.1 y.1.1 k
  exact ⟨n, rfl, ⟨x⟩, (h _).2 (homotopic_refl (isEquivariantChainMap_id _ _)), h, fun h0 =>
    not_areHomotopic_id_zero n rfl x ⟨-1, show (-1 : ℤ) < 0 by norm_num⟩
      (homotopic_symm ((h 0).1 h0))⟩

/-- **Value in genus one, between two different paths**: on the torus of the three-sphere with one
crossing `y` the continuation maps of complexes from the complex structure to itself, and to a
structure that differs from it at the crossing, are the identity `[y, i] ↦ [y, i]` alone. -/
theorem exists_forall_isContinuationChainMap_iff (f : Flavour) :
    ∃ (X : BasedThreeManifold) (s : X.SpinClass) (n : FloerVertex X f s)
      (J : n.diagram.StructurePath) (hJ : J ∈ GenericPaths n.diagram),
      n.diagram.genus = 1 ∧ n.path ≠ J ∧ Nonempty (n.diagram.spinGenerators s) ∧
      ∀ φ : n.Chains →ₗ[ZMod 2] n.Chains,
        (IsContinuationChainMap n J hJ φ ↔ φ = LinearMap.id) ∧
          (IsContinuationChainMap n n.path n.mem_generic φ ↔ φ = LinearMap.id) := by
  have hJ := FurtherNotions.MovedPath.mem_genericPaths 1
  rw [Real.smoothTransition.one] at hJ
  have s : FurtherNotions.MovedPath.sphere.SpinClass := SphereVertices.frameClass
  obtain ⟨x⟩ := FloerTheory.StripExamples.nonempty_generator
  have hn := (FurtherNotions.MovedPath.vertex f s).mem_generic
  exact ⟨FurtherNotions.MovedPath.sphere, s, FurtherNotions.MovedPath.vertex f s,
    FloerTheory.StripExamples.shearPath 1, hJ, rfl, FurtherNotions.MovedPath.shearPath_ne,
    ⟨⟨x, (FurtherNotions.MovedPath.spinGenerators_eq_univ s).symm ▸ Set.mem_univ x⟩⟩, fun φ =>
    ⟨FurtherNotions.MovedPath.isContinuationChainMap_iff hJ
        (NaturalityContinuationSanity.isStripFamily_mono_set
          FloerTheory.StripExamples.isStripFamily_shear (Set.subset_univ _))
        FloerTheory.StripExamples.isRegularStripFamily_shear φ,
      FurtherNotions.MovedPath.isContinuationChainMap_iff hn
        (FurtherNotions.MovedPath.isStripFamily_const 0)
        (FurtherNotions.SignedEdges.isRegularStripFamily_const hn) φ⟩⟩

/-- Value: at a vertex on the diagram of genus one of the sphere, whose two circles cross once,
the differential vanishes for every path, as no disc from the crossing to itself has index one. -/
theorem chainDifferential_eq_zero_of_stabilisedBase {f : Flavour}
    {s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier} (n : FloerVertex baseSphere f s)
    (hn : n.diagram = StabilisationExample.stabilisedBase) : n.chainDifferential = 0 := by
  obtain ⟨D, J, hb, had, hJ⟩ := n
  obtain rfl : D = StabilisationExample.stabilisedBase := hn
  have hc : (fun (x y : StabilisationExample.stabilisedBase.spinGenerators s) =>
      levelCount SymmetricProductSpace.mk (Set.range ∘ StabilisationExample.stabilisedBase.lower)
        (Set.range ∘ StabilisationExample.stabilisedBase.upper)
        StabilisationExample.stabilisedBase.basepoint J x.1.1 y.1.1) = fun _ _ _ => 0 := by
    funext x y k
    unfold levelCount
    split_ifs
    · rfl
    · exact finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h =>
        StabilisationTests.not_hasClassMaslovIndex_one x.1.2 y.1.2 φ h.1
  change levelDifferential _ f.levels = 0
  rw [hc]
  exact Finsupp.lhom_ext fun q r => by simp [levelDifferential]

/-- The vertex of genus zero of the sphere at the complex structure. -/
noncomputable def baseVertex (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier) : FloerVertex baseSphere f s :=
  have : PreconnectedSpace StabilisationExample.base.Surface :=
    inferInstanceAs (PreconnectedSpace (OnePoint ℂ))
  ⟨StabilisationExample.base, StabilisationExample.basePath, rfl,
    SphereVertices.isAdmissibleFor_of_genus_eq_zero _ rfl f s,
    (GenericPaths.eq_of_genus_eq_zero StabilisationExample.base rfl).symm ▸
      StabilisationExample.isNearlySymmetric_baseInterp⟩

/-- Value: the vertices of genus zero and one of the sphere have one generator each, `x` and `y`,
and the stabilisation maps of complexes from the one to the other are the maps that send `[x, i]`
to `[y, i]` at every level `i`. -/
theorem exists_forall_isStabilisationChainMap_iff (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier) :
    ∃ (x : (baseVertex f s).diagram.spinGenerators s) (y : (vertex f s).diagram.spinGenerators s),
      ∀ φ : (baseVertex f s).Chains →ₗ[ZMod 2] (vertex f s).Chains,
        IsStabilisationChainMap (baseVertex f s) (vertex f s) StabilisationTests.datum (1 / 8)
            StabilisedVertex.path φ ↔
          ∀ i : f.levels, φ (Finsupp.single (x, i) 1) = Finsupp.single (y, i) (1 : ZMod 2) := by
  have hclass : Subsingleton (Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier) :=
    SphereVectorField.subsingleton_vectorFieldClass
  obtain ⟨x⟩ : Nonempty ((baseVertex f s).diagram.spinGenerators s) := by
    change Nonempty (StabilisationExample.base.spinGenerators s)
    rw [Subsingleton.elim s SphereVertices.frameClass]
    exact ⟨⟨_, SphereDiagram.spinGenerators_nonempty.some_mem⟩⟩
  obtain ⟨y⟩ : Nonempty ((vertex f s).diagram.spinGenerators s) := by
    change Nonempty (StabilisationExample.stabilisedBase.spinGenerators s)
    have hc : StabilisedVertex.crossing ∈ torus (Set.range ∘ TorusSphereMaps.lowerCircle) ∩
        torus (Set.range ∘ TorusSphereMaps.upperCircle) := by
      rw [TorusSphereMaps.range_lowerCircle, TorusSphereMaps.range_upperCircle,
        TorusModel.torus_inter_torus]
      rfl
    exact ⟨⟨⟨StabilisedVertex.crossing, hc⟩,
      FarFloer.ContactIndependence.crossing_mem_spinGenerators s _⟩⟩
  have hsy : Subsingleton ((vertex f s).diagram.spinGenerators s) :=
    StabilisedVertex.subsingleton_spinGenerators s
  have : Fintype ((vertex f s).diagram.spinGenerators s) := Fintype.ofSubsingleton y
  have hsx : Subsingleton ((baseVertex f s).diagram.spinGenerators s) :=
    ⟨fun p q => Subtype.ext (Subtype.ext
      ((SphereDiagram.subsingleton_symmetricProduct _).elim _ _))⟩
  have h0 : (baseVertex f s).chainDifferential = 0 :=
    SphereDiagram.levelDifferential_levelCount_eq_zero (baseVertex f s).diagram rfl _ _ _
  have h1 : (vertex f s).chainDifferential = 0 :=
    FloerTheory.StabilisedVertexValues.chainDifferential_eq_zero f s
  -- the map of every placement
  have key : ∀ (hε : (1 / 8 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 4))
      (e : StabilisationTests.datum.ConnectedSum ⟨1 / 8, hε⟩ ≃ₜ
        StabilisationExample.stabilisedBase.Surface),
      StabilisationTests.datum.IsPlacedBy ⟨1 / 8, hε⟩ StabilisationExample.stabilisedBase
        StabilisedVertex.path e → ∀ i : f.levels,
      levelMap (pointCoefficient fun (x : (baseVertex f s).diagram.spinGenerators s)
        (y : (vertex f s).diagram.spinGenerators s) =>
          StabilisationTests.datum.AppendsCrossing ⟨1 / 8, hε⟩ e x.1.1 y.1.1) f.levels
        (Finsupp.single (x, i) 1) = Finsupp.single (y, i) (1 : ZMod 2) := by
    intro hε e he i
    refine (StabilisationTests.levelMap_pointCoefficient_single
      (G' := (vertex f s).diagram.spinGenerators s) _ x i).trans ?_
    rw [Fintype.sum_subsingleton _ y]
    refine congrArg _ (if_pos ⟨rfl, ?_⟩)
    have hsame : y.1.1 = StabilisedVertex.crossing := StabilisedVertex.coe_generator y.1
    obtain ⟨p, τ, hp, hpy⟩ := StabilisationTests.appendsCrossing_sphere ⟨1 / 8, hε⟩ x.1.1
    refine ⟨p, τ, hp, (congrArg SymmetricProductSpace.mk (funext fun j => ?_)).trans
      (hpy.trans hsame.symm)⟩
    obtain ⟨k, hk⟩ | hk : (∃ k, τ j = some k) ∨ τ j = none := by
      cases τ j <;> simp
    · exact k.elim0
    · change e ((τ j).elim _ _) = id ((τ j).elim _ _)
      rw [hk]
      exact StabilisationTests.newPart_crossing_eq StabilisationTests.datum he
        StabilisationTests.isPlacedBy_example
  refine ⟨x, y, fun φ => ⟨?_, fun hφ => ?_⟩⟩
  · rintro ⟨hε, e, _, -, he, rfl, -, T, K, hK, -, -, -, H, -, hH⟩ i
    rw [h0, h1, LinearMap.zero_comp, LinearMap.comp_zero, add_zero] at hH
    have hid := FurtherNotions.GenusOneTriangles.continuationChainMap_eq_id hK f s
    have h2 := (sub_eq_zero.1 hH).trans (congrArg (· ∘ₗ levelMap (pointCoefficient
      fun (x : (baseVertex f s).diagram.spinGenerators s)
        (y : (vertex f s).diagram.spinGenerators s) =>
          StabilisationTests.datum.AppendsCrossing ⟨1 / 8, hε⟩ e x.1.1 y.1.1) f.levels) hid)
    exact (LinearMap.congr_fun h2 _).trans (key hε e he i)
  · obtain ⟨σ, -, hε, e, he, hσ⟩ := StabilisationTests.exists_isStabilisationMap_example f s
    have hK := (NaturalityContinuationSanity.isStripFamily_const_iff (T := 1)
      StabilisationExample.stabilisedBase.exists_isNearlySymmetric.choose_spec.1).2
      (⟨StabilisedVertex.isNearlySymmetricPathFor, fun _ _ => trivial⟩ :
        StabilisedVertex.path ∈ nearlySymmetricPaths SymmetricProductSpace.mk
          StabilisationExample.stabilisedBase.nearDiagonal
          StabilisationExample.stabilisedBase.metric Set.univ)
    refine ⟨hε, e, _, σ, he, rfl, hσ, 1, fun r _ => StabilisedVertex.path r, hK,
      StabilisedVertex.isRegularStripFamily, ?_⟩
    have hid := FurtherNotions.GenusOneTriangles.continuationChainMap_eq_id hK f s
    set A : (baseVertex f s).Chains →ₗ[ZMod 2] (vertex f s).Chains := levelMap (pointCoefficient
      fun (x : (baseVertex f s).diagram.spinGenerators s)
        (y : (vertex f s).diagram.spinGenerators s) =>
          StabilisationTests.datum.AppendsCrossing ⟨1 / 8, hε⟩ e x.1.1 y.1.1) f.levels
    obtain rfl : φ = A := Finsupp.lhom_ext' fun ⟨x', i⟩ => LinearMap.ext_ring <| by
      obtain rfl : x' = x := Subsingleton.elim _ _
      exact (hφ i).trans (key hε e he i).symm
    exact (congrArg (FloerVertex.AreHomotopic _ _ A) ((congrArg (· ∘ₗ A) hid).trans
      (LinearMap.id_comp A))).mpr (homotopic_refl ⟨hσ.2.1, hσ.1⟩)

/-- Example: from the vertex of genus zero to the one of genus one the map `x ↦ x × {c}` of the
stabilisation is assigned to this move, and at the vertex of genus one the identity is a
continuation map of complexes; both vertices have a generator `x`, `y`, the stabilisation sends
`[x, i]` to `[y, i]` at every level `i`, and the destabilisation has the map back, not zero. -/
theorem exists_isStabilisationChainMap (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier) :
    ∃ (n n' : FloerVertex baseSphere f s) (K : StabilisationDatum n.diagram n.path)
      (hs : n.diagram.IsAdmissibleFor Flavour.minus s) (hgen : K.IsGeneralPosition s) (ε : ℝ)
      (J' : n'.diagram.StructurePath) (hst : IsStretchedStabilisation K ε n'.diagram J')
      (hl : IsLongNeck K ε s J') (φ : n.Chains →ₗ[ZMod 2] n'.Chains)
      (ψ : n'.Chains →ₗ[ZMod 2] n.Chains), n.diagram.genus = 0 ∧ n'.diagram.genus = 1 ∧
        (ElementaryMove.stabilisation n n' K hs hgen ε J' hst hl).IsChainMap φ ∧
        IsChainMoveComposite n n' φ ∧ n'.chainDifferential = 0 ∧
        Nonempty (n.diagram.spinGenerators s) ∧ Nonempty (n'.diagram.spinGenerators s) ∧
        (∀ x y (i : f.levels), φ (Finsupp.single (x, i) 1) = Finsupp.single (y, i) (1 : ZMod 2)) ∧
        (ElementaryMove.destabilisation n n' K hs hgen ε J' hst hl).IsChainMap ψ ∧
        ¬ (ElementaryMove.destabilisation n n' K hs hgen ε J' hst hl).IsChainMap 0 ∧
        IsContinuationChainMap n' n'.path n'.mem_generic LinearMap.id := by
  obtain ⟨x, y, h⟩ := exists_forall_isStabilisationChainMap_iff f s
  have hsy : Subsingleton ((vertex f s).diagram.spinGenerators s) :=
    StabilisedVertex.subsingleton_spinGenerators s
  have hsx : Subsingleton ((baseVertex f s).diagram.spinGenerators s) :=
    ⟨fun p q => Subtype.ext (Subtype.ext
      ((SphereDiagram.subsingleton_symmetricProduct _).elim _ _))⟩
  let φ : (baseVertex f s).Chains →ₗ[ZMod 2] (vertex f s).Chains :=
    Finsupp.lmapDomain (ZMod 2) (ZMod 2) fun p : (baseVertex f s).diagram.spinGenerators s ×
      f.levels => (y, p.2)
  let ψ : (vertex f s).Chains →ₗ[ZMod 2] (baseVertex f s).Chains :=
    Finsupp.lmapDomain (ZMod 2) (ZMod 2) fun p : (vertex f s).diagram.spinGenerators s ×
      f.levels => (x, p.2)
  have hval : ∀ x i, φ (Finsupp.single (x, i) 1) = Finsupp.single (y, i) (1 : ZMod 2) :=
    fun _ _ => Finsupp.mapDomain_single
  have hφ := (h φ).2 (hval x)
  have h₁ : ψ ∘ₗ φ = LinearMap.id := Finsupp.lhom_ext fun ⟨x', i⟩ r => by
    obtain rfl : x' = x := Subsingleton.elim _ _
    exact (congrArg ψ Finsupp.mapDomain_single).trans Finsupp.mapDomain_single
  have h₂ : φ ∘ₗ ψ = LinearMap.id := Finsupp.lhom_ext fun ⟨y', i⟩ r => by
    obtain rfl : y' = y := Subsingleton.elim _ _
    exact (congrArg φ Finsupp.mapDomain_single).trans Finsupp.mapDomain_single
  have hφ' := hφ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, he, -⟩ := hφ'
  have hback : ∀ (A : Module.End (ZMod 2) (baseVertex f s).Chains)
      (B : Module.End (ZMod 2) (vertex f s).Chains), φ ∘ₗ A = B ∘ₗ φ → ψ ∘ₗ B = A ∘ₗ ψ :=
    fun A B h =>
      calc ψ ∘ₗ B = (ψ ∘ₗ B) ∘ₗ (φ ∘ₗ ψ) := by rw [h₂, LinearMap.comp_id]
        _ = ψ ∘ₗ (B ∘ₗ φ) ∘ₗ ψ := rfl
        _ = ψ ∘ₗ (φ ∘ₗ A) ∘ₗ ψ := by rw [h]
        _ = (ψ ∘ₗ φ) ∘ₗ A ∘ₗ ψ := rfl
        _ = A ∘ₗ ψ := by rw [h₁, LinearMap.id_comp]
  have hinv : (baseVertex f s).IsHomotopyInverse (vertex f s) φ ψ :=
    ⟨he, ⟨hback _ _ he.1, hback _ _ he.2⟩,
      by rw [h₁]; exact homotopic_refl (isEquivariantChainMap_id _ _),
      by rw [h₂]; exact homotopic_refl (isEquivariantChainMap_id _ _)⟩
  obtain ⟨i⟩ : Nonempty f.levels := by
    rcases f.levels_eq with e | e | e | e <;> rw [e]
    exacts [⟨⟨0, rfl⟩⟩, ⟨⟨0, le_refl (0 : ℤ)⟩⟩, ⟨⟨-1, show (-1 : ℤ) < 0 by norm_num⟩⟩,
      ⟨⟨0, trivial⟩⟩]
  have hs : (baseVertex f s).diagram.IsAdmissibleFor Flavour.minus s :=
    (baseVertex Flavour.minus s).isAdmissible
  have hμ : (ElementaryMove.stabilisation (baseVertex f s) (vertex f s) StabilisationTests.datum hs
      (StabilisationTests.isGeneralPosition_datum s) (1 / 8) StabilisedVertex.path
      (SystemSanity.isLongNeck_example s).1 (SystemSanity.isLongNeck_example s).2).IsChainMap φ :=
    hφ
  refine ⟨baseVertex f s, vertex f s, StabilisationTests.datum, hs,
    StabilisationTests.isGeneralPosition_datum s, 1 / 8, StabilisedVertex.path,
    (SystemSanity.isLongNeck_example s).1, (SystemSanity.isLongNeck_example s).2, φ, ψ, rfl, rfl,
    hμ, .move _ φ hμ, FloerTheory.StabilisedVertexValues.chainDifferential_eq_zero f s, ⟨x⟩, ⟨y⟩,
    fun x' y' i => ?_, ⟨φ, hφ, hinv⟩, fun ⟨χ, _, hχ⟩ => ?_, isContinuationChainMap_id _⟩
  · obtain rfl : y' = y := Subsingleton.elim _ _
    exact hval x' i
  · have h := hχ.2.2.1
    rw [LinearMap.zero_comp] at h
    exact not_areHomotopic_id_zero _ rfl x i (homotopic_symm h)

/-- Non-example: at the vertex of genus zero of the sphere a map that does not commute with the
variable is no composite along chains of moves. -/
theorem exists_not_isChainMoveComposite :
    ∃ (n : FloerVertex baseSphere Flavour.minus SphereVertices.frameClass)
      (φ : n.Chains →ₗ[ZMod 2] n.Chains),
      IsChainMoveComposite n n LinearMap.id ∧ ¬ IsChainMoveComposite n n φ := by
  have : PreconnectedSpace SphereDiagram.analyticDiagram.Surface :=
    inferInstanceAs (PreconnectedSpace (OnePoint ℂ))
  obtain ⟨J, hJ⟩ := GenericPaths.nonempty_of_genus_eq_zero SphereDiagram.analyticDiagram rfl
  let n : FloerVertex baseSphere Flavour.minus SphereVertices.frameClass :=
    ⟨SphereDiagram.analyticDiagram, J, rfl,
      SphereVertices.isAdmissibleFor_of_genus_eq_zero _ rfl _ _, hJ⟩
  let x : n.diagram.spinGenerators SphereVertices.frameClass :=
    ⟨_, SphereDiagram.spinGenerators_nonempty.some_mem⟩
  let q : n.diagram.spinGenerators SphereVertices.frameClass × Flavour.minus.levels :=
    (x, ⟨-1, show (-1 : ℤ) < 0 by norm_num⟩)
  let p : n.diagram.spinGenerators SphereVertices.frameClass × Flavour.minus.levels :=
    (x, ⟨-2, show (-2 : ℤ) < 0 by norm_num⟩)
  let φ : n.Chains →ₗ[ZMod 2] n.Chains :=
    (Finsupp.lsingle (R := ZMod 2) q).comp (Finsupp.lapply q)
  refine ⟨n, φ, .refl n, fun hφ => ?_⟩
  have hU : n.chainU (Finsupp.single q 1) = Finsupp.single p 1 := by
    have hm : (q.2 : ℤ) - 1 ∈ Flavour.minus.levels := show (-1 : ℤ) - 1 < 0 by norm_num
    have e : lowerLevel (ZMod 2) _ Flavour.minus.levels (Finsupp.single q (1 : ZMod 2)) =
        Finsupp.single p 1 := by
      simp only [lowerLevel, Finsupp.linearCombination_single, one_smul, dif_pos hm]
      exact congrArg (fun k => Finsupp.single (x, k) (1 : ZMod 2)) (Subtype.ext (by simp [q]))
    exact e
  have hne : p ≠ q := fun e => by simpa [p, q] using congrArg (fun a => (a.2 : ℤ)) e
  have e₁ : φ (Finsupp.single q 1) = Finsupp.single q (1 : ZMod 2) :=
    congrArg (Finsupp.single q) Finsupp.single_eq_same
  have e₂ : φ (Finsupp.single p 1) = 0 :=
    (congrArg (Finsupp.single q) (Finsupp.single_eq_of_ne hne.symm)).trans (Finsupp.single_zero q)
  have hc : φ (n.chainU (Finsupp.single q 1)) = n.chainU (φ (Finsupp.single q 1)) :=
    LinearMap.congr_fun (composite_isChainMap hφ).1 (Finsupp.single q 1)
  rw [hU, e₁, e₂, hU] at hc
  exact one_ne_zero (Finsupp.single_eq_zero.1 hc.symm)

/-- Example of a chain of two moves with ends that no single move joins: on the sphere a half turn
carries the turned diagram of genus zero to the diagram, which is then stabilised. -/
theorem exists_isChainMoveComposite_not_move (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier) :
    ∃ (n n' : FloerVertex baseSphere f s) (φ : n.Chains →ₗ[ZMod 2] n'.Chains),
      IsChainMoveComposite n n' φ ∧ n ≠ n' ∧ IsEmpty (ElementaryMove n n') ∧
        IsEmpty (ElementaryMove n' n) := by
  have hd := SphereVertices.isIsotopicToId_turn
  have hs := FloerTheory.NaturalitySystem.pushesForward_of_isIsotopicToId hd s
  let n := (baseVertex f s).push SphereVertices.turn hs
  have ht : (SphereVertices.turn.comp SphereVertices.turn).toDiffeomorph =
      Diffeomorph.refl (𝓡 3) baseSphere.carrier ∞ := Diffeomorph.ext fun q => Subtype.ext <| by
    change SphereVertices.halfTurn (SphereVertices.halfTurn q.1) = q.1
    ext i
    fin_cases i <;> simp [SphereVertices.halfTurn_apply]
  have t : n.IsImage SphereVertices.turn (baseVertex f s) := (FloerVertex.isImage_push_iff hs).2
    ⟨_, ht ▸ DiagramImageSanity.isTransport_id _ _⟩
  obtain ⟨φ, hφ⟩ := exists_isChainMap_tautological hd t
  obtain ⟨x, y, h⟩ := exists_forall_isStabilisationChainMap_iff f s
  let ψ : (baseVertex f s).Chains →ₗ[ZMod 2] (vertex f s).Chains :=
    Finsupp.lmapDomain (ZMod 2) (ZMod 2) fun p => (y, p.2)
  have hψ : (ElementaryMove.stabilisation (baseVertex f s) (vertex f s) StabilisationTests.datum
      (baseVertex .minus s).isAdmissible (StabilisationTests.isGeneralPosition_datum s) (1 / 8)
      StabilisedVertex.path (SystemSanity.isLongNeck_example s).1
      (SystemSanity.isLongNeck_example s).2).IsChainMap ψ :=
    (h ψ).2 fun _ => Finsupp.mapDomain_single
  -- no stabilisation joins the ends
  have key : ∀ (K : StabilisationDatum n.diagram n.path) (ε : ℝ)
      (J' : (vertex f s).diagram.StructurePath), ¬ IsLongNeck K ε s J' := by
    rintro K ε J' ⟨⟨-, hε, h, hh⟩, -⟩
    exact FloerTheory.NaturalitySystem.not_isPlacedBy_turned StabilisationTests.datum
      StabilisationTests.isPlacedBy_example rfl SphereVertices.turn.map_basepoint K ⟨ε, hε⟩ J' h hh
  refine ⟨n, vertex f s, ψ ∘ₗ φ, .trans (.move _ φ hφ) (.move _ ψ hψ), fun e => ?_, ⟨fun μ => ?_⟩,
    ⟨fun μ => ?_⟩⟩
  · exact zero_ne_one (congrArg (fun n => n.diagram.genus) e)
  · rcases SystemSanity.genus_of_move μ with e | ⟨-, -, K, ε, J', -, hl⟩ | ⟨e, -⟩
    · exact one_ne_zero e
    · exact key K ε J' hl
    · exact absurd (show 0 = 1 + 1 from e) (by decide)
  · rcases SystemSanity.genus_of_move μ with e | ⟨e, -⟩ | ⟨-, -, K, ε, J', -, hl⟩
    · exact zero_ne_one e
    · exact absurd (show 0 = 1 + 1 from e) (by decide)
    · exact key K ε J' hl

/-- Example: the step of the diagram of genus zero to itself with no circles in the third family
has as triangle maps of complexes exactly the maps homotopic to the identity, for either family of
circles, and for the minus flavour zero is neither. -/
theorem exists_isUpperChainMap_isLowerChainMap :
    ∃ (n : FloerVertex baseSphere Flavour.minus SphereVertices.frameClass)
      (σ : UpperTriangleStep Flavour.minus SphereVertices.frameClass n.diagram n.path n.diagram
        n.path)
      (τ : LowerTriangleStep Flavour.minus SphereVertices.frameClass n.diagram n.path n.diagram
        n.path),
      (IsUpperChainMap n n σ LinearMap.id ∧ ¬ IsUpperChainMap n n σ 0) ∧
        IsLowerChainMap n n τ LinearMap.id ∧ ¬ IsLowerChainMap n n τ 0 := by
  have : PreconnectedSpace StabilisationExample.base.Surface :=
    inferInstanceAs (PreconnectedSpace (OnePoint ℂ))
  obtain ⟨J, hJ⟩ := GenericPaths.nonempty_of_genus_eq_zero StabilisationExample.base rfl
  let n : FloerVertex baseSphere Flavour.minus SphereVertices.frameClass :=
    ⟨StabilisationExample.base, J, rfl,
      SphereVertices.isAdmissibleFor_of_genus_eq_zero _ rfl _ _, hJ⟩
  obtain ⟨σ, -⟩ := TriangleStepSanity.exists_upper_isMap_id Flavour.minus
    SphereVertices.frameClass J
  obtain ⟨τ, -⟩ := TriangleStepSanity.exists_lower_isMap_id Flavour.minus
    SphereVertices.frameClass J
  have hsub : Subsingleton (SymmetricProductSpace StabilisationExample.base.Surface 0) :=
    SphereDiagram.subsingleton_symmetricProduct _
  have : Subsingleton ↥(n.diagram.spinGenerators SphereVertices.frameClass) :=
    ⟨fun _ _ => Subtype.ext (Subtype.ext (hsub.elim _ _))⟩
  have carries : ∀ (h : n.diagram.Surface ≃ₜ n.diagram.Surface)
      (v w : SymmetricProductSpace n.diagram.Surface (n.diagram.genus + 1 - 1)),
      Carries h v w := by
    intro h v w
    obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective v
    exact ⟨p, Equiv.refl _, hp, hsub.elim _ _⟩
  have hu : ∀ K θ, IsTopGenerator (Set.range ∘ n.diagram.upper) (Set.range ∘ σ.third)
      n.diagram.basepoint K θ → ∀ F,
      levelMap (σ.coefficient F θ) Flavour.minus.levels = LinearMap.id := by
    intro K θ hθ F
    obtain rfl := (TopGeneratorSanity.isTopGenerator_iff _ _ _ _ _).1 hθ
    refine GenusZeroTriangles.levelMap_eq_id _ fun x y k => ?_
    unfold UpperTriangleStep.coefficient
    refine (finsum_eq_single _ (TopGeneratorSanity.origin (Set.range ∘ n.diagram.lower)
      (Set.range ∘ σ.third)) fun v hv => absurd (TopGeneratorSanity.eq_origin _ _ v) hv).trans ?_
    refine (if_pos (carries _ _ _)).trans ?_
    refine (Finsupp.sum_single_index (zero_mul _)).trans ?_
    refine (one_mul _).trans ((congrArg Nat.cast
      (GenusZeroTriangles.ncard_counted (n.diagram.basepoint) F (k + 0))).trans ?_)
    split_ifs <;> simp_all
  have hl : ∀ K θ, IsTopGenerator (Set.range ∘ τ.third) (Set.range ∘ n.diagram.lower)
      n.diagram.basepoint K θ → ∀ F,
      levelMap (τ.coefficient F θ) Flavour.minus.levels = LinearMap.id := by
    intro K θ hθ F
    obtain rfl := (TopGeneratorSanity.isTopGenerator_iff _ _ _ _ _).1 hθ
    refine GenusZeroTriangles.levelMap_eq_id _ fun x y k => ?_
    unfold LowerTriangleStep.coefficient
    refine (finsum_eq_single _ (TopGeneratorSanity.origin (Set.range ∘ τ.third)
      (Set.range ∘ n.diagram.upper)) fun v hv => absurd (TopGeneratorSanity.eq_origin _ _ v) hv
      ).trans ?_
    refine (if_pos (carries _ _ _)).trans ?_
    refine (Finsupp.sum_single_index (zero_mul _)).trans ?_
    refine (one_mul _).trans ((congrArg Nat.cast
      (GenusZeroTriangles.ncard_counted (n.diagram.basepoint) F (k + 0))).trans ?_)
    split_ifs <;> simp_all
  obtain ⟨F, h₁, h₂, -⟩ := σ.exists_isNearlySymmetric
  obtain ⟨G, g₁, -, g₃⟩ := τ.exists_isNearlySymmetric
  have hid : n.AreHomotopic n LinearMap.id LinearMap.id :=
    homotopic_refl (isEquivariantChainMap_id _ _)
  have hne : ¬ n.AreHomotopic n 0 LinearMap.id := fun h => not_areHomotopic_id_zero n rfl
    ⟨_, SphereDiagram.spinGenerators_nonempty.some_mem⟩ ⟨-1, show (-1 : ℤ) < 0 by norm_num⟩
    (homotopic_symm h)
  refine ⟨n, σ, τ, ⟨⟨Set.univ, IsGδ.univ, dense_univ, fun J₂ _ =>
      ⟨⟨_, (TopGeneratorSanity.isTopGenerator_iff _ _ _ _ _).2 rfl⟩, fun θ hθ =>
        GenusZeroTriangles.holdsForGenericTriangleFamily h₁ h₂ _ _ _ fun K => ?_⟩⟩, fun h => ?_⟩,
    ⟨Set.univ, IsGδ.univ, dense_univ, fun J₂ _ =>
      ⟨⟨_, (TopGeneratorSanity.isTopGenerator_iff _ _ _ _ _).2 rfl⟩, fun θ hθ =>
        GenusZeroTriangles.holdsForGenericTriangleFamily g₃ g₁ _ _ _ fun K => ?_⟩⟩, fun h => ?_⟩
  · exact (hu _ θ hθ K).symm ▸ hid
  · unfold IsUpperChainMap at h
    obtain ⟨_, -, -, ⟨θ, hθ⟩, hφ⟩ :=
      GenericPathSanity.exists_of_holdsForGenericPath_mk (U := ⊤) h
    obtain ⟨⟨K, hK⟩, 𝒢, -, hd', hP⟩ := hφ θ hθ 1 le_rfl
    obtain ⟨K', hK'⟩ := hd'.nonempty_iff.2 ⟨⟨K, hK⟩⟩
    exact hne (hu _ θ hθ K'.1 ▸ hP K' hK')
  · exact (hl _ θ hθ K).symm ▸ hid
  · unfold IsLowerChainMap at h
    obtain ⟨_, -, -, ⟨θ, hθ⟩, hφ⟩ :=
      GenericPathSanity.exists_of_holdsForGenericPath_mk (U := ⊤) h
    obtain ⟨⟨K, hK⟩, 𝒢, -, hd', hP⟩ := hφ θ hθ 1 le_rfl
    obtain ⟨K', hK'⟩ := hd'.nonempty_iff.2 ⟨⟨K, hK⟩⟩
    exact hne (hl _ θ hθ K'.1 ▸ hP K' hK')

/-- Value: in genus zero the triangle maps of a step of the upper circles are, for every flavour
and every step, the maps homotopic to the identification of the generators by the surfaces, with
no shift of level: the one triangle misses the basepoint and the top generator sits at level
zero. -/
theorem isUpperChainMap_iff_genus_zero {X : BasedThreeManifold} {f : Flavour}
    {s : Manifold.VectorFieldClass (𝓡 3) X.carrier} {n n' : FloerVertex X f s}
    (σ : UpperTriangleStep f s n.diagram n.path n'.diagram n'.path) (h0 : n.diagram.genus = 0)
    (φ : n.Chains →ₗ[ZMod 2] n'.Chains) :
    IsUpperChainMap n n' σ φ ↔ n.AreHomotopic n' φ (levelMap (pointCoefficient
      fun (x : n.diagram.spinGenerators s) (y : n'.diagram.spinGenerators s) =>
        Carries σ.surfaceEquiv x.1.1 y.1.1) f.levels) :=
  FloerTheory.TriangleChainMaps.isUpperChainMap_iff σ h0 φ

/-- The same value for a step of the lower circles. -/
theorem isLowerChainMap_iff_genus_zero {X : BasedThreeManifold} {f : Flavour}
    {s : Manifold.VectorFieldClass (𝓡 3) X.carrier} {n n' : FloerVertex X f s}
    (σ : LowerTriangleStep f s n.diagram n.path n'.diagram n'.path) (h0 : n.diagram.genus = 0)
    (φ : n.Chains →ₗ[ZMod 2] n'.Chains) :
    IsLowerChainMap n n' σ φ ↔ n.AreHomotopic n' φ (levelMap (pointCoefficient
      fun (x : n.diagram.spinGenerators s) (y : n'.diagram.spinGenerators s) =>
        Carries σ.surfaceEquiv x.1.1 y.1.1) f.levels) :=
  FloerTheory.TriangleChainMaps.isLowerChainMap_iff σ h0 φ

open FurtherNotions.GenusOneTriangles in
/-- Value in genus one: for a finger move of the upper circle of the standard diagram of the
three-sphere the two diagrams have one generator each, `x` and `v`, at different points of the
torus, and the triangle maps are the maps that send `[x, i]` to `[v, i]` at every level `i`.  One
holomorphic triangle is counted, with `x`, the top generator and `v` at its corners; it has index
zero and misses the basepoint. -/
theorem exists_forall_isUpperChainMap_iff (f : Flavour) :
    ∃ (X : BasedThreeManifold) (s : Manifold.VectorFieldClass (𝓡 3) X.carrier)
      (n n' : FloerVertex X f s) (σ : UpperTriangleStep f s n.diagram n.path n'.diagram n'.path)
      (x : n.diagram.spinGenerators s) (v : n'.diagram.spinGenerators s),
      n.diagram.genus = 1 ∧ (n.chainDifferential = 0 ∧ n'.chainDifferential = 0) ∧
        ((∀ y, y = x) ∧ ∀ y, y = v) ∧ ¬ Carries σ.surfaceEquiv x.1.1 v.1.1 ∧
        ∀ φ : n.Chains →ₗ[ZMod 2] n'.Chains, IsUpperChainMap n n' σ φ ↔
          ∀ i : f.levels, φ (Finsupp.single (x, i) 1) = Finsupp.single (v, i) (1 : ZMod 2) := by
  -- the basepoint stays a variable, so that no coordinates are compared
  obtain ⟨b, hb⟩ : ∃ b, StabilisationExample.torusEmbed CliffordFinger.point = b := ⟨_, rfl⟩
  let s : baseSphere.SpinClass := SphereVertices.frameClass
  obtain ⟨h1, h1'⟩ := subsingleton_upper f s hb
  exact ⟨sphereAt b, s, upperVertex hb f s, upperImageVertex hb f s,
    (FingerSteps.upperStep f s _ _).withBasepoint b, FingerSteps.upperSource s,
    FingerSteps.upperTarget s, rfl, chainDifferential_upper f s hb,
    ⟨fun _ => h1.elim _ _, fun _ => h1'.elim _ _⟩, not_carries.1, isUpperChainMap_iff f s hb⟩

open FurtherNotions.GenusOneTriangles in
/-- The same value for a finger move of the lower circle, with the top generator before `x` in the
order of the corners. -/
theorem exists_forall_isLowerChainMap_iff (f : Flavour) :
    ∃ (X : BasedThreeManifold) (s : Manifold.VectorFieldClass (𝓡 3) X.carrier)
      (n n' : FloerVertex X f s) (σ : LowerTriangleStep f s n.diagram n.path n'.diagram n'.path)
      (x : n.diagram.spinGenerators s) (v : n'.diagram.spinGenerators s),
      n.diagram.genus = 1 ∧ (n.chainDifferential = 0 ∧ n'.chainDifferential = 0) ∧
        ((∀ y, y = x) ∧ ∀ y, y = v) ∧ ¬ Carries σ.surfaceEquiv x.1.1 v.1.1 ∧
        ∀ φ : n.Chains →ₗ[ZMod 2] n'.Chains, IsLowerChainMap n n' σ φ ↔
          ∀ i : f.levels, φ (Finsupp.single (x, i) 1) = Finsupp.single (v, i) (1 : ZMod 2) := by
  obtain ⟨b, hb⟩ : ∃ b, StabilisationExample.torusEmbed
    (CliffordFinger.swap CliffordFinger.point) = b := ⟨_, rfl⟩
  let s : baseSphere.SpinClass := SphereVertices.frameClass
  obtain ⟨h1, h1'⟩ := subsingleton_lower f s hb
  exact ⟨sphereAt b, s, lowerVertex hb f s, lowerImageVertex hb f s,
    (FingerSteps.lowerStep f s _ _).withBasepoint b, FingerSteps.lowerSource s,
    FingerSteps.lowerTarget s, rfl, chainDifferential_lower f s hb,
    ⟨fun _ => h1.elim _ _, fun _ => h1'.elim _ _⟩, not_carries.2, isLowerChainMap_iff f s hb⟩

/-- Law: a stabilisation map of complexes goes to a vertex placed from the first one: near the
basepoint the lower handlebodies of the two agree.  So no map to a vertex with other handlebodies
there is one. -/
theorem eventually_mem_lowerBody_of_isStabilisationChainMap {X : BasedThreeManifold} {f : Flavour}
    {s : Manifold.VectorFieldClass (𝓡 3) X.carrier} {n n' : FloerVertex X f s}
    (K : StabilisationDatum n.diagram n.path) (ε : ℝ) (J' : n'.diagram.StructurePath)
    (φ : n.Chains →ₗ[ZMod 2] n'.Chains) (h : IsStabilisationChainMap n n' K ε J' φ) :
    ∀ᶠ q in nhds (n.diagram.inclusion n.diagram.basepoint),
      q ∈ n'.diagram.lowerBody ↔ q ∈ n.diagram.lowerBody :=
  have ⟨_, _, _, _, hp, _⟩ := h
  FloerTheory.NaturalitySystem.eventually_mem_lowerBody_iff_of_isPlacedBy K hp

/-- Examples and non-examples for the other moves: at a vertex of genus zero of the sphere the
identity is assigned to the change of its path to itself and to the change of its data to
themselves, and zero to neither. -/
theorem exists_isChainMap_continuation_deformation :
    ∃ (n : FloerVertex baseSphere Flavour.minus SphereVertices.frameClass)
      (joined : IsJoinedByDeformation n.diagram n.path n.diagram n.path),
      ((ElementaryMove.continuation n n.path n.mem_generic).IsChainMap LinearMap.id ∧
        ¬ (ElementaryMove.continuation n n.path n.mem_generic).IsChainMap 0) ∧
      (ElementaryMove.deformation n n joined).IsChainMap LinearMap.id ∧
        ¬ (ElementaryMove.deformation n n joined).IsChainMap 0 := by
  have : PreconnectedSpace SphereDiagram.analyticDiagram.Surface :=
    inferInstanceAs (PreconnectedSpace (OnePoint ℂ))
  obtain ⟨J, hJ⟩ := GenericPaths.nonempty_of_genus_eq_zero SphereDiagram.analyticDiagram rfl
  let n : FloerVertex baseSphere Flavour.minus SphereVertices.frameClass :=
    ⟨SphereDiagram.analyticDiagram, J, rfl,
      SphereVertices.isAdmissibleFor_of_genus_eq_zero _ rfl _ _, hJ⟩
  have hd : n.diagram.genus + 1 - 1 = 0 := rfl
  have hsub : Subsingleton (SymmetricProductSpace n.diagram.Surface (n.diagram.genus + 1 - 1)) :=
    SphereDiagram.subsingleton_symmetricProduct _
  have : Subsingleton ↥(n.diagram.spinGenerators SphereVertices.frameClass) :=
    ⟨fun _ _ => Subtype.ext (Subtype.ext (hsub.elim _ _))⟩
  have hne : ¬ n.AreHomotopic n 0 LinearMap.id := fun h => not_areHomotopic_id_zero n rfl
    ⟨_, SphereDiagram.spinGenerators_nonempty.some_mem⟩ ⟨-1, show (-1 : ℤ) < 0 by norm_num⟩
    (homotopic_symm h)
  have hr := FloerTheory.ContinuationEdge.isRegularStripFamily_of_eq_zero hd
    (Set.range ∘ n.diagram.lower) (Set.range ∘ n.diagram.upper) fun r _ => n.path r
  have hC := isContinuationChainMap_self_iff n hr
    fun _ _ K _ x y k => FloerTheory.ContinuationEdge.continuationCount_of_eq_zero hd _ _ _ K _ _ k
  have hdef : ∀ (F : n.diagram.SymProduct → n.diagram.SymProduct)
      (K : StripFamily 𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ) n.diagram.SymProduct),
      deformationChainMap Flavour.minus SphereVertices.frameClass F K = LinearMap.id := by
    intro F K
    refine GenusZeroTriangles.levelMap_eq_id _ fun x y k => ?_
    show (∑ᶠ x' ∈ F ⁻¹' {y.1.1}, continuationCount _ _ _ K x.1.1 x' k) = _
    rw [show F ⁻¹' {y.1.1} = {x.1.1} from Set.ext fun z =>
      iff_of_true (hsub.elim _ _) (hsub.elim _ _), finsum_mem_singleton]
    exact FloerTheory.ContinuationEdge.continuationCount_of_eq_zero hd _ _ _ K _ _ k
  obtain ⟨U, hU, hJU⟩ := n.mem_generic.2.1
  have hgen := DeformationSanity.isGenericDeformation_const_of_stripFamily n.diagram
    n.path n.path 1 (fun r _ => n.path r) hU
    ((NaturalityContinuationSanity.isStripFamily_const_iff
      n.diagram.exists_isNearlySymmetric.choose_spec.1).2
      (⟨n.mem_generic.1, hJU⟩ : n.path ∈ nearlySymmetricPaths SymmetricProductSpace.mk
        n.diagram.nearDiagonal n.diagram.metric U)) hr
  have hid : n.AreHomotopic n LinearMap.id LinearMap.id :=
    homotopic_refl (isEquivariantChainMap_id _ _)
  refine ⟨n, ⟨1, _, _, id, _, hgen⟩,
    ⟨(hC LinearMap.id).2 hid, fun h => hne ((hC 0).1 h)⟩,
    ⟨1, _, _, id, _, hgen, (hdef _ _).symm ▸ hid⟩, fun ⟨_, _, _, F, K, _, h⟩ => hne ?_⟩
  rwa [hdef] at h

/-- Examples and non-examples for the triangle moves: at vertices of genus zero of the sphere the
identity is assigned to a move of either family of circles and zero is not. -/
theorem exists_isChainMap_upper_lower :
    (∃ (n : FloerVertex baseSphere Flavour.minus SphereVertices.frameClass)
      (σ : UpperTriangleStep Flavour.minus SphereVertices.frameClass n.diagram n.path n.diagram
        n.path),
      (ElementaryMove.upper n n σ).IsChainMap LinearMap.id ∧
        ¬ (ElementaryMove.upper n n σ).IsChainMap 0) ∧
    ∃ (n : FloerVertex baseSphere Flavour.minus SphereVertices.frameClass)
      (τ : LowerTriangleStep Flavour.minus SphereVertices.frameClass n.diagram n.path n.diagram
        n.path),
      (ElementaryMove.lower n n τ).IsChainMap LinearMap.id ∧
        ¬ (ElementaryMove.lower n n τ).IsChainMap 0 :=
  FloerTheory.TriangleChainMaps.exists_isTriangleChainMap_id_not_zero

end Sphere

end Vertices

end FloerAnalysis.ChainSystemSanity
