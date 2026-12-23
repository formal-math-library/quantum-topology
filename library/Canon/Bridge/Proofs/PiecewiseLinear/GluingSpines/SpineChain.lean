import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.GluingChainReduced
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.MoveChain
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Realised
import Canon.Lemmas.Topology.TetrahedralGluing.EndpointConditions

/-!
# From homeomorphic gluings to moves of special spines

When the glued spaces of two gluings are homeomorphic off their vertices, and every gluing of
the same punctured space has a dual spine which is a special spine of a manifold, special spines
realising the two dual spines are joined by moves of spines.

* `TetrahedralGluing.nonempty_plEquiv_of_isSpineRealisation`: one gluing, one spine.
* `TetrahedralGluing.exists_spineMoves_of_homeomorph`: the moves of spines.
-/

noncomputable section

open Set Geometry Canon Canon.Ends Canon.GluingSpines
open Geometry.SimplicialComplex (IsSpecialSpine IsSpineMoveTwoThree IsSpineMoveThreeTwo PLEquiv)

namespace TetrahedralGluing

/-- A gluing is in one piece when its space less the vertices is. -/
theorem isJoined_of_preconnected_compl {σ : Type} (K : TetrahedralGluing σ)
    [PreconnectedSpace ↥(range fun x : σ × Fin 4 => K.vertex x.1 x.2)ᶜ] : K.IsJoined := by
  classical
  intro s t
  let F : K.space → Bool := Quot.lift (fun p => decide (Relation.EqvGen K.Adjacent s p.1))
    fun p q h => by
      obtain ⟨a, -, hq, -⟩ := h
      have hst : Relation.EqvGen K.Adjacent p.1 q.1 := .rel _ _ ⟨a, hq⟩
      exact decide_eq_decide.2 ⟨fun h => .trans _ _ _ h hst,
        fun h => .trans _ _ _ h hst.symm⟩
  have hF : Continuous F := continuous_quot_lift _ (continuous_sigma fun r =>
    continuous_const (y := decide (Relation.EqvGen K.Adjacent s r)))
  let mid : stdSimplex ℝ (Fin 4) := ⟨fun _ => 1 / 4, fun _ => by norm_num, by simp⟩
  have hmid : ∀ r, Quot.mk K.Glued ⟨r, mid⟩ ∈ (range fun x : σ × Fin 4 => K.vertex x.1 x.2)ᶜ := by
    rintro r ⟨⟨u, a⟩, he⟩
    have := mem_of_mk_eq (G := K) (S := {p | ∀ c, (p.2 : Fin 4 → ℝ) c ≠ 0})
      (fun p hp q hpq => by
        obtain ⟨c, hc, -⟩ := hpq
        exact absurd hc (hp c))
      (p := ⟨r, mid⟩) (fun c => (by norm_num : (1 / 4 : ℝ) ≠ 0)) he.symm
    exact this (a + 1) (by simp)
  have := PreconnectedSpace.constant ‹_› (hF.comp continuous_subtype_val)
    (x := ⟨_, hmid t⟩) (y := ⟨_, hmid s⟩)
  simpa [F, Relation.EqvGen.refl] using this

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A piecewise affine map between polyhedra of finite complexes is a PL map. -/
theorem isPLMap_of_isPiecewiseAffineOn {X : SimplicialComplex ℝ E} (hX : X.faces.Finite)
    {g : E → F} (hg : IsPiecewiseAffineOn g X.space) {f : X.space → F} (hf : ∀ x, f x = g x) :
    X.IsPLMap f := by
  obtain ⟨X', hX', hsub, haff⟩ := exists_subdivision_affineOn hX hg
  refine ⟨hX, X', hX', hsub.space_eq, fun s hs ↦ ?_⟩
  obtain ⟨a, ha⟩ := haff s hs
  exact ⟨a, fun x hx ↦ (hf x).trans (ha hx)⟩

variable {σ : Type} [Finite σ] {K : TetrahedralGluing σ}

/-- The map between two realised dual spines of one gluing is piecewise affine. -/
theorem IsSpineRealisation.exists_change {R : K.space → E} {P : SimplicialComplex ℝ E}
    {R' : K.space → F} {Q : SimplicialComplex ℝ F} (h : K.IsSpineRealisation R P)
    (h' : K.IsSpineRealisation R' Q) :
    ∃ g : E → F, IsPiecewiseAffineOn g P.space ∧ ∀ x ∈ K.spineSet, g (R x) = R' x := by
  classical
  rcases K.spineSet.eq_empty_or_nonempty with he | ⟨x₀, -⟩
  · exact ⟨fun _ ↦ 0, by simp [← h.image_eq, he, IsPiecewiseAffineOn], by simp [he]⟩
  have : Nonempty K.space := ⟨x₀⟩
  let g : E → F := R' ∘ Function.invFunOn R K.spineSet
  have hg : ∀ x ∈ K.spineSet, g (R x) = R' x := fun x hx ↦ by
    simp only [g, Function.comp_apply, h.injOn.leftInvOn_invFunOn hx]
  refine ⟨g, ?_, hg⟩
  rw [← h.image_eq, K.spineSet_eq_iUnion, image_iUnion]
  simp_rw [image_image]
  have hmem : ∀ t, ∀ x ∈ butterflySet, K.pointIn t x ∈ K.spineSet := fun t x hx ↦ by
    rw [K.spineSet_eq_iUnion]
    exact mem_iUnion.2 ⟨t, mem_image_of_mem _ hx⟩
  refine isPiecewiseAffineOn_of_finite_cover
    (fun t ↦ (isCompact_of_isCompactPolyhedron (isCompactPolyhedron_image
      isCompactPolyhedron_butterflySet (h.isPiecewiseAffineOn t))).isClosed)
    subset_rfl fun t ↦ ?_
  exact (isPiecewiseAffineOn_of_comp_polyhedron isCompactPolyhedron_butterflySet
    (h.isPiecewiseAffineOn t) (h'.isPiecewiseAffineOn t)
    fun x hx ↦ hg _ (hmem t x hx)).mono inter_subset_right

/-- Two realised dual spines of one gluing are PL homeomorphic. -/
theorem nonempty_plEquiv_of_isSpineRealisation {R : K.space → E} {P : SimplicialComplex ℝ E}
    {R' : K.space → F} {Q : SimplicialComplex ℝ F} (hP : P.faces.Finite) (hQ : Q.faces.Finite)
    (h : K.IsSpineRealisation R P) (h' : K.IsSpineRealisation R' Q) :
    Nonempty (PLEquiv P Q) := by
  obtain ⟨g, hgP, hg⟩ := h.exists_change h'
  obtain ⟨g', hgQ, hg'⟩ := h'.exists_change h
  have hmaps : ∀ x ∈ P.space, g x ∈ Q.space ∧ g' (g x) = x := fun x hx ↦ by
    obtain ⟨z, hz, rfl⟩ := h.image_eq.superset hx
    rw [hg z hz, hg' z hz]
    exact ⟨h'.image_eq.subset (mem_image_of_mem R' hz), rfl⟩
  have hmaps' : ∀ y ∈ Q.space, g' y ∈ P.space ∧ g (g' y) = y := fun y hy ↦ by
    obtain ⟨z, hz, rfl⟩ := h'.image_eq.superset hy
    rw [hg' z hz, hg z hz]
    exact ⟨h.image_eq.subset (mem_image_of_mem R hz), rfl⟩
  exact ⟨{
    toFun := fun x ↦ ⟨g x, (hmaps x x.2).1⟩
    invFun := fun y ↦ ⟨g' y, (hmaps' y y.2).1⟩
    left_inv := fun x ↦ Subtype.ext (hmaps x x.2).2
    right_inv := fun y ↦ Subtype.ext (hmaps' y y.2).2
    isPLMap_toFun := isPLMap_of_isPiecewiseAffineOn hP hgP fun _ ↦ rfl
    isPLMap_invFun := isPLMap_of_isPiecewiseAffineOn hQ hgQ fun _ ↦ rfl }⟩

/-- **From homeomorphisms to moves of spines.** -/
theorem exists_spineMoves_of_homeomorph {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {M : SimplicialComplex ℝ G}
    [Nontrivial σ] {σ' : Type} [Finite σ'] [Nontrivial σ'] {K' : TetrahedralGluing σ'}
    (hK : K.HasNoReversedEdge) (hK' : K'.HasNoReversedEdge)
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) ↥(range fun x : σ × Fin 4 => K.vertex x.1 x.2)ᶜ]
    [PreconnectedSpace ↥(range fun x : σ × Fin 4 => K.vertex x.1 x.2)ᶜ]
    (e : ↥(range fun x : σ × Fin 4 => K.vertex x.1 x.2)ᶜ ≃ₜ
      ↥(range fun x : σ' × Fin 4 => K'.vertex x.1 x.2)ᶜ)
    (hdual : ∀ {ρ : Type} [Finite ρ] {A : TetrahedralGluing ρ}, A.HasNoReversedEdge →
      (↥(range fun x : ρ × Fin 4 => A.vertex x.1 x.2)ᶜ ≃ₜ
        ↥(range fun x : σ × Fin 4 => K.vertex x.1 x.2)ᶜ) →
      ∃ (X : Σ m : ℕ, SimplicialComplex ℝ (Fin m → ℝ)) (R : A.space → Fin X.1 → ℝ),
        X.2.faces.Finite ∧ A.IsSpineRealisation R X.2 ∧ IsSpecialSpine M X.2)
    {p q : ℕ} {P : SimplicialComplex ℝ (Fin p → ℝ)} {Q : SimplicialComplex ℝ (Fin q → ℝ)}
    (hP : P.faces.Finite) (hQ : Q.faces.Finite) {R : K.space → Fin p → ℝ}
    (hR : K.IsSpineRealisation R P) {R' : K'.space → Fin q → ℝ}
    (hR' : K'.IsSpineRealisation R' Q) :
    ∃ S : Σ m : ℕ, SimplicialComplex ℝ (Fin m → ℝ),
      Relation.ReflTransGen
        (fun X Y : Σ m : ℕ, SimplicialComplex ℝ (Fin m → ℝ) =>
          IsSpecialSpine M Y.2 ∧ (IsSpineMoveTwoThree X.2 Y.2 ∨ IsSpineMoveThreeTwo X.2 Y.2))
        ⟨p, P⟩ S ∧ Nonempty (PLEquiv S.2 Q) := by
  have hj := K.isJoined_of_preconnected_compl
  let W := ↥(range fun x : σ × Fin 4 => K.vertex x.1 x.2)ᶜ
  let Good : ∀ {ρ : Type}, TetrahedralGluing ρ → Prop := fun {ρ} A ↦
    A.HasNoReversedEdge ∧ Nonempty (↥(range fun x : ρ × Fin 4 => A.vertex x.1 x.2)ᶜ ≃ₜ W)
  let Dual : ∀ {ρ : Type}, TetrahedralGluing ρ →
      (Σ m : ℕ, SimplicialComplex ℝ (Fin m → ℝ)) → Prop := fun {ρ} A X ↦
    X.2.faces.Finite ∧ ∃ R, A.IsSpineRealisation R X.2
  have off : ∀ {ρ τ : Type} {A : TetrahedralGluing ρ} {B : TetrahedralGluing τ}
      (φ : B.space ≃ₜ A.space),
      φ '' range (fun x : τ × Fin 4 => B.vertex x.1 x.2) =
        range (fun x : ρ × Fin 4 => A.vertex x.1 x.2) →
      Nonempty (↥(range fun x : τ × Fin 4 => B.vertex x.1 x.2)ᶜ ≃ₜ
        ↥(range fun x : ρ × Fin 4 => A.vertex x.1 x.2)ᶜ) := fun φ hφ ↦
    ⟨(φ.image _).trans (Homeomorph.setCongr (by rw [φ.image_compl, hφ]))⟩
  obtain ⟨⟨-, -⟩, S, hS, hSd, hSR⟩ := exists_spineMoves_of_moveEquivalent (M := M) Good Dual
    (fun {_ _ _ _} {A B} h ↦ by
      obtain ⟨φ, hφ⟩ := h.exists_homeomorph
      obtain ⟨a⟩ := off φ hφ
      exact ⟨fun hA ↦ ⟨h.hasNoReversedEdge_iff.1 hA.1, hA.2.map a.trans⟩,
        fun hB ↦ ⟨h.hasNoReversedEdge_iff.2 hB.1, hB.2.map a.symm.trans⟩⟩)
    (fun {_ _} {A B} h hA ↦ by
      obtain ⟨φ, hφ⟩ := h.exists_homeomorph
      obtain ⟨a⟩ := off φ hφ
      exact ⟨h.hasNoReversedEdge hA.1, hA.2.map a.symm.trans⟩)
    (fun {_ _} {A B} {X} h hX ↦ ⟨hX.1, hX.2.elim fun _ h' ↦ h.symm.exists_realisation h'⟩)
    (fun {_ _} {A} hA ↦ by
      obtain ⟨a⟩ := hA.2
      obtain ⟨X, R, hX, hR, hs⟩ := hdual hA.1 a
      exact ⟨X, ⟨hX, R, hR⟩, hs⟩)
    (fun {_ _ _ _} {A B} {X Y} h _ hX hY ↦
      hX.2.elim fun _ hR ↦ hY.2.elim fun _ hR' ↦ h.isSpineMove hR hR')
    (moveEquivalent_of_homeomorph hK hK' hj e) ⟨hK, ⟨Homeomorph.refl _⟩⟩
    (X := ⟨p, P⟩) ⟨hP, R, hR⟩
  obtain ⟨R₁, hR₁⟩ := hSR
  exact ⟨S, hS, nonempty_plEquiv_of_isSpineRealisation hSd hQ hR₁ hR'⟩

end TetrahedralGluing

end
