/-
The value of a complex realised with ideal vertices and decorated by vectors of the plane.
-/
import Canon.Lemmas.ExtendedBloch.CuspValue
import Canon.Lemmas.ExtendedBloch.Decorated.Acyclic
import Canon.Lemmas.ExtendedBloch.Decorated.Values

/-!
# The value of a decorated model

A group `G` acts on decorated simplices through a lift to `SL(2, ℂ)` that is multiplicative up to
sign. A model over a ball system is a semi-simplicial `G`-set with a free action in positive
degrees, realised in the completed space; a decoration gives every simplex a decorated simplex
compatibly with faces and the action, with a prescribed vector at every ideal vertex. For a
function of shapes and pairs of integers that kills the lifted five-term relations, the sum over a
chain of tetrahedra with boundary zero in the coinvariants is one linear map of the projected
relative chain.

## Main definitions and results

* `CuspChains.ProjectiveLift`, `CuspChains.BallSystem.Model`,
  `CuspChains.BallSystem.Model.Decoration`.
* `CuspChains.BallSystem.exists_decorated_value`.
-/

noncomputable section

open Finsupp SingularSubdivision Set Topology EquivariantChain
open scoped MatrixGroups

namespace CuspChains

/-- A map to `SL(2, ℂ)` that is multiplicative up to sign. -/
structure ProjectiveLift (G : Type*) [Group G] where
  /-- The matrix of an element. -/
  toFun : G → SL(2, ℂ)
  /-- It is multiplicative up to sign. -/
  map_mul : ∀ g h, toFun (g * h) = toFun g * toFun h ∨ toFun (g * h) = -(toFun g * toFun h)

namespace ProjectiveLift

variable {G : Type*} [Group G] (ρ : ProjectiveLift G)

/-- The matrix of the identity is the identity up to sign. -/
theorem map_one : ρ.toFun 1 = 1 ∨ ρ.toFun 1 = -1 := by
  rcases ρ.map_mul 1 1 with h | h <;> rw [one_mul] at h
  · exact Or.inl (left_eq_mul.1 h)
  · rw [← mul_neg] at h
    exact Or.inr (neg_eq_iff_eq_neg.1 (left_eq_mul.1 h))

/-- An action of `SL(2, ℂ)` in which `-1` is trivial, restricted along the lift. -/
@[reducible]
def compAction {X : Type*} [MulAction SL(2, ℂ) X] (h : ∀ x : X, (-1 : SL(2, ℂ)) • x = x) :
    MulAction G X where
  smul g x := ρ.toFun g • x
  one_smul x := by
    show ρ.toFun 1 • x = x
    rcases ρ.map_one with h1 | h1 <;> rw [h1]
    · exact one_smul _ x
    · exact h x
  mul_smul g g' x := by
    show ρ.toFun (g * g') • x = ρ.toFun g • ρ.toFun g' • x
    rcases ρ.map_mul g g' with h1 | h1 <;> rw [h1]
    · exact mul_smul _ _ x
    · rw [← neg_one_mul, mul_smul, h, mul_smul]

/-- The action on chains of decorated simplices. -/
@[reducible]
def chainAction (k : ℕ) : DistribMulAction G (DecoratedSimplex.Chain k) :=
  let _ := ρ.compAction (X := DecoratedSimplex.Simplex k)
    DecoratedSimplex.Simplex.neg_one_smul_simplex
  Finsupp.comapDistribMulAction

end ProjectiveLift

namespace BallSystem

variable {G H P M : Type*} [Group G] [TopologicalSpace H] [MulAction G H] [MulAction G P]
  [ContinuousConstSMul G H] [TopologicalSpace M] (S : BallSystem G H P) (π : C(H, M))

/-- A semi-simplicial set with an action that is free in positive degrees, realised in the
completed space. -/
structure Model (K : ℕ → Type*) [∀ k, MulAction G (K k)] where
  /-- The faces. -/
  face : ∀ k, K (k + 1) → Fin (k + 2) → K k
  /-- The face of a face depends only on the pair of vertices omitted. -/
  face_face : ∀ k (s : K (k + 2)), ∃ f : (Fin (k + 1) → Fin (k + 3)) → K k,
    ∀ i j, face k (face (k + 1) s i) j = f (i.succAbove ∘ j.succAbove)
  /-- Faces commute with the action. -/
  face_smul : ∀ k (g : G) s i, face k (g • s) i = g • face k s i
  /-- The action is free in positive degrees. -/
  free : ∀ k (g : G) (s : K (k + 1)), g • s = s → g = 1
  /-- The realisation. -/
  realise : ∀ k, K k → C(Splx k, S.Hat)
  /-- The realisation is equivariant. -/
  realise_smul : ∀ k (g : G) s, realise k (g • s) = g • realise k s
  /-- The realisation is compatible with faces. -/
  realise_face : ∀ k s i,
    realise k (face k s i) = (realise (k + 1) s).comp (SingularSubdivision.face k i)

namespace Model

variable {S} {K : ℕ → Type*} [∀ k, MulAction G (K k)] (Mo : S.Model K)

/-- The boundary of a simplex of a model. -/
def boundary (k : ℕ) (s : K (k + 1)) : K k →₀ ℤ :=
  ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • single (Mo.face k s i) 1

/-- The boundary squares to zero. -/
theorem boundary_boundary (k : ℕ) (s : K (k + 2)) :
    linearCombination ℤ (Mo.boundary k) (Mo.boundary (k + 1) s) = 0 := by
  obtain ⟨f, hf⟩ := Mo.face_face k s
  refine Eq.trans ?_ (DecoratedSimplex.sum_sum_succAbove
    fun e : Fin (k + 1) → Fin (k + 3) => single (f e) (1 : ℤ))
  simp only [boundary, map_sum, map_smul, linearCombination_single, Finset.smul_sum,
    smul_smul, one_mul, hf]

/-- The boundary is equivariant. -/
theorem boundary_smul (k : ℕ) (g : G) (s : K (k + 1)) :
    Mo.boundary k (g • s) = mapDomain (g • ·) (Mo.boundary k s) := by
  simp [boundary, Mo.face_smul, mapDomain_finsetSum, mapDomain_single]

/-- A chain of a model with boundary zero in the coinvariants is realised by such a chain of the
completed space. -/
theorem mapDomain_sbdry_realise {k : ℕ} (c : K (k + 1) →₀ ℤ)
    (hc : mapDomain (Quotient.mk'' : K k → MulAction.orbitRel.Quotient G (K k))
      (linearCombination ℤ (Mo.boundary k) c) = 0) :
    mapDomain (Quotient.mk'' : C(Splx k, S.Hat) → MulAction.orbitRel.Quotient G C(Splx k, S.Hat))
      (sbdry S.Hat k (linearCombination ℤ (fun s => single (Mo.realise (k + 1) s) 1) c)) = 0 := by
  have h : sbdry S.Hat k (linearCombination ℤ (fun s => single (Mo.realise (k + 1) s) 1) c) =
      linearCombination ℤ (fun s => single (Mo.realise k s) 1)
        (linearCombination ℤ (Mo.boundary k) c) := by
    clear hc
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single s m =>
      rw [← smul_single_one, map_smul, map_smul, map_smul, map_smul]
      simp [linearCombination_single, boundary, sbdry_single, Mo.realise_face]
  rw [h, ← lmapDomain_apply ℤ ℤ, show lmapDomain ℤ ℤ (Quotient.mk'' :
      C(Splx k, S.Hat) → MulAction.orbitRel.Quotient G C(Splx k, S.Hat))
      (linearCombination ℤ (fun s => single (Mo.realise k s) 1)
        (linearCombination ℤ (Mo.boundary k) c)) = _ from apply_linearCombination ℤ _ _ _]
  refine linearCombination_eq_zero_of_mapDomain_eq_zero _ (fun g s => ?_) hc
  simp only [Function.comp_apply, lmapDomain_apply, mapDomain_single, Mo.realise_smul]
  exact congrArg (single · (1 : ℤ)) (Quotient.sound' (MulAction.orbitRel_apply.2 ⟨g, rfl⟩))

/-- A decoration of a model: a decorated simplex for every simplex, compatible with faces and the
action, with the vector `v p` at a vertex realised at the ideal point `p`. -/
structure Decoration (ρ : ProjectiveLift G) (v : P → DecoratedSimplex.SignedVec) where
  /-- The decorated simplex. -/
  deco : ∀ k, K k → DecoratedSimplex.Simplex (k + 1)
  /-- It is equivariant. -/
  deco_smul : ∀ k (g : G) s, deco k (g • s) = ρ.toFun g • deco k s
  /-- It is compatible with faces. -/
  deco_face : ∀ k s i, deco k (Mo.face k s i) = (deco (k + 1) s).face i
  /-- A vertex has trivial stabiliser, or lies at an ideal point and carries its vector. -/
  deco_ideal : ∀ s : K 0, (∀ g : G, g • s = s → g = 1) ∨
    ∃ p, (∀ t, Mo.realise 0 s t = S.ideal p) ∧ (deco 0 s).vertex 0 = v p

end Model

/-- **The value of a decorated model depends only on the relative class.** -/
theorem exists_decorated_value (hfree : ∀ (g : G) (x : H), g • x = x → g = 1)
    (hπ : IsCoveringMap π) (hsurj : Function.Surjective π)
    (hfib : ∀ x y, π x = π y ↔ ∃ g : G, g • x = y) (ρ : ProjectiveLift G)
    (v : P → DecoratedSimplex.SignedVec) (hv : ∀ (g : G) p, v (g • p) = ρ.toFun g • v p)
    {A : Type*} [AddCommGroup A] (Φ : ℂ → ℤ → ℤ → A)
    (hΦ : ∀ x p q, DecoratedSimplex.IsFiveTerm x p q →
      ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • Φ (x i) (p i) (q i) = 0) :
    ∃ W : SChain M 3 →ₗ[ℤ] A,
      (∀ e : SChain M 3, (∀ τ ∈ e.support, range τ ⊆ S.ends π) → W e = 0) ∧
      (∀ b : SChain M 4, W (sbdry M 3 b) = 0) ∧
      ∀ (K : ℕ → Type*) [∀ k, MulAction G (K k)] (Mo : S.Model K)
        (D : Mo.Decoration ρ v) (c : K 3 →₀ ℤ),
        mapDomain (Quotient.mk'' : K 2 → MulAction.orbitRel.Quotient G (K 2))
          (linearCombination ℤ (Mo.boundary 2) c) = 0 →
        DecoratedSimplex.evalChain Φ (mapDomain (D.deco 3) c) =
          W (S.project π 3 (S.toRelative 3
            (linearCombination ℤ (fun s => single (Mo.realise 3 s) 1) c))) := by
  let _ : MulAction G DecoratedSimplex.SignedVec :=
    ρ.compAction DecoratedSimplex.neg_one_smul_signedVec
  let _ : ∀ n, DistribMulAction G (DecoratedSimplex.Chain (n + 1)) :=
    fun n => ρ.chainAction (n + 1)
  have hsmul : ∀ n (g : G) (c : DecoratedSimplex.Chain (n + 1)),
      g • c = mapDomain (ρ.toFun g • ·) c := fun _ _ _ => rfl
  obtain ⟨u, hu, huP⟩ := exists_equivariant_section (G := G)
    (fun (s : S.Simplex 0) (y : DecoratedSimplex.SignedVec) => ∀ p h, s = .inr ⟨p, h⟩ → y = v p)
    (fun g s y hy p h hs => by
      have := hy (g⁻¹ • p) h (by rw [← inv_smul_smul g s, hs]; rfl)
      rw [this]
      exact (hv g (g⁻¹ • p)).symm.trans (congrArg v (smul_inv_smul g p)))
    (fun s => by
      rcases s with σ | p
      · exact ⟨.mk (1, 0) (by simp), fun q h hq => Sum.inl_ne_inr hq |>.elim,
          fun g hg => by rw [S.eq_one_of_smul_inl hfree g σ hg, one_smul]⟩
      · refine ⟨v p.1, fun q h hq => by rw [Sum.inr.inj hq], fun g hg => ?_⟩
        exact ((hv g p.1).symm.trans (congrArg v (congrArg Subtype.val (Sum.inr.inj hg))) :))
  let point : DecoratedSimplex.SignedVec → DecoratedSimplex.Simplex 1 := fun y =>
    .ofVertices (fun _ => y) fun i j h => absurd (Subsingleton.elim i j) h
  have hpoint : ∀ σ : DecoratedSimplex.Simplex 1, σ = point (σ.vertex 0) := fun σ =>
    DecoratedSimplex.Simplex.ext (funext fun i => by rw [Subsingleton.elim i 0]; rfl)
      fun i j h => absurd (Subsingleton.elim i j) h
  let ε : DecoratedSimplex.Chain 1 →+ ℤ :=
    (Finsupp.applyAddHom DecoratedSimplex.emptySimplex).comp (DecoratedSimplex.boundary 0)
  have hε : ∀ (σ : DecoratedSimplex.Simplex 1) (a : ℤ), ε (single σ a) = a := fun σ a => by
    show (DecoratedSimplex.boundary 0 (single σ a)) DecoratedSimplex.emptySimplex = a
    rw [DecoratedSimplex.boundary_single, Fin.sum_univ_one,
      DecoratedSimplex.simplex_zero_eq (σ.face 0)]
    simp
  obtain ⟨W, hWe, hWb, hW⟩ := S.exists_value π hfree hπ hsurj hfib
    (T := fun n => DecoratedSimplex.Chain (n + 1))
    (δ := fun n => DecoratedSimplex.boundary (n + 1)) (ε := ε)
    (fun n g t => DecoratedSimplex.boundary_mapDomain_smul (ρ.toFun g) t)
    (fun n t ht => DecoratedSimplex.exists_boundary_eq t ht)
    (fun t ht => DecoratedSimplex.exists_boundary_eq t (Finsupp.ext fun σ => by
      rw [DecoratedSimplex.simplex_zero_eq σ]; exact ht))
    (fun s => single (point (u s)) 1)
    (fun g s => by
      rw [hsmul, mapDomain_single, hu, hpoint (ρ.toFun g • point (u s))]
      rfl)
    (fun s => hε _ 1) (n := 2) (DecoratedSimplex.evalChain Φ)
    (fun g t => DecoratedSimplex.evalChain_mapDomain_smul Φ (ρ.toFun g) t)
    (DecoratedSimplex.evalChain_boundary Φ hΦ)
  refine ⟨W, hWe, hWb, fun K _ Mo D c hc => ?_⟩
  have hc' := hW K Mo.boundary Mo.realise (fun k s => single (D.deco k s) 1) Mo.boundary_smul
    Mo.boundary_boundary Mo.free Mo.realise_smul
    (fun k s => by
      simp [Model.boundary, sbdry_single, Mo.realise_face, linearCombination_single])
    ⟨fun k g s => by rw [hsmul, mapDomain_single, D.deco_smul], fun k s => by
      simp [Model.boundary, DecoratedSimplex.boundary_single, D.deco_face,
        linearCombination_single]⟩
    (fun s => hε _ 1)
    (fun s => (D.deco_ideal s).imp id fun ⟨p, hp, hvp⟩ => ⟨p, hp, by
      rw [hpoint (D.deco 0 s), hvp]
      exact congrArg (fun y => single (point y) (1 : ℤ))
        (huP (.inr ⟨p, rfl⟩) p rfl rfl).symm⟩)
    c hc
  rw [← hc', show linearCombination ℤ (fun s => single (D.deco (2 + 1) s) (1 : ℤ)) =
    lmapDomain ℤ ℤ (D.deco 3) from lhom_ext fun s a => by simp, lmapDomain_apply]

end BallSystem

end CuspChains
