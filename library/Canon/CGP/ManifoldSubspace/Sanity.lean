/-
Tests for the subspaces spanned by the decorated cobordisms on a fixed 3-manifold.
-/
import Canon.CGP.ManifoldSubspace
import Canon.CGP.StateSpace
import Canon.CGP.Pants
import Canon.Lemmas.CGP.UnitBall.Cobordism
import Canon.Lemmas.CGP.SphereCobordism
import Canon.Lemmas.Bordism.Equiv
import Canon.Lemmas.Bordism.SignatureCollarShrink
import Canon.Lemmas.CGP.EmptyCobordism
import Canon.Lemmas.CGP.VectorEq
import Canon.Lemmas.QuantumGroup.UnrolledProjective

/-!
# Tests for `CGP.manifoldSubspace`

* Values: the subspace of `W` consists of the combinations of classes of decorated cobordisms
  on manifolds diffeomorphic to `W` relative to the boundary; the class of a decorated cobordism
  lies in it exactly when its manifold is of this kind; these classes form a basis of it; it is zero
  exactly when there is none.
* Properties: equivalent bordisms give the same subspace and inequivalent ones give subspaces
  which meet in zero; diffeomorphic decorated cobordisms lie in the same subspaces; together the
  subspaces span the whole space; the image of `V(M, Σ)` in the vector space `V(Σ)` of the
  universal construction is spanned by the classes of the decorated cobordisms on `M`.
* Examples: the unit ball, with its arc coloured by `V_0`, lies in the subspace of its ball,
  with every weight, so this subspace has infinite dimension, and in the subspace of the same
  ball with its collar cut down, which is another bordism; the 3-sphere with the unknot coloured
  by `V_0` lies in the subspace of the 3-sphere, read in `𝒱(∅)` or in `𝒱'(∅)`.
* Non-examples: the empty decorated cobordism does not lie in the subspace of the 3-sphere, nor
  the 3-sphere with the unknot in the subspace of the empty manifold.
-/

namespace CGP.ManifoldSubspaceSanity

open scoped Manifold ContDiff
open BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory Set

variable {r : ℕ} [NeZero r]

/-! ### Values -/

section Values

variable {S S' : DecoratedSurface r}

/-- Value. The condition on a decorated cobordism depends on its diffeomorphism class only. -/
theorem equiv_iff_of_isDiffeomorphic (W : BordismB S.surface S'.surface)
    {M M' : DecoratedCobordism S S'} (h : M.IsDiffeomorphic M') :
    W.Equiv M.toBordismB ↔ W.Equiv M'.toBordismB := by
  obtain ⟨ψ, hψ, -⟩ := h
  exact ⟨fun e => e.trans ⟨ψ, hψ⟩, fun e => e.trans (BordismB.Equiv.symm ⟨ψ, hψ⟩)⟩

/-- Two representatives of one class are on the same manifolds. -/
theorem equiv_iff_of_mk_eq (W : BordismB S.surface S'.surface) {M M' : DecoratedCobordism S S'}
    (h : Quot.mk (DecoratedCobordism.IsDiffeomorphic (S := S) (S' := S')) M = Quot.mk _ M') :
    W.Equiv M.toBordismB ↔ W.Equiv M'.toBordismB :=
  Iff.of_eq (congrArg (Quot.lift (fun N : DecoratedCobordism S S' => W.Equiv N.toBordismB)
    fun _ _ hN => propext (equiv_iff_of_isDiffeomorphic W hN)) h)

/-- Value. The subspace of `W` consists of the formal combinations of classes in which only
classes of decorated cobordisms on the manifold `W` occur. -/
theorem mem_manifoldSubspace_iff (W : BordismB S.surface S'.surface)
    (x : Quot (DecoratedCobordism.IsDiffeomorphic (S := S) (S' := S')) →₀ ℂ) :
    x ∈ manifoldSubspace W ↔ ∀ M, x (Quot.mk _ M) ≠ 0 → W.Equiv M.toBordismB := by
  rw [manifoldSubspace, ← Set.image_image (fun q => Finsupp.single q (1 : ℂ)) (Quot.mk _),
    ← Finsupp.supported_eq_span_single, Finsupp.mem_supported]
  constructor
  · intro h M hM
    obtain ⟨N, hN, hNM⟩ := h (Finsupp.mem_support_iff.2 hM)
    exact (equiv_iff_of_mk_eq W hNM).1 hN
  · intro h q hq
    induction q using Quot.ind with
    | mk M => exact ⟨M, h M (Finsupp.mem_support_iff.1 hq), rfl⟩

/-- Value. The class of a decorated cobordism, with a non-zero coefficient, lies in the subspace
of `W` exactly when a diffeomorphism relative to the boundary identifies `W` with its underlying
manifold. -/
theorem single_mem_manifoldSubspace_iff (W : BordismB S.surface S'.surface)
    (M : DecoratedCobordism S S') {c : ℂ} (hc : c ≠ 0) :
    Finsupp.single (Quot.mk _ M) c ∈ manifoldSubspace W ↔ W.Equiv M.toBordismB := by
  classical
  rw [mem_manifoldSubspace_iff]
  refine ⟨fun h => h M (by rwa [Finsupp.single_eq_same]), fun h N hN => ?_⟩
  rw [Finsupp.single_apply] at hN
  split_ifs at hN with hNM
  · exact (equiv_iff_of_mk_eq W hNM).1 h
  · exact absurd rfl hN

/-- Example. The class of every decorated cobordism lies in the subspace of its own manifold. -/
theorem single_mem_manifoldSubspace (M : DecoratedCobordism S S') (c : ℂ) :
    Finsupp.single (Quot.mk _ M) c ∈ manifoldSubspace M.toBordismB := by
  by_cases hc : c = 0
  · rw [hc, Finsupp.single_zero]
    exact Submodule.zero_mem _
  · exact (single_mem_manifoldSubspace_iff _ M hc).2 (BordismB.Equiv.refl _)

/-- Value. The classes of the decorated cobordisms on `W` are linearly independent: with
`mem_manifoldSubspace_iff` they form a basis of the subspace of `W`. -/
theorem linearIndependent_single (W : BordismB S.surface S'.surface) :
    LinearIndependent ℂ
      fun q : {q : Quot (DecoratedCobordism.IsDiffeomorphic (S := S) (S' := S')) //
        ∃ M, Quot.mk _ M = q ∧ W.Equiv M.toBordismB} => Finsupp.single q.1 (1 : ℂ) :=
  (Finsupp.basisSingleOne (R := ℂ)).linearIndependent.comp _ Subtype.val_injective

/-- Value. The subspace of `W` is zero exactly when no decorated cobordism from `S` to `S'` has
the manifold `W`, up to diffeomorphism relative to the boundary. -/
theorem manifoldSubspace_eq_bot_iff (W : BordismB S.surface S'.surface) :
    manifoldSubspace (S := S) (S' := S') W = ⊥ ↔
      ∀ M : DecoratedCobordism S S', ¬ W.Equiv M.toBordismB := by
  constructor
  · intro h M hM
    have h1 := (single_mem_manifoldSubspace_iff W M one_ne_zero).2 hM
    rw [h, Submodule.mem_bot, Finsupp.single_eq_zero] at h1
    exact one_ne_zero h1
  · intro h
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    ext q
    induction q using Quot.ind with
    | mk M =>
      by_contra hM
      exact h M ((mem_manifoldSubspace_iff W x).1 hx M hM)

end Values

/-! ### Properties -/

section Properties

variable {S S' : DecoratedSurface r}

/-- Property. Two equivalent bordisms give the same subspace. -/
theorem manifoldSubspace_eq_of_equiv {W W' : BordismB S.surface S'.surface}
    (h : W.Equiv W') :
    manifoldSubspace (S := S) (S' := S') W = manifoldSubspace W' := by
  ext x
  rw [mem_manifoldSubspace_iff, mem_manifoldSubspace_iff]
  exact forall₂_congr fun M _ => ⟨h.symm.trans, h.trans⟩

/-- Property. Diffeomorphic decorated cobordisms give one vector, in the subspace of the manifold
of either. -/
theorem single_mem_manifoldSubspace_of_isDiffeomorphic {M M' : DecoratedCobordism S S'}
    (h : M.IsDiffeomorphic M') :
    Finsupp.single (Quot.mk (DecoratedCobordism.IsDiffeomorphic (S := S) (S' := S')) M') (1 : ℂ) =
        Finsupp.single (Quot.mk _ M) 1 ∧
      Finsupp.single (Quot.mk _ M') 1 ∈ manifoldSubspace M.toBordismB := by
  refine ⟨by rw [Quot.sound h], ?_⟩
  obtain ⟨ψ, hψ, -⟩ := h
  exact (single_mem_manifoldSubspace_iff _ _ one_ne_zero).2 ⟨ψ, hψ⟩

/-- Property. The subspaces of two bordisms which are not equivalent meet in zero. -/
theorem disjoint_manifoldSubspace {W W' : BordismB S.surface S'.surface}
    (h : ¬ W.Equiv W') :
    Disjoint (manifoldSubspace (S := S) (S' := S') W) (manifoldSubspace W') := by
  rw [Submodule.disjoint_def]
  intro x hx hx'
  ext q
  induction q using Quot.ind with
  | mk M =>
    by_contra hM
    exact h (((mem_manifoldSubspace_iff W x).1 hx M hM).trans
      ((mem_manifoldSubspace_iff W' x).1 hx' M hM).symm)

/-- Property. Together the subspaces of all 3-manifolds span the space of all combinations of
classes of decorated cobordisms. -/
theorem iSup_manifoldSubspace :
    ⨆ W : BordismB S.surface S'.surface, manifoldSubspace (S := S) (S' := S') W = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  induction x using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | single q c =>
    induction q using Quot.ind with
    | mk M => exact Submodule.mem_iSup_of_mem M.toBordismB (single_mem_manifoldSubspace M c)

/-- Link with the universal construction. The image of `V(M, Σ)` in the vector space `V(Σ)` of
the decorated surface `Σ` is spanned by the classes `[N]` of the decorated cobordisms `N` from
the empty surface to `Σ` whose underlying manifold is `M`. -/
theorem map_manifoldSubspace (W : BordismB (DecoratedSurface.empty r).surface S.surface) :
    (manifoldSubspace W).map
        (Finsupp.linearCombination ℂ (Quot.lift
          (fun N : DecoratedCobordism (DecoratedSurface.empty r) S => StateSpace.of N)
          fun _ _ h => DecoratedCobordism.IsDiffeomorphic.mk_eq_mk h)) =
      Submodule.span ℂ
        ((fun N : DecoratedCobordism (DecoratedSurface.empty r) S => StateSpace.of N) ''
          {N | W.Equiv N.toBordismB}) := by
  rw [manifoldSubspace, Submodule.map_span, Set.image_image]
  congr 2
  funext N
  rw [Finsupp.linearCombination_single, one_smul]

end Properties

/-! ### The unit ball and the 3-sphere -/

/-- Example of the source's kind, `V(B³, Ŝ_0)`. A unit ball, the ball with an unknotted arc
coloured by `V_0` from the empty surface to the sphere `Ŝ_0`, lies in the subspace of its ball,
and so does the same ball with any weight `n`. -/
theorem exists_isUnitBall_mem_manifoldSubspace :
    ∃ M : ℤ → DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0),
      (M 0).IsUnitBall ∧ (∀ n, (M n).weight = n) ∧
        ∀ n, Finsupp.single (Quot.mk _ (M n)) 1 ∈ manifoldSubspace (M 0).toBordismB := by
  obtain ⟨B⟩ := UnitBall.nonempty_model
  refine ⟨fun n => B.cobordism r n, ?_, fun n => rfl, fun n => ?_⟩
  · exact ⟨B.ι, B.isSpaceModel,
      ⟨1 / 8, by norm_num, fun u hu x => (B.ι_outCollar u hu x).trans (by
        rw [spherePoint, zero_add])⟩,
      B.image_figure_graph, rfl⟩
  · exact (single_mem_manifoldSubspace_iff _ _ one_ne_zero).2 (BordismB.Equiv.refl _)

/-- Example: the collars matter near the boundary only. The unit ball lies in the subspace of
its ball with the collar cut down, a different bordism from the empty surface to `Ŝ_0`. -/
theorem exists_isUnitBall_mem_manifoldSubspace_ne :
    ∃ (M : DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0))
      (W : BordismB (DecoratedSurface.empty r).surface (sphere r 0).surface),
      M.IsUnitBall ∧ W ≠ M.toBordismB ∧ Finsupp.single (Quot.mk _ M) 1 ∈ manifoldSubspace W := by
  obtain ⟨M, hball, -, -⟩ := exists_isUnitBall_mem_manifoldSubspace (r := r)
  refine ⟨M 0, shrinkOutCollar (M 0).toBordismB one_pos, hball, fun h => ?_, ?_⟩
  · have h1 : Manifold.shrunkCollar (M 0).toBordismB.outCollar 1 =
        (M 0).toBordismB.outCollar := by
      refine eq_of_heq ?_
      change HEq (shrinkOutCollar (M 0).toBordismB one_pos).outCollar _
      rw [h]
    exact shrunkCollar_ne (M 0).toBordismB.injective_outCollar one_pos leftPole
      (congrFun h1 (Manifold.halfLineMk 1, leftPole))
  · exact (single_mem_manifoldSubspace_iff _ _ one_ne_zero).2
      ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id _,
        ⟨1, one_pos, fun _ _ => rfl⟩,
        ⟨1 / 4, by norm_num, fun p hp => Manifold.shrunkCollar_of_lt one_pos hp⟩⟩

/-- Value. The subspace `V(B³, Ŝ_0)` of the ball of a unit ball has infinite dimension: the
weight of a decorated cobordism is free. -/
theorem exists_isUnitBall_not_finiteDimensional :
    ∃ M : DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0), M.IsUnitBall ∧
      ¬ FiniteDimensional ℂ (manifoldSubspace M.toBordismB) := by
  obtain ⟨M, h0, hw, hM⟩ := exists_isUnitBall_mem_manifoldSubspace (r := r)
  refine ⟨M 0, h0, fun hfin => ?_⟩
  have hinj : Function.Injective fun n => Quot.mk
      (DecoratedCobordism.IsDiffeomorphic (S := DecoratedSurface.empty r) (S' := sphere r 0))
      (M n) := fun a b hab => by
    rw [← hw a, ← hw b]
    exact congrArg (Quot.lift (fun N : DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0) =>
      N.weight) fun _ _ h => h.choose_spec.2.2.2) hab
  have hli : LinearIndependent ℂ fun n : ℤ =>
      (⟨Finsupp.single (Quot.mk _ (M n)) 1, hM n⟩ : manifoldSubspace (M 0).toBordismB) := by
    refine LinearIndependent.of_comp (manifoldSubspace (M 0).toBordismB).subtype ?_
    exact (Finsupp.basisSingleOne (R := ℂ)).linearIndependent.comp _ hinj
  have := hli.finite
  exact not_finite ℤ

/-- Example, in `𝒱(∅)` and in `𝒱'(∅)`. The 3-sphere with a closed ribbon graph, as a decorated
cobordism from the empty surface to itself, lies in the subspace of the 3-sphere. -/
theorem single_sphere_mem_manifoldSubspace
    (Λ : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty)
    (hdeg : ∀ ρ, WeightModuleB.hasDegree r 0 (Λ.colouring.ribbon ρ))
    (hΛ : ∃ ρ, Projective (Λ.colouring.ribbon ρ)) (n m : ℤ) :
    Finsupp.single (Quot.mk _ (DecoratedCobordism.sphere Λ hdeg hΛ n)) 1 ∈
      manifoldSubspace (DecoratedCobordism.sphere Λ hdeg hΛ m).toBordismB :=
  (single_mem_manifoldSubspace_iff _ _ one_ne_zero).2 (BordismB.Equiv.refl _)

/-- Non-example. The empty decorated cobordism does not lie in the subspace of the 3-sphere. -/
theorem single_empty_notMem_manifoldSubspace_sphere
    (Λ : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty)
    (hdeg : ∀ ρ, WeightModuleB.hasDegree r 0 (Λ.colouring.ribbon ρ))
    (hΛ : ∃ ρ, Projective (Λ.colouring.ribbon ρ)) (n m : ℤ) :
    Finsupp.single (Quot.mk _ (DecoratedCobordism.empty (r := r) m)) 1 ∉
      manifoldSubspace (DecoratedCobordism.sphere Λ hdeg hΛ n).toBordismB := by
  rw [single_mem_manifoldSubspace_iff _ _ one_ne_zero]
  rintro ⟨f, -⟩
  have h1 : IsEmpty (DecoratedCobordism.sphere Λ hdeg hΛ n).toBordismB.carrier :=
    f.toEquiv.isEmpty
  exact h1.false (BordismB.nonempty_sphere_carrier 2).some

/-- Non-example. The 3-sphere with a closed ribbon graph does not lie in the subspace of the
empty manifold. -/
theorem single_sphere_notMem_manifoldSubspace_empty
    (Λ : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty)
    (hdeg : ∀ ρ, WeightModuleB.hasDegree r 0 (Λ.colouring.ribbon ρ))
    (hΛ : ∃ ρ, Projective (Λ.colouring.ribbon ρ)) (n m : ℤ) :
    Finsupp.single (Quot.mk _ (DecoratedCobordism.sphere Λ hdeg hΛ n)) 1 ∉
      manifoldSubspace (DecoratedCobordism.empty (r := r) m).toBordismB := by
  rw [single_mem_manifoldSubspace_iff _ _ one_ne_zero]
  rintro ⟨f, -⟩
  have h1 : IsEmpty (DecoratedCobordism.sphere Λ hdeg hΛ n).toBordismB.carrier :=
    f.symm.toEquiv.isEmpty
  exact h1.false (BordismB.nonempty_sphere_carrier 2).some

end CGP.ManifoldSubspaceSanity
