import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Matrices
import Mathlib.Topology.Homotopy.Basic

/-!
# Homotopies between comparisons

Up to explicit chain homotopies the comparison of two triangulations does not depend on the number
of subdivisions, comparisons compose, and the comparison with the image of a triangulation under a
map homotopic to the identity is the transport along the tracks of the vertices.

## Main definitions

* `SpineCalculus.Singular.LocalSystem.IsHomotopic`, `SpineCalculus.Singular.gauge`

## Main results

* `SpineCalculus.Singular.LocalSystem.isHomotopic_comparison`
* `SpineCalculus.Singular.LocalSystem.eventually_isHomotopic_comparison_comp`
* `SpineCalculus.Singular.LocalSystem.eventually_isHomotopic_gauge`
* `SpineCalculus.Singular.LocalSystem.IsHomotopic.exists_matrix`
-/

noncomputable section

namespace SpineCalculus.Singular

open SingularSubdivision Filter

variable {X : Type*} [TopologicalSpace X] {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V]
  [Module R V] {k m : ℕ}

/-- Transport of the coefficient of each simplex by an automorphism. -/
def gauge (T T' : TriangulationB X) (e : ∀ k, T.Simplex k → T'.Simplex k)
    (g : ∀ k, T.Simplex k → (V ≃ₗ[R] V)) (k : ℕ) :
    (T.Simplex k →₀ V) →ₗ[R] (T'.Simplex k →₀ V) :=
  Finsupp.lsum R fun s => Finsupp.lsingle (e k s) ∘ₗ (g k s).toLinearMap

/-- The gauge map on one simplex. -/
theorem gauge_single (T T' : TriangulationB X) (e : ∀ k, T.Simplex k → T'.Simplex k)
    (g : ∀ k, T.Simplex k → (V ≃ₗ[R] V)) (s : T.Simplex k) (u : V) :
    gauge T T' e g k (Finsupp.single s u) = Finsupp.single (e k s) (g k s u) := by
  simp [gauge]

namespace LocalSystem

variable (ℒ : LocalSystem R V X)

/-- Two maps between the chains of simplices of two triangulations are chain homotopic. -/
def IsHomotopic (T T' : TriangulationB X)
    (f g : ∀ k, (T.Simplex k →₀ V) →ₗ[R] (T'.Simplex k →₀ V)) : Prop :=
  ∃ h : ∀ k, (T.Simplex k →₀ V) →ₗ[R] (T'.Simplex (k + 1) →₀ V),
    (∀ c, g 0 c = f 0 c + ℒ.simplexBdry T' 0 (h 0 c)) ∧
      ∀ k c, g (k + 1) c =
        f (k + 1) c + ℒ.simplexBdry T' (k + 1) (h (k + 1) c) + h k (ℒ.simplexBdry T k c)

variable {ℒ} {T T' T'' : TriangulationB X}

/-- Chain homotopy is symmetric. -/
theorem IsHomotopic.symm {f g : ∀ k, (T.Simplex k →₀ V) →ₗ[R] (T'.Simplex k →₀ V)}
    (H : ℒ.IsHomotopic T T' f g) : ℒ.IsHomotopic T T' g f := by
  obtain ⟨h, h0, hs⟩ := H
  refine ⟨fun k => -h k, fun c => ?_, fun k c => ?_⟩
  · rw [LinearMap.neg_apply, map_neg, h0]
    abel
  · rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, hs]
    abel

/-- Chain homotopy is transitive. -/
theorem IsHomotopic.trans {f g e : ∀ k, (T.Simplex k →₀ V) →ₗ[R] (T'.Simplex k →₀ V)}
    (H : ℒ.IsHomotopic T T' f g) (H' : ℒ.IsHomotopic T T' g e) : ℒ.IsHomotopic T T' f e := by
  obtain ⟨h, h0, hs⟩ := H
  obtain ⟨h', h0', hs'⟩ := H'
  refine ⟨fun k => h k + h' k, fun c => ?_, fun k c => ?_⟩
  · rw [h0', h0, LinearMap.add_apply, map_add]
    abel
  · rw [hs', hs, LinearMap.add_apply, LinearMap.add_apply, map_add]
    abel

variable (ℒ)

/-- Enough subdivisions make the image of a linear map from simplices small. -/
theorem eventually_iterate_subdiv_image_mem [Module.Finite R V] (T : TriangulationB X)
    (W : (T.Simplex k →₀ V) →ₗ[R] Chains X V m) {𝒰 : Set (Set X)}
    (h𝒰 : ⋃ U ∈ 𝒰, interior U = Set.univ) :
    ∀ᶠ M in atTop, ∀ c, (ℒ.subdiv m ^ M) (W c) ∈ chainsIn R V 𝒰 m := by
  obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := R) (M := T.Simplex k →₀ V)
  filter_upwards [G.eventually_all.2 fun g _ => ℒ.eventually_iterate_subdiv_mem h𝒰 (W g)]
    with M hM c
  have h : Submodule.span R (G : Set (T.Simplex k →₀ V)) ≤
      (chainsIn R V 𝒰 m).comap ((ℒ.subdiv m ^ M) ∘ₗ W) := Submodule.span_le.2 hM
  exact h (hG ▸ Submodule.mem_top)

/-- Enough subdivisions make small, in every dimension, the images of linear maps from
simplices. -/
theorem eventually_forall_iterate_subdiv_image_mem [Module.Finite R V] (T : TriangulationB X)
    (W : ∀ k, (T.Simplex k →₀ V) →ₗ[R] Chains X V (k + 1)) {𝒰 : Set (Set X)}
    (h𝒰 : ⋃ U ∈ 𝒰, interior U = Set.univ) :
    ∀ᶠ M in atTop, ∀ k c, (ℒ.subdiv (k + 1) ^ M) (W k c) ∈ chainsIn R V 𝒰 (k + 1) := by
  filter_upwards [(Finset.range T.numVertices).eventually_all.2 fun k _ =>
    ℒ.eventually_iterate_subdiv_image_mem T (W k) h𝒰] with M hM k c
  by_cases hk : k < T.numVertices
  · exact hM k (Finset.mem_range.2 hk) c
  · have : IsEmpty (T.Simplex k) := ⟨fun s => hk (lt_numVertices s)⟩
    rw [Subsingleton.elim c 0, map_zero, map_zero]
    exact zero_mem _

variable {ℒ}

/-- A chain homotopy of singular chains gives one after subdivision and straightening. -/
theorem isHomotopic_retract {M : ℕ} {a b : ∀ k, (T.Simplex k →₀ V) →ₗ[R] Chains X V k}
    (P : ∀ k, (T.Simplex k →₀ V) →ₗ[R] Chains X V (k + 1))
    (h0 : ∀ c, b 0 c = a 0 c + ℒ.bdry 0 (P 0 c))
    (hs : ∀ k c, b (k + 1) c =
      a (k + 1) c + ℒ.bdry (k + 1) (P (k + 1) c) + P k (ℒ.simplexBdry T k c))
    (hP : ∀ k c, (ℒ.subdiv (k + 1) ^ M) (P k c) ∈ chainsIn R V (nearSets T') (k + 1)) :
    ℒ.IsHomotopic T T' (fun k => ℒ.retract T' k ∘ₗ (ℒ.subdiv k ^ M) ∘ₗ a k)
      (fun k => ℒ.retract T' k ∘ₗ (ℒ.subdiv k ^ M) ∘ₗ b k) := by
  refine ⟨fun k => ℒ.retract T' (k + 1) ∘ₗ (ℒ.subdiv (k + 1) ^ M) ∘ₗ P k, fun c => ?_,
    fun k c => ?_⟩
  · simp only [LinearMap.comp_apply]
    rw [h0, map_add, map_add, ℒ.simplexBdry_retract T' (hP 0 c), bdry_iterate_subdiv]
  · simp only [LinearMap.comp_apply]
    rw [hs, map_add, map_add, map_add, map_add, ℒ.simplexBdry_retract T' (hP (k + 1) c),
      bdry_iterate_subdiv]

/-- Comparisons with different numbers of subdivisions are homotopic. -/
theorem isHomotopic_comparison_add {N m : ℕ} (h : ℒ.IsFineFor T T' N) :
    ℒ.IsHomotopic T T' (fun k => ℒ.comparison T T' (N + m) k)
      (fun k => ℒ.comparison T T' N k) := by
  refine ⟨fun k => ℒ.retract T' (k + 1) ∘ₗ ℒ.iterHomotopy k m ∘ₗ (ℒ.subdiv k ^ N) ∘ₗ
    ofSimplices T R V k, fun c => ?_, fun k c => ?_⟩
  · simp only [comparison, LinearMap.comp_apply]
    rw [ℒ.simplexBdry_retract T' (ℒ.iterHomotopy_mem_chainsIn m (h.mem ℒ c)),
      bdry_iterHomotopy_zero, ← map_add, add_comm N m, pow_add, Module.End.mul_apply,
      add_sub_cancel]
  · simp only [comparison, LinearMap.comp_apply]
    rw [ℒ.simplexBdry_retract T' (ℒ.iterHomotopy_mem_chainsIn m (h.mem ℒ c)),
      ← bdry_ofSimplices, ← bdry_iterate_subdiv, add_assoc (ℒ.retract T' (k + 1) _), ← map_add,
      bdry_iterHomotopy,
      ← map_add, add_comm N m, pow_add, Module.End.mul_apply, add_sub_cancel]

/-- The comparison does not depend on the number of subdivisions up to homotopy. -/
theorem isHomotopic_comparison {N N' : ℕ} (h : ℒ.IsFineFor T T' N) (h' : ℒ.IsFineFor T T' N') :
    ℒ.IsHomotopic T T' (fun k => ℒ.comparison T T' N k) (fun k => ℒ.comparison T T' N' k) := by
  rcases le_total N N' with hle | hle
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact (isHomotopic_comparison_add h).symm
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact isHomotopic_comparison_add h'

variable (ℒ)

/-- **Comparisons compose up to homotopy.** -/
theorem eventually_isHomotopic_comparison_comp [Module.Finite R V] {N M : ℕ}
    (h : ℒ.IsFineFor T T' N) (hM : ℒ.IsFineFor T T'' M) :
    ∀ᶠ N' in atTop, ℒ.IsFineFor T' T'' N' ∧ ℒ.IsHomotopic T T''
      (fun k => ℒ.comparison T' T'' N' k ∘ₗ ℒ.comparison T T' N k)
      (fun k => ℒ.comparison T T'' M k) := by
  let P : ∀ k, (T.Simplex k →₀ V) →ₗ[R] Chains X V (k + 1) := fun k =>
    -(ℒ.straightHomotopy T' k ∘ₗ (ℒ.subdiv k ^ N) ∘ₗ ofSimplices T R V k)
  filter_upwards [ℒ.eventually_isFineFor T' T'',
    ℒ.eventually_forall_iterate_subdiv_image_mem T P (interior_nearSets T''),
    (tendsto_add_atTop_nat N).eventually (ℒ.eventually_isFineFor T T'')] with N' hN' hP hNN'
  refine ⟨hN', IsHomotopic.trans ?_ (isHomotopic_comparison hNN' hM)⟩
  have hb : (fun k => ℒ.comparison T T'' (N' + N) k) = fun k => ℒ.retract T'' k ∘ₗ
      (ℒ.subdiv k ^ N') ∘ₗ (ℒ.subdiv k ^ N) ∘ₗ ofSimplices T R V k := funext fun k => by
    rw [comparison, pow_add, Module.End.mul_eq_comp, LinearMap.comp_assoc]
  have ha : (fun k => ℒ.comparison T' T'' N' k ∘ₗ ℒ.comparison T T' N k) = fun k =>
      ℒ.retract T'' k ∘ₗ (ℒ.subdiv k ^ N') ∘ₗ
        (ofSimplices T' R V k ∘ₗ ℒ.comparison T T' N k) := funext fun k => by
    rw [show ℒ.comparison T' T'' N' k =
      ℒ.retract T'' k ∘ₗ (ℒ.subdiv k ^ N') ∘ₗ ofSimplices T' R V k from rfl]
    simp only [LinearMap.comp_assoc]
  rw [ha, hb]
  refine isHomotopic_retract (a := fun k => ofSimplices T' R V k ∘ₗ ℒ.comparison T T' N k)
    (b := fun k => (ℒ.subdiv k ^ N) ∘ₗ ofSimplices T R V k) P (fun c => ?_) (fun k c => ?_) hP
  · simp only [P, comparison, LinearMap.comp_apply, LinearMap.neg_apply, map_neg]
    rw [ℒ.bdry_straightHomotopy_zero T' (h.mem ℒ c)]
    abel
  · simp only [P, comparison, LinearMap.comp_apply, LinearMap.neg_apply, map_neg]
    rw [← bdry_ofSimplices, ← bdry_iterate_subdiv]
    have he := ℒ.bdry_straightHomotopy T' (h.mem ℒ c)
    rw [eq_sub_iff_add_eq] at he
    rw [← he]
    abel

/-- The homotopy of a singular simplex along a homotopy of maps of the space. -/
def moveHomotopy {h : C(X, X)} (H : (ContinuousMap.id X).Homotopy h) (k : ℕ)
    (σ : C(Splx k, X)) : C(prismSet k, X) :=
  H.toContinuousMap.comp
    ⟨fun q => ((prismCoords k q).2, σ (prismCoords k q).1),
      (continuous_snd.comp (prismCoords k).continuous).prodMk
        (σ.continuous.comp (continuous_fst.comp (prismCoords k).continuous))⟩

/-- **Homotopic maps.** The comparison with the image of a triangulation under a map homotopic to
the identity is homotopic to the transport along the tracks of the first vertices. -/
theorem eventually_isHomotopic_gauge [Module.Finite R V] (T : TriangulationB X) (h : X ≃ₜ X)
    (H : (ContinuousMap.id X).Homotopy (h : C(X, X))) :
    ∀ᶠ M in atTop, ℒ.IsHomotopic T (.ofHomeomorph T.complex (T.toHomeomorph.trans h))
      (fun k => ℒ.comparison T (.ofHomeomorph T.complex (T.toHomeomorph.trans h)) M k)
      (gauge T (.ofHomeomorph T.complex (T.toHomeomorph.trans h)) (fun _ s => s) fun k s =>
        ℒ.segment (convex_prismSet k) (moveHomotopy H k s.toSingular) (level k 0 (vertices k 0))
          (level k 1 (vertices k 0))) := by
  let T' : TriangulationB X := .ofHomeomorph T.complex (T.toHomeomorph.trans h)
  let P : ∀ k, (T.Simplex k →₀ V) →ₗ[R] Chains X V (k + 1) := fun k =>
    ℒ.prism (moveHomotopy H) k ∘ₗ ofSimplices T R V k
  let g : ∀ k, T.Simplex k → (V ≃ₗ[R] V) := fun k s =>
    ℒ.segment (convex_prismSet k) (moveHomotopy H k s.toSingular) (level k 0 (vertices k 0))
      (level k 1 (vertices k 0))
  have h0 : ∀ k (σ : C(Splx k, X)), (moveHomotopy H k σ).comp (level k 0) = σ := fun k σ =>
    ContinuousMap.ext fun p => (H.apply_zero _).trans rfl
  have hface : ∀ k (σ : C(Splx (k + 1), X)) i,
      moveHomotopy H k (σ.comp (face k i)) = (moveHomotopy H (k + 1) σ).comp (sideMap k i) :=
    fun k σ i => rfl
  have h1 : ∀ {k} (c : T.Simplex k →₀ V),
      ℒ.prismEnd (moveHomotopy H) k (ofSimplices T R V k c) =
        ofSimplices T' R V k (gauge T T' (fun _ s => s) g k c) := fun {k} c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single s u =>
      rw [gauge_single, ofSimplices_single, ofSimplices_single, prismEnd_single]
      exact congrArg (fun τ => Finsupp.single τ _)
        (ContinuousMap.ext fun p => (H.apply_one _).trans rfl)
  filter_upwards [ℒ.eventually_isFineFor T T', ℒ.eventually_isFineFor T' T',
    ℒ.eventually_forall_iterate_subdiv_image_mem T P (interior_nearSets T')] with M hM hM' hP
  have hg : (fun k => gauge T T' (fun _ s => s) g k) = fun k => ℒ.retract T' k ∘ₗ
      (ℒ.subdiv k ^ M) ∘ₗ ofSimplices T' R V k ∘ₗ gauge T T' (fun _ s => s) g k :=
    funext fun k => LinearMap.ext fun c => (ℒ.comparison_self hM' _).symm
  show ℒ.IsHomotopic T T' _ (fun k => gauge T T' (fun _ s => s) g k)
  rw [hg]
  refine isHomotopic_retract P (fun c => ?_) (fun k c => ?_) hP
  · simp only [LinearMap.comp_apply, P]
    rw [← h1]
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]; abel
    | single s u =>
      rw [ofSimplices_single, ℒ.bdry_prism_zero _ _ (h0 0 _)]
      abel
  · simp only [LinearMap.comp_apply, P]
    rw [← h1, ← bdry_ofSimplices]
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]; abel
    | single s u =>
      rw [ofSimplices_single]
      have he := ℒ.bdry_prism (moveHomotopy H) _ (h0 _ _) (hface _ s.toSingular) u
      rw [eq_sub_iff_add_eq] at he
      rw [← he]
      abel

end LocalSystem

/-- A chain homotopy in matrix form. -/
theorem LocalSystem.IsHomotopic.exists_matrix {r : ℕ} {ℒ : LocalSystem R (Fin r → R) X}
    {T T' : TriangulationB X}
    {f g : ∀ k, (T.Simplex k →₀ (Fin r → R)) →ₗ[R] (T'.Simplex k →₀ (Fin r → R))}
    (H : ℒ.IsHomotopic T T' f g) :
    ∃ h : ∀ n, Matrix (T'.Simplex (n + 1) × Fin r) (T.Simplex n × Fin r) R,
      chainMatrix (g 0) = chainMatrix (f 0) + ℒ.boundaryMatrix T' 0 * h 0 ∧
        ∀ n, chainMatrix (g (n + 1)) = chainMatrix (f (n + 1)) +
          ℒ.boundaryMatrix T' (n + 1) * h (n + 1) + h n * ℒ.boundaryMatrix T n := by
  obtain ⟨h, h0, hs⟩ := H
  refine ⟨fun n => chainMatrix (h n), ?_, fun n => ?_⟩
  · simp only [boundaryMatrix, ← chainMatrix_comp, ← chainMatrix_add]
    exact congrArg _ (LinearMap.ext h0)
  · simp only [boundaryMatrix, ← chainMatrix_comp, ← chainMatrix_add]
    exact congrArg _ (LinearMap.ext (hs n))

/-- The matrix of a gauge map, entry by entry. -/
theorem chainMatrix_gauge {r : ℕ} (T T' : TriangulationB X)
    (e : ∀ k, T.Simplex k → T'.Simplex k)
    (g : ∀ k, T.Simplex k → ((Fin r → R) ≃ₗ[R] (Fin r → R)))
    (p : T'.Simplex k × Fin r) (q : T.Simplex k) (j : Fin r) :
    chainMatrix (gauge T T' e g k) p (q, j) =
      if e k q = p.1 then g k q (Pi.single j 1) p.2 else 0 := by
  rw [chainMatrix_apply, gauge_single, Finsupp.single_apply]
  split_ifs <;> rfl

end SpineCalculus.Singular
