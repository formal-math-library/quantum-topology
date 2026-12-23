/-
Periodic domains of abstract diagrams of a manifold or a knot with one basepoint of each kind.
-/
import Canon.FloerAnalysis.HatComplex
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.Diag.AdmissiblePullback
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.PeriodicHomology

/-!
# Periodic domains of diagrams with one basepoint

A singly pointed diagram of a manifold on which every map to the circle has a logarithm, so of a
rational homology sphere, has no periodic domain and is admissible.  On a doubly pointed diagram
of a null-homologous knot the periodic domains that vanish at `w` vanish at `z`, so the second
basepoint filters the hat complex.

## Main results

* `FloerAnalysis.PointedDiagram.IsDiagramOf.isAdmissible_of_forall_isNull`,
  `FloerAnalysis.PointedDiagram.IsDiagramOf.isAdmissible_of_isRationalHomologySphere`.
* `FloerAnalysis.PointedDiagram.IsKnotDiagramOf.apply_eq_zero_of_isNullHomologous`,
  `FloerAnalysis.PointedDiagram.IsKnotDiagramOf.vanishesOnPeriodic_of_isNullHomologous`.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- A domain of circles on a surface, moved along an embedding `f` whose circles are reindexed,
is a domain of the image. -/
theorem Diag.isPeriodicDomain_extend {X : Type*} [TopologicalSpace X] {f : X → M}
    (hf : IsEmbedding f) {n m : ℕ} (e : Fin n → Fin m) (he : Surjective e)
    {a b : Fin m → Circle → X} {P : Set X} {φ : X → ℤ}
    (hφ : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet a) (Manifold3.circleSet b) P φ) :
    Manifold3.IsPeriodicDomain (range f) (Manifold3.circleSet fun i => f ∘ a (e i))
        (Manifold3.circleSet fun i => f ∘ b (e i)) (f '' P) (extend f φ 0) ∧
      ∀ x ∉ Manifold3.circleSet a ∪ Manifold3.circleSet b,
        f x ∈ range f \ (Manifold3.circleSet (fun i => f ∘ a (e i)) ∪
          Manifold3.circleSet fun i => f ∘ b (e i)) := by
  have hc : ∀ c : Fin m → Circle → X,
      Manifold3.circleSet (fun i => f ∘ c (e i)) = f '' Manifold3.circleSet c := fun c => by
    rw [Manifold3.circleSet_comp]
    exact congrArg (f '' ·) (he.iUnion_comp fun j => range (c j))
  have hx : extend f φ 0 ∘ f = φ := funext fun x => hf.injective.extend_apply φ 0 x
  have h := Diag.isPeriodicDomain_image hf (φ := extend f φ 0) (by rwa [hx])
  rw [image_univ] at h
  refine ⟨by rwa [hc, hc], fun x hxo => ⟨mem_range_self x, ?_⟩⟩
  rwa [hc, hc, ← image_union, hf.injective.mem_set_image]

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

namespace PointedDiagram

variable {D : PointedDiagram}

/-- A diagram with one basepoint of a manifold on which every map to the circle has a logarithm
has no periodic domain. -/
theorem IsDiagramOf.eq_zero_of_forall_isNull (h : D.IsDiagramOf o) (hk : D.k = 1)
    (hM : ∀ u : C(M, Circle), Bruschlinsky.IsNull u) {φ : D.Surface → ℤ}
    (hφ : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower)
      (Manifold3.circleSet D.upper) (range D.w) φ) :
    ∀ x ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper, φ x = 0 := by
  obtain ⟨H₁, H₂, ι, hD⟩ := h
  have hι := hD.complexStructure.isEmbedding
  obtain ⟨hψ, hmem⟩ := Diag.isPeriodicDomain_extend hι (Fin.cast D.genus_add_k_sub_one)
    (finCongr D.genus_add_k_sub_one).surjective hφ
  rw [hD.complexStructure.range_eq] at hψ hmem
  intro x hx
  rw [← hι.injective.extend_apply φ 0 x]
  suffices H : ∀ {k : ℕ} (_ : k = 1) {α β : Fin (D.genus + k - 1) → Circle → M} {v : Fin k → M},
      Manifold3.IsPointedHeegaardDiagram D.genus k H₁ H₂ α β v → ∀ {ψ : M → ℤ},
        Manifold3.IsPeriodicDomain (H₁ ∩ H₂) (Manifold3.circleSet α) (Manifold3.circleSet β)
          (range v) ψ → ∀ y ∈ (H₁ ∩ H₂) \ (Manifold3.circleSet α ∪ Manifold3.circleSet β),
          ψ y = 0 from
    H hk hD.isPointed (by rwa [range_comp]) _ (hmem x hx)
  intro k hk' α β v hp ψ hψ'
  subst hk'
  exact Diag.eq_zero_of_forall_isNull hM hp (mem_range_self _) hψ'

/-- A diagram with one basepoint of a manifold on which every map to the circle has a logarithm
is admissible. -/
theorem IsDiagramOf.isAdmissible_of_forall_isNull (h : D.IsDiagramOf o) (hk : D.k = 1)
    (hM : ∀ u : C(M, Circle), Bruschlinsky.IsNull u) : D.IsAdmissible :=
  fun _ hφ _ y hy => h.eq_zero_of_forall_isNull hk hM hφ y hy.2

/-- Every diagram with one basepoint of a rational homology sphere is admissible. -/
theorem IsDiagramOf.isAdmissible_of_isRationalHomologySphere (h : D.IsDiagramOf o)
    (hk : D.k = 1) (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M) : D.IsAdmissible := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  exact h.isAdmissible_of_forall_isNull hk (Diag.isNull_of_isRationalHomologySphere hM)

variable {z : Fin D.k → D.Surface} {K : Knot.Link (𝓡 3) M 1}

/-- On a doubly pointed diagram of a null-homologous knot a periodic domain that vanishes at the
first basepoint vanishes at the second. -/
theorem IsKnotDiagramOf.apply_eq_zero_of_isNullHomologous (h : D.IsKnotDiagramOf o z K)
    (hk : D.k = 1) (hK : K.IsNullHomologous) {φ : D.Surface → ℤ}
    (hφ : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower)
      (Manifold3.circleSet D.upper) (range D.w) φ) (i : Fin D.k) :
    φ (z i) = 0 := by
  obtain ⟨H₁, H₂, ι, hD, hKD⟩ := h
  have hι := hD.complexStructure.isEmbedding
  obtain ⟨hψ, -⟩ := Diag.isPeriodicDomain_extend hι (Fin.cast D.genus_add_k_sub_one)
    (finCongr D.genus_add_k_sub_one).surjective hφ
  rw [hD.complexStructure.range_eq] at hψ
  rw [← hι.injective.extend_apply φ 0 (z i)]
  suffices H : ∀ {k : ℕ} (_ : k = 1) {α β : Fin (D.genus + k - 1) → Circle → M}
      {v u : Fin k → M}, Manifold3.IsKnotDiagram D.genus k H₁ H₂ α β v u K → ∀ {ψ : M → ℤ},
        Manifold3.IsPeriodicDomain (H₁ ∩ H₂) (Manifold3.circleSet α) (Manifold3.circleSet β)
          (range v) ψ → ∀ j, ψ (u j) = 0 from
    H hk hKD (by rwa [range_comp]) i
  intro k hk' α β v u hp ψ hψ' j
  subst hk'
  rw [Subsingleton.elim j 0, Diag.eq_at_basepoints_of_isNullHomologous hp hK hψ']
  exact hψ'.2.1 _ (mem_range_self _)

/-- The second basepoint of a doubly pointed diagram of a null-homologous knot filters the hat
complex: its multiplicity vanishes on the periodic domains. -/
theorem IsKnotDiagramOf.vanishesOnPeriodic_of_isNullHomologous (h : D.IsKnotDiagramOf o z K)
    (hk : D.k = 1) (hK : K.IsNullHomologous) {Z : Finset D.Surface}
    (hZ : ∀ p ∈ Z, p ∈ range z) : D.VanishesOnPeriodic Z :=
  fun _ hφ => Finset.sum_eq_zero fun p hp => by
    obtain ⟨i, rfl⟩ := hZ p hp
    exact h.apply_eq_zero_of_isNullHomologous hk hK hφ i

/-- A diagram of a null-homologous knot that is admissible for both basepoints is admissible for
the first. -/
theorem IsKnotDiagramOf.isAdmissible_of_isNullHomologous (h : D.IsKnotDiagramOf o z K)
    (hk : D.k = 1) (hK : K.IsNullHomologous)
    (ha : Manifold3.IsAdmissibleDiagram univ D.lower D.upper (range D.w ∪ range z)) :
    D.IsAdmissible := fun φ hφ h0 => by
  refine ha φ ⟨hφ.1, ?_, hφ.2.2⟩ h0
  rintro y (hy | ⟨i, rfl⟩)
  exacts [hφ.2.1 y hy, h.apply_eq_zero_of_isNullHomologous hk hK hφ i]

end PointedDiagram

end FloerAnalysis
