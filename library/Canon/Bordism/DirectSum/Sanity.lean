/-
Tests for the direct sum of topological quantum field theories.
-/
import Canon.Bordism.DirectSum
import Canon.Bordism.PartitionFunction.Sanity
import Canon.Lemmas.Bordism.ColouringDirectSum

/-!
# Tests for `Canon.Bordism.DirectSum`

The tensor product of a family of maps over a list: its values on two manifolds and on none, the
identities and composition; every closed manifold is the disjoint union of a list of connected
manifolds, up to isomorphism.

A direct sum on connected manifolds: the space is the product of the two spaces, and a connected
bordism between connected manifolds acts on the two factors separately.  On a disjoint union of
two connected manifolds the space is the tensor product of the two products, not the product of
the two tensor products, and a connected bordism out of it kills the mixed tensors.

A direct sum on closed manifolds: the partition function of a connected closed manifold is the sum
of the two partition functions; on a disjoint union of two it is the product of the two sums.

Being a direct sum is symmetric in the two summands.

Examples: the colouring theory with colours in a disjoint union of two sets is a direct sum of the
two colouring theories; with two colours it is a direct sum of two copies of the theory with one
colour.  A theory with a nonzero space on some connected manifold is not a direct sum of itself
with itself, and the theory with three colours is not a direct sum of two theories with one
colour.
-/

namespace BordismB.DirectSumSanity

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open ClosedOrientedManifold TQFT

open scoped TensorProduct

universe u

variable {m : ℕ} {k : Type u} [Field k]

/-! ### Disjoint unions and tensor products over lists -/

/-- The tensor product of a family over two manifolds `M` and `N` is the tensor product of the
two maps, between `Z(M) ⊗ Z(N)` and `Z'(M) ⊗ Z'(N)`. -/
theorem μ_tensorList_pair (Z Z' : TQFT m (ModuleCat.{u} k)) (t : ∀ M, Z.obj M ⟶ Z'.obj M)
    (M N : ClosedOrientedManifold m) :
    μ Z.toFunctor M N ≫ tensorList Z Z' t [M, N] = (t M ⊗ₘ t N) ≫ μ Z'.toFunctor M N := by
  change μ Z.toFunctor M N ≫ δ Z.toFunctor M N ≫ (t M ⊗ₘ t N) ≫ μ Z'.toFunctor M N = _
  rw [Functor.Monoidal.μ_δ_assoc]

/-- The tensor product of a family over no manifolds is the identity of the scalars. -/
theorem ε_tensorList_nil (Z Z' : TQFT m (ModuleCat.{u} k)) (t : ∀ M, Z.obj M ⟶ Z'.obj M) :
    ε Z.toFunctor ≫ tensorList Z Z' t [] = ε Z'.toFunctor := by
  change ε Z.toFunctor ≫ η Z.toFunctor ≫ ε Z'.toFunctor = _
  rw [Functor.Monoidal.ε_η_assoc]

/-- The tensor product of the identities is the identity. -/
theorem tensorList_id (Z : TQFT m (ModuleCat.{u} k)) (L : List (ClosedOrientedManifold m)) :
    tensorList Z Z (fun M => 𝟙 (Z.obj M)) L = 𝟙 (Z.obj (sumList L)) := by
  induction L with
  | nil => exact Functor.Monoidal.η_ε Z.toFunctor
  | cons M L ih =>
    cases L with
    | nil => rfl
    | cons N L =>
      change δ Z.toFunctor M (sumList (N :: L)) ≫
        (𝟙 (Z.obj M) ⊗ₘ tensorList Z Z (fun M => 𝟙 (Z.obj M)) (N :: L)) ≫
          μ Z.toFunctor M (sumList (N :: L)) = _
      rw [ih, id_tensorHom_id, Category.id_comp, Functor.Monoidal.δ_μ]
      rfl

/-- The tensor product of composites is the composite of the tensor products. -/
theorem tensorList_comp (Z Z' Z'' : TQFT m (ModuleCat.{u} k)) (t : ∀ M, Z.obj M ⟶ Z'.obj M)
    (s : ∀ M, Z'.obj M ⟶ Z''.obj M) (L : List (ClosedOrientedManifold m)) :
    tensorList Z Z' t L ≫ tensorList Z' Z'' s L = tensorList Z Z'' (fun M => t M ≫ s M) L := by
  induction L with
  | nil =>
    change (η Z.toFunctor ≫ ε Z'.toFunctor) ≫ η Z'.toFunctor ≫ ε Z''.toFunctor =
      η Z.toFunctor ≫ ε Z''.toFunctor
    rw [Category.assoc, Functor.Monoidal.ε_η_assoc]
  | cons M L ih =>
    cases L with
    | nil => rfl
    | cons N L =>
      change (δ Z.toFunctor M (sumList (N :: L)) ≫ (t M ⊗ₘ tensorList Z Z' t (N :: L)) ≫
          μ Z'.toFunctor M (sumList (N :: L))) ≫
        δ Z'.toFunctor M (sumList (N :: L)) ≫ (s M ⊗ₘ tensorList Z' Z'' s (N :: L)) ≫
          μ Z''.toFunctor M (sumList (N :: L)) =
        δ Z.toFunctor M (sumList (N :: L)) ≫
          ((t M ≫ s M) ⊗ₘ tensorList Z Z'' (fun M => t M ≫ s M) (N :: L)) ≫
            μ Z''.toFunctor M (sumList (N :: L))
      rw [← ih, Category.assoc, Category.assoc, Functor.Monoidal.μ_δ_assoc,
        tensorHom_comp_tensorHom_assoc]

/-- Every closed manifold is the disjoint union of a list of connected manifolds, up to an
isomorphism of the bordism category, so that the lists of connected manifolds reach every closed
manifold. -/
theorem exists_iso_sumList (M : ClosedOrientedManifold m) :
    ∃ L : List (ClosedOrientedManifold m),
      (∀ C ∈ L, ConnectedSpace C.carrier) ∧ Nonempty (sumList L ≅ M) := by
  refine induction_on_components (P := fun M => ∃ L : List (ClosedOrientedManifold m),
    (∀ C ∈ L, ConnectedSpace C.carrier) ∧ Nonempty (sumList L ≅ M)) ?_ ?_ ?_ M
  · rintro M N φ hφ ⟨L, hL, ⟨e⟩⟩
    exact ⟨L, hL, ⟨e ≪≫ isoOfDiffeo φ hφ⟩⟩
  · exact ⟨[], fun _ h => absurd h List.not_mem_nil, ⟨Iso.refl _⟩⟩
  · rintro C N hC ⟨L, hL, ⟨e⟩⟩
    refine ⟨C :: L, fun D hD => ?_, ?_⟩
    · rcases List.mem_cons.1 hD with rfl | hD
      · exact hC
      · exact hL D hD
    · cases L with
      | nil => exact ⟨(ρ_ C).symm ≪≫ whiskerLeftIso C e⟩
      | cons D L => exact ⟨whiskerLeftIso C e⟩

/-! ### Connected manifolds and connected bordisms between them -/

variable {Z Z₁ Z₂ : TQFT m (ModuleCat.{u} k)}

/-- The projections and inclusions of a direct sum on elements: on a connected manifold each
inclusion is a section of its projection, the two summands are complementary, and the mixed
composites vanish; a connected bordism between connected manifolds acts through the summands, and
so does a connected bordism from the disjoint union of two connected manifolds, on the tensors of
the projections. -/
theorem exists_projections_inclusions (h : IsDirectSum Z Z₁ Z₂) :
    ∃ (p₁ : ∀ M, Z.obj M →ₗ[k] Z₁.obj M) (i₁ : ∀ M, Z₁.obj M →ₗ[k] Z.obj M)
      (p₂ : ∀ M, Z.obj M →ₗ[k] Z₂.obj M) (i₂ : ∀ M, Z₂.obj M →ₗ[k] Z.obj M),
      (∀ M : ClosedOrientedManifold m, ConnectedSpace M.carrier →
        (∀ y, p₁ M (i₁ M y) = y) ∧ (∀ y, p₂ M (i₂ M y) = y) ∧ (∀ y, p₂ M (i₁ M y) = 0) ∧
          (∀ y, p₁ M (i₂ M y) = 0) ∧ ∀ x, i₁ M (p₁ M x) + i₂ M (p₂ M x) = x) ∧
      (∀ M N : ClosedOrientedManifold m, ConnectedSpace M.carrier → ConnectedSpace N.carrier →
        ∀ W : BordismB M N, ConnectedSpace W.carrier → ∀ x : Z.obj M,
          (Z.map (Hom.mk W)).hom x = i₁ N ((Z₁.map (Hom.mk W)).hom (p₁ M x)) +
            i₂ N ((Z₂.map (Hom.mk W)).hom (p₂ M x))) ∧
      ∀ M N P : ClosedOrientedManifold m, ConnectedSpace M.carrier → ConnectedSpace N.carrier →
        ConnectedSpace P.carrier → ∀ W : BordismB (M ⊗ N) P, ConnectedSpace W.carrier →
          ∀ (u : Z.obj M) (v : Z.obj N),
            (Z.map (Hom.mk W)).hom ((μ Z.toFunctor M N).hom (u ⊗ₜ[k] v)) =
              i₁ P ((Z₁.map (Hom.mk W)).hom ((μ Z₁.toFunctor M N).hom (p₁ M u ⊗ₜ[k] p₁ N v))) +
                i₂ P ((Z₂.map (Hom.mk W)).hom
                  ((μ Z₂.toFunctor M N).hom (p₂ M u ⊗ₜ[k] p₂ N v))) := by
  obtain ⟨p₁, i₁, p₂, i₂, hc, hW⟩ := h
  refine ⟨fun M => (p₁ M).hom, fun M => (i₁ M).hom, fun M => (p₂ M).hom, fun M => (i₂ M).hom,
    fun M hM => ?_, fun M N hM hN W hWc x => ?_, fun M N P hM hN hP W hWc u v => ?_⟩
  · obtain ⟨e1, e2, e3⟩ := hc M hM
    have h1 : ∀ y, (p₁ M).hom ((i₁ M).hom y) = y := fun y =>
      congrArg (fun f : Z₁.obj M ⟶ Z₁.obj M => f.hom y) e1
    have h2 : ∀ y, (p₂ M).hom ((i₂ M).hom y) = y := fun y =>
      congrArg (fun f : Z₂.obj M ⟶ Z₂.obj M => f.hom y) e2
    have h3 : ∀ x, (i₁ M).hom ((p₁ M).hom x) + (i₂ M).hom ((p₂ M).hom x) = x := fun x =>
      congrArg (fun f : Z.obj M ⟶ Z.obj M => f.hom x) e3
    refine ⟨h1, h2, fun y => ?_, fun y => ?_, h3⟩
    · have h := h3 ((i₁ M).hom y)
      rw [h1, add_eq_left] at h
      have h' := congrArg (p₂ M).hom h
      rwa [h2, map_zero] at h'
    · have h := h3 ((i₂ M).hom y)
      rw [h2, add_eq_right] at h
      have h' := congrArg (p₁ M).hom h
      rwa [h1, map_zero] at h'
  · have h := hW [M] [N] (fun M' hM' => by rwa [List.mem_singleton.1 hM'])
      (fun N' hN' => by rwa [List.mem_singleton.1 hN']) W hWc
    exact congrArg (fun f : Z.obj M ⟶ Z.obj N => f.hom x) h
  · have h := hW [M, N] [P]
      (fun M' hM' => by
        rcases List.mem_cons.1 hM' with rfl | hM'
        · exact hM
        · rwa [List.mem_singleton.1 hM'])
      (fun N' hN' => by rwa [List.mem_singleton.1 hN']) W hWc
    have h1 : ∀ (Z' : TQFT m (ModuleCat.{u} k)) (t : ∀ M, Z.obj M ⟶ Z'.obj M),
        (tensorList Z Z' t [M, N]).hom ((μ Z.toFunctor M N).hom (u ⊗ₜ[k] v)) =
          (μ Z'.toFunctor M N).hom ((t M).hom u ⊗ₜ[k] (t N).hom v) := fun Z' t =>
      congrArg (fun f : Z.obj M ⊗ Z.obj N ⟶ Z'.obj (M ⊗ N) => f.hom (u ⊗ₜ[k] v))
        (μ_tensorList_pair Z Z' t M N)
    have h2 := congrArg (fun f : Z.obj (M ⊗ N) ⟶ Z.obj P =>
      f.hom ((μ Z.toFunctor M N).hom (u ⊗ₜ[k] v))) h
    change _ = (i₁ P).hom ((Z₁.map (Hom.mk W)).hom
        ((tensorList Z Z₁ p₁ [M, N]).hom ((μ Z.toFunctor M N).hom (u ⊗ₜ[k] v)))) +
      (i₂ P).hom ((Z₂.map (Hom.mk W)).hom
        ((tensorList Z Z₂ p₂ [M, N]).hom ((μ Z.toFunctor M N).hom (u ⊗ₜ[k] v)))) at h2
    rw [h1, h1] at h2
    exact h2

/-- In a direct sum, the space of a connected manifold is the product of the two spaces, and a
connected bordism between connected manifolds acts on the two factors separately: it is the map
`Z₁(W) ⊕ Z₂(W)`.  A connected bordism from the disjoint union of two connected manifolds kills
the mixed tensors, those of a vector of the first factor with a vector of the second. -/
theorem exists_bijective_prod (h : IsDirectSum Z Z₁ Z₂) :
    ∃ e : ∀ M : ClosedOrientedManifold m, Z.obj M →ₗ[k] Z₁.obj M × Z₂.obj M,
      (∀ M : ClosedOrientedManifold m, ConnectedSpace M.carrier → Function.Bijective (e M)) ∧
      (∀ M N : ClosedOrientedManifold m, ConnectedSpace M.carrier → ConnectedSpace N.carrier →
        ∀ W : BordismB M N, ConnectedSpace W.carrier → ∀ x : Z.obj M,
          e N ((Z.map (Hom.mk W)).hom x) =
            ((Z₁.map (Hom.mk W)).hom (e M x).1, (Z₂.map (Hom.mk W)).hom (e M x).2)) ∧
      ∀ M N P : ClosedOrientedManifold m, ConnectedSpace M.carrier → ConnectedSpace N.carrier →
        ConnectedSpace P.carrier → ∀ W : BordismB (M ⊗ N) P, ConnectedSpace W.carrier →
          ∀ (u : Z.obj M) (v : Z.obj N), (e M u).2 = 0 → (e N v).1 = 0 →
            (Z.map (Hom.mk W)).hom ((μ Z.toFunctor M N).hom (u ⊗ₜ[k] v)) = 0 := by
  obtain ⟨p₁, i₁, p₂, i₂, hc, hW, hW'⟩ := exists_projections_inclusions h
  refine ⟨fun M => (p₁ M).prod (p₂ M), fun M hM => ⟨fun x x' hx => ?_, fun y => ?_⟩,
    fun M N hM hN W hWc x => ?_, fun M N P hM hN hP W hWc u v hu hv => ?_⟩
  · obtain ⟨-, -, -, -, h3⟩ := hc M hM
    have hx1 : p₁ M x = p₁ M x' := congrArg Prod.fst hx
    have hx2 : p₂ M x = p₂ M x' := congrArg Prod.snd hx
    rw [← h3 x, ← h3 x', hx1, hx2]
  · obtain ⟨h1, h2, h12, h21, -⟩ := hc M hM
    refine ⟨i₁ M y.1 + i₂ M y.2, Prod.ext ?_ ?_⟩
    · change p₁ M (i₁ M y.1 + i₂ M y.2) = y.1
      rw [map_add, h1, h21, add_zero]
    · change p₂ M (i₁ M y.1 + i₂ M y.2) = y.2
      rw [map_add, h12, h2, zero_add]
  · obtain ⟨h1, h2, h12, h21, -⟩ := hc N hN
    rw [hW M N hM hN W hWc x]
    refine Prod.ext ?_ ?_
    · change p₁ N (i₁ N _ + i₂ N _) = (Z₁.map (Hom.mk W)).hom (p₁ M x)
      rw [map_add, h1, h21, add_zero]
    · change p₂ N (i₁ N _ + i₂ N _) = (Z₂.map (Hom.mk W)).hom (p₂ M x)
      rw [map_add, h12, h2, zero_add]
  · have hu' : p₂ M u = 0 := hu
    have hv' : p₁ N v = 0 := hv
    rw [hW' M N P hM hN hP W hWc u v, hu', hv', TensorProduct.tmul_zero, TensorProduct.zero_tmul,
      map_zero, map_zero, map_zero, map_zero, map_zero, map_zero, add_zero]

/-- In a direct sum, the space of a connected manifold is the product of the two spaces. -/
theorem nonempty_linearEquiv_prod (h : IsDirectSum Z Z₁ Z₂) (M : ClosedOrientedManifold m)
    [hM : ConnectedSpace M.carrier] : Nonempty (Z.obj M ≃ₗ[k] Z₁.obj M × Z₂.obj M) := by
  obtain ⟨e, he, -⟩ := exists_bijective_prod h
  exact ⟨LinearEquiv.ofBijective (e M) (he M hM)⟩

/-- In a direct sum, the dimension of the space of a connected manifold is the sum of the two
dimensions. -/
theorem finrank_obj (h : IsDirectSum Z Z₁ Z₂) (M : ClosedOrientedManifold m)
    [ConnectedSpace M.carrier] :
    Module.finrank k (Z.obj M) = Module.finrank k (Z₁.obj M) + Module.finrank k (Z₂.obj M) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_prod h M
  have := TQFTSanity.finite_obj Z₁ M
  have := TQFTSanity.finite_obj Z₂ M
  rw [e.finrank_eq, Module.finrank_prod]

/-- In a direct sum, the space of the disjoint union of two connected manifolds is the tensor
product of the two products: the sum is not taken of the spaces of the disjoint union. -/
theorem nonempty_linearEquiv_tensor (h : IsDirectSum Z Z₁ Z₂) (M N : ClosedOrientedManifold m)
    [ConnectedSpace M.carrier] [ConnectedSpace N.carrier] :
    Nonempty (Z.obj (M ⊗ N) ≃ₗ[k] (Z₁.obj M × Z₂.obj M) ⊗[k] (Z₁.obj N × Z₂.obj N)) := by
  obtain ⟨eM⟩ := nonempty_linearEquiv_prod h M
  obtain ⟨eN⟩ := nonempty_linearEquiv_prod h N
  exact ⟨(Functor.Monoidal.μIso Z.toFunctor M N).toLinearEquiv.symm.trans
    (TensorProduct.congr eM eN)⟩

/-! ### Closed manifolds -/

/-- The partition function of a connected closed manifold in a direct sum is the sum of the two
partition functions. -/
theorem partitionFunction_add (h : IsDirectSum Z Z₁ Z₂) (W : BordismB (empty m) (empty m))
    [hW : ConnectedSpace W.carrier] :
    Z.partitionFunction W = Z₁.partitionFunction W + Z₂.partitionFunction W := by
  obtain ⟨p₁, i₁, p₂, i₂, -, hf⟩ := h
  have h : Z.map (Hom.mk W : empty m ⟶ empty m) =
      (η Z.toFunctor ≫ ε Z₁.toFunctor) ≫ Z₁.map (Hom.mk W : empty m ⟶ empty m) ≫
          η Z₁.toFunctor ≫ ε Z.toFunctor +
        (η Z.toFunctor ≫ ε Z₂.toFunctor) ≫ Z₂.map (Hom.mk W : empty m ⟶ empty m) ≫
          η Z₂.toFunctor ≫ ε Z.toFunctor :=
    hf [] [] (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil) W hW
  have key : ε Z.toFunctor ≫ Z.map (Hom.mk W : empty m ⟶ empty m) ≫ η Z.toFunctor =
      ε Z₁.toFunctor ≫ Z₁.map (Hom.mk W : empty m ⟶ empty m) ≫ η Z₁.toFunctor +
        ε Z₂.toFunctor ≫ Z₂.map (Hom.mk W : empty m ⟶ empty m) ≫ η Z₂.toFunctor := by
    rw [h]
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
      Functor.Monoidal.ε_η, Functor.Monoidal.ε_η_assoc, Category.comp_id]
  exact congrArg (fun f : 𝟙_ (ModuleCat.{u} k) ⟶ 𝟙_ (ModuleCat.{u} k) => f.hom (1 : k)) key

/-- On the disjoint union of two connected closed manifolds the partition function of a direct
sum is the product of the two sums, not the sum of the two products. -/
theorem partitionFunction_glue (h : IsDirectSum Z Z₁ Z₂) (W W' : BordismB (empty m) (empty m))
    [ConnectedSpace W.carrier] [ConnectedSpace W'.carrier] :
    Z.partitionFunction (glue W W') =
      (Z₁.partitionFunction W + Z₂.partitionFunction W) *
        (Z₁.partitionFunction W' + Z₂.partitionFunction W') := by
  rw [PartitionFunctionSanity.partitionFunction_glue, partitionFunction_add h,
    partitionFunction_add h]

/-- A direct sum on connected bordisms with an empty end.  A connected bordism `W` from a
connected manifold `M` to the empty manifold gives the form `Z₁(W) ∘ p₁ + Z₂(W) ∘ p₂` on `Z(M)`,
and a connected bordism `W` from the empty manifold to a connected manifold `N` gives the vector
`i₁ (Z₁(W) 1) + i₂ (Z₂(W) 1)` of `Z(N)`; the spaces of the empty manifold are read as `k`. -/
theorem exists_projections_inclusions_of_empty (h : IsDirectSum Z Z₁ Z₂) :
    ∃ (p₁ : ∀ M, Z.obj M →ₗ[k] Z₁.obj M) (i₁ : ∀ M, Z₁.obj M →ₗ[k] Z.obj M)
      (p₂ : ∀ M, Z.obj M →ₗ[k] Z₂.obj M) (i₂ : ∀ M, Z₂.obj M →ₗ[k] Z.obj M),
      (∀ M : ClosedOrientedManifold m, ConnectedSpace M.carrier →
        (∀ y, p₁ M (i₁ M y) = y) ∧ (∀ y, p₂ M (i₂ M y) = y) ∧
          ∀ x, i₁ M (p₁ M x) + i₂ M (p₂ M x) = x) ∧
      (∀ M : ClosedOrientedManifold m, ConnectedSpace M.carrier →
        ∀ W : BordismB M (empty m), ConnectedSpace W.carrier → ∀ x : Z.obj M,
          (Z.map (Hom.mk W : M ⟶ empty m) ≫ η Z.toFunctor).hom x =
            (Z₁.map (Hom.mk W : M ⟶ empty m) ≫ η Z₁.toFunctor).hom (p₁ M x) +
              (Z₂.map (Hom.mk W : M ⟶ empty m) ≫ η Z₂.toFunctor).hom (p₂ M x)) ∧
      ∀ N : ClosedOrientedManifold m, ConnectedSpace N.carrier →
        ∀ W : BordismB (empty m) N, ConnectedSpace W.carrier →
          (ε Z.toFunctor ≫ Z.map (Hom.mk W : empty m ⟶ N)).hom (1 : k) =
            i₁ N ((ε Z₁.toFunctor ≫ Z₁.map (Hom.mk W : empty m ⟶ N)).hom (1 : k)) +
              i₂ N ((ε Z₂.toFunctor ≫ Z₂.map (Hom.mk W : empty m ⟶ N)).hom (1 : k)) := by
  obtain ⟨p₁, i₁, p₂, i₂, hc, hW⟩ := h
  refine ⟨fun M => (p₁ M).hom, fun M => (i₁ M).hom, fun M => (p₂ M).hom, fun M => (i₂ M).hom,
    fun M hM => ?_, fun M hM W hWc x => ?_, fun N hN W hWc => ?_⟩
  · obtain ⟨e1, e2, e3⟩ := hc M hM
    exact ⟨fun y => congrArg (fun f : Z₁.obj M ⟶ Z₁.obj M => f.hom y) e1,
      fun y => congrArg (fun f : Z₂.obj M ⟶ Z₂.obj M => f.hom y) e2,
      fun x => congrArg (fun f : Z.obj M ⟶ Z.obj M => f.hom x) e3⟩
  · have h : Z.map (Hom.mk W : M ⟶ empty m) =
        p₁ M ≫ Z₁.map (Hom.mk W : M ⟶ empty m) ≫ η Z₁.toFunctor ≫ ε Z.toFunctor +
          p₂ M ≫ Z₂.map (Hom.mk W : M ⟶ empty m) ≫ η Z₂.toFunctor ≫ ε Z.toFunctor :=
      hW [M] [] (fun M' hM' => by rwa [List.mem_singleton.1 hM'])
        (fun _ h => absurd h List.not_mem_nil) W hWc
    have key : Z.map (Hom.mk W : M ⟶ empty m) ≫ η Z.toFunctor =
        p₁ M ≫ Z₁.map (Hom.mk W : M ⟶ empty m) ≫ η Z₁.toFunctor +
          p₂ M ≫ Z₂.map (Hom.mk W : M ⟶ empty m) ≫ η Z₂.toFunctor := by
      rw [h]
      simp only [Preadditive.add_comp, Category.assoc, Functor.Monoidal.ε_η, Category.comp_id]
    exact congrArg (fun f : Z.obj M ⟶ 𝟙_ (ModuleCat.{u} k) => f.hom x) key
  · have h : Z.map (Hom.mk W : empty m ⟶ N) =
        (η Z.toFunctor ≫ ε Z₁.toFunctor) ≫ Z₁.map (Hom.mk W : empty m ⟶ N) ≫ i₁ N +
          (η Z.toFunctor ≫ ε Z₂.toFunctor) ≫ Z₂.map (Hom.mk W : empty m ⟶ N) ≫ i₂ N :=
      hW [] [N] (fun _ h => absurd h List.not_mem_nil)
        (fun N' hN' => by rwa [List.mem_singleton.1 hN']) W hWc
    have key : ε Z.toFunctor ≫ Z.map (Hom.mk W : empty m ⟶ N) =
        ε Z₁.toFunctor ≫ Z₁.map (Hom.mk W : empty m ⟶ N) ≫ i₁ N +
          ε Z₂.toFunctor ≫ Z₂.map (Hom.mk W : empty m ⟶ N) ≫ i₂ N := by
      rw [h]
      simp only [Preadditive.comp_add, Category.assoc, Functor.Monoidal.ε_η_assoc]
    exact congrArg (fun f : 𝟙_ (ModuleCat.{u} k) ⟶ Z.obj N => f.hom (1 : k)) key

/-! ### Symmetry -/

/-- A direct sum of `Z₁` and `Z₂` is a direct sum of `Z₂` and `Z₁`. -/
theorem isDirectSum_comm (h : IsDirectSum Z Z₁ Z₂) : IsDirectSum Z Z₂ Z₁ := by
  obtain ⟨p₁, i₁, p₂, i₂, hc, hf⟩ := h
  refine ⟨p₂, i₂, p₁, i₁, fun M hM => ?_, fun L L' hL hL' W hW => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hc M hM
    exact ⟨h2, h1, (add_comm _ _).trans h3⟩
  · exact (hf L L' hL hL' W hW).trans (add_comm _ _)

/-! ### Examples -/

/-- The colouring theory with colours in a disjoint union of two sets is a direct sum of the two
colouring theories. -/
theorem isDirectSum_colouringTQFT (k : Type u) [Field k] (κ κ' : Type) [Finite κ] [Finite κ']
    (m : ℕ) :
    IsDirectSum (colouringTQFT k (κ ⊕ κ') m) (colouringTQFT k κ m) (colouringTQFT k κ' m) :=
  isDirectSum_colouringTQFT_sum k κ κ' m

/-- Over the rationals the colouring theory with two colours is a direct sum of two copies of the
colouring theory with one colour. -/
theorem isDirectSum_colouringTQFT_two (m : ℕ) :
    IsDirectSum (colouringTQFT ℚ (Unit ⊕ Unit) m) (colouringTQFT ℚ Unit m)
      (colouringTQFT ℚ Unit m) :=
  isDirectSum_colouringTQFT_sum ℚ Unit Unit m

/-! ### Theories which are not direct sums -/

/-- A theory whose space on some connected manifold is not zero is not a direct sum of itself
with itself. -/
theorem not_isDirectSum_self (Z : TQFT m (ModuleCat.{u} k)) (M : ClosedOrientedManifold m)
    [ConnectedSpace M.carrier] [Nontrivial (Z.obj M)] : ¬ IsDirectSum Z Z Z := by
  intro h
  have := TQFTSanity.finite_obj Z M
  have h1 := finrank_obj h M
  have h2 : 0 < Module.finrank k (Z.obj M) := Module.finrank_pos
  omega

/-- The colouring theory with one colour on the points is not a direct sum of itself with
itself: its space on the point has dimension one. -/
theorem not_isDirectSum_colouringTQFT_unit :
    ¬ IsDirectSum (colouringTQFT k Unit 0) (colouringTQFT k Unit 0) (colouringTQFT k Unit 0) := by
  intro h
  have : ConnectedSpace point.carrier :=
    inferInstanceAs (ConnectedSpace (EuclideanSpace ℝ (Fin 0)))
  have h1 := finrank_obj h point
  rw [TQFTSanity.finrank_colouringTQFT_obj_point, Nat.card_eq_fintype_card,
    Fintype.card_unit] at h1
  exact absurd h1 (by decide)

/-- Over the rationals the colouring theory with three colours is not a direct sum of two copies
of the colouring theory with one colour: the partition functions of the sphere are `3` and
`1`. -/
theorem not_isDirectSum_colouringTQFT_three (m : ℕ) :
    ¬ IsDirectSum (colouringTQFT ℚ (Fin 3) m) (colouringTQFT ℚ Unit m)
      (colouringTQFT ℚ Unit m) := by
  intro h
  have := TQFTSanity.connectedSpace_sphere m
  have h1 := partitionFunction_add h (sphere m)
  rw [PartitionFunctionSanity.partitionFunction_colouringTQFT_sphere,
    PartitionFunctionSanity.partitionFunction_colouringTQFT_sphere, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_unit] at h1
  norm_num at h1

end BordismB.DirectSumSanity
