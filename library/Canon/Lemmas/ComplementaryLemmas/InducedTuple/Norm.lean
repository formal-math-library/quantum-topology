import Canon.Lemmas.ComplementaryLemmas.InducedTuple.Factorisation
import Canon.Lemmas.ComplementaryLemmas.InducedTuple.FoldTransport

/-!
# Existence of the norm of a commutative algebra with an action

Let a group `G` permute `n` places freely and transitively, and let `A` be a commutative algebra
with an action of `G` in an ∞-operad with equivariant tensor products.  The tuple `(A, …, A)`, on
which `G` acts through the places and through `A`, is induced: a map to it is given by its component
at one place.  So the identity of the underlying object `R` of `A` gives a map
`(R, …, R) ⟶ (A, …, A)`, and this followed by the multiplication of `A` factors through
`R ⊗ ⋯ ⊗ R`.

## Main results

* `ComplementaryLemmas.InducedTuple.exists_isEquivariantNorm`: the norm `R ⊗ ⋯ ⊗ R ⟶ A` exists.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

noncomputable section

namespace ComplementaryLemmas.InducedTuple

section Slice

variable {O : SSet.{u}} {z : O _⦋0⦌} (φ : Δ[1] ⟶ slice z)

/-- The last face of an edge with a further vertex. -/
theorem δ_two_yonedaEquiv : O.δ 2 (SSet.yonedaEquiv φ).1 = SSet.yonedaEquiv (φ ≫ body z) := by
  rw [yonedaEquiv_comp]
  exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ => O.map θ.op (SSet.yonedaEquiv φ).1) (init_mk 1).symm

/-- The first face of an edge with a further vertex. -/
theorem δ_zero_yonedaEquiv :
    O.δ 0 (SSet.yonedaEquiv φ).1 = (φ.app _ (stdSimplex.obj₀Equiv.symm 1)).1 := by
  rw [← InfinityCat.δ_zero_yonedaEquiv]
  exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ => O.map θ.op (SSet.yonedaEquiv φ).1) (snoc_δ 0).symm

/-- The middle face of an edge with a further vertex. -/
theorem δ_one_yonedaEquiv :
    O.δ 1 (SSet.yonedaEquiv φ).1 = (φ.app _ (stdSimplex.obj₀Equiv.symm 0)).1 := by
  rw [← InfinityCat.δ_one_yonedaEquiv]
  exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ => O.map θ.op (SSet.yonedaEquiv φ).1) (snoc_δ 1).symm

end Slice

variable {G : Type u} [Group G] {n : ℕ} {ρ : G →* Equiv.Perm (Fin n)} {O : SSet.{u}}
  {q : O ⟶ finPointedNerve.{u}} (P : EquivariantTensorProduct q ρ fun _ => 𝟙 (underlyingCategory q))
  {i : Fin n} {ε : Fin n ≃ G}
  (A : nerve (SingleObj G) ⟶ (operadAlgebras (𝟙 finPointedNerve.{u}) q : SSet.{u}))

/-- The underlying object of a commutative algebra with an action. -/
abbrev underlying : (underlyingCategory q) _⦋0⦌ :=
  (A ≫ commAlgebraForget q).app _ (baseVertex G)

/-- The transport of the underlying objects of `A` to their tensor product lies over the maps over
which `A` multiplies. -/
def multiplication : nerve (SingleObj G) ⊗ Δ[1] ⟶ O :=
  lift (foldAt P (underlying A) ≫ q) (fst _ _) ≫ commAlgebraFamily A

theorem multiplication_comp :
    multiplication P A ≫ q = foldAt P (underlying A) ≫ q := by
  rw [multiplication, Category.assoc, commAlgebraFamily_proj, lift_fst]

theorem ι₀_multiplication :
    ι₀ ≫ multiplication P A = algebraTuple ρ (commAlgebraFamily A) := by
  rw [multiplication, ← Category.assoc, comp_lift, ι₀_foldAt_comp, ι₀_fst]
  rfl

theorem ι₁_multiplication :
    ι₁ ≫ multiplication P A = A ≫ commAlgebraForget q ≫ underlyingι q := by
  rw [multiplication, ← Category.assoc, comp_lift, ι₁_foldAt_comp, ι₁_fst, comp_commAlgebraForget]

theorem algebraTuple_comp : algebraTuple ρ (commAlgebraFamily A) ≫ q = permNerveMap ρ := by
  rw [algebraTuple, Category.assoc, commAlgebraFamily_proj, lift_fst]

variable (i) in
/-- The projection of the tuple of the underlying objects to one of them. -/
def componentCone : (slice ((fromVertices ρ i ≫ commAlgebraFamily A).app _ (finalVertex G))) _⦋0⦌ :=
  ⟨componentEdge P (underlying A) i, by
    rw [show atLast ⦋0⦌ = SimplexCategory.δ 0 from SimplexCategory.δ_zero_eq_const.symm]
    refine (δ_zero_componentEdge P _ i).trans ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (comp_commAlgebraForget A) (op ⦋0⦌))
      (baseVertex G)).trans ?_
    refine congrArg ((commAlgebraFamily A).app _) (Eq.trans ?_ (fromVertices_final (ρ := ρ) i).symm)
    have h := InfinityCat.const_app_zero (finStarVertex.{u} 1) (baseVertex G)
    exact congrArg (fun s => (s, baseVertex G)) h⟩

/-- The norm of a commutative algebra with an action exists if the group permutes the places freely
and transitively. -/
theorem exists_isEquivariantNorm (hq : IsInfinityOperad q) (hε : ∀ j, ρ (ε j) i = j) :
    ∃ norm : nerve (SingleObj G) ⊗ Δ[1] ⟶ underlyingCategory q, IsEquivariantNorm P i A norm ∧
      ι₀ ≫ norm = lift (𝟙 _) (SSet.const (underlying A)) ≫ P.tensor ∧
      ι₁ ≫ norm = A ≫ commAlgebraForget q := by
  have : InnerFibration q := ⟨hq.1⟩
  obtain ⟨u, ⟨hu, hu₁, φ, hφ, hφ', hφ₀, hφ₁⟩, hu₀⟩ := exists_induced
    (algebraCone_body ρ i (commAlgebraFamily A))
    (isProductOf_algebra hq (commAlgebraFamily_proj A)
      (fun b _ hf => isCocartesianEdge_commAlgebraFamily A b hf) hε)
    (v₀ := lift (𝟙 _) (SSet.const (underlying A)) ≫ P.tuple) (e := componentCone P i A) (by
      rw [algebraTuple_comp, Category.assoc, P.tuple_proj, lift_fst_assoc, Category.id_comp]) (by
      rw [proj_one]
      refine Eq.trans ?_ (δ_one_componentEdge P (underlying A) i)
      exact congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => O.map θ.op (componentEdge P (underlying A) i))
        (init_mk 0)) (by
      refine Subtype.ext ((app_componentEdge P (underlying A) i).trans ?_)
      refine Eq.trans ?_ (congrArg (q.app _) (algebraCone_vertex (ρ := ρ) (i := i)
        (A := commAlgebraFamily A) 1)).symm
      refine Eq.trans ?_ (ConcreteCategory.congr_hom
        (NatTrans.congr_app (commAlgebraFamily_proj A) (op ⦋1⦌)) _).symm
      exact congrArg (fun j => finStarEdge (FinPointed.proj n j))
        (congrArg (fun e : Equiv.Perm (Fin n) => e i) (map_one ρ)).symm)
  obtain ⟨σ, τ, h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_factorisation (p := (ihom _).map q)
    (u := toSimplex u) (m := toSimplex (multiplication P A)) (isCoCartesianEdge_foldAt P _ hq.1)
    (by rw [δ_zero_toSimplex, δ_one_toSimplex, hu₁, ι₀_multiplication])
    (by rw [δ_one_toSimplex, δ_one_toSimplex, ι₀_foldAt, hu₀])
    (by rw [map_toSimplex, map_toSimplex, multiplication_comp])
    (by
      rw [map_toSimplex, map_toSimplex, δ_one_toSimplex, σ_toSimplex, whiskerLeft_fst_assoc, hu,
        algebraTuple_comp, ι₀_foldAt_comp])
  obtain ⟨σ, rfl⟩ := toSimplex_surjective σ
  obtain ⟨τ, rfl⟩ := toSimplex_surjective τ
  rw [δ_toSimplex] at h₁ h₂ h₃ h₄
  rw [δ_toSimplex] at h₄
  rw [map_toSimplex, map_toSimplex, σ_toSimplex] at h₆
  replace h₁ := toSimplex_injective h₁
  replace h₂ := toSimplex_injective h₂
  replace h₃ := toSimplex_injective h₃
  replace h₄ := toSimplex_injective h₄
  replace h₆ := toSimplex_injective h₆
  have hnorm : (nerve (SingleObj G) ◁ stdSimplex.δ 0 ≫ τ) ≫ q = SSet.const (finStarVertex 1) := by
    have hδ : (stdSimplex.δ 0 : Δ[1] ⟶ Δ[2]) ≫ stdSimplex.σ 1 = stdSimplex.σ 0 ≫ stdSimplex.δ 0 :=
      stdSimplex.{u}.δ_comp_σ_of_le (i := 0) (j := 0) le_rfl
    rw [Category.assoc, h₆, ← MonoidalCategory.whiskerLeft_comp_assoc, hδ,
      MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_δ_zero_comp, ι₁_foldAt_comp, comp_const,
      comp_const]
  refine ⟨pullback.lift _ (stdSimplex.isTerminalObj₀.from _) (hnorm.trans (comp_const _ _).symm),
    ⟨σ, τ, (SSet.yonedaEquiv φ).1, ?_, h₂, h₃, (pullback.lift_fst _ _ _).symm, h₄.symm, ?_, ?_, ?_⟩,
      pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _),
      pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  · rw [← Category.assoc, h₁, hu, algebraTuple_comp]
  · exact (δ_two_yonedaEquiv φ).trans (by rw [hφ, h₁, proj_one])
  · exact (δ_zero_yonedaEquiv φ).trans (by rw [hφ₁, algebraCone_one])
  · exact (δ_one_yonedaEquiv φ).trans (by rw [hφ₀]; rfl)
  · rw [Category.assoc, pullback.lift_fst, Category.assoc, ← ι₁_foldAt, ← h₃,
      ι₀_whiskerLeft_δ_zero]
  · rw [Category.assoc, pullback.lift_fst, ι₁_whiskerLeft_δ_zero, h₄, ← ι₁_whiskerLeft_δ_zero, h₂]
    exact (ι₁_multiplication P A).trans (Category.assoc _ _ _).symm

end ComplementaryLemmas.InducedTuple
