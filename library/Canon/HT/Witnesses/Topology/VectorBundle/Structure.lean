import Canon.Topology.VectorBundle.Structure
import Canon.Topology.VectorBundle.Structure.Sanity
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Circle

open Bundle Set

noncomputable section

namespace HT.Witnesses.Topology.VectorBundle.Structure

section Orthogonal

variable (B : Type*) [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The standard orthogonal structure on the trivial bundle `B × F`: the charts linear on fibres
and isometric to the identity chart `⟨b, v⟩ ↦ (b, v)`. -/
def trivialOrthogonal : OrthogonalStructure F (Trivial B F) where
  atlas := {e | (∀ x ∈ e.baseSet, IsLinearMap ℝ fun v : Trivial B F x => (e ⟨x, v⟩).2) ∧
      ∀ x ∈ e.baseSet, ∀ v w : F, inner ℝ (e ⟨x, v⟩).2 (e ⟨x, w⟩).2 = inner ℝ v w}
  exists_mem b := ⟨Trivial.trivialization B F,
    ⟨fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ _ _ => rfl⟩, mem_univ b⟩
  isLinear _ he := he.1
  inner_eq _ he _ he' x hx hx' v w := (he.2 x hx v w).trans (he'.2 x hx' v w).symm
  maximal _ hlin hc := ⟨hlin, fun x hx v w => hc (Trivial.trivialization B F)
    ⟨fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ _ _ => rfl⟩ x hx (mem_univ x) v w⟩

theorem trivialization_mem_trivialOrthogonal :
    Trivial.trivialization B F ∈ (trivialOrthogonal B F).atlas :=
  ⟨fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ _ _ => rfl⟩

end Orthogonal

section Hermitian

variable (B : Type*) [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- The standard hermitian structure on the trivial bundle `B × F`: the charts `ℂ`-linear on
fibres and unitary with respect to the identity chart. -/
def trivialHermitian : HermitianStructure F (Trivial B F) where
  atlas := {e | (∀ x ∈ e.baseSet, IsLinearMap ℂ fun v : Trivial B F x => (e ⟨x, v⟩).2) ∧
      ∀ x ∈ e.baseSet, ∀ v w : F, inner ℂ (e ⟨x, v⟩).2 (e ⟨x, w⟩).2 = inner ℂ v w}
  exists_mem b := ⟨Trivial.trivialization B F,
    ⟨fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ _ _ => rfl⟩, mem_univ b⟩
  isLinear _ he := he.1
  inner_eq _ he _ he' x hx hx' v w := (he.2 x hx v w).trans (he'.2 x hx' v w).symm
  maximal _ hlin hc := ⟨hlin, fun x hx v w => hc (Trivial.trivialization B F)
    ⟨fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ _ _ => rfl⟩ x hx (mem_univ x) v w⟩

theorem trivialization_mem_trivialHermitian :
    Trivial.trivialization B F ∈ (trivialHermitian B F).atlas :=
  ⟨fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ _ _ => rfl⟩

end Hermitian

/-- The trivial rank-2 real vector bundle `S¹ × ℝ²` over the circle with its standard orthogonal
structure (Davis–Kirk §4.3.4, item 1, for the product bundle with the euclidean metric; an instance
of Exercise 68, the reduction of a real vector bundle to `O(n)`). -/
def orthS1 :
    OrthogonalStructure (EuclideanSpace ℝ (Fin 2))
      (Trivial Circle (EuclideanSpace ℝ (Fin 2))) :=
  trivialOrthogonal Circle (EuclideanSpace ℝ (Fin 2))

/-- The trivial rank-2 complex vector bundle `S¹ × ℂ²` over the circle with its standard hermitian
structure (Davis–Kirk §4.3.4, item 2, for the product bundle with the standard hermitian
metric). -/
def hermS1 :
    HermitianStructure (EuclideanSpace ℂ (Fin 2))
      (Trivial Circle (EuclideanSpace ℂ (Fin 2))) :=
  trivialHermitian Circle (EuclideanSpace ℂ (Fin 2))

attribute [local instance] PrincipalBundle.prodRightAction

/-- The trivial principal `U(1)`-bundle `S¹ × U(1) → S¹` reduces to the trivial subgroup `{1}`,
by `S¹ × {1} → S¹ × U(1)` (Davis–Kirk Definition 4.9). -/
def redS1 :
    (PrincipalBundle.prodTrivialBundle Circle Circle).Reduction
      (⟨(⊥ : Subgroup Circle).subtype, continuous_subtype_val⟩ : (⊥ : Subgroup Circle) →ₜ* Circle)
    where
  Q := PrincipalBundle.prodTrivialBundle (⊥ : Subgroup Circle) Circle
  toFun p := (p.1, (p.2 : Circle))
  continuous_toFun := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  proj_toFun _ := rfl
  toFun_smul _ _ := rfl

/-- The squaring homomorphism `U(1) → U(1)`, `z ↦ z²` (surjective, with kernel `{±1}`). -/
def sqCircle : Circle →ₜ* Circle :=
  ⟨powMonoidHom 2, continuous_pow 2⟩

/-- The trivial principal `U(1)`-bundle `S¹ × U(1) → S¹` reduces along the squaring map
`U(1) → U(1)`, by `r (b, z) = (b, z²)`: `r (b, z w) = (b, z² w²) = r (b, z) · w²`. The homomorphism
is neither injective nor trivial (Davis–Kirk Definition 4.9 in its relaxed form, where `H → G`
need not be injective, as for Lemma 4.7). -/
def redSq : (PrincipalBundle.prodTrivialBundle Circle Circle).Reduction sqCircle where
  Q := PrincipalBundle.prodTrivialBundle Circle Circle
  toFun p := (p.1, p.2 ^ 2)
  continuous_toFun := continuous_fst.prodMk ((continuous_pow 2).comp continuous_snd)
  proj_toFun _ := rfl
  toFun_smul q h := Prod.ext rfl (mul_pow q.2 h 2)

end HT.Witnesses.Topology.VectorBundle.Structure
