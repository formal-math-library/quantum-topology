/-
Words of pushes as pairs of a diffeomorphism and an operator.
-/
import Canon.Bridge.Proofs.QuantumRep.SurfaceGroupAMU

/-!
# Words of pushes

A submonoid of pairs of a group element and an operator that contains the letters and the twists
contains all words in the letters, conjugated by powers of the twists.  The diffeomorphisms that
push a point of a closed surface along one class have one mapping class.

## Main results

* `Canon.QuantumRep.prod_letterOperator_mem`
* `Canon.QuantumRep.followers`
* `Canon.QuantumRep.mk_eq_mk_of_isPointPush`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.QuantumRep

/-- A submonoid that contains a pair of units and their inverses contains its powers. -/
theorem zpow_pair_mem {G T : Type*} [Group G] [Monoid T] {S : Submonoid (G × T)} {a : G} {u : Tˣ}
    (h : (a, (u : T)) ∈ S) (h' : (a⁻¹, ((u⁻¹ : Tˣ) : T)) ∈ S) (n : ℤ) :
    (a ^ n, ((u ^ n : Tˣ) : T)) ∈ S := by
  cases n with
  | ofNat m => simpa using S.pow_mem h m
  | negSucc m => simpa [zpow_negSucc] using S.pow_mem h' (m + 1)

/-- A submonoid of pairs that contains the letters with their operators, and the twists with theirs,
contains the words. -/
theorem prod_letterOperator_mem {G : Type*} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V]
    {S : Submonoid (G × Module.End ℂ V)} {g : ℕ} {u : Fin g → Bool → G} {d : Fin g → G}
    {U : Fin g → Bool → Module.End ℂ V} {D : Fin g → (Module.End ℂ V)ˣ}
    (hU : ∀ i b, (u i b, U i b) ∈ S)
    (hD : ∀ k (n : ℤ), (d k ^ n, ((D k ^ n : (Module.End ℂ V)ˣ) : Module.End ℂ V)) ∈ S)
    (ps : List ((Fin g × Bool) × List (Fin g × ℤ))) :
    ((ps.map (conjugateLetter u d)).prod, (ps.map (StrandShift.letterOperator U D)).prod) ∈ S := by
  induction ps with
  | nil => exact S.one_mem
  | cons p ps ih =>
    have hp : (conjugateLetter u d p, StrandShift.letterOperator U D p) ∈ S := by
      obtain ⟨x, l⟩ := p
      induction l with
      | nil => exact hU x.1 x.2
      | cons k l ih => exact S.mul_mem (S.mul_mem (hD k.1 k.2) ih) (hD k.1 (-k.2))
    simpa using S.mul_mem hp ih

/-- **Operators that follow a group.**  A group acts on an algebra, and the algebra on a vector
space.  The pairs of a group element and an operator that carries the action to its transform, with
a determinant of finite order, are a submonoid. -/
def followers {G B V : Type*} [Group G] [Ring B] [Algebra ℂ B] [AddCommGroup V] [Module ℂ V]
    (ρ : G →* (B ≃ₐ[ℂ] B)) (α : B →ₐ[ℂ] Module.End ℂ V) : Submonoid (G × Module.End ℂ V) where
  carrier := {p | IsOfFinOrder (LinearMap.det p.2) ∧ ∀ x, α (ρ p.1 x) * p.2 = p.2 * α x}
  one_mem' := ⟨by simp, fun x => by simp⟩
  mul_mem' := by
    rintro ⟨f, T⟩ ⟨f', T'⟩ ⟨h, hT⟩ ⟨h', hT'⟩
    refine ⟨by simpa using h.mul h', fun x => ?_⟩
    have hx := hT (ρ f' x)
    dsimp only at hT' hx
    rw [Prod.fst_mul, map_mul, AlgEquiv.mul_apply, Prod.snd_mul, ← mul_assoc, hx, mul_assoc, hT',
      mul_assoc]

/-- Multiples by scalars of finite order follow, too. -/
theorem smul_mem_followers {G B V : Type*} [Group G] [Ring B] [Algebra ℂ B] [AddCommGroup V]
    [Module ℂ V] {ρ : G →* (B ≃ₐ[ℂ] B)} {α : B →ₐ[ℂ] Module.End ℂ V} {f f' : G}
    {T : Module.End ℂ V} (h : (f, T) ∈ followers ρ α) (hf : ρ f = ρ f') {z : ℂ}
    (hz : IsOfFinOrder z) : (f', z • T) ∈ followers ρ α := by
  refine ⟨by simpa using hz.pow.mul h.1, fun x => ?_⟩
  have hx := h.2 x
  dsimp only at hx ⊢
  rw [← hf, mul_smul_comm, smul_mul_assoc, hx]

/-- Two diffeomorphisms that push a point of a closed surface along one class have one mapping
class. -/
theorem mk_eq_mk_of_isPointPush {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {o : ManifoldOrientation 𝓘(ℝ, E) M} {x₀ : M}
    {γ : FundamentalGroup M x₀} {f f' : markedDiffeomorphismGroup o (({x₀} : Finset M) : Set M)}
    {φ φ' : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} (h : IsPointPush x₀ γ φ) (h' : IsPointPush x₀ γ φ')
    (hf : ∀ x, (f : M ≃ₜ M) x = φ x) (hf' : ∀ x, (f' : M ≃ₜ M) x = φ' x) :
    MappingClassGroup.mk o (({x₀} : Finset M) : Set M) f = MappingClassGroup.mk o _ f' := by
  have hiso := PointPush.isSmoothlyIsotopicToId_symm_comp (E := E) x₀ h h'
  have heq : φ.symm ∘ φ' = ((f⁻¹ * f' : markedDiffeomorphismGroup o _) : M ≃ₜ M) := by
    ext x
    exact φ.injective ((φ.apply_symm_apply _).trans ((hf' x).symm.trans
      (((f : M ≃ₜ M).apply_symm_apply _).symm.trans (hf _))))
  rw [heq, ← Finset.coe_singleton, ← MappingClassGroup.mk_eq_one_iff (o := o), map_mul, map_inv,
    inv_mul_eq_one] at hiso
  exact hiso

end Canon.QuantumRep
