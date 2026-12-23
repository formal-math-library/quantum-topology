import Canon.AlgebraicTopology.Spectrum.Equivariant.CofiberSequence
import Canon.AlgebraicTopology.Spectrum.Equivariant.Transfer
import Canon.AlgebraicTopology.Spectrum.LMS.ChangeOfGroup
import Canon.Topology.Category.CompactlyGenerated.Equivariant
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Topology.Algebra.Group.Quotient

open CategoryTheory OnePoint
open scoped Matrix
universe u
local notation "O(" n ")" => Matrix.orthogonalGroup (Fin n) ℝ
local notation:35 A " ∧ₛ[" a ", " b "] " B =>
  Quotient (TopCat.kSmashSetoid (X := TopCat.of A) (Y := TopCat.of B) a b)
noncomputable section
namespace Subgroup
variable {G : Type u} [Group G] [TopologicalSpace G] (H : Subgroup G)
  {A : Type u} [TopologicalSpace A] [MulAction H A] (a₀ : A)
  {B : Type u} [TopologicalSpace B] [MulAction G B] (b₀ : B)
/-- The diagonal action `h · (b ∧ a) = hb ∧ ha` of `H` on `i^*B ∧ A` (basepoints fixed).
See more: Schwede, Global homotopy theory, p. 262, prose (opening of §3.2).
Catalogue: ht-con-shearing-isomorphism. -/
abbrev smashAction (hb : ∀ g : G, g • b₀ = b₀) (ha : ∀ h : H, h • a₀ = a₀) :
    MulAction H (B ∧ₛ[b₀, a₀] A) where
  smul h := Quotient.map (fun p => (h • p.1, h • p.2)) <| by
    rintro p q (rfl | ⟨hp, hq⟩); exact Or.inl rfl
    refine Or.inr ⟨hp.imp ?_ ?_, hq.imp ?_ ?_⟩ <;> intro e <;> rw [e]
    exacts [hb _, ha _, hb _, ha _]
  one_smul := by rintro ⟨p⟩; exact congrArg _ (Prod.ext (one_smul _ _) (one_smul _ _))
  mul_smul h h' := by rintro ⟨p⟩; exact congrArg _ (Prod.ext (mul_smul _ _ _) (mul_smul _ _ _))

/-- The shearing map `B ∧ (G ⋉_H A) → G ⋉_H (i^*B ∧ A)`, `b ∧ [g, a] ↦ [g, g⁻¹b ∧ a]`.
See more: Schwede, Global homotopy theory, p. 262, prose (opening of §3.2).
Catalogue: ht-con-shearing-isomorphism. -/
def shear (hb : ∀ g : G, g • b₀ = b₀) (ha : ∀ h : H, h • a₀ = a₀) :
    (B ∧ₛ[b₀, (Quot.mk _ (1, a₀) : H.BalancedProduct A a₀)] H.BalancedProduct A a₀) →
      letI := smashAction H a₀ b₀ hb ha
      H.BalancedProduct (B ∧ₛ[b₀, a₀] A) (Quotient.mk _ (b₀, a₀)) :=
  letI := smashAction H a₀ b₀ hb ha
  let f : B × H.BalancedProduct A a₀ →
      H.BalancedProduct (B ∧ₛ[b₀, a₀] A) (Quotient.mk _ (b₀, a₀)) := fun p =>
    Quot.lift (fun q : G × A => Quot.mk _ (q.1, Quotient.mk _ (q.1⁻¹ • p.1, q.2))) (by
      rintro _ _ (⟨h₁, h₂⟩ | ⟨g, h, a, rfl, rfl⟩)
      · exact Quot.sound (Or.inl ⟨Quotient.sound (Or.inr ⟨Or.inr h₁, Or.inl rfl⟩),
          Quotient.sound (Or.inr ⟨Or.inr h₂, Or.inl rfl⟩)⟩)
      · refine Quot.sound (Or.inr ⟨g, h, Quotient.mk _ ((g * h)⁻¹ • p.1, a), rfl, ?_⟩)
        exact congrArg (fun x => (g, Quotient.mk _ (x, h • a)))
          (by rw [Subgroup.smul_def, smul_smul, mul_inv_rev, mul_inv_cancel_left])) p.2
  have key : ∀ p : B × H.BalancedProduct A a₀, (p.1 = b₀ ∨ p.2 = Quot.mk _ (1, a₀)) →
      f p = Quot.mk _ (1, Quotient.mk _ (b₀, a₀)) := by
    rintro ⟨b, x⟩ (h | h) <;> dsimp only at h <;> rw [h]
    · induction x using Quot.ind
      exact Quot.sound (Or.inl ⟨Quotient.sound (Or.inr ⟨Or.inl (hb _), Or.inl rfl⟩), rfl⟩)
    · exact Quot.sound (Or.inl ⟨Quotient.sound (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩), rfl⟩)
  Quotient.lift f (by rintro p q (rfl | ⟨hp, hq⟩); exacts [rfl, (key p hp).trans (key q hq).symm])

/-- For `α : K → G` and `J = α⁻¹(H)`, the map `K ⋉_J (α|_J)^*A → α^*(G ⋉_H A)`, `[k, a] ↦ [α k, a]`.
See more: Schwede, Global homotopy theory, §3.2, p. 286, prose.
Catalogue: ht-con-natural-isomorphism-k-j-j-a-g-h-a. -/
def BalancedProduct.comapMap {K : Type*} [Group K] (α : K →* G) :
    letI : MulAction (H.comap α) A := MulAction.compHom A (α.subgroupComap H)
    (H.comap α).BalancedProduct A a₀ → H.BalancedProduct A a₀ :=
  letI : MulAction (H.comap α) A := MulAction.compHom A (α.subgroupComap H)
  Quot.lift (fun p => Quot.mk _ (α p.1, p.2)) (by
    rintro _ _ (⟨h₁, h₂⟩ | ⟨k, j, a, rfl, rfl⟩); exact Quot.sound (Or.inl ⟨h₁, h₂⟩)
    exact Quot.sound (Or.inr ⟨α k, α.subgroupComap H j, a, Prod.ext (map_mul α k j) rfl, rfl⟩))

end Subgroup
/-- `ᾱ : K/J → G/H`, `kJ ↦ α(k)H`, for `α : K → G` and `J = α⁻¹(H)`.
See more: Schwede, Global homotopy theory, §3.2, p. 285, prose.
Catalogue: ht-con-diffeomorphism-k-j-g-h-induced-by-inflation-along-a-continuo. -/
def MonoidHom.quotientComapMap {K G : Type*} [Group K] [Group G] (α : K →* G) (H : Subgroup G) :
    K ⧸ H.comap α → G ⧸ H :=
  Quotient.map' α fun a b hab => by rw [QuotientGroup.leftRel_apply] at hab ⊢; simpa using hab
section Transitivity
variable {L L' M : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L']
  [NormedSpace ℝ L'] [NormedAddCommGroup M] [NormedSpace ℝ M]
  (σ : L →ₗ[ℝ] M) (ι : L' →ₗ[ℝ] M) (h : Function.Bijective (σ.coprod ι))
/-- The transitivity isomorphism `L ⊕ L̄ ≅ L(K, G)`, `(x, y) ↦ σ x + ι y` (`σ = d(proj_K ∘ s)₀`, `ι`
the differential of `H/K ⊆ G/K` at `eK`, given as inputs).
See more: Schwede, Global homotopy theory, (3.2.28), text preceding Proposition 3.2.29.
Catalogue: ht-con-transitivity-isomorphism-for-tangent-representations-s-l-s-l. -/
def LinearEquiv.tangentTransitivity : (L × L') ≃ₗ[ℝ] M :=
  LinearEquiv.ofBijective (σ.coprod ι) h

/-- Its one-point compactification `S^{L ⊕ L̄} ≅ S^{L(K, G)}`.
See more: Schwede, Global homotopy theory, (3.2.28), text preceding Proposition 3.2.29.
Catalogue: ht-con-transitivity-isomorphism-for-tangent-representations-s-l-s-l. -/
def Homeomorph.tangentTransitivity [FiniteDimensional ℝ L] [FiniteDimensional ℝ L'] :
    OnePoint (L × L') ≃ₜ OnePoint M :=
  (LinearEquiv.tangentTransitivity σ ι h).toContinuousLinearEquiv.toHomeomorph.onePointCongr

end Transitivity
namespace OrthogonalGSpectrum
variable {G : Type} [Group G] [TopologicalSpace G]
/-- `K` acts on each level `Y n` of an orthogonal `K`-spectrum through its external action.
See more: Schwede, Global homotopy theory, Construction 3.2.4.
Catalogue: ht-con-induced-spectrum-induction-along-a-closed-subgroup. -/
instance levelMulAction {K : Type} [Group K] [TopologicalSpace K] (Y : OrthogonalGSpectrum.{u} K)
    (n : ℕ) : MulAction K (Y.obj.V.X n) where
  smul k := (Y.obj.ρ k).f n
  one_smul y := by show (Y.obj.ρ 1).f n y = y; rw [map_one]; rfl
  mul_smul k k' y := by show (Y.obj.ρ (k * k')).f n y = _; rw [map_mul]; rfl

/-- The induced `G`-spectrum `G ⋉_H Y`: level `n` is `G ⋉_H Y n`, `g [g', y] = [g g', y]`, `O(n)`
and `σ` acting on `y`.
See more: Schwede, Global homotopy theory, Construction 3.2.4.
Catalogue: ht-con-induced-spectrum-induction-along-a-closed-subgroup. -/
structure Induced (H : Subgroup G) (Y : OrthogonalGSpectrum.{u} H) where
  spectrum : OrthogonalGSpectrum.{u} G
  level : ∀ n, spectrum.obj.V.X n ≃ₜ H.BalancedProduct (Y.obj.V.X n) (Y.obj.V.base n)
  level_smul : ∀ n g x g' y, level n x = Quot.mk _ (g', y) →
    level n ((spectrum.obj.ρ g).f n x) = Quot.mk _ (g * g', y)
  level_act : ∀ n B x g y, level n x = Quot.mk _ (g, y) →
    level n (spectrum.obj.V.act n B x) = Quot.mk _ (g, Y.obj.V.act n B y)
  level_σ : ∀ n m k h x v g y, level n x = Quot.mk _ (g, y) →
    level k (spectrum.obj.V.σ n m k h x v) = Quot.mk _ (g, Y.obj.V.σ n m k h y v)

/-- `A ▷_{K,W} C = A ∧_K sh^W C`: `proj n : A × C(n+w) → A ∧_K C(n+w)` collapses the wedge and
`(a, y) ∼ ((1, k) a, (1 ⊕ ρW k) k y)`; `g` acts on `a`, `B` by `B ⊕ 1`, `σ_{m,n}` by `σ_{m,n+w}`.
See more: Schwede, Global homotopy theory, §3.5, p. 338, prose (Step 1, proof of Theorem 3.5.10).
Catalogue: ht-con-the-spectrum-a-k-w-c-associated-to-a-based-g-k-space-a-and-a. -/
structure TwistedSmash {K : Type} [Group K] [TopologicalSpace K] {w : ℕ} (ρW : K →* O(w))
    (A : Type u) [TopologicalSpace A] [MulAction (G × K) A] (a₀ : A)
    (C : OrthogonalGSpectrum.{u} K) where
  spectrum : OrthogonalGSpectrum.{u} G
  proj : ∀ n, A × C.obj.V.X (n + w) → spectrum.obj.V.X n
  isQuotientMap_proj : ∀ n, Topology.IsQuotientMap (proj n)
  proj_eq_iff : ∀ n p q, proj n p = proj n q ↔ Relation.EqvGen (fun p q =>
    ((p.1 = a₀ ∨ p.2 = C.obj.V.base _) ∧ (q.1 = a₀ ∨ q.2 = C.obj.V.base _)) ∨
      ∃ (k : K) (D : O(n + w)), (D : Matrix (Fin (n + w)) (Fin (n + w)) ℝ) = Matrix.reindex
        finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0
          (ρW k).1) ∧ q = (((1 : G), k) • p.1, C.obj.V.act _ D ((C.obj.ρ k).f _ p.2))) p q
  proj_smul : ∀ n g p, (spectrum.obj.ρ g).f n (proj n p) = proj n ((g, (1 : K)) • p.1, p.2)
  proj_act : ∀ n (B : O(n)) (D : O(n + w)), (D : Matrix (Fin (n + w)) (Fin (n + w)) ℝ) =
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks B.1 0 0 1) → ∀ p,
      spectrum.obj.V.act n B (proj n p) = proj n (p.1, C.obj.V.act _ D p.2)
  proj_structureMap : ∀ m n k (h : m + n = k) v p, OrthogonalSpectrum.blockStructureMap spectrum.obj.V
    m n k h v (proj n p) = proj k (p.1, OrthogonalSpectrum.blockStructureMap C.obj.V m (n + w) (k + w)
      (by omega) v p.2)

/-- The tautological class `e_H = σ_H[eH] ∈ π₀^H(Σ^∞_+ G/H)` of the `H`-fixed coset `eH`.
See more: Schwede, Global homotopy theory, (3.1.45), p. 259.
Catalogue: ht-con-tautological-class-e-h-0-h-g-h. -/
def SuspensionSpectrum.tautologicalClass {H : Subgroup G}
    (S : SuspensionSpectrum.{0} (G := H) (G ⧸ H)) (U : Type) [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] (ρU : H →* (U ≃ₗᵢ[ℝ] U)) : S.spectrum.stableHomotopyGroupZero U ρU :=
  S.stabilizationMap U ρU (ZerothHomotopy.mk ⟨((1 : G) : G ⧸ H), MulAction.mem_fixedPoints.2
    fun h => by change (h : G) • ((1 : G) : G ⧸ H) = _
                rw [MulAction.Quotient.smul_mk, QuotientGroup.eq]; simp⟩)

end OrthogonalGSpectrum
