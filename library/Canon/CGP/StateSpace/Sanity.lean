/-
Tests for the vector spaces of decorated surfaces.
-/
import Canon.CGP.CobordismGluing.Sanity
import Canon.CGP.DecoratedSurface.Sanity
import Canon.CGP.StateSpace
import Canon.CGP.ZInvariant.Sanity
import Canon.Lemmas.CGP.DegreeShiftKernel
import Canon.Lemmas.CGP.DeltaTwo
import Canon.Lemmas.CGP.EmptyGluingRight
import Canon.Lemmas.CGP.EmptyMiddleValue
import Canon.Lemmas.CGP.EmptyValue
import Canon.Lemmas.CGP.GluingDiffeomorphic
import Canon.Lemmas.CGP.GluingExists.Join
import Canon.Lemmas.CGP.IdentityGradedMap
import Canon.Lemmas.CGP.Keychain.DegreePairing
import Canon.Lemmas.CGP.Keychain.Nontrivial
import Canon.Lemmas.CGP.MappingCylinderOperator
import Canon.Lemmas.CGP.RightUnit
import Canon.Lemmas.CGP.SphereFilling
import Canon.Lemmas.CGP.StateMapComp
import Canon.Lemmas.CGP.UnionGluing
import Canon.Lemmas.CGP.UnionMapExists
import Canon.Lemmas.CGP.UnitBall.Witness
import Canon.Lemmas.CGP.ZeroColour
import Canon.Lemmas.Hopf.FDRepBlocks
import Canon.Lemmas.QuantumGroup.UnrolledPairing
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Tests for the vector spaces of decorated surfaces

* The universal construction: the vectors `[M]` span, a combination is zero exactly when every
  pairing vanishes on it, every pairing with a decorated cobordism to the empty surface is a
  linear form, and these forms separate the vectors.
* What is killed: diffeomorphic decorated cobordisms have one vector; a surface with a marked
  point coloured by the zero module, which has no morphism from the unit to its colours, has zero
  space, at every level; outside the levels of the source the space is zero; where the pairing is
  single valued, as the source proves it is, a shift of the weight by `n` multiplies the vector
  by `δ ^ n`.
* What is not killed: in `V(∅)` the pairing with `∅` takes the values `δ ^ n` on the empty
  cobordisms and `δ ^ n η` on the 3-sphere with the unknot coloured by `V_0`; the space of the
  sphere without marked points is not zero, as a pairing takes the value `δ ^ n η` on the ball
  with this unknot, and so does a pairing on the unit ball of `Ŝ_0`, whose points it sees, so
  the space of `Ŝ_0` is not zero and its identity cylinder does not induce zero; on `Ŝ_k`
  beside its mirror, `k ≠ 0`, degree cylinders of different classes induce different maps.
* The source's definition: each pairing is `Z` on one gluing, whatever `Z` is, and where `Z` has
  one value on each closed cobordism the pairing is unique and the kernel is the source's.
* The space of the empty surface: where `Z` has one value on each closed cobordism, a closed
  cobordism is `Z` times the empty one and `V(∅)` is a line.
* The class map: linear on the combinations of decorated cobordisms and onto.
* Induced maps: every decorated cobordism has exactly one and they compose as the decorated
  cobordisms do, the weights corrected by the Maslov index: on the torus with three lines the
  composite of two maps is `δ` times the third, where the pairing is single valued; disjoint
  union descends to a bilinear map of the spaces, injective on the tensor product where `Z` has
  one value on each closed cobordism; a mapping cylinder which carries the Lagrangian subspace
  reads the boundary through its diffeomorphism, the maps of degree cylinders compose as the
  classes add; the identity of `Ŝ_k`, `k ≠ 0`, beside that of the mirror sphere induces a map
  which is not zero; an identity cylinder induces the identity and nothing else, a degree
  cylinder the shift of the class, an identity cylinder of weight `n` the scalar `δ ^ n` where
  the pairing is single valued, and composites are well defined.  The empty cobordism of weight
  `0` induces the identity of `V(∅)`, the one of weight `n` the shift of the weight, they
  compose as the cobordisms do, and neither zero, nor minus the identity, nor the identity for
  weight `1` at `δ ≠ 1` is induced by them.
-/

namespace CGP

open scoped Manifold ContDiff TensorProduct
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory

variable {r : ℕ} [NeZero r]

namespace StateSpace

/-! ### The universal construction -/

/-- The class in `V(S)` of a formal combination of decorated cobordisms is linear in the
combination, and the class of the single term `1 · M` is the vector `[M]`. -/
theorem exists_linear_class (S : DecoratedSurface r) :
    ∃ q : (Filling S →₀ ℂ) →ₗ[ℂ] StateSpace r S, Function.Surjective q ∧
      LinearMap.ker q = stateKernel S ∧
      ∀ a : Filling S, q (Finsupp.single a 1) = @of r _ S a.1.1 a.1.2 a.2 :=
  ⟨(stateKernel S).mkQ, Submodule.mkQ_surjective _, Submodule.ker_mkQ _, fun _ => rfl⟩

/-- `W ↦ [W]` is the quotient map on the whole span: it is linear and onto, its kernel is the
kernel of the pairings, and it sends the generator of `M` to the vector `[M]`. -/
theorem mk_surjective_and_ker (S : DecoratedSurface r) :
    Function.Surjective (mk : (Filling S →₀ ℂ) → StateSpace r S) ∧
      LinearMap.ker (mk (S := S)) = stateKernel S ∧
      ∀ (E : DecoratedSurface r) [hE : IsEmpty E.surface.carrier] (M : DecoratedCobordism E S),
        mk (Finsupp.single (⟨⟨E, hE⟩, M⟩ : Filling S) 1) = of M :=
  have h : (mk : (Filling S →₀ ℂ) →ₗ[ℂ] StateSpace r S) = (stateKernel S).mkQ :=
    Finsupp.lhom_ext' fun a => LinearMap.ext_ring
      ((Finsupp.linearCombination_single ℂ (1 : ℂ) a).trans (one_smul ℂ _))
  ⟨h ▸ Submodule.mkQ_surjective _, h ▸ Submodule.ker_mkQ _, fun _ _ _ => h ▸ rfl⟩

/-- The class of a combination `∑ a_k M_k` is `∑ a_k [M_k]`. -/
theorem mk_eq_sum {S : DecoratedSurface r} (W : Filling S →₀ ℂ) :
    mk W = W.sum fun M a => a • @of r _ S M.1.1 M.1.2 M.2 :=
  Finsupp.linearCombination_apply ℂ W

/-- The vectors `[M]` of the decorated cobordisms `M` from surfaces without points to `S` span
the vector space `V(S)`. -/
theorem span_of (S : DecoratedSurface r) :
    Submodule.span ℂ {v : StateSpace r S | ∃ (E : DecoratedSurface r)
      (hE : IsEmpty E.surface.carrier) (M : DecoratedCobordism E S), v = @of r _ S E hE M} =
      ⊤ := by
  obtain ⟨q, hq, -, hmk⟩ := exists_linear_class S
  refine eq_top_iff.2 ?_
  rintro v -
  obtain ⟨x, rfl⟩ := hq v
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | single a c =>
    have h : q (Finsupp.single a c) = c • @of r _ S a.1.1 a.1.2 a.2 := by
      rw [← hmk a, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a.1.1, a.1.2, a.2, rfl⟩)

/-- A formal combination lies in the kernel exactly when every pairing vanishes on it. -/
theorem mem_stateKernel_iff {S : DecoratedSurface r} (x : Filling S →₀ ℂ) :
    x ∈ stateKernel S ↔
      ∀ (E' : DecoratedSurface r) (_ : IsEmpty E'.surface.carrier)
        (N : DecoratedCobordism S E') (z : Filling S → ℂ),
        IsPairing N z → Finsupp.linearCombination ℂ z x = 0 := by
  simp only [stateKernel, Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall]

/-- Diffeomorphic decorated cobordisms have the same pairing values with every `N`. -/
theorem pairingValues_congr {S E' : DecoratedSurface r} (N : DecoratedCobordism S E')
    (M : Filling S) {M' : DecoratedCobordism M.1.1 S} (h : M.2.IsDiffeomorphic M') :
    pairingValues N ⟨M.1, M'⟩ = pairingValues N M := by
  ext v
  constructor
  · rintro ⟨M'', X, h', hX, hv⟩
    exact ⟨M'', X, h.trans h', hX, hv⟩
  · rintro ⟨M'', X, h', hX, hv⟩
    exact ⟨M'', X, h.symm.trans h', hX, hv⟩

/-- Pairings exist, and one of them takes any prescribed value of the pairing at any one
decorated cobordism: the choice of a value is made on diffeomorphism classes. -/
theorem exists_isPairing_eq {S E' : DecoratedSurface r} (N : DecoratedCobordism S E')
    (M₀ : Filling S) {v : ℂ} (hv : v ∈ pairingValues N M₀) :
    ∃ z, IsPairing N z ∧ z M₀ = v := by
  classical
  have hg : ∀ s : Set ℂ, ∃ c, c ∈ s ∨ s = ∅ ∧ c = 0 := fun s => by
    rcases s.eq_empty_or_nonempty with hs | ⟨c, hc⟩
    exacts [⟨0, Or.inr ⟨hs, rfl⟩⟩, ⟨c, Or.inl hc⟩]
  choose g hg using hg
  refine ⟨fun M => if pairingValues N M = pairingValues N M₀ then v else g (pairingValues N M),
    fun M => ⟨?_, fun M' h => by simp only [pairingValues_congr N M h]⟩, if_pos rfl⟩
  dsimp only
  split_ifs with h
  · exact Or.inl (h ▸ hv)
  · exact hg _

/-- Every decorated cobordism to a surface without points has a pairing. -/
theorem exists_isPairing {S E' : DecoratedSurface r} (N : DecoratedCobordism S E') :
    ∃ z, IsPairing N z := by
  have hg : ∀ s : Set ℂ, ∃ c, c ∈ s ∨ s = ∅ ∧ c = 0 := fun s => by
    rcases s.eq_empty_or_nonempty with hs | ⟨c, hc⟩
    exacts [⟨0, Or.inr ⟨hs, rfl⟩⟩, ⟨c, Or.inl hc⟩]
  choose g hg using hg
  exact ⟨fun M => g (pairingValues N M),
    fun M => ⟨hg _, fun M' h => by simp only [pairingValues_congr N M h]⟩⟩

/-- The pairing with a decorated cobordism `N` from `S` to the empty surface is a linear form on
`V(S)` with the value `z M` on the vector `[M]`. -/
theorem exists_pairing {S E' : DecoratedSurface r} (hE' : IsEmpty E'.surface.carrier)
    (N : DecoratedCobordism S E') (z : Filling S → ℂ) (hz : IsPairing N z) :
    ∃ φ : StateSpace r S →ₗ[ℂ] ℂ, ∀ (E : DecoratedSurface r) (hE : IsEmpty E.surface.carrier)
      (M : DecoratedCobordism E S), φ (@of r _ S E hE M) = z ⟨⟨E, hE⟩, M⟩ := by
  have hle : stateKernel S ≤ LinearMap.ker (Finsupp.linearCombination ℂ z) := fun x hx =>
    (mem_stateKernel_iff x).1 hx E' hE' N z hz
  refine ⟨(stateKernel S).liftQ (Finsupp.linearCombination ℂ z) hle, fun E hE M => ?_⟩
  exact (Submodule.liftQ_apply _ _ _).trans
    ((Finsupp.linearCombination_single ℂ (1 : ℂ) (⟨⟨E, hE⟩, M⟩ : Filling S)).trans
      (one_smul ℂ _))

/-- The pairings separate the vectors of `V(S)`. -/
theorem exists_pairing_ne_zero {S : DecoratedSurface r} {v : StateSpace r S} (hv : v ≠ 0) :
    ∃ (E' : DecoratedSurface r) (_ : IsEmpty E'.surface.carrier)
      (N : DecoratedCobordism S E') (z : Filling S → ℂ) (φ : StateSpace r S →ₗ[ℂ] ℂ),
      IsPairing N z ∧
      (∀ (E : DecoratedSurface r) (hE : IsEmpty E.surface.carrier)
        (M : DecoratedCobordism E S), φ (@of r _ S E hE M) = z ⟨⟨E, hE⟩, M⟩) ∧ φ v ≠ 0 := by
  obtain ⟨q, hq, hker, hmk⟩ := exists_linear_class S
  obtain ⟨x, rfl⟩ := hq v
  have hx : x ∉ stateKernel S := fun h => hv (by rw [← hker] at h; exact h)
  rw [mem_stateKernel_iff] at hx
  push Not at hx
  obtain ⟨E', hE', N, z, hz, hne⟩ := hx
  obtain ⟨φ, hφ⟩ := exists_pairing hE' N z hz
  refine ⟨E', hE', N, z, φ, hz, hφ, ?_⟩
  have hφq : φ.comp q = Finsupp.linearCombination ℂ z := by
    refine Finsupp.lhom_ext' fun a => LinearMap.ext_ring ?_
    change φ (q (Finsupp.single a 1)) = Finsupp.linearCombination ℂ z (Finsupp.single a 1)
    rw [hmk a, Finsupp.linearCombination_single, one_smul]
    exact hφ a.1.1 a.1.2 a.2
  rw [show φ (q x) = Finsupp.linearCombination ℂ z x by rw [← hφq]; rfl]
  exact hne

/-- Two decorated cobordisms to `S` have the same vector exactly when no pairing tells them
apart. -/
theorem of_eq_of_iff {S E₁ E₂ : DecoratedSurface r} (h₁ : IsEmpty E₁.surface.carrier)
    (h₂ : IsEmpty E₂.surface.carrier) (M₁ : DecoratedCobordism E₁ S)
    (M₂ : DecoratedCobordism E₂ S) :
    @of r _ S E₁ h₁ M₁ = @of r _ S E₂ h₂ M₂ ↔
      ∀ (E' : DecoratedSurface r) (_ : IsEmpty E'.surface.carrier)
        (N : DecoratedCobordism S E') (z : Filling S → ℂ),
        IsPairing N z → z ⟨⟨E₁, h₁⟩, M₁⟩ = z ⟨⟨E₂, h₂⟩, M₂⟩ := by
  constructor
  · intro h E' hE' N z hz
    obtain ⟨φ, hφ⟩ := exists_pairing hE' N z hz
    rw [← hφ E₁ h₁ M₁, ← hφ E₂ h₂ M₂, h]
  · intro h
    by_contra hne
    obtain ⟨E', hE', N, z, φ, hz, hφ, hv⟩ := exists_pairing_ne_zero (sub_ne_zero.2 hne)
    exact hv (by rw [map_sub, hφ, hφ, h E' hE' N z hz, sub_self])

/-- A vector is zero exactly when every pairing vanishes on it; in particular when the only
possible value of every pairing is zero. -/
theorem of_eq_zero_of_pairingValues {S E : DecoratedSurface r} [hE : IsEmpty E.surface.carrier]
    (M : DecoratedCobordism E S)
    (h : ∀ (E' : DecoratedSurface r) (_ : IsEmpty E'.surface.carrier)
      (N : DecoratedCobordism S E'), pairingValues N ⟨⟨E, hE⟩, M⟩ ⊆ {0}) :
    of M = 0 := by
  by_contra hne
  obtain ⟨E', hE', N, z, φ, hz, hφ, hv⟩ := exists_pairing_ne_zero hne
  rw [hφ] at hv
  rcases (hz ⟨⟨E, hE⟩, M⟩).1 with h1 | ⟨-, h1⟩
  exacts [hv (h E' hE' N h1), hv h1]

/-- Where the pairing has exactly one value, the only pairing with `N` is `M ↦ Z(N ∘ M)`, so a
combination `∑ a_k M_k` is zero in `V(S)` exactly when `∑ a_k Z(N ∘ M_k) = 0` for every `N`. -/
theorem mem_stateKernel_iff_of_eq_singleton {S : DecoratedSurface r}
    (Z : ∀ E' : DecoratedSurface r, DecoratedCobordism S E' → Filling S → ℂ)
    (hZ : ∀ (E' : DecoratedSurface r) (N : DecoratedCobordism S E') (M : Filling S),
      pairingValues N M = {Z E' N M})
    (x : Filling S →₀ ℂ) :
    x ∈ stateKernel S ↔ ∀ (E' : DecoratedSurface r) (_ : IsEmpty E'.surface.carrier)
      (N : DecoratedCobordism S E'), (x.sum fun M a => a * Z E' N M) = 0 := by
  have hsum : ∀ (E' : DecoratedSurface r) (N : DecoratedCobordism S E'),
      (x.sum fun M a => a * Z E' N M) = Finsupp.linearCombination ℂ (Z E' N) x := fun E' N => by
    rw [Finsupp.linearCombination_apply]
    rfl
  have huniq : ∀ (E' : DecoratedSurface r) (N : DecoratedCobordism S E') (z : Filling S → ℂ),
      IsPairing N z → z = Z E' N := fun E' N z hz => funext fun M => by
    have h := (hz M).1
    rw [hZ E' N M] at h
    rcases h with h | ⟨h, -⟩
    · exact h
    · exact absurd h (Set.singleton_ne_empty _)
  rw [mem_stateKernel_iff]
  refine ⟨fun h E' hE' N => (hsum E' N).trans ?_, fun h E' hE' N z hz => ?_⟩
  · obtain ⟨z, hz⟩ := exists_isPairing N
    rw [← huniq E' N z hz]
    exact h E' hE' N z hz
  · rw [huniq E' N z hz, ← hsum E' N]
    exact h E' hE' N

/-- The pairing of `N` with `M` is `Z(N ∘ M)`, with no assumption on `Z`: gluings exist, and the
values of the pairing are the values of `Z` on any one of them. -/
theorem pairingValues_eq_isValue {S E' : DecoratedSurface r} (N : DecoratedCobordism S E')
    (M : Filling S) :
    (∃ X, M.2.IsGluing N X) ∧
      ∀ X : DecoratedCobordism M.1.1 E', M.2.IsGluing N X →
        pairingValues N M = {v | X.IsValue v} :=
  ⟨M.2.exists_isGluing N, fun _ hX => pairingValues_eq N M hX⟩

/-- An invariant `Z` with one value on each closed decorated cobordism gives single valued
pairings. -/
theorem pairingValues_subsingleton
    (hZ : ∀ (E E' : DecoratedSurface r) (_ : IsEmpty E.surface.carrier)
      (_ : IsEmpty E'.surface.carrier) (X : DecoratedCobordism E E'),
      {v | X.IsValue v}.Subsingleton)
    {S E' : DecoratedSurface r} (hE' : IsEmpty E'.surface.carrier) (N : DecoratedCobordism S E')
    (M : Filling S) : (pairingValues N M).Subsingleton := by
  obtain ⟨X, hX⟩ := M.2.exists_isGluing N
  rw [pairingValues_eq N M hX]
  exact hZ _ _ M.1.2 hE' X

/-- The choice of a value is no choice where `Z` is well defined: each `N` has one pairing. -/
theorem existsUnique_isPairing
    (hZ : ∀ (E E' : DecoratedSurface r) (_ : IsEmpty E.surface.carrier)
      (_ : IsEmpty E'.surface.carrier) (X : DecoratedCobordism E E'),
      {v | X.IsValue v}.Subsingleton)
    {S E' : DecoratedSurface r} (hE' : IsEmpty E'.surface.carrier)
    (N : DecoratedCobordism S E') : ∃! z, IsPairing N z := by
  obtain ⟨z, hz⟩ := exists_isPairing N
  refine ⟨z, hz, fun z' hz' => funext fun M => ?_⟩
  rcases (hz M).1 with h | ⟨h, h0⟩ <;> rcases (hz' M).1 with h' | ⟨h', h0'⟩
  · exact pairingValues_subsingleton hZ hE' N M h' h
  · exact absurd h (h' ▸ Set.notMem_empty _)
  · exact absurd h' (h ▸ Set.notMem_empty _)
  · rw [h0, h0']

/-- The source's definition given back, from the well-definedness of `Z` that it takes as known:
if the invariant has the one value `Z X` on every closed decorated cobordism `X`, the class of
`∑ a_k M_k` is zero exactly when `∑ a_k Z(N ∘ M_k) = 0` for every `N` to the empty surface. -/
theorem mk_eq_zero_iff_of_isValue_eq_singleton {S : DecoratedSurface r}
    (Z : ∀ E E' : DecoratedSurface r, DecoratedCobordism E E' → ℂ)
    (hZ : ∀ (E E' : DecoratedSurface r) (_ : IsEmpty E.surface.carrier)
      (_ : IsEmpty E'.surface.carrier) (X : DecoratedCobordism E E'),
      {v | X.IsValue v} = {Z E E' X})
    (W : Filling S →₀ ℂ) :
    mk W = 0 ↔ ∀ (E' : DecoratedSurface r) (_ : IsEmpty E'.surface.carrier)
      (N : DecoratedCobordism S E') (G : ∀ M : Filling S, DecoratedCobordism M.1.1 E'),
      (∀ M : Filling S, M.2.IsGluing N (G M)) →
        (W.sum fun M a => a * Z M.1.1 E' (G M)) = 0 := by
  rw [← LinearMap.mem_ker, (mk_surjective_and_ker S).2.1, mem_stateKernel_iff]
  refine forall₂_congr fun E' hE' => forall_congr' fun N => ?_
  have hval : ∀ (M : Filling S) X, M.2.IsGluing N X → pairingValues N M = {Z M.1.1 E' X} :=
    fun M X hX => (pairingValues_eq N M hX).trans (hZ _ _ M.1.2 hE' X)
  have hz : ∀ z, IsPairing N z → ∀ (M : Filling S) X, M.2.IsGluing N X → z M = Z M.1.1 E' X :=
    fun z hz M X hX => by
      rcases (hz M).1 with h | ⟨h, -⟩
      · rwa [hval M X hX] at h
      · exact absurd ((hval M X hX).symm.trans h) (Set.singleton_ne_empty _)
  constructor
  · intro h G hG
    obtain ⟨z, hzN⟩ := exists_isPairing N
    rw [← h z hzN, Finsupp.linearCombination_apply]
    exact Finsupp.sum_congr fun M _ => by rw [hz z hzN M _ (hG M), smul_eq_mul]
  · intro h z hzN
    choose G hG using fun M : Filling S => M.2.exists_isGluing N
    rw [← h G hG, Finsupp.linearCombination_apply]
    exact Finsupp.sum_congr fun M _ => by rw [hz z hzN M _ (hG M), smul_eq_mul]

/-! ### What is killed -/

/-- The source's cobordisms are taken up to diffeomorphism: diffeomorphic decorated cobordisms
have the same vector. -/
theorem of_eq_of_isDiffeomorphic {S E : DecoratedSurface r} [hE : IsEmpty E.surface.carrier]
    {M M' : DecoratedCobordism E S} (h : M.IsDiffeomorphic M') : of M = of M' :=
  (of_eq_of_iff hE hE M M').2 fun _ _ _ _ hz => ((hz ⟨⟨E, hE⟩, M⟩).2 M' h).symm

/-- Where `Z` has no value the space is zero. -/
theorem subsingleton_of_not_isValue
    (h : ∀ (E E' : DecoratedSurface r) (X : DecoratedCobordism E E') (v : ℂ), ¬ X.IsValue v)
    (S : DecoratedSurface r) : Subsingleton (StateSpace r S) := by
  refine Submodule.subsingleton_iff ℂ |>.1 (subsingleton_of_bot_eq_top ?_)
  rw [← span_of S, eq_comm, Submodule.span_eq_bot]
  rintro _ ⟨E, hE, M, rfl⟩
  refine @of_eq_zero_of_pairingValues r _ S E hE M fun E' _ N v hv => ?_
  obtain ⟨M', X, -, -, hv⟩ := hv
  exact (h _ _ X v hv).elim

/-- Outside the source's range: at a level divisible by `4` every space `V(S)` is zero. -/
theorem subsingleton_of_four_dvd (h4 : 4 ∣ r) (S : DecoratedSurface r) :
    Subsingleton (StateSpace r S) :=
  subsingleton_of_not_isValue
    (fun _ _ X v => DecoratedCobordism.not_isValue_of_four_dvd h4 X v) S

/-- Outside the source's range: at the level `1` every space `V(S)` is zero. -/
theorem subsingleton_of_lt_two (hr : r < 2) (S : DecoratedSurface r) :
    Subsingleton (StateSpace r S) :=
  subsingleton_of_not_isValue
    (fun _ _ X v => DecoratedCobordism.not_isValue_of_lt_two hr X v) S

/-- A case of `V(S²_U) = Hom(𝟙, F(U)) = 0`, for a surface of any genus and any level: if a
marked point of `S` is coloured by the zero module, every value of `Z` on a gluing along `S` is
zero, and so is `V(S)`. -/
theorem subsingleton_of_isZero_colour {S : DecoratedSurface r} {p : MarkedPoint r S.surface}
    (hp : p ∈ S.marks) (h0 : Limits.IsZero p.colour) : Subsingleton (StateSpace r S) := by
  refine Submodule.subsingleton_iff ℂ |>.1 (subsingleton_of_bot_eq_top ?_)
  rw [← span_of S, eq_comm, Submodule.span_eq_bot]
  rintro _ ⟨E, hE, M, rfl⟩
  refine @of_eq_zero_of_pairingValues r _ S E hE M fun E' _ N v hv => ?_
  obtain ⟨M', X, -, hX, hv⟩ := hv
  obtain ⟨z, hz, hc⟩ := hX.exists_colour hp
  exact hv.eq_zero_of_colour ⟨z, hz, hc ▸ h0⟩

/-- A shift of the weight of `M` multiplies the values of its pairing by a power of `δ`. -/
theorem pairingValues_reweight {S E' : DecoratedSurface r} (N : DecoratedCobordism S E')
    (M : Filling S) (n : ℤ) (hδ : lambda r * deltaPlus r ≠ 0) {v : ℂ}
    (hv : v ∈ pairingValues N M) :
    (lambda r * deltaPlus r) ^ n * v ∈
      pairingValues N ⟨M.1, { M.2 with weight := M.2.weight + n }⟩ := by
  obtain ⟨M', X, hM, hX, hv⟩ := hv
  refine ⟨_, _, hM.reweight n, (DecoratedCobordism.isGluing_reweight_iff M' N _ n).2 ?_,
    hv.reweight n hδ⟩
  simpa using hX

/-- The framing anomaly.  For `r ≥ 2` not divisible by `4`, if the pairing is single valued, as
the source's theorem says, the vector of `M` with its weight raised by `n` is `δ ^ n [M]`. -/
theorem of_reweight (h4 : ¬ 4 ∣ r) {S E : DecoratedSurface r}
    [hE : IsEmpty E.surface.carrier] (M : DecoratedCobordism E S) (n : ℤ)
    (hZ : ∀ (E E' : DecoratedSurface r) (_ : IsEmpty E.surface.carrier)
      (_ : IsEmpty E'.surface.carrier) (X : DecoratedCobordism E E'),
      {v | X.IsValue v}.Subsingleton) :
    of { M with weight := M.weight + n } = (lambda r * deltaPlus r) ^ n • of M := by
  have hδ := lambda_mul_deltaPlus_ne_zero h4
  by_contra hne
  obtain ⟨E', hE', N, z, φ, hz, hφ, hv⟩ := exists_pairing_ne_zero (sub_ne_zero.2 hne)
  rw [map_sub, map_smul, hφ, hφ, smul_eq_mul, sub_ne_zero] at hv
  rcases (hz ⟨⟨E, hE⟩, M⟩).1 with h1 | ⟨h0, h1⟩
  · have h2 := pairingValues_reweight N ⟨⟨E, hE⟩, M⟩ n hδ h1
    rcases (hz ⟨⟨E, hE⟩, { M with weight := M.weight + n }⟩).1 with h3 | ⟨h3, -⟩
    · exact hv (pairingValues_subsingleton hZ hE' N _ h3 h2)
    · exact Set.notMem_empty _ (h3 ▸ h2)
  · rcases (hz ⟨⟨E, hE⟩, { M with weight := M.weight + n }⟩).1 with h3 | ⟨-, h3⟩
    · have h4' := pairingValues_reweight N ⟨⟨E, hE⟩, { M with weight := M.weight + n }⟩ (-n) hδ h3
      simp only [add_neg_cancel_right] at h4'
      exact Set.notMem_empty _ (h0 ▸ h4')
    · exact hv (by rw [h1, h3, mul_zero])

/-! ### What is not killed -/

/-- The pairing of the empty decorated cobordisms, `⟨∅, ∅⟩ = Z(∅) = 1` at the weights `0`. -/
theorem assignment_empty (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) (n n' : ℤ)
    (z : Filling (DecoratedSurface.empty r) → ℂ)
    (hz : IsPairing (DecoratedCobordism.empty (r := r) n') z) :
    z ⟨⟨DecoratedSurface.empty r, inferInstance⟩, DecoratedCobordism.empty n⟩ =
      (lambda r * deltaPlus r) ^ (n + n') := by
  rcases (hz ⟨⟨DecoratedSurface.empty r, inferInstance⟩, DecoratedCobordism.empty n⟩).1
    with ⟨M', X, ⟨ψ, -, -, -, hw⟩, hX, hv⟩ | ⟨h0, -⟩
  · have e1 : IsEmpty M'.toBordismB.carrier :=
      ⟨fun x => (DecoratedCobordism.isEmpty_carrier_empty (r := r) n).false (ψ.symm x)⟩
    have h := (@DecoratedCobordism.IsGluing.isValue_iff_of_isEmpty r _ _ _ _ hr h4 _ _ _ hX e1
      inferInstance inferInstance _).1 hv
    rw [← hw] at h
    simpa using h
  · refine (Set.notMem_empty _ (h0 ▸ ?_ : (lambda r * deltaPlus r) ^ (n + n') ∈ (∅ : Set ℂ))).elim
    exact ⟨_, _, DecoratedCobordism.IsDiffeomorphic.refl _,
      DecoratedCobordism.isGluing_empty n n',
      (DecoratedCobordism.isValue_empty_iff hr h4 _ _).2 rfl⟩

/-- A real example: in `V(∅)` the vector of the empty decorated cobordism is not zero. -/
theorem of_empty_ne_zero (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) (n : ℤ) :
    of (DecoratedCobordism.empty (r := r) n) ≠ 0 := by
  obtain ⟨z, hz⟩ := exists_isPairing (DecoratedCobordism.empty (r := r) 0)
  obtain ⟨φ, hφ⟩ := exists_pairing inferInstance (DecoratedCobordism.empty (r := r) 0) z hz
  intro h0
  have h1 := hφ (DecoratedSurface.empty r) inferInstance (DecoratedCobordism.empty n)
  rw [h0, map_zero, assignment_empty hr h4 n 0 z hz] at h1
  exact zpow_ne_zero _ (lambda_mul_deltaPlus_ne_zero h4) h1.symm

/-- In `V(S)`, for a decorated surface `S` without points, the vector of the decorated cobordism
without points is not zero, for `r ≥ 2` not divisible by `4`. -/
theorem of_ofIsEmpty_ne_zero (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) (E S : DecoratedSurface r)
    [hE : IsEmpty E.surface.carrier] [hS : IsEmpty S.surface.carrier] (n : ℤ) :
    of (DecoratedCobordism.ofIsEmpty E S n) ≠ 0 := by
  have hv : (lambda r * deltaPlus r) ^ (n + 0) ∈ pairingValues
      (DecoratedCobordism.ofIsEmpty S E 0) ⟨⟨E, hE⟩, DecoratedCobordism.ofIsEmpty E S n⟩ :=
    ⟨_, _, DecoratedCobordism.IsDiffeomorphic.refl _,
      DecoratedCobordism.isGluing_ofIsEmpty E S E n 0,
      (DecoratedCobordism.isValue_ofIsEmpty_iff hr h4 E E _ _).2 rfl⟩
  obtain ⟨z, hz, hz₀⟩ := exists_isPairing_eq _ _ hv
  obtain ⟨φ, hφ⟩ := exists_pairing hE (DecoratedCobordism.ofIsEmpty S E 0) z hz
  intro h0
  have h1 := hφ E hE (DecoratedCobordism.ofIsEmpty E S n)
  rw [h0, map_zero, hz₀] at h1
  exact zpow_ne_zero _ (lambda_mul_deltaPlus_ne_zero h4) h1.symm

/-- The space `V(∅)` is not zero, for `r ≥ 2` not divisible by `4`. -/
theorem nontrivial_empty (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) :
    Nontrivial (StateSpace r (DecoratedSurface.empty r)) :=
  ⟨⟨_, 0, of_empty_ne_zero hr h4 0⟩⟩

/-- The pairing of a closed decorated cobordism `M` with `∅`: if `v` is a value of `Z` on `M`,
a linear form on `V(∅)` is `v` on `[M]` and `δ ^ n` on the empty cobordisms of weight `n`. -/
theorem exists_pairing_of_isValue (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r)
    (M : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)) {v : ℂ}
    (hv : M.IsValue v) :
    ∃ φ : StateSpace r (DecoratedSurface.empty r) →ₗ[ℂ] ℂ, φ (of M) = v ∧
      ∀ n : ℤ, φ (of (DecoratedCobordism.empty (r := r) n)) =
        (lambda r * deltaPlus r) ^ n := by
  have hmem : v ∈ pairingValues (DecoratedCobordism.empty (r := r) 0)
      ⟨⟨DecoratedSurface.empty r, inferInstance⟩, M⟩ := by
    refine ⟨M, _, DecoratedCobordism.IsDiffeomorphic.refl M,
      DecoratedCobordism.isGluing_ofIsEmpty_right M 0, ?_⟩
    have h0 : ({ M with weight := M.weight + 0 } : DecoratedCobordism _ _) = M := by simp
    rw [h0]
    exact hv
  obtain ⟨z, hz, hz₀⟩ := exists_isPairing_eq _ _ hmem
  obtain ⟨φ, hφ⟩ := exists_pairing inferInstance (DecoratedCobordism.empty (r := r) 0) z hz
  refine ⟨φ, (hφ _ inferInstance M).trans hz₀, fun n => ?_⟩
  rw [hφ _ inferInstance (DecoratedCobordism.empty n), assignment_empty hr h4 n 0 z hz, add_zero]

/-- The pairing with `∅` gives `δ ^ n` on the empty decorated cobordism of weight `n`. -/
theorem exists_pairing_empty (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) :
    ∃ φ : StateSpace r (DecoratedSurface.empty r) →ₗ[ℂ] ℂ, ∀ n : ℤ,
      φ (of (DecoratedCobordism.empty (r := r) n)) = (lambda r * deltaPlus r) ^ n := by
  obtain ⟨φ, -, hφ⟩ := exists_pairing_of_isValue hr h4 (DecoratedCobordism.empty 0)
    ((DecoratedCobordism.isValue_empty_iff hr h4 0 _).2 rfl)
  exact ⟨φ, hφ⟩

/-- The class map on combinations: a linear form on `V(∅)` takes `∑ a_n δ ^ n` on the class of
`∑ a_n ∅_n`, for the empty decorated cobordisms `∅_n` of weights `n`. -/
theorem exists_pairing_mk_sum_empty (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) :
    ∃ φ : StateSpace r (DecoratedSurface.empty r) →ₗ[ℂ] ℂ, ∀ a : ℤ →₀ ℂ,
      φ (mk (a.mapDomain fun n =>
          (⟨⟨DecoratedSurface.empty r, inferInstance⟩, DecoratedCobordism.empty n⟩ :
            Filling (DecoratedSurface.empty r)))) =
        a.sum fun n c => c * (lambda r * deltaPlus r) ^ n := by
  obtain ⟨φ, hφ⟩ := exists_pairing_empty (r := r) hr h4
  let e : ℤ → Filling (DecoratedSurface.empty r) := fun n =>
    ⟨⟨DecoratedSurface.empty r, inferInstance⟩, DecoratedCobordism.empty n⟩
  have h : φ ∘ₗ mk ∘ₗ Finsupp.lmapDomain ℂ ℂ e =
      Finsupp.linearCombination ℂ fun n => (lambda r * deltaPlus r) ^ n := by
    refine Finsupp.lhom_ext' fun n => LinearMap.ext_ring ?_
    have he : Finsupp.mapDomain e (Finsupp.single n (1 : ℂ)) = Finsupp.single (e n) 1 :=
      Finsupp.mapDomain_single
    refine ((congrArg (φ ∘ mk) he).trans
      ((congrArg φ ((mk_surjective_and_ker _).2.2 _ _)).trans (hφ n))).trans ?_
    exact ((Finsupp.linearCombination_single ℂ _ _).trans (one_smul ℂ _)).symm
  exact ⟨φ, fun a => (LinearMap.congr_fun h a).trans (Finsupp.linearCombination_apply ℂ a)⟩

/-- The weight is seen by `V(∅)`: the vectors of weights `0` and `1` differ when `δ ≠ 1`. -/
theorem of_empty_zero_ne_of_empty_one (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r)
    (hδ : lambda r * deltaPlus r ≠ 1) :
    of (DecoratedCobordism.empty (r := r) 0) ≠ of (DecoratedCobordism.empty (r := r) 1) := by
  obtain ⟨φ, hφ⟩ := exists_pairing_empty (r := r) hr h4
  intro h
  have h1 := congrArg φ h
  rw [hφ 0, hφ 1, zpow_zero, zpow_one] at h1
  exact hδ h1.symm

/-- At the level `2`, where `δ = i`, the empty cobordisms of weights `0` and `1` differ. -/
theorem of_empty_zero_ne_of_empty_one_two :
    of (DecoratedCobordism.empty (r := 2) 0) ≠ of (DecoratedCobordism.empty (r := 2) 1) := by
  refine of_empty_zero_ne_of_empty_one le_rfl (by decide) ?_
  rw [lambda_mul_deltaPlus_two_eq_I]
  exact fun h => by simpa using congrArg Complex.re h

/-- A real example with points, for odd `r ≥ 3`: the 3-sphere with the unknot coloured by `V_0`
and weight `n` has a non-zero vector in `V(∅)`, on which a pairing with `∅` is `δ ^ n η`. -/
theorem exists_of_sphere_unknot (hr2 : 2 ≤ r) (hr : Odd r) (n : ℤ) :
    ∃ (Λ : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty)
      (hdeg : ∀ ρ, WeightModuleB.hasDegree r 0 (Λ.colouring.ribbon ρ))
      (hproj : ∃ ρ, Projective (Λ.colouring.ribbon ρ))
      (φ : StateSpace r (DecoratedSurface.empty r) →ₗ[ℂ] ℂ),
      φ (of (DecoratedCobordism.sphere Λ hdeg hproj n)) =
          (lambda r * deltaPlus r) ^ n * eta r ∧
        φ (of (DecoratedCobordism.empty (r := r) n)) = (lambda r * deltaPlus r) ^ n ∧
        of (DecoratedCobordism.sphere Λ hdeg hproj n) ≠ 0 := by
  have h4 : ¬ 4 ∣ r := fun h => by
    obtain ⟨k, hk⟩ := hr
    omega
  obtain ⟨Λ, hdeg, hproj, -, hv⟩ := DecoratedCobordism.isValue_sphere_unknot_zero hr2 hr n
  obtain ⟨φ, hM, hφ⟩ := exists_pairing_of_isValue hr2 h4 _ hv
  refine ⟨Λ, hdeg, hproj, φ, hM, hφ n, fun h0 => ?_⟩
  rw [h0, map_zero] at hM
  refine mul_ne_zero (zpow_ne_zero n (lambda_mul_deltaPlus_ne_zero h4)) ?_ hM.symm
  exact div_ne_zero one_ne_zero
    (mul_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne r)) (sqrt_level_ne_zero (NeZero.ne r)))

/-- For odd `r ≥ 3`, two balls glue along the sphere without marked points to a closed decorated
cobordism with the value `δ ^ n η`. -/
theorem exists_gluing_sphereEmpty (hr2 : 2 ≤ r) (hr : Odd r) (n : ℤ) :
    ∃ (W : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.Sanity.sphereEmpty r))
      (N : DecoratedCobordism (DecoratedSurface.Sanity.sphereEmpty r) (DecoratedSurface.empty r))
      (X : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)),
      W.IsGluing N X ∧ W.weight = n ∧ X.IsValue ((lambda r * deltaPlus r) ^ n * eta r) := by
  have h4 : ¬ 4 ∣ r := fun h => by
    obtain ⟨k, hk⟩ := hr
    omega
  obtain ⟨Λ, hΛ, hproj, hcomp, -⟩ := isTripleValue_unknot_zero (r := r) hr2 hr
  have hdeg : ∀ ρ, WeightModuleB.hasDegree r 0 (Λ.colouring.ribbon ρ) := fun ρ => by
    obtain ⟨μ, hμ⟩ := (halfSpaceSphereDrawing Λ).exists_isMeridian ρ
    have h := hcomp _ _ ((halfSpaceSphereDrawing Λ).isEdge ρ) μ hμ
    rwa [map_zero] at h
  have hx := isRenormalizedValue_of_figure_eq_closure_typical hr2 (α := 0)
    (Or.inr ⟨0, by simp⟩) (T := RibbonDiagramB.id _) (a := 1) hΛ (by rw [one_smul]; rfl)
  have h1 : modifiedDim r 0 = 1 := by
    have h : modifiedDim r 0 = (-1) ^ (r - 1) := ModifiedDim.zero r
    obtain ⟨k, hk⟩ := hr
    rw [h, hk, Nat.add_sub_cancel, pow_mul]
    norm_num
  obtain ⟨W, N, X, hWN, hw, hv⟩ := DecoratedCobordism.exists_isGluing_sphere_isValue h4
    (S := DecoratedSurface.Sanity.sphereEmpty r) rfl rfl rfl Λ hdeg hproj n hx
  rw [h1, mul_one, mul_one] at hv
  exact ⟨W, N, X, hWN, hw, hv⟩

/-- A real example over a surface with points, for odd `r ≥ 3`: the sphere without marked
points is filled by a ball with the unknot coloured by `V_0` and the weight `n`, and a linear
form of `V(S²)`, the pairing with the ball without ribbons, is `δ ^ n η` on its vector. -/
theorem exists_of_sphereEmpty (hr2 : 2 ≤ r) (hr : Odd r) (n : ℤ) :
    ∃ (W : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.Sanity.sphereEmpty r))
      (φ : StateSpace r (DecoratedSurface.Sanity.sphereEmpty r) →ₗ[ℂ] ℂ),
      W.weight = n ∧ φ (of W) = (lambda r * deltaPlus r) ^ n * eta r ∧ of W ≠ 0 := by
  have h4 : ¬ 4 ∣ r := fun h => by
    obtain ⟨k, hk⟩ := hr
    omega
  obtain ⟨W, N, X, hWN, hw, hv⟩ := exists_gluing_sphereEmpty hr2 hr n
  obtain ⟨z, hz, hz₀⟩ := exists_isPairing_eq (S := DecoratedSurface.Sanity.sphereEmpty r) N
    ⟨⟨DecoratedSurface.empty r, inferInstance⟩, W⟩
    ⟨W, X, DecoratedCobordism.IsDiffeomorphic.refl W, hWN, hv⟩
  obtain ⟨φ, hφ⟩ := exists_pairing inferInstance N z hz
  have hval := (hφ _ inferInstance W).trans hz₀
  refine ⟨W, φ, hw, hval, fun h0 => ?_⟩
  rw [h0, map_zero] at hval
  refine mul_ne_zero (zpow_ne_zero n (lambda_mul_deltaPlus_ne_zero h4)) ?_ hval.symm
  exact div_ne_zero one_ne_zero
    (mul_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne r)) (sqrt_level_ne_zero (NeZero.ne r)))

/-- The space of the sphere without marked points, a surface with points, is not zero for odd
`r ≥ 3`. -/
theorem nontrivial_sphereEmpty (hr2 : 2 ≤ r) (hr : Odd r) :
    Nontrivial (StateSpace r (DecoratedSurface.Sanity.sphereEmpty r)) := by
  obtain ⟨W, -, -, -, hW⟩ := exists_of_sphereEmpty hr2 hr 0
  exact ⟨⟨of W, 0, hW⟩⟩

/-- For odd `r ≥ 3` not only the surfaces without points have a space that is not zero: some
surface with points has one.  The pairing reads `Z` on the closed gluings `N ∘ M`, as `Z` has no
value on a cobordism that ends in points. -/
theorem exists_nonempty_nontrivial (hr2 : 2 ≤ r) (hr : Odd r) :
    ∃ S : DecoratedSurface r, Nonempty S.surface.carrier ∧ Nontrivial (StateSpace r S) :=
  ⟨DecoratedSurface.Sanity.sphereEmpty r, (DecoratedSurface.Sanity.sphereEmpty_ne_empty r).2,
    nontrivial_sphereEmpty hr2 hr⟩

/-- At every level a closed cobordism may be killed without being empty: the 3-sphere with an
unknot coloured by the zero module has the vector zero in `V(∅)`. -/
theorem exists_of_sphere_zeroColour (n : ℤ) :
    ∃ (Λ : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty)
      (hdeg : ∀ ρ, WeightModuleB.hasDegree r 0 (Λ.colouring.ribbon ρ))
      (hproj : ∃ ρ, Projective (Λ.colouring.ribbon ρ)),
      of (DecoratedCobordism.sphere Λ hdeg hproj n) = 0 := by
  have hZ : QuantumGroup.UnrolledSl2.isWeightModule r
      (Hopf.FDRep.zeroRep ℂ (QuantumGroup.UnrolledSl2 ℂ (rootQ r))) := by
    have : Subsingleton (Hopf.FDRep.zeroRep ℂ (QuantumGroup.UnrolledSl2 ℂ (rootQ r))).V :=
      inferInstanceAs (Subsingleton PUnit)
    refine ⟨Subsingleton.elim _ _, fun μ v _ => Subsingleton.elim (α := PUnit) _ _,
      LinearMap.ext fun x => Subsingleton.elim (α := PUnit) _ _,
      LinearMap.ext fun x => Subsingleton.elim (α := PUnit) _ _⟩
  let V : WeightModuleB r := ⟨_, hZ⟩
  have hd : WeightModuleB.hasDegree r 0 V := fun μ h => by
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    have : Subsingleton V.obj.V := inferInstanceAs (Subsingleton PUnit)
    exact absurd (Subsingleton.elim v 0) hv.2
  have h0 : Limits.IsZero V := by
    rw [Limits.IsZero.iff_id_eq_zero]
    exact ObjectProperty.hom_ext _ (Hopf.FDRep.isZero_zeroRep.eq_of_src (Y := V.obj) _ _)
  obtain ⟨Λ, hΛ⟩ := (RibbonDiagramB.isDrawn_id (FreeMonoidalCategory.of (V, true))).closure
  have hcol : ∀ ρ, Λ.colouring.ribbon ρ = V :=
    Λ.colouring_ribbon_eq_of_figure_eq_paint (hΛ.trans (RibbonDiagramB.paint_figure_closure _ _
      (RibbonDiagramB.paint_figure_id V V true)))
  obtain ⟨ρ₀⟩ := RibbonDiagramB.nonempty_ribbons_of_figure_eq_closure _ Λ hΛ
  have hproj : ∃ ρ, Projective (Λ.colouring.ribbon ρ) :=
    ⟨ρ₀, (hcol ρ₀).symm ▸ ⟨fun f _ _ => ⟨0, (h0.eq_of_src _ _)⟩⟩⟩
  refine ⟨Λ, fun ρ => (hcol ρ).symm ▸ hd, hproj, ?_⟩
  set M := DecoratedCobordism.sphere Λ (fun ρ => (hcol ρ).symm ▸ hd) hproj n
  -- a point of colour zero
  obtain ⟨z, hz⟩ : (Λ.figure.1).Nonempty := by
    rw [hΛ]
    exact RibbonDiagramB.figure_closure_fst_nonempty _
  have hzc : Limits.IsZero z.2.2.2 := by
    obtain ⟨ρ, s, hs, a, -, b, -, c, rfl⟩ := hz
    exact (hcol ρ).symm ▸ h0
  have hsupp : z.1 ∈ Λ.support := by
    obtain ⟨ρ, s, hs, a, -, b, -, c, rfl⟩ := hz
    exact Or.inl (Set.mem_iUnion.2 ⟨ρ, s, hs, rfl⟩)
  have hMz : ∃ w ∈ M.graph.figure.1, Limits.IsZero w.2.2.2 := by
    have hfig : M.graph.figure = ManifoldFigure.ofChart (halfSpaceSphereDrawing Λ).chart
        (halfSpaceSphereDrawing Λ).diagram.figure :=
      CobordismGraph.figure_ofDrawing _ _ ⟨z.1, (halfSpaceSphereDrawing Λ).support_subset_nhd hsupp⟩
    have hz' : _ ∈ (ManifoldFigure.ofChart (X := M.toBordismB.carrier)
        (halfSpaceSphereDrawing Λ).chart (halfSpaceSphereDrawing Λ).diagram.figure).1 :=
      ⟨z, hz, rfl⟩
    exact ⟨_, (congrArg Prod.fst hfig).superset hz', hzc⟩
  refine of_eq_zero_of_pairingValues M fun E' _ N v hv => ?_
  obtain ⟨X, hX⟩ := M.exists_isGluing N
  replace hv := (pairingValues_eq N
    (⟨⟨DecoratedSurface.empty r, inferInstance⟩, M⟩ : Filling _) hX).subset hv
  refine DecoratedCobordism.IsValue.eq_zero_of_colour hv ?_
  obtain ⟨j₁, j₂, -, -, hfig, -⟩ := hX
  obtain ⟨w, hw, hwc⟩ := hMz
  have hmem : (⟨j₁ w.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₁ w.1 w.2.1,
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₁ w.1 w.2.2.1, w.2.2.2⟩ :
      Σ x : X.toBordismB.carrier,
        TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r) ∈
      (ManifoldFigure.map j₁ M.graph.figure).1 := ⟨w, hw, rfl⟩
  exact ⟨_, (hfig.symm.subset (Or.inl hmem)).1, hwc⟩

/-- The space of the decorated sphere `Ŝ_0`, with its three marked points, is not zero for odd
`r ≥ 3`: a pairing takes the value `η d(0)`, that of the 3-sphere with an unknot coloured by
`V_0`, on the vector of the unit ball. -/
theorem exists_pairing_sphere_zero (hr : Odd r) (hr2 : 2 ≤ r) :
    ∃ (B : UnitBall.Model) (φ : StateSpace r (sphere r 0) →ₗ[ℂ] ℂ),
      φ (of (B.cobordism r 0)) = eta r * modifiedDim r 0 ∧ of (B.cobordism r 0) ≠ 0 := by
  obtain ⟨B, hB⟩ := UnitBall.exists_isGluing_coCobordism hr
  obtain ⟨z, hz, hz₀⟩ := exists_isPairing_eq (B.coCobordism r hr 0)
    ⟨⟨DecoratedSurface.empty r, inferInstance⟩, B.cobordism r 0⟩
    ⟨_, _, DecoratedCobordism.IsDiffeomorphic.refl _, hB,
      UnitBall.isValue_circleCobordism hr hr2⟩
  obtain ⟨φ, hφ⟩ := exists_pairing inferInstance (B.coCobordism r hr 0) z hz
  have hval := (hφ _ inferInstance (B.cobordism r 0)).trans hz₀
  refine ⟨B, φ, hval, fun h => ?_⟩
  rw [h, map_zero] at hval
  exact mul_ne_zero (UnitBall.eta_ne_zero_of_two_le hr2)
    (ModifiedDim.ne_zero (by omega) (Or.inr ⟨0, by simp⟩)) hval.symm

/-- So the source's sphere `Ŝ_0`, with three marked points and its class, has a space which is
not zero, for odd `r ≥ 3`. -/
theorem nontrivial_hatSphere_zero (hr2 : 2 ≤ r) (hr : Odd r) :
    Nontrivial (StateSpace r (sphere r 0)) := by
  obtain ⟨B, -, -, hB⟩ := exists_pairing_sphere_zero hr hr2
  exact nontrivial_of_ne (of (B.cobordism r 0)) 0 hB

/-! ### The space of the empty surface -/

/-- In `V(∅)` a closed decorated cobordism is `Z` times the empty one. -/
theorem of_closed_eq_smul (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r)
    (Z : ∀ E E' : DecoratedSurface r, DecoratedCobordism E E' → ℂ)
    (hZ : ∀ (E E' : DecoratedSurface r) (_ : IsEmpty E.surface.carrier)
      (_ : IsEmpty E'.surface.carrier) (X : DecoratedCobordism E E'),
      {v | X.IsValue v} = {Z E E' X})
    {E : DecoratedSurface r} [hE : IsEmpty E.surface.carrier]
    (M : DecoratedCobordism E (DecoratedSurface.empty r)) :
    of M = Z E (DecoratedSurface.empty r) M • of (DecoratedCobordism.empty (r := r) 0) := by
  by_contra hne
  obtain ⟨F, hF, N, z, φ, hz, hφ, hv⟩ := exists_pairing_ne_zero (sub_ne_zero.2 hne)
  refine hv ?_
  have hval : ∀ {P G : DecoratedSurface r} (hP : IsEmpty P.surface.carrier)
      (hG : IsEmpty G.surface.carrier) (A : DecoratedCobordism P G), A.IsValue (Z P G A) :=
    fun {P G} hP hG A => (hZ P G hP hG A).symm.subset rfl
  have key : ∀ {P : DecoratedSurface r} (hP : IsEmpty P.surface.carrier)
      (A : DecoratedCobordism P (DecoratedSurface.empty r)),
      z ⟨⟨P, hP⟩, A⟩ = Z _ _ A * Z _ _ N := fun {P} hP A => by
    obtain ⟨C, hC⟩ := A.exists_isGluing N
    have hset : pairingValues N ⟨⟨P, hP⟩, A⟩ = {Z P F C} :=
      (pairingValues_eq (M := (⟨⟨P, hP⟩, A⟩ : Filling _)) N hC).trans (hZ P F hP hF C)
    have hmul : Z _ _ A * Z _ _ N = Z P F C :=
      (hZ P F hP hF C).subset (hC.isValue_mul (hval hP inferInstance A) (hval inferInstance hF N))
    rcases (hz ⟨⟨P, hP⟩, A⟩).1 with h | ⟨h, -⟩
    · rw [hset] at h
      exact h.trans hmul.symm
    · exact absurd (hset.symm.trans h) (Set.singleton_ne_empty _)
  have h0 : Z _ _ (DecoratedCobordism.empty (r := r) 0) = 1 := by
    have h := (DecoratedCobordism.isValue_empty_iff hr h4 0 _).1
      (hval inferInstance inferInstance (DecoratedCobordism.empty (r := r) 0))
    simpa using h
  rw [map_sub, map_smul, hφ, hφ, key hE M, key inferInstance (DecoratedCobordism.empty 0), h0,
    smul_eq_mul, one_mul, sub_self]

/-- `V(∅)` is one-dimensional, as for a functor with `V(∅) = ℂ`. -/
theorem finrank_empty (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r)
    (Z : ∀ E E' : DecoratedSurface r, DecoratedCobordism E E' → ℂ)
    (hZ : ∀ (E E' : DecoratedSurface r) (_ : IsEmpty E.surface.carrier)
      (_ : IsEmpty E'.surface.carrier) (X : DecoratedCobordism E E'),
      {v | X.IsValue v} = {Z E E' X}) :
    Module.finrank ℂ (StateSpace r (DecoratedSurface.empty r)) = 1 := by
  refine finrank_eq_one (of (DecoratedCobordism.empty (r := r) 0)) (of_empty_ne_zero hr h4 0)
    fun v => ?_
  have hv : v ∈ Submodule.span ℂ {of (DecoratedCobordism.empty (r := r) 0)} := by
    refine Submodule.span_le.2 ?_ (show v ∈ Submodule.span ℂ _ by rw [span_of]; trivial)
    rintro _ ⟨E, hE, M, rfl⟩
    rw [of_closed_eq_smul hr h4 Z hZ M]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  exact Submodule.mem_span_singleton.1 hv

end StateSpace

/-! ### Induced maps -/

/-- A decorated cobordism induces at most one linear map: if every decorated cobordism from the
empty surface to `S` has a gluing with `M`, two linear maps induced by `M` are equal. -/
theorem IsStateMap.unique {S S' : DecoratedSurface r} {M : DecoratedCobordism S S'}
    {f g : StateSpace r S →ₗ[ℂ] StateSpace r S'}
    (hM : ∀ (E : DecoratedSurface r) (_ : IsEmpty E.surface.carrier)
      (W : DecoratedCobordism E S), ∃ X, W.IsGluing M X)
    (hf : IsStateMap M f) (hg : IsStateMap M g) : f = g := by
  refine LinearMap.ext_on (StateSpace.span_of S) ?_
  rintro _ ⟨E, hE, W, rfl⟩
  obtain ⟨X, hX⟩ := hM E hE W
  rw [@hf E hE W X hX, @hg E hE W X hX]

/-- Every decorated cobordism from a surface without points to `S` glues with `M`, so `M` induces
at most one linear map. -/
theorem IsStateMap.eq_of_isStateMap {S S' : DecoratedSurface r} {M : DecoratedCobordism S S'}
    {f g : StateSpace r S →ₗ[ℂ] StateSpace r S'} (hf : IsStateMap M f) (hg : IsStateMap M g) :
    f = g :=
  IsStateMap.unique (fun _ _ W => W.exists_isGluing M) hf hg

/-- The source's `[M ∘ W]` is well defined: two gluings of one decorated cobordism `W` with `M`,
along any surface, have the same vector. -/
theorem StateSpace.of_eq_of_of_isGluing {S S' E : DecoratedSurface r}
    [hE : IsEmpty E.surface.carrier] {M : DecoratedCobordism S S'} {W : DecoratedCobordism E S}
    {X X' : DecoratedCobordism E S'} (hX : W.IsGluing M X) (hX' : W.IsGluing M X') :
    StateSpace.of X = StateSpace.of X' :=
  StateSpace.of_eq_of_isDiffeomorphic (hX.isDiffeomorphic hX')

/-- The empty decorated cobordism of weight `n` induces the map `[W] ↦ [W, weight raised by
n]` of `V(∅)`: this map is well defined on the quotient. -/
theorem exists_isStateMap_empty (n : ℤ) :
    ∃ f : StateSpace r (DecoratedSurface.empty r) →ₗ[ℂ] StateSpace r (DecoratedSurface.empty r),
      IsStateMap (DecoratedCobordism.empty (r := r) n) f := by
  set S := DecoratedSurface.empty r with hS
  let σ : Filling S → Filling S := fun M => ⟨M.1, { M.2 with weight := M.2.weight + n }⟩
  have hle : stateKernel S ≤ (stateKernel S).comap (Finsupp.lmapDomain ℂ ℂ σ) := by
    intro x hx
    rw [Submodule.mem_comap, StateSpace.mem_stateKernel_iff]
    intro E' hE' N z hz
    rw [Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain]
    refine (StateSpace.mem_stateKernel_iff x).1 hx E' hE'
      { N with weight := N.weight + n } (z ∘ σ) fun M => ⟨?_, fun M' h => ?_⟩
    · have hval : pairingValues { N with weight := N.weight + n } M = pairingValues N (σ M) := by
        ext v
        constructor
        · rintro ⟨M', X, h, hX, hv⟩
          exact ⟨_, X, h.reweight n,
            (DecoratedCobordism.isGluing_reweight_left_iff M' N X n).2 hX, hv⟩
        · rintro ⟨M', X, h, hX, hv⟩
          refine ⟨{ M' with weight := M'.weight + -n }, X, ?_,
            (DecoratedCobordism.isGluing_reweight_left_iff _ N X n).1 ?_, hv⟩
          · simpa [σ] using h.reweight (-n)
          · simpa using hX
      rw [hval]
      exact (hz (σ M)).1
    · exact (hz (σ M)).2 _ (h.reweight n)
  refine ⟨Submodule.mapQ _ _ (Finsupp.lmapDomain ℂ ℂ σ) hle, fun E hE W X hX => ?_⟩
  have h := @StateSpace.of_eq_of_isDiffeomorphic r _ S E hE _ _
    hX.isDiffeomorphic_of_isEmpty_right
  refine Eq.trans ?_ h
  refine (Submodule.mapQ_apply _ _ _ _).trans (congrArg Submodule.Quotient.mk ?_)
  exact Finsupp.mapDomain_single

/-- A real example of an induced map: the empty decorated cobordism of weight `0`, the identity
of `∅` in the category of decorated cobordisms, induces the identity of `V(∅)`. -/
theorem isStateMap_empty_id :
    IsStateMap (DecoratedCobordism.empty (r := r) 0)
      (LinearMap.id : StateSpace r (DecoratedSurface.empty r) →ₗ[ℂ] _) := by
  intro E hE W X hX
  refine StateSpace.of_eq_of_isDiffeomorphic ?_
  simpa using hX.isDiffeomorphic_of_isEmpty_right

/-- A linear map induced by the empty decorated cobordism of weight `n'` sends the vector of the
empty decorated cobordism of weight `n` to that of weight `n + n'`. -/
theorem IsStateMap.apply_of_empty {n' : ℤ}
    {f : StateSpace r (DecoratedSurface.empty r) →ₗ[ℂ] StateSpace r (DecoratedSurface.empty r)}
    (hf : IsStateMap (DecoratedCobordism.empty (r := r) n') f) (n : ℤ) :
    f (StateSpace.of (DecoratedCobordism.empty n)) =
      StateSpace.of (DecoratedCobordism.empty (n + n')) :=
  hf (DecoratedSurface.empty r) (DecoratedCobordism.empty n) (DecoratedCobordism.empty (n + n'))
    (DecoratedCobordism.isGluing_empty n n')

/-- Composition: the map of a composite of empty cobordisms is the composite of their maps. -/
theorem IsStateMap.comp_empty {n n' : ℤ}
    {f g h : StateSpace r (DecoratedSurface.empty r) →ₗ[ℂ] StateSpace r (DecoratedSurface.empty r)}
    (hf : IsStateMap (DecoratedCobordism.empty (r := r) n) f)
    (hg : IsStateMap (DecoratedCobordism.empty (r := r) n') g)
    (hh : IsStateMap (DecoratedCobordism.empty (r := r) (n + n')) h) : g ∘ₗ f = h := by
  refine LinearMap.ext_on (StateSpace.span_of _) ?_
  rintro _ ⟨E, hE, W, rfl⟩
  have h1 := DecoratedCobordism.isGluing_ofIsEmpty_right W n
  have h2 := DecoratedCobordism.isGluing_ofIsEmpty_right { W with weight := W.weight + n } n'
  have h3 := DecoratedCobordism.isGluing_ofIsEmpty_right W (n + n')
  rw [LinearMap.comp_apply, @hf E hE W _ h1, @hg E hE _ _ h2, @hh E hE W _ h3]
  simp [add_assoc]

/-- Something that fails: the zero map is not the map induced by `∅`. -/
theorem not_isStateMap_empty_zero (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) :
    ¬ IsStateMap (DecoratedCobordism.empty (r := r) 0)
      (0 : StateSpace r (DecoratedSurface.empty r) →ₗ[ℂ] StateSpace r (DecoratedSurface.empty r)) :=
  fun h => StateSpace.of_empty_ne_zero hr h4 (0 + 0)
    (h (DecoratedSurface.empty r) (DecoratedCobordism.empty 0) (DecoratedCobordism.empty (0 + 0))
      (DecoratedCobordism.isGluing_empty 0 0)).symm

/-- Something that fails: minus the identity is not the map induced by `∅`. -/
theorem not_isStateMap_empty_neg_id (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) :
    ¬ IsStateMap (DecoratedCobordism.empty (r := r) 0)
      (-LinearMap.id : StateSpace r (DecoratedSurface.empty r) →ₗ[ℂ] _) := by
  intro h
  have h1 := h.apply_of_empty 0
  rw [add_zero, LinearMap.neg_apply, LinearMap.id_apply, neg_eq_iff_add_eq_zero,
    ← two_smul ℂ] at h1
  exact StateSpace.of_empty_ne_zero hr h4 0 ((smul_eq_zero.1 h1).resolve_left two_ne_zero)

/-- Something that fails: at the level `2` the identity is not the map induced by the empty
cobordism of weight `1`, whose signature defect is seen by `V(∅)`. -/
theorem not_isStateMap_empty_one_id :
    ¬ IsStateMap (DecoratedCobordism.empty (r := 2) 1)
      (LinearMap.id : StateSpace 2 (DecoratedSurface.empty 2) →ₗ[ℂ] _) := by
  intro h
  have h1 := h.apply_of_empty 0
  rw [zero_add, LinearMap.id_apply] at h1
  exact StateSpace.of_empty_zero_ne_of_empty_one_two h1

/-- A real example on every surface, with any marked points: an identity cylinder of `S`, the
identity of `S` in the category of decorated cobordisms, with the vertical ribbons over the
marked points, induces the identity of `V(S)` and no other map. -/
theorem exists_identityCylinder_isStateMap (S : DecoratedSurface r) :
    ∃ I : DecoratedCobordism S S,
      I.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) ∧
        IsStateMap I (LinearMap.id : StateSpace r S →ₗ[ℂ] StateSpace r S) ∧
        ∀ f : StateSpace r S →ₗ[ℂ] StateSpace r S, IsStateMap I f → f = LinearMap.id := by
  obtain ⟨I, hI, hglue⟩ := DecoratedCobordism.exists_isMappingCylinder_refl_isGluing_right S
  have hid : IsStateMap I (LinearMap.id : StateSpace r S →ₗ[ℂ] StateSpace r S) :=
    fun E _ W X hX => StateSpace.of_eq_of_isDiffeomorphic ((hglue E W).isDiffeomorphic hX)
  exact ⟨I, hI, hid, fun f hf => IsStateMap.unique (fun E _ W => ⟨W, hglue E W⟩) hf hid⟩

/-- Something that fails over a surface with points: for odd `r ≥ 3` the zero map is not induced
by an identity cylinder of the sphere without marked points. -/
theorem exists_identityCylinder_not_isStateMap_zero (hr2 : 2 ≤ r) (hr : Odd r) :
    ∃ I : DecoratedCobordism (DecoratedSurface.Sanity.sphereEmpty r)
        (DecoratedSurface.Sanity.sphereEmpty r),
      I.IsMappingCylinder (Diffeomorph.refl (𝓡 2)
        (DecoratedSurface.Sanity.sphereEmpty r).surface.carrier ∞) ∧ ¬ IsStateMap I 0 := by
  obtain ⟨I, hI, -, huniq⟩ :=
    exists_identityCylinder_isStateMap (DecoratedSurface.Sanity.sphereEmpty r)
  obtain ⟨W, -, -, -, hW⟩ := StateSpace.exists_of_sphereEmpty hr2 hr 0
  exact ⟨I, hI, fun h => hW (LinearMap.congr_fun (huniq 0 h) (StateSpace.of W)).symm⟩

/-- The same over marked points: the zero map is not induced by an identity cylinder of `Ŝ_0`. -/
theorem exists_identityCylinder_hatSphere_not_isStateMap_zero (hr2 : 2 ≤ r) (hr : Odd r) :
    ∃ I : DecoratedCobordism (sphere r 0) (sphere r 0),
      I.IsMappingCylinder (Diffeomorph.refl (𝓡 2) (sphere r 0).surface.carrier ∞) ∧
        ¬ IsStateMap I 0 := by
  obtain ⟨I, hI, -, huniq⟩ := exists_identityCylinder_isStateMap (sphere r 0)
  have := StateSpace.nontrivial_hatSphere_zero hr2 hr
  obtain ⟨v, hv⟩ := exists_ne (0 : StateSpace r (sphere r 0))
  exact ⟨I, hI, fun h => hv (LinearMap.congr_fun (huniq 0 h) v).symm⟩

/-- A second real example on every surface: a degree cylinder of `φ ∈ H⁰(S; ℂ / 2ℤ)` induces
the map of `V(S)` which shifts the class of every decorated cobordism by `φ`, and no other
map. -/
theorem exists_degreeCylinder_isStateMap (S : DecoratedSurface r)
    (φ : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    ∃ (C : DecoratedCobordism S S) (f : StateSpace r S →ₗ[ℂ] StateSpace r S),
      C.IsDegreeCylinder φ ∧ IsStateMap C f ∧
        (∀ (E : DecoratedSurface r) [IsEmpty E.surface.carrier] (W : DecoratedCobordism E S),
          f (StateSpace.of W) = StateSpace.of (W.degreeShift φ)) ∧
        ∀ g : StateSpace r S →ₗ[ℂ] StateSpace r S, IsStateMap C g → g = f := by
  obtain ⟨C, hC, hglue⟩ := DecoratedCobordism.exists_isDegreeCylinder_isGluing S φ
  let f : StateSpace r S →ₗ[ℂ] StateSpace r S :=
    Submodule.mapQ _ _ _ (stateKernel_le_comap_degreeShift S φ)
  have hf : ∀ (E : DecoratedSurface r) [IsEmpty E.surface.carrier] (W : DecoratedCobordism E S),
      f (StateSpace.of W) = StateSpace.of (W.degreeShift φ) := fun E _ W =>
    (Submodule.mapQ_apply _ _ _ _).trans (congrArg Submodule.Quotient.mk Finsupp.mapDomain_single)
  have hmap : IsStateMap C f := fun E _ W X hX =>
    (hf E W).trans (StateSpace.of_eq_of_isDiffeomorphic ((hglue E W).isDiffeomorphic hX))
  exact ⟨C, f, hC, hmap, hf,
    fun g hg => IsStateMap.unique (fun E _ W => ⟨_, hglue E W⟩) hg hmap⟩

/-- Raising the weight of an identity cylinder by `n` raises by `n` the weight of the vectors:
for single valued pairings, as the source proves, the induced map is `δ ^ n` times the
identity. -/
theorem exists_reweightedCylinder_isStateMap (h4 : ¬ 4 ∣ r) (S : DecoratedSurface r) (n : ℤ)
    (hZ : ∀ (E E' : DecoratedSurface r) (_ : IsEmpty E.surface.carrier)
      (_ : IsEmpty E'.surface.carrier) (X : DecoratedCobordism E E'),
      {v | X.IsValue v}.Subsingleton) :
    ∃ I : DecoratedCobordism S S,
      I.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) ∧
        IsStateMap { I with weight := I.weight + n }
          ((lambda r * deltaPlus r) ^ n • (LinearMap.id : StateSpace r S →ₗ[ℂ] _)) := by
  obtain ⟨I, hI, hglue⟩ := DecoratedCobordism.exists_isMappingCylinder_refl_isGluing_right S
  refine ⟨I, hI, fun E _ W X hX => ?_⟩
  rw [LinearMap.smul_apply, LinearMap.id_apply, ← StateSpace.of_reweight h4 W n hZ]
  refine StateSpace.of_eq_of_isDiffeomorphic (DecoratedCobordism.IsGluing.isDiffeomorphic ?_ hX)
  refine (DecoratedCobordism.isGluing_reweight_left_iff W I _ n).1
    ((DecoratedCobordism.isGluing_reweight_iff W I _ n).2 ?_)
  simpa using hglue E W

/-- `V(M)` is given on all classes: it sends the class of a combination of decorated cobordisms to
the class of the combination of their composites with `M`. -/
theorem IsStateMap.apply_mk {S S' : DecoratedSurface r} {M : DecoratedCobordism S S'}
    {f : StateSpace r S →ₗ[ℂ] StateSpace r S'} (hf : IsStateMap M f) (X : Filling S → Filling S')
    (hX : ∀ W, ∃ Y : DecoratedCobordism W.1.1 S', W.2.IsGluing M Y ∧ X W = ⟨W.1, Y⟩)
    (W : Filling S →₀ ℂ) : f (StateSpace.mk W) = StateSpace.mk (W.mapDomain X) := by
  induction W using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [Finsupp.mapDomain_add, hx, hy]
  | single a c =>
    obtain ⟨Y, hY, hXa⟩ := hX a
    simp only [Finsupp.mapDomain_single, StateSpace.mk, Finsupp.linearCombination_single, map_smul]
    rw [hXa]
    exact congrArg (c • ·) (@hf _ a.1.2 a.2 Y hY)

/-- `V` is a functor on decorated cobordisms between decorated surfaces of every genus, with any
marked points: each induces exactly one map, and the map of a composite, the weight corrected by
the Maslov index, is the composite of the maps. -/
theorem existsUnique_isStateMap_and_comp {S T U : DecoratedSurface r}
    (M : DecoratedCobordism S T) (N : DecoratedCobordism T U) :
    (∃! f, IsStateMap M f) ∧ ∀ (K : DecoratedCobordism S U), M.IsGluing N K →
      ∀ f g, IsStateMap M f → IsStateMap N g → IsStateMap K (g ∘ₗ f) := by
  obtain ⟨f₀, hf₀⟩ := exists_isStateMap M
  refine ⟨⟨f₀, hf₀, fun f hf => hf.eq_of_isStateMap hf₀⟩, fun K hK f g hf hg => ?_⟩
  obtain ⟨h, hh⟩ := exists_isStateMap K
  exact IsStateMap.comp_of_isGluing hK hf hg hh ▸ hh

open Manifold in
/-- The Maslov term of a gluing is seen by the induced maps.  Over the torus let `L₁`, `L₂`, `L₃`
be the lines of the first winding class, of the second and of their sum: the maps of the
cylinders of weight `0` from `L₁` to `L₂`, from `L₂` to `L₃` and from `L₁` to `L₃` exist, and
where `Z` has one value on each closed cobordism the composite of the first two is `δ` times the
third, the scalar of the Maslov index `-1`. -/
theorem exists_isStateMap_lineCylinder_comp (h4 : ¬ 4 ∣ r)
    (hZ : ∀ (E E' : DecoratedSurface r) (_ : IsEmpty E.surface.carrier)
      (_ : IsEmpty E'.surface.carrier) (X : DecoratedCobordism E E'),
      {v | X.IsValue v}.Subsingleton) :
    ∃ f g h, IsStateMap (lineCylinder r (FlatTorus.windingClassOne_ne_zero ℝ)
        (FlatTorus.windingClassTwo_ne_zero ℝ) 0) f ∧
      IsStateMap (lineCylinder r (FlatTorus.windingClassTwo_ne_zero ℝ)
        windingClassSum_ne_zero 0) g ∧
      IsStateMap (lineCylinder r (FlatTorus.windingClassOne_ne_zero ℝ)
        windingClassSum_ne_zero 0) h ∧ g ∘ₗ f = (lambda r * deltaPlus r) • h := by
  set A := lineCylinder r (FlatTorus.windingClassOne_ne_zero ℝ)
    (FlatTorus.windingClassTwo_ne_zero ℝ) 0
  set B := lineCylinder r (FlatTorus.windingClassTwo_ne_zero ℝ) windingClassSum_ne_zero 0
  set C := lineCylinder r (FlatTorus.windingClassOne_ne_zero ℝ) windingClassSum_ne_zero 0
  obtain ⟨f, hf⟩ := exists_isStateMap A
  obtain ⟨g, hg⟩ := exists_isStateMap B
  obtain ⟨h, hh⟩ := exists_isStateMap C
  obtain ⟨k, hk⟩ := exists_isStateMap { C with weight := C.weight + 1 }
  refine ⟨f, g, h, hf, hg, hh, ?_⟩
  have hK : A.IsGluing B { C with weight := C.weight + 1 } :=
    (CobordismGluing.Sanity.isGluing_lineCylinder_winding_iff 0 0 1).2 rfl
  rw [← IsStateMap.comp_of_isGluing hK hf hg hk]
  refine hk.eq_of_isStateMap fun E _ W X hX => ?_
  obtain ⟨X₀, hX₀⟩ := W.exists_isGluing C
  rw [LinearMap.smul_apply, hh E W X₀ hX₀, ← zpow_one (lambda r * deltaPlus r),
    ← StateSpace.of_reweight h4 X₀ 1 hZ]
  refine StateSpace.of_eq_of_of_isGluing
    ((DecoratedCobordism.isGluing_reweight_left_iff W C _ 1).1
      ((DecoratedCobordism.isGluing_reweight_iff W C _ 1).2 ?_)) hX
  simpa using hX₀

open Manifold in
/-- In genus one: a cylinder over the torus between the lines of two winding classes, of any
weight, induces exactly one map. -/
theorem existsUnique_isStateMap_lineCylinder (n : ℤ) :
    ∃! f, IsStateMap (lineCylinder r (FlatTorus.windingClassOne_ne_zero ℝ)
      (FlatTorus.windingClassTwo_ne_zero ℝ) n) f :=
  (existsUnique_isStateMap_and_comp _ (lineCylinder r (FlatTorus.windingClassTwo_ne_zero ℝ)
    windingClassSum_ne_zero 0)).1

/-- The source's functor on the sphere without points and on the sphere with two points coloured
by the typical module: every decorated cobordism between them induces exactly one map. -/
theorem existsUnique_isStateMap_spheres (α : ℂ)
    (M : DecoratedCobordism (DecoratedSurface.Sanity.sphereEmpty r)
      (DecoratedSurface.Sanity.typicalSphere r α)) : ∃! f, IsStateMap M f := by
  obtain ⟨f, hf⟩ := exists_isStateMap M
  exact ⟨f, hf, fun g hg => hg.eq_of_isStateMap hf⟩

/-- The map of Proposition 3.9 is well defined, on every two surfaces:
`[M] ⊗ [M'] ↦ [M ⊔ M']` is one bilinear map. -/
theorem exists_unionMap (S T : DecoratedSurface r) :
    ∃ u : StateSpace r S →ₗ[ℂ] StateSpace r T →ₗ[ℂ] StateSpace r (S.sum T),
      ∀ (E E' : DecoratedSurface r) [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]
        (M : DecoratedCobordism E S) (M' : DecoratedCobordism E' T)
        (X : DecoratedCobordism (E.sum E') (S.sum T)),
        M.IsDisjointUnion M' X → u (StateSpace.of M) (StateSpace.of M') = StateSpace.of X :=
  exists_linearMap_mk_disjointUnion S T

open StateSpace in
/-- Pairings multiply under disjoint union: two decorated cobordisms to surfaces without points
give a linear form of `V(S ⊔ T)` whose number on `[M ⊔ M']` is the product of theirs. -/
theorem StateSpace.exists_pairing_disjointUnion
    (Z : ∀ E E' : DecoratedSurface r, DecoratedCobordism E E' → ℂ)
    (hZ : ∀ (E E' : DecoratedSurface r) (_ : IsEmpty E.surface.carrier)
      (_ : IsEmpty E'.surface.carrier) (X : DecoratedCobordism E E'),
      {v | X.IsValue v} = {Z E E' X})
    {S T F F' : DecoratedSurface r} [IsEmpty F.surface.carrier] [IsEmpty F'.surface.carrier]
    (N : DecoratedCobordism S F) (N' : DecoratedCobordism T F') {z : Filling S → ℂ}
    {z' : Filling T → ℂ} (hz : IsPairing N z) (hz' : IsPairing N' z') :
    ∃ ψ : StateSpace r (S.sum T) →ₗ[ℂ] ℂ,
      ∀ (E E' : DecoratedSurface r) [hE : IsEmpty E.surface.carrier]
        [hE' : IsEmpty E'.surface.carrier] (M : DecoratedCobordism E S)
        (M' : DecoratedCobordism E' T) (X : DecoratedCobordism (E.sum E') (S.sum T)),
        M.IsDisjointUnion M' X → ψ (of X) = z ⟨⟨E, hE⟩, M⟩ * z' ⟨⟨E', hE'⟩, M'⟩ := by
  obtain ⟨Y, hY⟩ := N.exists_isDisjointUnion N'
  obtain ⟨w, hw⟩ := exists_isPairing Y
  obtain ⟨ψ, hψ⟩ := exists_pairing inferInstance Y w hw
  refine ⟨ψ, fun E E' hE hE' M M' X hX => ?_⟩
  -- a pairing is `Z` on a gluing
  have key : ∀ {U G P : DecoratedSurface r} (hP : IsEmpty P.surface.carrier)
      (hG : IsEmpty G.surface.carrier) (A : DecoratedCobordism P U) (B : DecoratedCobordism U G)
      (C : DecoratedCobordism P G) (t : Filling U → ℂ), IsPairing B t → A.IsGluing B C →
      t ⟨⟨P, hP⟩, A⟩ = Z P G C := fun {U G P} hP hG A B C t ht hC => by
    have hval : pairingValues B ⟨⟨P, hP⟩, A⟩ = {Z P G C} :=
      (pairingValues_eq (M := (⟨⟨P, hP⟩, A⟩ : Filling U)) B hC).trans (hZ P G hP hG C)
    rcases (ht ⟨⟨P, hP⟩, A⟩).1 with h | ⟨h, -⟩
    · rwa [hval] at h
    · exact absurd (hval.symm.trans h) (Set.singleton_ne_empty _)
  obtain ⟨C, hC⟩ := M.exists_isGluing N
  obtain ⟨C', hC'⟩ := M'.exists_isGluing N'
  obtain ⟨D, hD⟩ := C.exists_isDisjointUnion C'
  rw [hψ _ inferInstance X, key _ inferInstance X Y D w hw (hC.disjointUnion hC' hX hY hD),
    key hE inferInstance M N C z hz hC, key hE' inferInstance M' N' C' z' hz' hC']
  have hv : ∀ {P G : DecoratedSurface r} (hP : IsEmpty P.surface.carrier)
      (hG : IsEmpty G.surface.carrier) (A : DecoratedCobordism P G), A.IsValue (Z P G A) :=
    fun {P G} hP hG A => (hZ P G hP hG A).symm.subset rfl
  have hmul := DecoratedCobordism.IsValue.disjointUnion hD (hv hE inferInstance C)
    (hv hE' inferInstance C')
  exact ((hZ _ _ inferInstance inferInstance D).subset hmul).symm

open StateSpace in
/-- The map of Proposition 3.9 is injective on the tensor product, as the source says: products
of pairings separate the tensors. -/
theorem StateSpace.unionMap_injective
    (Z : ∀ E E' : DecoratedSurface r, DecoratedCobordism E E' → ℂ)
    (hZ : ∀ (E E' : DecoratedSurface r) (_ : IsEmpty E.surface.carrier)
      (_ : IsEmpty E'.surface.carrier) (X : DecoratedCobordism E E'),
      {v | X.IsValue v} = {Z E E' X})
    {S T : DecoratedSurface r}
    (u : StateSpace r S →ₗ[ℂ] StateSpace r T →ₗ[ℂ] StateSpace r (S.sum T))
    (hu : ∀ (E E' : DecoratedSurface r) [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]
      (M : DecoratedCobordism E S) (M' : DecoratedCobordism E' T)
      (X : DecoratedCobordism (E.sum E') (S.sum T)),
      M.IsDisjointUnion M' X → u (of M) (of M') = of X) :
    Function.Injective (TensorProduct.lift u) := by
  classical
  -- a tensor killed by `u` is killed by every product of two pairings
  refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
  let b := Module.Basis.ofVectorSpace ℂ (StateSpace r S)
  refine (TensorProduct.equivFinsuppOfBasisLeft b).injective ?_
  rw [map_zero]
  ext i
  by_contra hne
  obtain ⟨F', hF', N', z', φ', hz', hφ', hv⟩ := exists_pairing_ne_zero hne
  let g : StateSpace r S ⊗[ℂ] StateSpace r T →ₗ[ℂ] StateSpace r S :=
    TensorProduct.lift ((LinearMap.lsmul ℂ (StateSpace r S)).flip.compl₂ φ')
  have hi : b.repr (g t) i = φ' (TensorProduct.equivFinsuppOfBasisLeft b t i) := by
    have h : (Finsupp.lapply i).comp ((b.repr : StateSpace r S →ₗ[ℂ] _).comp g) =
        φ'.comp ((Finsupp.lapply i).comp
          (TensorProduct.equivFinsuppOfBasisLeft b : _ ≃ₗ[ℂ] _).toLinearMap) :=
      TensorProduct.ext' fun x y => by simp [g, mul_comm]
    exact LinearMap.congr_fun h t
  refine hv (hi.symm.trans ?_)
  suffices hg : g t = 0 by simp [hg]
  by_contra hg
  obtain ⟨F, hF, N, z, φ, hz, hφ, hgv⟩ := exists_pairing_ne_zero hg
  obtain ⟨ψ, hψ⟩ := exists_pairing_disjointUnion Z hZ N N' hz hz'
  refine hgv ?_
  have hcomp : φ.comp g = ψ.comp (TensorProduct.lift u) := by
    refine TensorProduct.ext' fun x y => ?_
    suffices h : (LinearMap.mul ℂ ℂ).compl₁₂ φ φ' = u.compr₂ ψ by
      simpa [g, mul_comm] using LinearMap.congr_fun₂ h x y
    refine LinearMap.ext_on (span_of S) ?_
    rintro _ ⟨E, hE, M, rfl⟩
    refine LinearMap.ext_on (span_of T) ?_
    rintro _ ⟨E', hE', M', rfl⟩
    obtain ⟨X, hX⟩ := M.exists_isDisjointUnion M'
    simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.compr₂_apply]
    rw [hu E E' M M' X hX, hψ E E' M M' X hX, hφ, hφ']
  have h := LinearMap.congr_fun hcomp t
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ht, map_zero] at h
  exact h

/-- On surfaces of every genus: a diffeomorphism which carries the decoration and the Lagrangian
subspace has a mapping cylinder, whose map reads the boundary of a decorated cobordism through
the diffeomorphism. -/
theorem exists_mappingCylinder_isStateMap {S T : DecoratedSurface r}
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hf : S.surface.orientation.Preserves T.surface.orientation f)
    (hm : MarkedPoint.map f '' S.marks = T.marks)
    (hb : ∀ i, f (S.base i) ∈ Set.range T.base)
    (hc : relativeCohomology.IsPullbackOn ℤ
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f S.cohomologyClass T.cohomologyClass)
    (hL : T.lagrangian.map (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) =
      S.lagrangian) :
    ∃ (C : DecoratedCobordism S T) (L : StateSpace r S →ₗ[ℂ] StateSpace r T),
      C.IsMappingCylinder f ∧ IsStateMap C L ∧
        ∀ (E : DecoratedSurface r) [IsEmpty E.surface.carrier] (W : DecoratedCobordism E S),
          L (StateSpace.of W) = StateSpace.of (W.relabelOut f.symm (preserves_symm f hf)
            (MarkedPoint.map_symm_image f hm) (DecoratedSurface.symm_base_mem_range hb)
            (DecoratedSurface.isPullbackOn_symm hb hm hc)) := by
  obtain ⟨C, hC, hglue⟩ := DecoratedCobordism.exists_isGluing_isMappingCylinder f hf hm hb hc
  obtain ⟨L, hLm⟩ := exists_stateSpace_relabelOut f hf hm hb hc hL
  exact ⟨C, L, hC, fun E _ W X hX => (hLm E W).trans
    (StateSpace.of_eq_of_of_isGluing ((hglue E W).2 hL) hX), hLm⟩

/-- The identity of `Ŝ_k`, `k ≠ 0`, is not `≡ 0` in the sense of Definition 3.10 of the source:
beside the identity of the mirror sphere it induces the identity of a space which is not zero,
the keychain pairing it to a nonzero number. -/
theorem exists_identityCylinder_sphere_union_not_isStateMap_zero (hr : Odd r) (hr2 : 2 ≤ r)
    {k : ℤ} (hk : k ≠ 0) :
    ∃ (A : DecoratedSurface r) (J : DecoratedCobordism A A)
      (I : DecoratedCobordism (sphere r k) (sphere r k))
      (X : DecoratedCobordism (A.sum (sphere r k)) (A.sum (sphere r k))),
      I.IsMappingCylinder (Diffeomorph.refl (𝓡 2) (sphere r k).surface.carrier ∞) ∧
        J.IsMappingCylinder (Diffeomorph.refl (𝓡 2) A.surface.carrier ∞) ∧
          J.IsDisjointUnion I X ∧ IsStateMap X LinearMap.id ∧ ¬ IsStateMap X 0 := by
  have hn : Nontrivial (StateSpace r ((Keychain.mirrorSphere hr k).sum (sphere r k))) := by
    have h := Keychain.nontrivial_gradedStateSpace hr hr2 (neg_ne_zero.2 hk)
    simp only [neg_neg] at h
    simpa [GradedStateSpace, sphereIndex] using h
  obtain ⟨J, hJ⟩ := DecoratedCobordism.exists_isMappingCylinder_refl (Keychain.mirrorSphere hr k)
  obtain ⟨I, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl (sphere r k)
  obtain ⟨X, hX, hid, huniq⟩ :=
    exists_identityCylinder_isStateMap ((Keychain.mirrorSphere hr k).sum (sphere r k))
  refine ⟨_, J, I, X, hI, hJ, hJ.isDisjointUnion_refl hI hX, hid, fun h0 => ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : StateSpace r ((Keychain.mirrorSphere hr k).sum (sphere r k)))
  exact hv (LinearMap.congr_fun (huniq 0 h0) v).symm

open StateSpace in
/-- The marked points and the cohomology class are seen by the induced maps: on the union of
`Ŝ_{-m}`, `m ≠ 0`, and its mirror the degree cylinder of the class `x` on the mirror induces a
map which a linear form follows as `q ^ (-2 r m x)`, the scalar of the colour `σ ^ m`. -/
theorem exists_pairing_degreeCylinder_mirror (hr : Odd r) (hr2 : 2 ≤ r) {m : ℤ} (hm : m ≠ 0) :
    ∃ (w : StateSpace r (Keychain.surface hr (-m)))
      (φ : StateSpace r (Keychain.surface hr (-m)) →ₗ[ℂ] ℂ) (c : ℂ), c ≠ 0 ∧
      ∀ x : ℂ, (∀ n : ℤ, x ≠ n) → ∃ (C : DecoratedCobordism _ _)
        (g : StateSpace r (Keychain.surface hr (-m)) →ₗ[ℂ]
          StateSpace r (Keychain.surface hr (-m))),
        C.IsDegreeCylinder (Keychain.twoValues hr (-m) x 0) ∧ IsStateMap C g ∧
          φ (g w) = c * qPow r (2 * r * (-m : ℤ) * x) := by
  obtain ⟨w, φ, c, hc, -, hf⟩ := Keychain.exists_linearMap_degreeShift hr hr2 hm
  refine ⟨w, φ, c, hc, fun x hx => ?_⟩
  obtain ⟨C, g, hC, hg, hgm, -⟩ :=
    exists_degreeCylinder_isStateMap _ (Keychain.twoValues hr (-m) x 0)
  have he : g = degreeMap _ (Keychain.twoValues hr (-m) x 0) := by
    refine LinearMap.ext_on (span_of _) ?_
    rintro _ ⟨E, hE, M, rfl⟩
    exact (hgm E M).trans (degreeMap_of _ M).symm
  refine ⟨C, g, hC, hg, ?_⟩
  rw [he]
  simpa using hf x 0 (by simpa using hx)

open StateSpace in
/-- So the map of a decorated cobordism depends on its class: two degree cylinders on the union
of `Ŝ_{-m}` and its mirror, the classes `1/2` and `1/2 + 1/(3 m)` on the mirror, induce
different maps. -/
theorem exists_degreeCylinder_isStateMap_ne (hr : Odd r) (hr2 : 2 ≤ r) {m : ℤ} (hm : m ≠ 0) :
    ∃ (C C' : DecoratedCobordism (Keychain.surface hr (-m)) (Keychain.surface hr (-m))) (g g' :
        StateSpace r (Keychain.surface hr (-m)) →ₗ[ℂ] StateSpace r (Keychain.surface hr (-m))),
      IsStateMap C g ∧ IsStateMap C' g' ∧ g ≠ g' := by
  obtain ⟨w, φ, c, hc, hφ⟩ := exists_pairing_degreeCylinder_mirror hr hr2 hm
  have hm' : (m : ℂ) ≠ 0 := Int.cast_ne_zero.2 hm
  have hx : ∀ n : ℤ, (1 / 2 + 1 / (3 * m) : ℂ) ≠ n := fun n h => by
    field_simp at h
    have h' : 3 * m + 2 = 6 * m * n := by
      have h2 : ((3 * m + 2 : ℤ) : ℂ) = ((6 * m * n : ℤ) : ℂ) := by
        push_cast
        linear_combination h
      exact_mod_cast h2
    have : (3 : ℤ) ∣ 2 := ⟨2 * m * n - m, by linarith⟩
    omega
  obtain ⟨C, g, -, hg, he⟩ := hφ _ Keychain.half_ne_intCast
  obtain ⟨C', g', -, hg', he'⟩ := hφ _ hx
  refine ⟨C, C', g, g', hg, hg', fun h => ?_⟩
  rw [h, he'] at he
  have e := mul_left_cancel₀ hc he
  simp only [qPow, mul_add (2 * r * (-m : ℤ) : ℂ), mul_add, add_div, Complex.exp_add] at e
  have e1 := mul_left_cancel₀ (Complex.exp_ne_zero _) (e.trans (mul_one _).symm)
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 e1
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
  have h3 : ((-2 : ℤ) : ℂ) = ((6 * n : ℤ) : ℂ) := by
    push_cast
    field_simp at hn
    push_cast at hn
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    refine mul_right_cancel₀ (mul_ne_zero hpi Complex.I_ne_zero) (mul_right_cancel₀ hm' ?_)
    linear_combination 2 * (Real.pi : ℂ) * Complex.I * hn
  have : (-2 : ℤ) = 6 * n := by exact_mod_cast h3
  omega

/-- On every surface: the maps of degree cylinders compose as the classes add,
`V(Id^φ') ∘ V(Id^φ) = V(Id^(φ + φ'))`. -/
theorem exists_degreeCylinder_comp (S : DecoratedSurface r)
    (φ φ' : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    ∃ (C C' C'' : DecoratedCobordism S S) (f f' : StateSpace r S →ₗ[ℂ] StateSpace r S),
      C.IsDegreeCylinder φ ∧ C'.IsDegreeCylinder φ' ∧ C''.IsDegreeCylinder (φ + φ') ∧
        IsStateMap C f ∧ IsStateMap C' f' ∧ IsStateMap C'' (f' ∘ₗ f) := by
  obtain ⟨C, f, hC, hf, hfm, -⟩ := exists_degreeCylinder_isStateMap S φ
  obtain ⟨C', f', hC', hf', hfm', -⟩ := exists_degreeCylinder_isStateMap S φ'
  obtain ⟨C'', g, hC'', hg, hgm, -⟩ := exists_degreeCylinder_isStateMap S (φ + φ')
  refine ⟨C, C', C'', f, f', hC, hC', hC'', hf, hf', fun E _ W X hX => ?_⟩
  rw [LinearMap.comp_apply, hfm, hfm', DecoratedCobordism.degreeShift_degreeShift, ← hgm]
  exact hg E W X hX

/-- Diffeomorphic decorated cobordisms induce the same maps, on any surfaces. -/
theorem IsStateMap.congr_isDiffeomorphic {S T : DecoratedSurface r}
    {M M' : DecoratedCobordism S T} (h : M.IsDiffeomorphic M')
    {f : StateSpace r S →ₗ[ℂ] StateSpace r T} : IsStateMap M f ↔ IsStateMap M' f :=
  ⟨fun hf => hf.of_isDiffeomorphic h, fun hf => hf.of_isDiffeomorphic h.symm⟩

end CGP
