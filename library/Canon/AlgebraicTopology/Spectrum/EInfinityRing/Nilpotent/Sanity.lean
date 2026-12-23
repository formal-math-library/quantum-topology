import Canon.AlgebraicTopology.Spectrum.EInfinityRing.Nilpotent
import Canon.AlgebraicTopology.Spectrum.EInfinityRing.Adic.Sanity
import Canon.AlgebraicTopology.Chromatic.Ambidexterity.Sanity

universe u

open CategoryTheory Simplicial EInfinityRingSpace AdicSanity

namespace NilpotentSanity

variable {P : Operad.EInfinityPair.{u}}

/-- The sphere condition of `IsNilpotent`, a map `Iᵏ → X` constant on `∂Iᵏ`. -/
abbrev SphereMap (k : ℕ) {X : Type*} [TopologicalSpace X] : C(Fin k → unitInterval, X) → Prop :=
  fun h => ∀ v ∈ Cube.boundary (Fin k), ∀ w ∈ Cube.boundary (Fin k), h v = h w

/-- If `f ≃ id`, every iterate `f^[m] ≃ id`. -/
theorem homotopic_iterate {X : Type*} [TopologicalSpace X] (f : C(X, X))
    (h : f.Homotopic (ContinuousMap.id X)) (m : ℕ) :
    (⟨f^[m], f.continuous.iterate m⟩ : C(X, X)).Homotopic (ContinuousMap.id X) := by
  induction m with
  | zero => exact ContinuousMap.Homotopic.refl _
  | succ m ih =>
    have e : (⟨f^[m + 1], f.continuous.iterate (m + 1)⟩ : C(X, X)) =
        (⟨f^[m], f.continuous.iterate m⟩ : C(X, X)).comp f :=
      ContinuousMap.ext fun x => Function.iterate_succ_apply f m x
    rw [e]
    exact ih.comp h

/-- A homotopy `F ≃ G` of self-maps carries a based sphere `γ` to a homotopy `F ∘ γ ≃ G ∘ γ`
through maps constant on `∂Iᵏ`. -/
theorem homotopicWith_comp {X : Type*} [TopologicalSpace X] {x₀ : X} {k : ℕ} {F G : C(X, X)}
    (h : F.Homotopic G) (γ : C(Fin k → unitInterval, X))
    (hγ : ∀ v ∈ Cube.boundary (Fin k), γ v = x₀) :
    (F.comp γ).HomotopicWith (G.comp γ) (SphereMap k) := by
  obtain ⟨H⟩ := h
  exact ⟨{ toFun := fun su => H (su.1, γ su.2)
           continuous_toFun := H.continuous.comp (continuous_fst.prodMk
             (γ.continuous.comp continuous_snd))
           map_zero_left := fun v => H.apply_zero _
           map_one_left := fun v => H.apply_one _
           prop' := fun s v hv w hw => by
             show H (s, γ v) = H (s, γ w)
             rw [hγ v hv, hγ w hw] }⟩

/-- For a prime `p`, every prime divisor of `c` is `p` iff `c` is a power of `p`. -/
theorem prime_dvd_mem_singleton_iff {p : ℕ} (hp : p.Prime) (c : ℕ) :
    (∀ q : ℕ, q.Prime → q ∣ c → q ∈ ({p} : Set ℕ)) ↔ ∃ m : ℕ, c = p ^ m := by
  constructor
  · intro h
    have hc : c ≠ 0 := by
      rintro rfl
      have h2 : 2 = p := h 2 Nat.prime_two (dvd_zero 2)
      have h3 : 3 = p := h 3 Nat.prime_three (dvd_zero 3)
      omega
    exact ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hc fun hd hdc => h _ hd hdc⟩
  · rintro ⟨m, rfl⟩ q hq hdvd
    exact (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow hdvd)

theorem ofCommRing_zero (R : Type u) [CommRing R] : (ofCommRing P R).zero = (0 : R) :=
  Fin.sum_univ_zero (Fin.elim0 : Fin 0 → R)

/-- Degenerate: the zero module is `I`-nilpotent for every ideal `I`. -/
theorem zeroModule_isNilpotent (A : EInfinityRingSpace P) (R : A.Pi0Ring) (I : Ideal R.ring) :
    (zeroModule A).IsNilpotent R I := fun _ _ _ _ _ _ _ _ =>
  ⟨0, PUnit.unit, ⟨{ toFun := fun _ => PUnit.unit
                     continuous_toFun := continuous_const
                     map_zero_left := fun _ => rfl
                     map_one_left := fun _ => rfl
                     prop' := fun _ _ _ _ _ => rfl }⟩⟩

/-- Characterisation: over a discrete ring `R`, if `M` is nilpotent for an ideal containing `1`
(`M[1⁻¹] = M` vanishes), every based sphere of every level of `M` is null. -/
theorem null_of_isNilpotent_of_one_mem (R : Type u) [CommRing R]
    (M : (ofCommRing P R).RingSpaceHomotopyModule) (I : Ideal (pi0 P R).ring)
    (hI : (1 : (pi0 P R).ring) ∈ I) (hM : M.IsNilpotent (pi0 P R) I) (i k : ℕ)
    (γ : C(Fin k → unitInterval, M.seq.space i))
    (hγ : ∀ v ∈ Cube.boundary (Fin k), γ v = M.seq.base i) :
    ∃ c, γ.HomotopicWith (ContinuousMap.const _ c) (SphereMap k) := by
  obtain ⟨m, c, hc⟩ :=
    hM 1 hI _ (congrArg ZerothHomotopy.mk (ofCommRing_one R)) i k γ hγ
  exact ⟨c, (homotopicWith_comp (homotopic_iterate _ (M.act_one i) m) γ hγ).symm.trans hc⟩

/-- Characterisation: over a discrete ring, a `(1)`-nilpotent module has null spheres. -/
theorem null_of_isNilpotent_top (R : Type u) [CommRing R]
    (M : (ofCommRing P R).RingSpaceHomotopyModule) (hM : M.IsNilpotent (pi0 P R) ⊤) (i k : ℕ)
    (γ : C(Fin k → unitInterval, M.seq.space i))
    (hγ : ∀ v ∈ Cube.boundary (Fin k), γ v = M.seq.base i) :
    ∃ c, γ.HomotopicWith (ContinuousMap.const _ c) (SphereMap k) :=
  null_of_isNilpotent_of_one_mem R M ⊤ trivial hM i k γ hγ

/-- Over a discrete ring, every module is `(0)`-nilpotent (`M[0⁻¹] = 0`). -/
theorem isNilpotent_bot (R : Type u) [CommRing R] (M : (ofCommRing P R).RingSpaceHomotopyModule) :
    M.IsNilpotent (pi0 P R) ⊥ := by
  intro x hx a hax i k γ hγ
  rw [Ideal.mem_bot] at hx
  subst hx
  have ha : a = (ofCommRing P R).zero := by
    obtain ⟨g⟩ := Quotient.exact hax
    rw [ofCommRing_zero]
    exact eq_of_joined (X := (ofCommRing P R).carrier) ⟨g⟩
  subst ha
  exact ⟨1, M.seq.base i, homotopicWith_comp (M.act_zero i) γ hγ⟩

/-- Characterisation: if `0` and `1` lie in one path component of `A` (`π₀A = 0`), every
`A`-module is `I`-nilpotent for every `I`. -/
theorem isNilpotent_of_joined_zero_one {A : EInfinityRingSpace P} (h : Joined A.zero A.one)
    (M : A.RingSpaceHomotopyModule) (R : A.Pi0Ring) (I : Ideal R.ring) : M.IsNilpotent R I :=
  fun _ _ _ _ i _ γ hγ =>
    ⟨0, M.seq.base i, homotopicWith_comp (homotopic_id_const_of_joined_zero_one h M i) γ hγ⟩

/-- Degenerate: the zero module is `p`-complete for every prime `p`. -/
theorem zeroModule_isPComplete (A : EInfinityRingSpace P) (R : A.Pi0Ring) (p : ℕ)
    [Fact p.Prime] : (zeroModule A).IsPComplete R p :=
  fun _ _ a _ => zeroModule_isCompleteAt A a

/-- Over `𝔽₂`, where `3 = 1` is a unit, a `3`-complete module has weakly contractible
levels (the `3`-completion of an `𝔽₂`-module vanishes). -/
theorem isWeakHomotopyEquiv_of_isPComplete_three {P : Operad.EInfinityPair.{0}}
    (M : (ofCommRing P (ZMod 2)).RingSpaceHomotopyModule)
    (h : M.IsPComplete (pi0 P (ZMod 2)) 3) (i : ℕ) :
    (ContinuousMap.const (M.seq.space i) PUnit.unit.{1}).IsWeakHomotopyEquiv := by
  have h1 : (1 : (pi0 P (ZMod 2)).ring) ∈ Ideal.span {((3 : ℕ) : (pi0 P (ZMod 2)).ring)} :=
    Ideal.mem_span_singleton.2 ⟨1, rfl⟩
  exact isWeakHomotopyEquiv_of_isCompleteAt_one M
    (h 1 h1 _ (congrArg ZerothHomotopy.mk (ofCommRing_one (ZMod 2)))) i

/-- Over `𝔽₂` every module is `2`-nilpotent (`2 = 0`), i.e. lies in `Mod^{Nil(2)}`. -/
theorem nilP_two_zmod {P : Operad.EInfinityPair.{0}}
    (M : (ofCommRing P (ZMod 2)).RingSpaceHomotopyModule) :
    RingSpaceHomotopyModule.nilP (ofCommRing P (ZMod 2)) (pi0 P (ZMod 2)) 2 M := by
  show M.IsNilpotent _ (Ideal.span {((2 : ℕ) : (pi0 P (ZMod 2)).ring)})
  rw [Ideal.span_singleton_eq_bot.2 (show ((2 : ℕ) : (pi0 P (ZMod 2)).ring) = 0 from rfl)]
  exact isNilpotent_bot (ZMod 2) M

/-- Characterisation: over `𝔽₂`, where `3` is a unit, every object of `Mod^{Nil(3)}` has null
spheres at every level (`M[1/3] = M`). -/
theorem null_of_nilP_three {P : Operad.EInfinityPair.{0}}
    (X : (RingSpaceHomotopyModule.nilP (ofCommRing P (ZMod 2)) (pi0 P (ZMod 2)) 3).FullSubcategory)
    (i k : ℕ) (γ : C(Fin k → unitInterval, X.obj.seq.space i))
    (hγ : ∀ v ∈ Cube.boundary (Fin k), γ v = X.obj.seq.base i) :
    ∃ c, γ.HomotopicWith (ContinuousMap.const _ c) (SphereMap k) :=
  null_of_isNilpotent_of_one_mem (ZMod 2) X.obj _ (Ideal.mem_span_singleton.2 ⟨1, rfl⟩)
    X.property i k γ hγ

/-- Degenerate: the zero module is an object of `Mod^{Nil(p)}` for every prime `p`. -/
theorem zeroModule_nilP (A : EInfinityRingSpace P) (R : A.Pi0Ring) (p : ℕ) [Fact p.Prime] :
    RingSpaceHomotopyModule.nilP A R p (zeroModule A) :=
  zeroModule_isNilpotent A R _

end NilpotentSanity

namespace SSet

open ExactFunctorSanity SpaceSanity PFiniteSanity NilpotentSanity

namespace SFiniteSanity

/-- Every terminal simplicial set satisfies every level of the `S`-finite recursion. -/
theorem isSFiniteTypeAux_of_isTerminal (S : Set ℕ) :
    ∀ (k : ℕ) {X : SSet.{u}}, Limits.IsTerminal X → IsSFiniteTypeAux S k X
  | 0, _, hX => trivialFibrations_toUnit_of_isTerminal hX
  | k + 1, X, hX => by
    have := subsingleton_of_isTerminal hX
    simp only [IsSFiniteTypeAux]
    refine ⟨kanComplex_of_isTerminal hX, Finite.of_surjective _ π₀.mk_surjective,
      fun x q hq hdvd => ?_,
      fun x y => isSFiniteTypeAux_of_isTerminal S k (isTerminalHomSpace hX x y)⟩
    rw [card_π₀_of_isTerminal (isTerminalHomSpace hX x x), Nat.dvd_one] at hdvd
    exact absurd hdvd hq.ne_one

/-- Test (degenerate): a simplicial set with no vertex is at level `1` of the `S`-finite
recursion for every `S`, including `S = ∅`. -/
theorem isSFiniteTypeAux_one_of_isEmpty (S : Set ℕ) {X : SSet.{u}} (h : IsEmpty (X _⦋0⦌)) :
    IsSFiniteTypeAux S 1 X := by
  simp only [IsSFiniteTypeAux]
  exact ⟨kanComplex_of_isEmpty h, Finite.of_surjective _ π₀.mk_surjective,
    fun x => isEmptyElim x, fun x => isEmptyElim x⟩

theorem isSFiniteTypeAux_singleton_iff (p : ℕ) (hp : p.Prime) :
    ∀ (k : ℕ) (X : SSet.{u}), IsSFiniteTypeAux {p} k X ↔ IsPFiniteTypeAux p k X
  | 0, _ => Iff.rfl
  | k + 1, X => by
    simp only [IsSFiniteTypeAux, IsPFiniteTypeAux]
    exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr
      (forall_congr' fun x => prime_dvd_mem_singleton_iff hp _)
      (forall_congr' fun x => forall_congr' fun y => isSFiniteTypeAux_singleton_iff p hp k _)))

end SFiniteSanity

open SFiniteSanity

/-- Agreement (`S = {p}`): a Kan complex is `{p}`-finite iff it is `p`-finite in the sense of
`SSet.IsPFinite` (Hopkins–Lurie, Definition 5.4.1).
Catalogue: ht-def-p-finite-space-2. -/
theorem isSFinite_singleton_iff (p : ℕ) [Fact p.Prime] (X : SSet.{u}) :
    IsSFinite {p} X ↔ IsPFinite p X := by
  unfold IsSFinite IsPFinite
  exact exists_congr fun k => isSFiniteTypeAux_singleton_iff p Fact.out (k + 1) X

/-- Test (`K(π, 0)`): a finite discrete simplicial set is `S`-finite for every `S`, even
`S = ∅`: its homotopy groups are trivial. The empty space is the case `T = ∅`. -/
theorem isSFinite_const (S : Set ℕ) (T : Type u) [Finite T] :
    IsSFinite S ((Functor.const SimplexCategoryᵒᵖ).obj T) := by
  refine ⟨1, ?_⟩
  have : Finite ((discreteOf T) _⦋0⦌) := ‹Finite T›
  simp only [IsSFiniteTypeAux]
  refine ⟨kanComplex_discreteOf T, Finite.of_surjective _ π₀.mk_surjective,
    fun x q hq hdvd => ?_, fun x y => ?_⟩
  · have h1 : Nat.card (π₀ (pathSpace ((Functor.const SimplexCategoryᵒᵖ).obj T) x x)) = 1 :=
      card_π₀_of_isTerminal (isTerminalPathSpaceDiscreteOf x)
    rw [h1, Nat.dvd_one] at hdvd
    exact absurd hdvd hq.ne_one
  · by_cases hxy : x = y
    · subst hxy
      exact isSFiniteTypeAux_of_isTerminal S 1 (isTerminalPathSpaceDiscreteOf x)
    · exact isSFiniteTypeAux_one_of_isEmpty S ⟨fun v => hxy (by
        obtain ⟨e, h1, h0⟩ := exists_edge_of_homSpace v
        exact h1.symm.trans h0)⟩

/-- Characterisation (`S = ∅`): an `∅`-finite space has trivial `π₁` at every vertex; no prime
may divide `|π₁(X, x)|`, and it is not `0`. -/
theorem IsSFinite.card_π₀_loops_eq_one_of_empty {X : SSet.{u}} (hX : IsSFinite ∅ X)
    (x : X _⦋0⦌) : Nat.card (π₀ (pathSpace X x x)) = 1 := by
  obtain ⟨k, h⟩ := hX
  simp only [IsSFiniteTypeAux] at h
  by_contra hne
  obtain ⟨q, hq, hdvd⟩ := Nat.exists_prime_and_dvd hne
  exact Set.notMem_empty q (h.2.2.1 x q hq hdvd)

/-- Non-instance (`K(ℤ, 0)`): the discrete simplicial set on `ℕ` is not `S`-finite for any `S`:
`π₀` is infinite. -/
theorem not_isSFinite_discreteNat (S : Set ℕ) : ¬ IsSFinite S discreteNat.{u} := by
  rintro ⟨k, h⟩
  simp only [IsSFiniteTypeAux] at h
  have := infinite_π₀_discreteNat.{u}
  have := h.2.1
  exact not_finite (π₀ discreteNat.{u})

end SSet

