/-
Tests for the integral Chern classes.
-/
import Canon.AlgebraicTopology.CohomologyRing
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ChernRecursion
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ChernSum
import Canon.Lemmas.ComparisonTheorems.FramingNumber.RealThom
import Canon.Lemmas.ComparisonTheorems.FramingNumber.TautologicalLine
import Canon.Lemmas.RelativeCohomology.Forget
import Canon.FurtherNotions.IntegralChernClass
import Mathlib.Topology.VectorBundle.Constructions

/-!
# Tests for `ComparisonTheorems.FramingNumber.IsChernClass`

* A complex vector bundle over a compact space has exactly one Chern class `c_i` for every `i`.
* Naturality: a map of bundles that is an isomorphism on the fibres pulls the classes back.
* `c_0` is the unit, and `c_i` is zero above the rank.
* The top class is the Euler class of the real bundle with the complex orientations.
* The top class of a bundle with a section without zeros is zero; a trivial line summand does not
  change the classes; the classes of positive degree of a trivial bundle are zero.
* The top class of the sum of a bundle and a line bundle is the product of the top classes.
* The tautological line bundle over the Riemann sphere has the Chern number `-1`, and so has its sum
  with a trivial line.
-/

namespace ComparisonTheorems.FramingNumber.IntegralChernClassSanity

open AlgebraicTopology Bundle Bundle.canonicalQuotient Module

section General

variable {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] {V : B → Type} [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)]
  [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V]
  {B' : Type} [TopologicalSpace B'] {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℂ F']
  [FiniteDimensional ℂ F'] {V' : B' → Type} [∀ b, AddCommGroup (V' b)] [∀ b, Module ℂ (V' b)]
  [∀ b, TopologicalSpace (V' b)] [TopologicalSpace (TotalSpace F' V')] [FiberBundle F' V']
  [VectorBundle ℂ F' V']

/-- **Existence and uniqueness.**  A complex vector bundle over a compact space has exactly one
Chern class `c_i` for every `i`. -/
theorem existsUnique_isChernClass_of_compactSpace [CompactSpace B] [Nonempty B] (i : ℕ) :
    ∃! c, IsChernClass F V i c :=
  existsUnique_isChernClass .of_compactSpace i

/-- **Naturality.**  If a continuous map `f` of the bases is covered by a map of complex vector
bundles that is an isomorphism on every fibre, then `c_i(V) = f^* c_i(V')`. -/
theorem isChernClass_eq_map (Φ : BundleMap ℂ F V F' V') (hF : finrank ℂ F = finrank ℂ F')
    (f : C(B, B')) (hf : ∀ b, Φ.baseMap b = f b) {i : ℕ}
    {c : singularCohomologyB ℤ B ℤ (2 * i)} {c' : singularCohomologyB ℤ B' ℤ (2 * i)}
    (hc : IsChernClass F V i c) (hc' : IsChernClass F' V' i c') :
    c = singularCohomologyB.map ℤ ℤ (2 * i) f c' := by
  obtain rfl : BundleMap.base Φ = f := ContinuousMap.ext hf
  exact hc.eq_map Φ hF hc'

/-- **Above the rank** the zero class is the Chern class `c_i`, and no other class. -/
theorem isChernClass_iff_of_finrank_lt {i : ℕ} (hi : finrank ℂ F < i)
    (c : singularCohomologyB ℤ B ℤ (2 * i)) : IsChernClass F V i c ↔ c = 0 :=
  ⟨fun h => h.elim (fun ⟨k, hk, _⟩ => by omega) And.right, fun h => Or.inr ⟨hi, h⟩⟩

/-- A bundle of rank zero has no nonzero vectors. -/
theorem nonzeroVectors_eq_empty (h : finrank ℂ F = 0) : nonzeroVectors F V = ∅ := by
  have := finrank_zero_iff.1 h
  exact Set.eq_empty_of_forall_notMem fun x hx => hx
    (((trivializationAt F V x.proj).continuousLinearEquivAt ℂ x.proj
      (mem_baseSet_trivializationAt F V x.proj)).injective (Subsingleton.elim _ _))

end General

/-- The class `c_0` is the unit, for a given rank. -/
theorem eq_one_of_isChernClassOfCorank (k : ℕ) : ∀ {B : Type} [TopologicalSpace B] {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {V : B → Type}
    [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)] [∀ b, TopologicalSpace (V b)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]
    {c : singularCohomologyB ℤ B ℤ 0}, finrank ℂ F = k → IsChernClassOfCorank k F V 0 c →
      c = GradedMonoid.GOne.one := by
  induction k with
  | zero =>
    intro B _ F _ _ _ V _ _ _ _ _ _ c hF ⟨_, u, hu, hc⟩
    have h0 : nonzeroVectors F V = ∅ := nonzeroVectors_eq_empty hF
    obtain rfl : relativeCohomology.unitClass ℤ h0 = u := (hu _).1 fun b φ =>
      relativeCohomology.map_unitClass ℤ (fibreFrame F V b φ) _ complexCompl_zero_eq_empty h0
    exact ((hc _).1 rfl).symm
  | succ k ih =>
    intro B _ F _ _ _ V _ _ _ _ _ _ c hF ⟨c₀, h₀, hc⟩
    obtain rfl := ih (by rw [finrank_euclideanSpace_fin]; omega) h₀
    exact ((hc _).1 rfl).symm

section Examples

variable {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] {V : B → Type} [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)]
  [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V]

/-- **The class `c_0` is the unit** of the cohomology ring, and no other class. -/
theorem isChernClass_zero_iff [CompactSpace B] [Nonempty B] (c : singularCohomologyB ℤ B ℤ 0) :
    IsChernClass F V 0 c ↔ c = GradedMonoid.GOne.one := by
  have h : ∀ {c : singularCohomologyB ℤ B ℤ 0}, IsChernClass F V 0 c → c = GradedMonoid.GOne.one :=
    fun hc => hc.elim (fun ⟨k, hk, hc⟩ => eq_one_of_isChernClassOfCorank k (by omega) hc)
      fun h => absurd h.1 (Nat.not_lt_zero _)
  obtain ⟨c₀, hc₀, -⟩ := existsUnique_isChernClass_of_compactSpace (F := F) (V := V) 0
  exact ⟨h, fun hc => hc.trans (h hc₀).symm ▸ hc₀⟩

attribute [local instance] vectorBundle_real in
/-- **The top class is the Euler class** of the real bundle, with the fibres oriented by the real
bases `v₁, i v₁, …, vₙ, i vₙ`. -/
theorem isChernClass_iff_isIntegralEulerClass {n : ℕ} (hF : finrank ℂ F = n)
    {o : ∀ b, Orientation ℝ (V b) (Fin (2 * n))}
    (ho : ∀ b, ∃ v : Basis (Fin n) ℂ (V b), o b = (realBasis v).orientation)
    (e : relativeCohomology ℤ B ℤ ∅ (2 * n)) :
    IsChernClass F V n (relativeCohomology.forget ℤ B ℤ ∅ (2 * n) e) ↔
      IsIntegralEulerClass (2 * n) F V o e := by
  have hu := isThomClass_iff_isIntegralThomClass hF ho
  have hf (u : relativeCohomology ℤ (TotalSpace F V) ℤ (nonzeroVectors F V) (2 * n)) :
      relativeCohomology.map ℤ ℤ (2 * n) (projection F V) (Set.mapsTo_empty _ _) e =
          relativeCohomology.map ℤ ℤ (2 * n) (ContinuousMap.id _) (Set.mapsTo_empty _ _) u ↔
        singularCohomologyB.map ℤ ℤ (2 * n) (projection F V)
          (relativeCohomology.forget ℤ B ℤ ∅ (2 * n) e) =
            relativeCohomology.forget ℤ (TotalSpace F V) ℤ (nonzeroVectors F V) (2 * n) u := by
    rw [← (relativeCohomology.forget_empty_bijective ℤ ℤ rfl (2 * n)).1.eq_iff,
      relativeCohomology.forget_map_id, relativeCohomology.forget_map]
  constructor
  · intro h
    obtain ⟨-, u, hT, hc⟩ := h.isTopChernClass hF
    exact ⟨u, (hu u).1 ((hT u).2 rfl), fun v hv => (hT v).1 ((hu v).2 hv), (hf u).2 ((hc _).2 rfl)⟩
  · rintro ⟨u, hT, huniq, he⟩
    refine Or.inl ⟨0, hF, hF, u, fun v => ⟨fun hv => huniq v ((hu v).1 hv), ?_⟩, fun x => ?_⟩
    · rintro rfl
      exact (hu v).2 hT
    · exact (map_projection_eq_forget_iff F V u x).trans
        (Eq.congr_right ((map_projection_eq_forget_iff F V u _).1 ((hf u).1 he)).symm)

/-- **A section without zeros** makes the top Chern class zero. -/
theorem isChernClass_eq_zero_of_section (s : C(B, TotalSpace F V)) (hs : ∀ b, (s b).proj = b)
    (h0 : ∀ b, s b ∈ nonzeroVectors F V) {n : ℕ} (hF : finrank ℂ F = n)
    {c : singularCohomologyB ℤ B ℤ (2 * n)} (hc : IsChernClass F V n c) : c = 0 := by
  obtain ⟨k, hk, hc⟩ | ⟨-, h⟩ := hc
  · obtain rfl : k = 0 := by omega
    obtain ⟨-, u, -, hu⟩ := hc
    have h := congrArg (singularCohomologyB.map ℤ ℤ (2 * n)
        (⟨fun b => ⟨s b, h0 b⟩, s.continuous.subtype_mk h0⟩ : C(B, nonzeroVectors F V)))
      (relativeCohomology.map_restrict_forget ℤ ℤ (nonzeroVectors F V) _ u)
    rw [← (hu c).2 rfl, map_zero, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      ← LinearMap.comp_apply, ← singularCohomologyB.map_comp] at h
    refine Eq.trans ?_ h
    have e : (⟨π F V, FiberBundle.continuous_proj F V⟩ : C(TotalSpace F V, B)).comp s =
      ContinuousMap.id B := ContinuousMap.ext hs
    change _ = singularCohomologyB.map ℤ ℤ (2 * n) ((⟨π F V,
      FiberBundle.continuous_proj F V⟩ : C(TotalSpace F V, B)).comp s) c
    rw [e, singularCohomologyB.map_id, LinearMap.id_apply]
  · exact h

/-- A sum of a vector space and a line, modulo the line, is the vector space. -/
theorem bijective_mkQ_inl (T : Type) [AddCommGroup T] [Module ℂ T] :
    Function.Bijective ((Submodule.mkQ (ℂ ∙ ((0, 1) : T × ℂ))).comp (LinearMap.inl ℂ T ℂ)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, fun q => ?_⟩
  · obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero _).1 hv)
    exact (congrArg Prod.fst hz).symm.trans (smul_zero z)
  · obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective _ q
    refine ⟨p.1, (Submodule.Quotient.eq _).2 (Submodule.mem_span_singleton.2 ⟨-p.2, ?_⟩)⟩
    simp [Prod.ext_iff]

omit [NormedSpace ℂ F] [FiniteDimensional ℂ F] [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)]
  [VectorBundle ℂ F V] in
/-- A continuous family of vectors and a continuous function make up a continuous family of vectors
of `V ⊕ ℂ`. -/
theorem continuous_prodMk {Y : Type} [TopologicalSpace Y] {g : Y → B} {v : ∀ y, V (g y)}
    (hv : Continuous fun y => (⟨g y, v y⟩ : TotalSpace F V)) {z : Y → ℂ} (hz : Continuous z) :
    Continuous fun y => (⟨g y, (v y, z y)⟩ : TotalSpace (F × ℂ) (V ×ᵇ Trivial B ℂ)) :=
  (FiberBundle.Prod.isInducing_diag F V ℂ (Trivial B ℂ)).continuous_iff.2
    (hv.prodMk ((Trivial.isInducing_toProd B ℂ).continuous_iff.2
      (((FiberBundle.continuous_proj F V).comp hv).prodMk hz)))

omit [FiniteDimensional ℂ F] in
/-- The section `(0, 1)` of `V ⊕ ℂ` is continuous. -/
theorem continuous_zero_one :
    Continuous fun b => (⟨b, (0, 1)⟩ : TotalSpace (F × ℂ) (V ×ᵇ Trivial B ℂ)) :=
  continuous_prodMk (g := fun b => b) (Trivialization.continuous_zeroSection ℂ) continuous_const

variable (F V) in
/-- The map of `V` to the quotient of `V ⊕ ℂ` by the section `(0, 1)`. -/
noncomputable def toQuotient :
    BundleMap ℂ F V (ModelFiber (F × ℂ)) (Fiber (F × ℂ) (V ×ᵇ Trivial B ℂ)) where
  baseMap := nonzeroMap (F := F × ℂ) (E := V ×ᵇ Trivial B ℂ) (fun b => b) (fun _ => (0, 1))
    continuous_zero_one fun _ h => one_ne_zero (α := ℂ) (congrArg Prod.snd h)
  fiberEquiv b := LinearEquiv.ofBijective _ (bijective_mkQ_inl (V b))
  continuous_toFun := continuous_mkQ (Y := TotalSpace F V) (F := F × ℂ) (E := V ×ᵇ Trivial B ℂ)
    (g := fun x => x.proj) (v := fun _ => (0, 1))
    (continuous_zero_one.comp (FiberBundle.continuous_proj F V))
    (fun _ h => one_ne_zero (α := ℂ) (congrArg Prod.snd h)) (w := fun x => (x.snd, 0))
    (continuous_prodMk continuous_id continuous_const)

/-- **A trivial line summand** does not change the Chern classes: `c_i(V ⊕ ℂ) = c_i(V)`. -/
theorem isChernClass_prod_trivial {i : ℕ} {c c' : singularCohomologyB ℤ B ℤ (2 * i)}
    (hc : IsChernClass F V i c) (hc' : IsChernClass (F × ℂ) (V ×ᵇ Trivial B ℂ) i c') :
    c' = c := by
  have hF : finrank ℂ (F × ℂ) = finrank ℂ F + 1 := by rw [finrank_prod, finrank_self]
  rcases lt_trichotomy i (finrank ℂ F + 1) with hi | rfl | hi
  · obtain ⟨k, hk, hc'⟩ | ⟨h, -⟩ := hc'
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      obtain ⟨c₀, h₀, hc'⟩ := hc'
      have h := hc.eq_map (toQuotient F V) (by rw [finrank_euclideanSpace_fin]; omega)
        (Or.inl ⟨k, by rw [finrank_euclideanSpace_fin]; omega, h₀⟩)
      rw [h, ← (hc' c').2 rfl, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
      exact (LinearMap.congr_fun (singularCohomologyB.map_id ℤ ℤ _) c').symm
    · omega
  · rw [(isChernClass_iff_of_finrank_lt (by omega) _).1 hc]
    exact isChernClass_eq_zero_of_section ⟨_, continuous_zero_one⟩ (fun _ => rfl)
      (fun _ h => one_ne_zero (α := ℂ) (congrArg Prod.snd h)) hF hc'
  · rw [(isChernClass_iff_of_finrank_lt (by omega) _).1 hc,
      (isChernClass_iff_of_finrank_lt (by omega) _).1 hc']

omit [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)] [∀ b, TopologicalSpace (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V] in
/-- **The trivial bundle** has no Chern classes of positive degree other than zero. -/
theorem isChernClass_trivial_iff {i : ℕ} (hi : i ≠ 0) (c : singularCohomologyB ℤ B ℤ (2 * i)) :
    IsChernClass F (Trivial B F) i c ↔ c = 0 := by
  have hcov : HasCountableCover F (Trivial B F) :=
    ⟨fun _ => Trivial.trivialization B F, fun _ => ⟨rfl⟩, Set.iUnion_const _⟩
  have h : ∀ {c : singularCohomologyB ℤ B ℤ (2 * i)}, IsChernClass F (Trivial B F) i c → c = 0 := by
    intro c hc
    obtain ⟨c₀, hc₀, -⟩ := existsUnique_isChernClass_of_compactSpace (F := F)
      (V := Trivial Unit F) i
    have := subsingleton_singularCohomology_of_contractibleSpace ℤ Unit ℤ (n := 2 * i) (by omega)
    let Φ : BundleMap ℂ F (Trivial B F) F (Trivial Unit F) :=
      ⟨fun _ => (), fun _ => LinearEquiv.refl ℂ F,
        (Trivial.isInducing_toProd Unit F).continuous_iff.2 (continuous_const.prodMk
          (continuous_snd.comp (Trivial.homeomorphProd B F).continuous))⟩
    rw [hc.eq_map Φ rfl hc₀, Subsingleton.elim c₀ 0, map_zero]
  obtain ⟨c₀, hc₀, -⟩ := existsUnique_isChernClass hcov i
  exact ⟨h, fun hc => hc.trans (h hc₀).symm ▸ hc₀⟩

/-- **Sums.**  The top Chern class of the sum of a bundle `V` of rank `m` and a line bundle `L` is
the cup product of the top classes: `c_(m+1)(V ⊕ L) = c_m(V) c_1(L)`. -/
theorem isChernClass_sum {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℂ F']
    [FiniteDimensional ℂ F'] {L : B → Type} [∀ b, AddCommGroup (L b)] [∀ b, Module ℂ (L b)]
    [∀ b, TopologicalSpace (L b)] [TopologicalSpace (TotalSpace F' L)] [FiberBundle F' L]
    [VectorBundle ℂ F' L] {m : ℕ} (hF : finrank ℂ F = m) (hF' : finrank ℂ F' = 1)
    {c : singularCohomologyB ℤ B ℤ (2 * m)} {c₁ : singularCohomologyB ℤ B ℤ 2}
    {c' : singularCohomologyB ℤ B ℤ (2 * m + 2)} (hc : IsChernClass F V m c)
    (hc₁ : IsChernClass F' L 1 c₁) (hc' : IsChernClass (F × F') (V ×ᵇ L) (m + 1) c') :
    c' = cupProductB (LinearMap.mul ℤ ℤ) c c₁ :=
  IsTopChernClass.sum (hc.isTopChernClass hF) (hc₁.isTopChernClass hF')
    (hc'.isTopChernClass (by rw [finrank_prod, hF, hF']))

/-- **The tautological line bundle over the Riemann sphere** has the Chern number `-1`: every
cocycle of its class `c_1` has the value `-1` on every cycle that near `0` is the square around `0`
run counterclockwise. -/
theorem isChernClass_sphereLine {c : singularCohomologyB ℤ (OnePoint ℂ) ℤ 2}
    (hc : IsChernClass ℂ sphereLine.Fiber 1 c) {ψ : singularCocyclesB ℤ (OnePoint ℂ) ℤ 2}
    (hψ : Submodule.Quotient.mk ψ = c) {z : singularChain (OnePoint ℂ) 2}
    (hz : singularChainBoundary (OnePoint ℂ) 2 z = 0)
    (h : HomologousRel ({((0 : ℂ) : OnePoint ℂ)}ᶜ) sphereSquare z) :
    Finsupp.linearCombination ℤ ψ.1 z = -1 := by
  obtain ⟨u, e, hu, he, hval⟩ := exists_sphereLine_euler 1
  obtain ⟨k, hk, hc⟩ | ⟨h1, -⟩ := hc
  · obtain rfl : k = 0 := by rw [finrank_self] at hk; omega
    obtain ⟨-, u', hu', hc⟩ := hc
    obtain rfl : u = u' := (hu' u).1 fun b φ =>
      ((hu u).2 rfl b φ).trans (one_smul ℤ _)
    exact hval ψ z (hψ.trans ((he c).1 ((hc c).2 rfl))) hz h
  · exact absurd h1 (by rw [finrank_self]; omega)

/-- **A bundle of rank two with `c_1 ≠ 0`**: the sum of the tautological line bundle over the
Riemann sphere and a trivial line has the Chern number `-1` as well. -/
theorem isChernClass_sphereLine_prod_trivial {c : singularCohomologyB ℤ (OnePoint ℂ) ℤ 2}
    (hc : IsChernClass (ℂ × ℂ) (sphereLine.Fiber ×ᵇ Trivial (OnePoint ℂ) ℂ) 1 c)
    {ψ : singularCocyclesB ℤ (OnePoint ℂ) ℤ 2} (hψ : Submodule.Quotient.mk ψ = c)
    {z : singularChain (OnePoint ℂ) 2} (hz : singularChainBoundary (OnePoint ℂ) 2 z = 0)
    (h : HomologousRel ({((0 : ℂ) : OnePoint ℂ)}ᶜ) sphereSquare z) :
    Finsupp.linearCombination ℤ ψ.1 z = -1 := by
  obtain ⟨c₀, hc₀, -⟩ := existsUnique_isChernClass_of_compactSpace (F := ℂ)
    (V := sphereLine.Fiber) 1
  have h1 : c = c₀ := isChernClass_prod_trivial (F := ℂ) (V := sphereLine.Fiber) (i := 1) hc₀ hc
  exact isChernClass_sphereLine hc₀ (hψ.trans h1) hz h

/-- There are cycles as in `isChernClass_sphereLine`. -/
theorem exists_cycle_sphereSquare :
    ∃ z : singularChain (OnePoint ℂ) 2, singularChainBoundary (OnePoint ℂ) 2 z = 0 ∧
      HomologousRel ({((0 : ℂ) : OnePoint ℂ)}ᶜ) sphereSquare z :=
  exists_cycle_homologousRel_sphereSquare

end Examples

end ComparisonTheorems.FramingNumber.IntegralChernClassSanity
