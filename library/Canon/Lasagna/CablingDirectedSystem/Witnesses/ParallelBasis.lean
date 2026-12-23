/-
Cabling directed systems of framed links whose cables have a basis of sets of parallels.
-/
import Canon.Lemmas.Lasagna.CablingDirectedSystem.ExactlyOne
import Canon.Lemmas.Lasagna.CablingSystem.Composite
import Canon.StatementNotions.StrandPermutation.Sanity

/-!
# Cabling directed systems from bases of sets of parallels

Let the homology of every cable of a framed link have a basis of sets of parallels, which the
permutations of the parallels permute and the dotted annuli extend.  Then the symmetrised homology
has a basis of orbits, and there is a cabling directed system, which takes orbits to orbits.

## Main definitions and results

* `Lasagna.ParallelBasis A T G X`: such bases, with the orbits numbered by elements of `X`.
* `Lasagna.ParallelBasis.finrank_symmetrized`: the basis of orbits.
* `Lasagna.ParallelBasis.exists_isCablingDirectedSystem`: the system.
* `Lasagna.ParallelBasis.finrank_directLimit`: the colimit of the system.
-/

noncomputable section

open scoped Manifold DirectSum
open Metric StatementNotions

namespace Lasagna

universe v w

/-- In a direct sum with a basis of homogeneous elements, the coordinates of an element of degree
`i` at the basis elements of other degrees vanish. -/
theorem repr_of_eq_zero {F ι U : Type*} [Field F] [DecidableEq ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module F (M i)] (w : Module.Basis U F (⨁ i, M i))
    {deg : U → ι} (hd : ∀ u, ∃ v, w u = DirectSum.of M (deg u) v) {i : ι} (v : M i) {u : U}
    (hu : deg u ≠ i) : w.repr (DirectSum.of M i v) u = 0 := by
  -- the coordinate at `u` of the part of degree `deg u`
  let π : (⨁ i, M i) →ₗ[F] ⨁ i, M i :=
    DirectSum.lof F ι M (deg u) ∘ₗ DirectSum.component F ι M (deg u)
  have h : (Finsupp.lapply u ∘ₗ w.repr.toLinearMap) ∘ₗ π = Finsupp.lapply u ∘ₗ w.repr.toLinearMap :=
    w.ext fun u' => by
      obtain ⟨x, hx⟩ := hd u'
      by_cases he : deg u' = deg u
      · have : π (w u') = w u' := by
          rw [hx]
          show DirectSum.lof F ι M (deg u) (DirectSum.of M (deg u') x (deg u)) = _
          rw [← he, DirectSum.of_eq_same]
          rfl
        rw [LinearMap.comp_apply, this]
      · have : π (w u') = 0 := by
          rw [hx]
          show DirectSum.lof F ι M (deg u) (DirectSum.of M (deg u') x (deg u)) = _
          rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm he), map_zero]
        rw [LinearMap.comp_apply, this, map_zero]
        have hne : u' ≠ u := fun h => he (congrArg deg h)
        simp [hne]
  have h0 : π (DirectSum.of M i v) = 0 := by
    show DirectSum.lof F ι M (deg u) (DirectSum.of M i v (deg u)) = _
    rw [DirectSum.of_eq_of_ne _ _ _ hu, map_zero]
  have := LinearMap.congr_fun h (DirectSum.of M i v)
  rw [LinearMap.comp_apply, h0, map_zero] at this
  exact this.symm

/-- A space with an injective map to the finitely supported functions, whose image is spanned by the
functions at the points of `S`, has a basis numbered by `S`. -/
theorem finrank_of_value {F X V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (l : V →ₗ[F] X →₀ F) (hl : Function.Injective l) (S : Set X)
    (h₁ : ∀ v, l v ∈ Finsupp.supported F F S) (h₂ : ∀ x ∈ S, ∃ v, l v = Finsupp.single x 1) :
    Module.finrank F V = Nat.card S := by
  have hr : LinearMap.range l = Finsupp.supported F F S := by
    refine le_antisymm (LinearMap.range_le_iff_comap.2 (Submodule.eq_top_iff'.2 h₁)) ?_
    rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact h₂ x hx
  exact Module.finrank_eq_nat_card_basis (.ofRepr ((LinearEquiv.ofInjective l hl).trans
    ((LinearEquiv.ofEq _ _ hr).trans (Finsupp.supportedEquivFinsupp S))))

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {F : Type w} [Field F]

/-- Bases of the homologies of all cables by sets of parallels with labels in `D`, which the
permutations in `G` permute, with a value in `X` for every orbit that does not change when parallels
are added. -/
structure ParallelBasis (A : Theory.{v} F 2) (T : Knot.Tube L)
    (G : ∀ k : (Fin m → ℕ) × (Fin m → ℕ), Subgroup (∀ i, Equiv.Perm (Fin (k.1 i) ⊕ Fin (k.2 i))))
    (D X : Type) where
  /-- The bases. -/
  basis (k : (Fin m → ℕ) × (Fin m → ℕ)) :
    Module.Basis (Finset (Strand k) × D) F (⨁ d, A.space (cable T k) d)
  /-- The bidegrees of their elements. -/
  degree (k : (Fin m → ℕ) × (Fin m → ℕ)) : Finset (Strand k) × D → ℤ × ℤ
  exists_of (k : (Fin m → ℕ) × (Fin m → ℕ)) (u : Finset (Strand k) × D) :
    ∃ v, basis k u = DirectSum.of (fun d => A.space (cable T k) d) (degree k u) v
  lmap_basis (k : (Fin m → ℕ) × (Fin m → ℕ)) (σ) : σ ∈ G k →
    ∀ f, IsStrandPermutation.InTheory A T σ f → ∀ u, DirectSum.lmap f (basis k u) =
      basis k (u.1.map (Equiv.sigmaCongrRight σ).toEmbedding, u.2)
  /-- The orbits. -/
  orbit (k : (Fin m → ℕ) × (Fin m → ℕ)) : Finset (Strand k) × D → X
  orbit_eq_iff (k : (Fin m → ℕ) × (Fin m → ℕ)) (u u' : Finset (Strand k) × D) :
    orbit k u = orbit k u' ↔
      ∃ σ ∈ G k, (u.1.map (Equiv.sigmaCongrRight σ).toEmbedding, u.2) = u'
  orbit_map (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) (u : Finset (Strand k) × D) :
    orbit (addPair k i) (u.1.map ⟨Strand.old i, Strand.old_injective⟩, u.2) = orbit k u

namespace ParallelBasis

variable {A : Theory.{v} F 2} {T : Knot.Tube L}
  {G : ∀ k : (Fin m → ℕ) × (Fin m → ℕ), Subgroup (∀ i, Equiv.Perm (Fin (k.1 i) ⊕ Fin (k.2 i)))}
  {D X : Type} (B : ParallelBasis A T G D X) {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- The maps of an annulus that is born along the `i`-th component extend the basis elements by
parallels outside the set. -/
def IsExtension (i : Fin m) (ψ : ∀ d : ℤ × ℤ, A.space (cable T k) d →ₗ[F]
      A.space (cable T (addPair k i)) (d + (0, 2 * (((2 : ℕ) : ℤ) - 1)))) : Prop :=
  ∀ u d v, B.basis k u = DirectSum.of (fun d => A.space (cable T k) d) d v →
    DirectSum.of (fun d => A.space (cable T (addPair k i)) d) _ (ψ d v) =
      B.basis (addPair k i) (u.1.map ⟨Strand.old i, Strand.old_injective⟩, u.2)

variable (k) in
/-- The coordinates of a class, added up over each orbit. -/
def total : (⨁ d, A.space (cable T k) d) →ₗ[F] X →₀ F :=
  Finsupp.lmapDomain F F (B.orbit k) ∘ₗ (B.basis k).repr.toLinearMap

theorem total_basis (u : Finset (Strand k) × D) :
    B.total k (B.basis k u) = Finsupp.single (B.orbit k u) 1 := by
  simp [total]

/-- The permutations keep the sums over the orbits. -/
theorem total_lmap {σ} (hσ : σ ∈ G k) {f : ∀ d, Module.End F (A.space (cable T k) d)}
    (hf : IsStrandPermutation.InTheory A T σ f) (x : ⨁ d, A.space (cable T k) d) :
    B.total k (DirectSum.lmap f x) = B.total k x := by
  refine LinearMap.congr_fun (f := B.total k ∘ₗ DirectSum.lmap f) (g := B.total k)
    ((B.basis k).ext fun u => ?_) x
  rw [LinearMap.comp_apply, B.lmap_basis k σ hσ f hf, total_basis, total_basis]
  exact congrArg (fun x => Finsupp.single x (1 : F)) ((B.orbit_eq_iff k _ _).2 ⟨σ, hσ, rfl⟩).symm

/-- The annuli keep the sums over the orbits. -/
theorem total_extension {i : Fin m} {ψ : ∀ d : ℤ × ℤ, A.space (cable T k) d →ₗ[F]
      A.space (cable T (addPair k i)) (d + (0, 2 * (((2 : ℕ) : ℤ) - 1)))} (hψ : B.IsExtension i ψ)
    (d : ℤ × ℤ) (v : A.space (cable T k) d) :
    B.total (addPair k i) (DirectSum.of (fun d => A.space (cable T (addPair k i)) d) _ (ψ d v)) =
      B.total k (DirectSum.of (fun d => A.space (cable T k) d) d v) := by
  let Ψ : (⨁ d, A.space (cable T k) d) →ₗ[F] ⨁ d, A.space (cable T (addPair k i)) d :=
    DirectSum.toModule F _ _ fun d => DirectSum.lof F _ (fun d => A.space (cable T (addPair k i)) d)
      (d + (0, 2 * (((2 : ℕ) : ℤ) - 1))) ∘ₗ ψ d
  have hΨ : ∀ d v, Ψ (DirectSum.of (fun d => A.space (cable T k) d) d v) =
      DirectSum.of (fun d => A.space (cable T (addPair k i)) d) _ (ψ d v) := fun d v =>
    DirectSum.toModule_lof (φ := fun d => DirectSum.lof F _
      (fun d => A.space (cable T (addPair k i)) d) (d + (0, 2 * (((2 : ℕ) : ℤ) - 1))) ∘ₗ ψ d) F d v
  rw [← hΨ]
  refine LinearMap.congr_fun (f := B.total (addPair k i) ∘ₗ Ψ) (g := B.total k)
    ((B.basis k).ext fun u => ?_) _
  obtain ⟨v, hv⟩ := B.exists_of k u
  rw [LinearMap.comp_apply, total_basis, ← B.orbit_map k i u, ← total_basis]
  exact congrArg _ ((congrArg Ψ hv).trans ((hΨ _ v).trans (hψ u _ v hv)))

/-- The coordinates of the image of a class under a permutation. -/
theorem repr_lmap {σ} (hσ : σ ∈ G k) {f : ∀ d, Module.End F (A.space (cable T k) d)}
    (hf : IsStrandPermutation.InTheory A T σ f) (x : ⨁ d, A.space (cable T k) d)
    (u : Finset (Strand k) × D) : (B.basis k).repr (DirectSum.lmap f x)
      (u.1.map (Equiv.sigmaCongrRight σ).toEmbedding, u.2) = (B.basis k).repr x u := by
  refine LinearMap.congr_fun (f := Finsupp.lapply
    (u.1.map (Equiv.sigmaCongrRight σ).toEmbedding, u.2) ∘ₗ
      (B.basis k).repr.toLinearMap ∘ₗ DirectSum.lmap f)
    (g := Finsupp.lapply u ∘ₗ (B.basis k).repr.toLinearMap) ((B.basis k).ext fun u' => ?_) x
  show (B.basis k).repr (DirectSum.lmap f (B.basis k u')) _ = (B.basis k).repr (B.basis k u') u
  rw [B.lmap_basis k σ hσ f hf, Module.Basis.repr_self, Module.Basis.repr_self]
  by_cases hu : u' = u
  · rw [hu, Finsupp.single_eq_same, Finsupp.single_eq_same]
  · have hne : (u.1.map (Equiv.sigmaCongrRight σ).toEmbedding, u.2) ≠
        (u'.1.map (Equiv.sigmaCongrRight σ).toEmbedding, u'.2) := fun e => hu
      (Prod.ext (Finset.map_injective _ (congrArg Prod.fst e).symm) (congrArg Prod.snd e).symm)
    rw [Finsupp.single_eq_of_ne (Ne.symm hu), Finsupp.single_eq_of_ne hne]

/-- A symmetric class is determined by the sums over the orbits. -/
theorem eq_zero_of_total [CharZero F] {x : ⨁ d, A.space (cable T k) d}
    (hx : ∀ σ ∈ G k, ∀ f, IsStrandPermutation.InTheory A T σ f → DirectSum.lmap f x = x)
    (h : B.total k x = 0) : x = 0 := by
  classical
  refine (B.basis k).repr.map_eq_zero_iff.1 (Finsupp.ext fun u => ?_)
  by_contra hu
  -- the coordinates are equal on the orbit of `u`
  have horb : ∀ u', B.orbit k u' = B.orbit k u → (B.basis k).repr x u' = (B.basis k).repr x u := by
    intro u' he
    obtain ⟨σ, hσ, rfl⟩ := (B.orbit_eq_iff k _ _).1 he
    obtain ⟨f, hf⟩ := StrandPermutationSanity.exists_inTheory (A := A) (T := T) σ
    rw [← B.repr_lmap hσ hf, hx σ hσ f hf]
  have h0 : B.total k x (B.orbit k u) = 0 := by rw [h, Finsupp.zero_apply]
  have hsum : B.total k x (B.orbit k u) =
      ∑ u' ∈ (B.basis k).repr x |>.support with B.orbit k u' = B.orbit k u,
        (B.basis k).repr x u := by
    show Finsupp.mapDomain (B.orbit k) ((B.basis k).repr x) (B.orbit k u) = _
    rw [Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u' _ => ?_
    rw [Finsupp.single_apply]
    split_ifs with he
    exacts [horb u' he, rfl]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_eq_zero, Nat.cast_eq_zero,
    Finset.card_eq_zero] at h0
  exact h0.elim (Finset.ne_empty_of_mem (a := u) (Finset.mem_filter.2
    ⟨Finsupp.mem_support_iff.2 hu, rfl⟩)) hu

include B in
/-- A permutation acts by one map. -/
theorem eq_of_inTheory {σ} (hσ : σ ∈ G k) {f g : ∀ d, Module.End F (A.space (cable T k) d)}
    (hf : IsStrandPermutation.InTheory A T σ f) (hg : IsStrandPermutation.InTheory A T σ g) :
    f = g := by
  refine funext fun d => LinearMap.ext fun v =>
    DirectSum.of_injective (β := fun d => A.space (cable T k) d) d ?_
  have h : DirectSum.lmap f = DirectSum.lmap g := (B.basis k).ext fun u => by
    rw [B.lmap_basis k σ hσ f hf, B.lmap_basis k σ hσ g hg]
  exact (DirectSum.lmap_lof f d v).symm.trans
    ((LinearMap.congr_fun h _).trans (DirectSum.lmap_lof g d v))

include B in
/-- Every class has an average, a symmetric class with the same sums over the orbits. -/
theorem exists_isAverage [CharZero F] {d d' : ℤ × ℤ} (h : d' = d) (x : A.space (cable T k) d) :
    ∃ y : A.space (cable T k) d', IsCablingDirectedSystem.IsAverage A T (G k) x y ∧
      ∀ σ ∈ G k, ∀ f, IsStrandPermutation.InTheory A T σ f → f d' y = y := by
  subst h
  have := Fintype.ofFinite (G k)
  choose f hf using fun σ : G k => StrandPermutationSanity.exists_inTheory (A := A) (T := T) σ.1
  have hcard : (Nat.card (G k) : F) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  refine ⟨(Nat.card (G k) : F)⁻¹ • ∑ σ, f σ d' x, ⟨f, hf, ?_⟩, fun τ hτ g hg => ?_⟩
  · rw [finsum_eq_sum_of_fintype, ← map_nsmul, ← map_sum]
    refine congrArg _ ?_
    rw [← Nat.cast_smul_eq_nsmul F, smul_smul, mul_inv_cancel₀ hcard, one_smul]
  · rw [map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft (⟨τ, hτ⟩ : G k)) _ _ fun σ => ?_
    have e : g * f σ = f (⟨τ, hτ⟩ * σ) := B.eq_of_inTheory ((⟨τ, hτ⟩ : G k) * σ).2 (hg.mul (hf σ))
      (hf _)
    exact LinearMap.congr_fun (congrFun e d') x

/-- An average has the same sums over the orbits. -/
theorem total_of_isAverage [CharZero F] {d d' : ℤ × ℤ} {x : A.space (cable T k) d}
    {y : A.space (cable T k) d'} (h : IsCablingDirectedSystem.IsAverage A T (G k) x y) :
    B.total k (DirectSum.of (fun d => A.space (cable T k) d) d' y) =
      B.total k (DirectSum.of (fun d => A.space (cable T k) d) d x) := by
  have := Fintype.ofFinite (G k)
  obtain ⟨f, hf, h⟩ := h
  have hterm : ∀ σ, B.total k (DirectSum.of (fun d => A.space (cable T k) d) d (f σ d x)) =
      B.total k (DirectSum.of (fun d => A.space (cable T k) d) d x) := fun σ =>
    (congrArg (B.total k) (DirectSum.lmap_lof (f σ) d x).symm).trans (B.total_lmap σ.2 (hf σ) _)
  have h' := congrArg (B.total k) h
  rw [finsum_eq_sum_of_fintype, map_nsmul, map_sum, Finset.sum_congr rfl fun σ _ => hterm σ,
    Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card] at h'
  exact smul_right_injective (X →₀ F) (Nat.card_pos (α := G k)).ne' h'

variable (k) in
/-- The sums of the coordinates of a symmetrised class over the orbits. -/
def value (p : ℤ × ℤ) : symmetrizedKhR.InTheory A T k (G k) p →ₗ[F] X →₀ F :=
  B.total k ∘ₗ DirectSum.lof F (ℤ × ℤ) (fun d => A.space (cable T k) d) _ ∘ₗ Submodule.subtype _

variable [CharZero F]

/-- They determine the class. -/
theorem value_injective (p : ℤ × ℤ) : Function.Injective (B.value k p) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => Subtype.ext ?_
  refine DirectSum.of_injective (β := fun d => A.space (cable T k) d) _ ?_
  rw [Submodule.coe_zero, map_zero]
  exact B.eq_zero_of_total (fun σ hσ f hf => (DirectSum.lmap_lof f _ v.1).trans
    (congrArg _ (v.2 σ hσ f hf))) hv

omit [CharZero F] in
/-- The orbits that occur in a bidegree. -/
theorem value_mem_supported (p : ℤ × ℤ) (v : symmetrizedKhR.InTheory A T k (G k) p) :
    B.value k p v ∈ Finsupp.supported F F (B.orbit k '' {u | B.degree k u = p}) := by
  show B.total k (DirectSum.of (fun d => A.space (cable T k) d) _ v.1) ∈ _
  rw [← (B.basis k).linearCombination_repr (DirectSum.of (fun d => A.space (cable T k) d) _ v.1),
    Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun u _ => ?_
  rw [map_smul, total_basis]
  by_cases hu : B.degree k u = p
  · exact Submodule.smul_mem _ _ (Finsupp.single_mem_supported F 1 ⟨u, hu, rfl⟩)
  · rw [repr_of_eq_zero (B.basis k) (B.exists_of k) _ hu, zero_smul]
    exact Submodule.zero_mem _

/-- Each of them is the value of a symmetrised class. -/
theorem exists_value_eq (p : ℤ × ℤ) {x : X} (hx : x ∈ B.orbit k '' {u | B.degree k u = p}) :
    ∃ v, B.value k p v = Finsupp.single x 1 := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv⟩ := B.exists_of k u
  obtain ⟨y, hy, h⟩ := B.exists_isAverage (Eq.symm hu) v
  exact ⟨⟨y, h⟩, (B.total_of_isAverage hy).trans
    ((congrArg (B.total k) hv.symm).trans (B.total_basis u))⟩

/-- The symmetrised homology of a cable has a basis of orbits. -/
theorem finrank_symmetrized (p : ℤ × ℤ) :
    Module.finrank F (symmetrizedKhR.InTheory A T k (G k) p) =
      Nat.card (B.orbit k '' {u | B.degree k u = p}) :=
  finrank_of_value (B.value k p) (B.value_injective p) _ (B.value_mem_supported p)
    fun _ hx => B.exists_value_eq p hx

variable {α : Fin m → ℤ}

/-- The sums of the coordinates of a class in the cabling directed system over the orbits. -/
abbrev systemValue (p : ℤ × ℤ) (c : Multiplicity α) : SystemPart A T G p c →ₗ[F] X →₀ F :=
  B.value c.1 (p + (0, ∑ i, ((c.1.1 i : ℤ) + c.1.2 i)))

/-- A class of a cable with a further pair of parallels has an average among the symmetrised
classes. -/
theorem exists_average_addPair (c : Multiplicity α) (i : Fin m) (p : ℤ × ℤ)
    (x : A.space (cable T (c.addPair i).1) (p + (0, ∑ j, ((c.1.1 j : ℤ) + c.1.2 j)) +
      (0, 2 * (((2 : ℕ) : ℤ) - 1)))) :
    ∃ y : SystemPart A T G p (c.addPair i),
      IsCablingDirectedSystem.IsAverage A T (G (c.addPair i).1) x y.1 ∧
      B.systemValue p (c.addPair i) y = B.total (c.addPair i).1
        (DirectSum.of (fun d => A.space (cable T (c.addPair i).1) d) _ x) := by
  obtain ⟨y, hy, h⟩ := B.exists_isAverage (degree_addPair p c i).symm x
  exact ⟨⟨y, h⟩, hy, B.total_of_isAverage hy⟩

/-- The sums that occur are the same or more for cables with further parallels. -/
theorem range_value_le (hψ : ∀ k i, ∃ ψ, IsPairInsertion.InTheory A T (c := k) i ψ ∧
      B.IsExtension i ψ) {c c' : Multiplicity α} (h : c ≤ c') (p : ℤ × ℤ) :
    LinearMap.range (B.systemValue p c) ≤ LinearMap.range (B.systemValue p c') := by
  induction h using Multiplicity.induction_addPair with
  | refl => exact le_rfl
  | step b i h ih =>
    refine ih.trans ?_
    rintro _ ⟨v, rfl⟩
    obtain ⟨ψ, -, hψ⟩ := hψ b.1 i
    obtain ⟨y, -, hy⟩ := B.exists_average_addPair b i p (ψ _ v.1)
    exact ⟨y, hy.trans (B.total_extension hψ _ v.1)⟩

/-- **There is a cabling directed system**, whose arrows keep the sums of coordinates over the
orbits. -/
theorem exists_isCablingDirectedSystem (hψ : ∀ k i, ∃ ψ,
      IsPairInsertion.InTheory A T (c := k) i ψ ∧ B.IsExtension i ψ) (α : Fin m → ℤ) :
    ∃ φ, IsCablingDirectedSystem.InTheory A T G α φ ∧
      ∀ p c c' h v, B.systemValue p c' (φ p c c' h v) = B.systemValue p c v := by
  have inj : ∀ p (c : Multiplicity α), Function.Injective (B.systemValue p c) := fun p c =>
    B.value_injective (k := c.1) _
  let e (c : Multiplicity α) (p : ℤ × ℤ) := LinearEquiv.ofInjective _ (inj p c)
  let φ (p : ℤ × ℤ) (c c' : Multiplicity α) (h : c ≤ c') :
      SystemPart A T G p c →ₗ[F] SystemPart A T G p c' :=
    (e c' p).symm.toLinearMap ∘ₗ Submodule.inclusion (B.range_value_le hψ h p) ∘ₗ
      (e c p).toLinearMap
  have hφ : ∀ p c c' h v, B.systemValue p c' (φ p c c' h v) = B.systemValue p c v :=
    fun p c c' h v => congrArg Subtype.val ((e c' p).apply_symm_apply
      (Submodule.inclusion (B.range_value_le hψ h p) (e c p v)))
  refine ⟨φ, ⟨fun p => ⟨fun c v => inj p c (hφ p c c le_rfl v), fun c c' c'' h h' v =>
    inj p _ ?_⟩, fun k i h => ?_⟩, hφ⟩
  · exact (hφ p _ _ h' _).trans ((hφ p _ _ h v).trans (hφ p _ _ (h.trans h') v).symm)
  · obtain ⟨ψ, h₁, h₂⟩ := hψ k.1 i
    refine ⟨ψ, h₁, fun p v => ?_⟩
    obtain ⟨y, hy, hv⟩ := B.exists_average_addPair k i p (ψ _ v.1)
    have : φ p k (k.addPair i) h v = y := inj p _
      ((hφ p _ _ h v).trans ((hv.trans (B.total_extension h₂ _ v.1)).symm))
    rw [this]
    exact hy

section Unique

variable (hψ : ∀ k i ψ, IsPairInsertion.InTheory A T (c := k) i ψ → B.IsExtension i ψ)
  {φ : ∀ (p : ℤ × ℤ) (c c' : Multiplicity α), c ≤ c' →
    SystemPart A T G p c →ₗ[F] SystemPart A T G p c'}
  (hφ : IsCablingDirectedSystem.InTheory A T G α φ)

include hψ hφ

/-- If all dotted annuli extend the basis elements, the arrows of every system keep the sums over
the orbits. -/
theorem value_map (p : ℤ × ℤ) {c c' : Multiplicity α} (h : c ≤ c')
    (v : SystemPart A T G p c) : B.systemValue p c' (φ p c c' h v) = B.systemValue p c v := by
  have := hφ.1 p
  induction h using Multiplicity.induction_addPair with
  | refl => exact congrArg _ (DirectedSystem.map_self (f := fun c c' h => φ p c c' h) v)
  | step b i h ih =>
    obtain ⟨ψ, h₁, h₂⟩ := hφ.2 b i (b.le_addPair i)
    refine (congrArg _ (DirectedSystem.map_map (f := fun c c' h => φ p c c' h) h (b.le_addPair i)
      v).symm).trans (Eq.trans ?_ ih)
    exact (B.total_of_isAverage (h₂ p (φ p c b h v))).trans
      (B.total_extension (hψ _ _ _ h₁) _ (φ p c b h v).1)

/-- The colimit of the system has a basis of orbits. -/
theorem finrank_directLimit (p : ℤ × ℤ) :
    Module.finrank F (Module.DirectLimit (fun c => SystemPart A T G p c) (φ p)) =
      Nat.card (⋃ c : Multiplicity α, B.orbit c.1 '' {u | B.degree c.1 u =
        p + (0, ∑ i, ((c.1.1 i : ℤ) + c.1.2 i))} : Set X) := by
  have := hφ.1 p
  have : Nonempty (Multiplicity α) := ⟨⟨(fun i => (α i).toNat, fun i => (-α i).toNat), fun i => by
    dsimp only
    omega⟩⟩
  have : IsDirectedOrder (Multiplicity α) := ⟨fun c c' => ⟨⟨c.1 ⊔ c'.1, fun i => by
    have := c.2 i
    have := c'.2 i
    simp only [Prod.fst_sup, Prod.snd_sup, Pi.sup_apply]
    omega⟩, show c.1 ≤ c.1 ⊔ c'.1 from le_sup_left, show c'.1 ≤ c.1 ⊔ c'.1 from le_sup_right⟩⟩
  refine finrank_of_value (Module.DirectLimit.lift F _ _ (φ p) (fun c => B.systemValue p c)
    fun c c' h v => B.value_map hψ hφ p h v)
    (Module.DirectLimit.lift_injective _ _ fun c => B.value_injective (k := c.1) _) _
    (fun z => ?_) ?_
  · induction z using Module.DirectLimit.induction_on with
    | ih c v =>
      rw [Module.DirectLimit.lift_of]
      exact Finsupp.supported_mono (Set.subset_iUnion _ c) (B.value_mem_supported _ v)
  · intro x hx
    obtain ⟨c, hc⟩ := Set.mem_iUnion.1 hx
    obtain ⟨v, hv⟩ := B.exists_value_eq _ hc
    exact ⟨Module.DirectLimit.of F _ _ _ c v, (Module.DirectLimit.lift_of _ _ _).trans hv⟩

end Unique

/-- If all dotted annuli extend the basis elements there is exactly one system. -/
theorem existsUnique_isCablingDirectedSystem
    (hex : ∀ k i, ∃ ψ, IsPairInsertion.InTheory A T (c := k) i ψ)
    (hψ : ∀ k i ψ, IsPairInsertion.InTheory A T (c := k) i ψ → B.IsExtension i ψ)
    (α : Fin m → ℤ) : ∃! φ, IsCablingDirectedSystem.InTheory A T G α φ := by
  obtain ⟨φ, hφ, h⟩ := B.exists_isCablingDirectedSystem
    (fun k i => (hex k i).imp fun ψ h => ⟨h, hψ k i ψ h⟩) α
  refine ⟨φ, hφ, fun φ' hφ' => ?_⟩
  funext p c c' hc
  exact LinearMap.ext fun v => B.value_injective (k := c'.1) _
    ((B.value_map hψ hφ' p hc v).trans (h p c c' hc v).symm)

end ParallelBasis

end Lasagna

end
