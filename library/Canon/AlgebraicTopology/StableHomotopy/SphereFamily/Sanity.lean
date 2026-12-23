import Canon.AlgebraicTopology.StableHomotopy.MadsenTillmann.Sanity
import Canon.AlgebraicTopology.StableHomotopy.StableMadsenTillmann
import Canon.Lemmas.FurtherNotions.RotationSymmetry.Sphere
import Canon.Lemmas.StableHomotopy.ReflectionBase
import Canon.Lemmas.StableHomotopy.SphereFamilyNull
import Canon.Lemmas.StableHomotopy.TowerComparison
import Canon.Lemmas.SymmetryType.Tower
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Tests for the universal family of spheres

The collapse map `GSpectrum.sphereFamily` is tested on its values: the class of an aligned point
`((e, s), B, w)`, `w = a b₀ + w'`, goes to the class of
`((e, s), (b₁, …, b_n), w - √(1 - |w|²) b₀)`, a vector of square length `1 - 2 a √(1 - |w|²)`, so
that exactly the points with `a = 0` or `|w| = 1` go to the base point. Every point is taken to an
aligned one by an element of `Γ'`, and the value is this class whichever element is used. The source
`Σⁿ (BΓ'^β)₊` of the collapse map is tested by itself: its spaces are the Thom spaces of the trivial
bundles `ℝ^{q+n}` over the orbit spaces of `EΓ' × {±1} × V_{n+1}(ℝ^{q+n})` under the free action of
`Γ'`, its structure maps add the suspension coordinate, and `-1` exchanges the two sheets. The
hypotheses `IsSphereQuotient` are tested too: they make `Γ` the stabiliser of the first basis vector
in `Γ'`, so that `Γ` acts freely on `EΓ' × {±1}`, and they exclude a group with a factor that `ι`
sends to `1`. In the target, the vectors are orthogonal to the frames (at the level `0` they are
zero, the bundle `Q_0` having rank zero), two points of the open disc bundle have the same class
exactly when one element of `Γ`, and only one, takes the first to the second, and the spectrum
`Σⁿ MTH_n^β` formed with the universal bundle of `Γ` itself lies in it, equivariantly. Without the
involutions the collapse map is that of the family `BH_n → BH_{n+1}` for the kernels `H_n` and
`H_{n+1}` of the signs, from `Σⁿ (BH_{n+1})₊` to `Σⁿ MTH_n`. The examples are the family of
`0`-spheres `O(1) / O(0)` over `BO(1)`, the universal double cover, for which two values are
computed, and the families of spheres of the towers of extended symmetry groups, which exist in
every dimension: the family of circles `O(2) / O(1)` over `BO(2)` is one of them. In a tower the
collapse map, followed by the stabilisation map `Σᵐ MTH_m^β → Σᵐ⁺¹ MTH_{m+1}^β`, is the zero class
of maps of Borel `ℤ/2`-spectra: the family of spheres bounds the family of discs.
-/

namespace GSpectrum.SphereFamilySanity

open Matrix StiefelThom CategoryTheory
open scoped unitInterval

section General

variable {Γ Γ' : Type} [Group Γ] [TopologicalSpace Γ] [Group Γ'] [TopologicalSpace Γ']
  [IsTopologicalGroup Γ'] [CompactSpace Γ'] {n : ℕ}
  (ρ : Γ →ₜ* ℤˣ × orthogonalGroup (Fin n) ℝ) (ρ' : Γ' →ₜ* ℤˣ × orthogonalGroup (Fin (n + 1)) ℝ)
  (ι : Γ →ₜ* Γ') (H : IsSphereQuotient ι.toMonoidHom (rotation ρ) (rotation ρ'))
  (hε : ∀ γ, (ρ' (ι γ)).1 = (ρ γ).1)
  (hsgn : Function.Surjective fun g => (ρ' g).1)

/-- A point of the Thom space is the base point exactly when its vector has length one. -/
theorem mk_eq_base_iff {Λ : Type} [Group Λ] {P : Type} [MulAction Λ P] {c : Bool} {q m k : ℕ}
    (τ : Λ →* orthogonalGroup (Fin k) ℝ) (x : Disc P c q m k) :
    Space.mk τ x = Space.base τ ↔ x.1.2.2 ⬝ᵥ x.1.2.2 = 1 := by
  refine ⟨fun h => ?_, Space.mk_eq_base⟩
  rcases Quotient.exact h with h' | ⟨γ, h'⟩
  · exact h'.1
  · exact absurd h' (by simp)

/-- The collapse map preserves the base points. -/
theorem sphereFamily_app_base (q : ℕ) :
    (sphereFamily ρ ρ' ι H hε hsgn).hom.app q (Space.base _) = Space.base _ :=
  rfl

/-- The value of the collapse map on the class of an aligned point `((e, s), B, w)`: the class of
the point with the same `(e, s)`, the frame `(b₁, …, b_n)` and the vector
`w - √(1 - |w|²) b₀`. -/
theorem sphereFamily_app_mk (q : ℕ)
    {x : Disc (ReflectionJoin (sign ρ') (MonoidHom.id Γ')) false q n (n + 1)}
    (hx : Disc.IsAligned x) :
    ∃ y : Disc (ReflectionJoin (sign ρ) ι.toMonoidHom) true q n n,
      (sphereFamily ρ ρ' ι H hε hsgn).hom.app q (Space.mk _ x) = Space.mk _ y ∧
        y.1.1 = x.1.1 ∧ (∀ i j, y.1.2.1 i j = x.1.2.1 i j.succ) ∧
          ∀ i, y.1.2.2 i = x.1.2.2 i - √(1 - x.1.2.2 ⬝ᵥ x.1.2.2) * x.1.2.1 i 0 :=
  ⟨_, sphereFun_mk H (ReflectionJoin.restrict_smul hε) hx, rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- The value of the collapse map on the class of any point `x`, computed with any element `g`
of `Γ'` that takes `x` to an aligned point `g • x = ((e, s), B, w)`: the class of
`((e, s), (b₁, …, b_n), w - √(1 - |w|²) b₀)`. No element `g` is preferred: the class is the same
for all of them. -/
theorem sphereFamily_app_mk_of_isAligned_smul (q : ℕ)
    (x : Disc (ReflectionJoin (sign ρ') (MonoidHom.id Γ')) false q n (n + 1)) (g : Γ')
    (hg : Disc.IsAligned (Disc.smul (rotation ρ') g x)) :
    ∃ y : Disc (ReflectionJoin (sign ρ) ι.toMonoidHom) true q n n,
      (sphereFamily ρ ρ' ι H hε hsgn).hom.app q (Space.mk _ x) = Space.mk _ y ∧
        y.1.1 = (Disc.smul (rotation ρ') g x).1.1 ∧
        (∀ i j, y.1.2.1 i j = (Disc.smul (rotation ρ') g x).1.2.1 i j.succ) ∧
          ∀ i, y.1.2.2 i = (Disc.smul (rotation ρ') g x).1.2.2 i -
            √(1 - (Disc.smul (rotation ρ') g x).1.2.2 ⬝ᵥ (Disc.smul (rotation ρ') g x).1.2.2) *
              (Disc.smul (rotation ρ') g x).1.2.1 i 0 := by
  obtain ⟨y, h1, h2⟩ := sphereFamily_app_mk ρ ρ' ι H hε hsgn q hg
  exact ⟨y, (congrArg ((sphereFamily ρ ρ' ι H hε hsgn).hom.app q) (Space.mk_smul g x).symm).trans h1,
    h2⟩

/-- The square length of the vector of the value at an aligned point `((e, s), B, w)` with
`w = a b₀ + w'` is `1 - 2 a √(1 - |w|²)`. -/
theorem sphereFamily_app_mk_dotProduct (q : ℕ)
    {x : Disc (ReflectionJoin (sign ρ') (MonoidHom.id Γ')) false q n (n + 1)}
    (hx : Disc.IsAligned x) :
    ∃ y : Disc (ReflectionJoin (sign ρ) ι.toMonoidHom) true q n n,
      (sphereFamily ρ ρ' ι H hε hsgn).hom.app q (Space.mk _ x) = Space.mk _ y ∧
        y.1.2.2 ⬝ᵥ y.1.2.2 = 1 - 2 * √(1 - x.1.2.2 ⬝ᵥ x.1.2.2) * (x.1.2.1ᵀ *ᵥ x.1.2.2) 0 :=
  ⟨_, sphereFun_mk H (ReflectionJoin.restrict_smul hε) hx, Disc.collapse_dotProduct _ ⟨x, hx⟩⟩

/-- The class of an aligned point `((e, s), B, w)`, `w = a b₀ + w'`, goes to the base point exactly
when `a = 0` or `|w| = 1`: the collapse map is not constant on the open half of the tube around
the sphere. -/
theorem sphereFamily_app_mk_eq_base_iff (q : ℕ)
    {x : Disc (ReflectionJoin (sign ρ') (MonoidHom.id Γ')) false q n (n + 1)}
    (hx : Disc.IsAligned x) :
    (sphereFamily ρ ρ' ι H hε hsgn).hom.app q (Space.mk _ x) = Space.base _ ↔
      (x.1.2.1ᵀ *ᵥ x.1.2.2) 0 = 0 ∨ x.1.2.2 ⬝ᵥ x.1.2.2 = 1 := by
  have h1 : (sphereFamily ρ ρ' ι H hε hsgn).hom.app q (Space.mk _ x) =
      Space.mk _ (Disc.collapse (ReflectionJoin.restrict (sign ρ') (sign ρ) ι.toMonoidHom)
        ⟨x, hx⟩) := sphereFun_mk H (ReflectionJoin.restrict_smul hε) hx
  rw [h1]
  refine (mk_eq_base_iff (rotation ρ) _).trans ?_
  rw [Disc.collapse_dotProduct]
  have hw : x.1.2.2 ⬝ᵥ x.1.2.2 ≤ 1 := x.2.2.2
  constructor
  · intro h
    have h2 : √(1 - x.1.2.2 ⬝ᵥ x.1.2.2) * Disc.coef x 0 = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · right
      have := (Real.sqrt_eq_zero (sub_nonneg.2 hw)).1 h3
      linarith
    · exact Or.inl h3
  · rintro (h | h)
    · have : Disc.coef x 0 = 0 := h
      rw [this]
      ring
    · rw [h]
      simp

/-- The collapse map commutes with the involutions: the one of the source translates the factor
`{±1}` of `EΓ' × {±1}`, and so does the one of the target. -/
theorem sphereFamily_app_act (q : ℕ) (g : ℤˣ)
    (x : (reflectionSpectrum (sign ρ') (rotation ρ') (MonoidHom.id Γ') false n).space q) :
    (sphereFamily ρ ρ' ι H hε hsgn).hom.app q
        ((reflectionSpectrum (sign ρ') (rotation ρ') (MonoidHom.id Γ') false n).act q g x) =
      (madsenTillmannSuspensionIn ρ ι).act q g ((sphereFamily ρ ρ' ι H hε hsgn).hom.app q x) :=
  (sphereFamily ρ ρ' ι H hε hsgn).hom_act q g x

omit [IsTopologicalGroup Γ'] [CompactSpace Γ'] in
include H in
/-- For a sphere quotient the group `Γ` is the stabiliser of the first basis vector in `Γ'`: an
element `g` of `Γ'` is the image under `ι` of an element of `Γ` exactly when its rotation fixes
`e₀`, and then of exactly one. -/
theorem existsUnique_map_eq_iff (g : Γ') :
    (∃! γ, ι γ = g) ↔ ((ρ' g).2 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 0 0 = 1 := by
  constructor
  · rintro ⟨γ, rfl, -⟩
    exact (congrFun (congrFun (H.map_eq γ) 0) 0).trans (StiefelThom.succDiag_zero_zero _)
  · intro hg
    obtain ⟨γ, hγ⟩ := H.mem_range g hg
    exact ⟨γ, hγ, fun δ hδ => H.injective (hδ.trans hγ.symm)⟩

omit [IsTopologicalGroup Γ'] [CompactSpace Γ'] in
include H in
/-- The group `Γ` acts freely on `EΓ' × {±1}`, on which it acts through `ι`: the base of the
target of the collapse map is the orbit space of a free action of `Γ` itself, a model of the
classifying space of the kernel `H_n` of its sign, and not that of a quotient of `Γ`. -/
theorem eq_one_of_smul_eq (γ : Γ) (p : ReflectionJoin (sign ρ) ι.toMonoidHom) (h : γ • p = p) :
    γ = 1 := by
  have h1 : ι.toMonoidHom γ • p.1 = p.1 := congrArg Prod.fst h
  exact H.injective ((MilnorJoin.eq_one_of_smul_eq h1).trans (map_one ι.toMonoidHom).symm)

/-- A homomorphism that factors through the projection of a product `Λ × K` with a non-trivial
group `K` is no sphere quotient, whatever the representations: the factor `K` would act trivially
on the universal bundle, and the orbit space would be a classifying space of the image only. -/
theorem not_isSphereQuotient_comp_fst {Λ Λ' K : Type} [Group Λ] [Group Λ'] [Group K]
    [Nontrivial K] {m : ℕ} (φ : Λ →* Λ') (τ : Λ × K →* orthogonalGroup (Fin m) ℝ)
    (τ' : Λ' →* orthogonalGroup (Fin (m + 1)) ℝ) :
    ¬ IsSphereQuotient (φ.comp (MonoidHom.fst Λ K)) τ τ' := by
  intro h
  obtain ⟨k, hk⟩ := exists_ne (1 : K)
  have h1 : ((1 : Λ), k) = ((1 : Λ), (1 : K)) := h.injective rfl
  exact hk (congrArg Prod.snd h1)

end General

/-! ### The universal double cover: the family of `0`-spheres `O(1) / O(0)` over `BO(1)` -/

section DoubleCover

/-- The orthogonal group `O(m)` is compact: it is closed in the space of matrices and its entries
lie in `[-1, 1]`. -/
theorem compactSpace_orthogonalGroup (m : ℕ) : CompactSpace (orthogonalGroup (Fin m) ℝ) := by
  refine isCompact_iff_compactSpace.mp (IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    isClosed_unitary fun A hA i _ j _ => ?_)
  have := entry_norm_bound_of_unitary hA i j
  exact abs_le.mp (by simpa only [Real.norm_eq_abs] using this)

/-- The group `{±1} × O(1)` is compact. -/
theorem compactSpace_prod_orthogonalGroup_one :
    CompactSpace (ℤˣ × orthogonalGroup (Fin 1) ℝ) :=
  haveI := compactSpace_orthogonalGroup 1
  inferInstance

/-- The homomorphism `{±1} × O(0) → {±1} × O(1)`, `(s, A) ↦ (s, 1)`, the identity on the signs
and the embedding `A ↦ diag(1, A)` on the orthogonal groups. -/
def inclZero : ℤˣ × orthogonalGroup (Fin 0) ℝ →ₜ* ℤˣ × orthogonalGroup (Fin 1) ℝ where
  toFun g := (g.1, 1)
  map_one' := rfl
  map_mul' _ _ := Prod.ext rfl (one_mul 1).symm
  continuous_toFun := continuous_fst.prodMk continuous_const

/-- The quotient of `{±1} × O(1)` by `{±1} × O(0)` is the unit sphere of `ℝ¹`, two points. -/
theorem isSphereQuotient_inclZero :
    IsSphereQuotient inclZero.toMonoidHom
      (rotation (ContinuousMonoidHom.id (ℤˣ × orthogonalGroup (Fin 0) ℝ)))
      (rotation (ContinuousMonoidHom.id (ℤˣ × orthogonalGroup (Fin 1) ℝ))) := by
  refine ⟨fun γ => ?_, fun c => ?_, fun g hg => ?_, fun a b h => ?_⟩
  · ext i j
    rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j, StiefelThom.succDiag_zero_zero]
    rfl
  · rcases le_total 0 (c 0) with h | h
    · refine ⟨1, ?_, fun j => j.elim0⟩
      have : ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ c) 0 = c 0 := by rw [Matrix.one_mulVec]
      exact this.symm ▸ h
    · refine ⟨(1, -1), ?_, fun j => j.elim0⟩
      have : ((-1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ c) 0 = -c 0 := by
        rw [Matrix.neg_mulVec, Matrix.one_mulVec]
        rfl
      exact this.symm ▸ neg_nonneg.2 h
  · refine ⟨(g.1, 1), Prod.ext rfl (Subtype.ext ?_)⟩
    ext i j
    rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
    exact (Matrix.one_apply_eq (0 : Fin 1)).trans hg.symm
  · have h1 : (inclZero a).1 = (inclZero b).1 := congrArg Prod.fst h
    exact Prod.ext h1 (Subsingleton.elim _ _)

/-- The group `{±1} × O(0) × {±1}`, mapped to `{±1} × O(1)` through its first two factors, is no
sphere quotient, although its image is the stabiliser of the first basis vector and the three
other conditions hold: the last factor `{±1}` goes to `1`, and the Thom spectrum over the orbit
space of this group would be that of its image `{±1} × O(0)`. -/
theorem not_isSphereQuotient_inclZero_comp_fst :
    ¬ IsSphereQuotient
      (inclZero.toMonoidHom.comp (MonoidHom.fst (ℤˣ × orthogonalGroup (Fin 0) ℝ) ℤˣ))
      ((rotation (ContinuousMonoidHom.id (ℤˣ × orthogonalGroup (Fin 0) ℝ))).comp
        (MonoidHom.fst (ℤˣ × orthogonalGroup (Fin 0) ℝ) ℤˣ))
      (rotation (ContinuousMonoidHom.id (ℤˣ × orthogonalGroup (Fin 1) ℝ))) :=
  haveI : Nontrivial ℤˣ := ⟨⟨1, -1, by decide⟩⟩
  not_isSphereQuotient_comp_fst _ _ _

/-- The Pontryagin–Thom collapse of the universal double cover `EO(1) → BO(1)`, the universal
family of `0`-spheres, with the involutions of the extensions by `{±1}`. -/
noncomputable def doubleCover :
    reflectionSpectrum (sign (ContinuousMonoidHom.id (ℤˣ × orthogonalGroup (Fin 1) ℝ)))
        (rotation (ContinuousMonoidHom.id (ℤˣ × orthogonalGroup (Fin 1) ℝ)))
        (MonoidHom.id (ℤˣ × orthogonalGroup (Fin 1) ℝ)) false 0 ⟶
      madsenTillmannSuspensionIn (ContinuousMonoidHom.id (ℤˣ × orthogonalGroup (Fin 0) ℝ))
        inclZero :=
  haveI := compactSpace_prod_orthogonalGroup_one
  sphereFamily (ContinuousMonoidHom.id (ℤˣ × orthogonalGroup (Fin 0) ℝ))
    (ContinuousMonoidHom.id (ℤˣ × orthogonalGroup (Fin 1) ℝ)) inclZero isSphereQuotient_inclZero
    (fun _ => rfl) fun ε => ⟨(ε, 1), rfl⟩

/-- The point `((e, s), b₀, r b₀)` over the unit vector `b₀ = b` of `ℝ¹`, for `b = ±1`, in the
disc bundle of the trivial line bundle over `E × {±1} × V₁(ℝ¹)`. -/
def sourcePoint (e : MilnorJoin (ℤˣ × orthogonalGroup (Fin 1) ℝ)) (s : ℤˣ) (b r : ℝ)
    (hb : b * b = 1) (hr : r * r ≤ 1) :
    Disc (ReflectionJoin (sign (ContinuousMonoidHom.id (ℤˣ × orthogonalGroup (Fin 1) ℝ)))
      (MonoidHom.id (ℤˣ × orthogonalGroup (Fin 1) ℝ))) false 1 0 1 :=
  ⟨((e, s), Matrix.of fun _ _ => b, fun _ => r * b), by
    refine ⟨?_, fun h => absurd h (by simp), ?_⟩
    · ext i j
      rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
      simp [Matrix.mul_apply, hb]
    · simp only [dotProduct, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
        Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      nlinarith⟩

/-- The point `((e, s), ∅, t)` of the disc bundle of the line bundle over `E × {±1} × V₀(ℝ¹)`. -/
def targetPoint (e : MilnorJoin (ℤˣ × orthogonalGroup (Fin 1) ℝ)) (s : ℤˣ) (t : ℝ)
    (ht : t * t ≤ 1) :
    Disc (ReflectionJoin (sign (ContinuousMonoidHom.id (ℤˣ × orthogonalGroup (Fin 0) ℝ)))
      inclZero.toMonoidHom) true 1 0 0 :=
  ⟨((e, s), Matrix.of fun _ j => j.elim0, fun _ => t), by
    refine ⟨Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _, ?_⟩
    simpa only [dotProduct, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero] using ht⟩

/-- The collapse of the double cover on the sheet of the unit vector `b₀ = b`: the point at the
height `r ≥ 0`, with vector `r b`, goes to the point with vector `b (r - √(1 - r²))`. -/
theorem doubleCover_app_sourcePoint (e : MilnorJoin (ℤˣ × orthogonalGroup (Fin 1) ℝ)) (s : ℤˣ)
    (b r : ℝ) (hb : b * b = 1) (h0 : 0 ≤ r) (hr : r * r ≤ 1)
    (ht : (b * (r - √(1 - r * r))) * (b * (r - √(1 - r * r))) ≤ 1) :
    doubleCover.hom.app 1 (Space.mk _ (sourcePoint e s b r hb hr)) =
      Space.mk _ (targetPoint e s (b * (r - √(1 - r * r))) ht) := by
  have hx : Disc.IsAligned (sourcePoint e s b r hb hr) := by
    refine ⟨?_, fun j => j.elim0⟩
    change 0 ≤ ((Matrix.of fun _ _ => b : Matrix (Fin 1 ⊕ Fin 0) (Fin 1) ℝ)ᵀ *ᵥ
      fun _ => r * b) 0
    have h : b * (r * b) = r := by rw [mul_comm r b, ← mul_assoc, hb, one_mul]
    simpa [Matrix.mulVec, dotProduct, h] using h0
  refine (sphereFun_mk isSphereQuotient_inclZero (ReflectionJoin.restrict_smul fun _ => rfl)
    hx).trans (congrArg (Space.mk _) (Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))))
  · ext i j
    exact j.elim0
  · funext i
    change r * b - √(1 - (fun _ => r * b : Fin 1 ⊕ Fin 0 → ℝ) ⬝ᵥ fun _ => r * b) * b =
      b * (r - √(1 - r * r))
    have h : r * b * (r * b) = r * r := by rw [mul_mul_mul_comm, hb, mul_one]
    simp only [dotProduct, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero, h]
    ring

/-- A point of the other sheet, written over the unit vector `b₀ = 1` with a vector `r b₀`,
`r ≤ 0`: its class is that of the point at the height `-r` over `b₀ = -1`, with `e` moved by the
reflection `(1, -1)` of `{±1} × O(1)`, and it goes to the point with vector `r + √(1 - r²)` over
the moved point of `E`. The two sheets of the double cover land over different points. -/
theorem doubleCover_app_sourcePoint_of_nonpos (e : MilnorJoin (ℤˣ × orthogonalGroup (Fin 1) ℝ))
    (s : ℤˣ) (r : ℝ) (h0 : r ≤ 0) (hr : r * r ≤ 1)
    (ht : (r + √(1 - r * r)) * (r + √(1 - r * r)) ≤ 1) :
    doubleCover.hom.app 1 (Space.mk _ (sourcePoint e s 1 r (one_mul 1) hr)) =
      Space.mk _ (targetPoint (((1, -1) : ℤˣ × orthogonalGroup (Fin 1) ℝ) • e) s
        (r + √(1 - r * r)) ht) := by
  have hb : (-1 : ℝ) * -1 = 1 := by norm_num
  have hr' : -r * -r ≤ 1 := by rwa [neg_mul_neg]
  have e1 : Disc.smul (rotation (ContinuousMonoidHom.id (ℤˣ × orthogonalGroup (Fin 1) ℝ)))
      ((1, -1) : ℤˣ × orthogonalGroup (Fin 1) ℝ) (sourcePoint e s 1 r (one_mul 1) hr) =
        sourcePoint (((1, -1) : ℤˣ × orthogonalGroup (Fin 1) ℝ) • e) s (-1) (-r) hb hr' := by
    refine Subtype.ext (Prod.ext (Prod.ext rfl (one_mul s)) (Prod.ext ?_ ?_))
    · ext i j
      rw [Fin.fin_one_eq_zero j]
      change ((Matrix.of fun _ _ => (1 : ℝ) : Matrix (Fin 1 ⊕ Fin 0) (Fin 1) ℝ) *
        (-1 : Matrix (Fin 1) (Fin 1) ℝ)) i 0 = -1
      simp [Matrix.mul_apply]
    · funext i
      change r * 1 = -r * -1
      ring
  have e2 := doubleCover_app_sourcePoint (((1, -1) : ℤˣ × orthogonalGroup (Fin 1) ℝ) • e) s (-1)
    (-r) hb (neg_nonneg.2 h0) hr' (by
      have h : -1 * (-r - √(1 - -r * -r)) = r + √(1 - r * r) := by rw [neg_mul_neg]; ring
      rw [h]
      exact ht)
  rw [← Space.mk_smul ((1, -1) : ℤˣ × orthogonalGroup (Fin 1) ℝ), e1, e2]
  refine congrArg (Space.mk _) (Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_)))
  funext i
  change -1 * (-r - √(1 - -r * -r)) = r + √(1 - r * r)
  rw [neg_mul_neg]
  ring

/-- The point at the height `3 / 5` on the sheet of `b₀ = 1` goes to the point with the vector
`-1 / 5`: inside the unit sphere, at distance `1 / 5` from it. -/
theorem doubleCover_app_three_fifths (e : MilnorJoin (ℤˣ × orthogonalGroup (Fin 1) ℝ)) (s : ℤˣ) :
    doubleCover.hom.app 1 (Space.mk _ (sourcePoint e s 1 (3 / 5) (one_mul 1) (by norm_num))) =
      Space.mk _ (targetPoint e s (-1 / 5) (by norm_num)) := by
  have h : √(1 - (3 / 5 : ℝ) * (3 / 5)) = 4 / 5 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
    norm_num
  have ht : (1 * ((3 / 5 : ℝ) - √(1 - 3 / 5 * (3 / 5)))) *
      (1 * ((3 / 5 : ℝ) - √(1 - 3 / 5 * (3 / 5)))) ≤ 1 := by
    rw [h]
    norm_num
  rw [doubleCover_app_sourcePoint e s 1 (3 / 5) (one_mul 1) (by norm_num) (by norm_num) ht]
  refine congrArg (Space.mk _) (Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_)))
  funext i
  change 1 * ((3 / 5 : ℝ) - √(1 - 3 / 5 * (3 / 5))) = -1 / 5
  rw [h]
  norm_num

/-- The point at the height `4 / 5` on the sheet of `b₀ = 1` goes to the point with the vector
`1 / 5`: outside the unit sphere, at distance `1 / 5` from it. -/
theorem doubleCover_app_four_fifths (e : MilnorJoin (ℤˣ × orthogonalGroup (Fin 1) ℝ)) (s : ℤˣ) :
    doubleCover.hom.app 1 (Space.mk _ (sourcePoint e s 1 (4 / 5) (one_mul 1) (by norm_num))) =
      Space.mk _ (targetPoint e s (1 / 5) (by norm_num)) := by
  have h : √(1 - (4 / 5 : ℝ) * (4 / 5)) = 3 / 5 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
    norm_num
  have ht : (1 * ((4 / 5 : ℝ) - √(1 - 4 / 5 * (4 / 5)))) *
      (1 * ((4 / 5 : ℝ) - √(1 - 4 / 5 * (4 / 5)))) ≤ 1 := by
    rw [h]
    norm_num
  rw [doubleCover_app_sourcePoint e s 1 (4 / 5) (one_mul 1) (by norm_num) (by norm_num) ht]
  refine congrArg (Space.mk _) (Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_)))
  funext i
  change 1 * ((4 / 5 : ℝ) - √(1 - 4 / 5 * (4 / 5))) = 1 / 5
  rw [h]
  norm_num

/-- The collapse of the double cover is not the constant map: the point at the height `3 / 5`
does not go to the base point. -/
theorem doubleCover_app_three_fifths_ne_base (e : MilnorJoin (ℤˣ × orthogonalGroup (Fin 1) ℝ))
    (s : ℤˣ) :
    doubleCover.hom.app 1 (Space.mk _ (sourcePoint e s 1 (3 / 5) (one_mul 1) (by norm_num))) ≠
      Space.base _ := by
  rw [doubleCover_app_three_fifths]
  intro h
  have h2 : (fun _ => (-1 / 5 : ℝ) : Fin 1 ⊕ Fin 0 → ℝ) ⬝ᵥ (fun _ => (-1 / 5 : ℝ)) = 1 :=
    (mk_eq_base_iff _ _).1 h
  simp only [dotProduct, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h2
  norm_num at h2

/-- The centre of the fibre (the point at the height `0`, far from the sphere) goes to the base
point. -/
theorem doubleCover_app_zero (e : MilnorJoin (ℤˣ × orthogonalGroup (Fin 1) ℝ)) (s : ℤˣ) :
    doubleCover.hom.app 1 (Space.mk _ (sourcePoint e s 1 0 (one_mul 1) (by norm_num))) =
      Space.base _ := by
  have ht : (1 * ((0 : ℝ) - √(1 - 0 * 0))) * (1 * ((0 : ℝ) - √(1 - 0 * 0))) ≤ 1 := by simp
  rw [doubleCover_app_sourcePoint e s 1 0 (one_mul 1) le_rfl (by norm_num) ht]
  refine Space.mk_eq_base ?_
  change (fun _ => 1 * ((0 : ℝ) - √(1 - 0 * 0)) : Fin 1 ⊕ Fin 0 → ℝ) ⬝ᵥ
    (fun _ => 1 * ((0 : ℝ) - √(1 - 0 * 0))) = 1
  simp [dotProduct]

end DoubleCover

/-! ### The source `Σⁿ (BΓ'^β)₊` of the collapse map -/

section Source

variable {Γ Γ' : Type} [Group Γ] [TopologicalSpace Γ] [Group Γ'] [TopologicalSpace Γ']
  [IsTopologicalGroup Γ'] [CompactSpace Γ'] {n : ℕ}
  (ρ : Γ →ₜ* ℤˣ × orthogonalGroup (Fin n) ℝ) (ρ' : Γ' →ₜ* ℤˣ × orthogonalGroup (Fin (n + 1)) ℝ)
  (ι : Γ →ₜ* Γ') (H : IsSphereQuotient ι.toMonoidHom (rotation ρ) (rotation ρ'))
  (hε : ∀ γ, (ρ' (ι γ)).1 = (ρ γ).1)
  (hsgn : Function.Surjective fun g => (ρ' g).1)

/-- The source of a map of `ℤ/2`-spectra. -/
def sourceOf {X Y : GSpectrum.{0} ℤˣ} (_ : X ⟶ Y) : GSpectrum.{0} ℤˣ :=
  X

/-- The source `Σⁿ (BΓ'^β)₊` of the collapse map of the universal family of spheres. -/
noncomputable def source : GSpectrum.{0} ℤˣ :=
  sourceOf (sphereFamily ρ ρ' ι H hε hsgn)

/-- The class in the `q`-th space of the source of a point `((e, s), B, w)` of the unit disc bundle
of the trivial bundle `ℝ^{q+n}` over `EΓ' × {±1} × V_{n+1}(ℝ^{q+n})`. -/
noncomputable def sourceMk (q : ℕ)
    (x : Disc (ReflectionJoin (sign ρ') (MonoidHom.id Γ')) false q n (n + 1)) :
    (source ρ ρ' ι H hε hsgn).space q :=
  Space.mk (rotation ρ') x

/-- The collapse map is defined on the classes `sourceMk`: at an aligned point its value is the
class of `((e, s), (b₁, …, b_n), w - √(1 - |w|²) b₀)`. -/
theorem sphereFamily_app_sourceMk (q : ℕ)
    {x : Disc (ReflectionJoin (sign ρ') (MonoidHom.id Γ')) false q n (n + 1)}
    (hx : Disc.IsAligned x) :
    ∃ y : Disc (ReflectionJoin (sign ρ) ι.toMonoidHom) true q n n,
      (sphereFamily ρ ρ' ι H hε hsgn).hom.app q (sourceMk ρ ρ' ι H hε hsgn q x) = Space.mk _ y ∧
        y.1.1 = x.1.1 ∧ (∀ i j, y.1.2.1 i j = x.1.2.1 i j.succ) ∧
          ∀ i, y.1.2.2 i = x.1.2.2 i - √(1 - x.1.2.2 ⬝ᵥ x.1.2.2) * x.1.2.1 i 0 :=
  sphereFamily_app_mk ρ ρ' ι H hε hsgn q hx

/-- The disc bundle of the source is that of the trivial bundle `ℝ^{q+n}`: every point `p` of
`EΓ' × {±1}`, every orthonormal frame `B` of `n + 1` vectors of `ℝ^{q+n}` and every vector `w` of
length at most one form a point of the bundle, with no condition that relates `w` to the frame,
and every point of the `q`-th space of the source is the class of such a point or the base
point. -/
theorem source_exists_sourceMk (q : ℕ) :
    (∀ (p : ReflectionJoin (sign ρ') (MonoidHom.id Γ')) (B : Matrix (Fin q ⊕ Fin n) (Fin (n + 1)) ℝ)
        (w : Fin q ⊕ Fin n → ℝ), Bᵀ * B = 1 → w ⬝ᵥ w ≤ 1 →
        ∃ x : Disc (ReflectionJoin (sign ρ') (MonoidHom.id Γ')) false q n (n + 1),
          x.1 = (p, B, w)) ∧
      ∀ z : (source ρ ρ' ι H hε hsgn).space q,
        (∃ x, sourceMk ρ ρ' ι H hε hsgn q x = z) ∨ z = (source ρ ρ' ι H hε hsgn).base q := by
  refine ⟨fun p B w hB hw => ⟨⟨(p, B, w), hB, fun h => absurd h Bool.false_ne_true, hw⟩, rfl⟩,
    fun z => ?_⟩
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr rfl

/-- Every point of the `q`-th space of the source is the base point or the class of an aligned
point: an element of `Γ'` takes a point of the disc bundle to an aligned one, without changing
its class. The values at the aligned points determine the collapse map. -/
theorem source_exists_sourceMk_isAligned (q : ℕ) (z : (source ρ ρ' ι H hε hsgn).space q) :
    (∃ x, Disc.IsAligned x ∧ sourceMk ρ ρ' ι H hε hsgn q x = z) ∨
      z = (source ρ ρ' ι H hε hsgn).base q := by
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · obtain ⟨g, hg⟩ := H.exists_isAligned x
      exact Or.inl ⟨_, hg, Space.mk_smul g x⟩
    · exact Or.inr rfl

/-- Two points of the disc bundle have the same class in the `q`-th space of the source exactly
when both vectors have length one or some element `γ` of `Γ'` takes one to the other, where
`γ • ((e, s), B, w) = ((γ • e, ε(γ) s), B ρ'(γ)⁻¹, w)` for the sign `ε` of `ρ'`: the `q`-th space is
the Thom space of the trivial bundle `ℝ^{q+n}` over the orbit space of
`EΓ' × {±1} × V_{n+1}(ℝ^{q+n})`, its `(q + n)`-fold suspension with a base point added. -/
theorem sourceMk_eq_sourceMk_iff (q : ℕ)
    (x y : Disc (ReflectionJoin (sign ρ') (MonoidHom.id Γ')) false q n (n + 1)) :
    sourceMk ρ ρ' ι H hε hsgn q x = sourceMk ρ ρ' ι H hε hsgn q y ↔
      (x.1.2.2 ⬝ᵥ x.1.2.2 = 1 ∧ y.1.2.2 ⬝ᵥ y.1.2.2 = 1) ∨
        ∃ γ : Γ', y.1 = ((γ • x.1.1.1, (ρ' γ).1 * x.1.1.2),
          x.1.2.1 * ((ρ' γ⁻¹).2 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ), x.1.2.2) := by
  constructor
  · intro h
    rcases Quotient.exact h with e | ⟨γ, e⟩
    · exact Or.inl e
    · exact Or.inr ⟨γ, congrArg Subtype.val (Sum.inl.inj e).symm⟩
  · rintro (e | ⟨γ, e⟩)
    · exact (Space.mk_eq_base e.1).trans (Space.mk_eq_base e.2).symm
    · have hy : Disc.smul (rotation ρ') γ x = y := Subtype.ext e.symm
      exact hy ▸ (Space.mk_smul γ x).symm

/-- The action of `Γ'` on `EΓ' × {±1}` is free, so no two points of the open disc over one point
of `EΓ' × {±1}` have the same class in the source: the orbit spaces are models of `BΓ'^β`,
approximated by the frames, and the fibres of the Thom space over them are whole discs. -/
theorem sourceMk_injective (q : ℕ)
    (x y : Disc (ReflectionJoin (sign ρ') (MonoidHom.id Γ')) false q n (n + 1))
    (hx : x.1.2.2 ⬝ᵥ x.1.2.2 ≠ 1) (hp : x.1.1 = y.1.1)
    (h : sourceMk ρ ρ' ι H hε hsgn q x = sourceMk ρ ρ' ι H hε hsgn q y) : x = y := by
  rcases Quotient.exact h with e | ⟨γ, e⟩
  · exact absurd e.1 hx
  · have hy : Disc.smul (rotation ρ') γ x = y := Sum.inl.inj e
    have hγ : γ • x.1.1.1 = x.1.1.1 :=
      (congrArg (fun z : Disc (ReflectionJoin (sign ρ') (MonoidHom.id Γ')) false q n (n + 1) =>
        z.1.1.1) hy).trans (congrArg Prod.fst hp).symm
    rw [MilnorJoin.eq_one_of_smul_eq hγ, Disc.smul_one] at hy
    exact hy

/-- The base point of the `q`-th space of the source is the class of the vectors of length
one. -/
theorem sourceMk_eq_base_iff (q : ℕ)
    (x : Disc (ReflectionJoin (sign ρ') (MonoidHom.id Γ')) false q n (n + 1)) :
    sourceMk ρ ρ' ι H hε hsgn q x = (source ρ ρ' ι H hε hsgn).base q ↔ x.1.2.2 ⬝ᵥ x.1.2.2 = 1 :=
  mk_eq_base_iff (rotation ρ') x

/-- The structure maps of the source add the suspension coordinate `s = 2 t - 1`:
`(t, [p, B, w]) ↦ [p, (B, 0), (√(1 - s²) w, s)]`, with the frame unchanged in the larger space
`ℝ^{(q+1)+n}`. -/
theorem source_structMap_sourceMk (q : ℕ) (t : I)
    (x : Disc (ReflectionJoin (sign ρ') (MonoidHom.id Γ')) false q n (n + 1)) :
    ∃ y : Disc (ReflectionJoin (sign ρ') (MonoidHom.id Γ')) false (q + 1) n (n + 1),
      (source ρ ρ' ι H hε hsgn).structMap q (t, sourceMk ρ ρ' ι H hε hsgn q x) =
          sourceMk ρ ρ' ι H hε hsgn (q + 1) y ∧
        y.1.1 = x.1.1 ∧ y.1.2.1 = snocRow x.1.2.1 ∧
          y.1.2.2 = snoc (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * x.1.2.2 i) (2 * (t : ℝ) - 1) :=
  ⟨Disc.raise t x, rfl, rfl, rfl, rfl⟩

/-- The involution of the source translates the factor `{±1}`:
`g • [(e, s), B, w] = [(e, g s), B, w]`. -/
theorem source_act_sourceMk (q : ℕ) (g : ℤˣ)
    (x : Disc (ReflectionJoin (sign ρ') (MonoidHom.id Γ')) false q n (n + 1)) :
    ∃ y : Disc (ReflectionJoin (sign ρ') (MonoidHom.id Γ')) false q n (n + 1),
      (source ρ ρ' ι H hε hsgn).act q g (sourceMk ρ ρ' ι H hε hsgn q x) = sourceMk ρ ρ' ι H hε hsgn q y ∧
        y.1 = ((x.1.1.1, g * x.1.1.2), x.1.2) :=
  ⟨Disc.map (ReflectionJoin.translate _ _ g) x, rfl, rfl⟩

/-- On the sheet `EΓ' × {s}` the involution of the source is the action of any element `γ` of
`Γ'` of sign `-1` on `EΓ'` and on the frames: `(-1) • [(e, s), B, w] = [(γ • e, s), B ρ'(γ)⁻¹, w]`.
So the base is `EΓ' × V_{n+1}(ℝ^{q+n})` modulo the kernel `H` of the sign, a model of `BH`, with
the involution `β` induced by the elements of `Γ'` outside `H`. -/
theorem source_act_neg_one_sourceMk (q : ℕ) (γ : Γ') (hγ : (ρ' γ).1 = -1)
    (x : Disc (ReflectionJoin (sign ρ') (MonoidHom.id Γ')) false q n (n + 1)) :
    ∃ y : Disc (ReflectionJoin (sign ρ') (MonoidHom.id Γ')) false q n (n + 1),
      (source ρ ρ' ι H hε hsgn).act q (-1) (sourceMk ρ ρ' ι H hε hsgn q x) = sourceMk ρ ρ' ι H hε hsgn q y ∧
        y.1 = ((γ • x.1.1.1, x.1.1.2),
          x.1.2.1 * ((ρ' γ⁻¹).2 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ), x.1.2.2) := by
  refine ⟨Disc.smul (rotation ρ') γ (Disc.map (ReflectionJoin.translate _ _ (-1)) x),
    (Space.mk_smul γ _).symm, Prod.ext (Prod.ext rfl ?_) rfl⟩
  change (ρ' γ).1 * (-1 * x.1.1.2) = x.1.1.2
  rw [hγ, neg_one_mul, neg_one_mul, neg_neg]

end Source

/-! ### The target `Σⁿ MTH_n^β` of the collapse map -/

section Target

variable {Γ Γ' : Type} [Group Γ] [TopologicalSpace Γ] [Group Γ'] [TopologicalSpace Γ']
  [IsTopologicalGroup Γ'] [CompactSpace Γ'] {n : ℕ}
  (ρ : Γ →ₜ* ℤˣ × orthogonalGroup (Fin n) ℝ) (ρ' : Γ' →ₜ* ℤˣ × orthogonalGroup (Fin (n + 1)) ℝ)
  (ι : Γ →ₜ* Γ') (H : IsSphereQuotient ι.toMonoidHom (rotation ρ) (rotation ρ'))
  (hε : ∀ γ, (ρ' (ι γ)).1 = (ρ γ).1)
  (hsgn : Function.Surjective fun g => (ρ' g).1)

/-- The target of a map of `ℤ/2`-spectra. -/
def targetOf {X Y : GSpectrum.{0} ℤˣ} (_ : X ⟶ Y) : GSpectrum.{0} ℤˣ :=
  Y

/-- The target `Σⁿ MTH_n^β` of the collapse map of the universal family of spheres. -/
noncomputable def target : GSpectrum.{0} ℤˣ :=
  targetOf (sphereFamily ρ ρ' ι H hε hsgn)

/-- The class in the `q`-th space of the target of a point `((e, s), A, v)` of the unit disc bundle
of the complement bundle over `EΓ' × {±1} × V_n(ℝ^{q+n})`. -/
noncomputable def targetMk (q : ℕ) (x : Disc (ReflectionJoin (sign ρ) ι.toMonoidHom) true q n n) :
    (target ρ ρ' ι H hε hsgn).space q :=
  Space.mk (rotation ρ) x

/-- The target is the Thom spectrum of the complement bundles `Q_q`, not of trivial bundles: a
point of its `q`-th space is the base point or the class of a point `((e, s), A, v)` whose vector
`v` is orthogonal to the `n` vectors of the frame `A`. -/
theorem target_exists_targetMk (q : ℕ) (z : (target ρ ρ' ι H hε hsgn).space q) :
    (∃ x, targetMk ρ ρ' ι H hε hsgn q x = z ∧ x.1.2.1ᵀ *ᵥ x.1.2.2 = 0) ∨
      z = (target ρ ρ' ι H hε hsgn).base q := by
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · exact Or.inl ⟨x, rfl, x.2.2.1 rfl⟩
    · exact Or.inr rfl

/-- The bundle `Q_0` has rank zero: at the level `q = 0` a frame of `n` vectors of `ℝⁿ` has no
complement, so that the vector `v` of a class `[(e, s), A, v]` of the zeroth space of the target
is zero, and no class is the base point. In the Thom space of a trivial bundle of rank `n ≥ 1`
the classes with `|v| = 1` are the base point. -/
theorem targetMk_zero_ne_base (x : Disc (ReflectionJoin (sign ρ) ι.toMonoidHom) true 0 n n) :
    x.1.2.2 = 0 ∧ targetMk ρ ρ' ι H hε hsgn 0 x ≠ (target ρ ρ' ι H hε hsgn).base 0 := by
  have h1 : x.1.2.1ᵀ * x.1.2.1 = 1 := x.2.1
  have h2 : x.1.2.1 * x.1.2.1ᵀ = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.emptySum (Fin 0) (Fin n)).symm).1 h1
  have h3 : x.1.2.1ᵀ *ᵥ x.1.2.2 = 0 := x.2.2.1 rfl
  have h0 : x.1.2.2 = 0 := by
    calc x.1.2.2 = (x.1.2.1 * x.1.2.1ᵀ) *ᵥ x.1.2.2 := by rw [h2, Matrix.one_mulVec]
      _ = x.1.2.1 *ᵥ (x.1.2.1ᵀ *ᵥ x.1.2.2) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h3, Matrix.mulVec_zero]
  refine ⟨h0, fun h => ?_⟩
  have h4 := (mk_eq_base_iff (rotation ρ) x).1 h
  rw [h0] at h4
  simp at h4

/-- Two points of the disc bundle, the first with a vector of length less than one, have the
same class in the `q`-th space of the target exactly when an element `γ` of `Γ` takes the first
to the second, where `γ • ((e, s), A, v) = ((ι γ • e, ε(γ) s), A ρ(γ)⁻¹, v)`, and then exactly one
element does: the group `Γ` acts freely on `EΓ'`, through the injective homomorphism `ι`. The base
of the target is the orbit space of a free action of the extension `Γ` of `H_n` itself, the
sphere bundle of `V_{n+1}^β` over `BH_{n+1}^β`, and not that of a quotient of `Γ`. -/
theorem targetMk_eq_targetMk_iff (q : ℕ)
    (x y : Disc (ReflectionJoin (sign ρ) ι.toMonoidHom) true q n n)
    (hx : x.1.2.2 ⬝ᵥ x.1.2.2 ≠ 1) :
    targetMk ρ ρ' ι H hε hsgn q x = targetMk ρ ρ' ι H hε hsgn q y ↔
      ∃! γ : Γ, y.1 = ((ι γ • x.1.1.1, (ρ γ).1 * x.1.1.2),
        x.1.2.1 * ((ρ γ⁻¹).2 : Matrix (Fin n) (Fin n) ℝ), x.1.2.2) := by
  constructor
  · intro h
    rcases Quotient.exact h with e | ⟨γ, e⟩
    · exact absurd e.1 hx
    · have e1 : y.1 = ((ι γ • x.1.1.1, (ρ γ).1 * x.1.1.2),
          x.1.2.1 * ((ρ γ⁻¹).2 : Matrix (Fin n) (Fin n) ℝ), x.1.2.2) :=
        congrArg Subtype.val (Sum.inl.inj e).symm
      refine ⟨γ, e1, fun δ hδ => ?_⟩
      have h1 : ι δ • x.1.1.1 = ι γ • x.1.1.1 :=
        congrArg (fun z : ReflectionJoin (sign ρ) ι.toMonoidHom ×
          Matrix (Fin q ⊕ Fin n) (Fin n) ℝ × (Fin q ⊕ Fin n → ℝ) => z.1.1) (hδ.symm.trans e1)
      exact H.injective (MilnorJoin.smul_left_injective x.1.1.1 h1)
  · rintro ⟨γ, e, -⟩
    have hy : Disc.smul (rotation ρ) γ x = y := Subtype.ext e.symm
    exact hy ▸ (Space.mk_smul γ x).symm

/-- The spectrum `Σⁿ MTH_n^β` formed with the universal bundle of `Γ` itself maps to the target
of the collapse map, which is formed with the universal bundle of `Γ'`, by
`[(e, s), A, v] ↦ [(ι e, s), A, v]`: an equivariant map, injective on every space. -/
theorem exists_hom_madsenTillmannSuspension_target :
    ∃ f : GSpectrum.madsenTillmannSuspension ρ ⟶ target ρ ρ' ι H hε hsgn,
      (∀ (q : ℕ) (x : Disc (ReflectionJoin (sign ρ) (MonoidHom.id Γ)) true q n n),
        f.hom.app q (Space.mk (rotation ρ) x) =
          targetMk ρ ρ' ι H hε hsgn q (Disc.map (ReflectionJoin.map (sign ρ) (MonoidHom.id Γ)
            (sign ρ) ι.toMonoidHom ι.toMonoidHom) x)) ∧
        ∀ q, Function.Injective (f.hom.app q) := by
  have hf : ∀ (γ : Γ) (p : ReflectionJoin (sign ρ) (MonoidHom.id Γ)),
      ReflectionJoin.map (sign ρ) (MonoidHom.id Γ) (sign ρ) ι.toMonoidHom ι.toMonoidHom (γ • p) =
        (MonoidHom.id Γ) γ • ReflectionJoin.map (sign ρ) (MonoidHom.id Γ) (sign ρ) ι.toMonoidHom
          ι.toMonoidHom p :=
    ReflectionJoin.map_smul (ι := MonoidHom.id Γ) (fun _ => rfl) (fun _ => rfl)
  have hact : ∀ (q : ℕ) (g : ℤˣ) (x : (GSpectrum.madsenTillmannSuspension ρ).space q),
      Space.map (ρ := rotation ρ) (ρ' := rotation ρ) (φ := MonoidHom.id Γ) (fun _ => rfl) hf
          ((GSpectrum.madsenTillmannSuspension ρ).act q g x) =
        (target ρ ρ' ι H hε hsgn).act q g
          (Space.map (ρ := rotation ρ) (ρ' := rotation ρ) (φ := MonoidHom.id Γ) (fun _ => rfl) hf
            x) := fun q g x => by
    induction x using Quotient.inductionOn with
    | _ a => rcases a with x | u <;> rfl
  refine ⟨⟨spectrumMap (ρ := rotation ρ) (ρ' := rotation ρ) (φ := MonoidHom.id Γ)
    (fun _ => rfl) hf (ReflectionJoin.continuous_map ι.continuous_toFun) true, hact⟩,
    fun q x => rfl, fun q => ?_⟩
  exact Space.map_injective (φ := MonoidHom.id Γ) (fun _ => rfl) hf
    (fun _ _ h => Prod.ext (MilnorJoin.mapFun_injective H.injective
      (congrArg (fun p : MilnorJoin Γ' × ℤˣ => p.1) h))
      (congrArg (fun p : MilnorJoin Γ' × ℤˣ => p.2) h))
    fun γ' _ _ _ => ⟨γ', rfl⟩

end Target

/-! ### The underlying map `Σⁿ (BH_{n+1})₊ → Σⁿ MTH_n` -/

section Underlying

variable {Γ Γ' : Type} [Group Γ] [TopologicalSpace Γ] [Group Γ'] [TopologicalSpace Γ'] {n : ℕ}
  {ρ : Γ →ₜ* ℤˣ × orthogonalGroup (Fin n) ℝ} {ρ' : Γ' →ₜ* ℤˣ × orthogonalGroup (Fin (n + 1)) ℝ}
  {ι : Γ →ₜ* Γ'} (H : IsSphereQuotient ι.toMonoidHom (rotation ρ) (rotation ρ'))
  (hε : ∀ γ, (ρ' (ι γ)).1 = (ρ γ).1)

include H in
/-- For an extension `Γ` of `H_n` and an extension `Γ'` of `H_{n+1}` by `{±1}`, the quotient of
`H_{n+1}` by `H_n` is the unit sphere of `ℝ^{n+1}`, as that of `Γ'` by `Γ` is: an element of `Γ` of
sign `-1` fixes the first basis vector, and its product with an element of `Γ'` of sign `-1` lies
in `H_{n+1}`. -/
theorem isSphereQuotient_kernelHom {γ₀ : Γ} (hγ₀ : (ρ γ₀).1 = -1) :
    IsSphereQuotient (kernelHom ι.toMonoidHom hε) ((rotation ρ).comp (sign ρ).ker.subtype)
      ((rotation ρ').comp (sign ρ').ker.subtype) := by
  refine ⟨fun γ => H.map_eq γ.1, fun c => ?_, fun g hg => ?_, fun γ δ h =>
    Subtype.ext (H.injective (congrArg Subtype.val h))⟩
  · obtain ⟨g, hg⟩ := H.exists_aligned c
    rcases Int.units_eq_one_or (ρ' g).1 with h | h
    · exact ⟨⟨g, h⟩, hg⟩
    · have e : (rotation ρ' (ι γ₀ * g) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ c =
          StiefelThom.succDiag (rotation ρ γ₀ : Matrix (Fin n) (Fin n) ℝ) *ᵥ
            ((rotation ρ' g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ c) := by
        rw [map_mul, Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
        exact congrArg (· *ᵥ _) (H.map_eq γ₀)
      have hcol : ∀ i, ((rotation ρ' (ι γ₀ * g) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ c) i =
          StiefelThom.succDiag (rotation ρ γ₀ : Matrix (Fin n) (Fin n) ℝ) i 0 *
            ((rotation ρ' g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ c) 0 := fun i => by
        rw [e, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        simp [hg.2]
      refine ⟨⟨ι γ₀ * g, ?_⟩, hg.1.trans_eq (Eq.trans ?_ (hcol 0).symm),
        fun j => (hcol j.succ).trans ?_⟩
      · change (ρ' (ι γ₀ * g)).1 = 1
        rw [map_mul, Prod.fst_mul, hε, hγ₀, h, neg_one_mul, neg_neg]
      · rw [StiefelThom.succDiag_zero_zero, one_mul]
      · rw [StiefelThom.succDiag_succ_zero, zero_mul]
  · obtain ⟨γ, hγ⟩ := H.mem_range g.1 hg
    exact ⟨⟨γ, (hε γ).symm.trans ((congrArg (sign ρ') hγ).trans g.2)⟩, Subtype.ext hγ⟩

variable (ρ') in
/-- The spectrum `Σⁿ (BH_{n+1})₊` for the kernel `H_{n+1}` of the sign of `Γ'`, in the model formed
with the universal bundle `EΓ'`: its `q`-th space is the Thom space of the trivial bundle `ℝ^{q+n}`
over the orbit space of `H_{n+1}` in `EΓ' × V_{n+1}(ℝ^{q+n})`. -/
noncomputable def kernelSource : SequentialSpectrum.{0} :=
  spectrum ((rotation ρ').comp (sign ρ').ker.subtype) (MilnorJoin Γ') false n

variable [IsTopologicalGroup Γ'] [CompactSpace Γ']

/-- The collapse map `Σⁿ (BH_{n+1})₊ → Σⁿ MTH_n` of the universal family `BH_n → BH_{n+1}` of
`H_n`-spheres, for the kernels `H_n` and `H_{n+1}` of the signs: the map of Proposition 7.12, with
no involutions. -/
noncomputable def kernelFamily {γ₀ : Γ} (hγ₀ : (ρ γ₀).1 = -1) :
    kernelSource ρ' ⟶ kernelSpectrum ρ ι :=
  letI : MulAction (sign ρ).ker (MilnorJoin Γ') :=
    MulAction.compHom (MilnorJoin Γ') (ι.toMonoidHom.comp (sign ρ).ker.subtype)
  haveI : CompactSpace (sign ρ').ker := isCompact_iff_compactSpace.1
    ((isClosed_discrete {(1 : ℤˣ)}).preimage
      (continuous_fst.comp ρ'.continuous_toFun)).isCompact
  sphereSpectrumMap (isSphereQuotient_kernelHom H hε hγ₀) (P := MilnorJoin Γ')
    (P' := MilnorJoin Γ') (f := id) (fun _ _ => rfl)
    ((continuous_subtype_val.comp (continuous_snd.comp ρ'.continuous_toFun)).comp
      continuous_subtype_val) continuous_id

/-- The collapse map of the family `BH_n → BH_{n+1}` takes the class of an aligned point `(e, B, w)`
to the class of `(e, (b₁, …, b_n), w - √(1 - |w|²) b₀)`. -/
theorem kernelFamily_app_mk {γ₀ : Γ} (hγ₀ : (ρ γ₀).1 = -1) (q : ℕ)
    {x : Disc (MilnorJoin Γ') false q n (n + 1)} (hx : Disc.IsAligned x) :
    ∃ y : Disc (MilnorJoin Γ') true q n n,
      (kernelFamily H hε hγ₀).app q (Space.mk _ x) = kernelMk ρ ι q y ∧
        y.1.1 = x.1.1 ∧ (∀ i j, y.1.2.1 i j = x.1.2.1 i j.succ) ∧
          ∀ i, y.1.2.2 i = x.1.2.2 i - √(1 - x.1.2.2 ⬝ᵥ x.1.2.2) * x.1.2.1 i 0 :=
  let _ : MulAction (sign ρ).ker (MilnorJoin Γ') :=
    MulAction.compHom (MilnorJoin Γ') (ι.toMonoidHom.comp (sign ρ).ker.subtype)
  ⟨Disc.collapse id ⟨x, hx⟩, sphereFun_mk (isSphereQuotient_kernelHom H hε hγ₀) (f := id)
    (fun _ _ => rfl) hx, rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- Without the involutions the collapse map `Σⁿ (BH_{n+1}^β)₊ → Σⁿ MTH_n^β` is the map
`Σⁿ (BH_{n+1})₊ → Σⁿ MTH_n` of Proposition 7.12: for the kernels `H_n` and `H_{n+1}` of the signs,
the maps `[e, B, w] ↦ [(e, 1), B, w]` are isomorphisms of `Σⁿ (BH_{n+1})₊` with the underlying
spectrum of the source and of `Σⁿ MTH_n` with that of the target, and under them the collapse map
is that of the universal family `BH_n → BH_{n+1}`. -/
theorem exists_iso_kernelFamily (hsgn : Function.Surjective fun g => (ρ' g).1) {γ₀ : Γ}
    (hγ₀ : (ρ γ₀).1 = -1) :
    ∃ (a : kernelSource ρ' ≅ (source ρ ρ' ι H hε hsgn).toSequentialSpectrum)
      (b : kernelSpectrum ρ ι ≅ (target ρ ρ' ι H hε hsgn).toSequentialSpectrum),
      a.hom ≫ (sphereFamily ρ ρ' ι H hε hsgn).hom = kernelFamily H hε hγ₀ ≫ b.hom ∧
        (∀ (q : ℕ) (x : Disc (MilnorJoin Γ') false q n (n + 1)),
          ∃ y : Disc (ReflectionJoin (sign ρ') (MonoidHom.id Γ')) false q n (n + 1),
            y.1 = ((x.1.1, 1), x.1.2) ∧
              a.hom.app q (Space.mk _ x) = sourceMk ρ ρ' ι H hε hsgn q y) ∧
          ∀ (q : ℕ) (x : Disc (MilnorJoin Γ') true q n n),
            ∃ y : Disc (ReflectionJoin (sign ρ) ι.toMonoidHom) true q n n,
              y.1 = ((x.1.1, 1), x.1.2) ∧
                b.hom.app q (kernelMk ρ ι q x) = targetMk ρ ρ' ι H hε hsgn q y := by
  have hS : ∀ (k : (sign ρ').ker) (p : MilnorJoin Γ'),
      sheet (sign ρ') (MonoidHom.id Γ') id (k • p) =
        (sign ρ').ker.subtype k • sheet (sign ρ') (MonoidHom.id Γ') id p :=
    sheet_smul (sign ρ') (MonoidHom.id Γ') (ι := (sign ρ').ker.subtype) (f := id)
      (fun k => MonoidHom.mem_ker.1 k.2) (fun _ _ => rfl)
  let F : kernelSource ρ' ⟶ (source ρ ρ' ι H hε hsgn).toSequentialSpectrum :=
    spectrumMap (φ := (sign ρ').ker.subtype) (ρ := (rotation ρ').comp (sign ρ').ker.subtype)
      (ρ' := rotation ρ') (fun _ => rfl) hS
      (continuous_sheet (sign ρ') (MonoidHom.id Γ') continuous_id) false
  have hF : IsIso F := by
    obtain ⟨g, hg⟩ := hsgn (-1)
    exact isIso_spectrumMap_sheet (sign ρ') (rotation ρ') (MonoidHom.id Γ')
      (sign ρ').ker.subtype _ (fun _ => rfl) (fun k => MonoidHom.mem_ker.1 k.2)
      (fun γ h => ⟨⟨γ, MonoidHom.mem_ker.2 h⟩, rfl⟩) hg (Homeomorph.refl _) (fun _ _ => rfl)
      (fun g => continuous_const_smul g) false n
  have hG : IsIso (sheetOne ρ ι) := isIso_sheetOne ρ ι hγ₀
  refine ⟨asIso F, @asIso _ _ _ _ (sheetOne ρ ι) hG, ?_,
    fun q x => ⟨Disc.map (sheet _ _ id) x, rfl, rfl⟩,
    fun q x => sheetOne_app_kernelMk ρ ι q x⟩
  let _ : MulAction (sign ρ).ker (MilnorJoin Γ') :=
    MulAction.compHom (MilnorJoin Γ') (ι.toMonoidHom.comp (sign ρ).ker.subtype)
  exact SequentialSpectrum.hom_ext fun _ x => FurtherNotions.RotationSymmetry.sphereFun_map_hom
    (isSphereQuotient_kernelHom H hε hγ₀) H (f₁ := id) (fun _ _ => rfl)
    (f₂ := ReflectionJoin.restrict _ _ ι.toMonoidHom) (ReflectionJoin.restrict_smul hε)
    (φ := (sign ρ).ker.subtype) (fun _ => rfl) (φ' := (sign ρ').ker.subtype) (fun _ => rfl)
    (sheet_smul (sign ρ) ι.toMonoidHom (ι := (sign ρ).ker.subtype) (f := id)
      (fun k => MonoidHom.mem_ker.1 k.2) (fun _ _ => rfl)) hS (fun _ => rfl) x

omit [CompactSpace Γ'] in
/-- The base of the source is `BH_{n+1}`: the orbit space of `Γ'` in `EΓ' × {±1}` is homotopy
equivalent to the base of Milnor's universal bundle of the kernel `H_{n+1}` of the sign. -/
theorem nonempty_homotopyEquiv_base (hsgn : Function.Surjective fun g => (ρ' g).1) :
    Nonempty (ContinuousMap.HomotopyEquiv
      (MulAction.orbitRel.Quotient Γ' (ReflectionJoin (sign ρ') (MonoidHom.id Γ')))
      (MilnorJoin.Base (sign ρ').ker)) :=
  nonempty_homotopyEquiv_base_ker (continuous_fst.comp ρ'.continuous_toFun) hsgn

end Underlying

/-! ### Families of spheres in every dimension: the towers of extended symmetry groups -/

section Tower

open SymmetryType

variable {n : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType n H}
  (T : S.Stabilization)

/-- The hypotheses on the groups hold in every dimension `m = n + k` for the extended symmetry
groups `Ĥ_m ⊂ Ĥ_{m+1}` of a stabilization of a symmetry type, whose quotient is the unit sphere of
`ℝ^{m+1}`; the collapse map of the universal family of `H_m`-spheres takes the class of an aligned
point `((e, s), B, w)` to the class of `((e, s), (b₁, …, b_m), w - √(1 - |w|²) b₀)`. -/
theorem tower_sphereFamily_app_mk (k q : ℕ)
    {x : Disc (ReflectionJoin (sign (T.extendedRep (k + 1)))
      (MonoidHom.id (T.extendedGroup (k + 1)))) false q (n + k) (n + k + 1)}
    (hx : Disc.IsAligned x) :
    ∃ y : Disc (ReflectionJoin (sign (T.extendedRep k)) (T.extendedEmbedding k).toMonoidHom)
        true q (n + k) (n + k),
      (sphereFamily (T.extendedRep k) (T.extendedRep (k + 1)) (T.extendedEmbedding k)
          (T.isSphereQuotient_extendedIncl k) (fun _ => rfl) (T.surjective_sign_extendedHom_succ k)).hom.app q
          (Space.mk (rotation (T.extendedRep (k + 1))) x) =
          Space.mk (rotation (T.extendedRep k)) y ∧
        y.1.1 = x.1.1 ∧ (∀ i j, y.1.2.1 i j = x.1.2.1 i j.succ) ∧
          ∀ i, y.1.2.2 i = x.1.2.2 i - √(1 - x.1.2.2 ⬝ᵥ x.1.2.2) * x.1.2.1 i 0 :=
  ⟨Disc.collapse (ReflectionJoin.restrict (sign (T.extendedRep (k + 1))) (sign (T.extendedRep k))
      (T.extendedEmbedding k).toMonoidHom) ⟨x, hx⟩,
    sphereFun_mk (T.isSphereQuotient_extendedIncl k)
      (ReflectionJoin.restrict_smul (ε := sign (T.extendedRep k))
        (ε' := sign (T.extendedRep (k + 1))) (ι := (T.extendedEmbedding k).toMonoidHom)
        fun _ => rfl) hx, rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- The universal family of `m`-spheres bounds the universal family of discs, `m = n + k`: its
collapse map `Σᵐ (BH_{m+1}^β)₊ → Σᵐ MTH_m^β`, followed by the stabilisation map
`Σᵐ MTH_m^β → Σᵐ⁺¹ MTH_{m+1}^β` of the equivariant form of the sequence (7.6), is the zero class
of maps of Borel `ℤ/2`-spectra, as for the fibre of the stabilisation map in Proposition 7.12. -/
theorem tower_map_sphereFamily_comp_equivariantSuspensionMap (k : ℕ) :
    (toBorelHomotopyCategory ℤˣ).map
        (sphereFamily (T.extendedRep k) (T.extendedRep (k + 1)) (T.extendedEmbedding k)
          (T.isSphereQuotient_extendedIncl k) (fun _ => rfl) (T.surjective_sign_extendedHom_succ k) ≫ T.equivariantSuspensionMap k) =
      (toBorelHomotopyCategory ℤˣ).map 0 :=
  sphereFamily_comp_madsenTillmannStabilization (T.extendedRep k) (T.extendedRep (k + 1))
    (T.extendedEmbedding k) (T.extendedEmbedding (k + 1)) (T.isSphereQuotient_extendedIncl k)
    (fun _ => rfl) (T.surjective_sign_extendedHom_succ k)

/-- The collapse map `Σ¹ (BO(2)^β)₊ → Σ¹ MTO(1)^β` of the universal family of circles: that of the
tower `O(1) ⊂ O(2) ⊂ ⋯` of orthogonal groups at its first step. -/
noncomputable def circleFamily :
    reflectionSpectrum (sign ((Stabilization.full 1).extendedRep 1))
        (rotation ((Stabilization.full 1).extendedRep 1))
        (MonoidHom.id ((Stabilization.full 1).extendedGroup 1)) false 1 ⟶
      madsenTillmannSuspensionIn ((Stabilization.full 1).extendedRep 0)
        ((Stabilization.full 1).extendedEmbedding 0) :=
  sphereFamily ((Stabilization.full 1).extendedRep 0) ((Stabilization.full 1).extendedRep 1)
    ((Stabilization.full 1).extendedEmbedding 0)
    ((Stabilization.full 1).isSphereQuotient_extendedIncl 0) (fun _ => rfl)
    ((Stabilization.full 1).surjective_sign_extendedHom_succ 0)

/-- The family of circles: the collapse map of the universal family of circles takes the class of
an aligned point `((e, s), (b₀, b₁), w)` to the class of `((e, s), b₁, w - √(1 - |w|²) b₀)`, whose
frame is not empty. -/
theorem circleFamily_app_mk (q : ℕ)
    {x : Disc (ReflectionJoin (sign ((Stabilization.full 1).extendedRep 1))
      (MonoidHom.id ((Stabilization.full 1).extendedGroup 1))) false q 1 2}
    (hx : Disc.IsAligned x) :
    ∃ y : Disc (ReflectionJoin (sign ((Stabilization.full 1).extendedRep 0))
        ((Stabilization.full 1).extendedEmbedding 0).toMonoidHom) true q 1 1,
      circleFamily.hom.app q (Space.mk (rotation ((Stabilization.full 1).extendedRep 1)) x) =
          Space.mk (rotation ((Stabilization.full 1).extendedRep 0)) y ∧
        y.1.1 = x.1.1 ∧ (∀ i j, y.1.2.1 i j = x.1.2.1 i j.succ) ∧
          ∀ i, y.1.2.2 i = x.1.2.2 i - √(1 - x.1.2.2 ⬝ᵥ x.1.2.2) * x.1.2.1 i 0 :=
  tower_sphereFamily_app_mk (Stabilization.full 1) 0 q hx

end Tower

/-! ### The family of circles of the rotation group -/

section Rotations

/-- The group `SO(2)` of the orthogonal matrices of determinant one. -/
def rotations : Subgroup (orthogonalGroup (Fin 2) ℝ) where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) ℝ).det = 1}
  one_mem' := Matrix.det_one
  mul_mem' {a b} ha hb := by
    show ((a : Matrix (Fin 2) (Fin 2) ℝ) * (b : Matrix (Fin 2) (Fin 2) ℝ)).det = 1
    rw [Matrix.det_mul, ha, hb, one_mul]
  inv_mem' {a} ha := by
    show ((a : Matrix (Fin 2) (Fin 2) ℝ)ᵀ).det = 1
    rw [Matrix.det_transpose]
    exact ha

/-- The group `{±1} × SO(2)` is compact. -/
theorem compactSpace_prod_rotations : CompactSpace (ℤˣ × rotations) :=
  haveI := compactSpace_orthogonalGroup 2
  haveI : CompactSpace rotations := isCompact_iff_compactSpace.mp
    (isClosed_eq (Continuous.matrix_det continuous_subtype_val) continuous_const).isCompact
  inferInstance

/-- The sign of `{±1}`, as the group `{±1} × SO(1)` mapping to `{±1} × O(1)`. -/
def pointRep : ℤˣ →ₜ* ℤˣ × orthogonalGroup (Fin 1) ℝ where
  toFun ε := (ε, 1)
  map_one' := rfl
  map_mul' _ _ := Prod.ext rfl (one_mul 1).symm
  continuous_toFun := continuous_id.prodMk continuous_const

/-- The group `{±1} × SO(2)` in `{±1} × O(2)`. -/
def rotationRep : ℤˣ × rotations →ₜ* ℤˣ × orthogonalGroup (Fin 2) ℝ where
  toFun g := (g.1, g.2.1)
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)

/-- The inclusion `{±1} × SO(1) → {±1} × SO(2)`. -/
def inclRotations : ℤˣ →ₜ* ℤˣ × rotations where
  toFun ε := (ε, 1)
  map_one' := rfl
  map_mul' _ _ := Prod.ext rfl (one_mul 1).symm
  continuous_toFun := continuous_id.prodMk continuous_const

/-- The quotient of `{±1} × SO(2)` by `{±1} × SO(1)` is the circle. -/
theorem isSphereQuotient_inclRotations :
    IsSphereQuotient inclRotations.toMonoidHom (rotation pointRep) (rotation rotationRep) := by
  refine ⟨fun γ => ?_, fun c => ?_, fun g hg => ⟨g.1, Prod.ext rfl (Subtype.ext (Subtype.ext ?_))⟩,
    fun a b h => congrArg Prod.fst h⟩
  · show (1 : Matrix (Fin 2) (Fin 2) ℝ) = StiefelThom.succDiag (1 : Matrix (Fin 1) (Fin 1) ℝ)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [StiefelThom.succDiag]
  · by_cases hc : c 0 * c 0 + c 1 * c 1 = 0
    · refine ⟨1, ?_, fun j => ?_⟩
      · show 0 ≤ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ c) 0
        rw [Matrix.one_mulVec]
        nlinarith [mul_self_nonneg (c 0), mul_self_nonneg (c 1)]
      · show ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ c) j.succ = 0
        rw [Matrix.one_mulVec, Fin.fin_one_eq_zero j]
        show c 1 = 0
        nlinarith [mul_self_nonneg (c 0), mul_self_nonneg (c 1)]
    · set r := √(c 0 * c 0 + c 1 * c 1)
      have hr : r * r = c 0 * c 0 + c 1 * c 1 :=
        Real.mul_self_sqrt (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
      have hr0 : r ≠ 0 := fun h => hc (by rw [← hr, h, mul_zero])
      let R : Matrix (Fin 2) (Fin 2) ℝ := !![c 0 / r, c 1 / r; -(c 1 / r), c 0 / r]
      have hsq : c 0 / r * (c 0 / r) + c 1 / r * (c 1 / r) = 1 := by
        field_simp
        linarith
      have hR : R ∈ orthogonalGroup (Fin 2) ℝ := by
        rw [mem_orthogonalGroup_iff]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply] <;> linarith
      refine ⟨(1, ⟨⟨R, hR⟩, ?_⟩), ?_, fun j => ?_⟩
      · show R.det = 1
        rw [Matrix.det_fin_two]
        simp [R]
        linarith
      · show 0 ≤ (R *ᵥ c) 0
        simp [R, Matrix.mulVec, dotProduct]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← hr]
        exact div_nonneg (mul_self_nonneg r) (Real.sqrt_nonneg _)
      · show (R *ᵥ c) j.succ = 0
        rw [Fin.fin_one_eq_zero j]
        simp [R, Matrix.mulVec, dotProduct]
        ring
  · set R : Matrix (Fin 2) (Fin 2) ℝ := g.2.1.1
    have hdet : R.det = 1 := g.2.2
    have hrow := congrFun (congrFun ((mem_orthogonalGroup_iff (Fin 2) ℝ).1 g.2.1.2) 0) 0
    have h00 : R 0 0 = 1 := hg
    rw [Matrix.det_fin_two] at hdet
    simp [Matrix.mul_apply, Fin.sum_univ_two] at hrow
    have h01 : R 0 1 = 0 := by nlinarith
    have hcol := congrFun (congrFun ((mem_orthogonalGroup_iff' (Fin 2) ℝ).1 g.2.1.2) 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at hcol
    have h10 : R 1 0 = 0 := by nlinarith
    show (1 : Matrix (Fin 2) (Fin 2) ℝ) = R
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10]
    rw [h00, h01] at hdet
    linarith

/-- The collapse map `Σ¹ (BSO(2)^β)₊ → Σ¹ MTSO(1)^β` of the universal family of oriented
circles. -/
noncomputable def orientedCircle :
    reflectionSpectrum (sign rotationRep) (rotation rotationRep) (MonoidHom.id (ℤˣ × rotations))
        false 1 ⟶ madsenTillmannSuspensionIn pointRep inclRotations :=
  haveI := compactSpace_prod_rotations
  sphereFamily pointRep rotationRep inclRotations isSphereQuotient_inclRotations (fun _ => rfl)
    fun ε => ⟨(ε, 1), rfl⟩

/-- The standard frame `(b₀, b₁)` of the plane and the vector `(3 / 5) b₀`, over `(e, s)`. -/
noncomputable def planePoint (e : MilnorJoin (ℤˣ × rotations)) (s : ℤˣ) :
    Disc (ReflectionJoin (sign rotationRep) (MonoidHom.id (ℤˣ × rotations))) false 1 1 2 :=
  ⟨((e, s), Matrix.of fun i j => Sum.elim (fun _ => if j = 0 then 1 else 0)
      (fun _ => if j = 0 then 0 else 1) i, Sum.elim (fun _ => 3 / 5) (fun _ => 0)), by
    refine ⟨?_, fun h => absurd h (by simp), ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    · norm_num [dotProduct]⟩

/-- The vector `t` on the line orthogonal to the frame `b₁`, over `(e, s)`. -/
def linePoint (e : MilnorJoin (ℤˣ × rotations)) (s : ℤˣ) (t : ℝ) (ht : t * t ≤ 1) :
    Disc (ReflectionJoin (sign pointRep) inclRotations.toMonoidHom) true 1 1 1 :=
  ⟨((e, s), Matrix.of fun i _ => Sum.elim (fun _ => 0) (fun _ => 1) i,
      Sum.elim (fun _ => t) (fun _ => 0)), by
    refine ⟨?_, fun _ => ?_, ?_⟩
    · ext i j
      rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
      simp [Matrix.mul_apply]
    · ext j
      simp [Matrix.mulVec, dotProduct]
    · simpa [dotProduct] using ht⟩

/-- The frame that is left is the second vector itself: the point `(3 / 5) b₀` over the frame
`(b₀, b₁)` goes to the point with frame `b₁` and vector `-(1 / 5) b₀`. -/
theorem orientedCircle_app_three_fifths (e : MilnorJoin (ℤˣ × rotations)) (s : ℤˣ) :
    orientedCircle.hom.app 1 (Space.mk _ (planePoint e s)) =
      Space.mk _ (linePoint e s (-1 / 5) (by norm_num)) := by
  have hx : Disc.IsAligned (planePoint e s) := by
    refine ⟨?_, fun j => ?_⟩
    · show 0 ≤ ((planePoint e s).1.2.1ᵀ *ᵥ (planePoint e s).1.2.2) 0
      simp [planePoint, Matrix.mulVec, dotProduct]
      norm_num
    · show ((planePoint e s).1.2.1ᵀ *ᵥ (planePoint e s).1.2.2) j.succ = 0
      simp [planePoint, Matrix.mulVec, dotProduct, Fin.fin_one_eq_zero j]
  refine (sphereFun_mk isSphereQuotient_inclRotations (ReflectionJoin.restrict_smul fun _ => rfl)
    hx).trans (congrArg (Space.mk _) (Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))))
  · ext i j
    rcases i with i | i <;>
      simp [Disc.collapse, planePoint, linePoint, Fin.fin_one_eq_zero j]
  · have hsq : √(1 - (3 / 5 : ℝ) * (3 / 5)) = 4 / 5 := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
      norm_num
    funext i
    rcases i with i | i <;>
      simp [Disc.collapse, collapseVec, planePoint, linePoint, dotProduct, hsq]
    norm_num

end Rotations

end GSpectrum.SphereFamilySanity
