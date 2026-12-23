import Canon.AlgebraicGeometry.Group.Linear.Torus
import Canon.AlgebraicGeometry.Group.Linear.Reductive.Sanity
import Canon.Models.DiagonalTorusGL
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.RootSystem.Reduced
import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

universe u

open CategoryTheory AlgebraicGeometry.FunctorOfPoints TensorProduct
open AlgebraicGeometry.AffineGroupScheme AlgebraicGeometry.AffineGroupScheme.Example
open AlgebraicGeometry.AffineGroupScheme.ReductiveExample

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme.TorusExample

section Helpers

variable {k : Type u} [CommRing k]

/-- `G ≤ G` as a closed subgroup. -/
def selfSub (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) [(G ⋙ forget GrpCat).IsCorepresentable] :
    ClosedSubgroup G :=
  { group := G, ι := 𝟙 G, isClosedEmbedding := isClosedEmbedding_id G }

/-- `1 ≤ G` as a closed subgroup. -/
def unitSub (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) [(G ⋙ forget GrpCat).IsCorepresentable] :
    ClosedSubgroup G :=
  { group := trivialGroup k, ι := unitHom k G, isClosedEmbedding := isClosedEmbedding_unitHom k G }

variable (k) in
/-- `(𝔾_m^n)_L ≅ 𝔾_m^n` over `L`. -/
def splitTorusBaseChange (L : Type u) [CommRing L] [Algebra k L] (n : ℕ) :
    CommAlgCat.restrictScalarsAlgebraMap k L ⋙ splitTorus k n ≅ splitTorus L n :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

/-- A group functor with one-point values is `𝔾_m^0`. -/
def isoSplitTorusZero (F : CommAlgCat.{u} k ⥤ GrpCat.{u}) (h : ∀ R, Unique (F.obj R)) :
    F ≅ splitTorus k 0 :=
  NatIso.ofComponents
    (fun R => letI := h R
      letI : Unique ((splitTorus k 0).obj R) := Pi.uniqueOfIsEmpty _
      MulEquiv.toGrpIso MulEquiv.ofUnique)
    (fun _ => GrpCat.hom_ext (MonoidHom.ext fun _ => funext fun i => i.elim0))

variable (k) in
/-- `𝔾_m ≅ 𝔾_m^1`. -/
def gmIsoSplitTorusOne : multiplicativeGroup k ≅ splitTorus k 1 :=
  NatIso.ofComponents (fun R => MulEquiv.toGrpIso
    { toFun := fun u (_ : Fin 1) => u, invFun := fun t => t 0, left_inv := fun _ => rfl
      right_inv := fun t => funext fun i => by rw [Subsingleton.elim i 0]
      map_mul' := fun _ _ => rfl })
    (fun _ => rfl)

variable (F : Type u) [CommRing F]

/-- The unit `1 + ε` of `F[ε]`. -/
def epsUnit : (DualNumber F)ˣ where
  val := 1 + DualNumber.eps
  inv := 1 - DualNumber.eps
  val_inv := by linear_combination (-1 : DualNumber F) *
    (DualNumber.eps_mul_eps : (DualNumber.eps * DualNumber.eps : DualNumber F) = 0)
  inv_val := by linear_combination (-1 : DualNumber F) *
    (DualNumber.eps_mul_eps : (DualNumber.eps * DualNumber.eps : DualNumber F) = 0)

/-- `1 + ε ≠ 1`. -/
theorem epsUnit_ne_one [Nontrivial F] : epsUnit F ≠ 1 := fun h => by
  have := congrArg (fun v : (DualNumber F)ˣ => TrivSqZeroExt.snd (v : DualNumber F)) h
  simp [epsUnit] at this

/-- The pair `t ↦ (t, 1)`. -/
def pairLeft (M : Type u) [Monoid M] : M →* (Fin 2 → M) where
  toFun t := ![t, 1]
  map_one' := by funext i; fin_cases i <;> rfl
  map_mul' a b := by funext i; fin_cases i <;> simp

variable (k) in
/-- `t ↦ (t, 1)`, `𝔾_m → 𝔾_m²`. -/
def gmToSplitTorusTwo : multiplicativeGroup k ⟶ splitTorus k 2 where
  app R := GrpCat.ofHom (pairLeft Rˣ)
  naturality _ _ φ := GrpCat.hom_ext (MonoidHom.ext fun _ => funext fun i => by
    fin_cases i
    · rfl
    · exact Units.ext (map_one φ.hom).symm)

variable (k) in
/-- `(t, s) ↦ t`, `𝔾_m² → 𝔾_m`. -/
def splitTorusTwoFst : splitTorus k 2 ⟶ multiplicativeGroup k where
  app R := GrpCat.ofHom (Pi.evalMonoidHom (fun _ : Fin 2 => Rˣ) 0)
  naturality _ _ _ := rfl

/-- `(t, s) ↦ t` retracts `t ↦ (t, 1)`. -/
theorem gmToSplitTorusTwo_comp_fst : gmToSplitTorusTwo k ≫ splitTorusTwoFst k = 𝟙 _ := rfl

variable (k) in
/-- `(𝔾_m)_K ≅ 𝔾_m^1` over `K` itself, `K → K` the identity. -/
def gmResSelfIso : CommAlgCat.restrictScalarsAlgebraMap k k ⋙ multiplicativeGroup k ≅
    splitTorus k 1 :=
  Functor.isoWhiskerLeft _ (gmIsoSplitTorusOne k) ≪≫ splitTorusBaseChange k k 1

/-- A group isomorphic to `(ℝˣ)^n` has no element of order exactly 4. -/
theorem not_mulEquiv_of_pow_four {G : Type*} [Group G] {n : ℕ} (m : G ≃* (Fin n → ℝˣ)) (g : G)
    (hg4 : g ^ 4 = 1) (hg2 : g ^ 2 ≠ 1) : False := by
  have key : ∀ u : Fin n → ℝˣ, u ^ 4 = 1 → u ^ 2 = 1 := fun u hu => funext fun i => by
    have h := congrArg Units.val (congrFun hu i)
    simp only [Pi.pow_apply, Pi.one_apply, Units.val_pow_eq_pow_val, Units.val_one] at h
    apply Units.ext
    simp only [Pi.pow_apply, Pi.one_apply, Units.val_pow_eq_pow_val, Units.val_one]
    nlinarith [sq_nonneg ((u i : ℝ) ^ 2 - 1), sq_nonneg (u i : ℝ)]
  exact hg2 (m.injective (by rw [map_pow, map_one]; exact key _ (by rw [← map_pow, hg4, map_one])))

end Helpers

/-- The closed subgroup `𝔾_m ≤ 𝔾_m` over `ℚ` (the whole group, `ι = 𝟙`): the maximal torus of
`𝔾_m` (see `isMaximalTorus_self`). -/
def gmSelfSubgroupRat : ClosedSubgroup (splitTorus.{0} ℚ 1) := selfSub _

/-- The closed subgroup `𝔾_m × 1 ≤ 𝔾_m²` over `ℚ`, `t ↦ (t, 1)`: the first-factor subtorus of the
split torus `𝔾_m^n` of rank `n = 2` (Getz–Hahn Definition 2.30; Poonen Definition 5.5.2), neither
`1` nor the whole group (neither is proved here). Its comorphism `ℚ[ℤ²] → ℚ[ℤ]` has a section,
from `(t, s) ↦ t`, so the closed-embedding clause holds here by a retraction. -/
def gmFirstFactorSubgroupRat : ClosedSubgroup (splitTorus.{0} ℚ 2) where
  group := multiplicativeGroup ℚ
  ι := gmToSplitTorusTwo ℚ
  isClosedEmbedding := isClosedEmbedding_of_comp_eq_id _ _ gmToSplitTorusTwo_comp_fst

/-- The trivial closed subgroup `1 ≤ 𝔾_m` over `ℚ`. -/
def gmUnitSubgroupRat : ClosedSubgroup (splitTorus.{0} ℚ 1) := unitSub _

section DiagonalTorus

open scoped DiagonalTorusGL

/-- The torus of diagonal matrices `D ≤ GL₂` over `ℚ`, as a closed subgroup: `D = 𝔾_m²` is the
module's split torus `splitTorus ℚ 2` (`ι` and its proof are stated in
`Canon.Models.DiagonalTorusGL` for its copy `DiagonalTorusGL.diagonalGroup`, the same functor by
unfolding; the affineness instance of `GL_{ℚ²}` is that module's scoped one; the affineness
instances are propositions, so any two agree), `GL₂` is the library's `GL_{ℚ²}`, and `ι` sends
`t = (t₀, t₁) ∈ (Rˣ)²` to the automorphism of `R ⊗ ℚ²` with matrix `diag(t₀, t₁)` in the standard
basis. The closed embedding: the comorphism `ℚ[x_{ij}, y_{ij}]/(XY - 1, YX - 1) → ℚ[ℤ²]` sends
`x_{ii} ↦ t_i` and `y_{ii} ↦ t_i⁻¹`, which generate `ℚ[ℤ²]`; so it is surjective.
See more: getz-hahn, Example 2.35, p. 12, the source's example of a maximal torus (the diagonal
matrices in `GL_n`), here for `n = 2`.
That `D` is a maximal torus of `GL₂` (`IsMaximalTorus`), which is what that example asserts, is
`isMaximalTorus_diagonalTorusSubgroupGL2`. -/
def diagonalTorusSubgroupGL2 : ClosedSubgroup (Module.generalLinearGroupFunctor ℚ (Fin 2 → ℚ)) where
  group := splitTorus ℚ 2
  ι := DiagonalTorusGL.diagonalEmbedding
  isClosedEmbedding := DiagonalTorusGL.isClosedEmbedding_diagonalEmbedding

/-- Getz–Hahn, Remark 2.7, for every closed subgroup: the inclusion `T.ι` of a term `T` of
`ClosedSubgroup G` is injective on `R`-points for every `k`-algebra `R`. It holds of every term,
the degenerate ones included. -/
theorem closedSubgroup_injective_app {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
    [(G ⋙ forget GrpCat).IsCorepresentable] (T : ClosedSubgroup G) (R : CommAlgCat.{u} k) :
    Function.Injective (T.ι.app R).hom :=
  DiagonalTorusGL.injective_app_of_isClosedEmbedding T.isClosedEmbedding R

/-- Getz–Hahn, Remark 2.7, p. 7, at the diagonal torus: its embedding into `GL₂` is injective on
`R`-points for every `ℚ`-algebra `R`, as the source states for every such embedding. It is the
case `T = D` of `closedSubgroup_injective_app` (that is, of
`DiagonalTorusGL.injective_app_of_isClosedEmbedding`), derived from the closed-embedding clause
alone, so it holds of every term of `ClosedSubgroup`, the degenerate ones included; it separates
nothing: `diagonalTorusSubgroupGL2_nontrivial_proper` is what separates `D` from those. -/
theorem diagonalTorusSubgroupGL2_injective (R : CommAlgCat.{0} ℚ) :
    Function.Injective (diagonalTorusSubgroupGL2.ι.app R).hom :=
  closedSubgroup_injective_app _ R

/-- The diagonal torus is neither the trivial subgroup nor the whole of `GL₂` (the two kinds of
degenerate term on record, `gmUnitSubgroupRat` and `gmSelfSubgroupRat`, both in `𝔾_m`): its group of
`ℚ`-points contains `(2, 1) ≠ 1`, and its embedding misses the matrix `[[1, 1], [0, 1]]` of
`GL₂(ℚ)`. -/
theorem diagonalTorusSubgroupGL2_nontrivial_proper :
    (∃ t : diagonalTorusSubgroupGL2.group.obj (.of ℚ ℚ), t ≠ 1) ∧
      ¬ Function.Surjective (diagonalTorusSubgroupGL2.ι.app (.of ℚ ℚ)).hom :=
  ⟨⟨DiagonalTorusGL.twoOne, DiagonalTorusGL.twoOne_ne_one⟩,
    DiagonalTorusGL.diagonalEmbedding_not_surjective⟩

/-- A failing competitor with the same group and target: the trivial morphism `𝔾_m² → GL₂`,
`t ↦ 1`, is not a closed embedding (it is not injective on `ℚ`-points), so it gives no term of
`ClosedSubgroup`; the diagonal torus satisfies the closed-embedding clause and the trivial morphism
fails it. -/
theorem not_isClosedEmbedding_trivial_splitTorus_two_GL2 :
    ¬ IsClosedEmbedding (H := splitTorus ℚ 2) DiagonalTorusGL.trivialEmbedding :=
  DiagonalTorusGL.not_isClosedEmbedding_trivialEmbedding

end DiagonalTorus

/-- Points of the norm-one torus `x² - d y² = 1` over an `F`-algebra `R`. -/
@[ext] structure NormOne {F : Type} [Field F] (d : F) (R : Type) [CommRing R] [Algebra F R] where
  /-- First coordinate. -/
  x : R
  /-- Second coordinate. -/
  y : R
  eq : x * x - algebraMap F R d * (y * y) = 1

namespace NormOne

variable {F : Type} [Field F] {d : F} {R : Type} [CommRing R] [Algebra F R]

instance : Mul (NormOne d R) :=
  ⟨fun a b => ⟨a.x * b.x + algebraMap F R d * (a.y * b.y), a.x * b.y + a.y * b.x, by
    linear_combination (b.x * b.x - algebraMap F R d * (b.y * b.y)) * a.eq + b.eq⟩⟩

instance : One (NormOne d R) := ⟨⟨1, 0, by simp⟩⟩

instance : Inv (NormOne d R) := ⟨fun a => ⟨a.x, -a.y, by linear_combination a.eq⟩⟩

@[simp] theorem mul_x (a b : NormOne d R) :
    (a * b).x = a.x * b.x + algebraMap F R d * (a.y * b.y) := rfl
@[simp] theorem mul_y (a b : NormOne d R) : (a * b).y = a.x * b.y + a.y * b.x := rfl
@[simp] theorem one_x : (1 : NormOne d R).x = 1 := rfl
@[simp] theorem one_y : (1 : NormOne d R).y = 0 := rfl
@[simp] theorem inv_x (a : NormOne d R) : a⁻¹.x = a.x := rfl
@[simp] theorem inv_y (a : NormOne d R) : a⁻¹.y = -a.y := rfl

instance : Group (NormOne d R) where
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  inv_mul_cancel a := by
    ext
    · simp only [mul_x, inv_x, inv_y, one_x]; linear_combination a.eq
    · simp only [mul_y, inv_x, inv_y, one_y]; ring

end NormOne

/-- The norm-one torus of `F[√d]` as a group functor on `F`-algebras. -/
def normOneGroup {F : Type} [Field F] (d : F) : CommAlgCat.{0} F ⥤ GrpCat.{0} where
  obj R := GrpCat.of (NormOne d R)
  map {R S} φ := GrpCat.ofHom
    { toFun := fun a => ⟨φ.hom a.x, φ.hom a.y, by
        have := congrArg φ.hom a.eq
        simpa only [map_sub, map_mul, AlgHom.commutes, map_one] using this⟩
      map_one' := by ext <;> simp
      map_mul' := fun a b => by ext <;> simp [AlgHom.commutes] }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The character `(x, y) ↦ x + y` of the hyperbola `x² - y² = 1`. -/
def hyperbolaChar : normOneGroup (1 : ℝ) ⟶ multiplicativeGroup ℝ where
  app R := GrpCat.ofHom
    { toFun := fun a => ⟨a.x + a.y, a.x - a.y,
        by have h := a.eq; rw [map_one, one_mul] at h; linear_combination h,
        by have h := a.eq; rw [map_one, one_mul] at h; linear_combination h⟩
      map_one' := Units.ext (by simp)
      map_mul' := fun a b => Units.ext (by simp; ring) }
  naturality _ _ φ := GrpCat.hom_ext (MonoidHom.ext fun _ => Units.ext (map_add φ.hom _ _).symm)

section Field

variable (K : Type u) [Field K]

/-- `𝔾_m^n` is a torus of rank `n`. Catches a rank convention off by one, or a definition
comparing with something other than `𝔾_m^n` over `K^sep`.
Catalogue: nt-def-algebraic-torus-2. -/
theorem isTorusOfRank_splitTorus (n : ℕ) : IsTorusOfRank (splitTorus K n) n :=
  ⟨splitTorusBaseChange K _ n⟩

open scoped DiagonalTorusGL in
/-- The group of the diagonal torus `D ≤ GL₂` over `ℚ` is a torus of rank `2`.
Catalogue: nt-def-algebraic-torus-2. -/
theorem isTorusOfRank_diagonalTorusSubgroupGL2 : IsTorusOfRank diagonalTorusSubgroupGL2.group 2 :=
  isTorusOfRank_splitTorus ℚ 2

/-- `𝔾_m` is a torus (of rank 1). Catches a torus notion tied to the presentation
`Fin n → Rˣ` rather than to the group up to isomorphism.
Catalogue: nt-def-algebraic-torus-2. -/
theorem isTorus_multiplicativeGroup : IsTorus (multiplicativeGroup K) :=
  ⟨1, ⟨Functor.isoWhiskerLeft _ (gmIsoSplitTorusOne K) ≪≫ splitTorusBaseChange K _ 1⟩⟩

/-- Degenerate: the trivial group is a torus of rank `0`. Catches a definition excluding `n = 0`.
Catalogue: nt-def-algebraic-torus-2. -/
theorem isTorusOfRank_trivialGroup : IsTorusOfRank (trivialGroup K) 0 :=
  ⟨isoSplitTorusZero _ fun _ => inferInstanceAs (Unique PUnit)⟩

/-- Non-instance: `𝔾_m` is not a torus of rank `0` (the rank is an invariant). Catches a morphism
`T_{K^sep} → 𝔾_m^n` in place of an isomorphism (every group maps to `𝔾_m^0`).
Catalogue: nt-def-algebraic-torus-2. -/
theorem not_isTorusOfRank_zero_splitTorus_one : ¬ IsTorusOfRank (splitTorus K 1) 0 := by
  rintro ⟨e⟩
  let Ks := SeparableClosure K
  let m := (e.app (CommAlgCat.of Ks (DualNumber Ks))).groupIsoToMulEquiv
  have h : (fun _ => epsUnit Ks : Fin 1 → (DualNumber Ks)ˣ) = 1 :=
    m.injective (funext fun i => i.elim0)
  exact epsUnit_ne_one _ (congrFun h 0)

/-- `t ↦ (t, 1)` is a cocharacter of `𝔾_m^2`, injective on all points. Catches the direction
flipped to characters `G → 𝔾_m`: no character of `𝔾_m^2` is injective.
Catalogue: nt-def-cocharacter-one-parameter-subgroup. -/
theorem exists_injective_cocharacter_splitTorus_two :
    ∃ c : Cocharacter (splitTorus K 2), ∀ R, Function.Injective (c.app R).hom :=
  ⟨{ app := fun R => GrpCat.ofHom (pairLeft Rˣ)
     naturality := fun _ _ φ => GrpCat.hom_ext (MonoidHom.ext fun _ => funext fun i => by
       fin_cases i
       · rfl
       · exact Units.ext (map_one φ.hom).symm) },
   fun _ _ _ h => congrFun h 0⟩

/-- Degenerate: the trivial group has exactly one cocharacter. Catches a carrier with extra data
beyond the homomorphism `𝔾_m → G`.
Catalogue: nt-def-cocharacter-one-parameter-subgroup. -/
theorem subsingleton_cocharacter_trivialGroup : Subsingleton (Cocharacter (trivialGroup K)) :=
  ⟨fun _ _ => NatTrans.ext (funext fun _ =>
    GrpCat.hom_ext (MonoidHom.ext fun _ => Subsingleton.elim (α := PUnit) _ _))⟩

/-- `𝔾_m` is split (of rank 1). Catches a `𝔾_m` or `𝔾_m^n` with the wrong points.
Catalogue: nt-def-split-torus-2. -/
theorem isSplitTorus_multiplicativeGroup : IsSplitTorus (multiplicativeGroup K) :=
  ⟨1, ⟨gmIsoSplitTorusOne K⟩⟩

/-- `𝔾_m^n` is not anisotropic for `n ≥ 1`: a projection is a nontrivial character (over
every field, `𝔽_2` included). Catches characters tested on `k`-points only.
Catalogue: nt-def-anisotropic-torus. -/
theorem not_isAnisotropic_splitTorus (n : ℕ) (hn : 0 < n) : ¬ IsAnisotropic (splitTorus K n) :=
  fun h => epsUnit_ne_one K (h.2
    { app := fun R => GrpCat.ofHom (Pi.evalMonoidHom (fun _ : Fin n => Rˣ) ⟨0, hn⟩)
      naturality := fun _ _ _ => rfl } (.of K (DualNumber K)) fun _ => epsUnit K)

/-- Degenerate: the trivial group is anisotropic. Catches an ⸢anisotropic⸣ that demands a
nontrivial group or is vacuously false.
Catalogue: nt-def-anisotropic-torus. -/
theorem isAnisotropic_trivialGroup : IsAnisotropic (trivialGroup K) :=
  ⟨⟨0, isTorusOfRank_trivialGroup K⟩, fun χ R t => by
    have : t = 1 := Subsingleton.elim (α := PUnit) _ _
    rw [this, map_one]⟩

/-- Test (non-degenerate): `𝔾_a` has only trivial characters, though `𝔾_a(R) = R` is not
trivial. A character `χ` sends the universal point `X ∈ 𝔾_a(K[X])` to a unit of `K[X]`, a
constant `c`; by naturality `χ` is `c` on every point, and `χ(0) = 1` gives `c = 1`. Catches a
misreading of the character condition that `𝔾_a` would fail.
Catalogue: nt-def-anisotropic-torus. -/
theorem hasOnlyTrivialCharacters_additiveGroup : HasOnlyTrivialCharacters (additiveGroup K) := by
  intro χ R t
  let u : (Polynomial K)ˣ := (χ.app (.of K (Polynomial K))).hom (Multiplicative.ofAdd Polynomial.X)
  obtain ⟨c, -, hc⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have key : ∀ (S : CommAlgCat.{u} K) (s : S),
      Units.val (α := S) ((χ.app S).hom (Multiplicative.ofAdd s)) = algebraMap K S c := by
    intro S s
    have h := congrArg (fun φ => Units.val (α := S) (φ.hom (Multiplicative.ofAdd Polynomial.X)))
      (χ.naturality (CommAlgCat.ofHom (Polynomial.aeval (R := K) s)))
    simp only [GrpCat.hom_comp, MonoidHom.coe_comp] at h
    change Units.val (α := S) ((χ.app S).hom (Multiplicative.ofAdd
      (Polynomial.aeval s Polynomial.X))) = Polynomial.aeval s (u : Polynomial K) at h
    rw [Polynomial.aeval_X, ← hc, Polynomial.aeval_C] at h
    exact h
  have h0 := key R 0
  have h1 : (χ.app R).hom (Multiplicative.ofAdd (0 : R)) = 1 := map_one (χ.app R).hom
  rw [h1] at h0
  exact Units.ext ((key R (Multiplicative.toAdd t)).trans h0.symm)

/-- `𝔾_a` is not a torus of any rank over any field. Over `S = K^sep`: for `n = 0`,
`𝔾_m^0(S)` is trivial and `𝔾_a(S) = S` is not; for `n ≥ 1`, if `2 ≠ 0` in `S` then
`(-1, …, -1)` has order 2 in `(Sˣ)^n` while `𝔾_a(S)` has no element of order 2, and if `2 = 0`
then `1 ∈ 𝔾_a(S)` has order 2 while `z² = 1 ⇒ z = 1` in `Sˣ`. -/
theorem not_isTorusOfRank_additiveGroup (n : ℕ) : ¬ IsTorusOfRank (additiveGroup K) n := by
  rintro ⟨e⟩
  let S := SeparableClosure K
  let R : CommAlgCat.{u} S := CommAlgCat.of S S
  have hinv : ∀ y, (e.hom.app R).hom ((e.inv.app R).hom y) = y := fun y =>
    congrArg (fun f => GrpCat.Hom.hom f y) (e.inv_hom_id_app R)
  have hhom : ∀ x, (e.inv.app R).hom ((e.hom.app R).hom x) = x := fun x =>
    congrArg (fun f => GrpCat.Hom.hom f x) (e.hom_inv_id_app R)
  rcases n with _ | n
  · let x : Multiplicative S := Multiplicative.ofAdd 1
    have h1 : (e.hom.app R).hom x = 1 := Subsingleton.elim (α := Fin 0 → Sˣ) _ _
    have := hhom x
    rw [h1, map_one] at this
    exact one_ne_zero (congrArg Multiplicative.toAdd this.symm : (1 : S) = 0)
  by_cases h2 : (2 : S) = 0
  · let x : ↑((CommAlgCat.restrictScalarsAlgebraMap K S ⋙ additiveGroup K).obj R) :=
      Multiplicative.ofAdd (1 : S)
    have hx : x * x = 1 := by
      change Multiplicative.ofAdd ((1 : S) + 1) = Multiplicative.ofAdd 0
      rw [one_add_one_eq_two, h2]
    let z : Fin (n + 1) → Sˣ := (e.hom.app R).hom x
    have hz : z * z = 1 := by
      have hyy := congrArg (e.hom.app R).hom hx
      rw [map_mul, map_one] at hyy
      exact hyy
    have hy : (e.hom.app R).hom x = 1 := by
      change z = 1
      funext i
      apply Units.ext
      have hw : ((z i : Sˣ) : S) * (z i : Sˣ) = 1 :=
        congrArg (fun w : Fin (n + 1) → Sˣ => ((w i : Sˣ) : S)) hz
      have hsq : ((z i : Sˣ) : S) - 1 = 0 := by
        apply mul_self_eq_zero.mp
        linear_combination hw - ((z i : Sˣ) : S) * h2 + h2
      exact (sub_eq_zero.mp hsq).trans Units.val_one.symm
    have := hhom x
    rw [hy, map_one] at this
    exact one_ne_zero (congrArg Multiplicative.toAdd this.symm : (1 : S) = 0)
  · let y : ↑((splitTorus S (n + 1)).obj R) := fun _ => (-1 : Sˣ)
    let x : Multiplicative S := (e.inv.app R).hom y
    have hyy : y * y = 1 := funext fun _ => by
      change (-1 : Sˣ) * (-1 : Sˣ) = 1
      rw [neg_one_mul, neg_neg]
    have hx : x * x = 1 := by
      have := congrArg (e.inv.app R).hom hyy
      rwa [map_mul, map_one] at this
    have h2x : (2 : S) * Multiplicative.toAdd x = 0 := by
      have := congrArg Multiplicative.toAdd hx
      rw [toAdd_mul] at this
      rw [two_mul]; exact this
    have hx1 : (e.inv.app R).hom y = 1 :=
      (show Multiplicative.toAdd x = 0 from (mul_eq_zero.mp h2x).resolve_left h2)
    have := hinv y
    rw [hx1, map_one] at this
    have h3 := congrArg (fun z : Fin (n + 1) → Sˣ => ((z 0 : Sˣ) : S)) this
    change ((1 : Sˣ) : S) = ((-1 : Sˣ) : S) at h3
    simp only [Units.val_one, Units.val_neg] at h3
    exact h2 (by linear_combination h3)

/-- Test (non-degenerate): `𝔾_a` is not anisotropic over any field: it has only trivial
characters (`hasOnlyTrivialCharacters_additiveGroup`), but it is not a torus of any rank
(`not_isTorusOfRank_additiveGroup`). Catches an ⸢anisotropic⸣ that drops the torus clause and
tests the characters alone.
Catalogue: nt-def-anisotropic-torus. -/
theorem not_isAnisotropic_additiveGroup : ¬ IsAnisotropic (additiveGroup K) :=
  fun ⟨⟨n, h⟩, _⟩ => not_isTorusOfRank_additiveGroup K n h

local notation "K̄" => AlgebraicClosure K

/-- `(𝔾_m^1)_{K̄}` is a torus over `K̄`. -/
theorem isTorus_res_splitTorus_one :
    IsTorus (CommAlgCat.restrictScalarsAlgebraMap K K̄ ⋙ splitTorus K 1) :=
  ⟨1, ⟨Functor.isoWhiskerLeft _ (splitTorusBaseChange K K̄ 1) ≪≫
    splitTorusBaseChange _ _ 1⟩⟩

/-- `𝔾_m^1` is a maximal torus of itself. Catches a maximality that compares with the wrong
base change or excludes the whole group.
Catalogue: nt-def-maximal-torus-2. -/
theorem isMaximalTorus_self : (selfSub (splitTorus K 1)).IsMaximalTorus :=
  ⟨⟨1, isTorusOfRank_splitTorus K 1⟩, fun _ _ _ _ x _ => ⟨x, rfl⟩⟩

/-- Non-instance: the trivial subgroup of `𝔾_m^1` is a torus but not a maximal one. Catches the
maximality clause dropped (any subtorus qualifies).
Catalogue: nt-def-maximal-torus-2. -/
theorem not_isMaximalTorus_unit : ¬ (unitSub (splitTorus K 1)).IsMaximalTorus := by
  rintro ⟨-, h⟩
  obtain ⟨y, hy⟩ := h (selfSub _) (isTorus_res_splitTorus_one K) (fun _ x _ => ⟨x, rfl⟩)
    (.of K̄ (DualNumber K̄)) ⟨fun _ => epsUnit K̄, rfl⟩
  have h1 : (1 : Fin 1 → (DualNumber K̄)ˣ) = fun _ => epsUnit K̄ := hy
  exact epsUnit_ne_one K̄ (congrFun h1 0).symm

/-- Degenerate: in a group with one-point values the trivial subgroup is a maximal torus. Catches
a definition excluding rank-0 tori.
Catalogue: nt-def-maximal-torus-2. -/
theorem isMaximalTorus_unit_of_subsingleton (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] (hG : ∀ R, Subsingleton (G.obj R)) :
    (unitSub G).IsMaximalTorus :=
  ⟨⟨0, isTorusOfRank_trivialGroup K⟩, fun _ _ _ _ _ _ => ⟨1, @Subsingleton.elim _ (hG _) _ _⟩⟩

/-- `rank 𝔾_m = 1`; a rank-0 torus is never maximal in `𝔾_m`. Catches the rank taken over
all subtori rather than maximal ones (which would give `0`).
Catalogue: nt-def-rank-of-a-reductive-group. -/
theorem rank_splitTorus_one : rank (splitTorus K 1) = 1 := by
  classical
  have hmem : 1 ∈ {n | ∃ T : ClosedSubgroup (splitTorus K 1), T.IsMaximalTorus ∧
      IsTorusOfRank T.group n} := ⟨selfSub _, isMaximalTorus_self K, isTorusOfRank_splitTorus K 1⟩
  refine le_antisymm (Nat.sInf_le hmem)
    (le_csInf ⟨1, hmem⟩ fun n ⟨T, hT, hn⟩ => Nat.one_le_iff_ne_zero.2 ?_)
  rintro rfl
  obtain ⟨e0⟩ := hn
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K̄)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  let i : (CommAlgCat.restrictScalarsAlgebraMap K (SeparableClosure K)).obj
      (.of (SeparableClosure K) K̄) ≅ (CommAlgCat.restrictScalarsAlgebraMap K K̄).obj (.of K̄ K̄) :=
    CommAlgCat.isoMk (@AlgEquiv.ofRingEquiv K K̄ K̄ _ _ _
      (Algebra.compHom K̄ (algebraMap K (SeparableClosure K)))
      (Algebra.compHom K̄ (algebraMap K K̄)) (RingEquiv.refl K̄)
      fun c => (IsScalarTower.algebraMap_apply K (SeparableClosure K) K̄ c).symm)
  let m := (T.group.mapIso i).symm.groupIsoToMulEquiv.trans
    (e0.app (.of (SeparableClosure K) K̄)).groupIsoToMulEquiv
  have hT1 : ∀ s : T.group.obj ((CommAlgCat.restrictScalarsAlgebraMap K K̄).obj (.of K̄ K̄)),
      s = 1 := fun s => m.injective (funext fun j => j.elim0)
  obtain ⟨s, hs⟩ := hT.2 (selfSub _) (isTorus_res_splitTorus_one K) (fun _ y _ => ⟨y, rfl⟩)
    (.of K̄ K̄) ⟨fun _ => Units.mk0 x hx.1, rfl⟩
  rw [hT1 s, map_one] at hs
  exact hx.2 (congrArg Units.val (congrFun hs 0)).symm

/-- Degenerate: the trivial group has rank `0`. Catches a rank normalised to start at `1`.
Catalogue: nt-def-rank-of-a-reductive-group. -/
theorem rank_trivialGroup : rank (trivialGroup K) = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨unitSub _, isMaximalTorus_unit_of_subsingleton K _
    (fun _ => inferInstanceAs (Subsingleton PUnit)), isTorusOfRank_trivialGroup K⟩)

section DiagonalTorusMaximal

/-- Over a separably closed field `F`, the group of `R`-points of a torus is commutative, for
every `F`-algebra `R`: `R` is an algebra over `F^sep ≅ F`, and the torus becomes `𝔾_m^n` there. -/
theorem isTorus_mul_comm {F : Type u} [Field F] [IsSepClosed F]
    {T : CommAlgCat.{u} F ⥤ GrpCat.{u}} [(T ⋙ forget GrpCat).IsCorepresentable]
    (hT : IsTorus T) (R : CommAlgCat.{u} F) (a b : T.obj R) : a * b = b * a := by
  obtain ⟨n, ⟨e⟩⟩ := hT
  let σ : SeparableClosure F ≃ₐ[F] F := IsSepClosure.equiv F (SeparableClosure F) F
  let : Algebra (SeparableClosure F) R := ((algebraMap F R).comp σ.toRingHom).toAlgebra
  let R' : CommAlgCat.{u} (SeparableClosure F) := CommAlgCat.of (SeparableClosure F) R
  let i : (CommAlgCat.restrictScalarsAlgebraMap F (SeparableClosure F)).obj R' ≅ R :=
    CommAlgCat.isoMk (@AlgEquiv.ofRingEquiv F R R _ _ _
      (Algebra.compHom R (algebraMap F (SeparableClosure F))) _ (RingEquiv.refl R)
      fun c => by
        change algebraMap F R (σ (algebraMap F (SeparableClosure F) c)) = _
        rw [σ.commutes]
        rfl)
  let m := ((T.mapIso i).symm ≪≫ e.app R').groupIsoToMulEquiv
  apply m.injective
  rw [map_mul, map_mul]
  exact funext fun j => mul_comm (m a j) (m b j)

/-- A `2 × 2` matrix over a commutative ring that commutes with `diag(1, 2)` has zero
off-diagonal entries. -/
theorem offDiag_eq_zero_of_commute {S : Type u} [CommRing S] (M : Matrix (Fin 2) (Fin 2) S)
    (h : M * Matrix.diagonal ![1, 2] = Matrix.diagonal ![1, 2] * M) :
    M 0 1 = 0 ∧ M 1 0 = 0 := by
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h01 h10
  exact ⟨by linear_combination h01, by linear_combination -h10⟩

open scoped DiagonalTorusGL

/-- The point `(1, 2)` of the diagonal torus `D(S)`, for a `ℚ`-algebra `S`: the matrix
`diag(1, 2)`. -/
def oneTwo (S : CommAlgCat.{0} ℚ) : diagonalTorusSubgroupGL2.group.obj S :=
  ![1, Units.map (algebraMap ℚ S).toMonoidHom (Units.mk0 2 two_ne_zero)]

/-- The matrix of the image of a point `t` of `D(S)` in `GL₂(S)` is `diag(t₀, t₁)`. -/
theorem glMatEquiv_diagonalTorusSubgroupGL2 (S : CommAlgCat.{0} ℚ)
    (t : diagonalTorusSubgroupGL2.group.obj S) :
    DiagonalTorusGL.glMatEquiv ℚ 2 S ((diagonalTorusSubgroupGL2.ι.app S).hom t) =
      DiagonalTorusGL.diagHom S t :=
  DiagonalTorusGL.glMatEquiv_diagonalEmbedding S t

/-- The matrix of the image of `oneTwo S` in `GL₂(S)` is `diag(1, 2)`. -/
theorem glMatEquiv_oneTwo (S : CommAlgCat.{0} ℚ) :
    ((DiagonalTorusGL.glMatEquiv ℚ 2 S ((diagonalTorusSubgroupGL2.ι.app S).hom (oneTwo S)) :
      (Matrix (Fin 2) (Fin 2) S)ˣ) : Matrix (Fin 2) (Fin 2) S) = Matrix.diagonal ![1, 2] := by
  rw [glMatEquiv_diagonalTorusSubgroupGL2]
  refine (DiagonalTorusGL.diagHom_apply S (oneTwo S)).trans ?_
  congr 1
  funext i
  fin_cases i
  · rfl
  · change algebraMap ℚ S 2 = 2
    exact map_ofNat _ 2

/-- An element of `GL₂(S)` commuting with `diag(1, 2)` is diagonal, hence the image of a point of
the diagonal torus `D(S)`. -/
theorem mem_range_of_commute_oneTwo (S : CommAlgCat.{0} ℚ)
    (x : (Module.generalLinearGroupFunctor ℚ (Fin 2 → ℚ)).obj S)
    (hx : x * (diagonalTorusSubgroupGL2.ι.app S).hom (oneTwo S) =
      (diagonalTorusSubgroupGL2.ι.app S).hom (oneTwo S) * x) :
    x ∈ (diagonalTorusSubgroupGL2.ι.app S).hom.range := by
  set g := DiagonalTorusGL.glMatEquiv ℚ 2 S x with hgx
  have hg : (g : Matrix (Fin 2) (Fin 2) S) * Matrix.diagonal ![1, 2] =
      Matrix.diagonal ![1, 2] * (g : Matrix (Fin 2) (Fin 2) S) := by
    let y := (diagonalTorusSubgroupGL2.ι.app S).hom (oneTwo S)
    have h1 := (DiagonalTorusGL.glMatEquiv ℚ 2 S).map_mul x y
    have h2 := (DiagonalTorusGL.glMatEquiv ℚ 2 S).map_mul y x
    have h3 := congrArg (DiagonalTorusGL.glMatEquiv ℚ 2 S) hx
    have h4 : g * DiagonalTorusGL.glMatEquiv ℚ 2 S y = DiagonalTorusGL.glMatEquiv ℚ 2 S y * g :=
      h1.symm.trans (h3.trans h2)
    have h5 := congrArg Units.val h4
    rwa [Units.val_mul, Units.val_mul, glMatEquiv_oneTwo] at h5
  obtain ⟨h01, h10⟩ := offDiag_eq_zero_of_commute _ hg
  have hu0 : (g : Matrix (Fin 2) (Fin 2) S) 0 0 *
      ((g⁻¹ : (Matrix (Fin 2) (Fin 2) S)ˣ) : Matrix (Fin 2) (Fin 2) S) 0 0 = 1 := by
    have := congrFun (congrFun g.mul_inv 0) 0
    rwa [Matrix.mul_apply, Fin.sum_univ_two, h01, zero_mul, add_zero, Matrix.one_apply_eq]
      at this
  have hu1 : (g : Matrix (Fin 2) (Fin 2) S) 1 1 *
      ((g⁻¹ : (Matrix (Fin 2) (Fin 2) S)ˣ) : Matrix (Fin 2) (Fin 2) S) 1 1 = 1 := by
    have := congrFun (congrFun g.mul_inv 1) 1
    rwa [Matrix.mul_apply, Fin.sum_univ_two, h10, zero_mul, zero_add, Matrix.one_apply_eq]
      at this
  have hunit : ∀ i : Fin 2, (g : Matrix (Fin 2) (Fin 2) S) i i *
      ((g⁻¹ : (Matrix (Fin 2) (Fin 2) S)ˣ) : Matrix (Fin 2) (Fin 2) S) i i = 1 :=
    Fin.forall_fin_two.2 ⟨hu0, hu1⟩
  let t : Fin 2 → Sˣ := fun i =>
    ⟨(g : Matrix (Fin 2) (Fin 2) S) i i,
      ((g⁻¹ : (Matrix (Fin 2) (Fin 2) S)ˣ) : Matrix (Fin 2) (Fin 2) S) i i, hunit i,
      by rw [mul_comm]; exact hunit i⟩
  refine ⟨t, (DiagonalTorusGL.glMatEquiv ℚ 2 S).injective ?_⟩
  refine (glMatEquiv_diagonalTorusSubgroupGL2 S t).trans ?_
  rw [← hgx]
  apply Units.ext
  refine (DiagonalTorusGL.diagHom_apply S t).trans ?_
  refine Matrix.ext fun i j => ?_
  revert i j
  simp only [Fin.forall_fin_two]
  refine ⟨⟨Matrix.diagonal_apply_eq _ _, ?_⟩, ?_, Matrix.diagonal_apply_eq _ _⟩
  · rw [Matrix.diagonal_apply_ne _ (by decide), h01]
  · rw [Matrix.diagonal_apply_ne _ (by decide), h10]

/-- Getz–Hahn, Example 2.35, p. 12, for `n = 2` over `ℚ`: the diagonal torus is a maximal
torus of `GL₂`.
The diagonal torus `D ≤ GL₂` is a maximal torus:
it is a torus (of rank `2`), and a torus `T'` of `GL₂` over `ℚ̄` containing `D_{ℚ̄}` has
commutative points, so each of them commutes with `diag(1, 2)`, is diagonal, and lies in `D`.
Catches a maximality clause that only the whole group (where it holds by `⟨x, rfl⟩`) or the
trivial group can meet.
Catalogue: nt-def-maximal-torus-2. -/
theorem isMaximalTorus_diagonalTorusSubgroupGL2 : diagonalTorusSubgroupGL2.IsMaximalTorus := by
  refine ⟨⟨2, isTorusOfRank_diagonalTorusSubgroupGL2⟩, fun T' hT' hle R => ?_⟩
  rintro _ ⟨g, rfl⟩
  obtain ⟨h, hh⟩ := hle R ⟨oneTwo _, rfl⟩
  have hc : (T'.ι.app R).hom g * (T'.ι.app R).hom h =
      (T'.ι.app R).hom h * (T'.ι.app R).hom g := by
    rw [← map_mul, ← map_mul, isTorus_mul_comm hT' R g h]
  rw [hh] at hc
  exact mem_range_of_commute_oneTwo _ _ hc

end DiagonalTorusMaximal

/-- Smoothness transfers along an isomorphism of functors of points. -/
theorem algEquiv_of_iso {F : Type u} [Field F] {G G' : CommAlgCat.{u} F ⥤ GrpCat.{u}}
    [(G ⋙ forget GrpCat).IsCorepresentable] [(G' ⋙ forget GrpCat).IsCorepresentable]
    (e : G ⋙ forget GrpCat ≅ G' ⋙ forget GrpCat) :
    Nonempty (ringOfFunctions (C := CommAlgCat.{u} F) (G ⋙ forget GrpCat) ≃ₐ[F]
      ringOfFunctions (C := CommAlgCat.{u} F) (G' ⋙ forget GrpCat)) :=
  ⟨CommAlgCat.algEquivOfIso (((G ⋙ forget GrpCat).corepresentableBy.ofIso e).uniqueUpToIso
    (G' ⋙ forget GrpCat).corepresentableBy)⟩

/-- `(𝔾_a)_{K̄}` and `𝔾_a` over `K̄` have the same points. -/
def additiveBaseChangeIso :
    (CommAlgCat.restrictScalarsAlgebraMap K K̄ ⋙ additiveGroup K) ⋙ forget GrpCat ≅
      additiveGroup K̄ ⋙ forget GrpCat :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

/-- Degenerate: the trivial group is a Borel subgroup of itself. Catches a Borel condition that
fails on the trivial group (e.g. demanding a nontrivial torus).
Catalogue: nt-def-borel-subgroup-2. -/
theorem isBorel_self_trivialGroup : (selfSub (trivialGroup K)).IsBorel :=
  ⟨isSmooth_trivialGroup K, isConnected_trivialGroup K,
    Group.isSolvable_of_comm fun a b => Subsingleton.elim (α := PUnit) a b,
    fun _ _ _ _ _ _ x _ => ⟨x, rfl⟩⟩

/-- Non-instance: the trivial subgroup of `𝔾_a` is not Borel (`𝔾_a` is connected solvable).
Catches the maximality among connected solvable subgroups of `G_{K̄}` dropped.
Catalogue: nt-def-borel-subgroup-2. -/
theorem not_isBorel_unit_additiveGroup : ¬ (unitSub (additiveGroup K)).IsBorel := by
  rintro ⟨-, -, -, h⟩
  obtain ⟨a⟩ := algEquiv_of_iso (additiveBaseChangeIso K).symm
  have hs := isSmooth_additiveGroup K̄
  have hc := isConnected_additiveGroup K̄
  have := hs.2
  obtain ⟨y, hy⟩ := h (selfSub _)
    ⟨hs.1.equiv a, Algebra.IsGeometricallyReduced.of_injective a.symm.toAlgHom a.symm.injective⟩
    ((PrimeSpectrum.homeomorphOfRingEquiv a.toRingEquiv).connectedSpace_iff.mp hc)
    (Group.isSolvable_of_comm fun a b => @mul_comm (Multiplicative K̄) _ a b)
    (fun _ _ hx => by obtain ⟨_, rfl⟩ := hx; exact ⟨1, map_one _⟩)
    (.of K̄ K̄) ⟨Multiplicative.ofAdd (1 : K̄), rfl⟩
  exact one_ne_zero (congrArg Multiplicative.toAdd hy : (0 : K̄) = 1).symm

/-- Degenerate: the trivial group over `Frac A` is unramified (split over `K` itself). Catches an
unramified condition that fails for `L = K`.
Catalogue: nt-def-unramified-group. -/
theorem isUnramified_trivialGroup (A : Type u) [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra A K] [IsFractionRing A K] :
    IsUnramified (trivialGroup K) A := by
  have : IsIntegrallyClosedIn A K :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn K).mp inferInstance
  have : Algebra.Unramified A A := {}
  refine ⟨⟨selfSub _, isBorel_self_trivialGroup K⟩, K, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ?_, unitSub _,
    isMaximalTorus_unit_of_subsingleton K _ (fun _ => inferInstanceAs (Subsingleton PUnit)),
    0, ⟨isoSplitTorusZero _ fun _ => inferInstanceAs (Unique PUnit)⟩⟩
  exact Algebra.Unramified.of_equiv ((Algebra.botEquivOfInjective
    (IsFractionRing.injective A K)).symm.trans (Subalgebra.equivOfEq _ _
      (IsIntegrallyClosedIn.integralClosure_eq_bot (R := A) (A := K)).symm))

/-- `𝔾_m` is smooth: `K̄ ⊗_K K[ℤ] ≅ K̄[ℤ]` is reduced. -/
theorem isSmooth_multiplicativeGroup : IsSmooth (multiplicativeGroup K) := by
  let e := CommAlgCat.algEquivOfIso (multiplicativeGroupCorepresentableBy K).isoCoreprX
  refine ⟨Algebra.FiniteType.equiv
    (inferInstanceAs (Algebra.FiniteType K (MonoidAlgebra K (Multiplicative ℤ)))) e, ?_⟩
  have : Algebra.IsGeometricallyReduced K (MonoidAlgebra K (Multiplicative ℤ)) := by
    rw [Algebra.isGeometricallyReduced_field_iff]
    exact isReduced_of_injective (MonoidAlgebra.scalarTensorEquiv K (AlgebraicClosure K))
      (MonoidAlgebra.scalarTensorEquiv K (AlgebraicClosure K)).injective
  exact Algebra.IsGeometricallyReduced.of_injective e.symm.toAlgHom e.symm.injective

/-- `𝔾_m` is connected: `Spec K[ℤ]` is irreducible. -/
theorem isConnected_multiplicativeGroup : IsConnected (multiplicativeGroup K) := by
  let e := PrimeSpectrum.homeomorphOfRingEquiv
    (CommAlgCat.algEquivOfIso (multiplicativeGroupCorepresentableBy K).isoCoreprX).toRingEquiv
  exact e.connectedSpace_iff.mp inferInstance

/-- `𝔾_m` is a Borel subgroup of itself: smooth, connected, commutative. Catches a Borel
condition that excludes a nontrivial torus.
Catalogue: nt-def-borel-subgroup-2. -/
theorem isBorel_self_multiplicativeGroup : (selfSub (multiplicativeGroup K)).IsBorel :=
  ⟨isSmooth_multiplicativeGroup K, isConnected_multiplicativeGroup K,
    Group.isSolvable_of_comm fun a b => @mul_comm (AlgebraicClosure K)ˣ _ a b,
    fun _ _ _ _ _ _ x _ => ⟨x, rfl⟩⟩

/-- `𝔾_m` over `K = Frac A` is unramified: it is its own Borel subgroup, and its own split
maximal torus over `L = K`. Catches an unramified condition that fails on a nontrivial split
torus (for instance one that demands `L ≠ K`, or a Borel other than the whole torus).
Catalogue: nt-def-unramified-group. -/
theorem isUnramified_multiplicativeGroup (A : Type u) [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra A K] [IsFractionRing A K] :
    IsUnramified (multiplicativeGroup K) A := by
  have : IsIntegrallyClosedIn A K :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn K).mp inferInstance
  have : Algebra.Unramified A A := {}
  refine ⟨⟨selfSub _, isBorel_self_multiplicativeGroup K⟩, K, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ?_, selfSub _,
    ⟨⟨1, ⟨Functor.isoWhiskerLeft _ (gmResSelfIso K) ≪≫ splitTorusBaseChange K _ 1⟩⟩,
      fun _ _ _ _ x _ => ⟨x, rfl⟩⟩, 1, ⟨gmResSelfIso K⟩⟩
  exact Algebra.Unramified.of_equiv ((Algebra.botEquivOfInjective
    (IsFractionRing.injective A K)).symm.trans (Subalgebra.equivOfEq _ _
      (IsIntegrallyClosedIn.integralClosure_eq_bot (R := A) (A := K)).symm))

end Field

/-- The circle `x² + y² = 1` over `ℝ` is not split: `(0, 1)` has order 4, while
`x⁴ = 1 ⇒ x² = 1` in `(ℝˣ)^n`. Catches a morphism `T → 𝔾_m^n` in place of an isomorphism, and
⸢split over `K^sep`⸣ (the circle splits over `ℂ`).
Catalogue: nt-def-split-torus-2. -/
theorem not_isSplitTorus_circle : ¬ IsSplitTorus (normOneGroup (-1 : ℝ)) := by
  rintro ⟨n, ⟨e⟩⟩
  let g : NormOne (-1 : ℝ) ℝ := ⟨0, 1, by simp⟩
  have hg2 : g ^ 2 = ⟨-1, 0, by simp⟩ := by ext <;> simp [sq, g]
  let m : NormOne (-1 : ℝ) ℝ ≃* (Fin n → ℝˣ) := (e.app (CommAlgCat.of ℝ ℝ)).groupIsoToMulEquiv
  refine not_mulEquiv_of_pow_four m g ?_ ?_
  · rw [show 4 = 2 + 2 from rfl, pow_add, hg2]; ext <;> simp
  · intro h
    have := congrArg NormOne.x (hg2.symm.trans h)
    norm_num at this

/-- Test (Poonen, Example 5.5.3): the torus `T : x² + 2y² = 1` over `ℚ`, with the group law
`(x₁, y₁)(x₂, y₂) = (x₁x₂ - 2y₁y₂, x₁y₂ + y₁x₂)` (`d = -2`), is not split: `(0, 1/√2) ∈ T(ℝ)`
has order 4, while `x⁴ = 1 ⇒ x² = 1` in `(ℝˣ)^n`. Catches a morphism `T → 𝔾_m^n` in place of an
isomorphism, and ⸢split over `K^sep`⸣ (`T` splits over `ℚ(√-2)`).
Catalogue: nt-def-split-torus-2. -/
theorem not_isSplitTorus_poonen : ¬ IsSplitTorus (normOneGroup (-2 : ℚ)) := by
  rintro ⟨n, ⟨e⟩⟩
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  let g : NormOne (-2 : ℚ) ℝ := ⟨0, 1 / Real.sqrt 2, by
    rw [map_neg, map_ofNat, div_mul_div_comm, hs]; norm_num⟩
  have hg2 : g ^ 2 = ⟨-1, 0, by simp⟩ := by
    ext
    · simp only [sq, NormOne.mul_x, map_neg, map_ofNat, g]
      rw [div_mul_div_comm, hs]; norm_num
    · simp [sq, g]
  let m : NormOne (-2 : ℚ) ℝ ≃* (Fin n → ℝˣ) := (e.app (CommAlgCat.of ℚ ℝ)).groupIsoToMulEquiv
  refine not_mulEquiv_of_pow_four m g ?_ ?_
  · rw [show 4 = 2 + 2 from rfl, pow_add, hg2]; ext <;> simp
  · intro h
    have := congrArg NormOne.x (hg2.symm.trans h)
    norm_num at this

/-- The hyperbola `x² - y² = 1` (norm-one torus of a real quadratic field) has a
nontrivial character over `ℝ`, `(x, y) ↦ x + y`, so it is not anisotropic. Catches a character
condition that ignores characters defined over `k` (e.g. one that holds for every rank-1 torus).
Catalogue: nt-def-anisotropic-torus. -/
theorem not_hasOnlyTrivialCharacters_hyperbola :
    ¬ HasOnlyTrivialCharacters (normOneGroup (1 : ℝ)) := fun h => by
  have := congrArg Units.val
    (h hyperbolaChar (CommAlgCat.of ℝ ℝ) (⟨5 / 4, 3 / 4, by norm_num⟩ : NormOne (1 : ℝ) ℝ))
  change (5 / 4 + 3 / 4 : ℝ) = 1 at this
  norm_num at this

end AlgebraicGeometry.AffineGroupScheme.TorusExample

namespace Module.RootSystemExample

open Module

/-- On `ℝ`, every reflection `s_α` is `x ↦ -x`. -/
theorem reflection_real {α : ℝ} {f : Dual ℝ ℝ} (h : f α = 2) (x : ℝ) : reflection h x = -x := by
  have hf : ∀ y, f y = y * f 1 := fun y => by simpa using f.map_smul y 1
  have h2 : f 1 * α = 2 := by rw [mul_comm, ← hf α, h]
  rw [reflection_apply, hf x, smul_eq_mul]
  linear_combination (-x) * h2

/-- A symmetric finite spanning `Φ ⊆ ℝ` with `-2β ∈ ℤα` is a root system. -/
theorem isRootSystem_real {Φ : Set ℝ} (hfin : Φ.Finite) (h0 : (0 : ℝ) ∉ Φ) {a : ℝ} (ha : a ∈ Φ)
    (hneg : ∀ x ∈ Φ, -x ∈ Φ) (hint : ∀ α ∈ Φ, ∀ β ∈ Φ, ∃ n : ℤ, -2 * β = n * α) :
    IsRootSystem Φ := by
  have ha0 : a ≠ 0 := fun h => h0 (h ▸ ha)
  refine ⟨hfin, h0, Submodule.eq_top_iff'.2 fun x => ?_, fun α hα => ?_⟩
  · have := Submodule.smul_mem (Submodule.span ℝ Φ) (x / a) (Submodule.subset_span ha)
    rwa [smul_eq_mul, div_mul_cancel₀ x ha0] at this
  · have hα0 : α ≠ 0 := fun h => h0 (h ▸ hα)
    have hf : ((2 / α) • LinearMap.id : Dual ℝ ℝ) α = 2 := by simp [hα0]
    refine ⟨_, hf, ?_, fun β hβ => ?_⟩
    · ext y
      simp only [Set.mem_image, reflection_real hf]
      exact ⟨fun ⟨z, hz, hzy⟩ => hzy ▸ hneg z hz, fun hy => ⟨-y, hneg y hy, neg_neg y⟩⟩
    · obtain ⟨n, hn⟩ := hint α hα β hβ
      exact ⟨n, by rw [reflection_real hf, zsmul_eq_mul]; linarith⟩

/-- `A₁ = {±1} ⊆ ℝ` is a reduced root system (of rank 1). Catches a reducedness condition that
excludes `-α` (e.g. ⸢only `α`⸣).
Catalogue: nt-def-root-system. -/
theorem isReducedRootSystem_A1 : IsReducedRootSystem ({1, -1} : Set ℝ) := by
  refine ⟨isRootSystem_real (Set.toFinite _) (by norm_num) (a := 1) (by simp)
    (fun x hx => by rcases hx with rfl | rfl <;> simp) fun α hα β hβ => ?_, fun α hα c hc => ?_⟩
  · rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl
    exacts [⟨-2, by norm_num⟩, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, ⟨-2, by norm_num⟩]
  · rcases hα with rfl | rfl <;>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, smul_eq_mul] at hc <;>
      rcases hc with h | h <;>
      first
        | (left; linarith)
        | (right; linarith)

/-- `BC₁ = {±1, ±2} ⊆ ℝ` is a root system that is not reduced. Catches the reducedness condition
dropped.
Catalogue: nt-def-root-system. -/
theorem isRootSystem_BC1_not_reduced :
    IsRootSystem ({1, -1, 2, -2} : Set ℝ) ∧ ¬ IsReducedRootSystem ({1, -1, 2, -2} : Set ℝ) := by
  refine ⟨isRootSystem_real (Set.toFinite _) (by norm_num) (a := 1) (by simp)
    (fun x hx => by rcases hx with rfl | rfl | rfl | rfl <;> simp) fun α hα β hβ => ?_,
    fun h => ?_⟩
  · rcases hα with rfl | rfl | rfl | rfl <;> rcases hβ with rfl | rfl | rfl | rfl
    exacts [⟨-2, by norm_num⟩, ⟨2, by norm_num⟩, ⟨-4, by norm_num⟩, ⟨4, by norm_num⟩,
      ⟨2, by norm_num⟩, ⟨-2, by norm_num⟩, ⟨4, by norm_num⟩, ⟨-4, by norm_num⟩,
      ⟨-1, by norm_num⟩, ⟨1, by norm_num⟩, ⟨-2, by norm_num⟩, ⟨2, by norm_num⟩,
      ⟨1, by norm_num⟩, ⟨-1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨-2, by norm_num⟩]
  · have := h.2 1 (by simp) 2 (by norm_num)
    norm_num at this

/-- Non-instance: `{±1, ±3} ⊆ ℝ` is not a root system (`s_3(1) - 1 = -2 ∉ 3ℤ`). Catches the
integrality axiom (R3) dropped.
Catalogue: nt-def-root-system. -/
theorem not_isRootSystem_one_three : ¬ IsRootSystem ({1, -1, 3, -3} : Set ℝ) := by
  rintro ⟨-, -, -, h⟩
  obtain ⟨f, hf, -, hint⟩ := h 3 (by simp)
  obtain ⟨n, hn⟩ := hint 1 (by simp)
  rw [reflection_real hf, zsmul_eq_mul] at hn
  have : ((n * 3 : ℤ) : ℝ) = -2 := by push_cast; linarith
  have : n * 3 = -2 := by exact_mod_cast this
  omega

/-- Non-instance (degenerate): `∅ ⊆ ℝ` is not a root system: it does not span. Catches the
spanning axiom dropped.
Catalogue: nt-def-root-system. -/
theorem not_isRootSystem_empty : ¬ IsRootSystem (∅ : Set ℝ) := fun h =>
  bot_ne_top (Submodule.span_empty (R := ℝ) (M := ℝ) ▸ h.2.2.1)

/-- Every element of `W(Φ)` permutes `Φ`. Catches generators taken among all reflections through
roots, whether or not they preserve `Φ`.
Catalogue: nt-def-weyl-group-of-a-root-system. -/
theorem image_eq_of_mem_weylGroupOfRoots {V : Type} [AddCommGroup V] [Module ℝ V] {Φ : Set V}
    {w : V ≃ₗ[ℝ] V} (hw : w ∈ weylGroupOfRoots Φ) : ⇑w '' Φ = Φ := by
  induction hw using Subgroup.closure_induction with
  | mem s hs => obtain ⟨α, -, f, h, himg, rfl⟩ := hs; exact himg
  | one => exact Set.image_id Φ
  | mul x y _ _ hx hy => rw [show ⇑(x * y) = ⇑x ∘ ⇑y from rfl, Set.image_comp, hy, hx]
  | inv x _ hx =>
    calc ⇑x⁻¹ '' Φ = ⇑x⁻¹ '' (⇑x '' Φ) := by rw [hx]
      _ = Φ := by
        rw [Set.image_image]
        simp only [show ∀ v, x⁻¹ (x v) = v from x.symm_apply_apply, Set.image_id']

/-- `-1 ∈ W(A₁)`. Catches a trivial Weyl group (e.g. generated by the identity).
Catalogue: nt-def-weyl-group-of-a-root-system. -/
theorem neg_mem_weylGroupOfRoots_A1 :
    LinearEquiv.neg ℝ ∈ weylGroupOfRoots ({1, -1} : Set ℝ) := by
  have hf : ((2 : ℝ) • LinearMap.id : Dual ℝ ℝ) 1 = 2 := by simp
  refine Subgroup.subset_closure ⟨1, by simp, _, hf, ?_, LinearEquiv.ext fun x => ?_⟩
  · ext y
    simp only [Set.mem_image, reflection_real hf, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, hz | hz, rfl⟩ <;> simp [hz]
    · rintro (rfl | rfl) <;> simp
  · simp [reflection_real hf]

/-- Degenerate: `W(∅) = 1`. Catches generators not tied to roots.
Catalogue: nt-def-weyl-group-of-a-root-system. -/
theorem weylGroupOfRoots_empty {V : Type} [AddCommGroup V] [Module ℝ V] :
    weylGroupOfRoots (∅ : Set V) = ⊥ :=
  eq_bot_iff.2 <| (Subgroup.closure_le _).2 fun _ ⟨_, hα, _⟩ => absurd hα (Set.notMem_empty _)

/-- Degenerate: `Φ = ∅` gives the zero space. Catches `V = ℝ ⊗ X` in place of the span of `Φ`.
Catalogue: nt-con-root-system-attached-to-a-split-maximal-torus. -/
theorem subsingleton_rootVectorSpace_empty (X : Type) [AddCommGroup X] :
    Subsingleton (rootVectorSpace (∅ : Set X)) := by
  have h : ∀ z : rootVectorSpace (∅ : Set X), z = 0 := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul r m =>
      have : m = 0 := Subtype.ext (by simpa [Submodule.span_empty] using m.2)
      rw [this, TensorProduct.tmul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  exact ⟨fun a b => (h a).trans (h b).symm⟩

/-- The root `1 ∈ ℤ` goes to `1 ⊗ 1`. Catches the sign flip `α ↦ -1 ⊗ α`.
Catalogue: nt-con-root-system-attached-to-a-split-maximal-torus. -/
theorem one_tmul_mem_rootsInVectorSpace :
    (1 : ℝ) ⊗ₜ[ℤ] (⟨1, Submodule.subset_span rfl⟩ : Submodule.span ℤ ({1} : Set ℤ)) ∈
      rootsInVectorSpace ({1} : Set ℤ) :=
  ⟨1, rfl, rfl⟩

section Mathlib

open Set

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- The reflections of a Mathlib root pairing on `Φ` with `root = Subtype.val` are the source's
`s_α`. -/
theorem exists_reflection_eq {Φ : Set V} (P : RootPairing Φ ℝ V (Dual ℝ V))
    (hroot : ⇑P.root = Subtype.val) (i : Φ) :
    ∃ (f : Dual ℝ V) (h : f (P.root i) = 2), reflection h = P.reflection i ∧
      reflection h '' Φ = Φ := by
  have hΦ : range P.root = Φ := by rw [hroot, Subtype.range_coe]
  refine ⟨_, P.flip.root_coroot_two i, rfl, ?_⟩
  have := (bijOn_reflection_of_mapsTo _ (P.mapsTo_reflection_root i)).image_eq
  rwa [hΦ] at this

/-- Agreement with Mathlib: `Φ ⊆ V` is a root system iff it is finite and carries a
crystallographic Mathlib `RootPairing` with `IsRootSystem` whose roots are the elements of `Φ`.
Catalogue: nt-def-root-system. -/
theorem isRootSystem_iff_exists_rootPairing (Φ : Set V) :
    IsRootSystem Φ ↔ Φ.Finite ∧ ∃ P : RootPairing Φ ℝ V (Dual ℝ V),
      P.IsRootSystem ∧ P.IsCrystallographic ∧ ⇑P.root = Subtype.val := by
  constructor
  · rintro ⟨hfin, h0, hspan, hrefl⟩
    have : Module.Finite ℝ V := ⟨⟨hfin.toFinset, by simpa using hspan⟩⟩
    have : Finite Φ := hfin
    choose f hf himg hint using hrefl
    let r : Φ ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    have hr : range r = Φ := Subtype.range_coe
    have : IsAddTorsionFree V := IsAddTorsionFree.of_isTorsionFree ℝ V
    have hmapsΦ : ∀ i : Φ, MapsTo (preReflection (i : V) (f i i.2)) Φ Φ :=
      fun i x hx => (himg i i.2).le ⟨x, hx, rfl⟩
    have hmaps : ∀ i : Φ, MapsTo (preReflection (r i) ((Dual.eval ℝ V).flip (f i i.2)))
        (range r) (range r) := by
      intro i x hx
      rw [hr] at hx ⊢
      exact hmapsΦ i hx
    have hinj : Function.Injective fun i : Φ => f i i.2 := by
      intro i j hij
      have hij' : f i i.2 = f j j.2 := hij
      exact Subtype.ext (eq_of_mapsTo_reflection_of_mem hfin (hf i i.2) (hf j j.2)
        (by rw [← hij']; exact hf i i.2) (by rw [hij']; exact hf j j.2)
        (hmapsΦ i) (hmapsΦ j) j.2)
    have hint' : ∀ i j : Φ, ∃ z : ℤ, (z : ℝ) = (Dual.eval ℝ V) (r i) (f j j.2) := by
      intro i j
      obtain ⟨n, hn⟩ := hint j j.2 i i.2
      have hj0 : (j : V) ≠ 0 := fun h => h0 (h ▸ j.2)
      refine ⟨-n, smul_left_injective ℝ hj0 ?_⟩
      change (((-n : ℤ) : ℝ)) • (j : V) = f j j.2 i • (j : V)
      rw [reflection_apply, sub_sub_cancel_left, ← Int.cast_smul_eq_zsmul ℝ] at hn
      rw [Int.cast_neg, neg_smul, ← hn, neg_neg]
    refine ⟨hfin, RootPairing.mk'' (Dual.eval ℝ V) r ⟨fun i => f i i.2, hinj⟩
      (fun i => hf i i.2) hmaps (by rw [hr]; exact hspan),
      RootPairing.isRootSystem_mk'' hint', ⟨fun i j => ?_⟩, rfl⟩
    obtain ⟨z, hz⟩ := hint' i j
    exact ⟨z, by rw [algebraMap_int_eq, eq_intCast]; exact hz⟩
  · rintro ⟨hfin, P, hP, hcr, hroot⟩
    refine ⟨hfin, fun h0 => ?_, ?_, fun α hα => ?_⟩
    · have := P.root_coroot_two ⟨0, h0⟩
      rw [congrFun hroot] at this
      simp at this
    · rw [← hP.span_root_eq_top, hroot, Subtype.range_coe]
    · obtain ⟨i, rfl⟩ : ∃ i, P.root i = α := ⟨⟨α, hα⟩, congrFun hroot _⟩
      obtain ⟨f, h, hr, himg⟩ := exists_reflection_eq P hroot i
      refine ⟨f, h, himg, fun β hβ => ?_⟩
      obtain ⟨j, rfl⟩ : ∃ j, P.root j = β := ⟨⟨β, hβ⟩, congrFun hroot _⟩
      obtain ⟨z, hz⟩ := hcr.exists_value j i
      refine ⟨-z, ?_⟩
      rw [hr, RootPairing.reflection_apply_root, ← hz]
      simp [neg_smul, Int.cast_smul_eq_zsmul]

/-- Agreement with Mathlib: for a crystallographic root system `P` on `Φ` as above, the source's
reducedness of `Φ` is Mathlib's `RootPairing.IsReduced`.
Catalogue: nt-def-root-system. -/
theorem isReducedRootSystem_iff_isReduced {Φ : Set V} (hfin : Φ.Finite)
    (P : RootPairing Φ ℝ V (Dual ℝ V)) [P.IsRootSystem] [P.IsCrystallographic]
    (hroot : ⇑P.root = Subtype.val) : IsReducedRootSystem Φ ↔ P.IsReduced := by
  have hrs : IsRootSystem Φ :=
    (isRootSystem_iff_exists_rootPairing Φ).2 ⟨hfin, P, inferInstance, inferInstance, hroot⟩
  have hne : ∀ α ∈ Φ, α ≠ 0 := fun α hα h => hrs.2.1 (h ▸ hα)
  have hr : ∀ i, P.root i = (i : V) := fun i => congrFun hroot i
  constructor
  · rintro ⟨-, hred⟩
    refine ⟨fun i j h => ?_⟩
    rw [LinearIndependent.pair_iff] at h
    push Not at h
    obtain ⟨s, t, hst, hnz⟩ := h
    rw [hr, hr] at hst ⊢
    have ht : t ≠ 0 := by
      rintro rfl
      rw [zero_smul, add_zero, smul_eq_zero] at hst
      exact hnz (hst.resolve_right (hne _ i.2)) rfl
    have hj : (-s / t) • (i : V) = j := by
      rw [div_eq_inv_mul, mul_smul, neg_smul, eq_neg_of_add_eq_zero_left hst, neg_neg,
        inv_smul_smul₀ ht]
    rcases hred i i.2 (-s / t) (hj ▸ j.2) with h1 | h1
    · left; rw [← hj, h1, one_smul]
    · right; rw [← hj, h1, neg_one_smul, neg_neg]
  · intro hP
    refine ⟨hrs, fun α hα c hc => ?_⟩
    have hdep : ¬ LinearIndependent ℝ ![P.root ⟨α, hα⟩, P.root ⟨c • α, hc⟩] := by
      rw [LinearIndependent.pair_iff, hr, hr]
      push Not
      exact ⟨c, -1, by simp, fun _ => by norm_num⟩
    rcases hP.eq_or_eq_neg _ _ hdep with h | h <;> rw [hr, hr] at h <;>
      simp only at h
    · left
      have : (1 - c) • α = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
      linarith [(smul_eq_zero.mp this).resolve_right (hne α hα)]
    · right
      have : (1 + c) • α = 0 := by rw [add_smul, one_smul]; exact eq_neg_iff_add_eq_zero.mp h
      linarith [(smul_eq_zero.mp this).resolve_right (hne α hα)]

/-- Agreement with Mathlib: for a crystallographic root system `P` on `Φ` as above, `W(Φ, V)` is
the image of Mathlib's `RootPairing.weylGroup` in `GL(V)`.
Catalogue: nt-def-weyl-group-of-a-root-system. -/
theorem weylGroupOfRoots_eq_range_weylGroup {Φ : Set V} (hfin : Φ.Finite)
    (P : RootPairing Φ ℝ V (Dual ℝ V)) [P.IsRootSystem] (hroot : ⇑P.root = Subtype.val) :
    weylGroupOfRoots Φ =
      ((RootPairing.Equiv.weightHom P).domRestrict P.weylGroup).range := by
  rw [RootPairing.range_weylGroup_weightHom, weylGroupOfRoots]
  have hspan : Submodule.span ℝ Φ = ⊤ := by
    rw [← RootPairing.IsRootSystem.span_root_eq_top (P := P), hroot, Subtype.range_coe]
  congr 1
  ext s
  constructor
  · rintro ⟨α, hα, f, h, himg, rfl⟩
    obtain ⟨i, rfl⟩ : ∃ i, P.root i = α := ⟨⟨α, hα⟩, congrFun hroot _⟩
    obtain ⟨g, hg, hr, himg'⟩ := exists_reflection_eq P hroot i
    obtain rfl : f = g := Dual.eq_of_preReflection_mapsTo hfin hspan h
      (fun x hx => himg.le ⟨x, hx, rfl⟩) hg (fun x hx => himg'.le ⟨x, hx, rfl⟩)
    exact ⟨i, hr.symm⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨f, h, hr, himg⟩ := exists_reflection_eq P hroot i
    exact ⟨P.root i, by rw [congrFun hroot]; exact i.2, f, h, himg, hr⟩

end Mathlib

end Module.RootSystemExample
