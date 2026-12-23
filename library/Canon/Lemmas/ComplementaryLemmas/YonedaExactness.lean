import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.Data.ZMod.Basic

/-!
# The Yoneda embedding does not preserve acyclic complexes

The complex `0 ⟶ ℤ/2 ⟶ ℤ/4 ⟶ ℤ/2 ⟶ 0` of abelian groups is acyclic, and its image under the Yoneda
embedding, which is additive, full and faithful, is not.
-/

open CategoryTheory Limits Opposite

namespace ComplementaryLemmas.YonedaExactness

/-- The numbers that cut out the groups of the complex in `ℤ/4`: the group of degree `n` consists of
the elements that `annihilator n` takes to zero. -/
def annihilator (n : ℤ) : ZMod 4 :=
  if n = 1 then 0 else if n = 0 ∨ n = 2 then 2 else 1

/-- The factor by which the differential of degree `n` multiplies. -/
def factor (n : ℤ) : ZMod 4 :=
  if n = 0 then 1 else if n = 1 then 2 else 0

/-- The group of degree `n`. -/
def group (n : ℤ) : AddSubgroup (ZMod 4) :=
  (AddMonoidHom.mulLeft (annihilator n)).ker

/-- The differential of degree `n`, before its target is restricted. -/
def differential (n : ℤ) : group n →+ group (n + 1) :=
  ((AddMonoidHom.mulLeft (factor n)).comp (group n).subtype).codRestrict _ fun x => by
    obtain ⟨x, hx : annihilator n * x = 0⟩ := x
    change annihilator (n + 1) * (factor n * x) = 0
    rcases eq_or_ne n 0 with rfl | h₀
    · exact zero_mul _
    · rcases eq_or_ne n 1 with rfl | h₁
      · revert x
        decide
      · simp [factor, h₀, h₁]

/-- The complex `0 ⟶ ℤ/2 ⟶ ℤ/4 ⟶ ℤ/2 ⟶ 0`, with `ℤ/4` in degree one. -/
def complex : CochainComplex AddCommGrpCat.{0} ℤ :=
  CochainComplex.of (fun n => AddCommGrpCat.of (group n))
    (fun n => AddCommGrpCat.ofHom (differential n)) fun n => by
      ext ⟨x, hx : annihilator n * x = 0⟩
      change factor (n + 1) * (factor n * x) = 0
      rcases eq_or_ne n 0 with rfl | h₀
      · revert x
        decide
      · rcases eq_or_ne n 1 with rfl | h₁
        · exact zero_mul _
        · simp [factor, h₀, h₁]

/-- The differential of the complex. -/
theorem complex_d (n : ℤ) : complex.d n (n + 1) = AddCommGrpCat.ofHom (differential n) :=
  CochainComplex.of_d (fun n => AddCommGrpCat.of (group n))
    (fun n => AddCommGrpCat.ofHom (differential n)) n

/-- An element of `ℤ/4` in the kernel of one differential comes from the group before it. -/
theorem exists_factor_mul_eq {n : ℤ} {x : ZMod 4} (h : annihilator (n + 1) * x = 0)
    (h' : factor (n + 1) * x = 0) : ∃ y, annihilator n * y = 0 ∧ factor n * y = x := by
  rcases eq_or_ne n 0 with rfl | h₀
  · revert x
    decide
  rcases eq_or_ne n 1 with rfl | h₁
  · revert x
    decide
  rcases eq_or_ne n (-1) with rfl | h₂
  · revert x
    decide
  have : annihilator (n + 1) = 1 := by
    rw [annihilator, if_neg (by lia), if_neg (by lia)]
  exact ⟨0, mul_zero _, (mul_zero _).trans (by rw [← h, this, one_mul])⟩

/-- The complex is acyclic. -/
theorem acyclic_complex : complex.Acyclic := by
  intro i
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by lia⟩
  refine (complex.exactAt_iff' n (n + 1) (n + 1 + 1) (by simp) (by simp)).2
    ((ShortComplex.ab_exact_iff _).2 fun x hx => ?_)
  have hx : differential (n + 1) x = 0 :=
    (congrArg (fun f => f.hom x) (complex_d (n + 1))).symm.trans hx
  obtain ⟨y, hy, hxy⟩ := exists_factor_mul_eq x.2 (congrArg Subtype.val hx)
  exact ⟨(⟨y, hy⟩ : group n), (congrArg (fun f => f.hom (⟨y, hy⟩ : group n)) (complex_d n)).trans
    (Subtype.ext hxy)⟩

/-- The image of the complex under the Yoneda embedding is not acyclic. -/
theorem not_acyclic_map_complex :
    ¬ ((preadditiveYoneda.mapHomologicalComplex _).obj complex).Acyclic := by
  intro h
  have := (HomologicalComplex.exactAt_iff' _ 1 2 3 (by simp) (by simp)).1 (h 2)
  have := this.map ((evaluation _ _).obj (op (complex.X 2)))
  rw [ShortComplex.ab_exact_iff] at this
  have hd : complex.d 2 (2 + 1) = 0 := by
    rw [complex_d]
    ext x
    exact zero_mul _
  obtain ⟨s, hs⟩ := this (𝟙 (complex.X 2)) ((Category.id_comp _).trans hd)
  have hs : s ≫ complex.d 1 (1 + 1) = 𝟙 (complex.X 2) := hs
  rw [complex_d] at hs
  let f : group 2 →+ group 1 := s.hom
  let x : group 2 := ⟨2, (by decide : annihilator 2 * 2 = 0)⟩
  have hf : 2 * (f x : ZMod 4) = 0 := by
    rw [two_mul]
    exact congrArg Subtype.val ((f.map_add x x).symm.trans
      ((congrArg f (Subtype.ext (by decide : (2 + 2 : ZMod 4) = 0))).trans f.map_zero))
  have hx : 2 * (f x : ZMod 4) = 2 := congrArg (fun g => (g.hom x : group 2).1) hs
  exact absurd (hx.symm.trans hf) (by decide)

/-- The complex lies in the degrees from zero to two. -/
theorem isZero_complex_X {n : ℤ} (h : n < 0 ∨ 2 < n) : IsZero (complex.X n) := by
  have : annihilator n = 1 := by
    rw [annihilator, if_neg (by lia), if_neg (by lia)]
  have : Subsingleton (complex.X n) := ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => Subtype.ext (by
    have hx : annihilator n * x = 0 := hx
    have hy : annihilator n * y = 0 := hy
    rw [this, one_mul] at hx hy
    exact hx.trans hy.symm)⟩
  exact AddCommGrpCat.isZero_of_subsingleton _

/-- The map from the complex to a zero complex is a quasi-isomorphism. -/
theorem quasiIso_complex {L : CochainComplex AddCommGrpCat.{0} ℤ} (hL : IsZero L)
    (f : complex ⟶ L) : QuasiIso f :=
  ⟨fun i => (quasiIsoAt_iff_exactAt' f i (L.acyclic_of_isZero hL i)).2 (acyclic_complex i)⟩

/-- After the Yoneda embedding the map from the complex to a zero complex is no quasi-isomorphism.
-/
theorem not_quasiIso_map_complex {L : CochainComplex AddCommGrpCat.{0} ℤ} (hL : IsZero L)
    (f : complex ⟶ L) : ¬ QuasiIso ((preadditiveYoneda.mapHomologicalComplex _).map f) :=
  fun h => not_acyclic_map_complex fun i => (quasiIsoAt_iff_exactAt' _ i
    (HomologicalComplex.acyclic_of_isZero _ (Functor.map_isZero _ hL) i)).1 (h.quasiIsoAt i)

end ComplementaryLemmas.YonedaExactness
