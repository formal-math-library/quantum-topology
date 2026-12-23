/-
Infinitesimal neighbourhoods of the diagonal of a morphism.
-/
import Canon.Lemmas.ClassicalLanglands.IdealSheafComap
import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-!
# Infinitesimal neighbourhoods of the diagonal

The diagonal of a morphism of schemes `f : X ⟶ S` is a closed subscheme of an open subscheme of
`X ×[S] X`, which is all of `X ×[S] X` if `f` is separated. The closed subscheme cut out there by
the `(n + 1)`-st power of its ideal sheaf is the `n`-th infinitesimal neighbourhood of the
diagonal; it has the same points as `X` and two projections to `X`. Connections on bundles are
isomorphisms over its first neighbourhood.

## Main definitions

* `Scheme.diagonalNeighbourhood f n`: the `n`-th infinitesimal neighbourhood.
* `Scheme.diagonalNeighbourhood.fst`, `Scheme.diagonalNeighbourhood.snd`: the projections.
* `Scheme.diagonalNeighbourhood.diag`: the diagonal, seen inside the neighbourhood.

## Main results

* `Scheme.diagonalNeighbourhood.ker_ι`: for a separated morphism the neighbourhood is the closed
  subscheme of `X ×[S] X` cut out by the power of the ideal sheaf of the diagonal.
-/

universe u

open CategoryTheory Limits

noncomputable section

namespace AlgebraicGeometry.Scheme

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The **`n`-th infinitesimal neighbourhood of the diagonal** of a morphism `f : X ⟶ S`. The
diagonal is a closed subscheme of the largest open subscheme of `X ×[S] X` in which its points
form a closed set; the neighbourhood is the closed subscheme there whose ideal sheaf is the
`(n + 1)`-st power of that of the diagonal.

See more: standard textbooks -/
def diagonalNeighbourhood (n : ℕ) : Scheme.{u} :=
  ((pullback.diagonal f).liftCoborder.ker ^ (n + 1)).subscheme

namespace diagonalNeighbourhood

/-- The inclusion of the neighbourhood of the diagonal into `X ×[S] X`. -/
def ι (n : ℕ) : diagonalNeighbourhood f n ⟶ pullback f f :=
  IdealSheafData.subschemeι _ ≫ (pullback.diagonal f).coborderRange.ι

/-- The first projection of the neighbourhood of the diagonal to `X`. -/
def fst (n : ℕ) : diagonalNeighbourhood f n ⟶ X :=
  ι f n ≫ pullback.fst f f

/-- The second projection of the neighbourhood of the diagonal to `X`. -/
def snd (n : ℕ) : diagonalNeighbourhood f n ⟶ X :=
  ι f n ≫ pullback.snd f f

@[reassoc]
lemma condition [IsSeparated f] (n : ℕ) : fst f n ≫ f = snd f n ≫ f := by
  rw [fst, snd, Category.assoc, Category.assoc, pullback.condition]

lemma ker_ι_eq_map (n : ℕ) : (ι f n).ker =
    ((pullback.diagonal f).liftCoborder.ker ^ (n + 1)).map (pullback.diagonal f).coborderRange.ι :=
  (IdealSheafData.map_ker _ _).symm.trans
    (congrArg (IdealSheafData.map · _) (IdealSheafData.ker_subschemeι _))

/-- The power of the ideal sheaf of the diagonal vanishes on the neighbourhood. -/
lemma ker_pow_le_ker_ι (n : ℕ) : (pullback.diagonal f).ker ^ (n + 1) ≤ (ι f n).ker := by
  have h : (pullback.diagonal f).ker.comap (pullback.diagonal f).coborderRange.ι ≤
      (pullback.diagonal f).liftCoborder.ker := by
    rw [← IdealSheafData.le_map_iff_comap_le, IdealSheafData.map_ker, Hom.liftCoborder_ι]
  rw [ker_ι_eq_map, IdealSheafData.le_map_iff_comap_le, IdealSheafData.comap_pow]
  exact fun U => Ideal.pow_right_mono (h U) (n + 1)

/-- A power of an ideal sheaf with positive exponent is contained in it. -/
lemma ker_pow_le (n : ℕ) : (pullback.diagonal f).ker ^ (n + 1) ≤ (pullback.diagonal f).ker := by
  intro U
  rw [IdealSheafData.ideal_pow]
  exact Ideal.pow_le_self (Nat.succ_ne_zero n)

variable [IsSeparated f] (n : ℕ)

/-- The diagonal of a separated morphism is closed in the whole product. -/
instance : IsIso (pullback.diagonal f).coborderRange.ι := by
  have h : (pullback.diagonal f).coborderRange = ⊤ :=
    TopologicalSpace.Opens.ext (pullback.diagonal f).isClosedEmbedding.isClosed_range.coborder_eq
  rw [h, ← Scheme.topIso_hom]
  infer_instance

instance : IsClosedImmersion (ι f n) :=
  inferInstanceAs (IsClosedImmersion (IdealSheafData.subschemeι _ ≫ _))

/-- The neighbourhood of the diagonal of a separated morphism is the closed subscheme of
`X ×[S] X` cut out by the power of the ideal sheaf of the diagonal. -/
lemma ker_ι : (ι f n).ker = (pullback.diagonal f).ker ^ (n + 1) := by
  let i := (pullback.diagonal f).coborderRange.ι
  have hi : ∀ J : (pullback.diagonal f).coborderRange.toScheme.IdealSheafData,
      J.map i = J.comap (inv i) := by
    intro J
    refine le_antisymm ?_ (IdealSheafData.le_map_iff_comap_le.2 ?_)
    · rw [← (J.map i).comap_id, ← IsIso.inv_hom_id i, IdealSheafData.comap_comp]
      exact IdealSheafData.comap_mono _ (IdealSheafData.comap_map_le _ _)
    · rw [← IdealSheafData.comap_comp, IsIso.hom_inv_id, IdealSheafData.comap_id]
  rw [ker_ι_eq_map, hi, IdealSheafData.comap_pow, ← hi, IdealSheafData.map_ker,
    Hom.liftCoborder_ι]

/-- A morphism to `X ×[S] X` whose kernel contains the power of the ideal of the diagonal
factors through the neighbourhood. -/
def lift {T : Scheme.{u}} (g : T ⟶ pullback f f)
    (hg : (pullback.diagonal f).ker ^ (n + 1) ≤ g.ker) : T ⟶ diagonalNeighbourhood f n :=
  IsClosedImmersion.lift (ι f n) g ((ker_ι f n).trans_le hg)

@[reassoc (attr := simp)]
lemma lift_ι {T : Scheme.{u}} (g : T ⟶ pullback f f)
    (hg : (pullback.diagonal f).ker ^ (n + 1) ≤ g.ker) : lift f n g hg ≫ ι f n = g :=
  IsClosedImmersion.lift_fac _ _ _

/-- The morphisms that factor through the neighbourhood are those whose kernel contains the
power of the ideal of the diagonal. -/
lemma exists_comp_ι_eq_iff {T : Scheme.{u}} (g : T ⟶ pullback f f) :
    (∃ l : T ⟶ diagonalNeighbourhood f n, l ≫ ι f n = g) ↔
      (pullback.diagonal f).ker ^ (n + 1) ≤ g.ker := by
  refine ⟨?_, fun hg => ⟨lift f n g hg, lift_ι f n g hg⟩⟩
  rintro ⟨l, rfl⟩
  exact (ker_pow_le_ker_ι f n).trans (l.le_ker_comp (ι f n))

/-- The diagonal, as a morphism from `X` to its infinitesimal neighbourhood. -/
def diag : X ⟶ diagonalNeighbourhood f n :=
  lift f n (pullback.diagonal f) (ker_pow_le f n)

@[reassoc (attr := simp)]
lemma diag_ι : diag f n ≫ ι f n = pullback.diagonal f :=
  lift_ι f n _ _

@[reassoc (attr := simp)]
lemma diag_fst : diag f n ≫ fst f n = 𝟙 X := by
  simp [fst]

@[reassoc (attr := simp)]
lemma diag_snd : diag f n ≫ snd f n = 𝟙 X := by
  simp [snd]

end diagonalNeighbourhood

end AlgebraicGeometry.Scheme
