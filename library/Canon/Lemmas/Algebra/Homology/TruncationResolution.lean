import Canon.Lemmas.Algebra.Homology.MappingConeTower
import Canon.Lemmas.Algebra.Homology.TruncationTower

/-!
# Resolutions of consecutive truncations

The cone of the map between functorial resolutions of two consecutive lower truncations of a complex
has one cohomology object, which is one of the complex.

## Main results

* `CochainComplex.exactAt_mappingCone_transition`
* `CochainComplex.nonempty_homology_mappingCone_transition`
-/

open CategoryTheory Limits HomologicalComplex

universe v u

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {R : CochainComplex C ℤ ⥤ CochainComplex C ℤ} (η : 𝟭 _ ⟶ R) (hR : ∀ L, QuasiIso (η.app L))
  (I : CochainComplex C ℤ) {a b : ℤ} (hab : a + 1 = b)

include hR

/-- The resolution of a lower truncation is exact below the bound. -/
theorem exactAt_resolution_truncGE {n : ℤ} (hn : n < a) : (R.obj (I.truncGE a)).ExactAt n :=
  have := hR (I.truncGE a)
  (exactAt_iff_of_quasiIsoAt (η.app (I.truncGE a)) n).1 (exactAt_of_isGE (I.truncGE a) a n hn)

/-- The transition between the resolutions is a quasi-isomorphism from the upper bound on. -/
theorem quasiIsoAt_resolution_transition {n : ℤ} (hn : b ≤ n) :
    QuasiIsoAt (R.map (I.truncGETransition (show a ≤ b by omega))) n := by
  have := hR (I.truncGE a)
  have := hR (I.truncGE b)
  have := quasiIsoAt_πTruncGE I a n (by omega)
  have := quasiIsoAt_πTruncGE I b n hn
  have : QuasiIsoAt (I.truncGETransition (show a ≤ b by omega)) n := by
    have : QuasiIsoAt (I.πTruncGE a ≫ I.truncGETransition (show a ≤ b by omega)) n := by
      rwa [I.πTruncGE_truncGETransition]
    exact quasiIsoAt_of_comp_left (I.πTruncGE a) _ n
  have : QuasiIsoAt
      (η.app (I.truncGE a) ≫ R.map (I.truncGETransition (show a ≤ b by omega))) n := by
    rw [← η.naturality]
    exact inferInstanceAs (QuasiIsoAt (I.truncGETransition _ ≫ η.app (I.truncGE b)) n)
  exact quasiIsoAt_of_comp_left (η.app (I.truncGE a)) _ n

/-- The cone of the transition between resolutions of consecutive truncations is exact but in one
degree. -/
theorem exactAt_mappingCone_transition {n : ℤ} (hn : n + 1 ≠ a) :
    (mappingCone (R.map (I.truncGETransition (show a ≤ b by omega)))).ExactAt n := by
  have : Epi (homologyMap (R.map (I.truncGETransition (show a ≤ b by omega))) n) := by
    by_cases h : b ≤ n
    · have := (quasiIsoAt_iff_isIso_homologyMap _ n).1
        (quasiIsoAt_resolution_transition η hR I hab h)
      infer_instance
    · exact (exactAt_resolution_truncGE η hR I (by omega)).isZero_homology.epi _
  have : Mono (homologyMap (R.map (I.truncGETransition (show a ≤ b by omega))) (n + 1)) := by
    by_cases h : b ≤ n + 1
    · have := (quasiIsoAt_iff_isIso_homologyMap _ (n + 1)).1
        (quasiIsoAt_resolution_transition η hR I hab h)
      infer_instance
    · exact (exactAt_resolution_truncGE η hR I (by omega)).isZero_homology.mono _
  exact exactAt_mappingCone _ n (n + 1) rfl

/-- In the remaining degree it has the cohomology of the complex. -/
theorem nonempty_homology_mappingCone_transition {c : ℤ} (hc : c + 1 = a) :
    Nonempty ((mappingCone (R.map (I.truncGETransition (show a ≤ b by omega)))).homology c ≅
      I.homology a) := by
  let := HasDerivedCategory.standard C
  let t := R.map (I.truncGETransition (show a ≤ b by omega))
  have hT := DerivedCategory.mappingCone_triangle_distinguished t
  have h₁ := (homologyMap_exact₃_of_distTriang (mappingCone.triangle t) hT c a hc).mono_g
    ((exactAt_resolution_truncGE η hR I (by omega)).isZero_homology.eq_of_src _ _)
  have h₂ := (homologyMap_exact₁_of_distTriang (mappingCone.triangle t) hT c a hc).epi_f
    ((exactAt_resolution_truncGE η hR I (by omega)).isZero_homology.eq_of_tgt _ _)
  have := hR (I.truncGE a)
  have := quasiIsoAt_πTruncGE I a a le_rfl
  let δ : (mappingCone t).homology c ⟶ (R.obj (I.truncGE a)).homology a :=
    homologyδOfTriangle (mappingCone.triangle t) c a hc
  have : Mono δ := h₁
  have : Epi δ := h₂
  have : IsIso δ := isIso_of_mono_of_epi δ
  exact ⟨asIso δ ≪≫
    (isoOfQuasiIsoAt (η.app (I.truncGE a)) a).symm ≪≫ (isoOfQuasiIsoAt (I.πTruncGE a) a).symm⟩

end CochainComplex
