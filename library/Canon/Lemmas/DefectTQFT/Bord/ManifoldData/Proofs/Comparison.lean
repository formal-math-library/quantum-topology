/-
Defect data of complexes are the defect data of manifolds with smooth strata.
-/
import Canon.Lemmas.DefectTQFT.Bord.ManifoldData.Induction
import Canon.Lemmas.DefectTQFT.Bord.ManifoldData.Proofs.PointPairs
import Canon.Lemmas.DefectTQFT.Bord.ManifoldData.Proofs.Spheres

/-!
# Defect data of complexes and of manifolds agree

Up to dimension four, defect data whose spheres are labelled complexes are the same as defect data
whose spheres are topological manifolds with smooth strata.  In dimension `n` this holds as soon as
labelled complexes and stratified manifolds have the same spheres of all dimensions below `n`
(`DefectTQFT.existsUnique_equiv_of_spheresAgree`).  It contains that all smooth structures on the
sphere of dimension `n - 1` are diffeomorphic (`DefectTQFT.nonempty_diffeomorph_of_equiv`), which is
an open problem for `n = 5` and false for `n = 8`.

## Main result

* `DefectTQFT.existsUnique_equiv_manifoldDefectData`
-/

universe u

namespace DefectTQFT

/-- Below dimension four labelled complexes and stratified manifolds have the same spheres. -/
theorem spheresAgreeBelow {n : ℕ} (hn : n ≤ 4) : SpheresAgreeBelow.{u} n := fun m hm D F h => by
  match m, D, F, h with
  | 0, D, F, _ => exact spheresAgree_zero D F
  | _ + 1, _, _, h => exact spheresAgree (by omega) h

/-- **Defect data are those of manifolds with smooth strata**, up to dimension four: exactly one
bijection takes data with labels of top dimension to data with the same labels whose spheres are
triangulated by the given ones. -/
theorem existsUnique_equiv_manifoldDefectData {n : ℕ} (hn : n ≤ 4) :
    ∃! e : {D : DefectData.{u} n // Nonempty (D.Label (Fin.last n))} ≃ ManifoldDefectData.{u} n,
      ∀ D, (e D).Label = D.1.Label ∧
        ∀ F, D.1.IsTriangulationOf F ↔ e D = ⟨D.1.Label, D.2, F⟩ :=
  existsUnique_equiv_of_spheresAgree (spheresAgreeBelow hn)

end DefectTQFT
