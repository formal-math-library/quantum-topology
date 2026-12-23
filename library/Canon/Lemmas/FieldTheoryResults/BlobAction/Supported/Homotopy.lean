/-
A homeomorphism supported in a ball is homotopic to the identity on diagrams that leave it room.
-/
import Canon.Lemmas.FieldTheoryResults.BlobAction.Supported.Labels
import Canon.Lemmas.FieldTheoryResults.BlobAction.Supported.Prepend
import Mathlib.Algebra.Homology.Homotopy

/-!
# The homotopy that adds the supporting ball

On the diagrams that leave room for a ball `D` on which `f` is supported, putting `D` in front with
the difference of the moved fields and the fields is a chain homotopy from `f_*` to the identity.
It is linear in the fields, over any ring.

## Main results

* `FieldTheoryResults.BlobAction.supportedComplex`: the complex of these diagrams.
* `FieldTheoryResults.BlobAction.supportedHomotopy`: the homotopy.
-/

open Set CategoryTheory BlobComplex BlobComplex.SystemOfFields
  BlobComplex.SystemOfFields.LocalRelations ChainFactorization

universe w

noncomputable section

namespace FieldTheoryResults.BlobAction

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K] (U : S.LocalRelations K)
  {M : Manifold (n + 1)} (c : S.Field M.boundary) (f : homeoRelBoundary M) (D : GluedBlob M)

/-- The complex of the diagrams that leave room for `D`. -/
def supportedComplex : ChainComplex (ModuleCat.{w} K) ℕ :=
  SignedComplex.complex (fun _ B => supportedLabels U c f D B)
    (fun B σ => supportedLabels_comp_perm U c f D B σ) (fun B i => supportedLabels_le U c f D B i)

/-- Its inclusion into the blob complex. -/
def supportedIncl : supportedComplex U c f D ⟶ U.gluedBlobComplex M c :=
  SignedComplex.complexMap (fun B σ => supportedLabels_comp_perm U c f D B σ)
    (fun B σ => U.gluedBlobLabels_comp_perm M c B σ) (fun B i => supportedLabels_le U c f D B i)
    (fun B i => U.gluedBlobLabels_le M c B i) id LinearMap.id
    (fun _ B _ hx => supportedLabels_le_gluedBlobLabels U c f D B hx)

/-- The inclusion on a diagram. -/
theorem supportedIncl_gen {m : ℕ} {B : Fin m → GluedBlob M} {x : S.LinearFields K M}
    (hx : x ∈ supportedLabels U c f D B) :
    ((supportedIncl U c f D).f m).hom
        (SignedComplex.gen _ (fun B σ => supportedLabels_comp_perm U c f D B σ) B x) =
      SignedComplex.gen _ (fun B σ => U.gluedBlobLabels_comp_perm M c B σ) B x :=
  SignedComplex.chainsMap_gen _ _ id LinearMap.id
    (fun _ B _ hx => supportedLabels_le_gluedBlobLabels U c f D B hx) B hx

/-- Gluing along a homeomorphism alone is transporting. -/
theorem glueLinear_homeo {X Y : Manifold (n + 1)} (e : X ≃ₜ Y) :
    S.glueLinear K (.homeo e) = S.mapLinear K e :=
  Finsupp.lhom_ext fun a b => by simp [SystemOfFields.glueLinear, FieldOps.glueAlong]

/-- The action of `f` on a diagram that leaves room for `D`. -/
theorem blobMap_gen_of_supported {m : ℕ} {B : Fin m → GluedBlob M} {x : S.LinearFields K M}
    (hx : x ∈ supportedLabels U c f D B) :
    ((U.blobMap f.1 c c (S.map_boundaryMap_eq_self _ f.2 c)).f m).hom
        (SignedComplex.gen _ (fun B σ => U.gluedBlobLabels_comp_perm M c B σ) B x) =
      SignedComplex.gen _ (fun B σ => U.gluedBlobLabels_comp_perm M c B σ) B
          (S.mapLinear K f.1 x - x) +
        SignedComplex.gen _ (fun B σ => U.gluedBlobLabels_comp_perm M c B σ) B x := by
  have hB0 : (Fin.cons D B : Fin (m + 1) → GluedBlob M) ∘ (0 : Fin (m + 1)).succAbove = B :=
    funext fun i => by simp
  have hdiff : S.mapLinear K f.1 x - x ∈ U.gluedBlobLabels M c B :=
    hB0 ▸ U.gluedBlobLabels_le M c (Fin.cons D B) 0 (mapLinear_sub_mem_cons U B hx)
  have hx' := supportedLabels_le_gluedBlobLabels U c f D B hx
  rw [← SignedComplex.gen_add _ _ B hdiff hx', sub_add_cancel]
  refine (SignedComplex.chainsMap_gen _ (fun B σ => U.gluedBlobLabels_comp_perm M c B σ)
    (pushBlob (GluingSequence.homeo f.1).proj) (S.glueLinear K (.homeo f.1))
    (fun _ B _ hy => U.glueLinear_mem_gluedBlobLabels (.homeo f.1) c c
      (fun v hv => ⟨S.map f.1 v, rfl, by rw [bd_map_homeoRelBoundary f v, hv]⟩) B hy)
    B hx').trans ?_
  rw [glueLinear_homeo]
  rcases pushBlob_comp_eq_self U B hx with rfl | hB
  · rw [map_zero, SignedComplex.gen_zero, SignedComplex.gen_zero]
  · rw [hB]

/-- Adding `D` with the difference of the fields. -/
def supportedHomotopyHom (m : ℕ) :
    (supportedComplex U c f D).X m ⟶ (U.gluedBlobComplex M c).X (m + 1) :=
  ModuleCat.ofHom (prependMap (fun B σ => supportedLabels_comp_perm U c f D B σ)
    (fun B σ => U.gluedBlobLabels_comp_perm M c B σ) D (S.mapLinear K f.1 - LinearMap.id)
    (fun _ B _ hx => mapLinear_sub_mem_cons U B hx) m)

/-- **A supported homeomorphism is homotopic to the identity**: on the diagrams that leave room for
a ball `D` supporting `f`, adding `D` is a chain homotopy from `f_*` to the inclusion. -/
def supportedHomotopy :
    Homotopy (supportedIncl U c f D ≫ U.blobMap f.1 c c (S.map_boundaryMap_eq_self _ f.2 c))
      (supportedIncl U c f D) where
  hom i j := if h : i + 1 = j then
    supportedHomotopyHom U c f D i ≫ eqToHom (congrArg (U.gluedBlobComplex M c).X h) else 0
  zero i j hij := dif_neg hij
  comm i := by
    cases i with
    | zero =>
      rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, dif_pos rfl, eqToHom_refl,
        Category.comp_id, zero_add]
      refine ModuleCat.hom_ext (chains_linearMap_ext
        (fun B σ => supportedLabels_comp_perm U c f D B σ) fun B x hx => ?_)
      show ((U.blobMap f.1 c c (S.map_boundaryMap_eq_self _ f.2 c)).f (0)).hom
          (((supportedIncl U c f D).f (0)).hom
            (SignedComplex.gen _ (fun B σ => supportedLabels_comp_perm U c f D B σ) B x)) =
        ((U.gluedBlobComplex M c).d 1 0).hom ((supportedHomotopyHom U c f D 0).hom
            (SignedComplex.gen _ (fun B σ => supportedLabels_comp_perm U c f D B σ) B x)) + ((supportedIncl U c f D).f (0)).hom
            (SignedComplex.gen _ (fun B σ => supportedLabels_comp_perm U c f D B σ) B x)
      rw [supportedIncl_gen U c f D hx, blobMap_gen_of_supported U c f D hx]
      refine congrArg (· + _) ?_
      simp only [supportedHomotopyHom, supportedComplex, gluedBlobComplex, SignedComplex.complex,
        ModuleCat.hom_ofHom]
      exact (boundary_prependMap_gen_zero _ _ (fun B i => U.gluedBlobLabels_le M c B i) D
        (S.mapLinear K f.1 - LinearMap.id) (fun _ B _ hx => mapLinear_sub_mem_cons U B hx) hx).symm
    | succ m =>
      rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex, dif_pos rfl, dif_pos rfl,
        eqToHom_refl, Category.comp_id, eqToHom_refl, Category.comp_id]
      refine ModuleCat.hom_ext (chains_linearMap_ext
        (fun B σ => supportedLabels_comp_perm U c f D B σ) fun B x hx => ?_)
      show ((U.blobMap f.1 c c (S.map_boundaryMap_eq_self _ f.2 c)).f (m + 1)).hom
          (((supportedIncl U c f D).f (m + 1)).hom
            (SignedComplex.gen _ (fun B σ => supportedLabels_comp_perm U c f D B σ) B x)) =
        ((supportedHomotopyHom U c f D m).hom (((supportedComplex U c f D).d (m + 1) m).hom
            (SignedComplex.gen _ (fun B σ => supportedLabels_comp_perm U c f D B σ) B x)) +
          ((U.gluedBlobComplex M c).d (m + 1 + 1) (m + 1)).hom ((supportedHomotopyHom U c f D (m + 1)).hom
            (SignedComplex.gen _ (fun B σ => supportedLabels_comp_perm U c f D B σ) B x))) + ((supportedIncl U c f D).f (m + 1)).hom
            (SignedComplex.gen _ (fun B σ => supportedLabels_comp_perm U c f D B σ) B x)
      rw [supportedIncl_gen U c f D hx, blobMap_gen_of_supported U c f D hx]
      refine congrArg (· + _) ?_
      simp only [supportedHomotopyHom, supportedComplex, gluedBlobComplex, SignedComplex.complex,
        ChainComplex.of_d, ModuleCat.hom_ofHom]
      exact (boundary_prependMap_gen_succ _ _ (fun B i => supportedLabels_le U c f D B i)
        (fun B i => U.gluedBlobLabels_le M c B i) D
        (S.mapLinear K f.1 - LinearMap.id) (fun _ B _ hx => mapLinear_sub_mem_cons U B hx) hx).symm

end FieldTheoryResults.BlobAction

end
