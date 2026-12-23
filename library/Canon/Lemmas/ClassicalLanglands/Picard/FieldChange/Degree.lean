import Canon.Lemmas.ClassicalLanglands.Picard.Degree.OpenImmersion
import Canon.Lemmas.ClassicalLanglands.Picard.FieldChange.Product

/-!
# Degrees of families of line bundles after a change of the base ring

The degree on the fibres of a family of line bundles over an algebra `A` is tested on the maps from
`A` to fields.  These are the same for `A` over `k` and over a `k`-algebra `K`, so a family of line
bundles on the base change `X_K` of a scheme `X` has the same degrees as a family on `X`.

## Main results

* `AlgebraicGeometry.hasFibreDegree_algSpec_iff`: degrees on fibres by maps to fields.
* `ClassicalLanglands.hasFibreDegree_pullback_productFieldChange_iff`: degrees after a change of the
  base ring.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite

noncomputable section

variable {k : Type u} [CommRing k] {X : Over (Spec (.of k))} {d : ℤ}

/-- The degree on the fibres of a family over an algebra is tested on maps of the algebra to
fields. -/
theorem AlgebraicGeometry.hasFibreDegree_algSpec_iff {A : CommAlgCat.{u} k}
    {L : (X ⊗ (algSpec (.of k)).obj (op A)).left.Modules} :
    HasFibreDegree L d ↔ ∀ (F : Type u) [Field F] (ψ : A →+* F),
      letI : Algebra k F := (ψ.comp (algebraMap k A)).toAlgebra
      let f : A ⟶ CommAlgCat.of k F := CommAlgCat.ofHom { ψ with commutes' := fun _ => rfl }
      Scheme.Modules.HasLineDegree (snd X ((algSpec (.of k)).obj (op (.of k F)))).left
        ((Scheme.Modules.pullback (X ◁ (algSpec (.of k)).map f.op).left).obj L) d := by
  refine ⟨fun h F _ ψ => ?_, fun h F _ b s => ?_⟩
  · let : Algebra k F := (ψ.comp (algebraMap k A)).toAlgebra
    intro f
    exact h F ((algSpec (.of k)).obj (op (.of k F))).hom ((algSpec (.of k)).map f.op)
  · obtain ⟨s, _, w⟩ := s
    obtain ⟨ψ, rfl⟩ := Spec.map_surjective s
    obtain rfl : b = Spec.map (CommRingCat.ofHom (ψ.hom.comp (algebraMap k A))) :=
      (Category.comp_id b).symm.trans (w.symm.trans (Spec.map_comp _ _).symm)
    exact h F ψ.hom

/-- **Degrees on the fibres after a change of the base ring**: a line bundle on `X_K × Spec A` over
`K` and its inverse image on `X × Spec A` over `k` have the same degrees. -/
theorem ClassicalLanglands.hasFibreDegree_pullback_productFieldChange_iff {K : Type u} [CommRing K]
    [Algebra k K] {A : CommAlgCat.{u} K}
    {L : (fieldChange K X ⊗ (algSpec (.of K)).obj (op A)).left.Modules} :
    HasFibreDegree (X := X) (S := scalarSpec k K A)
      ((Scheme.Modules.pullback (productFieldChange K X A).hom).obj L) d ↔ HasFibreDegree L d := by
  rw [hasFibreDegree_algSpec_iff, hasFibreDegree_algSpec_iff]
  refine forall_congr' fun F => forall_congr' fun _ => forall_congr' fun ψ => ?_
  let : Algebra K F := (ψ.comp (algebraMap K A)).toAlgebra
  let B := CommAlgCat.of K F
  let f : A ⟶ B := CommAlgCat.ofHom { ψ with commutes' := fun _ => rfl }
  let σ := productFieldChange K X B
  let M := (Scheme.Modules.pullback (fieldChange K X ◁ (algSpec (.of K)).map f.op).left).obj L
  let N := (Scheme.Modules.pullback (X ◁ (algSpec (.of k)).map
    ((CommAlgCat.restrictScalarsAlgebraMap k K).map f).op).left).obj
      ((Scheme.Modules.pullback (productFieldChange K X A).hom).obj L)
  have i : N ≅ (Scheme.Modules.pullback σ.hom).obj M :=
    (Scheme.Modules.pullbackComp _ _).app L ≪≫ (Scheme.Modules.pullbackCongr
      (productFieldChange_naturality K X f).symm).app L ≪≫
        ((Scheme.Modules.pullbackComp _ _).app L).symm
  let q := (snd X (scalarSpec k K B)).left
  let q' := (snd (fieldChange K X) ((algSpec (.of K)).obj (op B))).left
  change N.HasLineDegree (K := F) q d ↔ M.HasLineDegree (K := F) q' d
  have hq : σ.hom ≫ q' = q := productFieldChange_hom_snd K X
  rw [← hq]
  exact ⟨fun h => (Scheme.Modules.hasLineDegree_pullback_iff σ.hom).1 (h.of_iso i),
    fun h => ((Scheme.Modules.hasLineDegree_pullback_iff σ.hom).2 h).of_iso i.symm⟩

end
