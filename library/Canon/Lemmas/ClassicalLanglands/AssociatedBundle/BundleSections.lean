import Canon.ClassicalLanglands.AssociatedDeRham
import Canon.Lemmas.ClassicalLanglands.AssociatedBundle.AlongSection

/-!
# Global sections of the bundles of a trivial torsor

A section `σ` of the torsor of a local system over a ring `R` identifies the global sections of an
associated bundle with the functions on `X_R` with values in the representation, by `s ↦ s ∘ σ`.

## Main results

* `ClassicalLanglands.LocalSystemPoint.exists_bundleSections_equiv`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory TopologicalSpace TensorProduct Opposite AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor

namespace AlgebraicGeometry.SchemeTorsor

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Y : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}
  {σ : Y ⟶ P.tot} (hσ : σ ≫ P.proj = 𝟙 Y) (V : FDComod.{u, u} k H)

theorem valuesAlong_smul {U : Y.left.Opens} (c : Γ(Y.left, U))
    (s : ClassicalLanglands.equivariantSections Y.hom P.proj.left P.schemeAct P.schemeAct_proj
      V U) :
    valuesAlong hσ V U (c • s) =
      (show ClassicalLanglands.overSections Y.hom U from c) • valuesAlong hσ V U s :=
  (congrArg (valuesAlong hσ V U) (Fintype.sum_unique fun _ : Unit => c • s).symm).trans
    ((valuesAlong_sum_smul hσ (fun _ => c) fun _ => s).trans (Fintype.sum_unique _))

end AlgebraicGeometry.SchemeTorsor

namespace ClassicalLanglands.LocalSystemPoint

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))

/-- The base `X_R` of the torsor, for a point over `R`. -/
abbrev base : Over (Spec (CommRingCat.of k)) :=
  X ⊗ (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra)

/-- The scalars of `R` as functions on `X_R`. -/
def baseScalars : A.toBunPoint.algebra →+* overSections A.base.hom ⊤ :=
  Scheme.Modules.globalScalars (R := CommRingCat.of A.toBunPoint.algebra)
    (CartesianMonoidalCategory.snd X _).left

variable {A} {V : FDComod.{u, u} k H}

/-- The scalars of `R` act on the sections of a bundle as functions on `X_R`. -/
theorem bundleSections_smul (r : A.toBunPoint.algebra)
    (s : Γ(A.toBunPoint.torsor.associatedBundle V, ⊤)) :
    r • (show A.bundleSections V from s) =
      (show A.bundleSections V from (show Γ(A.base.left, ⊤) from A.baseScalars r) • s) := by
  refine congrArg (fun a : Γ(A.base.left, ⊤) => (show A.bundleSections V from a • s)) ?_
  refine (ConcreteCategory.congr_hom (A.base.left.presheaf.map_id (op ⊤)) _).trans ?_
  exact congrArg (fun f : A.base.left ⟶ Spec (CommRingCat.of A.toBunPoint.algebra) =>
    Scheme.Modules.globalScalars f r)
      (Category.comp_id (CartesianMonoidalCategory.snd X _).left)

variable (V) in
/-- **The sections of the bundles of a trivial torsor**: a section `σ` of the torsor identifies
them with the functions on `X_R` with values in the representation, linearly over `R`. -/
theorem exists_bundleSections_equiv {σ : A.base ⟶ A.toBunPoint.torsor.tot}
    (hσ : σ ≫ A.toBunPoint.torsor.proj = 𝟙 A.base) :
    ∃ e : A.bundleSections V ≃+ overSections A.base.hom ⊤ ⊗[k] V,
      (∀ s, e s = valuesAlong hσ V ⊤ s) ∧ ∀ r s, e (r • s) = A.baseScalars r • e s :=
  ⟨AddEquiv.ofBijective (AddMonoidHom.mk' (valuesAlong hσ V ⊤) fun _ _ =>
    map_add ((alongSection hσ ⊤).toLinearMap.rTensor V) _ _) (bijective_valuesAlong hσ V ⊤),
      fun _ => rfl, fun r s => (congrArg (valuesAlong hσ V ⊤) (bundleSections_smul r s)).trans
        (valuesAlong_smul hσ V _ s)⟩

end ClassicalLanglands.LocalSystemPoint
