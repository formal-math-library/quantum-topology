/-
Operations on formal complexes commute with changes of the coefficient categories.
-/
import Canon.Lemmas.BarNatan.ComplexOperation
import Canon.Lemmas.BarNatan.CubeMatrix
import Canon.Lemmas.BarNatan.BracketOperation
import Canon.Lemmas.FurtherNotions.AnnularCobordism.MatEquivalence

/-!
# Change of coefficients for the operations on formal complexes

An additive functor `G` extends to formal complexes, entry by entry, and respects homotopy
equivalence.  If additive functors `K i` in the slots and `G` on the values intertwine two
functors `F` and `H` that are additive in each slot, then `G` carries the tensor-type complex of
`F` on formal complexes `Ω i` to the tensor-type complex of `H` on the images of the `Ω i`.

## Main definitions and results

* `BarNatan.komMapMat G`: the functor that `G` induces on formal complexes.
* `BarNatan.nonempty_komH_iso_komMapMat`: it respects isomorphism modulo homotopy.
* `BarNatan.nonempty_komMapMat_complexOperation_iso`: it commutes with the operations.
-/

open CategoryTheory

namespace BarNatan

universe v u u' u₁ u₂

section Map

variable {A : Type u} [Category.{v} A] [Preadditive A]
variable {B : Type u'} [Category.{v} B] [Preadditive B]

/-- The functor on formal complexes of formal direct sums that applies an additive functor to
every summand and to every entry. -/
noncomputable def komMapMat (G : A ⥤ B) [G.Additive] : Kom (Mat_ A) ⥤ Kom (Mat_ B) :=
  (finiteLength (Mat_ B)).lift
    ((finiteLength (Mat_ A)).ι ⋙ G.mapMat_.mapHomologicalComplex (ComplexShape.up ℤ))
    fun K => K.property.imp fun _ => Exists.imp fun _ h i hi => G.mapMat_.map_isZero (h i hi)

/-- The extension of an additive functor to formal complexes respects isomorphism modulo
homotopy. -/
theorem nonempty_komH_iso_komMapMat (G : A ⥤ B) [G.Additive] {K L : Kom (Mat_ A)}
    (h : Nonempty ((⟨K⟩ : KomH (Mat_ A)) ≅ ⟨L⟩)) :
    Nonempty ((⟨(komMapMat G).obj K⟩ : KomH (Mat_ B)) ≅ ⟨(komMapMat G).obj L⟩) :=
  (KomH.nonempty_iso_iff _ _).2
    ⟨G.mapMat_.mapHomotopyEquiv (Classical.choice ((KomH.nonempty_iso_iff _ _).1 h))⟩

/-- An additive functor applied to an entry of an identity matrix gives the corresponding entry
of the identity matrix of the image. -/
theorem map_id_mat_apply (G : A ⥤ B) [G.Additive] (M : Mat_ A) (x y : M.ι) :
    G.map ((𝟙 M : Mat_.Hom M M) x y) =
      (𝟙 (G.mapMat_.obj M) : Mat_.Hom (G.mapMat_.obj M) (G.mapMat_.obj M)) x y := by
  have h : G.mapMat_.map (𝟙 M) = 𝟙 (G.mapMat_.obj M) := G.mapMat_.map_id M
  exact congrFun (congrFun h x) y

end Map

section Operation

variable {ι : Type} [Fintype ι] [LinearOrder ι]
variable {C : ι → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
variable {D : ι → Type u'} [∀ i, Category.{v} (D i)] [∀ i, Preadditive (D i)]
variable {C' : Type u₁} [Category.{v} C'] [Preadditive C']
variable {E : Type u₂} [Category.{v} E] [Preadditive E]

/-- **The operations on formal complexes commute with changes of coefficients.**  If
`F ⋙ G` is naturally isomorphic to the functor that applies `K i` in the slot `i` and then `H`,
then applying `G` to the complex that `F` makes of formal complexes `Ω i` gives the complex that
`H` makes of their images under the functors `K i`. -/
theorem nonempty_komMapMat_complexOperation_iso {F : (∀ i, C i) ⥤ C'} {H : (∀ i, D i) ⥤ E}
    (hF : IsSlotAdditive F) (hH : IsSlotAdditive H) (K : ∀ i, C i ⥤ D i)
    [∀ i, (K i).Additive] (G : C' ⥤ E) [G.Additive] (α : F ⋙ G ≅ Functor.pi K ⋙ H)
    (Ω : ∀ i, Kom (Mat_ (C i))) :
    Nonempty ((komMapMat G).obj (complexOperation F Ω) ≅
      complexOperation H fun i => (komMapMat (K i)).obj (Ω i)) := by
  set Ω' : ∀ i, Kom (Mat_ (D i)) := fun i => (komMapMat (K i)).obj (Ω i) with hΩ'
  let S : ι → Finset ℤ := fun i => nonzeroDegrees (Ω i)
  have hS : ∀ i q, q ∉ S i → Limits.IsZero ((Ω' i).obj.X q) := fun i q hq =>
    (K i).mapMat_.map_isZero (isZero_of_notMem_nonzeroDegrees (Ω i) q hq)
  let e₁ : ((komMapMat G).obj (complexOperation F Ω)).obj ≅
      operationComplex H (fun i => (Ω' i).obj) S :=
    complexIsoOfEquiv (K := ((komMapMat G).obj (complexOperation F Ω)).obj)
      (L := operationComplex H (fun i => (Ω' i).obj) S) (fun _ => Equiv.refl _)
      (fun _ x => α.app fun i => (flatObj (Ω i).obj (S i)).X (x.1 i))
      (by
        intro j a b
        have hK : ((((komMapMat G).obj (complexOperation F Ω)).obj.d j (j + 1) :
            Mat_.Hom _ _) a b) =
            G.map (operationEntry F (fun i => (Ω i).obj) S a.1 b.1) :=
          congrArg G.map (operationComplex_d_apply hF _ S j (j + 1) a b)
        have hL : ((operationComplex H (fun i => (Ω' i).obj) S).d j (j + 1) : Mat_.Hom _ _)
            a b = operationEntry H (fun i => (Ω' i).obj) S a.1 b.1 :=
          operationComplex_d_apply hH (fun i => (Ω' i).obj) S j (j + 1) a b
        refine (congrArg (fun m => m ≫ _) hK).trans (Eq.trans ?_
          (congrArg (fun m => _ ≫ m) hL.symm))
        unfold operationEntry
        rw [Functor.map_sum]
        refine (Preadditive.sum_comp _ _ _).trans (Eq.trans ?_
          (Preadditive.comp_sum _ _ _).symm)
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Functor.map_zsmul]
        refine (Preadditive.zsmul_comp _ _ _).trans (Eq.trans ?_
          (Preadditive.comp_zsmul _ _ _).symm)
        refine congrArg (_ • ·) ((α.hom.naturality _).trans (congrArg (_ ≫ H.map ·) ?_))
        funext l
        refine (apply_ite (K l).map (l = i) _ _).trans ?_
        split_ifs
        · rfl
        · exact map_id_mat_apply (K l) (flatObj (Ω l).obj (S l)) (a.1 l) (b.1 l))
  exact ⟨ObjectProperty.isoMk _ (e₁ ≪≫ operationComplexIso hH _ S
    (fun i => nonzeroDegrees (Ω' i)) hS fun i => isZero_of_notMem_nonzeroDegrees (Ω' i))⟩

end Operation

end BarNatan
