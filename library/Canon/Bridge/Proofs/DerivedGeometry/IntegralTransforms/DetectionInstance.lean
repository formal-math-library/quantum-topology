import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.PerfectPushforward
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.SliceDetection
import Canon.Lemmas.DerivedGeometry.SimplicialModules.Proofs.BaseChangeColimits
import Canon.Lemmas.DerivedGeometry.SimplicialModules.Proofs.TensorColimits

/-!
# Pushforward and detection on fibre products of perfect stacks, over any commutative ring

Let the quasi-coherent sheaves be, compatibly with pullback, the sheaves of a family of modules
over animated algebras, and let `f : X ⟶ Y` and `g : Z ⟶ Y` be maps of prestacks with `X` and `Y`
perfect.  Then pullback to the fibre product of the path replacement of `g` with `f` has a
cocontinuous right adjoint, and tensor products of pullbacks of dualisable generators detect zero
sheaves there (Ben-Zvi, Francis and Nadler, proof of Proposition 3.24).

## Main results

* `DerivedGeometry.Prestack.exists_qcPushforward_pathReplacement_detection`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators

noncomputable section

namespace DerivedGeometry.Prestack

/-- **Pushforward to the path replacement preserves small colimits, and exterior products detect
zero sheaves**, over any commutative ring, for sheaves of a family of modules. -/
theorem exists_qcPushforward_pathReplacement_detection {k : Type u} [CommRing k]
    [Quasicategory (animatedAlgebras k)]
    (hq : IsCoCartesianFamily (simplicialModuleFamilyProj k))
    {M : SSet.{u + 1}} {q₂ : M ⟶ animatedAlgebras k ⊗ NFin.{u + 1}}
    (hp : FamilySheaves.IsModuleFamily q₂)
    (D : ∀ Y : Prestack k,
      (coCartesianSections q₂ (Y.proj ▷ NFin.{u + 1}) : SSet.{u + 1}) ⟶ QCTensor Y)
    (hD : ∀ Y : Prestack k,
      IsEquivalenceOver (coCartesianSectionsProj q₂ (Y.proj ▷ NFin.{u + 1})) (qcProj Y) (D Y))
    (hDs : ∀ Y : Prestack k,
      IsSymMonFunctor (coCartesianSectionsProj q₂ (Y.proj ▷ NFin.{u + 1})) (qcProj Y) (D Y))
    (hnat : ∀ {X Y : Prestack k} (f : X ⟶ Y),
      D Y ≫ qcPullback f = FamilySheaves.pullback q₂ (Hom.points f) (Hom.points_proj f) ≫ D X)
    {X Y Z : Prestack k} (f : X ⟶ Y) (g : Z ⟶ Y) (hX : IsPerfectQC X) (hY : IsPerfectQC Y) :
    ∃ G : underlyingQCat (qcMonoidal hq (fibreProduct (pathReplacement.proj g) f)) ⟶
        underlyingQCat (qcMonoidal hq (pathReplacement g)),
      Nonempty (InfinityCat.Adjunction (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq
        (fibreProduct.fst (pathReplacement.proj g) f))) G) ∧
      SSet.PreservesSmallColimits.{u} G.hom ∧
      ∀ {ι κ : Type u}
        (m : ι → Colours (isOperatorCategory_homotopyIndex (qcMonoidal hq (pathReplacement g))))
        (n : κ → Colours (isOperatorCategory_homotopyIndex (qcMonoidal hq X))),
        (∀ i, ∃ d, Nonempty (ExactPairing (m i) d)) →
        (∀ j, ∃ d, Nonempty (ExactPairing (n j) d)) →
        (∀ W, (∀ i, Subsingleton (m i ⟶ W)) → Limits.IsZero W) →
        (∀ W, (∀ j, Subsingleton (n j ⟶ W)) → Limits.IsZero W) →
        ∀ W, (∀ i j, Subsingleton
          ((colourMap (C := qcMonoidal hq (pathReplacement g))
              (D := qcMonoidal hq (fibreProduct (pathReplacement.proj g) f))
              (isSymmetricMonoidalFunctor_qcPullback hq
                (fibreProduct.fst (pathReplacement.proj g) f))).obj (m i) ⊗
            (colourMap (C := qcMonoidal hq X)
              (D := qcMonoidal hq (fibreProduct (pathReplacement.proj g) f))
              (isSymmetricMonoidalFunctor_qcPullback hq
                (fibreProduct.snd (pathReplacement.proj g) f))).obj (n j) ⟶ W)) →
            Limits.IsZero W := by
  have hmod := fun A K hK =>
    isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj (k := k) A K hK
  have hπ := pathReplacement.leftFibrations_points g
  obtain ⟨G, adj, hG, hbc⟩ := exists_qcPushforward_fst_of_perfect hq D hD hDs hnat hp hmod f
    (pathReplacement.proj g) hX hY hπ
  choose G' adj' _hG' using fun z : (simplicialPointsOf (pathReplacement g) : SSet.{u + 1}) _⦋0⦌ =>
    exists_qcPushforward_slice_fst_of_perfect hq D hD hDs hnat hp hmod f
      (pathReplacement.proj g) hX hY hπ z.1.1
  choose Gv adjv _hcol hcons using fun z => exists_qcPushforward_slice hq D hD hnat hp f hY.1
    (pathReplacement.proj g) hπ z
  exact ⟨G, ⟨adj⟩, hG, fun m n _ hn hmdet hndet W hW =>
    isZero_of_exterior_products_slices hq f (pathReplacement.proj g) adj G' adj'
      (fun z s hs => hbc z.1.1 (adj' z) s hs) Gv adjv hcons m n hn hmdet hndet W hW⟩

end DerivedGeometry.Prestack

end
