import Canon.AlgebraicGeometry.Prestack.SeparatedScheme
import Canon.DerivedGeometry.PrestackProduct
import Canon.Lemmas.DerivedGeometry.AffineMorphism.LeftFibration
import Canon.Lemmas.DerivedGeometry.ArtinStack.FibreProducts
import Canon.Lemmas.DerivedGeometry.ArtinStack.LevelEquivalences

/-!
# Base changes to affine schemes along equivalences

Equivalences of the source and of the target of a map of prestacks induce equivalences of its base
changes to affine schemes.  So the base changes of the diagonal of a prestack may be formed in its
square or in the simplicial set of pairs of points over one algebra.

## Main results

* `ComplementaryLemmas.DerivedArtin.exists_isEquivalence_pointFibreProduct`
* `ComplementaryLemmas.DerivedArtin.exists_isEquivalence_baseChange_diagonal`
* `ComplementaryLemmas.DerivedArtin.exists_isStronglyInitial_baseChange_of_hasAffineDiagonal`
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack ComplementaryLemmas.DerivedScheme

namespace ComplementaryLemmas.DerivedArtin

/-- **Base changes to affine schemes along equivalences.**  Let `F` be an equivalence of the targets
of `f` and `f'` and `G` one of their sources.  Then the base changes of `f` and `f'` to the affine
schemes of points that correspond under `F` are equivalent. -/
theorem exists_isEquivalence_pointFibreProduct {B V V' X X' : SSet.{u}} [Quasicategory B]
    {f : V ⟶ X} {f' : V' ⟶ X'} {q : X ⟶ B} {q' : X' ⟶ B}
    (hq : leftFibrations q) (hq' : leftFibrations q') {F : X ⟶ X'} (hF : IsEquivalence F)
    (hFq : F ≫ q' = q) {G : V ⟶ V'} (hG : IsEquivalence G) (h : G ≫ f' = f ≫ F) {x : X _⦋0⦌}
    {x' : X' _⦋0⦌} (j : Edge x' (F.app _ x)) (hj : IsInvertibleEdge j) :
    ∃ Φ : (pointFibreProduct f x : SSet.{u}) ⟶ (pointFibreProduct f' x' : SSet.{u}),
      Φ ≫ (pointFibreProduct f' x').ι ≫ fst _ _ = ((pointFibreProduct f x).ι ≫ fst _ _) ≫ G ∧
        IsEquivalence Φ := by
  have := quasicategory_of_leftFibrations hq
  have := quasicategory_of_leftFibrations hq'
  obtain ⟨g, hg, hge⟩ := exists_isEquivalence_slices hq hq' hFq j hj
  let sq := isPullback_fibreProduct f (altSlice.forget (SSet.const x : Δ[0] ⟶ X))
  let sq' := isPullback_fibreProduct f' (altSlice.forget (SSet.const x' : Δ[0] ⟶ X'))
  let Φ : (pointFibreProduct f x : SSet.{u}) ⟶ (pointFibreProduct f' x' : SSet.{u}) :=
    sq'.lift (((pointFibreProduct f x).ι ≫ fst _ _) ≫ G) (((pointFibreProduct f x).ι ≫ snd _ _) ≫ g)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ((sq.w_assoc _).trans
        ((congrArg (_ ≫ ·) hg).symm.trans (Category.assoc _ _ _).symm))))
  exact ⟨Φ, sq'.lift_fst _ _ _, isEquivalence_of_isPullback sq sq'
    (altSlice.leftFibrations_forget _) (altSlice.leftFibrations_forget _) hF hG h hge hg
    (sq'.lift_fst _ _ _) (sq'.lift_snd _ _ _)⟩

variable {k : Type u} [CommRing k]

/-- The pairs of points of `Y` over one algebra, as the points of its square. -/
noncomputable abbrev pairsIso (Y : Prestack k) :
    (DerivedGeometry.fibreProduct Y.proj Y.proj : SSet.{u + 1}) ≅ pullback Y.proj Y.proj :=
  (isPullback_fibreProduct Y.proj Y.proj).isoPullback

/-- The base changes of the diagonal of a prestack, formed in its square or in the simplicial set of
pairs of points, are equivalent. -/
theorem exists_isEquivalence_baseChange_diagonal (Y : Prestack k)
    (p : (DerivedGeometry.fibreProduct Y.proj Y.proj : SSet.{u + 1}) _⦋0⦌) :
    ∃ Φ : diagonalFibre Y.obj p ⟶
      (baseChange (prod.lift (𝟙 Y) (𝟙 Y)) ((pairsIso Y).hom.app _ p)).obj,
      InfinityCat.IsEquivalence Φ.left := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  have := quasicategory_of_leftFibrations (leftFibrations_fibreProduct_self Y.property)
  have h₁ : (pairsIso Y).hom ≫ pullback.fst _ _ =
      (DerivedGeometry.fibreProduct Y.proj Y.proj).ι ≫ fst _ _ := IsPullback.isoPullback_hom_fst _
  have h₂ : (pairsIso Y).hom ≫ pullback.snd _ _ =
      (DerivedGeometry.fibreProduct Y.proj Y.proj).ι ≫ snd _ _ := IsPullback.isoPullback_hom_snd _
  have hd : 𝟙 Y.points ≫ pullback.lift (𝟙 Y.points) (𝟙 Y.points) rfl =
      diagonal Y.proj ≫ (pairsIso Y).hom := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, h₁, pullback.lift_fst]
      rfl
    · rw [Category.assoc, Category.assoc, h₂, pullback.lift_snd]
      rfl
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_isEquivalence_pointFibreProduct
    (leftFibrations_fibreProduct_self Y.property) (q' := pullback.snd Y.proj Y.proj ≫ Y.proj)
    (prod Y Y).property (isEquivalence_of_isIso (pairsIso Y).hom)
    (by rw [← pullback.condition, reassoc_of% h₁, Category.assoc]) (isEquivalence_of_isIso (𝟙 _)) hd
    (x := p) (Edge.id _) (isInvertibleEdge_id _)
  refine ⟨Over.homMk Φ ?_, hΦe⟩
  have h := congrArg (· ≫ Y.proj) hΦ
  simp only [Category.assoc, Category.id_comp] at h
  exact h

/-- **The base changes of an affine diagonal** to affine schemes are affine schemes. -/
theorem exists_isStronglyInitial_baseChange_of_hasAffineDiagonal {Y : Prestack k}
    (h : HasAffineDiagonal Y.proj) (z : AffineOver (prod Y Y).obj) :
    ∃ c : AffineOver (baseChange (prod.lift (𝟙 Y) (𝟙 Y)) z).obj, IsStronglyInitial c := by
  obtain ⟨p, rfl⟩ : ∃ p, (pairsIso Y).hom.app _ p = z :=
    ⟨(pairsIso Y).inv.app _ z, ConcreteCategory.congr_hom
      (NatTrans.congr_app (pairsIso Y).inv_hom_id (op ⦋0⦌)) z⟩
  obtain ⟨Φ, hΦ⟩ := exists_isEquivalence_baseChange_diagonal Y p
  exact (exists_isStronglyInitial_iff_of_isEquivalence hΦ).1 (h p)

end ComplementaryLemmas.DerivedArtin
