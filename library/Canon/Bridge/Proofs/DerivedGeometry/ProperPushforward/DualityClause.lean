import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransform.Mates
import Canon.DerivedGeometry.CanonicalSheaf
import Canon.Lemmas.DerivedGeometry.IndCoherent.GroundSpectrum
import Canon.Lemmas.DerivedGeometry.ProperPushforward.DiagonalAffine
import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.Operators.ColourPairing
import Canon.Lemmas.InfinityCat.UnitVertexObject

/-!
# The duality clause of proper pushforward to a point

The structure sheaf of a point is coherent, as a point is classical: its only affine open that is
not empty is itself.  So a sheaf that represents, on homotopy categories, the maps from
pushforwards to the unit gives, once it is coherent and canonical, the pairing with the coherent
unit sheaf that the theorem on proper pushforward needs.

## Main results

* `DerivedGeometry.Prestack.structureSheaf_mem_coherentObjects_of_isPoint`;
* `DerivedGeometry.Prestack.exists_duality_pairing`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {X Y : Prestack k}

/-- The affine opens of a point have discrete algebras. -/
theorem isTruncated_of_isPoint (hY : InfinityCat.IsEquivalence Y.proj) :
    ∀ y, IsAffineOpenPoint Y y → animatedAlgebras.IsTruncated 0 (Y.proj.app _ y) := by
  have := animatedAlgebras.quasicategory k
  have hp := trivialFibrations_proj hY
  obtain ⟨σ, hσ⟩ := exists_section_of_trivialFibrations hp
  let a := (toAnimated k).app _ (algebraVertex (groundSemifree k))
  have hxa : Y.proj.app _ (σ.app _ a) = a :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hσ _) a
  have hx : IsStronglyInitial (σ.app _ a) :=
    (isStronglyInitial_app_iff_of_trivialFibration hp _).1 (hxa.symm ▸
      (isEquivalence_toAnimated k).isStronglyInitial_app (isStronglyInitial_groundSemifree k))
  intro y ⟨P, hP, hyP, hinit⟩ m hm
  have hF : IsField ((animatedAlgebras.piZeroChain a).obj (0 : Fin 1)) :=
    MulEquiv.isField (Field.toIsField k) (RingEquiv.ofBijective _
      (GroundSpectrum.bijective_algebraMap_piZero k)).symm.toMulEquiv
  rcases AffineOpens.empty_or_invertible hx (by rw [hxa]; exact hF) hP hyP hinit with h | ⟨e, he⟩
  · exact Module.subsingleton ((animatedAlgebras.piZeroChain
      (Y.proj.app _ y)).obj (0 : Fin 1)) _
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have key : ∀ {v w : (animatedAlgebras k) _⦋0⦌} (e : Edge v w), IsInvertibleEdge e → v = a →
      Subsingleton (animatedAlgebras.homotopyGroup (m + 1) w (0 : Fin 1)) := by
    rintro v w e he rfl
    exact AffineOpens.subsingleton_homotopyGroup_of_invertible e he
      (GroundSpectrum.bijective_algebraMap_piZero k).2
      (GroundSpectrum.subsingleton_homotopyGroup k (m + 1) m.succ_pos)
  exact key e he hxa

/-- The structure sheaf of a point is coherent. -/
theorem structureSheaf_mem_coherentObjects_of_isPoint (hY : InfinityCat.IsEquivalence Y.proj) :
    structureSheaf Y ∈ coherentObjects Y := by
  have hcl := isTruncated_of_isPoint hY
  refine ⟨⟨0, 0, fun y hy a n hn => ?_⟩, fun y hy a =>
    (isCoherent_structureSheaf Y y (hcl _ hy) a).2⟩
  rcases hn with hn | hn
  · exact homologyVanishes_structureSheaf_of_neg Y y hn a
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn.le
    exact homologyVanishes_structureSheaf_of_subsingleton Y y (hcl _ hy m (by omega)) a

variable [SSet.Quasicategory (DGAlgebra k)] (hq : IsCoCartesianFamily (moduleFamilyProj k))

/-- **The duality clause.**  For a map `f` to a point, a coherent canonical sheaf that represents
on homotopy categories the maps from pushforwards to the unit pairs with the unit sheaf of the
point. -/
theorem exists_duality_pairing (f : X ⟶ Y) (hY : InfinityCat.IsEquivalence Y.proj) {d : ℕ}
    {Γ} (adjπ : colourPullback hq f ⊣ Γ) {E} (ε : Γ.obj E ⟶ 𝟙_ _)
    (hε : ∀ c, Function.Bijective fun g : c ⟶ E => Γ.map g ≫ ε)
    (ω : (coherentSheaves X) _⦋0⦌) (hω : IsCanonicalSheafInDegree X d d ω.1)
    (i : colourAt (qcohMonoidal hq X) ω.1 ≅ E) :
    ∃ O : (coherentSheaves Y) _⦋0⦌, InfinityCat.IsUnitVertex (qcohProj Y) O.1.1 ∧
      ∃ ω : (coherentSheaves X) _⦋0⦌, IsCanonicalSheafInDegree X d d ω.1 ∧
        ∀ hX hY (fqc : (⟨(QCoh X : SSet.{u + 1}), hX⟩ : SSet.QCat.{u + 1}) ⟶
            ⟨(QCoh Y : SSet.{u + 1}), hY⟩),
          Nonempty (InfinityCat.Adjunction (ObjectProperty.homMk (underlyingPullback f)) fqc) →
          ∃ ε : hoObj (fqc.hom.app _ ω.1) ⟶ hoObj O.1, ∀ c : (coherentSheaves X) _⦋0⦌,
            Function.Bijective fun g : hoObj c.1 ⟶ hoObj ω.1 =>
              (hoFunctor.map fqc.hom).toFunctor.map g ≫ ε := by
  refine ⟨⟨structureSheaf Y, (vertex_mem_fullSubcomplex_iff _).2
    (structureSheaf_mem_coherentObjects_of_isPoint hY)⟩, isUnitVertex_structureSheaf Y, ω, hω,
    fun _ _ fqc ⟨adj⟩ => ?_⟩
  obtain ⟨ε', hε'⟩ := exists_pairing_of_colour (isSymmetricMonoidalFunctor_pullback hq f) adjπ ε hε
    ((isUnitVertex_structureSheaf Y).isUnitObject (qcohMonoidal hq Y).isSymmetricMonoidal) i adj
  exact ⟨ε', fun c => hε' c.1⟩

end DerivedGeometry.Prestack
