import Canon.Lemmas.DerivedGeometry.AnimatedDG.Conservative
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ProductFlat
import Canon.Lemmas.InfinityCat.HoEquivalence

/-!
# Homology of naturally equivalent edges of dg algebras

Vertices of dg algebras that are isomorphic in the homotopy category are connected by maps
bijective on homology, and naturally equivalent diagrams have edges whose maps agree on homology
up to such maps.

## Main results

* `DerivedGeometry.exists_quasiIso_of_areNaturallyEquivalent`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite CommDGAlgCat InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X Y : (semifreeAlgebras k).Obj}

/-- An isomorphism of the homotopy category is the class of a map bijective on homology. -/
theorem exists_isHomologyBijective_of_iso
    (i : HomotopyCategory.mk (V := (SSet.truncation 2).obj (DGAlgebra k))
        (CoherentNerve.vertexOf X) ≅ HomotopyCategory.mk (CoherentNerve.vertexOf Y)) :
    ∃ a : X.1 ⟶ Y.1, IsHomologyBijective a ∧ classOfHom (homOfMap a) = i.hom := by
  obtain ⟨f, hf⟩ := exists_classOfHom_eq i.hom
  obtain ⟨g, hg⟩ := exists_classOfHom_eq i.inv
  obtain ⟨a, rfl⟩ := exists_homOfMap_eq f
  obtain ⟨b, rfl⟩ := exists_homOfMap_eq g
  have key : ∀ {Z W : (semifreeAlgebras k).Obj} (p : Z.1 ⟶ W.1) (q : W.1 ⟶ Z.1),
      classOfHom (homOfMap p) ≫ classOfHom (homOfMap q) = 𝟙 _ →
      ∀ (n : ℤ) (c : Z.1.homologyModule n),
        homologyModuleMap q n (homologyModuleMap p n c) = c := fun {Z W} p q h n c => by
    rw [← homologyModuleMap_comp_apply]
    have h' : classOfHom (homOfMap (p ≫ q)) = classOfHom (homOfMap (𝟙 Z.1)) := by
      rw [homOfMap_comp, ← classOfHom_comp, h, homOfMap_id, classOfHom, edgeOfHom_id]
      exact (HomotopyCategory.homMk_id _).symm
    refine (homologyModuleMap_eq_of_classOfHom_eq h'.symm n c).trans ?_
    obtain ⟨z, rfl⟩ := toHomologyModule_surjective (A := Z.1) n c
    rfl
  refine ⟨a, isHomologyBijective_of_bijective_homologyModuleMap a fun n =>
    Function.bijective_iff_has_inverse.2 ⟨homologyModuleMap b n, fun c => ?_, fun c => ?_⟩, hf⟩
  · exact key a b (by rw [hf, hg, i.hom_inv_id]) n c
  · exact key b a (by rw [hf, hg, i.inv_hom_id]) n c

/-- **Naturally equivalent edges.** The maps of the values at an edge of two naturally equivalent
diagrams agree on `H₀` after maps bijective on homology of the sources and targets. -/
theorem exists_quasiIso_of_areNaturallyEquivalent {K : SSet.{u + 1}} [Quasicategory K]
    {F G : K ⟶ DGAlgebra k} (h : AreNaturallyEquivalent F G) {v w : K _⦋0⦌} (e : Edge v w)
    {T P S Q : (semifreeAlgebras k).Obj} (g : T.1 ⟶ P.1) (g' : S.1 ⟶ Q.1)
    (hg : F.app _ e.edge = (edgeOfHom T P (homOfMap g)).edge)
    (hg' : G.app _ e.edge = (edgeOfHom S Q (homOfMap g')).edge) :
    ∃ (a : S.1 ⟶ T.1) (q : Q.1 ⟶ P.1), IsHomologyBijective a ∧ IsHomologyBijective q ∧
      ∀ (n : ℤ) (c : S.1.homologyModule n),
        homologyModuleMap (a ≫ g) n c = homologyModuleMap (g' ≫ q) n c := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have ends : ∀ (H : K ⟶ DGAlgebra k) {A B : (semifreeAlgebras k).Obj} (p : A.1 ⟶ B.1),
      H.app _ e.edge = (edgeOfHom A B (homOfMap p)).edge →
        H.app _ v = CoherentNerve.vertexOf A ∧ H.app _ w = CoherentNerve.vertexOf B :=
    fun H A B p hp => ⟨((e.map H).src_eq.symm.trans ((congrArg _ hp).trans
        (edgeOfHom A B (homOfMap p)).src_eq)),
      ((e.map H).tgt_eq.symm.trans ((congrArg _ hp).trans
        (edgeOfHom A B (homOfMap p)).tgt_eq))⟩
  obtain ⟨η⟩ := h.nonempty_iso_hoFunctor
  suffices key : ∀ {x y x' y' : (DGAlgebra k) _⦋0⦌} (p : Edge x y) (p' : Edge x' y')
      (i : HomotopyCategory.mk (V := (SSet.truncation 2).obj (DGAlgebra k)) x ≅
        HomotopyCategory.mk x') (j : HomotopyCategory.mk
          (V := (SSet.truncation 2).obj (DGAlgebra k)) y ≅ HomotopyCategory.mk y'),
      HomotopyCategory.homMk p.toTruncated ≫ j.hom = i.hom ≫ HomotopyCategory.homMk p'.toTruncated →
      x = CoherentNerve.vertexOf T → y = CoherentNerve.vertexOf P →
      x' = CoherentNerve.vertexOf S → y' = CoherentNerve.vertexOf Q →
      p.edge = (edgeOfHom T P (homOfMap g)).edge → p'.edge = (edgeOfHom S Q (homOfMap g')).edge →
      ∃ (a : S.1 ⟶ T.1) (q : Q.1 ⟶ P.1), IsHomologyBijective a ∧ IsHomologyBijective q ∧
        ∀ (n : ℤ) (c : S.1.homologyModule n),
          homologyModuleMap (a ≫ g) n c = homologyModuleMap (g' ≫ q) n c by
    exact key (e.map F) (e.map G) (η.app (HomotopyCategory.mk v)) (η.app (HomotopyCategory.mk w))
      (η.hom.naturality (HomotopyCategory.homMk e.toTruncated)) (ends F g hg).1 (ends F g hg).2
      (ends G g' hg').1 (ends G g' hg').2 hg hg'
  intro x y x' y' p p' i j hsq hx hy hx' hy' hp hp'
  subst hx hy hx' hy'
  obtain rfl : p = edgeOfHom T P (homOfMap g) := Edge.ext hp
  obtain rfl : p' = edgeOfHom S Q (homOfMap g') := Edge.ext hp'
  obtain ⟨a, ha, hai⟩ := exists_isHomologyBijective_of_iso i.symm
  obtain ⟨q, hq, hqj⟩ := exists_isHomologyBijective_of_iso j.symm
  refine ⟨a, q, ha, hq, fun n c => homologyModuleMap_eq_of_classOfHom_eq ?_ n c⟩
  rw [homOfMap_comp, homOfMap_comp, ← classOfHom_comp, ← classOfHom_comp, hai, hqj]
  rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc]
  exact ((congrArg (i.inv ≫ ·) hsq).trans (Iso.inv_hom_id_assoc _ _)).symm

end DerivedGeometry

end
