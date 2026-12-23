import Canon.AlgebraicGeometry.EtaleCohomology.KTheory

/-!
# Tests of Quillen's K-groups of commutative rings

The K-groups of rings form functors, and any two families of such functors agree: so a ring
homomorphism induces one map of K-groups only, up to the identifications of the groups.
-/

namespace ComplementaryLemmas.QuillenKTheory

open CategoryTheory

/-- The identity induces the identity. -/
theorem quillenKGroupMap_id (A : Type) [Ring A] (r : ℕ) :
    quillenKGroupMap (RingHom.id A) r = MonoidHom.id _ :=
  RingKTheory.groupMap_id A r

/-- A composite induces the composite. -/
theorem quillenKGroupMap_comp {A B C : Type} [Ring A] [Ring B] [Ring C] (f : A →+* B)
    (g : B →+* C) (r : ℕ) :
    quillenKGroupMap (g.comp f) r = (quillenKGroupMap g r).comp (quillenKGroupMap f r) :=
  RingKTheory.groupMap_comp f g r

/-- **Example:** the homotopy groups of the K-theory spectra, with the maps of the spectra. -/
noncomputable def standard : CommRingCat.QuillenKTheory where
  K := RingKTheory.groupFunctor
  objEquiv _ _ := AddEquiv.refl _
  objEquiv_map _ _ _ _ _ := rfl

/-- **The functors of the K-groups are unique** up to natural isomorphism. -/
theorem nonempty_iso (K K' : CommRingCat.QuillenKTheory) (r : ℕ) : Nonempty (K.K r ≅ K'.K r) :=
  ⟨NatIso.ofComponents
    (fun A => ((K.objEquiv r A).trans (K'.objEquiv r A).symm).toAddCommGrpIso) fun {A B} f => by
      ext a
      refine (K'.objEquiv r B).injective (Eq.trans ?_ (K'.objEquiv_map r f _).symm)
      change K'.objEquiv r B ((K'.objEquiv r B).symm (K.objEquiv r B ((K.K r).map f a))) = _
      rw [AddEquiv.apply_symm_apply]
      refine (K.objEquiv_map r f a).trans (congrArg (quillenKGroupMap f.hom r) ?_)
      exact ((K'.objEquiv r A).apply_symm_apply _).symm⟩

end ComplementaryLemmas.QuillenKTheory
