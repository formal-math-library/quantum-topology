import Canon.Lemmas.Bordism.WindowAnnulus

/-!
# The class of the annulus with two windows

Two representatives of one morphism of open-closed cobordisms are joined by a chain of
diffeomorphisms, so their underlying spaces are homeomorphic.  Hence every representative of
the class of the annulus with two windows is connected and non-empty.

* `OpenClosedObject.HomRep.nonempty_homeomorph_of_mk_eq`: representatives of one class have
  homeomorphic underlying spaces.
* `WindowAnnulus.connectedSpace_of_mk_eq`, `WindowAnnulus.nonempty_of_mk_eq`: the
  representatives of the class of the annulus are connected and non-empty.
-/

universe u v

namespace OpenClosedObject

variable {S : Type v} {x y : OpenClosedObject S}

/-- Two representatives of the same class of open-closed cobordisms have homeomorphic underlying
spaces. -/
theorem HomRep.nonempty_homeomorph_of_mk_eq {P Q : HomRep.{u, v} x y}
    (h : (Quot.mk _ P : Hom.{u, v} x y) = Quot.mk _ Q) :
    Nonempty (P.cob.carrier ≃ₜ Q.cob.carrier) := by
  have h' := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel P Q h => exact ⟨h.choose.toDiffeomorph.toHomeomorph⟩
  | refl P => exact ⟨Homeomorph.refl _⟩
  | symm P Q _ ih => exact ih.map Homeomorph.symm
  | trans P Q R _ _ ih ih' => exact ⟨ih.some.trans ih'.some⟩

end OpenClosedObject

namespace WindowAnnulus

open OpenClosedObject

variable {S : Type} {a b : S} {x y : OpenClosedObject S} {hx : x.length = 0} {hy : y.length = 0}
  {T : HomRep.{0} x y}

/-- Every representative of the class of the annulus with two windows is connected. -/
theorem connectedSpace_of_mk_eq
    (h : (Quot.mk _ T : Hom.{0} x y) = Quot.mk _ (annulusHomRep a b x y hx hy)) :
    ConnectedSpace T.cob.carrier := by
  obtain ⟨e⟩ := HomRep.nonempty_homeomorph_of_mk_eq h
  have : ConnectedSpace (annulusHomRep a b x y hx hy).cob.carrier :=
    inferInstanceAs (ConnectedSpace (UnitAddCircle × unitInterval))
  exact e.symm.surjective.connectedSpace e.symm.continuous

/-- Every representative of the class of the annulus with two windows is non-empty. -/
theorem nonempty_of_mk_eq
    (h : (Quot.mk _ T : Hom.{0} x y) = Quot.mk _ (annulusHomRep a b x y hx hy)) :
    Nonempty T.cob.carrier :=
  (connectedSpace_of_mk_eq h).toNonempty

end WindowAnnulus
