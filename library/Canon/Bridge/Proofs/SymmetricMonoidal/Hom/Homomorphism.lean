/-
Symmetric monoidal homomorphisms, bundled and unbundled.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Hom.MonoidalAxioms
import Canon.Bridge.Proofs.SymmetricMonoidal.Hom.OfData
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism

/-!
# Symmetric monoidal homomorphisms as unbundled homomorphisms

The symmetric monoidal homomorphisms between two bundled symmetric monoidal bicategories are,
with the same pseudofunctor, comparisons and axioms, those between their unbundled data.

## Main definitions

* `Canon.Bridge.Hom.hom`: a bundled homomorphism, read unbundled.
* `Canon.Bridge.Hom.ofHom`: an unbundled homomorphism, bundled.

## Main results

* `Canon.Bridge.Hom.hom_ofHom`: reading unbundled undoes bundling.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory

noncomputable section

namespace Canon.Bridge.Hom

variable {M : SymMonBicat.{w₁, v₁, u₁}} {N : SymMonBicat.{w₂, v₂, u₂}}

attribute [local instance] symMonData

/-- A bundled symmetric monoidal homomorphism, read unbundled. -/
def hom (H : Bicategory.SymmetricMonoidalHomomorphism M N) :
    Canon.SymmetricMonoidalHomomorphism M.carrier N.carrier where
  toSymmetricMonoidalHomomorphismData := homData H.toSyllepticMonoidalHomomorphismData
  hta1 := (homData_hta1 _).1 H.hta1
  hta2 := (homData_hta2 _).1 H.hta2
  bha1 := (homData_bha1 _).1 H.bha1
  bha2 := (homData_bha2 _).1 H.bha2
  sha1 := homData_sha1 _

/-- An unbundled symmetric monoidal homomorphism, bundled. -/
def ofHom (T : Canon.SymmetricMonoidalHomomorphism M.carrier N.carrier) :
    Bicategory.SymmetricMonoidalHomomorphism M N where
  __ :=
    ofData T.toSymmetricMonoidalHomomorphismData T.sha1
  hta1 := (homData_hta1 _).2 (by rw [homData_ofData]; exact T.hta1)
  hta2 := (homData_hta2 _).2 (by rw [homData_ofData]; exact T.hta2)
  bha1 := (homData_bha1 _).2 (by rw [homData_ofData]; exact T.bha1)
  bha2 := (homData_bha2 _).2 (by rw [homData_ofData]; exact T.bha2)

/-- Reading a bundled homomorphism unbundled undoes bundling. -/
theorem hom_ofHom (T : Canon.SymmetricMonoidalHomomorphism M.carrier N.carrier) :
    hom (ofHom T) = T := by
  obtain ⟨t, _, _, _, _, hsha⟩ := T
  simp only [hom, ofHom]
  congr 1
  exact homData_ofData t hsha

end Canon.Bridge.Hom
