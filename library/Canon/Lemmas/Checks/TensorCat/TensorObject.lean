import Canon.HigherCat.HoMonoidal
import Canon.Lemmas.HigherCat.HoCatNFoldSegal
import Canon.Lemmas.HigherCat.LoopActionUnit
import Canon.TensorCat.TC.Presentation

/-!
# Monoidal products of objects

In a symmetric monoidal Segal space `A` an object over `⟨2⟩` stands for a pair of objects of `A⟨1⟩`,
and the map `⟨2⟩ ⟶ ⟨1⟩` gives their product.  On the homotopy category of `A⟨1⟩` this is a symmetric
monoidal structure (Calaque–Scheimbauer, Example 3.8).  This file proves that the relation
`TensorCat.IsTensorObj` is its tensor product.

## Main results

* `Checks.isTensorObj_iff_nonempty_iso_tensor`
-/

open CategoryTheory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace TensorCat Simplicial
  Opposite

universe w

namespace Checks

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)}

/-- Any two objects are the images of one object over `⟨2⟩`, up to isomorphism in the homotopy
category. -/
theorem exists_iso_segalMorphism (hA : IsSymmetricMonoidal A) (x : Fin 2 → (A.obj (1 : ℕ)).Obj) :
    ∃ p : (A.obj (2 : ℕ)).Obj, ∀ β, Nonempty
      (hoCat.mk (objMap (A.map (SegalGamma.segalMorphism 2 β)) p) ≅ hoCat.mk (x β)) := by
  obtain ⟨c, hc⟩ := (bijective_π₀_of_pi_lift _ (hA.2 2 (op (zeroIndex (n + 1))))).2
    fun β => SSet.π₀.mk (x β)
  obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective c
  refine ⟨p, fun β => ?_⟩
  have h := congrFun hc β
  have := (hA.1 (1 : ℕ)).1.kanComplex_obj 0 (zeroIndex (n + 1))
  exact hoCat.nonempty_iso_of_isEquivalentObj (isEquivalentObj_of_nonempty_edge _
    (nonempty_edge_of_π₀_mk_eq _ ((SSet.mapπ₀_mk _ _).symm.trans h)))

/-- **An object `z` is a monoidal product of `x` and `y` exactly when it is their tensor product**
in the symmetric monoidal structure that `A` induces on the homotopy category. -/
theorem isTensorObj_iff_nonempty_iso_tensor [MonoidalCategory (hoCat (A.obj (1 : ℕ)))]
    [SymmetricCategory (hoCat (A.obj (1 : ℕ)))] (hA : Nonempty (InducedComparisons A))
    (x y z : (A.obj (1 : ℕ)).Obj) :
    IsTensorObj A x y z ↔ Nonempty (hoCat.mk x ⊗ hoCat.mk y ≅ hoCat.mk z) := by
  obtain ⟨⟨hmon, τ, -, -, -, -⟩⟩ := hA
  have hf : foldMorphism = SegalGamma.ofFun ![1, 1] := SegalGamma.hom_ext (by decide)
  simp only [IsTensorObj, IsTensorWitness, isEquivalentObj_iff_nonempty_iso (hmon.1 _)]
  constructor
  · rintro ⟨p, ⟨a⟩, ⟨b⟩, ⟨c⟩⟩
    rw [hf] at c
    exact ⟨(a.symm ⊗ᵢ b.symm) ≪≫ τ.app (hoCat.mk p) ≪≫ c⟩
  · rintro ⟨i⟩
    obtain ⟨p, hp⟩ := exists_iso_segalMorphism hmon ![x, y]
    obtain ⟨a⟩ := hp 0
    obtain ⟨b⟩ := hp 1
    refine ⟨p, ⟨a⟩, ⟨b⟩, ?_⟩
    rw [hf]
    exact ⟨(τ.app (hoCat.mk p)).symm ≪≫ (a ⊗ᵢ b) ≪≫ i⟩

end Checks
