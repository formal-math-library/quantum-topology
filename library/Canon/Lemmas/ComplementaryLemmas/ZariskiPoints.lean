import Canon.DerivedGeometry.ZariskiTopology
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.RingTheory.LocalRing.Basic

/-!
# Points of the Zariski sheaf associated with a functor on algebras

Two points of a functor on `k`-algebras have the same image in the associated Zariski sheaf if and
only if they agree on basic opens that cover, every point of the sheaf comes from the functor on
such basic opens, and over a local ring the points do not change.
-/

universe v u

open CategoryTheory Opposite

namespace ComplementaryLemmas

/-- If an object has no covering sieve but the maximal one, then a presheaf and the associated sheaf
have the same sections over it. -/
theorem toSheafify_bijective {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (P : Cᵒᵖ ⥤ Type max u v) {X : Cᵒᵖ} (hX : ∀ S ∈ J X.unop, S = ⊤) :
    Function.Bijective ((toSheafify J P).app X) := by
  refine ⟨fun x y h ↦ ?_, fun s ↦ ?_⟩
  · have hxy := hX _ (Presheaf.equalizerSieve_mem J (toSheafify J P) x y h)
    exact (Presheaf.equalizerSieve_eq_top_iff _ _).1 hxy
  · obtain ⟨t, ht⟩ := Sieve.id_mem_iff_eq_top.2
      (hX _ (Presheaf.imageSieve_mem J (toSheafify J P) s))
    exact ⟨t, by simpa using ht⟩

/-- If a presheaf has at most one section over each object, then so has the associated sheaf. -/
theorem subsingleton_sheafify {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (P : Cᵒᵖ ⥤ Type max u v) (hP : ∀ X, Subsingleton (P.obj X)) (X : Cᵒᵖ) :
    Subsingleton ((sheafify J P).obj X) := by
  refine ⟨fun x y ↦ ?_⟩
  have hS := J.intersection_covering (Presheaf.imageSieve_mem J (toSheafify J P) x)
    (Presheaf.imageSieve_mem J (toSheafify J P) y)
  have hP' := (isSheaf_iff_isSheaf_of_type _ _).1 ((presheafToSheaf J _).obj P).property
  refine (hP'.isSeparated _ hS).ext fun Y f ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ?_
  rw [← ha, ← hb, (hP _).elim a b]

variable {k : Type u} [CommRing k] {A : CommAlgCat.{u} k}

/-- A covering sieve of the spectrum of a local ring is maximal. -/
theorem eq_top_of_mem_zariskiTopology [IsLocalRing A] {S : Sieve (op A)}
    (hS : S ∈ DerivedGeometry.zariskiTopology k (op A)) : S = ⊤ := by
  by_contra h
  refine (IsLocalRing.maximalIdeal.isMaximal A).ne_top (top_le_iff.1 (hS.symm.trans_le ?_))
  refine Ideal.span_le.2 fun r hr hu ↦ h ?_
  exact Sieve.id_mem_iff_eq_top.1 (hr A (𝟙 A) hu)

/-- The restriction to the basic open `D(r)`. -/
noncomputable abbrev toLocalizationAway (r : A) : A ⟶ CommAlgCat.of k (Localization.Away r) :=
  CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (Localization.Away r))

/-- A covering sieve contains basic opens that cover. -/
theorem exists_toLocalizationAway_mem {S : Sieve (op A)}
    (hS : S ∈ DerivedGeometry.zariskiTopology k (op A)) :
    ∃ s : Set A, Ideal.span s = ⊤ ∧ ∀ r ∈ s, S.arrows (toLocalizationAway r).op :=
  ⟨_, hS, fun _ hr ↦ hr _ _ (IsLocalization.Away.algebraMap_isUnit _)⟩

variable (P : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type (u + 1))

/-- If two points of a functor have the same image in the associated Zariski sheaf, then they agree
on basic opens that cover. -/
theorem exists_map_eq_of_toSheafify_eq {x y : P.obj (op (op A))}
    (h : (toSheafify (DerivedGeometry.zariskiTopology k) P).app _ x =
      (toSheafify (DerivedGeometry.zariskiTopology k) P).app _ y) :
    ∃ s : Set A, Ideal.span s = ⊤ ∧
      ∀ r ∈ s, P.map (toLocalizationAway r).op.op x = P.map (toLocalizationAway r).op.op y := by
  have hS := Presheaf.equalizerSieve_mem (DerivedGeometry.zariskiTopology k) (toSheafify _ P) x y h
  exact exists_toLocalizationAway_mem hS

/-- Every point of the associated Zariski sheaf comes from the functor on basic opens that
cover. -/
theorem exists_toSheafify_eq_map
    (x : (sheafify (DerivedGeometry.zariskiTopology k) P).obj (op (op A))) :
    ∃ s : Set A, Ideal.span s = ⊤ ∧ ∀ r ∈ s, ∃ y,
      (toSheafify (DerivedGeometry.zariskiTopology k) P).app _ y =
        (sheafify (DerivedGeometry.zariskiTopology k) P).map (toLocalizationAway r).op.op x :=
  exists_toLocalizationAway_mem (Presheaf.imageSieve_mem _ (toSheafify _ P) x)

end ComplementaryLemmas
