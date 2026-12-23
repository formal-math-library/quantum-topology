/-
Freed–Hopkins, Corollary 7.33: restriction along a map with fixed lowest fibre group.
-/
import Canon.AlgebraicTopology.StableHomotopy.DiscreteTheory
import Canon.AlgebraicTopology.StableHomotopy.ZeroMorphisms
import Canon.Bridge.Proofs.StableHomotopy.AndersonDual
import Canon.Bridge.Proofs.StableHomotopy.Borel
import Canon.Lemmas.StableHomotopy.EquivariantPreadditive
import Canon.Other.Proofs.Lemmas.StableHomotopy.CofibreAction
import Canon.Other.Proofs.Lemmas.StableHomotopy.RestrictionBijection

/-!
# Restriction along a map whose fibre has fixed lowest homotopy

Let `φ : A → B` be an equivariant map of naive `ℤ/2`-spectra whose homotopy fibre has no homotopy
groups below `m` and has fixed classes in degree `m`, and let the target have no homotopy groups
above `m + 1`, where the involution inverts a torsion free group. Composition with the class of
`φ` is then injective on the equivariant classes of maps. Its image is the set of classes killed
on the fibre, and it is everything when the classes of the fibre start one degree higher.

The fibres of the two parts of the library are isomorphic as equivariant spectra, and the proof is made in
the other part of the library, where the cones of equivariant maps are available.

## Main results

* `GSpectrum.bijOn_map_comp_of_weakEquivalence`: the image is the set of classes killed on a
  source weakly equivalent to the fibre.
* `GSpectrum.bijective_map_comp_of_subsingleton`: restriction is bijective when the fibre starts
  one degree higher.
-/

noncomputable section

open CategoryTheory

namespace Canon.StableHomotopy

open Spectrum
open StableSymmetryType.Splitting (trivialBorelMap)

variable {G : Type} [Group G] [Finite G] {A B S T : BorelSpectrum G}

/-- Let the fibre of `φ` have no stable homotopy below `m` and fixed classes in degree `m`, and let
the target have none above `m + 1`, where it is torsion free and negated by the element `g`. If a
map `l` to the fibre is onto up to degree `m` and one to one below it, `g` fixes its kernel in
degree `m`, and `g` moves each class of the fibre in degree `m + 1` by an image of `l`, then
composition with `φ` is a bijection onto the classes killed on the source of `l`. -/
theorem bijOn_comp_of_fixed (φ : A ⟶ B) (l : S ⟶ borelFibre φ) (g : G) {m : ℕ}
    [IsAddTorsionFree (T.V.StableHomotopyGroup ((m + 1 : ℕ) : ℤ))]
    (hT : ∀ k > ((m + 1 : ℕ) : ℤ), Subsingleton (T.V.StableHomotopyGroup k))
    (hneg : ∀ c : T.V.StableHomotopyGroup ((m + 1 : ℕ) : ℤ),
      stableHomotopyMap (show T.V ⟶ T.V from T.ρ g) _ c = -c)
    (hF : ∀ k < (m : ℤ), Subsingleton ((borelFibre φ).V.StableHomotopyGroup k))
    (hFfix : ∀ c : (borelFibre φ).V.StableHomotopyGroup m,
      stableHomotopyMap (show (borelFibre φ).V ⟶ _ from (borelFibre φ).ρ g) m c = c)
    (hs : ∀ k ≤ (m : ℤ), Function.Surjective (stableHomotopyMap l.hom k))
    (hi : ∀ k < (m : ℤ), Function.Injective (stableHomotopyMap l.hom k))
    (hker : ∀ a : S.V.StableHomotopyGroup m, stableHomotopyMap l.hom m a = 0 →
      stableHomotopyMap (show S.V ⟶ S.V from S.ρ g) m a = a)
    (hfix : ∀ b : (borelFibre φ).V.StableHomotopyGroup ((m + 1 : ℕ) : ℤ),
      ∃ x, stableHomotopyMap l.hom _ x =
        stableHomotopyMap (show (borelFibre φ).V ⟶ _ from (borelFibre φ).ρ g) _ b - b) :
    Set.BijOn (fun u : BorelHomotopyClasses B T => (borelEquivalences G).Q.map φ ≫ u) Set.univ
      {F | (borelEquivalences G).Q.map (l ≫ borelFibreProjection φ) ≫ F =
        (borelEquivalences G).Q.map (trivialBorelMap S T)} := by
  have hm : ((m + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = (m : ℤ) := by omega
  refine bijOn_comp_of_conditions φ l hT (fun k hk => ?_) (fun f hf => ?_) (fun k hk => ?_)
    fun f hf => ?_
  · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have h : Subsingleton ((homotopyFibre φ.hom).StableHomotopyGroup k) := hF k (by omega)
    refine Spectrum.subsingleton_cofibre φ.hom
      (surjective_of_subsingleton_homotopyFibre φ.hom h) ?_
    rw [add_sub_cancel_right]
    exact injective_of_subsingleton_homotopyFibre φ.hom h
  · refine hom_borelCofibre_eq_zero φ g ?_ ?_ f fun c => (hf g c).trans (hneg _)
    · rw [hm]
      intro a ha
      obtain ⟨d, rfl⟩ := exists_fibreProjection_of_map_eq_zero φ.hom a ha
      exact (stableHomotopyMap_hom_ρ (borelFibreProjection φ) g d).symm.trans
        (congrArg _ (hFfix d))
    · rw [Nat.cast_succ]
      intro b
      refine exists_map_eq_of_boundaryHom_eq_zero _ _ ?_
      rw [map_sub, ← boundaryHom_ρ]
      exact sub_eq_zero.2 (hFfix _)
  · exact Spectrum.subsingleton_cofibre l.hom (hs k (by omega)) (hi (k - 1) (by omega))
  · refine hom_borelCofibre_eq_zero l g ?_ hfix f fun c => (hf g c).trans (hneg _)
    rw [hm]
    exact hker

end Canon.StableHomotopy

namespace GSpectrum

open Canon.StableHomotopy (borelEquivalences borelFibre borelFibreProjection BorelSpectrum)
open Canon.StableHomotopy.Spectrum (stableHomotopyMap stableHomotopyMap_comp stableHomotopyMap_id
  stableHomotopyMap_zero)
open Canon.StableHomotopy.StableSymmetryType.Splitting (trivialBorelMap)

variable {A B S X Y : GSpectrum.{0} ℤˣ}

/-- The homotopy fibres of the two parts of the library are isomorphic as equivariant spectra. -/
def fiberToBorelIso (φ : A ⟶ B) : toBorel.obj (fiber φ) ≅ borelFibre (toBorel.map φ) :=
  Action.mkIso (SequentialSpectrum.fiberToOtherIso φ.hom) fun _ => rfl

/-- The isomorphism of the fibres lies over the source. -/
theorem fiberToBorelIso_hom_comp_projection (φ : A ⟶ B) :
    (fiberToBorelIso φ).hom ≫ borelFibreProjection (toBorel.map φ) =
      toBorel.map (fiberProjection φ) :=
  Action.Hom.ext rfl

/-- An isomorphism of Borel spectra of the other part of the library is bijective on stable homotopy. -/
theorem bijective_stableHomotopyMap_iso {C D : BorelSpectrum ℤˣ} (i : C ≅ D) (k : ℤ) :
    Function.Bijective (stableHomotopyMap i.hom.hom k) := by
  refine ⟨Function.LeftInverse.injective (g := stableHomotopyMap i.inv.hom k) fun c => ?_,
    Function.RightInverse.surjective (g := stableHomotopyMap i.inv.hom k) fun c => ?_⟩
  · refine (congrFun (stableHomotopyMap_comp i.hom.hom i.inv.hom k) c).symm.trans ?_
    rw [show i.hom.hom ≫ i.inv.hom = 𝟙 _ from congrArg Action.Hom.hom i.hom_inv_id]
    exact congrFun (stableHomotopyMap_id C.V k) c
  · refine (congrFun (stableHomotopyMap_comp i.inv.hom i.hom.hom k) c).symm.trans ?_
    rw [show i.inv.hom ≫ i.hom.hom = 𝟙 _ from congrArg Action.Hom.hom i.inv_hom_id]
    exact congrFun (stableHomotopyMap_id D.V k) c

/-- Classes fixed by an element are fixed in the other part of the library. -/
theorem stableHomotopyMap_ρ_eq_self (g : ℤˣ) (k : ℤ)
    (h : ∀ x, SequentialSpectrum.Hom.homotopyGroupMap (X.actMap g) k x = x)
    (c : (toBorel.obj X).V.StableHomotopyGroup k) :
    stableHomotopyMap (show (toBorel.obj X).V ⟶ _ from (toBorel.obj X).ρ g) k c = c := by
  obtain ⟨x, rfl⟩ := X.toSequentialSpectrum.homotopyGroupToOther_surjective k c
  exact (homotopyGroupToOther_act X g k x).symm.trans
    (congrArg (X.toSequentialSpectrum.homotopyGroupToOther k) (h x))

/-- Fixed classes of the fibre are fixed in the fibre of the other part of the library. -/
theorem stableHomotopyMap_borelFibre_ρ_eq_self (φ : A ⟶ B) (g : ℤˣ) (k : ℤ)
    (h : ∀ x, SequentialSpectrum.Hom.homotopyGroupMap ((fiber φ).actMap g) k x = x)
    (c : (borelFibre (toBorel.map φ)).V.StableHomotopyGroup k) :
    stableHomotopyMap (show (borelFibre (toBorel.map φ)).V ⟶ _ from
      (borelFibre (toBorel.map φ)).ρ g) k c = c := by
  obtain ⟨d, rfl⟩ := (bijective_stableHomotopyMap_iso (fiberToBorelIso φ) k).surjective c
  exact (Canon.StableHomotopy.stableHomotopyMap_hom_ρ (fiberToBorelIso φ).hom g d).symm.trans
    (congrArg _ (stableHomotopyMap_ρ_eq_self g k h d))

/-- A trivial group of the fibre is trivial in the fibre of the other part of the library. -/
theorem subsingleton_borelFibre (φ : A ⟶ B) (k : ℤ)
    (h : Subsingleton ((fiber φ).toSequentialSpectrum.homotopyGroup k)) :
    Subsingleton ((borelFibre (toBorel.map φ)).V.StableHomotopyGroup k) :=
  have : Subsingleton ((toBorel.obj (fiber φ)).V.StableHomotopyGroup k) :=
    (SequentialSpectrum.subsingleton_toOther_iff k).2 h
  (bijective_stableHomotopyMap_iso (fiberToBorelIso φ) k).surjective.subsingleton

/-- A torsion free homotopy group is torsion free in the other part of the library. -/
theorem isAddTorsionFree_toBorel (X : GSpectrum.{0} ℤˣ) (k : ℤ)
    [IsMulTorsionFree (X.toSequentialSpectrum.homotopyGroup k)] :
    IsAddTorsionFree ((toBorel.obj X).V.StableHomotopyGroup k) := by
  refine ⟨fun j hj a b hab => ?_⟩
  let e := X.toSequentialSpectrum.homotopyGroupEquivOther k
  exact Multiplicative.ofAdd.injective (e.symm.injective
    (IsMulTorsionFree.pow_left_injective hj
      ((map_pow e.symm _ j).symm.trans
        ((congrArg (fun c => e.symm (Multiplicative.ofAdd c)) hab).trans (map_pow e.symm _ j)))))

/-- An inverted homotopy group is negated in the other part of the library. -/
theorem stableHomotopyMap_ρ_eq_neg (g : ℤˣ) (k : ℤ)
    (h : ∀ x, SequentialSpectrum.Hom.homotopyGroupMap (X.actMap g) k x = x⁻¹)
    (c : (toBorel.obj X).V.StableHomotopyGroup k) :
    stableHomotopyMap (show (toBorel.obj X).V ⟶ _ from (toBorel.obj X).ρ g) k c = -c := by
  obtain ⟨x, rfl⟩ := X.toSequentialSpectrum.homotopyGroupToOther_surjective k c
  refine (homotopyGroupToOther_act X g k x).symm.trans ?_
  rw [h x]
  exact congrArg Multiplicative.toAdd
    (map_inv (X.toSequentialSpectrum.homotopyGroupEquivOther k) x)

/-- The bijection of classes takes zero to the trivial class. -/
theorem borelClassesEquivOther_zero (X Y : GSpectrum.{0} ℤˣ) :
    borelClassesEquivOther X Y 0 = (borelEquivalences ℤˣ).Q.map
      (trivialBorelMap (toBorel.obj X) (toBorel.obj Y)) := by
  rw [← Functor.map_zero (toBorelHomotopyCategory ℤˣ) X Y, borelClassesEquivOther_map]
  rfl

variable {T : GSpectrum.{0} ℤˣ} {m : ℕ}
  [IsMulTorsionFree (T.toSequentialSpectrum.homotopyGroup ((m + 1 : ℕ) : ℤ))]
  (hT : ∀ k > ((m + 1 : ℕ) : ℤ), Subsingleton (T.toSequentialSpectrum.homotopyGroup k))
  (hneg : ∀ x, SequentialSpectrum.Hom.homotopyGroupMap (T.actMap (-1)) ((m + 1 : ℕ) : ℤ) x = x⁻¹)

include hT hneg

/-- When the fibre of `φ` has no homotopy below `m` and fixed classes in degree `m`, composition
with the class of `φ` is a bijection onto the classes killed on a source that maps to the fibre
by a weak equivalence. -/
theorem bijOn_map_comp_of_weakEquivalence (φ : A ⟶ B) (l : S ⟶ fiber φ)
    (hl : SequentialSpectrum.weakEquivalences l.hom)
    (hF : ∀ k < (m : ℤ), Subsingleton ((fiber φ).toSequentialSpectrum.homotopyGroup k))
    (hFfix : ∀ x, SequentialSpectrum.Hom.homotopyGroupMap ((fiber φ).actMap (-1)) (m : ℤ) x = x) :
    Set.BijOn (fun u : BorelHomotopyClasses B T => (toBorelHomotopyCategory ℤˣ).map φ ≫ u)
      Set.univ {F | (toBorelHomotopyCategory ℤˣ).map (l ≫ fiberProjection φ) ≫ F = 0} := by
  have := isAddTorsionFree_toBorel T ((m + 1 : ℕ) : ℤ)
  let l' := toBorel.map l ≫ (fiberToBorelIso φ).hom
  have hl' : ∀ k, Function.Bijective (stableHomotopyMap l'.hom k) := fun k => by
    have h := (bijective_stableHomotopyMap_iso (fiberToBorelIso φ) k).comp
      (((borelEquivalences_toBorel_iff l).2 hl) k)
    rwa [show l'.hom = (toBorel.map l).hom ≫ (fiberToBorelIso φ).hom.hom from rfl,
      stableHomotopyMap_comp]
  have key := Canon.StableHomotopy.bijOn_comp_of_fixed (toBorel.map φ) l' (-1 : ℤˣ)
    (T := toBorel.obj T)
    (fun k hk => (SequentialSpectrum.subsingleton_toOther_iff k).2 (hT k hk))
    (stableHomotopyMap_ρ_eq_neg _ _ hneg)
    (fun k hk => subsingleton_borelFibre φ k (hF k hk))
    (stableHomotopyMap_borelFibre_ρ_eq_self φ _ _ hFfix)
    (fun k _ => (hl' k).surjective) (fun k _ => (hl' k).injective)
    (fun a ha => by
      obtain rfl : a = 0 := (hl' _).injective (ha.trans (stableHomotopyMap_zero _ _).symm)
      exact stableHomotopyMap_zero _ _)
    (fun b => (hl' _).surjective _)
  have e : l' ≫ borelFibreProjection (toBorel.map φ) = toBorel.map (l ≫ fiberProjection φ) := by
    rw [Category.assoc, fiberToBorelIso_hom_comp_projection, ← Functor.map_comp]
  rw [e] at key
  let eA := borelClassesEquivOther A T
  have hset (F : BorelHomotopyClasses A T) :
      ((borelEquivalences ℤˣ).Q.map (toBorel.map (l ≫ fiberProjection φ)) ≫ eA F =
        (borelEquivalences ℤˣ).Q.map (trivialBorelMap _ _)) ↔
      (toBorelHomotopyCategory ℤˣ).map (l ≫ fiberProjection φ) ≫ F = 0 := by
    rw [← borelClassesEquivOther_map, ← borelClassesEquivOther_comp,
      ← borelClassesEquivOther_zero]
    exact (borelClassesEquivOther S T).injective.eq_iff
  refine ⟨fun u _ => (hset _).1 ?_, fun u _ v _ h => ?_, fun F hF => ?_⟩
  · rw [borelClassesEquivOther_comp, borelClassesEquivOther_map]
    exact key.mapsTo (Set.mem_univ (borelClassesEquivOther B T u))
  · refine (borelClassesEquivOther B T).injective (key.injOn (Set.mem_univ _) (Set.mem_univ _) ?_)
    simpa only [← borelClassesEquivOther_map, ← borelClassesEquivOther_comp] using congrArg eA h
  · obtain ⟨u, -, hu⟩ := key.surjOn ((hset F).2 hF)
    obtain ⟨u, rfl⟩ := (borelClassesEquivOther B T).surjective u
    exact ⟨u, Set.mem_univ _, eA.injective ((borelClassesEquivOther_comp _ _).trans hu)⟩

/-- When the fibre of `φ` has no homotopy below `m + 1` and fixed classes in degree `m + 1`,
composition with the class of `φ` is bijective. -/
theorem bijective_map_comp_of_subsingleton (φ : A ⟶ B)
    (hF : ∀ k ≤ (m : ℤ), Subsingleton ((fiber φ).toSequentialSpectrum.homotopyGroup k))
    (hFfix : ∀ x, SequentialSpectrum.Hom.homotopyGroupMap ((fiber φ).actMap (-1))
      ((m + 1 : ℕ) : ℤ) x = x) :
    Function.Bijective
      (fun u : BorelHomotopyClasses B T => (toBorelHomotopyCategory ℤˣ).map φ ≫ u) := by
  have := isAddTorsionFree_toBorel T ((m + 1 : ℕ) : ℤ)
  let Φ := borelFibre (toBorel.map φ)
  have hΦ : ∀ k ≤ (m : ℤ), Subsingleton (Φ.V.StableHomotopyGroup k) := fun k hk =>
    subsingleton_borelFibre φ k (hF k hk)
  have key := Canon.StableHomotopy.bijOn_comp_of_fixed (toBorel.map φ)
    (trivialBorelMap Φ Φ) (-1 : ℤˣ) (T := toBorel.obj T)
    (fun k hk => (SequentialSpectrum.subsingleton_toOther_iff k).2 (hT k hk))
    (stableHomotopyMap_ρ_eq_neg _ _ hneg)
    (fun k hk => hΦ k hk.le)
    (fun c => (hΦ _ le_rfl).elim _ _)
    (fun k hk c => ⟨0, (hΦ k hk).elim _ _⟩) (fun k hk a b _ => (hΦ k hk.le).elim a b)
    (fun a _ => (hΦ _ le_rfl).elim _ _)
    (fun b => ⟨0, (stableHomotopyMap_zero _ _).trans
      (sub_eq_zero.2 (stableHomotopyMap_borelFibre_ρ_eq_self φ _ _ hFfix b)).symm⟩)
  refine ⟨fun u v h => (borelClassesEquivOther B T).injective (key.injOn
      (Set.mem_univ _) (Set.mem_univ _) ?_),
    fun F => ?_⟩
  · simpa only [← borelClassesEquivOther_map, ← borelClassesEquivOther_comp] using
      congrArg (borelClassesEquivOther A T) h
  · obtain ⟨u, -, hu⟩ := key.surjOn (show borelClassesEquivOther A T F ∈ _ by
      show _ ≫ _ = _
      rw [show trivialBorelMap Φ Φ ≫ borelFibreProjection (toBorel.map φ) =
        trivialBorelMap Φ (toBorel.obj A) from Action.Hom.ext (Canon.StableHomotopy.Spectrum.Hom.ext
          (funext fun n => ContinuousMap.ext fun _ => rfl))]
      exact Canon.StableHomotopy.Q_trivialBorelMap_comp _)
    obtain ⟨u, rfl⟩ := (borelClassesEquivOther B T).surjective u
    exact ⟨u, (borelClassesEquivOther A T).injective ((borelClassesEquivOther_comp _ _).trans hu)⟩

end GSpectrum

end
