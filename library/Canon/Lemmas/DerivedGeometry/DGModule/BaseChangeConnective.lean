import Canon.Lemmas.DerivedGeometry.DGModule.HeartObstruction
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.HomFlatBaseChange

/-!
# Base change keeps connective modules connective

Along a map of commutative dg algebras without elements of negative degree, the base change of a
semifree module without homology in negative degrees has none either: the truncation of the
module, homotopic to the identity, base changes to one of its base change.

## Main results

* `DerivedGeometry.SemifreeModule.homologyVanishes_baseChange_of_connective`.
-/

universe u

open CategoryTheory

namespace DerivedGeometry.SemifreeModule

open DGModule

variable {k : Type u} [CommRing k] {A B : CommDGAlgCat.{u} k}

/-- **Base change keeps connective modules connective.** -/
theorem homologyVanishes_baseChange_of_connective (f : A ⟶ B) (hA : ∀ m < 0, A.obj.deg m = ⊥)
    (hB : ∀ m < 0, B.obj.deg m = ⊥) {M : SemifreeModule A.obj}
    (hM : ∀ m < 0, M.toDGModule.HomologyVanishes m) {m : ℤ} (hm : m < 0) :
    (M.baseChange f.hom).toDGModule.HomologyVanishes m := by
  obtain ⟨s, hs, hsid, hsneg⟩ := exists_truncation hA hM
  intro (z : M.basis →₀ B.obj.carrier) hz
  let S := homBaseChange (F := M) (G := M) f.hom 0 s
  have hS : S ∈ homCycles (M.baseChange f.hom).toDGModule (M.baseChange f.hom).toDGModule 0 :=
    homBaseChange_mem_homCycles f.hom hs
  have h₀ : S z = 0 := by
    refine (apply_eq_of_support hS.1 (zero_mem _) z fun i hi => ?_).trans rfl
    have hd : M.degree i ≤ m :=
      degree_le_of_apply_ne_zero (M := M.baseChange f.hom) hB hz.1 hi
    have h1 : ((M.baseChange f.hom).gen i).val = M.toBaseChange f.hom (Finsupp.single i 1) := by
      show Finsupp.single i 1 = _
      exact ((Finsupp.mapRange_single (hf := map_zero f.hom.toAlgHom) ..).trans
        (congrArg (Finsupp.single i) (map_one _))).symm
    refine (congrArg S h1).trans ((homBaseChange_toBaseChange hs.1 _).trans ?_)
    exact (congrArg (M.toBaseChange f.hom)
      (hsneg _ (hd.trans_lt hm) _ (M.gen_mem i))).trans (map_zero _)
  obtain ⟨H, hH, e⟩ := AddSubgroup.mem_map.1 (homBaseChange_mem_homBoundaries f hsid)
  have hid : AddMonoidHom.id M.toDGModule.carrier ∈ gradedHom M.toDGModule M.toDGModule 0 :=
    ⟨fun hx => by rwa [add_zero], fun _ _ => by simp⟩
  have hB' : homBaseChange (F := M) (G := M) f.hom 0 (AddMonoidHom.id _ - s) =
      AddMonoidHom.id _ - S := by
    refine hom_ext_gen (φ := f.hom) (homBaseChange_mem (sub_mem hid hs.1))
      (sub_mem (show AddMonoidHom.id (M.baseChange f.hom).toDGModule.carrier ∈ gradedHom _ _ 0 from
        ⟨fun hx => by rwa [add_zero], fun _ _ => by simp⟩) hS.1) fun i => ?_
    refine (homBaseChange_toBaseChange (sub_mem hid hs.1) _).trans ?_
    refine (map_sub (M.toBaseChange f.hom) _ _).trans ?_
    exact congrArg₂ (· - ·) rfl (homBaseChange_toBaseChange hs.1 _).symm
  refine AddSubgroup.mem_map.2 ⟨H z, by simpa using hH.1 hz.1, ?_⟩
  have h := DFunLike.congr_fun (e.trans hB') z
  refine Eq.trans ?_ (h.trans ((congrArg (z - ·) h₀).trans (sub_zero z)))
  refine ((DGModule.homD_apply _ _ _ _ _).trans ?_).symm
  rw [show (M.baseChange f.hom).toDGModule.d z = 0 from hz.2, map_zero, smul_zero, sub_zero]

end DerivedGeometry.SemifreeModule
