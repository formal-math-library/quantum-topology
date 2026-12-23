import Canon.DefectTQFT.Bord.DefectData.Witnesses.Recursion

/-!
# Defect data whose labels are all decorated spheres

Over any data there are data of one dimension more in which every decorated sphere labels a point,
with itself as the sphere around.  Starting from one label of dimension zero this gives data of
every dimension, the unit for the product of defect data.

* `DefectTQFT.DefectDataSanity.allSpheres B`: the data with all spheres over `B`.
* `DefectTQFT.DefectDataSanity.unitData n`: the unit in dimension `n`.
-/

noncomputable section

open CategoryTheory

namespace DefectTQFT.DefectDataSanity

open StratifiedComplex _root_.FurtherTheory.PointDefects

variable {n : ℕ} {B : DefectData.{0} n}

variable (B) in
/-- The classes of decorated spheres over `B`. -/
def SphereClass : Type :=
  {f : DefectObj.empty B ⟶ DefectObj.empty B //
    ∃ (M : DefectBordism (DefectObj.empty B) (DefectObj.empty B)) (o : ℤˣ),
      M.toHom = f ∧ Equivalent M.complex.underlying (plainSphere n o)}

/-- The reverse of a decorated sphere is one. -/
theorem exists_reverse_sphere (x : SphereClass B) :
    ∃ (M N : DefectBordism (DefectObj.empty B) (DefectObj.empty B)) (o : ℤˣ),
      M.toHom = x.1 ∧ N.complex = M.complex.reverse ∧
        Equivalent N.complex.underlying (plainSphere n o) := by
  obtain ⟨-, M, o, rfl, ⟨e⟩⟩ := x
  obtain ⟨D, hD⟩ := restrict_surjective
    (⟨B, PEmpty, fun x => x.elim, fun x => x.elim, fun x => x.elim⟩ : RecursiveData n)
  obtain rfl : tail D = B := congrArg RecursiveData.boundary hD
  obtain ⟨N, hN⟩ := exists_reverse M
  refine ⟨M, N, -o, rfl, hN, ?_⟩
  rw [hN, underlying_reverse, plainSphere, ← reverse_joinSphere]
  exact ⟨e.reverse⟩

variable (B) in
/-- The data over `B` in which every decorated sphere labels a point and is the sphere around it. -/
def allSpheres : RecursiveData n where
  boundary := B
  Point := SphereClass B
  sphere x ε := if ε = 1 then x.1 else (exists_reverse_sphere x).choose_spec.choose.toHom
  exists_plainSphere x ε := by
    obtain ⟨o, -, -, h⟩ := (exists_reverse_sphere x).choose_spec.choose_spec
    split_ifs
    · exact x.2
    · exact ⟨_, o, rfl, h⟩
  sphere_neg x := by
    obtain ⟨o, h, h', -⟩ := (exists_reverse_sphere x).choose_spec.choose_spec
    exact ⟨_, _, h.trans (if_pos rfl).symm, (if_neg (by decide)).symm, h'⟩

/-- The defect data of dimension `n` whose labels are all decorated spheres. -/
def unitData : ∀ n, DefectData.{0} n
  | 0 => DefectData.closed 0
  | n + 1 => (restrict_surjective (allSpheres (unitData n))).choose

theorem restrict_unitData (n : ℕ) : restrict (unitData (n + 1)) = allSpheres (unitData n) :=
  (restrict_surjective (allSpheres (unitData n))).choose_spec

theorem sphere_allSpheres (x : SphereClass B) : (allSpheres B).sphere x 1 = x.1 := by
  change (if (1 : ℤˣ) = 1 then x.1 else (exists_reverse_sphere x).choose_spec.choose.toHom) = x.1
  exact if_pos rfl

/-- Every decorated sphere labels exactly one point. -/
theorem existsUnique_label {R : RecursiveData n} (h : R = allSpheres B)
    (M : DefectBordism (DefectObj.empty R.boundary) (DefectObj.empty R.boundary)) (o : ℤˣ)
    (hM : Equivalent M.complex.underlying (plainSphere n o)) : ∃! x, R.sphere x 1 = M.toHom := by
  subst h
  exact ⟨⟨M.toHom, M, o, rfl, hM⟩, sphere_allSpheres _, fun x hx =>
    Subtype.ext ((sphere_allSpheres x).symm.trans hx)⟩

end DefectTQFT.DefectDataSanity

end
