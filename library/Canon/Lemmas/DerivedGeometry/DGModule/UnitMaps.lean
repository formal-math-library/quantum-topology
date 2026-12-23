import Canon.Lemmas.DerivedGeometry.DGHom.Lifting
import Canon.Lemmas.DerivedGeometry.DGModule.HomologyMap

/-!
# Maps out of the free module of rank one

A map of degree `n` out of the free module of rank one is its value at the generator, an element of
degree `n`; so its homology classes are the homology of the target.

* `DerivedGeometry.DGModule.unitValue`: the value of a closed map at the generator.
* `DerivedGeometry.DGModule.exists_homHomology_unit_equiv`: the homology of maps out of the free
  module of rank one.
-/

universe u

open CategoryTheory DerivedGeometry.SemifreeModule

namespace DerivedGeometry.DGModule

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} (N : DGModule R.obj) (n : ℤ)

/-- The generator of the free module of rank one has degree zero. -/
theorem unit_gen_mem : ((unit R.obj).gen PUnit.unit).val ∈ (unit R.obj).toDGModule.deg 0 :=
  (unit R.obj).gen_mem PUnit.unit

/-- The generator of the free module of rank one is a cycle, so that a map out of it and its
differential have related values there. -/
theorem homD_unit_gen (f : (unit R.obj).toDGModule.carrier →+ N.carrier) :
    homD (unit R.obj).toDGModule N n f ((unit R.obj).gen PUnit.unit).val =
      N.d (f ((unit R.obj).gen PUnit.unit).val) := by
  rw [homD_apply, (unit R.obj).d_gen PUnit.unit]
  exact (congrArg (_ - _ • ·) (map_zero f)).trans (by rw [smul_zero, sub_zero])

/-- The value of a closed map out of the free module of rank one at the generator. -/
noncomputable def unitValue : homCycles (unit R.obj).toDGModule N n →+ N.cycles n :=
  AddMonoidHom.mk' (fun f => ⟨f.1 ((unit R.obj).gen PUnit.unit).val,
    by simpa using f.2.1.1 unit_gen_mem,
    (homD_unit_gen N n f.1).symm.trans
      (DFunLike.congr_fun (show homD _ N n f.1 = 0 from f.2.2) _)⟩) fun _ _ => rfl

variable {N n}

/-- A map out of the free module of rank one is determined by its value at the generator. -/
theorem unit_hom_ext {f g : (unit R.obj).toDGModule.carrier →+ N.carrier}
    (hf : f ∈ gradedHom (unit R.obj).toDGModule N n)
    (hg : g ∈ gradedHom (unit R.obj).toDGModule N n)
    (h : f ((unit R.obj).gen PUnit.unit).val = g ((unit R.obj).gen PUnit.unit).val) : f = g :=
  AddMonoidHom.ext fun x => apply_congr hf hg x fun _ _ => h

/-- Every element of degree `n` is the value at the generator of a map of degree `n`. -/
theorem exists_unit_hom {y : N.carrier} (hy : y ∈ N.deg n) :
    ∃ f ∈ gradedHom (unit R.obj).toDGModule N n, f ((unit R.obj).gen PUnit.unit).val = y :=
  ⟨(unit R.obj).extendDeg n fun _ => y, extendDeg_mem n fun _ => (zero_add n).symm ▸ hy,
    extendDeg_gen n _ _⟩

/-- A class of maps out of the free module of rank one is zero when its value is a boundary. -/
theorem homClass_eq_zero_iff_unitValue (f : homCycles (unit R.obj).toDGModule N n) :
    homClass f = 0 ↔ (QuotientAddGroup.mk (unitValue N n f) : N.homology n) = 0 := by
  rw [homClass_eq_zero_iff, mk_eq_zero_iff]
  constructor
  · rintro ⟨g, hg, h⟩
    refine ⟨g ((unit R.obj).gen PUnit.unit).val,
      by simpa using hg.1 unit_gen_mem, ?_⟩
    exact (homD_unit_gen N (n + 1) g).symm.trans (DFunLike.congr_fun h _)
  · rintro ⟨y, hy, h⟩
    obtain ⟨g, hg, rfl⟩ := exists_unit_hom hy
    refine ⟨g, hg, unit_hom_ext (n := n) (by simpa using homD_mem _ _ hg) f.2.1 ?_⟩
    exact (homD_unit_gen N (n + 1) g).trans h

variable (N n) in
/-- **Maps out of the free module of rank one are the homology of the target**, by the value at the
generator. -/
theorem exists_homHomology_unit_equiv :
    ∃ e : homHomology (unit R.obj).toDGModule N n ≃ₗ[R.zeroHomology] N.homology n,
      ∀ f, e (homClass f) = QuotientAddGroup.mk (unitValue N n f) := by
  let φ : homHomology (unit R.obj).toDGModule N n →+ N.homology n :=
    QuotientAddGroup.lift _ ((QuotientAddGroup.mk' _).comp (unitValue N n)) fun f hf =>
      (homClass_eq_zero_iff_unitValue f).1 ((QuotientAddGroup.eq_zero_iff f).2 hf)
  have hφ : Function.Bijective φ := by
    refine ⟨(injective_iff_map_eq_zero φ).2 fun x hx => ?_, fun y => ?_⟩
    · obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective x
      exact (homClass_eq_zero_iff_unitValue f).2 hx
    · obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
      obtain ⟨f, hf, h⟩ := exists_unit_hom y.2.1
      refine ⟨homClass ⟨f, hf, unit_hom_ext (homD_mem _ _ hf) (zero_mem _) ?_⟩,
        congrArg QuotientAddGroup.mk (Subtype.ext h)⟩
      exact (homD_unit_gen N n f).trans ((congrArg N.d h).trans y.2.2)
  refine ⟨{ AddEquiv.ofBijective φ hφ with map_smul' := fun c x => ?_ }, fun f => rfl⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective x
  rfl

end DerivedGeometry.DGModule
