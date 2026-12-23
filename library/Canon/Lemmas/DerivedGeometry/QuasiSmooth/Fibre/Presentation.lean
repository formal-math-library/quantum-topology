import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Fibre.CoordinateCells
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Fibre.QuasiSmooth
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.PerfectCriterion.Iff

/-!
# Algebras with a presentation as a derived fibre

Let a semifree algebra `A` be presented as the derived fibre over `0` of a map `φ : U → 𝔸^m` with
`U = Spec R` smooth.  The cells bounding the coordinates give a map to `A` bijective on homology,
so the functions on `A` are `R ⧸ (φ)` and `A` is quasi-smooth.  A map bijective on homology out of
`A` carries the presentation to its target.

* `DerivedGeometry.DerivedFibrePresentation.surjective_and_ker`: the functions on the fibre;
* `DerivedGeometry.DerivedFibrePresentation.finiteType_zeroHomology`: they are of finite type;
* `DerivedGeometry.DerivedFibrePresentation.isQuasiSmoothAlgebra`: the fibre is quasi-smooth;
* `DerivedGeometry.DerivedFibrePresentation.push`: transport along a quasi-isomorphism.
-/

universe u

open CategoryTheory DirectSum CommDGAlgCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace IsHomologyBijective

variable {A B : CommDGAlgCat.{u} k} {f : B ⟶ A}

/-- A homogeneous cycle whose image bounds has a homogeneous primitive. -/
theorem exists_deg_primitive (hf : IsHomologyBijective f) (n : ℤ) (b : B.obj.carrier)
    (hb : b ∈ B.obj.deg n) (hdb : B.obj.d b = 0) (a : A.obj.carrier)
    (_ : a ∈ A.obj.deg (n + 1)) (h : f.hom.toAlgHom b = A.obj.d a) :
    ∃ c ∈ B.obj.deg (n + 1), B.obj.d c = b := by
  classical
  obtain ⟨c, hc⟩ := hf.2 b hdb ⟨a, h.symm⟩
  exact ⟨_, (decompose B.obj.deg c (n + 1)).2, by
    rw [d_decompose, hc, add_sub_cancel_right, decompose_of_mem_same _ hb]⟩

/-- A homogeneous cycle of the target is, up to a boundary, the image of one of the same degree. -/
theorem exists_deg_preimage (hf : IsHomologyBijective f) (n : ℤ) (a : A.obj.carrier)
    (ha : a ∈ A.obj.deg n) (hda : A.obj.d a = 0) :
    ∃ b ∈ B.obj.deg n, B.obj.d b = 0 ∧
      ∃ c ∈ A.obj.deg (n + 1), a = f.hom.toAlgHom b + A.obj.d c := by
  classical
  obtain ⟨b, c, hdb, e⟩ := hf.1 a hda
  refine ⟨_, (decompose B.obj.deg b n).2, by rw [d_decompose, hdb, decompose_zero]; rfl,
    _, (decompose A.obj.deg c (n + 1)).2, ?_⟩
  rw [map_decompose, d_decompose, add_sub_cancel_right, ← AddMemClass.coe_add,
    ← DirectSum.add_apply, ← decompose_add, e, decompose_of_mem_same _ ha]

end IsHomologyBijective

namespace DerivedFibrePresentation

variable [Algebra ℚ k] {R : Type u} [CommRing R] [Algebra k R] {m : ℕ} {φ : Fin m → R}
  {A : {A : CommDGAlgCat.{u} k // IsSemifree A}} {θ : R →ₐ[k] A.1.zeroHomology}
  (P : DerivedFibrePresentation φ A θ)

include P in
/-- The functions on the fibre are the functions on the zero locus of `φ`. -/
theorem surjective_and_ker :
    Function.Surjective θ ∧ RingHom.ker θ = Ideal.span (Set.range φ) := by
  obtain ⟨GU⟩ := FreeGenerators.nonempty_of_isSemifree P.model.2
  obtain ⟨GA⟩ := FreeGenerators.nonempty_of_isSemifree A.2
  have h := (coordinateCells P.coordinates).surjective_and_ker_of_comp_eq GU (fun _ => rfl)
    (fun j => P.coordinates j.down) (fun j => d_gen_coordinateCells P.coordinates j.down) GA
    (fun n b hb hdb => P.isHomologyBijective_cellMap.exists_deg_primitive n b hb hdb)
    P.isHomologyBijective_cellMap.exists_deg_preimage P.iso θ
    (P.map_class.trans (congrArg zeroHomologyMap P.incl_cellMap.symm))
  refine ⟨h.1, h.2.trans (congrArg Ideal.span (Set.ext fun r => ?_))⟩
  exact ⟨fun ⟨j, hj⟩ => ⟨j.down, (P.equations_class j.down).symm.trans hj⟩,
    fun ⟨i, hi⟩ => ⟨ULift.up i, (P.equations_class i).trans hi⟩⟩

include P in
/-- The fibre of an algebra of finite type is of finite type in degree zero. -/
theorem finiteType_zeroHomology [Algebra.FiniteType k R] :
    Algebra.FiniteType k A.1.zeroHomology :=
  Algebra.FiniteType.of_surjective θ P.surjective_and_ker.1

include P in
/-- The fibre of a smooth algebra over a Noetherian ring has amplitude `[0, 1]`. -/
theorem isExactAfterTensor_and_isFiniteDegreeOne [IsNoetherianRing k] [Algebra.Smooth k R]
    (GA : FreeGenerators A.1) :
    Amplitude.IsExactAfterTensor GA ∧ Amplitude.IsFiniteDegreeOne GA := by
  obtain ⟨GU⟩ := FreeGenerators.nonempty_of_isSemifree P.model.2
  have : Algebra.Smooth k P.model.1.zeroHomology := Algebra.Smooth.of_equiv P.iso.symm
  exact (coordinateCells P.coordinates).isExactAfterTensor_and_isFiniteDegreeOne GU
    (fun _ => rfl) GA
    (fun n b hb hdb => P.isHomologyBijective_cellMap.exists_deg_primitive n b hb hdb)
    P.isHomologyBijective_cellMap.exists_deg_preimage P.vanishes

include P in
/-- **The derived fibre of a map from a smooth affine scheme to affine space is quasi-smooth.** -/
theorem isQuasiSmoothAlgebra [IsNoetherianRing k] [Algebra.Smooth k R] :
    DG.IsQuasiSmoothAlgebra A := by
  obtain ⟨GA⟩ := FreeGenerators.nonempty_of_isSemifree A.2
  have := P.finiteType_zeroHomology
  exact (isQuasiSmoothAlgebra_iff GA).2 (P.isExactAfterTensor_and_isFiniteDegreeOne GA)

variable {A' : {A : CommDGAlgCat.{u} k // IsSemifree A}} {f : A.1 ⟶ A'.1}

/-- The cells compute the target of a quasi-isomorphism out of the fibre. -/
theorem isHomologyBijective_cellMap_comp (hf : IsHomologyBijective f) :
    IsHomologyBijective (P.cellMap ≫ f) := by
  refine ⟨fun y hy => ?_, fun a ha h =>
    P.isHomologyBijective_cellMap.2 a ha
      (hf.2 _ (by rw [← P.cellMap.hom.map_d, ha, map_zero]) h)⟩
  obtain ⟨a, b, ha, rfl⟩ := hf.1 y hy
  obtain ⟨a', b', ha', rfl⟩ := P.isHomologyBijective_cellMap.1 a ha
  refine ⟨a', f.hom.toAlgHom b' + b, ha', ?_⟩
  show f.hom.toAlgHom (P.cellMap.hom.toAlgHom a') + _ = _
  rw [map_add, map_add, f.hom.map_d, add_assoc]

/-- A presentation of `A` gives one of the target of a quasi-isomorphism out of `A`. -/
noncomputable def push (hf : IsHomologyBijective f) :
    DerivedFibrePresentation φ A' ((zeroHomologyMap f).comp θ) :=
  have h := (isHomologyBijective_coordinateCells_iff P.coordinates P.equations_free (P.map ≫ f)
    (P.cellMap ≫ f) (by rw [← Category.assoc, P.incl_cellMap]) fun j =>
      (congrArg f.hom.toAlgHom (P.cellMap_gen j)).trans (map_zero _)).1
    (P.isHomologyBijective_cellMap_comp hf)
  { model := P.model
    iso := P.iso
    vanishes := P.vanishes
    equations := P.equations
    equations_class := P.equations_class
    equations_free := P.equations_free
    map := P.map ≫ f
    map_equations := fun i =>
      (congrArg f.hom.toAlgHom (P.map_equations i)).trans (map_zero _)
    map_class := by
      rw [AlgHom.comp_assoc, P.map_class]
      exact Ideal.Quotient.algHom_ext k rfl
    map_surjective := h.1
    map_injective := h.2 }

end DerivedFibrePresentation

end DerivedGeometry
