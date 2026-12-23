import Canon.BarNatan.ComplexOperation
import Canon.Export.LinkHom.CobordismOver
import Canon.Lemmas.BarNatan.ComplexOperation
import Canon.Lemmas.BarNatan.MultiLiftLinear
import Canon.Lemmas.BarNatan.PlanarOperation

/-!
# Planar composition of undotted cobordisms over a commutative ring

A planar arc diagram acts on the smoothings and cobordisms with coefficients in a commutative ring,
linearly in each hole, and hence, like a tensor product, on formal complexes over their additive
closures.

## Main definitions

* `Export.cobordismOverOp R D`: the functor of a planar arc diagram on these categories.
* `Export.complexOverOp R D`: the operation of a planar arc diagram on formal complexes.
-/

open CategoryTheory BarNatan

namespace Export

variable (R : Type) [CommRing R]

/-- The change of coefficients respects the local relations. -/
theorem localRelOver_changeCoeff (k : ℕ) (X Y : Free ℤ (Cob3 k)) (f g : X ⟶ Y)
    (h : localRel k f g) :
    localRelOver R k ((Cob3.changeCoeff R k).map f) ((Cob3.changeCoeff R k).map g) :=
  idealRelLin_changeCoefficients R (localGenOver R k) (localGenOn k)
    (fun X Y y hy => ⟨Cob3.smoothing X, Cob3.smoothing Y, y, rfl, rfl, hy,
      ((Category.id_comp _).trans (Category.comp_id _)).symm⟩)
    ((localRel_iff_idealRel k X Y f g).1 h)

/-- The functor from `Cob3l k` that reads the integer coefficients in `R`. -/
noncomputable def cob3lToOver (k : ℕ) : Cob3l k ⥤ Cob3lOver R k :=
  CategoryTheory.Quotient.lift (localRel k)
    (Cob3.changeCoeff R k ⋙ CategoryTheory.Quotient.functor (localRelOver R k))
    fun X Y f g h => CategoryTheory.Quotient.sound _ (localRelOver_changeCoeff R k X Y f g h)

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}

theorem cob3lToOver_additive (k : ℕ) : (cob3lToOver R k).Additive := by
  refine ⟨fun {X Y f g} => ?_⟩
  obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor (localRel k)).map_surjective
    (X := X.as) (Y := Y.as) f
  obtain ⟨g, rfl⟩ := (CategoryTheory.Quotient.functor (localRel k)).map_surjective
    (X := X.as) (Y := Y.as) g
  exact (congrArg (cob3lToOver R k).map
      (CategoryTheory.Quotient.functor (localRel k)).map_add.symm).trans
    (Cob3.changeCoeff R k ⋙ CategoryTheory.Quotient.functor (localRelOver R k)).map_add

/-- The gluing of cobordisms into the holes of a planar wiring diagram, with classes over `R`:
the operation over the integers at the classes of the cobordisms, its coefficients read in `R`. -/
noncomputable def arcDiagramCob (D : ArcDiagram ι ks k) (hD : D.IsDrawable) :
    (∀ i, Cob3 (ks i)) ⥤ Cob3lOver R k :=
  Functor.pi (fun i => Free.embedding ℤ (Cob3 (ks i)) ⋙ Cob3l.quotient (ks i)) ⋙
    D.coblOp hD ⋙ cob3lToOver R k

/-- The gluing of cobordisms in a planar arc diagram respects the local relations over `R` in
each hole. -/
theorem killsRelLin_cob (D : ArcDiagram ι ks k) (hD : D.IsDrawable) :
    KillsRelLin R (fun i => localRelOver R (ks i)) (arcDiagramCob R D hD) := by
  haveI := cob3lToOver_additive R k
  have he : arcDiagramCob R D hD = D.cobQuot hD ⋙ cob3lToOver R k :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun X Y c =>
      heq_of_eq (congrArg (cob3lToOver R k).map
        (D.coblOp_map hD (P := fun i => Cob3.smoothing (X i))
          (P' := fun i => Cob3.smoothing (Y i)) fun i => Cob3.cob (c i)))
  rw [he]
  exact killsRelLin_comp_of_killsRel R _ (fun i => localGenOver R (ks i)) (fun _ _ _ _ _ => Iff.rfl)
    (fun i => localRel (ks i)) (fun i => localGenOn (ks i))
    (fun i => localRel_iff_idealRel (ks i)) _ (D.killsRel_cobQuot hD) _
    fun i X Y x hx => by
      obtain ⟨O, O', y, hX, hY, hy, hx⟩ := hx
      cases hX
      cases hY
      exact ⟨y, hy, hx.trans ((Category.id_comp _).trans (Category.comp_id _))⟩

/-- The operation of a planar wiring diagram on the categories of cobordisms over `R`: a functor
that sends smoothings to the smoothing obtained by placing them into the holes and that is the
multilinear extension of the gluing of cobordisms into the cylinders over the holes. -/
noncomputable def arcDiagramOverOp (D : ArcDiagram ι ks k) (hD : D.IsDrawable) :
    (∀ i, Cob3lOver R (ks i)) ⥤ Cob3lOver R k :=
  multiLiftLin R (fun i => localRelOver R (ks i)) (arcDiagramCob R D hD)
    (killsRelLin_cob R D hD)

/-- **The planar composition on cobordisms over `R`.**  A planar arc diagram `D` sends a family
of smoothings, one for each of its holes, to the smoothing obtained by placing them into the
holes, and a family of morphisms of the categories `Cob3lOver` to the morphism obtained by gluing
cobordisms into the cylinders over the holes, extended `R`-linearly in each hole.

See more: bar-natan-tangles-cobordisms p.23
Convention: the coefficients may lie in any commutative ring, and the morphisms are combinations of abstract surfaces, as in `Export.Cob3lOver`. -/
noncomputable def cobordismOverOp (D : PlanarArcDiagram ι ks k) :
    (∀ i, Cob3lOver R (ks i)) ⥤ Cob3lOver R k :=
  arcDiagramOverOp R D.toArcDiagram D.planar

/-- The planar composition over `R` is additive in each hole. -/
theorem isSlotAdditive_cobordismOverOp (D : PlanarArcDiagram ι ks k) :
    IsSlotAdditive (cobordismOverOp R D) := by
  unfold cobordismOverOp arcDiagramOverOp
  exact isSlotAdditive_multiLiftLin R (fun i => localRelOver R (ks i)) _ _

/-- The multidegrees run over the degrees of the factors with a chain object that is not zero. -/
noncomputable abbrev factorDegrees {d : ℕ} {ks : Fin d → ℕ}
    (Ω : ∀ i, Kom (Mat_ (Cob3lOver R (ks i)))) (i : Fin d) : Finset ℤ :=
  nonzeroDegrees (Ω i)

/-- The signed differential of the composed complex squares to zero. -/
theorem operationD_comp_cobordismOverOp {d : ℕ} {ks : Fin d → ℕ}
    (D : PlanarArcDiagram (Fin d) ks k) (Ω : ∀ i, Kom (Mat_ (Cob3lOver R (ks i)))) (r : ℤ) :
    operationD (cobordismOverOp R D) (fun i => (Ω i).obj) (factorDegrees R Ω) r ≫
      operationD (cobordismOverOp R D) (fun i => (Ω i).obj) (factorDegrees R Ω) (r + 1) = 0 :=
  operationD_comp_operationD (isSlotAdditive_cobordismOverOp R D) _ _ r

/-- The composed complex, before the proof that it has finite length. -/
noncomputable def composedComplex {d : ℕ} {ks : Fin d → ℕ} (D : PlanarArcDiagram (Fin d) ks k)
    (Ω : ∀ i, Kom (Mat_ (Cob3lOver R (ks i)))) : CochainComplex (Mat_ (Cob3lOver R k)) ℤ :=
  CochainComplex.of (operationObj (cobordismOverOp R D) (fun i => (Ω i).obj) (factorDegrees R Ω))
    (operationD (cobordismOverOp R D) (fun i => (Ω i).obj) (factorDegrees R Ω))
    (operationD_comp_cobordismOverOp R D Ω)

/-- The composed complex is the one of `BarNatan.complexOperation`. -/
theorem composedComplex_eq {d : ℕ} {ks : Fin d → ℕ} (D : PlanarArcDiagram (Fin d) ks k)
    (Ω : ∀ i, Kom (Mat_ (Cob3lOver R (ks i)))) :
    composedComplex R D Ω = (complexOperation (cobordismOverOp R D) Ω).obj := by
  simp only [composedComplex, complexOperation, operationComplex]
  congr 1
  funext r
  rw [if_pos (operationD_comp_cobordismOverOp R D Ω)]

/-- **The operation of a planar arc diagram on complexes over `R`.**  For formal complexes `Ω i`
over the additive closures of the categories `Cob3lOver`, one for each hole, the complex
`D(Ω₁, …, Ω_d)`: it is formed like a tensor product of complexes from the planar composition of
`D`, with the chain objects graded by the total degree and the differential the sum over the
holes of the differential of that factor with the sign of the degrees before it, composed with
identities in the other holes.  This differential squares to zero, the composition being additive
in each hole (`Export.operationD_comp_cobordismOverOp`), and the complex has finite length.

See more: bar-natan-tangles-cobordisms p.24
Convention: multidegrees with a zero chain object are left out of the sums, as in `BarNatan.complexOperation`. -/
noncomputable def complexOverOp {d : ℕ} {ks : Fin d → ℕ} (D : PlanarArcDiagram (Fin d) ks k)
    (Ω : ∀ i, Kom (Mat_ (Cob3lOver R (ks i)))) : Kom (Mat_ (Cob3lOver R k)) :=
  ⟨composedComplex R D Ω, (composedComplex_eq R D Ω).symm ▸
    finiteLength_operationComplex (cobordismOverOp R D) _ _⟩

/-- The complex is the one that `BarNatan.complexOperation` forms from the planar composition. -/
theorem complexOverOp_eq {d : ℕ} {ks : Fin d → ℕ} (D : PlanarArcDiagram (Fin d) ks k)
    (Ω : ∀ i, Kom (Mat_ (Cob3lOver R (ks i)))) :
    complexOverOp R D Ω = complexOperation (cobordismOverOp R D) Ω :=
  CategoryTheory.ObjectProperty.FullSubcategory.ext (composedComplex_eq R D Ω)

end Export
