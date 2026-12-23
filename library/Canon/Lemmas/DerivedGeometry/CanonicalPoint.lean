import Canon.DerivedGeometry.DG.HomologyModule
import Canon.DerivedGeometry.DG.ModuleObjects

/-!
# Homology of the free module on one generator in degree zero

The base change of the unit module along a map to an algebra `A` has the homology of `A`: in
degree zero it is the algebra of homology of degree zero.

## Main results

* `DerivedGeometry.CanonicalPoint.homologyEquiv`: the homology of degree zero.
-/

noncomputable section

namespace DerivedGeometry.CanonicalPoint

universe u

open CategoryTheory Opposite Simplicial

variable {k : Type u} [CommRing k] {B : DGAlgCat.{u} k} {A : CommDGAlgCat.{u} k} (f : B ⟶ A.obj)

/-- The free module on one generator of degree zero, over `A`. -/
abbrev free₁ : DGModule A.obj := ((SemifreeModule.unit B).baseChange f).toDGModule

/-- The coefficient of an element. -/
abbrev coef (x : (free₁ f).carrier) : A.obj.carrier := (show PUnit.{u + 1} →₀ A.obj.carrier from x) ⟨⟩

/-- The multiple of the generator. -/
abbrev mult (a : A.obj.carrier) : (free₁ f).carrier :=
  (Finsupp.single ⟨⟩ a : PUnit.{u + 1} →₀ A.obj.carrier)

theorem coef_mult (a : A.obj.carrier) : coef f (mult f a) = a :=
  Finsupp.single_eq_same

theorem mult_coef (x : (free₁ f).carrier) : mult f (coef f x) = x :=
  Finsupp.ext fun _ => Finsupp.single_eq_same

theorem mem_deg_iff {m : ℤ} {x : (free₁ f).carrier} :
    x ∈ (free₁ f).deg m ↔ coef f x ∈ A.obj.deg m := by
  refine ⟨fun h => ?_, fun h i => ?_⟩
  · have := h ⟨⟩
    change coef f x ∈ A.obj.deg (m - (0 : ℤ)) at this
    rwa [sub_zero] at this
  · show coef f x ∈ A.obj.deg (m - (0 : ℤ))
    rwa [sub_zero]

theorem d_mult (a : A.obj.carrier) : (free₁ f).d (mult f a) = mult f (A.obj.d a) := by
  refine (SemifreeModule.extendD_single _ (PUnit.unit : PUnit.{u + 1}) a).trans ?_
  have h : ((SemifreeModule.unit B).baseChange f).differential PUnit.unit = 0 :=
    Finsupp.mapRange_zero (hf := map_zero _)
  exact (congrArg (fun z : PUnit.{u + 1} →₀ A.obj.carrier =>
    Finsupp.single PUnit.unit (A.obj.d a) + Twist.twist A.obj a • z) h).trans
      ((congrArg (Finsupp.single PUnit.unit (A.obj.d a) + ·) (smul_zero _)).trans (add_zero _))

theorem coef_d (x : (free₁ f).carrier) : coef f ((free₁ f).d x) = A.obj.d (coef f x) := by
  conv_lhs => rw [← mult_coef f x, d_mult, coef_mult]

/-- The coefficient of a cycle of degree zero. -/
def cycleCoef (x : (free₁ f).cycles 0) : CommDGAlgCat.zeroCycles A :=
  ⟨coef f x.1, (mem_deg_iff f).1 x.2.1, by
    rw [← coef_d, show (free₁ f).d x.1 = 0 from x.2.2]
    rfl⟩

/-- The multiple of the generator by a cycle of degree zero. -/
def cycleMult (a : CommDGAlgCat.zeroCycles A) : (free₁ f).cycles 0 :=
  ⟨mult f a.1, (mem_deg_iff f).2 (by rw [coef_mult]; exact a.2.1), by
    show (free₁ f).d (mult f a.1) = 0
    rw [d_mult, a.2.2]
    exact Finsupp.single_zero _⟩

/-- The class of the coefficient. -/
def coefClass : (free₁ f).homology 0 →+ A.zeroHomology :=
  QuotientAddGroup.lift _
    (AddMonoidHom.mk' (fun x => CommDGAlgCat.toZeroHomology A (cycleCoef f x)) fun x y =>
      (congrArg _ (Subtype.ext rfl : cycleCoef f (x + y) = cycleCoef f x + cycleCoef f y)).trans
        (map_add (CommDGAlgCat.toZeroHomology A) _ _))
    fun x hx => by
      obtain ⟨y, hy, e⟩ := AddSubgroup.mem_map.1 hx
      refine Ideal.Quotient.eq_zero_iff_mem.2 ⟨coef f y, (mem_deg_iff f).1 hy, ?_⟩
      exact (coef_d f y).symm.trans (congrArg (coef f) e)

theorem coefClass_mk (x : (free₁ f).cycles 0) :
    coefClass f (QuotientAddGroup.mk x) = CommDGAlgCat.toZeroHomology A (cycleCoef f x) :=
  rfl

theorem coefClass_bijective : Function.Bijective (coefClass f) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun r => ?_⟩
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
    obtain ⟨y, hy, e⟩ := Ideal.Quotient.eq_zero_iff_mem.1 hc
    refine (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_map.2 ⟨mult f y, ?_, ?_⟩)
    · exact (mem_deg_iff f).2 (by rw [coef_mult]; exact hy)
    · show (free₁ f).d (mult f y) = x.1
      rw [d_mult, e]
      exact mult_coef f x.1
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact ⟨QuotientAddGroup.mk (cycleMult f a),
      congrArg (CommDGAlgCat.toZeroHomology A) (Subtype.ext (coef_mult f a.1))⟩

/-- Homology of degree zero of the free module is the homology algebra. -/
def homologyEquiv : (free₁ f).homology 0 ≃ₗ[A.zeroHomology] A.zeroHomology :=
  LinearEquiv.ofBijective
    { toFun := coefClass f
      map_add' := map_add _
      map_smul' := fun r c => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
        exact (congrArg (CommDGAlgCat.toZeroHomology A)
          (show cycleCoef f ⟨a.1 • x.1, _⟩ = a * cycleCoef f x from Subtype.ext rfl)).trans
            (map_mul (CommDGAlgCat.toZeroHomology A) a _) }
    (coefClass_bijective f)

end DerivedGeometry.CanonicalPoint

end
