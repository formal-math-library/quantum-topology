import Canon.DerivedGeometry.DG.DegreeZeroAlgebra
import Canon.Lemmas.Algebra.SimplicialModules.ConstantReplacement
import Canon.Lemmas.DerivedGeometry.DGModule.DegreeZero
import Canon.Lemmas.DerivedGeometry.SimplicialModules.FibreComplexes

/-!
# The levels of a complex of simplicial modules as dg modules

At every level a complex of modules over a simplicial algebra sums to a dg module over the
algebra of the level in degree zero, and the operators give semilinear maps of these.

## Main definitions

* `DerivedGeometry.SimplicialModuleTuple.levelDGModule K n`.
* `DerivedGeometry.SimplicialModuleTuple.sumLevels A`: the functor to simplicial pairs of an
  algebra and a dg module.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialDifferential DirectSum

namespace DerivedGeometry.SimplicialModuleTuple

variable {k : Type u} [CommRing k] {A : SimplicialObject (CommAlgCat.{u} k)}

variable (K : ModuleComplex (algebraRing A))

/-- An element of one degree in the sum is that of its part. -/
theorem sumOf_sumPart_of_mem {n : SimplexCategoryᵒᵖ} {m : ℤ} {x : (sumModule K).obj n}
    (hx : x ∈ (sumOf K n m).range) : sumOf K n m (sumPart K n m x) = x := by
  obtain ⟨v, rfl⟩ := hx
  rw [sumPart_sumOf_same]

/-- The sum at a level as a module over the algebra of the level. -/
noncomputable instance sumModuleLevel (n : SimplexCategoryᵒᵖ) :
    Module (dgAlgebras A n).obj.carrier ((sumModule K).obj n) :=
  inferInstanceAs (Module ((algebraRing A ⋙ forget₂ CommRingCat RingCat).obj n)
    ((sumModule K).obj n))

/-- The dg module of a level of a complex. -/
noncomputable def levelDGModule (n : SimplexCategoryᵒᵖ) : DGModule (dgAlgebras A n).obj where
  carrier := (sumModule K).obj n
  module := sumModuleLevel K n
  deg m := (sumOf K n m).range
  isInternal := by
    classical
    let r : (⨁ m : ℤ, (K.X m).obj n) →+ ⨁ m, (sumOf K n m).range :=
      DirectSum.map fun m => (sumOf K n m).rangeRestrict
    have hr : Function.Surjective r :=
      (DirectSum.map_surjective _).2 fun m => (sumOf K n m).rangeRestrict_surjective
    have hid : ∀ x, DirectSum.coeAddMonoidHom (fun m => (sumOf K n m).range) (r x) = x :=
      fun x => DFunLike.congr_fun (show (DirectSum.coeAddMonoidHom _).comp r = AddMonoidHom.id _
        from DirectSum.addHom_ext fun m y => by simp [r]; rfl) x
    refine ⟨fun x y hxy => ?_, fun x => ⟨r x, hid x⟩⟩
    obtain ⟨a, rfl⟩ := hr x
    obtain ⟨b, rfl⟩ := hr y
    exact congrArg r ((hid a).symm.trans (hxy.trans (hid b)))
  smul_mem {m i a x} ha hx := by
    by_cases hm : m = 0
    · subst hm
      obtain ⟨v, rfl⟩ := hx
      rw [zero_add]
      exact ⟨(show (algebraRing A ⋙ forget₂ CommRingCat RingCat).obj n from a) • v,
        map_smul (DirectSum.lof _ ℤ (fun i => (K.X i).obj n) i) _ v⟩
    · obtain rfl : a = 0 := CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hm ha
      exact (zero_smul (dgAlgebras A n).obj.carrier x).symm ▸ zero_mem _
  d := ((sumDifferential K).app n).hom.toAddMonoidHom
  d_mem {m x} hx := by
    obtain ⟨v, rfl⟩ := hx
    exact ⟨(K.d m (m - 1)).app n v, (sumDifferential_sumOf n m v).symm⟩
  d_d x := congrArg (fun f : sumModule K ⟶ sumModule K => f.app n x) (sumDifferential_comp_self K)
  d_smul {m a} x ha := by
    by_cases hm : m = 0
    · subst hm
      refine Eq.trans (((sumDifferential K).app n).hom.map_smul
        (show (algebraRing A ⋙ forget₂ CommRingCat RingCat).obj n from a) x) ?_
      simp
    · obtain rfl : a = 0 := CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hm ha
      simp

/-- The operators between the levels, as maps of pairs of an algebra and a module. -/
noncomputable def levelOperator {n l : SimplexCategoryᵒᵖ} (θ : n ⟶ l) :
    (⟨(dgAlgebras A n).obj, levelDGModule K n⟩ : DGModuleOver.{u} k) ⟶
      ⟨(dgAlgebras A l).obj, levelDGModule K l⟩ :=
  DGModuleOver.homMk (DGModule.degreeZeroHom (A.map θ).hom) ((sumModule K).presheaf.map θ).hom
    (fun r x => (sumModule K).map_smul θ r x)
    (fun {m x} hx => by
      obtain ⟨v, rfl⟩ := hx
      exact ⟨(K.X m).map θ v, (sumModule_map_sumOf K θ m v).symm⟩)
    (fun x => (PresheafOfModules.naturality_apply (sumDifferential K) θ x).symm)

variable {K} {L : ModuleComplex (algebraRing A)}

/-- A map of complexes at a level, as a map of pairs. -/
noncomputable def levelSumHom (f : K ⟶ L) (n : SimplexCategoryᵒᵖ) :
    (⟨(dgAlgebras A n).obj, levelDGModule K n⟩ : DGModuleOver.{u} k) ⟶
      ⟨(dgAlgebras A n).obj, levelDGModule L n⟩ :=
  DGModuleOver.homMk (𝟙 _) ((sumHom f).app n).hom.toAddMonoidHom
    (fun r x => ((sumHom f).app n).hom.map_smul r x)
    (fun {m x} hx => by
      obtain ⟨v, rfl⟩ := hx
      exact ⟨(f.f m).app n v, (sumHom_sumOf f n m v).symm⟩)
    (fun x => congrArg (fun g : sumModule K ⟶ sumModule L => g.app n x)
      (sumDifferential_comp_sumHom f))

variable (A) in
/-- **The levels of the complexes over `A`**, as simplicial pairs of an algebra and a module. -/
noncomputable def sumLevels :
    ModuleComplex (algebraRing A) ⥤ SimplexCategoryᵒᵖ ⥤ DGModuleOver.{u} k where
  obj K :=
    { obj := fun n => ⟨(dgAlgebras A n).obj, levelDGModule K n⟩
      map := levelOperator K
      map_id := fun n => DGModuleOver.hom_ext
        ((congrArg (fun f => DGModule.degreeZeroHom f) (congrArg CommAlgCat.Hom.hom (A.map_id n))).trans
          DGModule.degreeZeroHom_id)
        fun x => ConcreteCategory.congr_hom ((sumModule K).presheaf.map_id n) x
      map_comp := fun θ η => DGModuleOver.hom_ext
        ((congrArg (fun f => DGModule.degreeZeroHom f)
          (congrArg CommAlgCat.Hom.hom (A.map_comp θ η))).trans
            (DGModule.degreeZeroHom_comp _ _))
        fun x => ConcreteCategory.congr_hom ((sumModule K).presheaf.map_comp θ η) x }
  map f :=
    { app := levelSumHom f
      naturality := fun _ _ θ => DGModuleOver.hom_ext
        ((Category.comp_id _).trans (Category.id_comp _).symm)
        fun x => PresheafOfModules.naturality_apply (sumHom f) θ x }
  map_id K := NatTrans.ext (funext fun n => DGModuleOver.hom_ext rfl fun x =>
    congrArg (fun g : sumModule K ⟶ sumModule K => g.app n x) sumHom_id)
  map_comp {K _ M} f g := NatTrans.ext (funext fun n => DGModuleOver.hom_ext
    (Category.id_comp _).symm fun x =>
      congrArg (fun e : sumModule K ⟶ sumModule M => e.app n x) (sumHom_comp f g))

end DerivedGeometry.SimplicialModuleTuple
