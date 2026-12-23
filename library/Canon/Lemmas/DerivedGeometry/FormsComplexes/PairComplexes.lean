import Canon.DerivedGeometry.DG.DegreeZeroCycles
import Canon.Lemmas.DerivedGeometry.ModulePairs.Basic
import Canon.Lemmas.DerivedGeometry.FormsComplexes.ComplexOver

/-!
# Simplicial dg modules as complexes of simplicial modules

A simplicial commutative dg algebra with a simplicial dg module has the simplicial algebra of its
cycles of degree zero, and the elements of each degree of the module are a simplicial module over
it.  This gives a complex of simplicial modules, functorially, and quasi-isomorphisms at all levels
give quasi-isomorphisms.

## Main definitions and results

* `DerivedGeometry.ModulePair.toComplexOver k`: the functor.
* `DerivedGeometry.ModulePair.quasiIso_degreeMap`.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat SimplicialDifferential

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

open SimplicialModuleTuple

namespace ModulePair

variable (k) in
/-- The algebra of degree-zero cycles of a pair. -/
noncomputable def cycles : ModulePair k ⥤ CommAlgCat.{u} k where
  obj X := CommDGAlgCat.degreeZeroCycles.obj X.alg
  map f := CommDGAlgCat.degreeZeroCycles.map (algMap f)

variable (k) in
/-- The elements of one degree of the module of a pair. -/
noncomputable def degree (m : ℤ) : ModulePair k ⥤ AddCommGrpCat.{u} where
  obj X := AddCommGrpCat.of (X.module.deg m)
  map {X Y} f := AddCommGrpCat.ofHom
    (((AddMonoidHom.mk' (DGModuleOver.Hom.apply f) (DGModuleOver.Hom.apply_add f)).comp
      (X.module.deg m).subtype).codRestrict (Y.module.deg m) fun x =>
        DGModuleOver.Hom.apply_mem f x.2)

variable (k) in
/-- The differential from one degree to the next lower one. -/
noncomputable def differential (m : ℤ) : degree k (m + 1) ⟶ degree k m where
  app X := AddCommGrpCat.ofHom ((X.module.d.comp (X.module.deg (m + 1)).subtype).codRestrict
    (X.module.deg m) fun x => by simpa using X.module.d_mem x.2)
  naturality _ _ f := AddCommGrpCat.ext fun x => Subtype.ext (DGModuleOver.Hom.apply_d f x.1).symm

variable (S : SimplicialObject (ModulePair k)) (m : ℤ) (n : SimplexCategoryᵒᵖ)

/-- The elements of one degree are a module over the degree-zero cycles. -/
noncomputable instance : Module
    ((algebraRing (S ⋙ cycles k) ⋙ forget₂ CommRingCat RingCat).obj n)
    ((S ⋙ degree k m).obj n) :=
  let A : Subalgebra k (S.obj n).alg.obj.carrier := CommDGAlgCat.zeroCycles (S.obj n).alg
  let G : AddSubgroup (S.obj n).module.carrier := (S.obj n).module.deg m
  have h : ∀ (r : A) {x}, x ∈ G → r.1 • x ∈ G := fun r x hx => by
    simpa using (S.obj n).module.smul_mem r.2.1 hx
  show Module A G from
  { smul := fun r x => ⟨r.1 • x.1, h r x.2⟩
    one_smul := fun x => Subtype.ext (one_smul _ x.1)
    mul_smul := fun r s x => Subtype.ext (mul_smul r.1 s.1 x.1)
    smul_zero := fun r => Subtype.ext (smul_zero r.1)
    smul_add := fun r x y => Subtype.ext (smul_add r.1 x.1 y.1)
    add_smul := fun r s x => Subtype.ext (add_smul r.1 s.1 x.1)
    zero_smul := fun x => Subtype.ext (zero_smul _ x.1) }

/-- The simplicial module of the elements of one degree. -/
noncomputable def degreeTerm :
    PresheafOfModules.{u} (algebraRing (S ⋙ cycles k) ⋙ forget₂ CommRingCat RingCat) :=
  PresheafOfModules.ofPresheaf (S ⋙ degree k m) fun _ _ θ r x =>
    Subtype.ext (DGModuleOver.Hom.apply_smul (S.map θ) r.1 x.1)

/-- The differential of simplicial modules. -/
noncomputable def degreeDifferential : degreeTerm S (m + 1) ⟶ degreeTerm S m :=
  PresheafOfModules.homMk (Functor.whiskerLeft S (differential k m)) fun n r x =>
    Subtype.ext (DGModule.d_smul_of_cycle (S.obj n).module r.2.1 r.2.2 x.1)

/-- The complex of the degrees of a simplicial pair. -/
noncomputable def degreeComplex : ModuleComplex (algebraRing (S ⋙ cycles k)) :=
  ChainComplex.of (degreeTerm S) (degreeDifferential S) fun _ =>
    PresheafOfModules.hom_ext fun n => ModuleCat.hom_ext (LinearMap.ext fun x =>
      Subtype.ext ((S.obj n).module.d_d x.1))

/-- An element of the complex as one of the module of the level. -/
noncomputable def degreeValue : ((degreeComplex S).X m).obj n →+ (S.obj n).module.carrier :=
  ((S.obj n).module.deg m).subtype

theorem degreeValue_injective : Function.Injective (degreeValue S m n) :=
  Subtype.val_injective

/-- The values of the differential. -/
theorem degreeValue_d (i j : ℤ) (h : j + 1 = i) (x : ((degreeComplex S).X i).obj n) :
    degreeValue S j n (((degreeComplex S).d i j).app n x) =
      (S.obj n).module.d (degreeValue S i n x) := by
  subst h
  exact congrArg (fun f : degreeTerm S (j + 1) ⟶ degreeTerm S j => degreeValue S j n (f.app n x))
    (ChainComplex.of_d _ _ j)

variable {S} {T : SimplicialObject (ModulePair k)} (f : S ⟶ T)

/-- The map of complexes of a map of simplicial pairs. -/
noncomputable def degreeMap : degreeComplex S ⟶
    (restrictComplex (Functor.whiskerRight f (cycles k))).obj (degreeComplex T) where
  f m := PresheafOfModules.homMk (Functor.whiskerRight f (degree k m)) fun n r x =>
    Subtype.ext (DGModuleOver.Hom.apply_smul (f.app n) r.1 x.1)
  comm' i j h := PresheafOfModules.hom_ext fun n => ModuleCat.hom_ext (LinearMap.ext fun x =>
    degreeValue_injective T j n ((degreeValue_d T n i j h _).trans
      ((DGModuleOver.Hom.apply_d (f.app n) _).symm.trans
        (congrArg (DGModuleOver.Hom.apply (f.app n)) (degreeValue_d S n i j h x).symm))))

variable (k) in
/-- **Simplicial pairs as complexes over simplicial algebras.** -/
noncomputable def toComplexOver : SimplicialObject (ModulePair k) ⥤ ComplexOver k where
  obj S := ⟨S ⋙ cycles k, degreeComplex S⟩
  map f := ⟨Functor.whiskerRight f (cycles k), degreeMap f⟩
  map_id _ := ComplexOver.hom_ext rfl fun _ _ _ => rfl
  map_comp _ _ := ComplexOver.hom_ext rfl fun _ _ _ => rfl

/-- **Quasi-isomorphisms at all levels give a quasi-isomorphism of complexes.** -/
theorem quasiIso_degreeMap (hf : ∀ n, DGModule.quasiIsomorphisms (S.obj n).alg.obj
    (DGModuleOver.Hom.map (f.app n))) : QuasiIso (degreeMap f) := by
  refine (quasiIso_iff_forall_level _).2 fun m n => ?_
  obtain ⟨h₁, h₂⟩ := hf n m
  refine ⟨fun z hz => ?_, fun x w hx hw => ?_⟩
  · obtain ⟨x, hx, w, hw, e⟩ := h₁ (degreeValue T m n z)
      ⟨z.2, (degreeValue_d T n m (m - 1) (sub_add_cancel m 1) z).symm.trans
        ((congrArg (degreeValue T (m - 1) n) hz).trans (map_zero _))⟩
    refine ⟨⟨x, hx.1⟩, -⟨w, hw⟩, degreeValue_injective S (m - 1) n
      ((degreeValue_d S n m (m - 1) (sub_add_cancel m 1) _).trans (hx.2.trans (map_zero _).symm)),
      degreeValue_injective T m n ?_⟩
    refine Eq.trans ?_ (map_add (degreeValue T m n) _ _).symm
    refine Eq.trans ?_ (congrArg (_ + ·) ((degreeValue_d T n (m + 1) m rfl _).trans
      ((map_neg (T.obj n).module.d w).trans (congrArg Neg.neg e))).symm)
    exact (eq_add_neg_of_add_eq (add_sub_cancel _ _)).trans rfl
  · obtain ⟨y, hy, e⟩ := h₂ (degreeValue S m n x)
      ⟨x.2, (degreeValue_d S n m (m - 1) (sub_add_cancel m 1) x).symm.trans
        ((congrArg (degreeValue S (m - 1) n) hx).trans (map_zero _))⟩
      ⟨degreeValue T (m + 1) n w, w.2, (degreeValue_d T n (m + 1) m rfl w).symm.trans
        (congrArg (degreeValue T m n) hw).symm⟩
    exact ⟨⟨y, hy⟩, degreeValue_injective S m n
      (e.symm.trans (degreeValue_d S n (m + 1) m rfl ⟨y, hy⟩).symm)⟩

end ModulePair

end DerivedGeometry
