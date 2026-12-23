import Canon.LanglandsStatement.ExponentialCrystal.Witnesses.LiftedPoints
import Canon.LanglandsStatement.ExponentialCrystal.Witnesses.PlanePairs
import Canon.Lemmas.TangleGeneral.Fibration.Deformation

/-!
# Lifts of the same classes

Simplices of paths of exponentials over one family of algebras whose vertices have the same classes
modulo nilpotents are homotopic over the algebras.

## Main results

* `LanglandsStatement.CyclePoint.exists_homotopy_of_classes`
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory SSet
open DerivedGeometry CommDGAlgCat CoherentNerve InfinityCat

namespace LanglandsStatement.CyclePoint

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The identity of an algebra has nilpotent displacement between points of one class. -/
theorem sId_mem {A : (semifreeAlgebras k).Obj} {a b : zeroCycles A.1}
    (h : toClasses ⟨A, a⟩ = toClasses ⟨A, b⟩) (d : SimplexCategoryᵒᵖ) :
    sId A d ∈ ((nilpotentMaps k).hom ⟨A, a⟩ ⟨A, b⟩).obj d := by
  have h₀ : homEquiv' A A (𝟙 A) ∈ ((nilpotentMaps k).hom ⟨A, a⟩ ⟨A, b⟩).obj (op ⦋0⦌) := by
    refine isNilpotent_shift (X := ⟨A, a⟩) (Y := ⟨A, b⟩) (f := 𝟙 A) ?_
    exact (Functor.map_id_apply (semifreeClasses k) A _).trans (eq_of_heq (Sigma.mk.inj h).2)
  rw [homEquiv'_id] at h₀
  have h₁ : (sHom A A).map (d.unop.const ⦋0⦌ 0).op (sId A (op ⦋0⦌)) = sId A d :=
    (NatTrans.naturality_apply (eId SSet A) (d.unop.const ⦋0⦌ 0).op PUnit.unit).symm
  exact h₁ ▸ ((nilpotentMaps k).hom ⟨A, a⟩ ⟨A, b⟩).map (d.unop.const ⦋0⦌ 0).op h₀

/-- Nilpotence of the displacement depends on the classes of the points. -/
theorem mem_nilpotentMaps {A B : (semifreeAlgebras k).Obj} {a a' : zeroCycles A.1}
    {b b' : zeroCycles B.1} (ha : toClasses ⟨A, a⟩ = toClasses ⟨A, a'⟩)
    (hb : toClasses ⟨B, b⟩ = toClasses ⟨B, b'⟩) {d : SimplexCategoryᵒᵖ} {F : (sHom A B).obj d}
    (hF : F ∈ ((nilpotentMaps k).hom ⟨A, a'⟩ ⟨B, b'⟩).obj d) :
    F ∈ ((nilpotentMaps k).hom ⟨A, a⟩ ⟨B, b⟩).obj d := by
  have h := (nilpotentMaps k).comp_mem (x := ⟨A, a⟩) (y := ⟨A, a'⟩) (z := ⟨B, b⟩) (sId_mem ha d)
    ((nilpotentMaps k).comp_mem (x := ⟨A, a'⟩) (y := ⟨B, b'⟩) (z := ⟨B, b⟩) hF (sId_mem hb.symm d))
  exact ((congrArg (sComp (sId A d)) (sComp_id F)).trans (sId_comp F)) ▸ h

omit [Algebra ℚ k] in
/-- Every class is that of a point. -/
theorem exists_toClasses_eq (p : (semifreeClasses k).Elements) :
    ∃ a : zeroCycles p.1.1, toClasses ⟨p.1, a⟩ = p := by
  obtain ⟨a⟩ := nonempty_classLift p
  exact ⟨a.1, Sigma.ext rfl (heq_of_eq a.2)⟩

variable (k) in
/-- The maps of algebras with nilpotent displacement of the points of two classes. -/
def classMaps : SimplicialSubcategory (semifreeAlgebras k).Obj (semifreeClasses k).Elements where
  obj p := p.1
  hom p q := (nilpotentMaps k).hom ⟨p.1, (exists_toClasses_eq p).choose⟩
    ⟨q.1, (exists_toClasses_eq q).choose⟩
  id_mem _ := (nilpotentMaps k).id_mem _
  comp_mem {p q r _ _ _} hF hG := (nilpotentMaps k).comp_mem
    (x := ⟨p.1, (exists_toClasses_eq p).choose⟩) (y := ⟨q.1, (exists_toClasses_eq q).choose⟩)
      (z := ⟨r.1, (exists_toClasses_eq r).choose⟩) hF hG

/-- Maps between the classes of two points are those with nilpotent displacement of the points. -/
theorem mem_classMaps_iff {X Y : CyclePoint k} {d : SimplexCategoryᵒᵖ}
    {F : (sHom X.alg Y.alg).obj d} :
    F ∈ ((classMaps k).hom X.toClasses Y.toClasses).obj d ↔
      F ∈ ((nilpotentMaps k).hom X Y).obj d :=
  have hX := (exists_toClasses_eq X.toClasses).choose_spec
  have hY := (exists_toClasses_eq Y.toClasses).choose_spec
  ⟨mem_nilpotentMaps hX.symm hY.symm, mem_nilpotentMaps hX hY⟩

variable (k) in
/-- Forgetting the paths and the lifts. -/
def toClassMaps : EnrichedFunctor SSet.{u} (ForgetEnrichment SSet.{u} (CyclePoint k))
    (classMaps k).Obj where
  obj X := (ForgetEnrichment.to (C := CyclePoint k) SSet.{u} X).toClasses
  map X Y :=
    { app := fun d => ↾fun p => ⟨p.1.1, mem_classMaps_iff.2 ((forget X Y).app d p).2⟩
      naturality := fun _ _ _ => rfl }
  map_id X := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext ?_)
    exact (congrArg (fun φ => φ.app d PUnit.unit) ((classMaps k).inclusion.map_id
      (ForgetEnrichment.to (C := CyclePoint k) SSet.{u} X).toClasses)).symm
  map_comp X Y Z := rfl

/-- Paths extend along inclusions. -/
theorem rlp_toClassMaps (X Y : CyclePoint k) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp ((toClassMaps k).map X Y) := by
  intro A B i hi
  refine ⟨fun {t b} sq => ?_⟩
  have hle : (classMaps k).hom X.toClasses Y.toClasses ≤ (nilpotentMaps k).hom X Y :=
    fun _ _ => mem_classMaps_iff.1
  let b' : B ⟶ ((nilpotentMaps k).hom X Y : SSet.{u}) := b ≫ Subcomplex.homOfLE hle
  have e (d : SimplexCategoryᵒᵖ) (x : A.obj d) : (t.app d x).1.1 = (b.app d (i.app d x)).1 := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app sq.w d) x
    exact congrArg Subtype.val h
  have sq' : CommSq t i (forget X Y) b' :=
    ⟨NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (e d x))⟩
  have : sq'.HasLift := (rlp_forget X Y i hi).sq_hasLift sq'
  have e' (d : SimplexCategoryᵒᵖ) (x : B.obj d) : (sq'.lift.app d x).1.1 = (b.app d x).1 := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app sq'.fac_right d) x
    exact congrArg Subtype.val h
  exact ⟨⟨sq'.lift, sq'.fac_left,
    NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (e' d x))⟩⟩

/-- **Lifts of the same classes are homotopic over the algebras.** -/
theorem exists_homotopy_of_classes {K : SSet.{u + 1}}
    (t t' : K ⟶ SimplicialNerve (ForgetEnrichment SSet.{u} (CyclePoint k)))
    (h : t ≫ mapOfEnriched (toAlgebras k) = t' ≫ mapOfEnriched (toAlgebras k))
    (hv : ∀ y, (ForgetEnrichment.to (C := CyclePoint k) SSet.{u}
      ((t.app (op ⦋0⦌) y).obj ⟨⟨0⟩⟩)).toClasses = (ForgetEnrichment.to (C := CyclePoint k) SSet.{u}
        ((t'.app (op ⦋0⦌) y).obj ⟨⟨0⟩⟩)).toClasses) :
    ∃ H : K ⊗ Δ[1] ⟶ SimplicialNerve (ForgetEnrichment SSet.{u} (CyclePoint k)),
      ι₀ ≫ H = t ∧ ι₁ ≫ H = t' ∧ H ≫ mapOfEnriched (toAlgebras k) =
        CartesianMonoidalCategory.fst _ _ ≫ t ≫ mapOfEnriched (toAlgebras k) := by
  have hw := rlp_monomorphisms_mapOfEnriched (toClassMaps k) (fun p => by
    obtain ⟨a, ha⟩ := exists_toClasses_eq p
    exact ⟨ForgetEnrichment.of SSet.{u} ⟨p.1, a⟩, ha⟩) rlp_toClassMaps
  have hf : t ≫ mapOfEnriched (toClassMaps k) = t' ≫ mapOfEnriched (toClassMaps k) := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun σ =>
      (classMaps k).eq_of_comp_inclusion_eq (funext fun a => ?_) ?_)
    · have key (r : K ⟶ SimplicialNerve (ForgetEnrichment SSet.{u} (CyclePoint k))) :
          (r.app (op ⦋0⦌) (K.map (SimplexCategory.const ⦋0⦌ d.unop a.as.down).op σ)).obj ⟨⟨0⟩⟩ =
            (r.app d σ).obj a :=
        congrArg (fun T : (SimplicialNerve (ForgetEnrichment SSet.{u} (CyclePoint k))) _⦋0⦌ =>
          T.obj ⟨⟨0⟩⟩) (NatTrans.naturality_apply r _ σ)
      exact (congrArg _ (key t).symm).trans ((hv _).trans (congrArg _ (key t')))
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app h d) σ
  obtain ⟨H, h₀, h₁, h₂, -⟩ := TangleGeneral.exists_homotopy_of_rlp_monomorphisms hw
    (⊥ : K.Subcomplex).ι t t' (Subcomplex.isInitialBot.hom_ext _ _) hf
  exact ⟨H, h₀, h₁, congrArg (· ≫ mapOfEnriched (classMaps k).inclusion) h₂⟩

end LanglandsStatement.CyclePoint
