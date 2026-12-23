/-
A class of morphisms of families, closed under paths, and its paths.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Extension.Members
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.DiskFunctor

/-!
# Wide subcategories of families

A class of morphisms of families that contains the identities, is closed under composition and is
invariant along paths gives a topological category in which classes of paths are those of all
morphisms of families.

* `FactorizationHomology.Bridge.FamClass`, `FamClass.Wide`: the class and its category.
* `FamClass.liftClass`, `FamClass.valClass`: the classes of paths in the category and in all
  morphisms, a bijection compatible with concatenation and composition.
-/

universe u

open CategoryTheory InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  (U : C ⥤ Type u) (hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2)

/-- A class of morphisms of families with identities, composites and invariance along paths. -/
structure FamClass where
  /-- The class. -/
  mem : ∀ {X Y : Fam U hC}, (X ⟶ Y) → Prop
  mem_id : ∀ X : Fam U hC, mem (𝟙 X)
  mem_comp : ∀ {X Y Z : Fam U hC} {F : X ⟶ Y} {G : Y ⟶ Z}, mem F → mem G → mem (F ≫ G)
  mem_path : ∀ {X Y : Fam U hC} {F G : X ⟶ Y}, Path F G → mem F → mem G

namespace FamClass

variable {U hC} (Q : FamClass U hC)

/-- The families, with the morphisms of the class. -/
structure Wide (Q : FamClass U hC) : Type (u + 1) where
  /-- The family. -/
  fam : Fam U hC

instance instCategory : Category.{u} Q.Wide where
  Hom X Y := {F : X.fam ⟶ Y.fam // Q.mem F}
  id X := ⟨𝟙 X.fam, Q.mem_id _⟩
  comp F G := ⟨F.1 ≫ G.1, Q.mem_comp F.2 G.2⟩

instance instTopologicalSpaceHom (X Y : Q.Wide) : TopologicalSpace (X ⟶ Y) :=
  .induced Subtype.val inferInstance

theorem continuous_comp (X Y Z : Q.Wide) :
    Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2 :=
  continuous_induced_rng.2 <| by
    have h₁ : Continuous fun F : X ⟶ Y => F.1 := continuous_induced_dom
    have h₂ : Continuous fun G : Y ⟶ Z => G.1 := continuous_induced_dom
    exact (Fam.continuous_comp_hom X.fam Y.fam Z.fam).comp
      ((h₁.comp continuous_fst).prodMk (h₂.comp continuous_snd))

variable {Q} {X Y Z : Q.Wide}

theorem wide_ext {F G : X ⟶ Y} (h : F.1 = G.1) : F = G :=
  Subtype.ext h

/-- Every morphism of a path from a morphism of the class is in it. -/
theorem mem_of_path {F : X ⟶ Y} {G : X.fam ⟶ Y.fam} (γ : Path F.1 G) (t : unitInterval) :
    Q.mem (γ t) :=
  Q.mem_path
    { toFun := fun s => γ (t * s)
      continuous_toFun := γ.continuous.comp (Continuous.subtype_mk
        (continuous_const.mul continuous_subtype_val) _)
      source' := by simp
      target' := by simp } F.2

/-- A path in the class. -/
def liftPath {F G : X ⟶ Y} (γ : Path F.1 G.1) : Path F G where
  toFun t := ⟨γ t, mem_of_path γ t⟩
  continuous_toFun := continuous_induced_rng.2 γ.continuous
  source' := wide_ext γ.source
  target' := wide_ext γ.target

theorem liftPath_homotopic {F G : X ⟶ Y} {γ δ : Path F.1 G.1} (h : Path.Homotopic γ δ) :
    Path.Homotopic (liftPath γ) (liftPath δ) := by
  obtain ⟨H⟩ := h
  have hm : ∀ z, Q.mem (H z) := fun z =>
    Q.mem_path
      { toFun := fun s => H (z.1 * s, z.2 * s)
        continuous_toFun := H.continuous.comp ((Continuous.subtype_mk
          (continuous_const.mul continuous_subtype_val) _).prodMk (Continuous.subtype_mk
          (continuous_const.mul continuous_subtype_val) _))
        source' := by simp
        target' := by simp } F.2
  exact ⟨{
    toFun := fun z => ⟨H z, hm z⟩
    continuous_toFun := continuous_induced_rng.2 H.continuous
    map_zero_left := fun t => wide_ext (H.apply_zero t)
    map_one_left := fun t => wide_ext (H.apply_one t)
    prop' := fun s t ht => wide_ext (H.eq_fst s ht) }⟩

/-- The class of paths in the class of morphisms. -/
def liftClass {F G : X ⟶ Y} (c : Path.Homotopic.Quotient F.1 G.1) :
    Path.Homotopic.Quotient F G :=
  Quotient.lift (fun γ => Path.Homotopic.Quotient.mk (liftPath γ))
    (fun _ _ h => Path.Homotopic.Quotient.eq.2 (liftPath_homotopic h)) c

/-- The class of paths in all morphisms. -/
def valClass {F G : X ⟶ Y} (c : Path.Homotopic.Quotient F G) :
    Path.Homotopic.Quotient F.1 G.1 :=
  c.map ⟨Subtype.val, continuous_induced_dom⟩

theorem valClass_liftClass {F G : X ⟶ Y} (c : Path.Homotopic.Quotient F.1 G.1) :
    valClass (liftClass c) = c := by
  induction c using Quotient.ind with | _ γ =>
  exact Path.Homotopic.Quotient.eq.2 (homotopic_of_forall_eq fun _ => rfl)

theorem class_ext {F G : X ⟶ Y} {c c' : Path.Homotopic.Quotient F G}
    (h : valClass c = valClass c') : c = c' := by
  suffices e : ∀ c : Path.Homotopic.Quotient F G, liftClass (valClass c) = c by
    rw [← e c, h, e]
  intro c
  induction c using Quotient.ind with | _ γ =>
  exact Path.Homotopic.Quotient.eq.2 (homotopic_of_forall_eq fun _ => rfl)

theorem valClass_trans {F G H : X ⟶ Y} (c : Path.Homotopic.Quotient F G)
    (c' : Path.Homotopic.Quotient G H) : valClass (c.trans c') = (valClass c).trans (valClass c') := by
  induction c using Quotient.ind with | _ γ =>
  induction c' using Quotient.ind with | _ δ =>
  refine Path.Homotopic.Quotient.eq.2 (homotopic_of_forall_eq fun t => ?_)
  simp only [Path.map_coe, ContinuousMap.coe_mk, Function.comp_apply, Path.trans_apply]
  split_ifs <;> rfl

theorem valClass_refl (F : X ⟶ Y) : valClass (.refl F) = .refl F.1 :=
  Path.Homotopic.Quotient.eq.2 (homotopic_of_forall_eq fun _ => rfl)

theorem valClass_cast {F G F' G' : X ⟶ Y} (c : Path.Homotopic.Quotient F G) (hF : F' = F)
    (hG : G' = G) : valClass (c.cast hF hG) =
      (valClass c).cast (congrArg Subtype.val hF) (congrArg Subtype.val hG) := by
  subst hF hG
  simp

theorem valClass_homClassComp {F F' : X ⟶ Y} {G G' : Y ⟶ Z} (c : Path.Homotopic.Quotient F F')
    (c' : Path.Homotopic.Quotient G G') :
    valClass (homClassComp Q.continuous_comp c c') = classComp (valClass c) (valClass c') := by
  induction c using Quotient.ind with | _ γ =>
  induction c' using Quotient.ind with | _ δ =>
  exact Path.Homotopic.Quotient.eq.2 (homotopic_of_forall_eq fun _ => rfl)

end FamClass

end FactorizationHomology.Bridge

end
