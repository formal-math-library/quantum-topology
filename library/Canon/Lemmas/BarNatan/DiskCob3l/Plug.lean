/-
Combinations of cobordisms placed into a part of the disc along a homeomorphism.
-/
import Canon.Lemmas.BarNatan.DiskCob3.Plug
import Canon.Lemmas.BarNatan.DiskCob3l.Lift
import Canon.Lemmas.BarNatan.DiskCob3l.Place

/-!
# Plugging combinations of cobordisms

Plugging cobordisms into a part of the disc respects the local relations.

## Main definitions

* `BarNatan.DiskCob3l.plug hS hT`: the additive map that plugs combinations of cobordisms into a
  part of the disc.

## Main results

* `BarNatan.DiskCob3l.plug_map`, `BarNatan.DiskCob3l.plug_comp`: on cobordisms it is the plugging of
  cobordisms, and it respects composition.
-/

open CategoryTheory

noncomputable section

namespace BarNatan.DiskCob3l

open DiskCob3 (Plugs LocalRelation freeOf freeMk)

variable {B B₀ : Set ℂ} {g : ℂ ≃ₜ ℂ} {R : Set ℂ} {S₀ T₀ U₀ : DiskCob3 B₀} {S T U : DiskCob3 B}

/-- The functor that plugs smoothings and cobordisms into the set `R`. -/
def plugFunctor (hS : Plugs g R S₀ S) : DiskCob3 B₀ ⥤ DiskCob3 B where
  obj V₀ := (hS.exists_plugs V₀).choose
  map := DiskCob3.plug (hS.exists_plugs _).choose_spec (hS.exists_plugs _).choose_spec
  map_id _ := DiskCob3.plug_id _
  map_comp := DiskCob3.plug_comp _ _ _

/-- Plugging respects the local relations. -/
theorem lift_plugFunctor_map_eq_zero (hS : Plugs g R S₀ S) {T₀ U₀ : DiskCob3 B₀}
    {x : freeOf T₀ ⟶ freeOf U₀} (hx : LocalRelation B₀ x) :
    (Free.lift ℤ (plugFunctor hS ⋙ proj B)).map x = 0 := by
  let Q := CategoryTheory.Quotient.functor (Preadditive.idealRel (LocalRelation B))
  let φ : (freeOf T₀ ⟶ freeOf U₀) →+
      (freeOf ((plugFunctor hS).obj T₀) ⟶ freeOf ((plugFunctor hS).obj U₀)) :=
    (Free.lift ℤ (plugFunctor hS ⋙ Free.embedding ℤ (DiskCob3 B))).mapAddHom
  have h1 : LocalRelation B (φ x) := by
    refine hx.map (g := g.symm.prodCongr (Homeomorph.refl ℝ)) (fun _ => hS.mem_openCylinder_of_plug)
      (fun _ => hS.plug_notMem_openCylinder) φ fun C hC => ?_
    exact ⟨(hS.exists_plugs _).choose_spec.isCobordism (hS.exists_plugs _).choose_spec hC,
      lift_map_freeMk _ hC⟩
  have h2 : ∀ y : freeOf T₀ ⟶ freeOf U₀,
      Q.map (φ y) = (Free.lift ℤ (plugFunctor hS ⋙ proj B)).map y := fun y => by
    have hy := DiskCob3.mem_closure_freeMk y
    induction hy using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨C, hC, rfl⟩ := hy
      exact (congrArg Q.map (lift_map_freeMk _ hC)).trans
        (lift_map_freeMk (plugFunctor hS ⋙ proj B) hC).symm
    | zero =>
      rw [map_zero, Functor.map_zero, Functor.map_zero]
      rfl
    | add y y' _ _ hy hy' =>
      rw [map_add, Functor.map_add, Functor.map_add, hy, hy']
      rfl
    | neg y _ hy =>
      rw [map_neg, Functor.map_neg, Functor.map_neg, hy]
      rfl
  exact (h2 x).symm.trans (map_eq_zero h1)

/-- Combinations of cobordisms, plugged into the disc by the homeomorphism `g`. -/
def plug (hS : Plugs g R S₀ S) (hT : Plugs g R T₀ T) :
    ((proj B₀).obj S₀ ⟶ (proj B₀).obj T₀) →+ ((proj B).obj S ⟶ (proj B).obj T) :=
  (Preadditive.leftComp _ (eqToHom (congrArg (proj B).obj
    (hS.unique (hS.exists_plugs _).choose_spec)))).comp
    ((Preadditive.rightComp _ (eqToHom (congrArg (proj B).obj
      ((hS.exists_plugs _).choose_spec.unique hT)))).comp
      (lift (plugFunctor hS ⋙ proj B) (lift_plugFunctor_map_eq_zero hS)).mapAddHom)

theorem plug_map (hS : Plugs g R S₀ S) (hT : Plugs g R T₀ T) (f : S₀ ⟶ T₀) :
    plug hS hT ((proj B₀).map f) = (proj B).map (DiskCob3.plug hS hT f) := by
  obtain ⟨C, hC, rfl⟩ := DiskCob3.exists_eq_homMk f
  have key : ∀ {S' T' : DiskCob3 B} (hS' : Plugs g R S₀ S') (hT' : Plugs g R T₀ T') (e : S = S')
      (e' : T' = T), eqToHom (congrArg (proj B).obj e) ≫
        (proj B).map (DiskCob3.plug hS' hT' (DiskCob3.homMk C hC)) ≫
          eqToHom (congrArg (proj B).obj e') =
        (proj B).map (DiskCob3.plug hS hT (DiskCob3.homMk C hC)) := by
    rintro _ _ _ _ rfl rfl
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  refine Eq.trans ?_ (key (hS.exists_plugs S₀).choose_spec (hS.exists_plugs T₀).choose_spec
    (hS.unique (hS.exists_plugs _).choose_spec) ((hS.exists_plugs _).choose_spec.unique hT))
  exact congrArg (fun y => eqToHom _ ≫ y ≫ eqToHom _)
    (lift_map_homMk (plugFunctor hS ⋙ proj B) (lift_plugFunctor_map_eq_zero hS) hC)

@[simp]
theorem plug_id (hS : Plugs g R S₀ S) : plug hS hS (𝟙 _) = 𝟙 _ := by
  rw [← (proj B₀).map_id, plug_map, DiskCob3.plug_id, (proj B).map_id]

theorem plug_comp (hS : Plugs g R S₀ S) (hT : Plugs g R T₀ T) (hU : Plugs g R U₀ U)
    (x : (proj B₀).obj S₀ ⟶ (proj B₀).obj T₀) (y : (proj B₀).obj T₀ ⟶ (proj B₀).obj U₀) :
    plug hS hU (x ≫ y) = plug hS hT x ≫ plug hT hU y := by
  have hx := mem_closure_homMk x
  have hy := mem_closure_homMk y
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨f, rfl⟩ : ∃ f : S₀ ⟶ T₀, x = (proj B₀).map f := by
      obtain ⟨C, hC, rfl⟩ := hx
      exact ⟨DiskCob3.homMk C hC, rfl⟩
    induction hy using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨f', rfl⟩ : ∃ f' : T₀ ⟶ U₀, y = (proj B₀).map f' := by
        obtain ⟨D, hD, rfl⟩ := hy
        exact ⟨DiskCob3.homMk D hD, rfl⟩
      rw [← (proj B₀).map_comp, plug_map, plug_map, plug_map, DiskCob3.plug_comp hS hT hU,
        (proj B).map_comp]
    | zero => simp
    | add y y' _ _ hy hy' => simp [hy, hy']
    | neg y _ hy => simp [hy]
  | zero => simp
  | add x x' _ _ hx hx' => simp [hx, hx']
  | neg x _ hx => simp [hx]

end BarNatan.DiskCob3l
