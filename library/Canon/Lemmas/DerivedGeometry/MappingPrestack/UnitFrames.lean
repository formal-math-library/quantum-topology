import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.GeneralLinear.FrameFunctors
import Canon.Lemmas.DerivedGeometry.DG.UnitSection
import Canon.Lemmas.DerivedGeometry.MappingPrestack.PointValues
import Canon.Lemmas.InfinityCat.CoherentSubcategory
import Canon.Lemmas.InfinityCat.FullSubcomplex

/-!
# Unit modules among all modules

The free modules of rank one over semifree algebras are the unit modules, and their coherent
nerve is the full part of the modules on them: a simplex of modules whose vertices are unit
modules is a simplex of free modules of rank one.  So questions on maps into the unit family can
be asked in a coherent nerve.

## Main definitions and results

* `DerivedGeometry.unitObjectsSection k`: the unit modules, as a family of single modules.
* `DerivedGeometry.unitFrames k`: free modules of rank one among all modules.
* `DerivedGeometry.exists_unitFrames_app_eq`: it is full.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory SimplicialCategory InfinityCat

noncomputable section

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- The algebras as modules over themselves, among the single modules. -/
def unitObjectsSection : DGAlgebra k ⟶ singleModules k :=
  SSet.Subcomplex.lift (unitSection k) (range_le_fibre _ _ _ (unitSection_toNFin k))

/-- Free modules of rank one keep the position. -/
theorem mapOfEnriched_inclusion_toNFin :
    CoherentNerve.mapOfEnriched (Frame.inclusion k PUnit.{u + 1}) ≫ moduleFamilyToNFin k =
      SSet.const (NFin.pt.{u + 1} 1) := by
  ext d T
  let T' : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
    (frameModules k PUnit.{u + 1}).Obj := T
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun a b f => heq_of_eq ?_
  change (moduleTuplesToFinPtd k).map ((CoherentNerve.underlying
    (T'.comp SSet (Frame.inclusion k PUnit.{u + 1}))).map _) = _
  rw [CoherentNerve.underlying_map]
  exact ((T'.map _ _).app (op ⦋0⦌) _).2.2 _ _

/-- The coherent nerve of free modules of rank one, among the single modules. -/
def unitFrames : SimplicialNerve (frameModules k PUnit.{u + 1}).Obj ⟶ singleModules k :=
  SSet.Subcomplex.lift (CoherentNerve.mapOfEnriched (Frame.inclusion k PUnit.{u + 1}))
    (range_le_fibre _ _ _ (mapOfEnriched_inclusion_toNFin k))

/-- The free module on one generator of degree zero is the unit module. -/
private theorem freeFunctor_eq_unitFunctor :
    freeFunctor (k := k) (fun _ : PUnit.{u + 1} => (0 : ℤ)) = unitFunctor k :=
  EnrichedFunctor.ext _ (fun _ => rfl) fun _ _ => (Category.comp_id _).trans
    (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
      Subtype.ext (tupleSimplex_ext rfl rfl)))

/-- The unit modules are the free modules of rank one on one generator of degree zero. -/
theorem functor_comp_unitFrames :
    CoherentNerve.mapOfEnriched (Frame.functor k PUnit.{u + 1}) ≫ unitFrames k =
      unitObjectsSection k :=
  NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun T => Subtype.ext
    ((congrArg (fun f => f.app d T) Frame.functor_comp_inclusion).trans
      (congrArg (EnrichedFunctor.comp SSet T) (freeFunctor_eq_unitFunctor k))))

/-- Free modules of rank one embed among the single modules. -/
theorem mono_unitFrames : Mono (unitFrames k) := by
  rw [NatTrans.mono_iff_mono_app]
  refine fun d => (CategoryTheory.mono_iff_injective _).2 fun T T' h => ?_
  exact CoherentNerve.comp_injective (G := Frame.inclusion k PUnit.{u + 1})
    (fun R S e => congrArg SemifreeTuple.alg e) (fun _ _ _ _ _ e => Subtype.ext (congrArg (·.1) e))
    (congrArg Subtype.val h)

variable {k}

/-- A simplex of maps of tuples loses no position. -/
def KeepsPositions {X Y : (moduleTuples k).Obj} {d : SimplexCategoryᵒᵖ} (F : (sHom X Y).obj d) :
    Prop :=
  ∀ n θ i, ((F.1.app n θ).indexHom i).isSome

theorem keepsPositions_sCast {X Y X' Y' : (moduleTuples k).Obj} (hX : X' = X) (hY : Y' = Y)
    {d : SimplexCategoryᵒᵖ} {F : (sHom X' Y').obj d} (hF : KeepsPositions F) :
    KeepsPositions (CoherentNerve.sCast hX hY F) := by
  subst hX hY
  exact hF

/-- Maps of positions equal to identities lose no position. -/
theorem isSome_map_of_eq {J : Type u} [Category.{u} J] {F G : J ⥤ FinPtd.{u + 1}} (h : F = G)
    (hG : ∀ {a b : J} (f : a ⟶ b) i, ((G.map f) i).isSome) {a b : J} (f : a ⟶ b) (i) :
    ((F.map f) i).isSome := by
  subst h
  exact hG f i

/-- A simplex of single modules keeps the positions on all its chains of paths. -/
theorem keepsPositions_of_mem_moduleObjects {d : SimplexCategoryᵒᵖ}
    (x : (singleModules k : SSet.{u + 1}).obj d)
    (a b : ULift.{u} (Fin (d.unop.len + 1))) {e : SimplexCategoryᵒᵖ}
    (s : (CoherentNerve.Chains a b).obj e) :
    KeepsPositions (((show EnrichedFunctor SSet.{u}
      (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1)))) (moduleTuples k).Obj from x.1).map
        ⟨a⟩ ⟨b⟩).app e s) := by
  let S : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
    (moduleTuples k).Obj := x.1
  intro n θ i
  let θ₀ : e ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ e.unop 0).op
  let p : (⟨a⟩ : SimplicialThickening _) ⟶ ⟨b⟩ := s.obj 0
  let F := (S.map ⟨a⟩ ⟨b⟩).app e s
  have hle : a ≤ b := SimplicialThickening.Path.le p
  let h : CoherentNerve.edgePath a b hle ⟶ p := ⟨⟨⟨by
    rintro t (rfl | rfl)
    · exact p.left
    · exact p.right⟩⟩⟩
  have h₀ : (F.1.app n θ).indexHom = (F.1.app (op ⦋0⦌) θ₀).indexHom := by
    have h₁ := indexHom_restrict k F.1 (𝟙 e) θ
    have h₂ := indexHom_restrict k F.1 (𝟙 e) θ₀
    rw [Category.id_comp] at h₁ h₂
    exact h₁.trans h₂.symm
  have hres : (sHom (S.obj ⟨a⟩) (S.obj ⟨b⟩)).map θ₀ F =
      (S.map ⟨a⟩ ⟨b⟩).app _ (homEquiv' _ _ p) :=
    (NatTrans.naturality_apply (S.map ⟨a⟩ ⟨b⟩) θ₀ s).symm.trans
      (congrArg _ (ComposableArrows.ext₀ rfl))
  have hp : (F.1.app (op ⦋0⦌) θ₀).indexHom =
      (moduleTuplesToFinPtd k).map ((CoherentNerve.underlying S).map p) := by
    have hu : (sHom (S.obj ⟨a⟩) (S.obj ⟨b⟩)).map θ₀ F =
        homEquiv' _ _ ((CoherentNerve.underlying S).map p) := by
      exact hres.trans ((congrArg (homEquiv' _ _) (CoherentNerve.underlying_map S p)).trans
        (Equiv.apply_symm_apply _ _)).symm
    exact ((congrArg (fun φ => (F.1.app (op ⦋0⦌) φ).indexHom) (Category.comp_id θ₀).symm).trans
      (congrArg (fun z : (sHom (S.obj ⟨a⟩) (S.obj ⟨b⟩)) _⦋0⦌ =>
        (z.1.app (op ⦋0⦌) (𝟙 _)).indexHom) hu)).trans rfl
  have he := CoherentNerve.map_underlying_eq_of_hom (isConstantOnEdges_moduleTuplesToFinPtd k) S h
  rw [h₀, hp]
  refine (congrArg (fun z => (z i).isSome = true) he).mp ?_
  obtain ⟨θ', hθ'⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 x.2
  exact isSome_map_of_eq (CategoryTheory.Functor.hext (F := CoherentNerve.orderFunctor
      (isConstantOnEdges_moduleTuplesToFinPtd k) S)
    (G := (Functor.const _).obj (FinPtd.of.{u + 1} 1))
    (fun c => Functor.congr_obj hθ'.symm c.down)
    (fun (c c' : ULift.{u} (Fin (d.unop.len + 1))) (f : c ⟶ c') =>
      Functor.hcongr_hom hθ'.symm (homOfLE (show c.down ≤ c'.down from f.le))))
    (fun _ _ => rfl) (homOfLE hle) i

/-- **Free modules of rank one are full among the single modules.** -/
theorem exists_unitFrames_app_eq {d : SimplexCategoryᵒᵖ}
    (x : (singleModules k : SSet.{u + 1}).obj d)
    (hx : ∀ i, ∃ R, tupleOf ((moduleFamily k).map (SimplexCategory.const ⦋0⦌ d.unop i).op x.1) =
      unitTuple R) :
    ∃ T, (unitFrames k).app d T = x := by
  let S : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
    (moduleTuples k).Obj := x.1
  choose R hR using fun a : ULift.{u} (Fin (d.unop.len + 1)) => hx a.down
  let obj : ULift.{u} (Fin (d.unop.len + 1)) → (frameModules k PUnit.{u + 1}).Obj := R
  have hobj : ∀ a, S.obj ⟨a⟩ = (Frame.inclusion k PUnit.{u + 1}).obj (obj a) := hR
  obtain ⟨T, hT⟩ := CoherentNerve.exists_comp_eq (G := Frame.inclusion k PUnit.{u + 1})
    (fun _ _ _ _ _ e => Subtype.ext (congrArg (·.1) e)) S obj hobj fun a b e s => by
      let F : (sHom ((Frame.inclusion k PUnit.{u + 1}).obj (obj a))
          ((Frame.inclusion k PUnit.{u + 1}).obj (obj b))).obj e :=
        CoherentNerve.sCast (hobj a) (hobj b) ((S.map ⟨a⟩ ⟨b⟩).app e s)
      have hk : KeepsPositions F :=
        keepsPositions_sCast (hobj a) (hobj b) (keepsPositions_of_mem_moduleObjects x a b s)
      refine ⟨⟨F.1, F.2, fun n θ => funext fun i => ?_⟩, rfl⟩
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (hk n θ i)
      exact hj.trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))
  exact ⟨T, Subtype.ext hT⟩

end DerivedGeometry

end
