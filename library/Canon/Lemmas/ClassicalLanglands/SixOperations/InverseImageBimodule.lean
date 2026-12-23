import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedExchangeStalk
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageModulesExact
import Canon.Lemmas.ClassicalLanglands.SixOperations.StalkInverseImage

/-!
# The inverse image of a bimodule

For a continuous map `g : X ⟶ Z` and a sheaf `T` of `(S, R)`-bimodules on `Z`, the inverse image
`g⁻¹T` is a bimodule over `g⁻¹S` and `g⁻¹R`: its sections are the locally given families of germs
of `T`, and sections of `g⁻¹R` act on them from the right point by point. The units form a map of
bimodules over `g` that is bijective on stalks.

## Main results

* `ClassicalLanglands.RelativeBimodule.inverseImage`
* `ClassicalLanglands.RelativeBimodule.inverseImageUnit`, with
  `ClassicalLanglands.RelativeBimodule.bijective_stalkMap_inverseImageUnit`.
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace ClassicalLanglands

open DerivedTensor (ringStalk ringGerm stalkObj moduleGerm exists_ringGerm_eq exists_germ_pair)

/-- A right action on a module restricts to subrings and to a submodule that it preserves. -/
def restrictAct {P P' Q : Type*} [Ring P] [Ring P'] [AddCommGroup Q] [Module P Q] {A : Subring P}
    {N : Submodule A Q} {B : Subring P'} (act : P'ᵐᵒᵖ →+* Module.End P Q)
    (h : ∀ (r : B) (s : N), act (MulOpposite.op r.1) s.1 ∈ N) : Bᵐᵒᵖ →+* Module.End A N where
  toFun r :=
    { toFun := fun s => ⟨_, h r.unop s⟩
      map_add' := fun _ _ => Subtype.ext (map_add (act _) _ _)
      map_smul' := fun a _ => Subtype.ext (map_smul (act _) a.1 _) }
  map_one' := LinearMap.ext fun s => Subtype.ext (congrArg (fun f => f s.1) (map_one act))
  map_mul' r r' := LinearMap.ext fun s => Subtype.ext
    (congrArg (fun f => f s.1) (map_mul act (MulOpposite.op r.unop.1) (MulOpposite.op r'.unop.1)))
  map_zero' := LinearMap.ext fun s => Subtype.ext (congrArg (fun f => f s.1) (map_zero act))
  map_add' r r' := LinearMap.ext fun s => Subtype.ext
    (congrArg (fun f => f s.1) (map_add act (MulOpposite.op r.unop.1) (MulOpposite.op r'.unop.1)))

/-- Right actions on the members of a family of modules, together. -/
def familyAct {ι κ : Type*} (e : ι → κ) {S M : ι → Type*} {R : κ → Type*} [∀ i, Ring (S i)]
    [∀ j, Ring (R j)] [∀ i, AddCommGroup (M i)] [∀ i, Module (S i) (M i)]
    (act : ∀ i, (R (e i))ᵐᵒᵖ →+* Module.End (S i) (M i)) :
    (∀ j, R j)ᵐᵒᵖ →+* Module.End (∀ i, S i) (∀ i, M i) where
  toFun r :=
    { toFun := fun s i => act i (MulOpposite.op (r.unop (e i))) (s i)
      map_add' := fun _ _ => funext fun i => map_add (act i _) _ _
      map_smul' := fun _ _ => funext fun i => map_smul (act i _) _ _ }
  map_one' := LinearMap.ext fun s => funext fun i => congrArg (fun f => f (s i)) (map_one (act i))
  map_mul' _ _ := LinearMap.ext fun s => funext fun i =>
    congrArg (fun f => f (s i)) (map_mul (act i) _ _)
  map_zero' := LinearMap.ext fun s => funext fun i => congrArg (fun f => f (s i)) (map_zero (act i))
  map_add' _ _ := LinearMap.ext fun s => funext fun i =>
    congrArg (fun f => f (s i)) (map_add (act i) _ _)

variable {X Z : TopCat.{u}} (g : X ⟶ Z) {S R : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}}
  (T : RelativeBimodule (𝟙 Z) S.obj R.obj)

namespace RelativeBimodule

/-- The stalk of `R` at a point acting from the right on the stalk of `T` there. -/
def pointAct (y : Z) (a : ringStalk R.obj y) : stalkObj T.carrier y →+ stalkObj T.carrier y :=
  DistribSMul.toAddMonoidHom (T.RightStalk (x := y))
    (MulOpposite.op (show ringStalk R.obj ((𝟙 Z : Z ⟶ Z) y) from a))

lemma pointAct_germ {y : Z} {V U : Opens Z} (h : U ≤ V) (hy : y ∈ U) (r : R.obj.obj (op V))
    (t : T.carrier.obj (op U)) :
    pointAct T y (ringGerm R.obj y V (h hy) r) (moduleGerm T.carrier U y hy t) =
      moduleGerm T.carrier U y hy (T.act (U := U) (V := V) h (MulOpposite.op r) t) :=
  T.op_ringGerm_smul (h hy) r (U := U) h hy t

lemma pointAct_smul {y : Z} (a : ringStalk R.obj y) (b : ringStalk S.obj y)
    (t : stalkObj T.carrier y) : pointAct T y a (b • t) = b • pointAct T y a t := by
  obtain ⟨V, hV, r, rfl⟩ := exists_ringGerm_eq a
  obtain ⟨U, hU, s, t, rfl, rfl⟩ := exists_germ_pair b t
  have hW : y ∈ U ⊓ V := ⟨hU, hV⟩
  rw [← DerivedTensor.ringGerm_res (inf_le_left : U ⊓ V ≤ U) hW s,
    ← DerivedTensor.moduleGerm_res (M := T.carrier) (inf_le_left : U ⊓ V ≤ U) hW t]
  refine (congrArg (pointAct T y _)
    (DerivedTensor.moduleGerm_smul (M := T.carrier) hW _ _).symm).trans
    ((pointAct_germ T inf_le_right hW r _).trans ?_)
  refine (congrArg (moduleGerm T.carrier (U ⊓ V) y hW)
    ((T.act (U := U ⊓ V) (V := V) inf_le_right (MulOpposite.op r)).map_smul _ _)).trans ?_
  refine (DerivedTensor.moduleGerm_smul (M := T.carrier) hW _ _).trans ?_
  exact congrArg (fun q : stalkObj T.carrier y => ringGerm S.obj y (U ⊓ V) hW _ • q)
    (pointAct_germ T inf_le_right hW r _).symm

/-- The stalk of `R` at a point acting from the right, linearly over the stalk of `S`. -/
def pointEnd (y : Z) :
    (ringStalk R.obj y)ᵐᵒᵖ →+* Module.End (ringStalk S.obj y) (stalkObj T.carrier y) where
  toFun a := { pointAct T y a.unop with map_smul' := fun b t => pointAct_smul T a.unop b t }
  map_one' := LinearMap.ext
    (one_smul (ringStalk R.obj ((𝟙 Z : Z ⟶ Z) y))ᵐᵒᵖ (α := T.RightStalk (x := y)))
  map_mul' := fun (a b : (ringStalk R.obj ((𝟙 Z : Z ⟶ Z) y))ᵐᵒᵖ) =>
    LinearMap.ext (mul_smul (β := T.RightStalk (x := y)) a b)
  map_zero' := LinearMap.ext
    (zero_smul (ringStalk R.obj ((𝟙 Z : Z ⟶ Z) y))ᵐᵒᵖ (A := T.RightStalk (x := y)))
  map_add' := fun (a b : (ringStalk R.obj ((𝟙 Z : Z ⟶ Z) y))ᵐᵒᵖ) =>
    LinearMap.ext (add_smul (M := T.RightStalk (x := y)) a b)

variable (hT : TopCat.Presheaf.IsSheaf T.carrier.presheaf)

/-- The bimodule as a sheaf of modules. -/
abbrev leftSheaf : SheafOfModules.{u} S := ⟨T.carrier, hT⟩

variable {g T hT} in
/-- A right translate of a locally given family of germs is locally given. -/
lemma pointAct_mem {U U' : Opens X} (h : U ≤ U') (r : germSubring g R.obj U')
    (s : germSubmodule g (T.leftSheaf hT) U) :
    (fun x => pointAct T (g x.1) (r.1 ⟨x.1, h x.2⟩) (s.1 x) :
      ModuleGerms g (T.leftSheaf hT) U) ∈ germSubmodule g (T.leftSheaf hT) U := fun x hx => by
  obtain ⟨W, V, a, hxW, ha⟩ := r.2 x (h hx)
  obtain ⟨W', V', m, hxW', hm⟩ := s.2 x hx
  have hle : W ⊓ W' ≤ (Opens.map g).obj (V ⊓ V') := le_inf
    (inf_le_left.trans ha.2.1) (inf_le_right.trans hm.2.1)
  refine ⟨W ⊓ W', V ⊓ V', T.act (U := V ⊓ V') (V := V) inf_le_left (MulOpposite.op a)
      (moduleSectionRestrict (T.leftSheaf hT) inf_le_right m),
    ⟨hxW, hxW'⟩, inf_le_right.trans hm.1, hle, fun y hy => ?_⟩
  refine Eq.trans ?_ (pointAct_germ T (inf_le_left : V ⊓ V' ≤ V) (hle hy) a _)
  exact congrArg₂ (fun (p : ringStalk R.obj (g y)) (q : stalkObj T.carrier (g y)) =>
    pointAct T (g y) p q) (ha.2.2 y hy.1) ((hm.mono inf_le_right inf_le_right hle).2.2 y hy)

/-- The right action of a section of `g⁻¹R` on the families of germs. -/
def inverseImageAct {U U' : Opens X} (h : U ≤ U') :
    (germSubring g R.obj U')ᵐᵒᵖ →+*
      Module.End (germSubring g S.obj U) (germSubmodule g (T.leftSheaf hT) U) :=
  restrictAct (familyAct (fun x : U => (⟨x.1, h x.2⟩ : U')) fun x => pointEnd T (g x.1))
    (pointAct_mem h)

/-- The inverse image `g⁻¹T`, a bimodule over `g⁻¹S` and `g⁻¹R`. -/
def inverseImage : RelativeBimodule (𝟙 X) (inverseImageRing g S.obj).obj
    (inverseImageRing g R.obj).obj where
  carrier := (inverseImageModule g (T.leftSheaf hT)).val
  act {_ _} h := inverseImageAct g T hT h
  act_map_left _ _ _ _ := rfl
  act_map_right _ _ _ _ := rfl

/-- The unit of the inverse image, as a map of bimodules over `g`. -/
def inverseImageUnit :
    SquareHom (inverseImageRingHom g R).hom (inverseImageRingHom g S).hom
      (show g ≫ 𝟙 Z = 𝟙 X ≫ g from (Category.comp_id g).trans (Category.id_comp g).symm) T
      (T.inverseImage g hT) where
  app _ := moduleToGerms g (T.leftSheaf hT) le_rfl
  app_res i t := Subtype.ext (funext fun x => DerivedTensor.moduleGerm_res (M := T.carrier)
    i.le x.2 t)
  app_smul s t := Subtype.ext (funext fun x => DerivedTensor.moduleGerm_smul (M := T.carrier)
    x.2 s t)
  app_act V r t := Subtype.ext (funext fun x => (pointAct_germ T V.2 x.2 r t).symm)

/-- The unit is bijective on stalks. -/
theorem bijective_stalkMap_inverseImageUnit (x : X) :
    Function.Bijective ((T.inverseImageUnit g hT).stalkMap x) := by
  have e : ∀ t : stalkObj T.carrier (g x),
      (T.inverseImageUnit g hT).stalkMap x t = inverseImageStalkMap g (T.leftSheaf hT) x t :=
    fun t => by
      obtain ⟨U, hU, m, rfl⟩ := DerivedTensor.exists_moduleGerm_eq t
      exact ((T.inverseImageUnit g hT).stalkMap_germ hU m).trans
        (inverseImageStalkMap_germ g (T.leftSheaf hT) x hU m).symm
  exact (congrArg Function.Bijective (funext e)).mpr
    (bijective_inverseImageStalkMap g (T.leftSheaf hT) x)

omit T hT in
/-- On stalks the unit of the inverse image of rings is the identification of the stalks. -/
theorem scalarStalk_inverseImageRingHom (x : X) (a : ringStalk R.obj (g x)) :
    scalarStalk (inverseImageRingHom g R).hom x a = (inverseImageStalkEquiv g R.obj x).symm a := by
  obtain ⟨V, hV, r, rfl⟩ := exists_ringGerm_eq a
  exact (scalarStalk_germ (inverseImageRingHom g R).hom hV r).trans
    (inverseImageStalkEquiv_symm_germ g R.obj x le_rfl hV r).symm

omit T hT in
/-- The unit of the inverse image of rings is bijective on stalks. -/
theorem bijective_scalarStalk_inverseImageRingHom (x : X) :
    Function.Bijective (scalarStalk (inverseImageRingHom g R).hom x) :=
  (congrArg Function.Bijective (funext (scalarStalk_inverseImageRingHom g x))).mpr
    (inverseImageStalkEquiv g R.obj x).symm.bijective

end RelativeBimodule

end ClassicalLanglands
