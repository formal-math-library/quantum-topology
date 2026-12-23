import Canon.ClassicalLanglands.DModule.GermAction
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for the modules over the inverse image of a presheaf of rings

For the identity a sheaf is its own sheaf of germs, and a compatible action of the rings `P(V)` is
recovered by the module over `f⁻¹P` that it defines; conversely every sheaf of modules over
`f⁻¹P` is such an action, and the rings need not act commutatively.
-/

namespace ClassicalLanglands.GermActionTests

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite

variable {X Y : TopCat.{u}} (f : X ⟶ Y) (P : TopCat.Presheaf RingCat.{u} Y)

/-- For the identity map a sheaf of rings is its own inverse image. -/
theorem bijective_of_isSheaf (Q : TopCat.Sheaf RingCat.{u} X) (U : Opens X) :
    Function.Bijective ((toInverseImageRingId Q.presheaf).app (op U)).hom := by
  refine ⟨fun r r' h => TopCat.Presheaf.section_ext Q U r r' fun x hx =>
    congrArg (fun s : germSubring (𝟙 X) Q.presheaf U => s.1 ⟨x, hx⟩) h, fun s => ?_⟩
  choose W V r hxW hU hV he using fun x : U => (show germSubring (𝟙 X) Q.presheaf U from s).2 x.1 x.2
  let sf : ∀ x : U, Q.presheaf.obj (op (W x)) := fun x =>
    Q.presheaf.map (homOfLE (show W x ≤ V x from hV x)).op (r x)
  have hsf : ∀ (x : U) (y : X) (hy : y ∈ W x),
      germHom Q.presheaf y hy (sf x) = (show germSubring (𝟙 X) Q.presheaf U from s).1 ⟨y, hU x hy⟩ :=
    fun x y hy => (TopCat.Presheaf.germ_res_apply Q.presheaf (homOfLE (show W x ≤ V x from hV x)) y
      hy (r x)).trans (he x y hy).symm
  have hcompat : TopCat.Presheaf.IsCompatible Q.presheaf W sf := fun x y =>
    TopCat.Presheaf.section_ext Q _ _ _ fun z hz =>
      (((TopCat.Presheaf.germ_res_apply Q.presheaf _ z hz (sf x)).trans (hsf x z hz.1)).trans
        ((TopCat.Presheaf.germ_res_apply Q.presheaf _ z hz (sf y)).trans (hsf y z hz.2)).symm)
  obtain ⟨r', hr', -⟩ := TopCat.Sheaf.existsUnique_gluing' Q W U (fun x => homOfLE (hU x))
    (fun y hy => Opens.mem_iSup.2 ⟨⟨y, hy⟩, hxW _⟩) sf hcompat
  refine ⟨r', Subtype.ext (funext fun y => ?_)⟩
  exact ((TopCat.Presheaf.germ_res_apply Q.presheaf (homOfLE (hU y)) y.1 (hxW y) r').symm.trans
    (congrArg (germHom Q.presheaf y.1 (hxW y)) (hr' y))).trans (hsf y y.1 (hxW y))

/-- The module over `f⁻¹P` of a compatible action extends that action. -/
theorem module_extends_action (T : RelativeAction f P) {U : Opens X} {V : Opens Y}
    (h : U ≤ (Opens.map f).obj V) (r : P.obj (op V)) (t : T.carrier.obj (op U)) :
    letI := T.germModule (op U)
    (show (inverseImageRing f P).obj.obj (op U) from toGerms h r) • t = T.act h r t :=
  T.smul_toGerms h r t

/-- A sheaf of modules over `f⁻¹P`, as a compatible action of the rings `P(V)`. -/
def actionOfModule (M : SheafOfModules.{u} (inverseImageRing f P)) : RelativeAction f P where
  carrier := M.val.presheaf
  isSheaf := M.isSheaf
  act {U _} h :=
    (Module.toAddMonoidEnd ((inverseImageRing f P).obj.obj (op U)) (M.val.obj (op U))).comp
      (toGerms h)
  act_res {_ _ _} i h r t := M.val.map_smul i.op (toGerms h r) t
  act_map {U _ _} j h r t := congrArg (fun s : (inverseImageRing f P).obj.obj (op U) =>
      s • (show M.val.obj (op U) from t))
    (Subtype.ext (funext fun x => TopCat.Presheaf.germ_res_apply P j _ (h x.2) r))

/-- The action of a sheaf of modules over `f⁻¹P` gives the module back. -/
theorem smul_actionOfModule (M : SheafOfModules.{u} (inverseImageRing f P)) {U : Opens X}
    (s : (inverseImageRing f P).obj.obj (op U)) (t : M.val.obj (op U)) :
    (actionOfModule f P M).smul (show germSubring f P U from s) t = s • t := by
  refine (actionOfModule f P M).ext_nhds fun x hx => ?_
  obtain ⟨W, V, r, hxW, hr⟩ := (show germSubring f P U from s).2 x hx
  refine ⟨W, homOfLE hr.1, hxW, ?_⟩
  refine ((actionOfModule f P M).res_smul _ t r (homOfLE hr.1) hr.2.1 hr).trans ?_
  refine Eq.trans ?_ (M.val.map_smul (homOfLE hr.1).op s t).symm
  exact congrArg (fun s' : (inverseImageRing f P).obj.obj (op W) =>
    s' • (show M.val.obj (op W) from M.val.map (homOfLE hr.1).op t))
    (Subtype.ext (funext fun y => (hr.2.2 y.1 y.2).symm))

/-- The matrices on a point act on themselves, not commutatively. -/
theorem exists_not_commuting :
    ∃ (Z : TopCat.{0}) (Q : TopCat.Presheaf RingCat.{0} Z) (T : RelativeAction (𝟙 Z) Q)
      (U V : Opens Z) (h : U ≤ (Opens.map (𝟙 Z)).obj V) (r r' : Q.obj (op V))
      (t : T.carrier.obj (op U)), T.act h r (T.act h r' t) ≠ T.act h r' (T.act h r t) := by
  let Q : TopCat.Presheaf RingCat.{0} (TopCat.of Unit) :=
    (CategoryTheory.Functor.const _).obj (RingCat.of (Matrix (Fin 2) (Fin 2) ℚ))
  let a : Q.obj (op ⊤) := (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ)
  let b : Q.obj (op ⊤) := (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ)
  have hmem : () ∈ (⊤ : Opens (TopCat.of Unit)) := trivial
  refine ⟨_, Q, actionOfModule _ Q (SheafOfModules.unit _), ⊤, ⊤, fun _ _ => trivial, a, b,
    (show (inverseImageRing (𝟙 _) Q).obj.obj (op ⊤) from 1), fun e => ?_⟩
  have e₁ : germHom Q () hmem a * (germHom Q () hmem b * 1) =
      germHom Q () hmem b * (germHom Q () hmem a * 1) :=
    congrFun (congrArg Subtype.val e) ⟨(), trivial⟩
  rw [mul_one, mul_one] at e₁
  have e₂ := ((map_mul (germHom Q () hmem) a b).trans e₁).trans (map_mul (germHom Q () hmem) b a).symm
  obtain ⟨W, -, i, i', ew⟩ := TopCat.Presheaf.germ_eq Q () hmem hmem (a * b) (b * a) e₂
  let a' : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]
  let b' : Matrix (Fin 2) (Fin 2) ℚ := !![0, 0; 1, 0]
  have h₁ : a' * b' ≠ b' * a' := by decide +kernel
  exact h₁ ew


end

end ClassicalLanglands.GermActionTests
