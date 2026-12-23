import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamStalk
import Mathlib.Topology.Sheaves.Sheafify

/-!
# Regularity on the stalks of a sheafified presheaf of modules

If the commuting sections `a` form a regular sequence on the sections of a presheaf of modules
over arbitrarily small neighbourhoods of a point, they form one on the stalk of its sheafification
there. This applies to presheaves of modules induced from the constants.

## Main results

* `SheafRightQuotient.isStalkRegular_sheafification`.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite

namespace ClassicalLanglands.SixOperations.SheafRightQuotient

open RightQuotient

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) {U : Opens X}
  {d : ℕ} (a : Fin d → R.obj.obj (op U)) {x : X} (hx : x ∈ U)
  (P : PresheafOfModules.{u} R.obj)

/-- Restriction of sections of a presheaf of modules. -/
abbrev sectionRes {V W : Opens X} (h : V ≤ W) : P.obj (op W) →+ P.obj (op V) :=
  (P.presheaf.map (homOfLE h).op).hom

theorem sectionRes_sectionRes {V W W' : Opens X} (h : W ≤ W') (h' : V ≤ W) (p : P.obj (op W')) :
    sectionRes R P h' (sectionRes R P h p) = sectionRes R P (h'.trans h) p :=
  (P.map_comp_apply (homOfLE h).op (homOfLE h').op p).symm

/-- The sheafification. -/
abbrev sheafified : SheafOfModules.{u} R :=
  (PresheafOfModules.sheafification.{u} (𝟙 R.obj)).obj P

/-- The germ at `x` in the sheafification of a section of the presheaf. -/
def sheafifiedGerm (W : Opens X) (hxW : x ∈ W) :
    P.obj (op W) →+ (SheafOfModules.stalkAb R x).obj (sheafified R P) :=
  (SheafOfModules.stalkGerm (sheafified R P) W x hxW).comp
    (((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app P).app
      (op W)).hom.toAddMonoidHom

theorem sheafifiedGerm_res {V W : Opens X} (h : V ≤ W) (hxV : x ∈ V) (p : P.obj (op W)) :
    sheafifiedGerm R P V hxV (sectionRes R P h p) = sheafifiedGerm R P W (h hxV) p := by
  refine (congrArg (SheafOfModules.stalkGerm (sheafified R P) V x hxV)
    (PresheafOfModules.naturality_apply
      ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app P)
        (homOfLE h).op p)).trans ?_
  exact TopCat.Presheaf.germ_res_apply (sheafified R P).val.presheaf (homOfLE h) x hxV _

theorem stalkSMul_sheafifiedGerm (l : Fin d) {W : Opens X} (hW : W ≤ U) (hxW : x ∈ W)
    (p : P.obj (op W)) :
    stalkSMul R a hx (sheafified R P) l (sheafifiedGerm R P W hxW p) =
      sheafifiedGerm R P W hxW (resElts R a hW l • p) :=
  (stalkSMul_germ R a hx (sheafified R P) l hW hxW _).trans
    (congrArg (SheafOfModules.stalkGerm (sheafified R P) W x hxW)
      ((((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app P).app (op W)).hom.map_smul
        _ p).symm)

theorem bijective_stalk_unit :
    Function.Bijective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P.presheaf)) := by
  have := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{u} P.presheaf
  exact ConcreteCategory.bijective_of_isIso _

theorem stalk_unit_germ {W : Opens X} (hxW : x ∈ W) (p : P.obj (op W)) :
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P.presheaf)
      (TopCat.Presheaf.germ P.presheaf W x hxW p) = sheafifiedGerm R P W hxW p :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply (F := P.presheaf) W x hxW
    (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P.presheaf) p

include hx in
/-- Every germ comes from a section of the presheaf over a small neighbourhood. -/
theorem exists_sheafifiedGerm_eq (t : (SheafOfModules.stalkAb R x).obj (sheafified R P)) :
    ∃ (W : Opens X) (_ : W ≤ U) (hxW : x ∈ W) (p : P.obj (op W)),
      sheafifiedGerm R P W hxW p = t := by
  obtain ⟨t, rfl⟩ := (bijective_stalk_unit R P).2 t
  obtain ⟨W, hxW, p, rfl⟩ := TopCat.Presheaf.exists_germ_eq P.presheaf t
  exact ⟨W ⊓ U, inf_le_right, ⟨hxW, hx⟩, sectionRes R P inf_le_left p,
    (sheafifiedGerm_res R P inf_le_left ⟨hxW, hx⟩ p).trans (stalk_unit_germ R P hxW p).symm⟩

/-- Sections with the same germ agree nearby. -/
theorem exists_res_eq {V W : Opens X} (hxV : x ∈ V) (hxW : x ∈ W) (p : P.obj (op V))
    (q : P.obj (op W)) (h : sheafifiedGerm R P V hxV p = sheafifiedGerm R P W hxW q) :
    ∃ (V' : Opens X) (_ : x ∈ V') (h₁ : V' ≤ V) (h₂ : V' ≤ W),
      sectionRes R P h₁ p = sectionRes R P h₂ q := by
  rw [← stalk_unit_germ, ← stalk_unit_germ] at h
  obtain ⟨V', hx', i, j, hij⟩ :=
    TopCat.Presheaf.germ_eq P.presheaf x hxV hxW p q ((bijective_stalk_unit R P).1 h)
  exact ⟨V', hx', i.le, j.le, hij⟩

theorem sectionRes_mem_imageSpan {V W : Opens X} (hW : W ≤ U) (h : V ≤ W) {j : ℕ}
    {p : P.obj (op W)} (hp : p ∈ imageSpan (resElts R a hW) (P.obj (op W)) j) :
    sectionRes R P h p ∈ imageSpan (resElts R a (h.trans hW)) (P.obj (op V)) j := by
  refine (iSup_le fun l => ?_ : _ ≤ (imageSpan (resElts R a (h.trans hW)) (P.obj (op V)) j).comap
    (sectionRes R P h)) hp
  rintro _ ⟨q, rfl⟩
  refine AddSubgroup.mem_iSup_of_mem l ⟨sectionRes R P h q, ?_⟩
  refine Eq.trans ?_ (P.map_smul (homOfLE h).op _ q).symm
  exact congrArg (· • sectionRes R P h q) (resRing_resRing R hW h (a l)).symm

theorem sheafifiedGerm_mem_range {W : Opens X} (hW : W ≤ U) (hxW : x ∈ W) {j : ℕ}
    {p : P.obj (op W)} (hp : p ∈ imageSpan (resElts R a hW) (P.obj (op W)) j) :
    sheafifiedGerm R P W hxW p ∈
      ⨆ l : {l : Fin d // l.1 < j}, (stalkSMul R a hx (sheafified R P) l).range := by
  refine (iSup_le fun l => ?_ : _ ≤ (⨆ l : {l : Fin d // l.1 < j},
    (stalkSMul R a hx (sheafified R P) l).range).comap (sheafifiedGerm R P W hxW)) hp
  rintro _ ⟨q, rfl⟩
  exact AddSubgroup.mem_iSup_of_mem l
    ⟨sheafifiedGerm R P W hxW q, stalkSMul_sheafifiedGerm R a hx P l hW hxW q⟩

theorem exists_imageSpan_of_mem_range {j : ℕ}
    {t : (SheafOfModules.stalkAb R x).obj (sheafified R P)}
    (ht : t ∈ ⨆ l : {l : Fin d // l.1 < j}, (stalkSMul R a hx (sheafified R P) l).range) :
    ∃ (W : Opens X) (hW : W ≤ U) (hxW : x ∈ W) (p : P.obj (op W)),
      p ∈ imageSpan (resElts R a hW) (P.obj (op W)) j ∧ sheafifiedGerm R P W hxW p = t := by
  induction ht using AddSubgroup.iSup_induction' with
  | hp l t ht =>
    obtain ⟨t', rfl⟩ := ht
    obtain ⟨W, hW, hxW, p, rfl⟩ := exists_sheafifiedGerm_eq R hx P t'
    exact ⟨W, hW, hxW, resElts R a hW l • p, AddSubgroup.mem_iSup_of_mem l ⟨p, rfl⟩,
      (stalkSMul_sheafifiedGerm R a hx P l hW hxW p).symm⟩
  | h1 => exact ⟨U, le_rfl, hx, 0, zero_mem _, map_zero _⟩
  | hadd t t' _ _ ht ht' =>
    obtain ⟨W, hW, hxW, p, hp, rfl⟩ := ht
    obtain ⟨W', hW', hxW', p', hp', rfl⟩ := ht'
    have h : W ⊓ W' ≤ W := inf_le_left
    have h' : W ⊓ W' ≤ W' := inf_le_right
    refine ⟨W ⊓ W', h.trans hW, ⟨hxW, hxW'⟩, sectionRes R P h p + sectionRes R P h' p',
      add_mem (sectionRes_mem_imageSpan R a P hW h hp)
        (sectionRes_mem_imageSpan R a P hW' h' hp'), ?_⟩
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) (sheafifiedGerm_res R P h ⟨hxW, hxW'⟩ p)
      (sheafifiedGerm_res R P h' ⟨hxW, hxW'⟩ p'))

/-- Regularity on small neighbourhoods gives regularity on the stalk of the sheafification. -/
theorem isStalkRegular_sheafification
    (hP : ∀ W : Opens X, x ∈ W → ∃ (V : Opens X) (_ : V ≤ W) (hV : V ≤ U),
      x ∈ V ∧ IsLeftRegular (resElts R a hV) (P.obj (op V))) :
    IsStalkRegular R a hx (sheafified R P) := by
  intro i t ht
  obtain ⟨W, hW, hxW, p, rfl⟩ := exists_sheafifiedGerm_eq R hx P t
  rw [stalkSMul_sheafifiedGerm R a hx P i hW hxW] at ht
  obtain ⟨W', hW', hxW', q, hq, hqp⟩ := exists_imageSpan_of_mem_range R a hx P ht
  obtain ⟨W'', hxW'', h₁, h₂, he⟩ := exists_res_eq R P hxW' hxW q _ hqp
  obtain ⟨V, hVW, hV, hxV, hreg⟩ := hP W'' hxW''
  have hq' := sectionRes_mem_imageSpan R a P hW' (hVW.trans h₁) hq
  have key : sectionRes R P (hVW.trans h₁) q =
      resElts R a hV i • sectionRes R P (hVW.trans h₂) p := by
    rw [← sectionRes_sectionRes R P h₁ hVW, he, sectionRes_sectionRes]
    refine (P.map_smul (homOfLE (hVW.trans h₂)).op _ p).trans ?_
    exact congrArg (· • sectionRes R P (hVW.trans h₂) p) (resRing_resRing R hW _ (a i))
  rw [key] at hq'
  rw [← sheafifiedGerm_res R P (hVW.trans h₂) hxV]
  exact sheafifiedGerm_mem_range R a hx P hV hxV (hreg i _ hq')

end ClassicalLanglands.SixOperations.SheafRightQuotient

end
