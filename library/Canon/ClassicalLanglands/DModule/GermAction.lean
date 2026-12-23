import Canon.ClassicalLanglands.DModule.GermRing
import Canon.ClassicalLanglands.DModule.RelativeTensor
import Mathlib.Algebra.Category.ModuleCat.Presheaf
import Mathlib.CategoryTheory.Sites.LocallyInjective
import Mathlib.CategoryTheory.Sites.LocallySurjective

/-!
# Modules over the inverse image of a presheaf of rings

The comparison of a presheaf of rings with its sheaf of germs along the identity is locally
bijective, and a sheaf of abelian groups with compatible actions of the rings `P(V)` is a presheaf
of modules over `f⁻¹P`.
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite Limits

universe u

namespace ClassicalLanglands

variable {X Y : TopCat.{u}} (f : X ⟶ Y) (P : TopCat.Presheaf RingCat.{u} Y)

section Sheafification

variable (Q : TopCat.Presheaf RingCat.{u} X)

/-- The map of a presheaf of rings into its sheaf of germs. -/
def toInverseImageRingId : Q ⟶ (inverseImageRing (𝟙 X) Q).obj where
  app U := RingCat.ofHom (toGerms (f := 𝟙 X) (P := Q) (U := U.unop) le_rfl)
  naturality _ _ i := RingCat.hom_ext (RingHom.ext fun r => Subtype.ext (funext fun x =>
    TopCat.Presheaf.germ_res_apply' Q i x.1 x.2 r))

instance : Presheaf.IsLocallyInjective (Opens.grothendieckTopology X)
    (toInverseImageRingId Q) where
  equalizerSieve_mem {U} r r' h x hx := by
    obtain ⟨W, hxW, i, i', he⟩ :=
      TopCat.Presheaf.germ_eq Q x hx hx r r' (congrFun (congrArg Subtype.val h) ⟨x, hx⟩)
    obtain rfl : i = i' := Subsingleton.elim _ _
    exact ⟨W, i, he, hxW⟩

instance : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X)
    (toInverseImageRingId Q) where
  imageSieve_mem {U} s x hx := by
    obtain ⟨W, V, r, hxW, hU, hV, he⟩ := s.2 x hx
    exact ⟨W, homOfLE hU, ⟨Q.map (homOfLE (show W ≤ V from hV)).op r, Subtype.ext (funext fun y =>
      (TopCat.Presheaf.germ_res_apply Q (homOfLE (show W ≤ V from hV)) y.1 y.2 r).trans
        (he y.1 y.2).symm)⟩, hxW⟩

end Sheafification

/-- A sheaf of abelian groups on `X` on whose sections over `U` the rings `P(V)`, `U ⊆ f⁻¹V`, act
compatibly with restriction: equivalently a sheaf of modules over the inverse image `f⁻¹P`. Every
sheaf of modules over `f⁻¹P` comes from exactly one such action
(`ClassicalLanglands.RelativeAction.bijective_toSheafOfModules`), and the linear maps are the maps
commuting with the actions (`ClassicalLanglands.RelativeAction.homEquiv`).
See more: standard notion (sheaf of modules over the inverse image of a presheaf of rings) -/
structure RelativeAction where
  /-- The sheaf. -/
  carrier : TopCat.Presheaf AddCommGrpCat.{u} X
  /-- It is a sheaf. -/
  isSheaf : carrier.IsSheaf
  /-- The action. -/
  act {U : Opens X} {V : Opens Y} (h : U ≤ (Opens.map f).obj V) :
    P.obj (op V) →+* AddMonoid.End (carrier.obj (op U))
  /-- The action commutes with restriction on `X`. -/
  act_res {U U' : Opens X} {V : Opens Y} (i : U' ⟶ U) (h : U ≤ (Opens.map f).obj V)
    (r : P.obj (op V)) (t : carrier.obj (op U)) :
    carrier.map i.op (act h r t) = act (i.le.trans h) r (carrier.map i.op t)
  /-- A section and its restriction act alike. -/
  act_map {U : Opens X} {V V' : Opens Y} (j : V' ⟶ V) (h : U ≤ (Opens.map f).obj V')
    (r : P.obj (op V)) (t : carrier.obj (op U)) :
    act h (P.map j.op r) t = act (h.trans ((Opens.map f).map j).le) r t

namespace RelativeAction

variable {f P} (T : RelativeAction f P)

lemma ext_nhds {U : Opens X} {s t : T.carrier.obj (op U)}
    (h : ∀ x ∈ U, ∃ (W : Opens X) (i : W ⟶ U), x ∈ W ∧ T.carrier.map i.op s = T.carrier.map i.op t) :
    s = t := by
  choose W i hx he using h
  exact TopCat.Sheaf.eq_of_locally_eq' ⟨T.carrier, T.isSheaf⟩ (fun x : U => W x x.2) U
    (fun x => i x x.2) (fun x hxU => Opens.mem_iSup.2 ⟨⟨x, hxU⟩, hx x hxU⟩) s t fun x => he x x.2

lemma res_res {U U' U'' : Opens X} (i : U' ⟶ U) (j : U'' ⟶ U') (t : T.carrier.obj (op U)) :
    T.carrier.map j.op (T.carrier.map i.op t) = T.carrier.map (j ≫ i).op t :=
  (ConcreteCategory.congr_hom (T.carrier.map_comp i.op j.op) t).symm

/-- Sections with the same germs act alike. -/
lemma act_eq_of_germ_eq {U : Opens X} {V V' : Opens Y} (h : U ≤ (Opens.map f).obj V)
    (h' : U ≤ (Opens.map f).obj V') (r : P.obj (op V)) (r' : P.obj (op V'))
    (e : ∀ x (hx : x ∈ U), germHom P (f x) (h hx) r = germHom P (f x) (h' hx) r')
    (t : T.carrier.obj (op U)) : T.act h r t = T.act h' r' t := by
  refine T.ext_nhds fun x hx => ?_
  obtain ⟨V'', hV'', j, j', ej⟩ := TopCat.Presheaf.germ_eq P (f x) (h hx) (h' hx) r r' (e x hx)
  refine ⟨U ⊓ (Opens.map f).obj V'', homOfLE inf_le_left, ⟨hx, hV''⟩, ?_⟩
  rw [T.act_res, T.act_res, ← T.act_map j inf_le_right, ← T.act_map j' inf_le_right, ej]

/-- `u` is the product of `s` and `t`. -/
def IsSMul {U : Opens X} (s : germSubring f P U) (t u : T.carrier.obj (op U)) : Prop :=
  ∀ x ∈ U, ∃ (W : Opens X) (V : Opens Y) (r : P.obj (op V)) (i : W ⟶ U)
    (h : W ≤ (Opens.map f).obj V), x ∈ W ∧ IsGivenBy f P s.1 W r ∧
      T.carrier.map i.op u = T.act h r (T.carrier.map i.op t)

lemma isSMul_res {U W : Opens X} {V : Opens Y} {s : germSubring f P U}
    {t u : T.carrier.obj (op U)} (hu : T.IsSMul s t u) {r : P.obj (op V)} (i : W ⟶ U)
    (h : W ≤ (Opens.map f).obj V) (hr : IsGivenBy f P s.1 W r) :
    T.carrier.map i.op u = T.act h r (T.carrier.map i.op t) := by
  refine T.ext_nhds fun x hx => ?_
  obtain ⟨W', V', r', i', h', hx', hr', e'⟩ := hu x (i.le hx)
  refine ⟨W ⊓ W', homOfLE inf_le_left, ⟨hx, hx'⟩, ?_⟩
  have e := congrArg (T.carrier.map (homOfLE (inf_le_right : W ⊓ W' ≤ W')).op) e'
  rw [T.act_res, res_res, res_res] at e
  rw [T.act_res, res_res, res_res,
    show homOfLE (inf_le_left : W ⊓ W' ≤ W) ≫ i = homOfLE inf_le_right ≫ i' from
      Subsingleton.elim _ _, e]
  exact T.act_eq_of_germ_eq (U := W ⊓ W') _ _ _ _
    (fun y hy => (hr'.2.2 y hy.2).symm.trans (hr.2.2 y hy.1)) _

lemma existsUnique_isSMul {U : Opens X} (s : germSubring f P U) (t : T.carrier.obj (op U)) :
    ∃! u, T.IsSMul s t u := by
  choose W V r hxW hr using fun x : U => s.2 x.1 x.2
  obtain ⟨u, hu, -⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨T.carrier, T.isSheaf⟩ W U
    (fun x => homOfLE (hr x).1) (fun y hy => Opens.mem_iSup.2 ⟨⟨y, hy⟩, hxW _⟩)
    (fun x => T.act (hr x).2.1 (r x) (T.carrier.map (homOfLE (hr x).1).op t)) (fun x y => by
      change T.carrier.map (homOfLE inf_le_left).op _ = T.carrier.map (homOfLE inf_le_right).op _
      rw [T.act_res, T.act_res, res_res, res_res]
      exact T.act_eq_of_germ_eq (U := W x ⊓ W y) _ _ _ _
        (fun z hz => ((hr x).2.2 z hz.1).symm.trans ((hr y).2.2 z hz.2)) _)
  refine ⟨u, fun x hx => ⟨W ⟨x, hx⟩, V _, r _, homOfLE (hr _).1, (hr _).2.1, hxW _, hr _, hu _⟩,
    fun u' hu' => T.ext_nhds fun x hx => ⟨W ⟨x, hx⟩, homOfLE (hr _).1, hxW _, ?_⟩⟩
  exact (T.isSMul_res hu' _ (hr ⟨x, hx⟩).2.1 (hr _)).trans (hu ⟨x, hx⟩).symm

/-- The product of a section of `f⁻¹P` and a section of the sheaf. -/
def smul {U : Opens X} (s : germSubring f P U) (t : T.carrier.obj (op U)) :
    T.carrier.obj (op U) :=
  (T.existsUnique_isSMul s t).choose

lemma res_smul {U W : Opens X} {V : Opens Y} (s : germSubring f P U) (t : T.carrier.obj (op U))
    (r : P.obj (op V)) (i : W ⟶ U) (h : W ≤ (Opens.map f).obj V)
    (hr : IsGivenBy f P s.1 W r) :
    T.carrier.map i.op (T.smul s t) = T.act h r (T.carrier.map i.op t) :=
  T.isSMul_res (T.existsUnique_isSMul s t).choose_spec.1 i h hr

/-- The action of the sections of `f⁻¹P`. -/
def germAct (U : Opens X) : germSubring f P U →+* AddMonoid.End (T.carrier.obj (op U)) where
  toFun s := AddMonoidHom.mk' (T.smul s) fun t t' => T.ext_nhds fun x hx => by
    obtain ⟨W, V, r, hxW, hr⟩ := s.2 x hx
    refine ⟨W, homOfLE hr.1, hxW, ?_⟩
    rw [map_add, T.res_smul s _ r _ hr.2.1 hr, T.res_smul s _ r _ hr.2.1 hr,
      T.res_smul s _ r _ hr.2.1 hr, map_add, map_add]
  map_one' := DFunLike.ext _ _ fun t => T.ext_nhds fun x hx => by
    have hr : IsGivenBy f P (1 : germSubring f P U).1 U (1 : P.obj (op ⊤)) :=
      ⟨le_rfl, fun _ _ => trivial, fun y hy => (map_one _).symm⟩
    refine ⟨U, 𝟙 U, hx, (T.res_smul _ _ _ (𝟙 U) hr.2.1 hr).trans ?_⟩
    exact DFunLike.congr_fun (map_one (T.act hr.2.1)) _
  map_zero' := DFunLike.ext _ _ fun t => T.ext_nhds fun x hx => by
    have hr : IsGivenBy f P (0 : germSubring f P U).1 U (0 : P.obj (op ⊤)) :=
      ⟨le_rfl, fun _ _ => trivial, fun y hy => (map_zero _).symm⟩
    refine ⟨U, 𝟙 U, hx, (T.res_smul _ _ _ (𝟙 U) hr.2.1 hr).trans ?_⟩
    exact (DFunLike.congr_fun (map_zero (T.act hr.2.1)) _).trans (map_zero _).symm
  map_mul' s s' := DFunLike.ext _ _ fun t => T.ext_nhds fun x hx => by
    obtain ⟨W, V, r, hxW, hr⟩ := s.2 x hx
    obtain ⟨W', V', r', hxW', hr'⟩ := s'.2 x hx
    have hle : W ⊓ W' ≤ (Opens.map f).obj (V ⊓ V') := le_inf
      (inf_le_left.trans hr.2.1) (inf_le_right.trans hr'.2.1)
    have h₁ := hr.mono inf_le_left inf_le_left hle
    have h₂ := hr'.mono inf_le_right inf_le_right hle
    have h₃ : IsGivenBy f P (s * s').1 (W ⊓ W') (_ * _) :=
      ⟨h₁.1, hle, fun y hy => (congrArg₂ (· * ·) (h₁.2.2 y hy) (h₂.2.2 y hy)).trans
        (map_mul _ _ _).symm⟩
    refine ⟨W ⊓ W', homOfLE (inf_le_left.trans hr.1), ⟨hxW, hxW'⟩, ?_⟩
    refine (T.res_smul _ t _ _ hle h₃).trans ?_
    refine Eq.trans ?_ (T.res_smul s (T.smul s' t) _ _ hle h₁).symm
    rw [T.res_smul s' t _ _ hle h₂, map_mul]
    rfl
  map_add' s s' := DFunLike.ext _ _ fun t => T.ext_nhds fun x hx => by
    obtain ⟨W, V, r, hxW, hr⟩ := s.2 x hx
    obtain ⟨W', V', r', hxW', hr'⟩ := s'.2 x hx
    have hle : W ⊓ W' ≤ (Opens.map f).obj (V ⊓ V') := le_inf
      (inf_le_left.trans hr.2.1) (inf_le_right.trans hr'.2.1)
    have h₁ := hr.mono inf_le_left inf_le_left hle
    have h₂ := hr'.mono inf_le_right inf_le_right hle
    have h₃ : IsGivenBy f P (s + s').1 (W ⊓ W') (_ + _) :=
      ⟨h₁.1, hle, fun y hy => (congrArg₂ (· + ·) (h₁.2.2 y hy) (h₂.2.2 y hy)).trans
        (map_add _ _ _).symm⟩
    refine ⟨W ⊓ W', homOfLE (inf_le_left.trans hr.1), ⟨hxW, hxW'⟩, ?_⟩
    refine (T.res_smul _ t _ _ hle h₃).trans ?_
    refine Eq.trans ?_ (map_add (T.carrier.map _).hom (T.smul s t) (T.smul s' t)).symm
    rw [T.res_smul s t _ _ hle h₁, T.res_smul s' t _ _ hle h₂, map_add]
    rfl

/-- The module over `f⁻¹P` on the sections over an open. -/
@[implicit_reducible]
def germModule (U : (Opens X)ᵒᵖ) :
    Module ((inverseImageRing f P).obj.obj U) (T.carrier.obj U) :=
  Module.compHom (T.carrier.obj U) (T.germAct U.unop)

/-- The presheaf of modules over `f⁻¹P` defined by the action. -/
def toPresheafOfModules : PresheafOfModules.{u} (inverseImageRing f P).obj :=
  @PresheafOfModules.ofPresheaf _ _ (inverseImageRing f P).obj T.carrier T.germModule
    fun U U' i s t => T.ext_nhds fun x hx => by
      obtain ⟨W, V, r, hxW, hr⟩ := s.2 x (i.unop.le hx)
      have h' : IsGivenBy f P (germRestrict f P i.unop.le s).1 (W ⊓ U'.unop) r :=
        ⟨inf_le_right, inf_le_left.trans hr.2.1, fun y hy => hr.2.2 y hy.1⟩
      refine ⟨W ⊓ U'.unop, homOfLE inf_le_right, ⟨hxW, hx⟩, ?_⟩
      refine Eq.trans ?_ (T.res_smul _ _ r _ (inf_le_left.trans hr.2.1) h').symm
      refine (T.res_res i.unop _ _).trans ?_
      refine (T.res_smul s t r _ (inf_le_left.trans hr.2.1)
        ⟨inf_le_left.trans hr.1, inf_le_left.trans hr.2.1, fun y hy => hr.2.2 y hy.1⟩).trans ?_
      exact congrArg _ (T.res_res i.unop _ _).symm

/-- A second action, from the right, of a presheaf of rings `R` on a space `Z` along `g : X ⟶ Z`,
commuting with the first, makes the sheaf a bimodule relative to `g`. -/
def toRelativeBimodule {Z : TopCat.{u}} (g : X ⟶ Z) (R : (Opens Z)ᵒᵖ ⥤ RingCat.{u})
    (ρ : ∀ {U : Opens X} {V : Opens Z}, U ≤ (Opens.map g).obj V →
      ((R.obj (op V))ᵐᵒᵖ →+* AddMonoid.End (T.carrier.obj (op U))))
    (hρ : ∀ {U : Opens X} {V : Opens Z} (h : U ≤ (Opens.map g).obj V) (r : (R.obj (op V))ᵐᵒᵖ)
      (s : germSubring f P U) (t : T.carrier.obj (op U)),
      ρ h r (T.smul s t) = T.smul s (ρ h r t))
    (hleft : ∀ {U U' : Opens X} {V : Opens Z} (i : U' ⟶ U) (h : U ≤ (Opens.map g).obj V)
      (r : R.obj (op V)) (t : T.carrier.obj (op U)),
      T.carrier.map i.op (ρ h (MulOpposite.op r) t) =
        ρ (i.le.trans h) (MulOpposite.op r) (T.carrier.map i.op t))
    (hright : ∀ {U : Opens X} {V V' : Opens Z} (j : V' ⟶ V) (h : U ≤ (Opens.map g).obj V')
      (r : R.obj (op V)) (t : T.carrier.obj (op U)),
      ρ h (MulOpposite.op (R.map j.op r)) t =
        ρ (h.trans ((Opens.map g).map j).le) (MulOpposite.op r) t) :
    RelativeBimodule g (inverseImageRing f P).obj R where
  carrier := T.toPresheafOfModules
  act {U V} h :=
    { toFun := fun r =>
        { toFun := fun t => ρ h r t
          map_add' := fun t t' => map_add (ρ h r) t t'
          map_smul' := fun s t => hρ h r s t }
      map_one' := LinearMap.ext fun t => DFunLike.congr_fun (map_one (ρ h)) t
      map_mul' := fun r r' => LinearMap.ext fun t => DFunLike.congr_fun (map_mul (ρ h) r r') t
      map_zero' := LinearMap.ext fun t => DFunLike.congr_fun (map_zero (ρ h)) t
      map_add' := fun r r' => LinearMap.ext fun t => DFunLike.congr_fun (map_add (ρ h) r r') t }
  act_map_left i h r t := hleft i h r t
  act_map_right j h r t := hright j h r t

/-- The action of the germs of a section is the given one. -/
lemma smul_toGerms {U : Opens X} {V : Opens Y} (h : U ≤ (Opens.map f).obj V) (r : P.obj (op V))
    (t : T.carrier.obj (op U)) : T.smul (toGerms h r) t = T.act h r t := by
  have e := T.res_smul (toGerms h r) t r (𝟙 U) h ⟨le_rfl, h, fun _ _ => rfl⟩
  simpa using e

end RelativeAction

end ClassicalLanglands

end
