/-
The canonical resolution of Godement is a resolution.
-/
import Canon.FurtherNotions.DeligneWeights.Godement
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits

/-!
# The canonical resolution of Godement

The canonical resolution of a presheaf `F` of rational vector spaces is exact on the stalks, with
the values at the point as a contracting homotopy.  Its terms are flasque, and they turn maps that
are exact on the stalks into maps that are exact on the sections.
-/

open CategoryTheory Limits Opposite TopCat TopologicalSpace

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FurtherNotions.Godement

variable {S T : TopCat.{0}}

/-! ### Stalks -/

/-- The value at `x` of the germ at `x` of a family of germs. -/
def valueAt (F : Coefficients S) (x : S) : ((germs S).obj F).stalk x ⟶ F.stalk x :=
  colimit.desc _ {
    pt := F.stalk x
    ι := {
      app U := ModuleCat.ofHom
        (LinearMap.proj (R := ℚ) (φ := fun y : (unop U).1 => F.stalk (y : S)) ⟨x, (unop U).2⟩)
      naturality U V f := by
        ext s : 2
        rfl } }

/-- The value at `x` of the germ of a family is the member of the family at `x`. -/
lemma germ_valueAt (F : Coefficients S) (U : Opens S) (x : S) (hx : x ∈ U) :
    ((germs S).obj F).germ U x hx ≫ valueAt F x =
      ModuleCat.ofHom (LinearMap.proj (R := ℚ) (φ := fun y : U => F.stalk (y : S)) ⟨x, hx⟩) :=
  colimit.ι_desc _ _

/-- The family of the germs of a section has the germ of the section as its value. -/
lemma stalk_toGerms_valueAt (F : Coefficients S) (x : S) :
    (Presheaf.stalkFunctor _ x).map ((toGerms S).app F) ≫ valueAt F x = 𝟙 _ := by
  refine Presheaf.stalk_hom_ext _ fun U hU => ?_
  exact (Presheaf.stalkFunctor_map_germ_assoc U x hU ((toGerms S).app F) (valueAt F x)).trans
    ((congrArg (((toGerms S).app F).app (op U) ≫ ·) (germ_valueAt F U x hU)).trans
      (Category.comp_id _).symm)

/-- Maps of presheaves commute with the values at a point. -/
lemma valueAt_naturality {F G : Coefficients S} (φ : F ⟶ G) (x : S) :
    (Presheaf.stalkFunctor _ x).map ((germs S).map φ) ≫ valueAt G x =
      valueAt F x ≫ (Presheaf.stalkFunctor _ x).map φ := by
  refine Presheaf.stalk_hom_ext _ fun U hU => ?_
  refine (Presheaf.stalkFunctor_map_germ_assoc U x hU ((germs S).map φ) (valueAt G x)).trans
    ((congrArg (((germs S).map φ).app (op U) ≫ ·) (germ_valueAt G U x hU)).trans ?_)
  exact (congrArg (· ≫ (Presheaf.stalkFunctor _ x).map φ) (germ_valueAt F U x hU)).symm.trans
    (Category.assoc _ _ _)

instance : (germs S).Additive where
  map_add {F G φ ψ} := by
    ext V s : 3
    funext x
    exact congrArg (fun g : F.stalk x.1 ⟶ G.stalk x.1 => g.hom (s x))
      ((Presheaf.stalkFunctor (ModuleCat.{0} ℚ) x.1).map_add (f := φ) (g := ψ))

/-- The outer insertion. -/
def outer (n : ℕ) (F : Coefficients S) : (power n).obj F ⟶ (power (n + 1)).obj F :=
  (toGerms S).app ((power n).obj F)

/-- A map between powers, applied to every member of a family of germs. -/
def shift {m n : ℕ} {F G : Coefficients S} (f : (power m).obj F ⟶ (power n).obj G) :
    (power (m + 1)).obj F ⟶ (power (n + 1)).obj G :=
  (germs S).map f

section

variable {l m n : ℕ} {F G H : Coefficients S}

/-- Composites are applied to the members of a family one after the other. -/
lemma shift_comp (f : (power l).obj F ⟶ (power m).obj G) (g : (power m).obj G ⟶ (power n).obj H) :
    shift (f ≫ g) = shift f ≫ shift g := (germs S).map_comp f g

/-- The zero map, applied to every member of a family, is zero. -/
lemma shift_zero : shift (0 : (power m).obj F ⟶ (power n).obj G) = 0 := (germs S).map_zero _ _

/-- The outer insertion is natural. -/
lemma comp_outer (f : (power m).obj F ⟶ (power n).obj G) :
    f ≫ outer n G = outer m F ≫ shift f := (toGerms S).naturality f

end

/-- The first differential takes a section to the family of its germs. -/
lemma differential_zero (F : Coefficients S) : (differential 0).app F = outer 0 F := by
  simp [differential, insertion, outer]
  rfl

/-- Each differential is the outer insertion minus the differential before it, applied to every
member. -/
lemma differential_succ (n : ℕ) (F : Coefficients S) :
    (differential (n + 1)).app F = outer (n + 1) F - shift ((differential n).app F) := by
  have h (m : ℕ) : (differential m).app F =
      ∑ j : Fin (m + 1), (-1 : ℤ) ^ (j : ℕ) • (insertion m j).app F := by
    simp [differential, NatTrans.app_sum]
  rw [h, h, Fin.sum_univ_succ, shift, Functor.map_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · simp [insertion, outer]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Functor.map_zsmul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
    rfl

/-- The values at `x` are a contracting homotopy of the stalk at `x` of the resolution. -/
lemma stalk_differential_valueAt (n : ℕ) (F : Coefficients S) (x : S) :
    (Presheaf.stalkFunctor _ x).map ((differential (n + 1)).app F) ≫
        valueAt ((power (n + 1)).obj F) x =
      𝟙 _ - valueAt ((power n).obj F) x ≫
        (Presheaf.stalkFunctor _ x).map ((differential n).app F) := by
  rw [differential_succ, Functor.map_sub, Preadditive.sub_comp]
  exact congrArg₂ (· - ·) (stalk_toGerms_valueAt _ x) (valueAt_naturality _ x)

/-! ### Exactness -/

/-- Two composable maps of presheaves are exact on the stalks over `V`. -/
def StalkExact {A B C : Coefficients S} (f : A ⟶ B) (g : B ⟶ C) (V : Opens S) : Prop :=
  ∀ x ∈ V, Function.Exact ((Presheaf.stalkFunctor _ x).map f).hom
    ((Presheaf.stalkFunctor _ x).map g).hom

/-- Maps that are exact on the stalks are exact on the families of germs. -/
lemma StalkExact.germFamilies {A B C : Coefficients S} {f : A ⟶ B} {g : B ⟶ C} {V : Opens S}
    (h : StalkExact f g V) :
    Function.Exact (((germs S).map f).app (op V)).hom (((germs S).map g).app (op V)).hom := by
  intro s
  constructor
  · intro hs
    choose t ht using fun x : V => (h x.1 x.2 (s x)).1 (congrFun hs x)
    exact ⟨t, funext ht⟩
  · rintro ⟨t, rfl⟩
    funext x
    exact (h x.1 x.2 _).2 ⟨t x, rfl⟩

/-- Exactness on sections over small open sets gives exactness on stalks. -/
lemma stalkExact_of_sections {A B C : Coefficients S} {f : A ⟶ B} {g : B ⟶ C} {V : Opens S}
    (h : ∀ W ≤ V, Function.Exact (f.app (op W)).hom (g.app (op W)).hom) : StalkExact f g V := by
  intro x hx s
  constructor
  · intro hs
    obtain ⟨W, hWV, hW, s, rfl⟩ := Presheaf.exists_le_germ_eq B s hx
    have h0 : C.germ W x hW (g.app (op W) s) = C.germ W x hW 0 :=
      ((Presheaf.stalkFunctor_map_germ_apply W x hW g s).symm.trans hs).trans
        (map_zero _).symm
    obtain ⟨W', hx', i, i', hi⟩ := Presheaf.germ_eq C x hW hW _ _ h0
    have h1 : g.app (op W') (B.map i.op s) = 0 :=
      ((congrArg (fun k => k.hom s) (g.naturality i.op)).trans hi).trans (map_zero _)
    obtain ⟨t, ht⟩ := (h W' ((leOfHom i).trans hWV) _).1 h1
    refine ⟨A.germ W' x hx' t, ?_⟩
    refine (Presheaf.stalkFunctor_map_germ_apply W' x hx' f t).trans ?_
    exact (congrArg (B.germ W' x hx') ht).trans (Presheaf.germ_res_apply B i x hx' s)
  · rintro ⟨a, rfl⟩
    obtain ⟨W, hWV, hW, a, rfl⟩ := Presheaf.exists_le_germ_eq A a hx
    have h0 : g.app (op W) (f.app (op W) a) = 0 := (h W hWV _).2 ⟨a, rfl⟩
    refine (congrArg ((Presheaf.stalkFunctor _ x).map g).hom
      (Presheaf.stalkFunctor_map_germ_apply W x hW f a)).trans ?_
    exact ((Presheaf.stalkFunctor_map_germ_apply W x hW g _).trans
      (congrArg (C.germ W x hW) h0)).trans (map_zero _)

/-- Exactness on the stalks over an open set holds over smaller ones. -/
lemma StalkExact.mono {A B C : Coefficients S} {f : A ⟶ B} {g : B ⟶ C} {V W : Opens S}
    (h : StalkExact f g V) (hW : W ≤ V) : StalkExact f g W :=
  fun x hx => h x (hW hx)

/-- Iterated families of germs turn exact stalks into exact sections. -/
lemma StalkExact.iterate {A B C : Coefficients S} {f : A ⟶ B} {g : B ⟶ C} {V : Opens S}
    (h : StalkExact f g V) (n : ℕ) :
    StalkExact ((power n).map f) ((power n).map g) V := by
  induction n with
  | zero => exact h
  | succ n ih => exact stalkExact_of_sections fun W hW => (ih.mono hW).germFamilies

/-- The sections of the resolution of exact sequences are exact. -/
lemma StalkExact.sections {A B C : Coefficients S} {f : A ⟶ B} {g : B ⟶ C} {V : Opens S}
    (h : StalkExact f g V) (n : ℕ) :
    Function.Exact (((power (n + 1)).map f).app (op V)).hom
      (((power (n + 1)).map g).app (op V)).hom :=
  (h.iterate n).germFamilies

/-- Every family of germs extends. -/
lemma power_succ_flasque (F : Coefficients S) (n : ℕ) {V W : Opens S} (i : W ⟶ V) :
    Function.Surjective (((power (n + 1)).obj F).map i.op).hom := by
  classical
  intro s
  refine ⟨fun x => if h : x.1 ∈ W then s ⟨x.1, h⟩ else 0, funext fun x => ?_⟩
  exact dif_pos x.2

/-! ### The square of the differential -/

/-- The canonical resolution is a complex. -/
lemma differential_comp (n : ℕ) (F : Coefficients S) :
    (differential n).app F ≫ (differential (n + 1)).app F = 0 := by
  induction n with
  | zero =>
    rw [differential_succ, Preadditive.comp_sub, comp_outer, differential_zero, sub_self]
  | succ n ih =>
    rw [differential_succ (n + 1), Preadditive.comp_sub, comp_outer, ← Preadditive.sub_comp,
      differential_succ n, sub_sub_cancel, ← differential_succ n, ← shift_comp, ih, shift_zero]

/-! ### The sections of a sheaf -/

/-- The sections of a sheaf are the sections of `C⁰ F` that the differential takes to zero. -/
lemma exists_section (F : Coefficients S) (hF : F.IsSheaf) (V : Opens S)
    (s : ((power 1).obj F).obj (op V)) (hs : ((differential 1).app F).app (op V) s = 0) :
    ∃! t : F.obj (op V), ∀ x : V, F.germ V x.1 x.2 t = s x := by
  have h1 : ((toGerms S).app ((germs S).obj F)).app (op V) s =
      ((germs S).map ((toGerms S).app F)).app (op V) s := by
    have h := hs
    rw [differential_succ, differential_zero] at h
    exact sub_eq_zero.1 h
  have h2 (x : V) : ∃ (W : Opens S) (_ : x.1 ∈ W) (i : W ⟶ V) (t : F.obj (op W)),
      ∀ y : W, F.germ W y.1 y.2 t = s ⟨y.1, i.le y.2⟩ := by
    obtain ⟨W, hWV, hW, t, ht⟩ := Presheaf.exists_le_germ_eq F (s x) x.2
    have h3 : ((germs S).obj F).germ V x.1 x.2 s =
        ((germs S).obj F).germ W x.1 hW (((toGerms S).app F).app (op W) t) := by
      refine (congrFun h1 x).trans ?_
      exact (congrArg ((Presheaf.stalkFunctor _ x.1).map ((toGerms S).app F)).hom ht).symm.trans
        (Presheaf.stalkFunctor_map_germ_apply W x.1 hW ((toGerms S).app F) t)
    obtain ⟨W', hx', i, i', hi⟩ := Presheaf.germ_eq _ x.1 x.2 hW _ _ h3
    refine ⟨W', hx', i, F.map i'.op t, fun y => ?_⟩
    exact (Presheaf.germ_res_apply F i' y.1 y.2 t).trans (congrFun hi y).symm
  choose W hxW i t ht using h2
  obtain ⟨g, hg, -⟩ := Sheaf.existsUnique_gluing' ⟨F, hF⟩ W V i
    (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxW _⟩) t (fun x y =>
      Presheaf.section_ext ⟨F, hF⟩ _ _ _ fun z hz =>
        (Presheaf.germ_res_apply F _ z hz _).trans ((ht x ⟨z, hz.1⟩).trans
          ((ht y ⟨z, hz.2⟩).symm.trans (Presheaf.germ_res_apply F _ z hz _).symm)))
  have hg' (x : V) : F.germ V x.1 x.2 g = s x :=
    (Presheaf.germ_res_apply F (i x) x.1 (hxW x) g).symm.trans
      ((congrArg (F.germ (W x) x.1 (hxW x)) (hg x)).trans (ht x ⟨x.1, hxW x⟩))
  exact ⟨g, hg', fun g' h' => Presheaf.section_ext ⟨F, hF⟩ _ _ _ fun x hx =>
    (h' ⟨x, hx⟩).trans (hg' ⟨x, hx⟩).symm⟩

/-! ### Direct images -/

instance (f : S ⟶ T) : (Presheaf.pushforward (ModuleCat.{0} ℚ) f).Additive where
  map_add := rfl

/-- The germs of a section of a direct image are pulled back to its germs on `S`. -/
lemma toGerms_pushGerms (f : S ⟶ T) (F : Coefficients S) :
    (toGerms T).app ((Presheaf.pushforward _ f).obj F) ≫ (pushGerms f).app F =
      (Presheaf.pushforward _ f).map ((toGerms S).app F) := by
  ext V s : 3
  funext x
  exact congrArg (fun g => g.hom s) (Presheaf.stalkPushforward_germ _ f F V x.1 x.2)

/-- The pull-back along a continuous map commutes with the outer insertions. -/
lemma outer_push (f : S ⟶ T) (n : ℕ) (F : Coefficients S) :
    outer n ((Presheaf.pushforward _ f).obj F) ≫ (push f (n + 1)).app F =
      (push f n).app F ≫ (Presheaf.pushforward _ f).map (outer n F) := by
  have h1 := (toGerms T).naturality ((push f n).app F)
  have h2 := toGerms_pushGerms f ((power n).obj F)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (pushGerms f).app _) h1.symm).trans
    ((Category.assoc _ _ _).trans (congrArg ((push f n).app F ≫ ·) h2)))

/-- When two maps correspond under the pull-back, so do the maps that they give on families of
germs. -/
lemma shift_push (f : S ⟶ T) {m n : ℕ} {F : Coefficients S}
    (g : (power m).obj ((Presheaf.pushforward _ f).obj F) ⟶
      (power n).obj ((Presheaf.pushforward _ f).obj F))
    (g' : (power m).obj F ⟶ (power n).obj F)
    (h : g ≫ (push f n).app F = (push f m).app F ≫ (Presheaf.pushforward _ f).map g') :
    shift g ≫ (push f (n + 1)).app F =
      (push f (m + 1)).app F ≫ (Presheaf.pushforward _ f).map (shift g') := by
  have h1 := ((germs T).map_comp _ _).symm.trans
    ((congrArg (germs T).map h).trans ((germs T).map_comp _ _))
  have h2 := (pushGerms f).naturality g'
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (pushGerms f).app _) h1).trans
    ((Category.assoc _ _ _).trans ((congrArg ((germs T).map ((push f m).app F) ≫ ·) h2).trans
      (Category.assoc _ _ _).symm)))

/-- The pull-back along a continuous map commutes with the differentials. -/
lemma differential_push (f : S ⟶ T) (n : ℕ) (F : Coefficients S) :
    (differential n).app ((Presheaf.pushforward _ f).obj F) ≫ (push f (n + 1)).app F =
      (push f n).app F ≫ (Presheaf.pushforward _ f).map ((differential n).app F) := by
  induction n with
  | zero =>
    rw [differential_zero, differential_zero]
    exact outer_push f 0 F
  | succ n ih =>
    rw [differential_succ, differential_succ, Preadditive.sub_comp, outer_push, shift_push f _ _ ih,
      Functor.map_sub, Preadditive.comp_sub]

end FurtherNotions.Godement
