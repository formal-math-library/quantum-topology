/-
Cocones on families of unions of planes over one surface, read on the unions of planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Singles
import Canon.Bridge.Proofs.FactorizationHomology.Extension.PathCocone

/-!
# Cocones on families, restricted to one-member families

* `FamPseudo.singleRestrict S`: a cocone at the one-member family of a surface gives, through the
  one-member families of unions of planes, a cocone at the surface.
* `FamPseudo.singleRestrictIso`: isomorphic cocones have isomorphic restrictions.
-/

open CategoryTheory InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge.FamPseudo

universe w

open PrTensor PrTensor.PrOp.Fam OperadicNerve

variable {k : Type w} [CommRing k] {V : DiskPseudo.{w} k} {M : Surface.{w + 1} false}
  {E : Type (w + 1)} [Category.{w} E] (S : V.diskFunctor.PathCocone (surfSingle M) E)

/-- The leg at a union of planes. -/
def oneMemberLeg (K : DiskSurf.{w}) (e : K.1 ⟶ M) : (V.value K.1 K.2).carrier ⥤ E :=
  V.diag K ⋙ S.cocone.leg (diskSingle K) (Mfld2Op.singleHom e)

/-- The comparison of a factorisation. -/
def oneMemberCell {K K' : DiskSurf.{w}} (a : K.1 ⟶ K'.1) (f' : K'.1 ⟶ M) (f : K.1 ⟶ M)
    (h : a ≫ f' = f) :
    oneMemberLeg S K f ≅ (V.surfaceMap K K').obj ⟨a⟩ ⋙ oneMemberLeg S K' f' :=
  NatIso.ofComponents
    (fun x => (S.cocone.cell (D := diskSingle K) (D' := diskSingle K') (Mfld2Op.singleHom a)
        (Mfld2Op.singleHom f') (Mfld2Op.singleHom f) (singleHom_comp_eq h)).app
          ((V.diag K).obj x) ≪≫
      eqToIso (congrArg (S.cocone.leg (diskSingle K') (Mfld2Op.singleHom f')).obj
        (V.eval_diag_obj K' _).symm))
    fun {x x'} u => by
      have h₁ := (S.cocone.cell (D := diskSingle K) (D' := diskSingle K') (Mfld2Op.singleHom a)
        (Mfld2Op.singleHom f') (Mfld2Op.singleHom f) (singleHom_comp_eq h)).hom.naturality
          ((V.diag K).map u)
      have h₂ := V.map_diag_eval (S.cocone.leg (diskSingle K') (Mfld2Op.singleHom f'))
        (((V.diskFunctor.map (diskSingle K) (diskSingle K')).obj ⟨Mfld2Op.singleHom a⟩).map
          ((V.diag K).map u))
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂.symm).trans
          (Category.assoc _ _ _).symm)))

/-- The cocone on the unions of planes. -/
def oneMemberCocone : V.surfaceFunctor.SliceCocone M E where
  leg := oneMemberLeg S
  cell := oneMemberCell S
  cell_comp {K K' K''} a b c f'' f' f hc h' h h'' x := by
    let L := S.cocone.leg (diskSingle K'') (Mfld2Op.singleHom f'')
    have key := S.cocone.cell_comp (D := diskSingle K) (D' := diskSingle K')
      (D'' := diskSingle K'') (Mfld2Op.singleHom a) (Mfld2Op.singleHom b) (Mfld2Op.singleHom c)
      (Mfld2Op.singleHom f'') (Mfld2Op.singleHom f') (Mfld2Op.singleHom f)
      (singleHom_comp_eq hc) (singleHom_comp_eq h') (singleHom_comp_eq h) (singleHom_comp_eq h'')
      ((V.diag K).obj x)
    have h₁ := eq_natural (S.cocone.cell (D := diskSingle K') (D' := diskSingle K'')
      (Mfld2Op.singleHom b) (Mfld2Op.singleHom f'') (Mfld2Op.singleHom f')
      (singleHom_comp_eq h')).hom (V.eval_diag_obj K'
        (((V.diskFunctor.map (diskSingle K) (diskSingle K')).obj ⟨Mfld2Op.singleHom a⟩).obj
          ((V.diag K).obj x))).symm
    have h₂ := V.map_diag_eval L ((V.diskFunctor.mapComp (D := diskSingle K) (D' := diskSingle K')
      (D'' := diskSingle K'') (Mfld2Op.singleHom a) (Mfld2Op.singleHom b) (Mfld2Op.singleHom c)
      (singleHom_comp_eq hc)).hom.app ((V.diag K).obj x))
    exact paste (V.diag K'' ⋙ L) key h₁ h₂
      (r := congrArg L.obj (V.eval_diag_obj K'' _).symm)
      (s := congrArg (fun y => (V.eval K'').obj
        (((V.diskFunctor.map (diskSingle K') (diskSingle K'')).obj ⟨Mfld2Op.singleHom b⟩).obj y))
          (V.eval_diag_obj K' _).symm)
where
  eq_natural {A B : Type (w + 1)} [Category.{w} A] [Category.{w} B] {F G : A ⥤ B} (η : F ⟶ G)
      {y y' : A} (h : y = y') :
      eqToHom (congrArg F.obj h) ≫ η.app y' = η.app y ≫ eqToHom (congrArg G.obj h) := by
    subst h
    simp
  paste {A B : Type (w + 1)} [Category.{w} A] [Category.{w} B] (L : A ⥤ B)
      {o o₁ o₁' o₂ o₂' o₃ : B} {u v w' : A} {ca : o ⟶ o₁} {cb : o₁ ⟶ o₂} {cc : o ⟶ o₃}
      {m : o₃ ⟶ o₂} {e₁ : o₁ ⟶ o₁'} {cb' : o₁' ⟶ o₂'} {p : o₂ = o₂'} {e₃ : o₃ ⟶ L.obj u}
      {n : u ⟶ v} {q : o₂ = L.obj v} {r : o₂' = L.obj w'} {s : v = w'}
      (key : ca ≫ cb = cc ≫ m) (h₁ : e₁ ≫ cb' = cb ≫ eqToHom p)
      (h₂ : e₃ ≫ L.map n = m ≫ eqToHom q) :
      (ca ≫ e₁) ≫ cb' ≫ eqToHom r = (cc ≫ e₃) ≫ L.map (n ≫ eqToHom s) := by
    subst s r p
    rw [eqToHom_refl, Category.comp_id, eqToHom_refl, Category.comp_id, Category.assoc, h₁,
      reassoc_of% key, Category.assoc, h₂]

/-- The cocone at the surface of a cocone at its one-member family. -/
def singleRestrict : V.surfaceFunctor.PathCocone M E where
  cocone := oneMemberCocone S
  action :=
    { move := fun K {f g} γ => Functor.whiskerLeft (V.diag K)
        (S.action.move (diskSingle K) (γ.map continuous_singleHom))
      move_congr := fun K {f g γ γ'} hh => congrArg (Functor.whiskerLeft (V.diag K))
        (S.action.move_congr (diskSingle K) (hh.map ⟨_, continuous_singleHom⟩))
      move_refl := fun K f => (congrArg (Functor.whiskerLeft (V.diag K))
        ((congrArg (S.action.move (diskSingle K)) (Path.ext rfl)).trans
          (S.action.move_refl (diskSingle K) (Mfld2Op.singleHom f)))).trans
            (Functor.whiskerLeft_id' _)
      move_trans := fun K {f g h} γ γ' => (congrArg (Functor.whiskerLeft (V.diag K))
        ((congrArg (S.action.move (diskSingle K)) (Path.map_trans γ γ' continuous_singleHom)).trans
          (S.action.move_trans (diskSingle K) _ _))).trans (Functor.whiskerLeft_comp _ _ _)
      move_postcomp := fun {K K' a a'} α f {h h'} w w' => NatTrans.ext (funext fun x => by
        have hp : (pathPostcomp (Surface.continuous_comp.{w + 1} false) α f w w').map
            continuous_singleHom = pathPostcomp
              (fun X Y Z => OperadicNerve.Fam.continuous_comp_hom X Y Z)
              (α.map continuous_singleHom) (Mfld2Op.singleHom f) (singleHom_comp_eq w)
              (singleHom_comp_eq w') :=
          Path.ext (funext fun t => singleHom_comp (α t) f)
        refine (congrArg (fun p => (S.action.move (diskSingle K) p).app ((V.diag K).obj x))
          hp).trans ?_
        refine (NatTrans.congr_app (S.action.move_postcomp (X := diskSingle K)
          (D := diskSingle K') (α.map continuous_singleHom) (Mfld2Op.singleHom f)
          (singleHom_comp_eq w) (singleHom_comp_eq w')) ((V.diag K).obj x)).trans ?_
        exact act_paste (S.cocone.leg (diskSingle K') (Mfld2Op.singleHom f))
          (((S.cocone.cell (D := diskSingle K) (D' := diskSingle K') (Mfld2Op.singleHom a')
            (Mfld2Op.singleHom f) (Mfld2Op.singleHom h') (singleHom_comp_eq w')).app
              ((V.diag K).obj x)))
          (V.map_diag_eval (S.cocone.leg (diskSingle K') (Mfld2Op.singleHom f))
            (((V.diskFunctor.map (diskSingle K) (diskSingle K')).map
              (Path.Homotopic.Quotient.mk (α.map continuous_singleHom))).app
                ((V.diag K).obj x))))
      move_precomp := fun {K K'} a {f f'} γ {h h'} w w' => NatTrans.ext (funext fun x => by
        have hp : (pathPrecomp (Surface.continuous_comp.{w + 1} false) a γ w w').map
            continuous_singleHom = pathPrecomp
              (fun X Y Z => OperadicNerve.Fam.continuous_comp_hom X Y Z)
              (Mfld2Op.singleHom a) (γ.map continuous_singleHom) (singleHom_comp_eq w)
              (singleHom_comp_eq w') :=
          Path.ext (funext fun t => singleHom_comp a (γ t))
        refine (congrArg (fun p => (S.action.move (diskSingle K) p).app ((V.diag K).obj x))
          hp).trans ?_
        refine (NatTrans.congr_app (S.action.move_precomp (X := diskSingle K)
          (D := diskSingle K') (Mfld2Op.singleHom a) (γ.map continuous_singleHom)
          (singleHom_comp_eq w) (singleHom_comp_eq w')) ((V.diag K).obj x)).trans ?_
        exact push_paste ((S.cocone.cell (D := diskSingle K) (D' := diskSingle K')
          (Mfld2Op.singleHom a) (Mfld2Op.singleHom f') (Mfld2Op.singleHom h')
          (singleHom_comp_eq w')).app ((V.diag K).obj x))
          (eq_natural' (S.action.move (diskSingle K') (γ.map continuous_singleHom))
            (V.eval_diag_obj K' _).symm)) }
where
  eq_natural' {A B : Type (w + 1)} [Category.{w} A] [Category.{w} B] {F G : A ⥤ B} (η : F ⟶ G)
      {y y' : A} (h : y = y') :
      eqToHom (congrArg F.obj h) ≫ η.app y' = η.app y ≫ eqToHom (congrArg G.obj h) := by
    subst h
    simp
  act_paste {A B : Type (w + 1)} [Category.{w} A] [Category.{w} B] (L : A ⥤ B) {y z : A}
      {o o' o₁ o₂ : B} {c : o ⟶ L.obj y} (c' : o' ≅ L.obj z) {p : y ⟶ z} {e : L.obj y = o₁}
      {n : o₁ ⟶ o₂} {e' : L.obj z = o₂} (h : eqToHom e ≫ n = L.map p ≫ eqToHom e') :
      c ≫ L.map p ≫ c'.inv = (c ≫ eqToHom e) ≫ n ≫ (c' ≪≫ eqToIso e').inv := by
    subst e'
    simp [reassoc_of% h]
  push_paste {B : Type (w + 1)} [Category.{w} B] {o o' b₀ b₀' b₁ b₁' : B} {c : o ⟶ b₀}
      (c' : o' ≅ b₀') {φ : b₀ ⟶ b₀'} {e : b₀ = b₁} {φ' : b₁ ⟶ b₁'} {e' : b₀' = b₁'}
      (h : eqToHom e ≫ φ' = φ ≫ eqToHom e') :
      c ≫ φ ≫ c'.inv = (c ≫ eqToHom e) ≫ φ' ≫ (c' ≪≫ eqToIso e').inv := by
    subst e'
    simp [reassoc_of% h]

variable {S}

/-- Isomorphic cocones have isomorphic restrictions. -/
def singleRestrictIso {S' : V.diskFunctor.PathCocone (surfSingle M) E} (i : S ≅ S') :
    singleRestrict S ≅ singleRestrict S' :=
  DiskFunctor.PathCocone.isoMk
    (fun K e => Functor.isoWhiskerLeft (V.diag K)
      (DiskFunctor.PathCocone.appIso i (diskSingle K) (Mfld2Op.singleHom e)))
    (fun {K K'} a f' f h => NatTrans.ext (funext fun x => by
      have key := NatTrans.congr_app (i.hom.hom.comm (D := diskSingle K) (D' := diskSingle K')
        (Mfld2Op.singleHom a) (Mfld2Op.singleHom f') (Mfld2Op.singleHom f) (singleHom_comp_eq h))
        ((V.diag K).obj x)
      exact square key (oneMemberCocone.eq_natural
        (i.hom.hom.app (diskSingle K') (Mfld2Op.singleHom f')) (V.eval_diag_obj K' _).symm)))
    fun K {f g} γ => NatTrans.ext (funext fun x =>
      NatTrans.congr_app (i.hom.move_comm (diskSingle K) (γ.map continuous_singleHom))
        ((V.diag K).obj x))
where
  square {B : Type (w + 1)} [Category.{w} B] {o o' b b' b₁ b₁' : B} {u : o ⟶ o'} {c' : o' ⟶ b'}
      {c : o ⟶ b} {v : b ⟶ b'} {e : b = b₁} {e' : b' = b₁'} {v' : b₁ ⟶ b₁'}
      (key : u ≫ c' = c ≫ v) (h : eqToHom e ≫ v' = v ≫ eqToHom e') :
      u ≫ c' ≫ eqToHom e' = (c ≫ eqToHom e) ≫ v' := by
    rw [reassoc_of% key, Category.assoc, h]

end FactorizationHomology.Bridge.FamPseudo

end
