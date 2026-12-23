/-
Identifications at the projections in the extension to all families of surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.FramedProjections
import Canon.Bridge.Proofs.FactorizationHomology.Families.KanExtension

/-!
# The extension sends projections to projections

At every family of surfaces the chosen cocone is the one of the members, also at families of
unions of planes.  So the extension sends the projection of a family to a member to a projection.

* `FamPseudo.nonempty_iso_familyCocone`: the chosen cocone and that of the members.
* `FamPseudo.nonempty_cell_extension_inertHom`: projections are sent to projections.
* `FamPseudo.exists_inertIso`: identifications that are prescribed at the frames of one surface.
-/

open CategoryTheory InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open PrTensor PrTensor.PrOp.Fam OperadicNerve Surface DiskFunctor DiskFunctor.PathCocone

namespace FamPseudo

variable {k : Type w} [CommRing k] {V : DiskPseudo.{w} k}

/-- The cocone of a family of unions of planes is that of its members. -/
theorem nonempty_iso_familyCocone_taut (hV : V.HasProjections) (Y : DiskFam.{w})
    (L : ∀ l, V.diskFunctor.PathCocone (surfSingle (Y.1.2 l)) (V.value (Y.1.2 l) (Y.2 l)).carrier)
    (hL : ∀ l, Nonempty ((L l).cocone.leg (diskSingle ⟨Y.1.2 l, Y.2 l⟩) (𝟙 _) ≅
      V.eval ⟨Y.1.2 l, Y.2 l⟩)) :
    Nonempty (V.famCocone' (X := Y.1)
        (FamPseudoOn.Pick.taut V.toOn IsLargeSurface.{w + 1, w} (wideOf Y)
          fun i => not_isLargeSurface_of_isDiskUnion (Y.2 i)).col ≅
      DiskFunctor.PathCocone.pi fun l => (L l).precomp (inertHom Y.1 l)) := by
  let T := V.famCocone' (X := Y.1)
    (FamPseudoOn.Pick.taut V.toOn IsLargeSurface.{w + 1, w} (wideOf Y)
      fun i => not_isLargeSurface_of_isDiskUnion (Y.2 i)).col
  let i : T ≅ V.diskFunctor.tautCocone Y :=
    (V.diskFunctor.tautFiller T).symm ≪≫
      whiskerIso (Ψ := 𝟭 _) _ (eqToIso (congrArg PrOp.Fam.Hom.functor (V.val_id Y))) ≪≫
        postcompId _
  refine ⟨i ≪≫ piIso fun l => ?_⟩
  let C := (L l).precomp (inertHom Y.1 l)
  let S : DiskSurf.{w} := ⟨Y.1.2 l, Y.2 l⟩
  let e : C.cocone.leg Y (𝟙 Y.1) ≅ Pi.eval (V.obj Y).cat l :=
    eqToIso (congrArg ((L l).cocone.leg Y) (Category.id_comp _)) ≪≫
      (L l).cocone.cell (D := Y) (D' := diskSingle S) (inertHom Y.1 l) (𝟙 _) (inertHom Y.1 l)
        (Category.comp_id _) ≪≫
      Functor.isoWhiskerLeft _ (hL l).some ≪≫ projIso hV Y l
  exact whiskerIso _ e.symm ≪≫ V.diskFunctor.tautFiller C

variable (hV : V.HasProjections)

/-- At every family of surfaces the chosen cocone is that of the chosen members. -/
theorem nonempty_iso_familyCocone (Y : SurfFam.{w}) :
    Nonempty (V.famCocone' (extPick hV ⟨Y⟩).col ≅
      familyCocone fun l => extMember V (Y.2 l)) := by
  by_cases h : ∀ l, (Y.2 l).IsDiskUnion false
  · have key : ∀ (v : Fin Y.1 → Pr.{w, w, w + 1} k)
        (L : ∀ l, V.diskFunctor.PathCocone (surfSingle (Y.2 l)) (v l).carrier)
        (p : V.toOn.Pick IsLargeSurface.{w + 1, w} ⟨Y⟩ v),
        (⟨⟨Y⟩, v, p⟩ : FamPseudoOn.PickIndex V.toOn IsLargeSurface.{w + 1, w}) =
          FamPseudoOn.tautIndex (V := V.toOn) (D := wideOf (⟨Y, h⟩ : DiskFam.{w}))
            (fun i => not_isLargeSurface_of_isDiskUnion (h i)) →
        (∀ l, ∃ L' : (V.obj (diskSingle ⟨Y.2 l, h l⟩)).total ⥤ (V.value (Y.2 l) (h l)).carrier,
          (⟨v l, (L l).cocone.leg (diskSingle ⟨Y.2 l, h l⟩) (𝟙 _)⟩ : Σ E : Pr.{w, w, w + 1} k,
            (V.obj (diskSingle ⟨Y.2 l, h l⟩)).total ⥤ E.carrier) = ⟨_, L'⟩ ∧
              Nonempty (L' ≅ V.eval ⟨Y.2 l, h l⟩)) →
        Nonempty (V.famCocone' p.col ≅
          DiskFunctor.PathCocone.pi fun l => (L l).precomp (inertHom Y l)) := by
      intro v L p hp hl
      obtain ⟨rfl, hp'⟩ := Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hp).2)
      obtain rfl := eq_of_heq hp'
      refine nonempty_iso_familyCocone_taut hV ⟨Y, h⟩ L fun l => ?_
      obtain ⟨L', e, hL'⟩ := hl l
      obtain rfl := eq_of_heq (Sigma.mk.inj e).2
      exact hL'
    exact key _ (fun l => (extMember V (Y.2 l)).lift) _ (pickIndex_extPick hV ⟨⟨Y⟩, h⟩)
      fun l => isTaut_extMember V (h l)
  · have e : extPick hV ⟨Y⟩ = (exists_pick hV fun l => extMember V (Y.2 l)).choose := dif_neg h
    rw [e]
    exact (exists_pick hV fun l => extMember V (Y.2 l)).choose_spec

include hV in
/-- The extension sends the projection of a family to a member to a projection. -/
theorem nonempty_cell_extension_inertHom
    (X : FamIn (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false)
      (fun _ => True)) (i : Fin X.1.1) :
    Nonempty (((extension hV).toFamPseudo.val X ⟨surfSingle (X.1.2 i), fun _ => X.2 i⟩).obj
      ⟨inertHom X.1 i⟩ ⟶ PrOp.Fam.Hom.proj ((extension hV).toFamPseudo.obj X) i) := by
  let I := FamPseudoOn.pickIndex (extValue V) (extPick hV) ⟨X.1⟩
  let S := FamPseudoOn.pickIndex (extValue V) (extPick hV) ⟨surfSingle (X.1.2 i)⟩
  let F : I.1 ⟶ S.1 := wideHom (inertHom X.1 i)
  let f := FamPseudoOn.step (V := V.toOn) (Large := IsLargeSurface.{w + 1, w})
    isLargeSurface_of_hom (i := I) (j := S) F
  let p : (FamPseudoOn.PickIndex.fam I) ⟶ (FamPseudoOn.PickIndex.fam S) :=
    PrOp.Fam.Hom.proj ((extension hV).toFamPseudo.obj X) i
  have hp : PrOp.Fam.Hom.index p = OperadicNerve.Fam.Hom.index (inertHom X.1 i) :=
    funext fun l => (PrOp.Fam.Hom.index_proj ((extension hV).toFamPseudo.obj X) i l).trans
      (congrFun (index_inertHom X.1 i) l).symm
  obtain ⟨iX⟩ := nonempty_iso_familyCocone hV X.1
  obtain ⟨iS⟩ := nonempty_iso_familyCocone hV (surfSingle (X.1.2 i))
  let mX := fun l => extMember V (X.1.2 l)
  let mS := fun l => extMember V ((surfSingle (X.1.2 i)).2 l)
  let a : (familyCocone mX).postcomp (PrOp.Fam.Hom.functor p) ≅
      (familyCocone mS).precomp (inertHom X.1 i) :=
    piIso₁ (postcompComp _ _ _ ≪≫ whiskerIso (Ψ := Pi.eval (fun l => (valueFam mX).cat l) i) _
          (NatIso.ofComponents (fun _ => Iso.refl _)
            fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) ≪≫
        piEval _ i ≪≫ (precompMapIso (familySingleIso mS) (inertHom X.1 i)).symm ≪≫
        postcompPrecomp _ _ _)
  let b : V.famCocone' (I.2.2.col.postcomp (PrOp.Fam.Hom.functor p)) ≅
      V.famCocone' (S.2.2.col.precomp F) :=
    postcompMapIso iX _ ≪≫ a ≪≫ (precompMapIso iS (inertHom X.1 i)).symm
  obtain ⟨θ, -, -⟩ := I.2.2.existsUnique (FamPseudoOn.PickIndex.fam S) _
    (FamPseudoOn.isAdmissible_index (fun {_ _} => isLargeSurface_of_hom) F) f.hom p f.index_hom hp
    (f.iso ≪≫ (wideIso b).symm)
  exact ⟨cellOf θ (f.index_hom.trans hp.symm)⟩
where
  piIso₁ {X : SurfFam.{w}} {E : Fin 1 → Type (w + 1)} [∀ l, Category.{w} (E l)]
      {G G' : V.diskFunctor.PathCocone X (∀ l, E l)}
      (e : G.postcomp (Pi.eval E 0) ≅ G'.postcomp (Pi.eval E 0)) : G ≅ G' :=
    piIso (fun l => if h : l = 0 then h ▸ e else absurd (Subsingleton.elim l 0) h) ≪≫
      (piIso fun _ => Iso.refl _).symm

/-- Identifications at the frames of one surface, at a family of this surface. -/
def atConstant {P : Surface.{w + 1} false → Prop}
    {W : FamPseudo k (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false) P}
    {S : Surface.{w + 1} false} {hS : P S}
    (a : ∀ (n : ℕ) (j : Fin n), (W.val ⟨⟨n, fun _ => S⟩, fun _ => hS⟩
        ⟨surfSingle S, fun _ => hS⟩).obj ⟨inertHom ⟨n, fun _ => S⟩ j⟩ ⟶
      PrOp.Fam.Hom.proj (W.obj ⟨⟨n, fun _ => S⟩, fun _ => hS⟩) j)
    (n : ℕ) (o : Fin n → Surface.{w + 1} false) (ho : ∀ l, P (o l))
    (e : o = fun _ => S) (i : Fin n) :
    (W.val ⟨⟨n, o⟩, ho⟩ ⟨surfSingle (o i), fun _ => ho i⟩).obj ⟨inertHom ⟨n, o⟩ i⟩ ⟶
      PrOp.Fam.Hom.proj (W.obj ⟨⟨n, o⟩, ho⟩) i :=
  match o, e with
  | _, rfl => a n i

/-- Identifications at the projections with given values at the frames of families of one
surface, when the data send projections to projections. -/
theorem exists_inertIso {P : Surface.{w + 1} false → Prop}
    {W : FamPseudo k (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false) P}
    {S : Surface.{w + 1} false} {M : Pr.{w, w, w + 1} k} (hS : P S) (hM : W.value S hS = M)
    (h : ∀ (X : FamIn (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false) P)
      (i : Fin X.1.1), Nonempty ((W.val X ⟨surfSingle (X.1.2 i), fun _ => X.2 i⟩).obj
        ⟨inertHom X.1 i⟩ ⟶ PrOp.Fam.Hom.proj (W.obj X) i))
    (a : ∀ (n : ℕ) (j : Fin n),
      (Frame.val (⟨n, fun _ => S, fun _ => hS, fun _ => M, fun _ => hM⟩ : W.Frame)
          (Frame.member ⟨n, fun _ => S, fun _ => hS, fun _ => M, fun _ => hM⟩ j)).obj
        ⟨inertHom ⟨n, fun _ => S⟩ j⟩ ⟶
          PrOp.Fam.Hom.proj (PrOp.Fam.of fun _ : Fin n => M) j) :
    ∃ ι : W.InertIso, ∀ (n : ℕ) (j : Fin n),
      Reading.projIso ι (⟨n, fun _ => S, fun _ => hS, fun _ => M, fun _ => hM⟩ : W.Frame) j =
        a n j := by
  subst hM
  classical
  refine ⟨fun X i => if e : X.1.2 = fun _ => S then
      atConstant (hS := hS) a X.1.1 X.1.2 X.2 e i else (h X i).some,
    fun n j => ?_⟩
  change dite ((fun _ : Fin n => S) = fun _ => S) _ _ = _
  exact (dif_pos rfl).trans rfl

end FamPseudo

end FactorizationHomology.Bridge

end
