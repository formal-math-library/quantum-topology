/-
Cocones at families of small marked surfaces as cocones of several variables.
-/
import Canon.Bridge.Proofs.FactorizationHomology.MultilinearColimit.ProductCocones
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedMember

/-!
# Cocones on tuples

At a family of small marked surfaces the tuples of unions of marked discs act coordinate by
coordinate, so a cocone at the family gives a cocone of several variables on the diagrams of the
members.

* `FamPseudoOn.tupleShift`, `tupleShift_comp`: the action of a tuple of inclusions.
* `FamPseudoOn.tupleCocone`: the cocone of several variables.
* `FamPseudoOn.memberLeg`, `memberLeg_natural`: the legs of the cocone of a member at the tuples.
-/

open CategoryTheory InfinityCat InfinityCat.OperadicNerve Set
open scoped CategoryTheory.Pseudofunctor.StrongTrans

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open PrTensor PrTensor.PrOp.Fam

variable {X : coveringClass.{w + 1}.Wide} [∀ j, Small.{w} (memberSurface X j).marked.surface]

/-- The unions of marked discs of a member. -/
abbrev MemberDiscs (X : coveringClass.{w + 1}.Wide)
    [∀ j, Small.{w} (memberSurface X j).marked.surface] (j : Fin X.fam.1) : Type w :=
  MarkedDiscs (X := memberSurface X j) (FamPseudoOn.markedCopy (memberSurface X j))

/-- The small copies of the members. -/
abbrev memberCopies (X : coveringClass.{w + 1}.Wide)
    [∀ j, Small.{w} (memberSurface X j).marked.surface] (j : Fin X.fam.1) :=
  FamPseudoOn.markedCopy (memberSurface X j)

/-- The morphism of tuples of a tuple of inclusions. -/
def tupleMap {t l : ∀ j, MemberDiscs X j} (f : ∀ j, t j ⟶ l j) :
    (tupleObj (e := memberCopies X) t).1 ⟶ (tupleObj (e := memberCopies X) l).1 :=
  (exists_tupleHom (e := memberCopies X) fun j => leOfHom (f j)).choose

theorem tupleMap_incl {t l : ∀ j, MemberDiscs X j} (f : ∀ j, t j ⟶ l j) :
    tupleMap f ≫ tupleIncl (e := memberCopies X) l = tupleIncl t :=
  (exists_tupleHom (e := memberCopies X) fun j => leOfHom (f j)).choose_spec

theorem tupleMap_comp {t l u : ∀ j, MemberDiscs X j} (f : ∀ j, t j ⟶ l j) (g : ∀ j, l j ⟶ u j) :
    tupleMap f ≫ tupleMap g = tupleMap fun j => f j ≫ g j := by
  have := mono_tupleIncl (e := memberCopies X) u
  rw [← cancel_mono (tupleIncl (e := memberCopies X) u), Category.assoc, tupleMap_incl,
    tupleMap_incl, tupleMap_incl]

/-- Keeping a member after the inclusion of a tuple. -/
theorem tupleIncl_inertTo (t : ∀ j, MemberDiscs X j) (j : Fin X.fam.1) :
    tupleIncl (e := memberCopies X) t ≫ inertTo X j =
      inertTo (tupleObj (e := memberCopies X) t).1 j ≫
        coveredSingle.map ((FamPseudoOn.markedReps (memberSurface X j)).incl (t j)) :=
  comp_inertTo _ (congrFun (index_tupleIncl t) j)
    (fun _ hl => Option.some_injective _ ((congrFun (index_tupleIncl t) _).symm.trans hl)) _
    (slot_tupleIncl t j _).symm

/-- Keeping a member after a morphism of tuples. -/
theorem tupleMap_inertTo {t l : ∀ j, MemberDiscs X j} (f : ∀ j, t j ⟶ l j) (j : Fin X.fam.1) :
    tupleMap f ≫ inertTo (tupleObj (e := memberCopies X) l).1 j =
      inertTo (tupleObj (e := memberCopies X) t).1 j ≫
        coveredSingle.map (FamPseudoOn.markedArrow (memberSurface X j) (f j)) := by
  have := mono_coveredSingle_map ((FamPseudoOn.markedReps (memberSurface X j)).incl (l j))
  exact (cancel_mono (coveredSingle.map
    ((FamPseudoOn.markedReps (memberSurface X j)).incl (l j)))).1 <|
    ((Category.assoc _ _ _).trans (congrArg (tupleMap f ≫ ·) (tupleIncl_inertTo l j).symm)).trans
      ((((Category.assoc _ _ _).symm.trans (congrArg (· ≫ inertTo X j) (tupleMap_incl f))).trans
        (tupleIncl_inertTo t j)).trans ((congrArg (_ ≫ ·)
          (FamPseudoOn.markedArrow_incl (memberSurface X j) (f j)).symm).trans
            (Category.assoc _ _ _).symm))

namespace FamPseudoOn

variable {k : Type w} [CommRing k]
  {V : FamPseudoOn k coveringClass.{w + 1} MarkedPointSurface.IsDiskUnion}
  (hV : V.HasMarkedProjections)

variable (V X) in
/-- The diagrams of the members. -/
abbrev memberDiagram (j : Fin X.fam.1) :=
  V.markedDiagram (memberSurface X j)

variable {t l u : ∀ j, MemberDiscs X j}

/-- A coordinate of a morphism of tuples. -/
abbrev tupleCoord (f : ∀ j, t j ⟶ l j) (j : Fin X.fam.1) :=
  memberCoord hV (D := tupleObj (e := memberCopies X) t) (D' := tupleObj (e := memberCopies X) l)
    (tupleMap f) (markedArrow (memberSurface X j) (f j)) (tupleMap_inertTo f j)

/-- A morphism of tuples acts coordinate by coordinate. -/
def tupleShift (f : ∀ j, t j ⟶ l j) :
    (V.diskFunctor.map (tupleObj (e := memberCopies X) t)
        (tupleObj (e := memberCopies X) l)).obj ⟨tupleMap f⟩ ≅
      pushPi (memberDiagram X V) f :=
  NatIso.ofComponents (fun x => Pi.isoMk fun j => (tupleCoord hV f j).app x)
    fun u => funext fun j => (tupleCoord hV f j).hom.naturality u

theorem tupleShift_comp (f : ∀ j, t j ⟶ l j) (g : ∀ j, l j ⟶ u j)
    (x : (V.obj (tupleObj (e := memberCopies X) t)).total) :
    (V.diskFunctor.mapComp (tupleMap f) (tupleMap g) _ (tupleMap_comp f g)).hom.app x ≫
        (tupleShift hV g).hom.app _ ≫
          (pushPi (memberDiagram X V) g).map ((tupleShift hV f).hom.app x) =
      (tupleShift hV fun j => f j ≫ g j).hom.app x ≫
        fun j => (pushComp (memberDiagram X V j) (f j) (g j)).hom.app (x j) :=
  funext fun j => memberCoord_comp hV (tupleMap f) (tupleMap g) _ (tupleMap_comp f g)
    (markedArrow (memberSurface X j) (f j)) (markedArrow (memberSurface X j) (g j))
    (markedArrow (memberSurface X j) (f j ≫ g j))
    (DiskFunctor.LinearStructure.arrow_comp _ _ _ _) (tupleMap_inertTo f j) (tupleMap_inertTo g j)
    (tupleMap_inertTo (fun j => f j ≫ g j) j) x

variable {E : Pr.{w, w, w + 1} k} (H : V.diskFunctor.SliceCocone X E.carrier)

/-- The comparison of a cocone at a tuple of inclusions. -/
def tupleIso (f : ∀ j, t j ⟶ l j) :
    pushPi (memberDiagram X V) f ⋙
        H.leg (tupleObj (e := memberCopies X) l) (tupleIncl l) ≅
      H.leg (tupleObj (e := memberCopies X) t) (tupleIncl t) :=
  Functor.isoWhiskerRight (tupleShift hV f).symm _ ≪≫
    (H.cell (tupleMap f) _ _ (tupleMap_incl f)).symm

theorem tupleIso_comp (f : ∀ j, t j ⟶ l j) (g : ∀ j, l j ⟶ u j)
    (x : (V.obj (tupleObj (e := memberCopies X) t)).total) :
    (tupleIso hV H fun j => f j ≫ g j).hom.app x =
      (H.leg (tupleObj (e := memberCopies X) u) (tupleIncl u)).map
          (fun j => (pushComp (memberDiagram X V j) (f j) (g j)).hom.app (x j)) ≫
        (tupleIso hV H g).hom.app ((pushPi (memberDiagram X V) f).obj x) ≫
          (tupleIso hV H f).hom.app x :=
  iso_paste (H.leg (tupleObj (e := memberCopies X) u) (tupleIncl u))
    ((tupleShift hV fun j => f j ≫ g j).app x) ((tupleShift hV g).app _)
    ((tupleShift hV g).app ((pushPi (memberDiagram X V) f).obj x))
    ((H.cell (tupleMap f) _ _ (tupleMap_incl f)).app x)
    ((H.cell (tupleMap g) _ _ (tupleMap_incl g)).app _)
    ((H.cell (tupleMap fun j => f j ≫ g j) _ _ (tupleMap_incl _)).app x)
    (tupleShift_comp hV f g x)
    ((pushPi (memberDiagram X V) g).mapIso ((tupleShift hV f).app x)).hom_inv_id
    ((tupleShift hV g).inv.naturality ((tupleShift hV f).inv.app x))
    ((H.cell (tupleMap g) _ _ (tupleMap_incl g)).inv.naturality ((tupleShift hV f).inv.app x))
    (H.cell_comp (tupleMap f) (tupleMap g) _ _ _ _ (tupleMap_comp f g) (tupleMap_incl g)
      (tupleMap_incl f) (tupleMap_incl _) x)
where
  iso_paste {A A' : Type (w + 1)} [Category.{w} A] [Category.{w} A'] (G : A ⥤ A')
      {c p ga gp ma q : A} {s la lp : A'} (Tc : c ≅ p) (Tga : ga ≅ ma) (Tgp : gp ≅ q)
      (cf : s ≅ la) (cga : la ≅ G.obj ga) (cc : s ≅ G.obj c) {mc : c ⟶ ga} {pc : p ⟶ q}
      {mv : q ⟶ ma} {mv' : ma ⟶ q} {av : gp ⟶ ga} {kp : G.obj gp ⟶ lp} {lv : lp ⟶ la}
      (h₁ : mc ≫ Tga.hom ≫ mv' = Tc.hom ≫ pc) (hv : mv' ≫ mv = 𝟙 ma)
      (h₄ : mv ≫ Tga.inv = Tgp.inv ≫ av) (h₃ : G.map av ≫ cga.inv = kp ≫ lv)
      (h₂ : cf.hom ≫ cga.hom = cc.hom ≫ G.map mc) :
      G.map Tc.inv ≫ cc.inv = G.map pc ≫ (G.map Tgp.inv ≫ kp) ≫ lv ≫ cf.inv := by
    have key : pc ≫ Tgp.inv ≫ av = Tc.inv ≫ mc := by
      rw [← h₄, ← cancel_epi Tc.hom, ← reassoc_of% h₁, reassoc_of% hv]
      simp
    have hc : cc.inv = G.map mc ≫ cga.inv ≫ cf.inv := by
      rw [← cancel_epi cc.hom, cc.hom_inv_id, ← reassoc_of% h₂]
      simp
    rw [hc, Category.assoc, ← reassoc_of% h₃, ← G.map_comp_assoc,
      ← G.map_comp_assoc, ← G.map_comp_assoc]
    simp only [Category.assoc]
    rw [key]

theorem tupleIso_id (t : ∀ j, MemberDiscs X j)
    (x : (V.obj (tupleObj (e := memberCopies X) t)).total) :
    (tupleIso hV H fun j => 𝟙 (t j)).hom.app x =
      (H.leg (tupleObj (e := memberCopies X) t) (tupleIncl t)).map
        fun j => (pushId (memberDiagram X V j) (t j)).hom.app (x j) := by
  have hm : (fun j => (pushComp (memberDiagram X V j) (𝟙 (t j)) (𝟙 (t j))).hom.app (x j)) ≫
      (pushPi (memberDiagram X V) fun j => 𝟙 (t j)).map
        (fun j => (pushId (memberDiagram X V j) (t j)).hom.app (x j)) = 𝟙 _ :=
    funext fun j => DiskFunctor.LinearStructure.mapId_comp_of_eq (F := V.discsFunctor)
      (D' := (markedReps (memberSurface X j)).obj (t j))
      (DiskFunctor.LinearStructure.arrow_refl (markedReps (memberSurface X j))
        (markedDiscs_le_iff (markedCopy (memberSurface X j))) (t j))
      (markedArrow (memberSurface X j) (𝟙 (t j)))
      (DiskFunctor.LinearStructure.arrow_comp _ _ _ _) (x j)
  exact id_paste (tupleIso hV H fun j => 𝟙 (t j))
    (fun j => (pushId (memberDiagram X V j) (t j)).hom.app (x j))
    (fun j => (pushComp (memberDiagram X V j) (𝟙 (t j)) (𝟙 (t j))).hom.app (x j))
    (tupleIso_comp hV H (fun j => 𝟙 (t j)) (fun j => 𝟙 (t j)) x) hm
where
  id_paste {A A' : Type (w + 1)} [Category.{w} A] [Category.{w} A'] {G : A ⥤ A'} {P : A ⥤ A}
      (θ : P ⋙ G ≅ G) {x : A} (u : P.obj x ⟶ x) (pc : P.obj x ⟶ P.obj (P.obj x))
      (h : θ.hom.app x = G.map pc ≫ θ.hom.app (P.obj x) ≫ θ.hom.app x)
      (hp : pc ≫ P.map u = 𝟙 _) : θ.hom.app x = G.map u := by
    have hn : G.map (P.map u) ≫ θ.hom.app x = θ.hom.app (P.obj x) ≫ G.map u := θ.hom.naturality u
    have h' : G.map pc ≫ θ.hom.app (P.obj x) = 𝟙 _ := by
      rw [← cancel_mono (θ.hom.app x), Category.assoc, Category.id_comp]
      exact h.symm
    calc θ.hom.app x = G.map pc ≫ G.map (P.map u) ≫ θ.hom.app x := by
          rw [← G.map_comp_assoc, hp, G.map_id, Category.id_comp]
      _ = G.map u := by rw [hn, reassoc_of% h']

/-- A cocone at a family of small marked surfaces as a cocone of several variables. -/
def tupleCocone : MultiCocone (memberDiagram X V) E where
  app t := H.leg (tupleObj (e := memberCopies X) t) (tupleIncl t)
  iso f := tupleIso hV H f
  iso_id t x := tupleIso_id hV H t x
  iso_comp f g x := tupleIso_comp hV H f g x

/-- The leg at a tuple of the cocone of a member. -/
def memberLeg {j : Fin X.fam.1} (m : V.MarkedMember (memberSurface X j))
    (t : ∀ j, MemberDiscs X j) :
    m.lift.cocone.leg (tupleObj (e := memberCopies X) t) (tupleIncl t ≫ inertTo X j) ≅
      Pi.eval (fun i => (V.obj (tupleObj (e := memberCopies X) t)).cat i) j ⋙
        ((m.chart).σ.app ⟨t j⟩).functor :=
  V.diskFunctor.coordinateLeg (markedProjIso hV (tupleObj (e := memberCopies X) t) j)
    m.lift.cocone ((m.chart).iso (t j)) _ (tupleIncl_inertTo t j).symm

theorem memberLeg_natural {j : Fin X.fam.1} (m : V.MarkedMember (memberSurface X j))
    (f : ∀ j, t j ⟶ l j) (x : (V.obj (tupleObj (e := memberCopies X) t)).total) :
    (m.lift.cocone.cell (tupleMap f) (tupleIncl l ≫ inertTo X j) (tupleIncl t ≫ inertTo X j)
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ inertTo X j) (tupleMap_incl f)))).hom.app x ≫
        (memberLeg hV m l).hom.app _ ≫
          ((m.chart).σ.app ⟨l j⟩).functor.map ((tupleShift hV f).hom.app x j) =
      (memberLeg hV m t).hom.app x ≫ (natIso (m.chart).σ (f j)).inv.app (x j) :=
  V.diskFunctor.coordinateLeg_natural (discEval_comp_incl _) _ _ m.lift.cocone
    ((m.chart).iso (t j)) ((m.chart).iso (l j)) (tupleMap f) _ (tupleMap_inertTo f j) _ _
    (tupleIncl_inertTo t j).symm (tupleIncl_inertTo l j).symm _
    (markedArrow_incl (memberSurface X j) (f j)) (natIso (m.chart).σ (f j)).inv
    (fun z => (m.chart).iso_natural (f j) z) x

end FamPseudoOn

end FactorizationHomology.Bridge

end
