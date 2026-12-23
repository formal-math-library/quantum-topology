/-
The shift of a puncture and a marked point glued, with discs in the category of the plane.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedMuShiftValue
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedRoundAttachments
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.OverlapShift

/-!
# The shift at a puncture, with discs in the category of the plane

A functor on a gluing of pairs and a bifunctor agree at the gluing exactly when they agree on the
bifunctor of the gluing. Such an agreement carries the shift to a shift at every object of the
value at the plane exactly when it does at the objects of the category of the plane.

* `DiskFunctor.agreementOfAlong`: the agreement at the gluing; `pairAgreement_agreementOfAlong`.
* `DiskFunctor.alongOfAgreement`: and back.
* `markedPunctureShift`: the shift.
* `discValue_iff`: shifts compared at the two kinds of discs.
-/

universe w vE uE vC uC uT

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve PrTensor PrTensor.PrOp.Fam

noncomputable section

namespace FactorizationHomology.Bridge

namespace DiskFunctor

open Elements

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{w, w + 1} hC P}
  {E : Type uE} [Category.{vE} E] {X Y Z M : {D : C // P D}} (π : F.Pairing X Y Z) {μ : Z.1 ⟶ M.1}
  {B : F.obj X ⥤ F.obj Y ⥤ E} {Ψ : F.obj M ⥤ E}

/-- The picks of a pair are its two parts. -/
theorem pairPicks_hom (x : F.obj X) (y : F.obj Y) :
    (pairPicks π rfl rfl x y).hom = π.valueIso.hom.app (x, y) :=
  Prod.ext
    (pathCompare_const _ (fun _ => rfl) ((comp_lift _ _).trans
      (congrArg (Hom.mk (X := π.pt x y) (Y := ⟨X, x⟩) π.fst) (Category.id_comp _))))
    (pathCompare_const _ (fun _ => rfl) ((comp_lift _ _).trans
      (congrArg (Hom.mk (X := π.pt x y) (Y := ⟨Y, y⟩) π.snd) (Category.id_comp _))))

/-- The bifunctor of the gluing followed by a functor, as a functor of pairs. -/
def uncurryAlongIso (μ : Z.1 ⟶ M.1) (Ψ : F.obj M ⥤ E) :
    π.value ⋙ F.app μ ⋙ Ψ ≅
      Functor.uncurry.obj (π.along μ ⋙ (Functor.whiskeringRight _ _ _).obj Ψ) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {p q} f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    change Ψ.map ((F.app μ).map (π.value.map f)) =
      Ψ.map (((π.along μ).map f.1).app p.2) ≫ Ψ.map (((π.along μ).obj q.1).map f.2)
    rw [← Functor.map_comp, ← π.map_value_eq]
    rfl

/-- **An agreement on the bifunctor of the gluing**, at the gluing. -/
def agreementOfAlong (e : π.along μ ⋙ (Functor.whiskeringRight _ _ _).obj Ψ ≅ B) :
    (F.map Z M).obj ⟨μ⟩ ⋙ Ψ ≅
      (F.app π.fst).prod' (F.app π.snd) ⋙ Functor.uncurry.obj B :=
  (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight ((F.app π.fst).prod' (F.app π.snd)).asEquivalence.unitIso
      (F.app μ ⋙ Ψ) ≪≫
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (uncurryAlongIso π μ Ψ ≪≫ Functor.uncurry.mapIso e)

/-- At a pair it is the given agreement. -/
theorem pairAgreement_agreementOfAlong
    (e : π.along μ ⋙ (Functor.whiskeringRight _ _ _).obj Ψ ≅ B) (x : F.obj X) (y : F.obj Y) :
    (pairAgreement π rfl rfl (agreementOfAlong π e) x y).hom = (e.hom.app x).app y :=
  (congrArg (· ≫ _) ((Category.id_comp _).trans (congrArg (_ ≫ ·) (Category.id_comp _)))).trans
    ((step ((F.app π.fst).prod' (F.app π.snd)).asEquivalence
      (uncurryAlongIso π μ Ψ ≪≫ Functor.uncurry.mapIso e) (x, y) (pairPicks_hom π x y)).trans
      (Category.id_comp _))
where
  /-- An agreement carried along an equivalence, read at a value. -/
  step {U : Type _} [Category U] {W : Type _} [Category W] (q : U ≌ W) {K : U ⥤ E} {L : W ⥤ E}
      (a : q.inverse ⋙ K ≅ L) (w : W) {p : q.functor.obj (q.inverse.obj w) ⟶ w}
      (hp : p = q.counitIso.hom.app w) :
      (K.map (q.unitIso.hom.app (q.inverse.obj w)) ≫
          a.hom.app (q.functor.obj (q.inverse.obj w))) ≫ L.map p = a.hom.app w := by
    subst hp
    rw [Category.assoc]
    erw [← a.hom.naturality (q.counitIso.hom.app w)]
    rw [Functor.comp_map, ← Category.assoc, ← Functor.map_comp]
    exact (congrArg (fun t => K.map t ≫ a.hom.app w) (q.unit_inverse_comp w)).trans (by simp)

/-- **An agreement at the gluing**, on the bifunctor. -/
def alongOfAgreement {fst : Z.1 ⟶ X.1} {snd : Z.1 ⟶ Y.1} (hfst : π.fst = fst) (hsnd : π.snd = snd)
    (ξ : (F.map Z M).obj ⟨μ⟩ ⋙ Ψ ≅ (F.app fst).prod' (F.app snd) ⋙ Functor.uncurry.obj B) :
    π.along μ ⋙ (Functor.whiskeringRight _ _ _).obj Ψ ≅ B :=
  NatIso.ofComponents
    (fun x => NatIso.ofComponents (fun y => pairAgreement π hfst hsnd ξ x y) fun {y y'} g => by
      simpa using pairAgreement_natural π hfst hsnd ξ (𝟙 x) g)
    fun {x x'} f => NatTrans.ext (funext fun y => by
      simpa using pairAgreement_natural π hfst hsnd ξ f (𝟙 y))

end DiskFunctor

open DiskFunctor MarkedPointSurface

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k}
  (h : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrOp.proj k) 𝔾)
  {S S' : Surface.{w + 1} false} {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)
  {A : Pr.{w, w, w + 1} k}
  (hA : readObj (markedData 𝔾) ⟨markedOne plane.{w + 1}, trivial⟩ = single A)

attribute [local instance] markedPreadditive markedLinear

variable {P₀ M₀ T₀ : Pr.{w, w, w + 1} k}
  (eO : readObj (markedData 𝔾) ⟨markedOne (unmarked S'), trivial⟩ = single P₀)
  (eN : readObj (markedData 𝔾) ⟨markedOne markedPlane.{w + 1}, trivial⟩ = single M₀)
  (eT : readObj (markedData 𝔾) ⟨markedOne (ofChart e), trivial⟩ = single T₀)

/-- **The shift at the puncture**, with discs in the category of the plane. -/
def markedPunctureShift :
    MarkedShift (punctureAttachments h hG hr hA) k
      ((markedReading 𝔾).obj ⟨markedOne (ofChart e), trivial⟩) :=
  (markedMuShift hr h hG eO eN eT).reindex (oneIncl hA) (oneEval hA)
    (eqToIso (oneEval_comp_oneIncl hA))

variable {T : Type uT} [Category.{w} T] [Preadditive T] [Linear k T]

/-- At a disc of the category of the plane the carried shift is the shift. -/
theorem shift_oneIncl (Q : MarkedShift (punctureAttachments h hG hr hA) k T)
    (P : (markedReading 𝔾).obj ⟨markedOne (unmarked S'), trivial⟩) (a : A.carrier)
    (m : (markedReading 𝔾).obj ⟨markedOne markedPlane, trivial⟩) :
    (Q.functor.obj P).map (((pointSite h hG).act.map
        ((discValueIso hA).hom.app ((oneIncl hA).obj a))).app m) ≫
          (Q.shift P ((oneEval hA).obj ((oneIncl hA).obj a)) m).hom ≫
        (Q.functor.map (((punctureSite h hG hr).act.map
          ((discValueIso hA).inv.app ((oneIncl hA).obj a))).app P)).app m =
      (Q.shift P a m).hom := by
  have hu : (oneEval hA).obj ((oneIncl hA).obj a) = a :=
    Functor.congr_obj (oneIncl_comp_oneEval hA) a
  have hd : (discValueIso hA).hom.app ((oneIncl hA).obj a) ≫ (oneIncl hA).map (eqToHom hu) =
      𝟙 _ := (comparison (oneEval_comp_oneIncl hA).symm hu).1
  have hd' : (discValueIso hA).inv.app ((oneIncl hA).obj a) = (oneIncl hA).map (eqToHom hu) :=
    (comparison (oneEval_comp_oneIncl hA).symm hu).2.symm
  have n : (Q.functor.obj P).map
        (((pointSite h hG).act.map ((oneIncl hA).map (eqToHom hu))).app m) ≫
        (Q.shift P a m).hom = (Q.shift P ((oneEval hA).obj ((oneIncl hA).obj a)) m).hom ≫
      (Q.functor.map (((punctureSite h hG hr).act.map
        ((oneIncl hA).map (eqToHom hu))).app P)).app m :=
    Q.shift_natural_middle P (eqToHom hu) m
  rw [hd']
  exact middle (Q.functor.obj P) n (mapped (pointSite h hG).act hd m)
where
  /-- The comparison at a disc of the category of the plane. -/
  comparison {C : Type (w + 1)} [Category.{w} C] {D : Type (w + 1)} [Category.{w} D] {G : C ⥤ D}
      {H : D ⥤ C} (p : 𝟭 D = H ⋙ G) {a : C} (hu : H.obj (G.obj a) = a) :
      (eqToIso p).hom.app (G.obj a) ≫ G.map (eqToHom hu) = 𝟙 _ ∧
        G.map (eqToHom hu) = (eqToIso p).inv.app (G.obj a) := by
    simp [eqToHom_map, eqToHom_app, eqToHom_trans]
  /-- A retraction carried by a functor to functors. -/
  mapped {C : Type (w + 1)} [Category.{w} C] {D : Type (w + 1)} [Category.{w} D]
      (G : C ⥤ D ⥤ D) {a a' : C} {d : a ⟶ a'} {d' : a' ⟶ a} (hd : d ≫ d' = 𝟙 a) (m : D) :
      (G.map d).app m ≫ (G.map d').app m = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← Functor.map_comp, hd, CategoryTheory.Functor.map_id, NatTrans.id_app]
  /-- A shift moved along an equality. -/
  middle {X : Type (w + 1)} [Category.{w} X] (BP : X ⥤ T) {i i' : X} {fi : i ⟶ i'}
      {fi' : i' ⟶ i} {o o' : T} {fo : o' ⟶ o} {s : BP.obj i' ⟶ o'} {s' : BP.obj i ⟶ o}
      (n : BP.map fi' ≫ s' = s ≫ fo) (hi : fi ≫ fi' = 𝟙 i) : BP.map fi ≫ s ≫ fo = s' := by
    rw [← n, ← Functor.map_comp_assoc, hi, CategoryTheory.Functor.map_id, Category.id_comp]

/-- **An agreement carries the shift at the category of the plane exactly when it does at all
objects of the value at the plane.** -/
theorem discValue_iff (Q : MarkedShift (punctureAttachments h hG hr hA) k T)
    {Ψ : (markedReading 𝔾).obj ⟨markedOne (ofChart e), trivial⟩ ⥤ T}
    (η : (markedMuSite hr h hG planesBraidPath).bifunctor ⋙
      (Functor.whiskeringRight _ _ _).obj Ψ ≅ Q.functor) :
    (∀ P a m, Ψ.map ((markedMuSite hr h hG planesBraidPath).shift P ((oneIncl hA).obj a) m).hom ≫
          (η.hom.app (((punctureSite h hG hr).act.obj ((oneIncl hA).obj a)).obj P)).app m =
        (η.hom.app P).app (((pointSite h hG).act.obj ((oneIncl hA).obj a)).obj m) ≫
          (Q.shift P a m).hom) ↔
      ∀ P x m, Ψ.map ((markedMuSite hr h hG planesBraidPath).shift P x m).hom ≫
          (η.hom.app (((punctureSite h hG hr).act.obj x).obj P)).app m =
        (η.hom.app P).app (((pointSite h hG).act.obj x).obj m) ≫
          (Q.functor.obj P).map (((pointSite h hG).act.map ((discValueIso hA).hom.app x)).app m) ≫
            (Q.shift P ((oneEval hA).obj x) m).hom ≫
              (Q.functor.map
                (((punctureSite h hG hr).act.map ((discValueIso hA).inv.app x)).app P)).app m := by
  refine ⟨fun hs P x m => ?_, fun hs P a m => ?_⟩
  · have n := (markedMuSite hr h hG planesBraidPath).shift_natural (x := P) (x' := P)
      (m := m) (m' := m) (𝟙 P) ((discValueIso hA).hom.app x) (𝟙 m)
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
      Category.comp_id] at n
    exact chain Ψ (hs P ((oneEval hA).obj x) m) n
      ((η.hom.app P).naturality (((pointSite h hG).act.map ((discValueIso hA).hom.app x)).app m))
      (congr_app (η.hom.naturality
        (((punctureSite h hG hr).act.map ((discValueIso hA).hom.app x)).app P)) m)
      (((Q.functor.mapIso (((punctureSite h hG hr).act.mapIso
        ((discValueIso hA).app x)).app P)).app m).hom_inv_id)
  · exact (hs P ((oneIncl hA).obj a) m).trans
      (congrArg (_ ≫ ·) (shift_oneIncl h hG hr hA Q P a m))
where
  /-- A shift at a comparable disc. -/
  chain {X : Type (w + 1)} [Category.{w} X] (Ψ : X ⥤ T) {u u' v v' : X} {f : u ⟶ v} {g : u ⟶ u'}
      {f' : u' ⟶ v'} {g' : v ⟶ v'} {A₀ A₁ B₀ B₁ : T} {eA : Ψ.obj u ⟶ A₀} {eA' : Ψ.obj u' ⟶ A₁}
      {eB : Ψ.obj v ⟶ B₀} {eB' : Ψ.obj v' ⟶ B₁} {s : A₁ ⟶ B₁} {dA : A₀ ⟶ A₁} {dB : B₀ ⟶ B₁}
      {dB' : B₁ ⟶ B₀} (h : Ψ.map f' ≫ eB' = eA' ≫ s) (n : g ≫ f' = f ≫ g')
      (nA : Ψ.map g ≫ eA' = eA ≫ dA) (nB : Ψ.map g' ≫ eB' = eB ≫ dB) (hd : dB ≫ dB' = 𝟙 _) :
      Ψ.map f ≫ eB = eA ≫ dA ≫ s ≫ dB' := by
    rw [← reassoc_of% nA, ← reassoc_of% h, ← Functor.map_comp_assoc, n, Functor.map_comp_assoc,
      reassoc_of% nB, hd, Category.comp_id]

end FactorizationHomology.Bridge

end
