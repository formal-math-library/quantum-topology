/-
The shift of a disc seen at moved morphisms.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.ShiftSites

/-!
# The shift at moved morphisms

When the two morphisms of a shift are moved along paths of the maps below them, the comparison of
the moved morphisms along a path in the homotopy class of the shift conjugated is the shift.

* `DiskFunctor.Elements.pathCompare_move`: comparisons of moved morphisms.
* `DiskFunctor.ShiftSite.move_inMor_proj₁`, `move_outMor_proj₂` and the others: the parts.
* `DiskFunctor.ShiftSite.pathCompare_moved`: the comparison, after maps of the parts.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor

universe v u vC uC

open Elements

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{v, u} hC P}

namespace Elements

variable {W : F.Elements} {X : {D : C // P D}} {a b : F.obj X}

/-- Moved morphisms compare as the morphisms do along the conjugated path. -/
theorem pathCompare_move (n : W ⟶ ⟨X, a⟩) (n' : W ⟶ ⟨X, b⟩) [IsIso (Hom.fibre (Y := ⟨X, a⟩) n)]
    [IsIso (Hom.fibre (Y := ⟨X, b⟩) n')] {g g' : W.base.1 ⟶ X.1}
    (δ : Path (Hom.base (Y := ⟨X, a⟩) n) g) (δ' : Path (Hom.base (Y := ⟨X, b⟩) n') g')
    (γ : Path (Hom.base (Y := ⟨X, a⟩) n) (Hom.base (Y := ⟨X, b⟩) n')) (γ' : Path g g')
    [IsIso (Hom.fibre (Y := ⟨X, a⟩) (move n δ))] [IsIso (Hom.fibre (Y := ⟨X, b⟩) (move n' δ'))]
    (h : (δ.trans γ').Homotopic (γ.trans δ')) :
    (pathCompare (move n δ) (move n' δ') γ').hom = (pathCompare n n' γ).hom := by
  refine pathCompare_eq (n := move n δ) (n' := move n' δ') γ' ?_
  exact (congrArg (· ≫ lift _) ((move_trans n δ γ').trans
    ((move_congr n h).trans (move_trans n γ δ').symm))).trans (aux γ δ')
where
  /-- The moved comparison. -/
  aux {n : W ⟶ ⟨X, a⟩} {n' : W ⟶ ⟨X, b⟩} [IsIso (Hom.fibre (Y := ⟨X, a⟩) n)]
      [IsIso (Hom.fibre (Y := ⟨X, b⟩) n')] {g' : W.base.1 ⟶ X.1}
      (γ : Path (Hom.base (Y := ⟨X, a⟩) n) (Hom.base (Y := ⟨X, b⟩) n'))
      (δ' : Path (Hom.base (Y := ⟨X, b⟩) n') g') :
      move (move n γ) δ' ≫ lift (pathCompare n n' γ).hom = move n' δ' :=
    (move_comp (move n γ) (lift _) δ').trans (move_ext (move_comp_lift_pathCompare γ) _ δ'
      fun t => (pathPostcomp_apply hC _ _ _ _ t).trans (Category.comp_id _))

end Elements

namespace ShiftSite

variable {D : F.DiscOperations} {O N : AttachSite D} (G : ShiftSite O N) {x : F.obj O.base}
  {a : F.obj D.disc} {m : F.obj N.base}

section In

variable {b : G.source.1 ⟶ G.both.1} (γ : Path G.inMap b)

/-- The moved disc beside the second object leaves the first object. -/
theorem move_inMor_proj₁ (h : ∀ t, γ t ≫ G.pairBoth.fst = G.inMap ≫ G.pairBoth.fst) :
    move (G.inMor x a m) γ ≫ G.pairBoth.proj₁ x _ = G.outPart x a m ≫ O.pair.proj₁ x a :=
  (move_comp _ _ γ).trans ((move_eq_self _ _ fun t =>
    (pathPostcomp_apply hC _ _ _ _ t).trans (h t)).trans (G.inMor_proj₁ x a m))

/-- The moved disc beside the second object moves the attachment. -/
theorem move_inMor_proj₂ {c : N.withDisc.1 ⟶ N.base.1} (Γ : Path N.attach c)
    (h : ∀ t, γ t ≫ G.pairBoth.snd = G.inDisc ≫ Γ t) :
    move (G.inMor x a m) γ ≫ G.pairBoth.proj₂ x _ = G.inDiscMor x a m ≫ move (N.toAct m a) Γ :=
  move_comp_of_eq (G.pairBoth.proj₂ x _) (G.inDiscMor x a m) (G.inMor_proj₂ x a m) γ Γ h

end In

section Out

variable {b : G.source.1 ⟶ G.both.1} (γ : Path G.outMap b)

/-- The moved disc beside the first object moves the attachment. -/
theorem move_outMor_proj₁ {c : O.withDisc.1 ⟶ O.base.1} (Γ : Path O.attach c)
    (h : ∀ t, γ t ≫ G.pairBoth.fst = G.split.fst ≫ Γ t) :
    move (G.outMor x a m) γ ≫ G.pairBoth.proj₁ _ m = G.outPart x a m ≫ move (O.toAct x a) Γ :=
  move_comp_of_eq (G.pairBoth.proj₁ _ m) (G.outPart x a m) (G.outMor_proj₁ x a m) γ Γ h

/-- The moved disc beside the first object leaves the second object. -/
theorem move_outMor_proj₂ (h : ∀ t, γ t ≫ G.pairBoth.snd = G.outMap ≫ G.pairBoth.snd) :
    move (G.outMor x a m) γ ≫ G.pairBoth.proj₂ _ m = G.split.proj₂ _ m :=
  (move_comp _ _ γ).trans ((move_eq_self _ _ fun t =>
    (pathPostcomp_apply hC _ _ _ _ t).trans (h t)).trans (G.outMor_proj₂ x a m))

end Out

variable {bI bO : G.source.1 ⟶ G.both.1} (γI : Path G.inMap bI) (γO : Path G.outMap bO)

/-- **The comparison of the moved morphisms**, after maps of their parts, is the shift between
those maps. -/
theorem pathCompare_moved {zin : F.obj N.base} (φI : (N.act.obj a).obj m ⟶ zin)
    {zout : F.obj O.base}
    (φO : (O.act.obj a).obj x ⟶ zout) {nI : G.sourcePt x a m ⟶ G.pairBoth.pt x zin}
    (_iI : IsIso (Hom.fibre nI)) {nO : G.sourcePt x a m ⟶ G.pairBoth.pt zout m}
    (_iO : IsIso (Hom.fibre nO))
    (hI : nI = move (G.inMor x a m) γI ≫ G.pairBoth.liftMap (𝟙 x) φI)
    (hO : nO = move (G.outMor x a m) γO ≫ G.pairBoth.liftMap φO (𝟙 m))
    (γ : Path (Hom.base nI ≫ G.glue) (Hom.base nO ≫ G.glue))
    (γ' : Path (bI ≫ G.glue) (bO ≫ G.glue)) (ht : ∀ t, γ t = γ' t)
    (h : ((pathPostcomp hC γI G.glue rfl rfl).trans γ').Homotopic
      (G.shiftPath.trans (pathPostcomp hC γO G.glue rfl rfl))) :
    (G.bifunctor.obj x).map φI ≫
        (pathCompare (nI ≫ G.toTarget x zin) (nO ≫ G.toTarget zout m) γ).hom =
      (G.shift x a m).hom ≫ (G.bifunctor.map φO).app m := by
  have := isIso_move (G.inMor x a m) γI
  have := isIso_move (G.outMor x a m) γO
  have := isIso_move (G.inMor x a m ≫ G.toTarget x _) (pathPostcomp hC γI G.glue rfl rfl)
  have := isIso_move (G.outMor x a m ≫ G.toTarget _ m) (pathPostcomp hC γO G.glue rfl rfl)
  have eI : move (G.inMor x a m ≫ G.toTarget x _) (pathPostcomp hC γI G.glue rfl rfl) ≫
      lift ((G.bifunctor.obj x).map φI) = 𝟙 _ ≫ nI ≫ G.toTarget x zin := by
    rw [hI, Category.id_comp, Category.assoc, G.pairBoth.liftMap_id_toAlong, ← Category.assoc]
    exact congrArg (· ≫ lift _)
      (move_comp (G.inMor x a m) (G.toTarget x _) γI).symm
  have eO : move (G.outMor x a m ≫ G.toTarget _ m) (pathPostcomp hC γO G.glue rfl rfl) ≫
      lift ((G.bifunctor.map φO).app m) = 𝟙 _ ≫ nO ≫ G.toTarget zout m := by
    rw [hO, Category.id_comp, Category.assoc, G.pairBoth.liftMap_toAlong, ← Category.assoc]
    refine congrArg₂ (· ≫ ·) (move_comp (G.outMor x a m) (G.toTarget _ m) γO).symm
      (congrArg lift ?_)
    exact ((G.pairBoth.map_value_eq G.glue φO (𝟙 m)).trans ((congrArg (_ ≫ ·)
      (CategoryTheory.Functor.map_id _ m)).trans (Category.comp_id _))).symm
  have key := pathCompare_natural
    (n := move (G.inMor x a m ≫ G.toTarget x _) (pathPostcomp hC γI G.glue rfl rfl))
    (n' := move (G.outMor x a m ≫ G.toTarget _ m) (pathPostcomp hC γO G.glue rfl rfl))
    (m := nI ≫ G.toTarget x zin) (m' := nO ≫ G.toTarget zout m) (𝟙 _) γ' γ eI eO
    fun t => ((Category.id_comp _).trans (ht t)).symm
  exact key.symm.trans (congrArg (· ≫ _) (pathCompare_move (G.inMor x a m ≫ G.toTarget x _)
    (G.outMor x a m ≫ G.toTarget _ m) (pathPostcomp hC γI G.glue rfl rfl)
    (pathPostcomp hC γO G.glue rfl rfl) G.shiftPath γ' h))

end ShiftSite

end FactorizationHomology.Bridge.DiskFunctor

end
