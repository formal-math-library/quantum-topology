/-
The shift of a disc between two sites glued to a third object.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.AttachSites

/-!
# Shifts from morphisms and paths

Two sites glued to a target, with a path that carries a disc attached to the second to a disc
attached to the first, give a bifunctor with a natural shift.

* `DiskFunctor.ShiftSite`: the morphisms and the path; `ShiftSite.bifunctor`, `ShiftSite.shift`.
* `ShiftSite.shift_natural`: the shift is natural in its three arguments.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor

universe v u vC uC

open Elements

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{v, u} hC P} {D : F.DiscOperations}

/-- Two sites glued to a target, with the path of the shift. -/
structure ShiftSite (O N : AttachSite D) where
  /-- The target. -/
  target : {D : C // P D}
  /-- The two objects. -/
  both : {D : C // P D}
  /-- They stand for pairs. -/
  pairBoth : F.Pairing O.base N.base both
  /-- The gluing. -/
  glue : both.1 ⟶ target.1
  /-- The two objects and a disc. -/
  source : {D : C // P D}
  /-- They stand for the first object beside a disc, and the second. -/
  split : F.Pairing O.withDisc N.base source
  /-- The disc attached to the first object. -/
  outMap : source.1 ⟶ both.1
  outMap_fst : outMap ≫ pairBoth.fst = split.fst ≫ O.attach
  outMap_snd : outMap ≫ pairBoth.snd = split.snd
  /-- The second object beside the disc. -/
  inDisc : source.1 ⟶ N.withDisc.1
  inDisc_fst : inDisc ≫ N.pair.fst = split.snd
  inDisc_snd : inDisc ≫ N.pair.snd = split.fst ≫ O.pair.snd
  /-- The disc attached to the second object. -/
  inMap : source.1 ⟶ both.1
  inMap_fst : inMap ≫ pairBoth.fst = split.fst ≫ O.pair.fst
  inMap_snd : inMap ≫ pairBoth.snd = inDisc ≫ N.attach
  /-- The disc moves from the second object to the first. -/
  shiftPath : Path (inMap ≫ glue) (outMap ≫ glue)

namespace ShiftSite

variable {O N : AttachSite D} (G : ShiftSite O N)

/-- The bifunctor of the gluing. -/
abbrev bifunctor : F.obj O.base ⥤ F.obj N.base ⥤ F.obj G.target :=
  G.pairBoth.along G.glue

variable (x : F.obj O.base) (a : F.obj D.disc) (m : F.obj N.base)

/-- Two objects glued, as a morphism of elements. -/
abbrev toTarget : G.pairBoth.pt x m ⟶ ⟨G.target, (G.bifunctor.obj x).obj m⟩ :=
  G.pairBoth.toAlong x m G.glue

/-- The two objects and a disc. -/
abbrev sourcePt : F.Elements :=
  G.split.pt (O.pair.value.obj (x, a)) m

/-- The disc beside the first object. -/
abbrev outPart : G.sourcePt x a m ⟶ O.pair.pt x a :=
  G.split.proj₁ _ m

/-- The disc attached to the first object. -/
def outMor : G.sourcePt x a m ⟶ G.pairBoth.pt ((O.act.obj a).obj x) m :=
  G.pairBoth.toPair _ m (G.outPart x a m ≫ O.toAct x a) (G.split.proj₂ _ m) G.outMap G.outMap_fst
    G.outMap_snd

/-- The disc beside the second object. -/
def inDiscMor : G.sourcePt x a m ⟶ N.pair.pt m a :=
  N.pair.toPair m a (G.split.proj₂ _ m) (G.outPart x a m ≫ O.pair.proj₂ x a) G.inDisc G.inDisc_fst
    G.inDisc_snd

/-- The disc attached to the second object. -/
def inMor : G.sourcePt x a m ⟶ G.pairBoth.pt x ((N.act.obj a).obj m) :=
  G.pairBoth.toPair x _ (G.outPart x a m ≫ O.pair.proj₁ x a) (G.inDiscMor x a m ≫ N.toAct m a)
    G.inMap G.inMap_fst G.inMap_snd

instance isIso_outMor : IsIso (Hom.fibre (G.outMor x a m)) :=
  G.pairBoth.isIso_toPair _ _ _ _ _ _ _

instance isIso_inDiscMor : IsIso (Hom.fibre (G.inDiscMor x a m)) :=
  N.pair.isIso_toPair _ _ _ _ _ _ _

instance isIso_inMor : IsIso (Hom.fibre (G.inMor x a m)) :=
  G.pairBoth.isIso_toPair _ _ _ _ _ _ _

@[reassoc (attr := simp)]
theorem outMor_proj₁ :
    G.outMor x a m ≫ G.pairBoth.proj₁ _ m = G.outPart x a m ≫ O.toAct x a :=
  G.pairBoth.toPair_proj₁ _ _ _ _ _ _ _

@[reassoc (attr := simp)]
theorem outMor_proj₂ : G.outMor x a m ≫ G.pairBoth.proj₂ _ m = G.split.proj₂ _ m :=
  G.pairBoth.toPair_proj₂ _ _ _ _ _ _ _

@[reassoc (attr := simp)]
theorem inDiscMor_proj₁ : G.inDiscMor x a m ≫ N.pair.proj₁ m a = G.split.proj₂ _ m :=
  N.pair.toPair_proj₁ _ _ _ _ _ _ _

@[reassoc (attr := simp)]
theorem inDiscMor_proj₂ :
    G.inDiscMor x a m ≫ N.pair.proj₂ m a = G.outPart x a m ≫ O.pair.proj₂ x a :=
  N.pair.toPair_proj₂ _ _ _ _ _ _ _

@[reassoc (attr := simp)]
theorem inMor_proj₁ : G.inMor x a m ≫ G.pairBoth.proj₁ x _ = G.outPart x a m ≫ O.pair.proj₁ x a :=
  G.pairBoth.toPair_proj₁ _ _ _ _ _ _ _

@[reassoc (attr := simp)]
theorem inMor_proj₂ :
    G.inMor x a m ≫ G.pairBoth.proj₂ x _ = G.inDiscMor x a m ≫ N.toAct m a :=
  G.pairBoth.toPair_proj₂ _ _ _ _ _ _ _

/-- The shift of a disc. -/
def shift : (G.bifunctor.obj x).obj ((N.act.obj a).obj m) ≅
    (G.bifunctor.obj ((O.act.obj a).obj x)).obj m :=
  pathCompare (G.inMor x a m ≫ G.toTarget x _) (G.outMor x a m ≫ G.toTarget _ m) G.shiftPath

/-- The shift is the comparison along its path after any morphism to the source. -/
theorem shift_hom_eq {W : F.Elements} (l : W ⟶ G.sourcePt x a m) [IsIso (Hom.fibre l)]
    (γ : Path (Hom.base ((l ≫ G.inMor x a m) ≫ G.pairBoth.toAlong x _ G.glue))
      (Hom.base (Y := ⟨G.target, (G.bifunctor.obj ((O.act.obj a).obj x)).obj m⟩)
        ((l ≫ G.outMor x a m) ≫ G.pairBoth.toAlong _ m G.glue)))
    (ht : ∀ t, γ t = Hom.base l ≫ G.shiftPath t) :
    (pathCompare ((l ≫ G.inMor x a m) ≫ G.pairBoth.toAlong x _ G.glue)
      ((l ≫ G.outMor x a m) ≫ G.pairBoth.toAlong _ m G.glue) γ).hom = (G.shift x a m).hom :=
  congrArg Iso.hom (pathCompare_precomp (m := G.inMor x a m ≫ G.toTarget x _)
    (m' := G.outMor x a m ≫ G.toTarget _ m) l γ G.shiftPath (Category.assoc _ _ _)
    (Category.assoc _ _ _) ht)

variable {x a m} {x' : F.obj O.base} {a' : F.obj D.disc} {m' : F.obj N.base} (f : x ⟶ x')
  (h : a ⟶ a') (g : m ⟶ m')

/-- A map of two objects and a disc. -/
abbrev sourceMap : G.sourcePt x a m ⟶ G.sourcePt x' a' m' :=
  G.split.liftMap (O.pair.value.map (show (x, a) ⟶ (x', a') from (f, h))) g

/-- A map attached to the first object. -/
abbrev outAct : (O.act.obj a).obj x ⟶ (O.act.obj a').obj x' :=
  (F.app O.attach).map (O.pair.value.map (show (x, a) ⟶ (x', a') from (f, h)))

/-- A map attached to the second object. -/
abbrev inAct : (N.act.obj a).obj m ⟶ (N.act.obj a').obj m' :=
  (F.app N.attach).map (N.pair.value.map (show (m, a) ⟶ (m', a') from (g, h)))

theorem outAct_id : outAct (O := O) (𝟙 x) (𝟙 a) = 𝟙 ((O.act.obj a).obj x) :=
  ((F.app O.attach).congr_map (O.pair.value.map_id (x, a))).trans
    ((F.app O.attach).map_id _)

theorem inAct_id : inAct (N := N) (𝟙 a) (𝟙 m) = 𝟙 ((N.act.obj a).obj m) :=
  ((F.app N.attach).congr_map (N.pair.value.map_id (m, a))).trans
    ((F.app N.attach).map_id _)

/-- A map of two objects, glued. -/
theorem liftMap_toTarget {y y' : F.obj O.base} {n n' : F.obj N.base} (p : y ⟶ y') (q : n ⟶ n') :
    G.pairBoth.liftMap p q ≫ G.toTarget y' n' =
      G.toTarget y n ≫ lift ((G.bifunctor.map p).app n ≫ (G.bifunctor.obj y').map q) := by
  refine (G.pairBoth.liftMap_toAlong G.glue p q).trans (congrArg
    (fun φ : (G.bifunctor.obj y).obj n ⟶ (G.bifunctor.obj y').obj n' => G.toTarget y n ≫ lift φ)
    ?_)
  exact G.pairBoth.map_value_eq G.glue p q

theorem sourceMap_outMor :
    G.sourceMap f h g ≫ G.outMor x' a' m' =
      G.outMor x a m ≫ G.pairBoth.liftMap (outAct (O := O) f h) g := by
  refine (G.pairBoth.isPairing _ _).hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, outMor_proj₁, Pairing.liftMap_proj₁, outMor_proj₁_assoc]
    exact (G.split.liftMap_proj₁_assoc _ _ _).trans
      (congrArg (G.split.proj₁ _ m ≫ ·) (O.pair.liftMap_toAlong O.attach f h))
  · rw [Category.assoc, Category.assoc, outMor_proj₂, Pairing.liftMap_proj₂, Pairing.liftMap_proj₂,
      outMor_proj₂_assoc]

theorem sourceMap_inDiscMor :
    G.sourceMap f h g ≫ G.inDiscMor x' a' m' = G.inDiscMor x a m ≫ N.pair.liftMap g h := by
  refine (N.pair.isPairing _ _).hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, inDiscMor_proj₁, Pairing.liftMap_proj₁,
      inDiscMor_proj₁_assoc]
    exact G.split.liftMap_proj₂ _ _
  · rw [Category.assoc, Category.assoc, inDiscMor_proj₂, Pairing.liftMap_proj₂,
      inDiscMor_proj₂_assoc]
    exact (G.split.liftMap_proj₁_assoc _ _ _).trans
      (congrArg (G.split.proj₁ _ m ≫ ·) (O.pair.liftMap_proj₂ f h))

theorem sourceMap_inMor :
    G.sourceMap f h g ≫ G.inMor x' a' m' =
      G.inMor x a m ≫ G.pairBoth.liftMap f (inAct (N := N) h g) := by
  refine (G.pairBoth.isPairing _ _).hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, inMor_proj₁, Pairing.liftMap_proj₁, inMor_proj₁_assoc]
    exact (G.split.liftMap_proj₁_assoc _ _ _).trans
      (congrArg (G.split.proj₁ _ m ≫ ·) (O.pair.liftMap_proj₁ f h))
  · rw [Category.assoc, Category.assoc, inMor_proj₂, Pairing.liftMap_proj₂, inMor_proj₂_assoc,
      ← Category.assoc, sourceMap_inDiscMor, Category.assoc]
    exact congrArg (G.inDiscMor x a m ≫ ·) (N.pair.liftMap_toAlong N.attach g h)

/-- The shift is natural in its three arguments. -/
theorem shift_natural :
    ((G.bifunctor.map f).app ((N.act.obj a).obj m) ≫
        (G.bifunctor.obj x').map (inAct (N := N) h g)) ≫ (G.shift x' a' m').hom =
      (G.shift x a m).hom ≫ (G.bifunctor.map (outAct (O := O) f h)).app m ≫
        (G.bifunctor.obj ((O.act.obj a').obj x')).map g := by
  refine (pathCompare_natural (n := G.inMor x a m ≫ G.toTarget x _)
    (n' := G.outMor x a m ≫ G.toTarget _ m) (m := G.inMor x' a' m' ≫ G.toTarget x' _)
    (m' := G.outMor x' a' m' ≫ G.toTarget _ m') (G.sourceMap f h g) G.shiftPath G.shiftPath
    ?_ ?_ fun t => ?_).symm
  · rw [← Category.assoc, sourceMap_inMor, Category.assoc, Category.assoc, G.liftMap_toTarget]
  · rw [← Category.assoc, sourceMap_outMor, Category.assoc, Category.assoc, G.liftMap_toTarget]
  · exact (Category.id_comp _).symm

end ShiftSite

end FactorizationHomology.Bridge.DiskFunctor

end
