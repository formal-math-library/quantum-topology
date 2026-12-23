/-
Coherent data on all morphisms of families, on the class of all.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pieces.Planes
import Canon.Bridge.Proofs.FactorizationHomology.Extension.PathCocone
import Canon.Bridge.Proofs.FactorizationHomology.Families.Shrink

/-!
# The class of all morphisms

* `FamPseudo.toOn`: coherent data on families as data on the class of all morphisms.
* `FamPseudo.toOn_toMap`: the maps on simplicial sets agree.
* `FamPseudo.wideCocone`, `FamPseudo.famCocone'`: cocones at a family in both descriptions,
  `FamPseudo.famWideIso`, and `FamPseudo.wideIso`, `FamPseudo.famIso` on isomorphisms.
-/

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam OperadicNerve

universe w

namespace FamPseudo

variable {k : Type w} [CommRing k] {C : Type (w + 2)} [Category.{w + 1} C]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {U : C ⥤ Type (w + 1)}
  {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2} {P : C → Prop}
  (V : FamPseudo k U hC P)

/-- The family of a family in the class of all. -/
abbrev famOf (X : (allClass U hC).In P) : FamIn U hC P :=
  ⟨X.1.fam, X.2⟩

/-- A family in the class of all. -/
abbrev wideOf (X : FamIn U hC P) : (allClass U hC).In P :=
  ⟨⟨X.1⟩, X.2⟩

/-- A morphism of families in the class of all. -/
abbrev wideHom {X Y : OperadicNerve.Fam U hC} (f : X ⟶ Y) :
    (⟨X⟩ : (allClass U hC).Wide) ⟶ ⟨Y⟩ :=
  ⟨f, trivial⟩

/-- Coherent data on families, on the class of all morphisms. -/
def toOn : FamPseudoOn k (allClass U hC) P where
  value := V.value
  val X Y := FundamentalGroupoid.map ⟨Subtype.val, continuous_induced_dom⟩ ⋙
    V.val (famOf X) (famOf Y)
  index_val {X Y} f := V.index_val (X := famOf X) (Y := famOf Y) f.1
  val_id X := V.val_id (famOf X)
  comp {X Y Z} f g := V.comp (X := famOf X) (Y := famOf Y) (Z := famOf Z) f.1 g.1
  comp_natural {X Y Z f f' g g'} α β x := by
    refine Eq.trans ?_ (V.comp_natural (X := famOf X) (Y := famOf Y) (Z := famOf Z)
      (FamClass.valClass α) (FamClass.valClass β) x)
    rw [← FamClass.valClass_homClassComp α β]
    rfl
  comp_assoc {X Y Z T} f g h x := V.comp_assoc (X := famOf X) (Y := famOf Y) (Z := famOf Z)
    (T := famOf T) f.1 g.1 h.1 x
  comp_id_left {X Y} g := V.comp_id_left (X := famOf X) (Y := famOf Y) g.1
  comp_id_right {X Y} f := V.comp_id_right (X := famOf X) (Y := famOf Y) f.1

/-- The maps on simplicial sets of the data on the class of all agree with those of the data. -/
theorem toOn_toMap {K : SSet.{w + 2}} (j : K ⟶ OperadicNerve U hC)
    (hj : ∀ (v : K _⦋0⦌) (l : Fin (OperadicNerve.family (j.app _ v)).1),
      P ((OperadicNerve.family (j.app _ v)).2 l)) :
    V.toOn.toMap j hj (fun _ => trivial) = V.toMap j hj := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun σ => ?_)
  refine congrArg OrderData.toFunctor (OrderData.ext_of_tri fun a b c hab hbc => ?_)
  let S : EnrichedFunctor SSet.{w + 1}
    (SimplicialThickening (ULift.{w + 1} (Fin (d.unop.len + 1)))) (OperadicNerve.Fam U hC) :=
      j.app _ σ
  exact tri_of_class (X := vertexFam S (mem_simplex j hj σ) a)
    (Y := vertexFam S (mem_simplex j hj σ) b) (Z := vertexFam S (mem_simplex j hj σ) c)
    (FamClass.valClass_liftClass (Q := allClass U hC) (X := ⟨S.obj ⟨a⟩⟩) (Y := ⟨S.obj ⟨c⟩⟩)
      (F := wideHom (pointHom S (CoherentNerve.edgePath a c (hab.trans hbc))))
      (G := wideHom (pointHom S (CoherentNerve.edgePath a b hab)) ≫
        wideHom (pointHom S (CoherentNerve.edgePath b c hbc)))
      (triangleClass S hab hbc))
where
  tri_of_class {X Y Z : FamIn U hC P} {f : X.1 ⟶ Y.1} {g : Y.1 ⟶ Z.1} {e : X.1 ⟶ Z.1}
      {c c' : Path.Homotopic.Quotient e (f ≫ g)} (hc : c = c') :
      (⟨_, _, _, (V.val X Y).obj ⟨f⟩, (V.val Y Z).obj ⟨g⟩, (V.val X Z).obj ⟨e⟩,
          V.triangleCell c⟩ : Tri k) =
        ⟨_, _, _, (V.val X Y).obj ⟨f⟩, (V.val Y Z).obj ⟨g⟩, (V.val X Z).obj ⟨e⟩,
          V.triangleCell c'⟩ := by
    rw [hc]

variable {X : OperadicNerve.Fam U hC} {E : Type*} [Category E]

/-- A path in the class of all. -/
abbrev widePath {X Y : OperadicNerve.Fam U hC} {f g : X ⟶ Y} (γ : Path f g) :
    Path (wideHom f) (wideHom g) :=
  FamClass.liftPath (Q := allClass U hC) (F := wideHom f) (G := wideHom g) γ

/-- The path of a path in the class of all. -/
abbrev famPath {X Y : (allClass U hC).Wide} {f g : X ⟶ Y} (γ : Path f g) : Path f.1 g.1 :=
  γ.map continuous_induced_dom

theorem mk_famPath_widePath {X Y : OperadicNerve.Fam U hC} {f g : X ⟶ Y} (γ : Path f g) :
    famPath (widePath γ) = γ :=
  Path.ext rfl

/-- A cocone on the class of all as a cocone on all families. -/
def famCocone' (G : V.toOn.diskFunctor.PathCocone ⟨X⟩ E) : V.diskFunctor.PathCocone X E where
  cocone :=
    { leg := fun D f => G.cocone.leg (wideOf D) (wideHom f)
      cell := fun {D D'} a f' f w => G.cocone.cell (D := wideOf D) (D' := wideOf D') (wideHom a)
        (wideHom f') (wideHom f) (FamClass.wide_ext w)
      cell_comp := fun {D D' D''} a b c f'' f' f hc h' h h'' x =>
        G.cocone.cell_comp (D := wideOf D) (D' := wideOf D') (D'' := wideOf D'') (wideHom a)
          (wideHom b) (wideHom c) (wideHom f'') (wideHom f') (wideHom f) (FamClass.wide_ext hc)
          (FamClass.wide_ext h') (FamClass.wide_ext h) (FamClass.wide_ext h'') x }
  action :=
    { move := fun D {f g} γ => G.action.move (wideOf D) (widePath γ)
      move_congr := fun D {f g γ γ'} h =>
        G.action.move_congr (wideOf D) (FamClass.liftPath_homotopic h)
      move_refl := fun D f => (congrArg _ (Path.ext rfl)).trans
        (G.action.move_refl (wideOf D) (wideHom f))
      move_trans := fun D {f g h} γ γ' => by
        refine Eq.trans (congrArg _ (Path.ext (funext fun t => FamClass.wide_ext ?_)))
          (G.action.move_trans (wideOf D) (widePath γ) (widePath γ'))
        simp only [Path.trans_apply]
        change (γ.trans γ') t = _
        rw [Path.trans_apply]
        split_ifs <;> rfl
      move_postcomp := fun {X D a a'} α f {h h'} w w' =>
        (congrArg _ (Path.ext rfl)).trans ((G.action.move_postcomp (X := wideOf X) (D := wideOf D)
          (widePath α) (wideHom f) (h := wideHom h) (h' := wideHom h') (FamClass.wide_ext w)
          (FamClass.wide_ext w')).trans (by rfl))
      move_precomp := fun {X D} a {f f'} γ {h h'} w w' =>
        (congrArg _ (Path.ext rfl)).trans ((G.action.move_precomp (X := wideOf X) (D := wideOf D)
          (wideHom a) (widePath γ) (h := wideHom h) (h' := wideHom h') (FamClass.wide_ext w)
          (FamClass.wide_ext w')).trans (by rfl)) }

/-- A cocone on all families as a cocone on the class of all. -/
def wideCocone (G : V.diskFunctor.PathCocone X E) : V.toOn.diskFunctor.PathCocone ⟨X⟩ E where
  cocone :=
    { leg := fun D f => G.cocone.leg (famOf D) f.1
      cell := fun {D D'} a f' f w => G.cocone.cell (D := famOf D) (D' := famOf D') a.1 f'.1 f.1
        (congrArg Subtype.val w)
      cell_comp := fun {D D' D''} a b c f'' f' f hc h' h h'' x =>
        G.cocone.cell_comp (D := famOf D) (D' := famOf D') (D'' := famOf D'') a.1 b.1 c.1 f''.1
          f'.1 f.1 (congrArg Subtype.val hc) (congrArg Subtype.val h') (congrArg Subtype.val h)
          (congrArg Subtype.val h'') x }
  action :=
    { move := fun D {f g} γ => G.action.move (famOf D) (famPath γ)
      move_congr := fun D {f g γ γ'} h =>
        G.action.move_congr (famOf D) (h.map ⟨_, continuous_induced_dom⟩)
      move_refl := fun D f => (congrArg _ (Path.ext rfl)).trans
        (G.action.move_refl (famOf D) f.1)
      move_trans := fun D {f g h} γ γ' => by
        refine Eq.trans (congrArg _ (Path.ext (funext fun t => ?_)))
          (G.action.move_trans (famOf D) (famPath γ) (famPath γ'))
        simp only [Path.map_coe, Function.comp_apply, Path.trans_apply]
        split_ifs <;> rfl
      move_postcomp := fun {X D a a'} α f {h h'} w w' =>
        (congrArg _ (Path.ext rfl)).trans ((G.action.move_postcomp (X := famOf X) (D := famOf D)
          (famPath α) f.1 (h := h.1) (h' := h'.1) (congrArg Subtype.val w)
          (congrArg Subtype.val w')).trans (by rfl))
      move_precomp := fun {X D} a {f f'} γ {h h'} w w' =>
        (congrArg _ (Path.ext rfl)).trans ((G.action.move_precomp (X := famOf X) (D := famOf D)
          a.1 (famPath γ) (h := h.1) (h' := h'.1) (congrArg Subtype.val w)
          (congrArg Subtype.val w')).trans (by rfl)) }

variable {V}

/-- A map of cocones on the class of all as a map of cocones on all families. -/
def famMap {G G' : V.toOn.diskFunctor.PathCocone ⟨X⟩ E} (a : G ⟶ G') :
    V.famCocone' G ⟶ V.famCocone' G' where
  hom := { app := fun D f => a.hom.app (wideOf D) (wideHom f)
           comm := fun {D D'} b f' f w => a.hom.comm (D := wideOf D) (D' := wideOf D') (wideHom b)
            (wideHom f') (wideHom f) (FamClass.wide_ext w) }
  move_comm D _ _ γ := a.move_comm (wideOf D) (widePath γ)

/-- An isomorphism of cocones on the class of all as one on all families. -/
def famIso {G G' : V.toOn.diskFunctor.PathCocone ⟨X⟩ E} (e : G ≅ G') :
    V.famCocone' G ≅ V.famCocone' G' where
  hom := famMap e.hom
  inv := famMap e.inv
  hom_inv_id := DiskFunctor.PathCocone.hom_ext fun D f =>
    (DiskFunctor.PathCocone.appIso e (wideOf D) (wideHom f)).hom_inv_id
  inv_hom_id := DiskFunctor.PathCocone.hom_ext fun D f =>
    (DiskFunctor.PathCocone.appIso e (wideOf D) (wideHom f)).inv_hom_id

/-- An isomorphism of cocones on all families as one on the class of all, when the cocones
come from there. -/
def wideIso {G G' : V.toOn.diskFunctor.PathCocone ⟨X⟩ E}
    (e : V.famCocone' G ≅ V.famCocone' G') : G ≅ G' :=
  DiskFunctor.PathCocone.isoMk
    (fun D f => DiskFunctor.PathCocone.appIso e (famOf D) f.1)
    (fun {D D'} a f' f w => e.hom.hom.comm (D := famOf D) (D' := famOf D') a.1 f'.1 f.1
      (congrArg Subtype.val w))
    fun D {f g} γ => by
      have hw : widePath (famPath γ) = γ := Path.ext rfl
      exact (congrArg (fun t => G.action.move D t ≫ _) hw.symm).trans
        ((e.hom.move_comm (famOf D) (famPath γ)).trans
          (congrArg (fun t => _ ≫ G'.action.move D t) hw))

/-- A cocone on all families taken to the class of all and back. -/
def famWideIso (G : V.diskFunctor.PathCocone X E) : V.famCocone' (V.wideCocone G) ≅ G :=
  DiskFunctor.PathCocone.isoMk (fun _ _ => Iso.refl _)
    (fun _ _ _ _ => (Category.id_comp _).trans
      ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (Functor.whiskerLeft_id' _).symm)))
    fun D {_ _} γ => (Category.comp_id _).trans
      ((congrArg (G.action.move D) (mk_famPath_widePath γ)).trans (Category.id_comp _).symm)

end FamPseudo

end FactorizationHomology.Bridge

end
