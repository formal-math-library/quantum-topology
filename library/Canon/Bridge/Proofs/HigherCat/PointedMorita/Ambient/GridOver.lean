import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.Grid
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.MoritaBottom
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.PointComparison
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.SectionEquivalence

/-!
# Algebras over the maps into a joined multi-simplex

A section over the maps into a multi-simplex in `k + r` directions is a section, over the maps
into its first `k` indices, of the grids of the algebras of the shape of the maps into its last
`r`, and conversely; this respects algebras, equivalences, and maps of multi-simplices.

## Main definitions

* `Canon.SymmetricMonoidalQuasicategory.overSection`
* `Canon.SymmetricMonoidalQuasicategory.splitOverSection`

## Main results

* `Canon.SymmetricMonoidalQuasicategory.overSection_splitOverSection`
* `Canon.SymmetricMonoidalQuasicategory.preservesCocartesian_overSection`
* `Canon.SymmetricMonoidalQuasicategory.preservesCocartesian_splitOverSection`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon

/-- A packed section is an equivalence at an edge where it is one at all vertices. -/
theorem NerveSection.isEquivalenceEdge_pack {I J : Type} [SmallCategory I] [SmallCategory J]
    {X K : SSet.{0}} {p : X ⟶ nerve I} {q : K ⟶ nerve J} {E : Set (X _⦋1⦌)}
    {F : J ⥤ I ⥤ SSet.{u}} (hF : ∀ j i, SSet.Quasicategory ((F.obj j).obj i))
    (T : NerveSection (pairMap q p) (Functor.uncurry.obj F))
    (hT : InvertsAtVertices E T) (e : K _⦋1⦌)
    (h : ∀ v : X _⦋0⦌, SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (T.app (m := op ⦋1⦌)
      ((e, X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v) : (K ⊗ X) _⦋1⦌)))) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((pack T hT).app (m := op ⦋1⦌) e)) := by
  refine (isEquivalenceEdge_sectionPart_iff (hF _) _).2 fun v ↦ ?_
  have key : ∀ y : K _⦋1⦌, y = e → SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (T.app (m := op ⦋1⦌)
      ((y, X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v) : (K ⊗ X) _⦋1⦌))) := by
    rintro y rfl
    exact h v
  exact SSet.isEquivalenceEdge_mk'_app
    (key _ (K.map_id_apply (op ⦋1⦌) e)) _

namespace MultiSimplex

variable {k r : ℕ}

/-- A multi-simplex is joined from its two blocks. -/
theorem joinIndex_split (w : MultiSimplex (k + r)) :
    (joinIndex k r).obj ((outerProj k r).obj w, (innerProj k r).obj w) = w :=
  funext fun i ↦ by
    induction i using Fin.addCases <;> simp [joinIndex, Functor.pi', outerProj, innerProj]

variable (k r) in
/-- A multi-simplex is naturally the join of its two blocks. -/
def joinSplitIso : split k r ⋙ joinIndex k r ≅ 𝟭 _ :=
  NatIso.pi' fun i ↦ eqToIso (Fin.addCases
    (motive := fun i ↦ (split k r ⋙ joinIndex k r) ⋙ Pi.eval (fun _ ↦ SimplexCategory) i =
      𝟭 (MultiSimplex (k + r)) ⋙ Pi.eval (fun _ ↦ SimplexCategory) i)
    (fun i ↦ by rw [Functor.assoc, joinIndex_eval_castAdd]; rfl)
    (fun i ↦ by rw [Functor.assoc, joinIndex_eval_natAdd]; rfl) i)

/-- The identification of a multi-simplex with its joined blocks. -/
theorem joinSplitIso_hom_app (w : MultiSimplex (k + r)) :
    (joinSplitIso k r).hom.app w = eqToHom (joinIndex_split w) := by
  funext i
  simp [joinSplitIso, NatIso.pi', NatTrans.pi']
  rfl

/-- The maps into the two blocks of a multi-simplex, as maps into it. -/
def joinOver (w : MultiSimplex (k + r)) :
    Over ((outerProj k r).obj w) × Over ((innerProj k r).obj w) ⥤ Over w where
  obj x := Over.mk ((joinIndex k r).map (CategoryTheory.Prod.mkHom x.1.hom x.2.hom :
    (x.1.left, x.2.left) ⟶ _) ≫ (joinSplitIso k r).hom.app w)
  map {x y} f := Over.homMk ((joinIndex k r).map (CategoryTheory.Prod.mkHom f.1.left f.2.left :
    (x.1.left, x.2.left) ⟶ (y.1.left, y.2.left))) (by
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_))
    refine (((joinIndex k r).map_comp _ _).symm.trans ?_)
    exact congrArg (joinIndex k r).map (Prod.ext (Over.w f.1) (Over.w f.2)))
  map_id x := Over.OverMorphism.ext ((joinIndex k r).map_id (x.1.left, x.2.left))
  map_comp {x y z} f g := Over.OverMorphism.ext ((joinIndex k r).map_comp
    (CategoryTheory.Prod.mkHom f.1.left f.2.left : (x.1.left, x.2.left) ⟶ (y.1.left, y.2.left))
    (CategoryTheory.Prod.mkHom g.1.left g.2.left : (y.1.left, y.2.left) ⟶ (z.1.left, z.2.left)))

variable (k r) in
/-- The two blocks of opposite multi-simplices. -/
abbrev splitOp : (MultiSimplex (k + r))ᵒᵖ ⥤ (MultiSimplex k)ᵒᵖ × (MultiSimplex r)ᵒᵖ :=
  Functor.prod' (outerProj k r).op (innerProj k r).op

variable (k r) in
/-- Opposite multi-simplices are joined from their blocks. -/
def joinSplitHom : splitOp k r ⋙ joinOp k r ⟶ 𝟭 _ where
  app x := ((joinSplitIso k r).inv.app x.unop).op
  naturality _ _ f := congrArg Quiver.Hom.op ((joinSplitIso k r).inv.naturality f.unop).symm

/-- A degenerate edge lies over an inert map. -/
theorem inert_map_of_fin_one {C : Type} [SmallCategory C] (G : C ⥤ (MultiSimplex k)ᵒᵖ)
    (v : ComposableArrows C 0) {i i' : Fin 1} (f : i ⟶ i') : inert k (G.map (v.map f)) := by
  obtain rfl := Subsingleton.elim i i'
  rw [Subsingleton.elim f (𝟙 i), v.map_id, G.map_id]
  exact fun _ _ ↦ rfl

theorem joinSplitHom_app (x : (MultiSimplex (k + r))ᵒᵖ) :
    (joinSplitHom k r).app x = eqToHom (congrArg op (joinIndex_split x.unop)) := by
  show ((joinSplitIso k r).app x.unop).inv.op = _
  have h : (joinSplitIso k r).app x.unop = eqToIso (joinIndex_split x.unop) :=
    Iso.ext ((joinSplitIso_hom_app x.unop).trans (eqToIso.hom _).symm)
  rw [h, eqToIso.inv, eqToHom_op]

variable (k r) in
/-- The two blocks of the maps into a multi-simplex. -/
abbrev splitOver (w : MultiSimplex (k + r)) :
    Over w ⥤ Over ((outerProj k r).obj w) × Over ((innerProj k r).obj w) :=
  Functor.prod' (Over.post (outerProj k r)) (Over.post (innerProj k r))

/-- The maps into a multi-simplex are joined from their two blocks. -/
theorem splitOver_joinOver (w : MultiSimplex (k + r)) :
    splitOver k r w ⋙ joinOver w = 𝟭 _ := by
  have key : ∀ (x : Over w) {y : MultiSimplex (k + r)} (e : y = x.left),
      Over.mk (eqToHom e ≫ x.hom) = x := by
    rintro x y rfl
    rw [eqToHom_refl, Category.id_comp]
    rfl
  have hobj : ∀ x : Over w, (splitOver k r w ⋙ joinOver w).obj x = x := fun x ↦ by
    refine Eq.trans ?_ (key x (joinIndex_split x.left))
    refine congrArg Over.mk ?_
    rw [← joinSplitIso_hom_app]
    exact (joinSplitIso k r).hom.naturality x.hom
  refine CategoryTheory.Functor.ext hobj fun x y f ↦ Over.OverMorphism.ext ?_
  have h := (joinSplitIso k r).hom.naturality f.left
  rw [joinSplitIso_hom_app, joinSplitIso_hom_app] at h
  rw [Over.comp_left, Over.comp_left, Over.eqToHom_left, Over.eqToHom_left]
  exact (comp_eqToHom_iff _ _ _).1 h |>.trans (Category.assoc _ _ _)

/-- Maps of the blocks commute with splitting the maps into a multi-simplex. -/
theorem post_comp_map {C D : Type*} [Category C] [Category D] (P : C ⥤ D) {x y : C} (g : x ⟶ y) :
    Over.post P ⋙ Over.map (P.map g) = Over.map g ⋙ Over.post P :=
  CategoryTheory.Functor.hext (fun z ↦ congrArg Over.mk (P.map_comp z.hom g).symm) fun z z' f ↦ by
    have key : ∀ {A B A' B' : Over (P.obj y)} (u : A ⟶ B) (u' : A' ⟶ B'), A = A' → B = B' →
        HEq u.left u'.left → HEq u u' := by
      rintro A B A' B' u u' rfl rfl h
      exact heq_of_eq (Over.OverMorphism.ext (eq_of_heq h))
    exact key _ _ (congrArg Over.mk (P.map_comp z.hom g).symm)
      (congrArg Over.mk (P.map_comp z'.hom g).symm) HEq.rfl

theorem isInert_split {w w' : MultiSimplex (k + r)} {g : w ⟶ w'} (h : IsInert g) :
    IsInert ((outerProj k r).map g) ∧ IsInert ((innerProj k r).map g) :=
  ⟨fun i j ↦ h (Fin.castAdd r i) j, fun i j ↦ h (Fin.natAdd k i) j⟩

end MultiSimplex

namespace SymmetricMonoidalQuasicategory

open NerveSection MultiSimplex

variable (S : SymmetricMonoidalQuasicategory.{u}) {k r : ℕ} {j : SegalGamma}
  {w w' : MultiSimplex (k + r)}

/-- The two projections of the maps into a multi-simplex, on chains. -/
noncomputable abbrev splitChains (w : MultiSimplex (k + r)) :
    nerve (Over w)ᵒᵖ ⟶ nerve (Over ((outerProj k r).obj w))ᵒᵖ ⊗
      nerve (Over ((innerProj k r).obj w))ᵒᵖ :=
  lift (nerveMap (Over.post (outerProj k r)).op) (nerveMap (Over.post (innerProj k r)).op)

/-- The two blocks, joined, on chains. -/
noncomputable def joinChains (w : MultiSimplex (k + r)) :
    nerve (Over ((outerProj k r).obj w))ᵒᵖ ⊗ nerve (Over ((innerProj k r).obj w))ᵒᵖ ⟶
      nerve (Over w)ᵒᵖ where
  app m := ↾fun z ↦ (Functor.prod' z.1 z.2 ⋙ (prodOpEquiv (Over ((outerProj k r).obj w))).inverse ⋙
    (joinOver w).op :)

theorem joinChains_splitChains_app (w : MultiSimplex (k + r)) {m : SimplexCategoryᵒᵖ}
    (σ : (nerve (Over w)ᵒᵖ).obj m) :
    (joinChains w).app m ((splitChains w).app m σ) = σ :=
  congrArg (fun Φ : (Over w)ᵒᵖ ⥤ (Over w)ᵒᵖ ↦ (nerveMap Φ).app m σ)
    (congrArg Functor.op (splitOver_joinOver w))

/-- The shape of the maps into the last block. -/
noncomputable abbrev overShape (w : MultiSimplex (k + r)) :
    nerve (Over ((innerProj k r).obj w))ᵒᵖ ⟶ nerve (MultiSimplex r)ᵒᵖ :=
  nerveMap (Over.forget ((innerProj k r).obj w)).op

/-- A section over the maps into the first block of the algebras of the shape of the last one, as
a section over the maps into the multi-simplex. -/
noncomputable def overSection (w : MultiSimplex (k + r))
    (s : NerveSection (nerveMap (Over.forget ((outerProj k r).obj w)).op)
      (((S.shapeAlgebras (overShape w)).gridDiagram k).obj j)) :
    NerveSection (nerveMap (Over.forget w).op) ((S.gridDiagram (k + r)).obj j) :=
  NerveSection.pushAlong (G := (Over.forget w).op ⋙ splitOp k r) (K := joinOp k r)
    (G' := (Over.forget w).op) ((toComp (S.joinSection s)).pullback (splitChains w))
    (Functor.whiskerLeft (Over.forget w).op (joinSplitHom k r))

theorem overSection_app (w : MultiSimplex (k + r))
    (s : NerveSection (nerveMap (Over.forget ((outerProj k r).obj w)).op)
      (((S.shapeAlgebras (overShape w)).gridDiagram k).obj j))
    {m : SimplexCategoryᵒᵖ} (σ : (nerve (Over w)ᵒᵖ).obj m) :
    (S.overSection w s).app σ = (((S.gridDiagram (k + r)).obj j).map
      ((joinSplitHom k r).app ((Over.forget w).op.obj
        (show ComposableArrows (Over w)ᵒᵖ m.unop.len from σ).right))).app m
      ((S.joinSection s).app ((splitChains w).app m σ)) := rfl

/-- An algebra over the first block gives one over the multi-simplex. -/
theorem preservesCocartesian_overSection
    (s : NerveSection (nerveMap (Over.forget ((outerProj k r).obj w)).op)
      (((S.shapeAlgebras (overShape w)).gridDiagram k).obj j))
    (hs : s.PreservesCocartesian (inert k)) :
    (S.overSection w s).PreservesCocartesian (inert (k + r)) := by
  intro e _ he
  have h₁ : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (m := op ⦋1⦌)
      ((nerveMap (Over.post (outerProj k r)).op).app (op ⦋1⦌) e))) :=
    hs (e ⋙ (Over.post (outerProj k r)).op) (isStronglyCocartesian_forget_op _ _)
      (isInert_split he).1
  have h₂ : (nerveMap (Over.post (innerProj k r)).op).app (op ⦋1⦌) e ∈ inertEdges (overShape w) :=
    (isInert_split he).2
  have h₃ : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((S.joinSection s).app (m := op ⦋1⦌)
      ((splitChains w).app (op ⦋1⦌) e))) := S.isEquivalenceEdge_joinSection s h₁ h₂
  exact SSet.isEquivalenceEdge_mk'_app h₃ _

/-- A section over the maps into a multi-simplex, on pairs of maps into its blocks. -/
noncomputable def blockSection
    (T : NerveSection (nerveMap (Over.forget w).op) ((S.gridDiagram (k + r)).obj j)) :
    NerveSection (pairMap (nerveMap (Over.forget ((outerProj k r).obj w)).op) (overShape w) ≫
      nerveMap (joinOp k r)) ((S.gridDiagram (k + r)).obj j) :=
  T.pullback (joinChains w)

theorem isEquivalenceEdge_blockSection
    {T : NerveSection (nerveMap (Over.forget w).op) ((S.gridDiagram (k + r)).obj j)}
    (hT : T.PreservesCocartesian (inert (k + r)))
    (e : (nerve (Over ((outerProj k r).obj w))ᵒᵖ ⊗ nerve (Over ((innerProj k r).obj w))ᵒᵖ) _⦋1⦌)
    (h₁ : inert k (chain (nerveMap (Over.forget ((outerProj k r).obj w)).op) e.1).hom)
    (h₂ : inert r (chain (overShape w) e.2).hom) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((S.blockSection T).app (m := op ⦋1⦌) e)) :=
  hT _ (isStronglyCocartesian_forget_op _ _)
    ((inert_joinOp_map_iff (k := k) (r := r)
      ((chain (pairMap (nerveMap (Over.forget ((outerProj k r).obj w)).op) (overShape w))
        e).hom)).2 ⟨h₁, h₂⟩)

theorem invertsShape_blockSection
    {T : NerveSection (nerveMap (Over.forget w).op) ((S.gridDiagram (k + r)).obj j)}
    (hT : T.PreservesCocartesian (inert (k + r))) : S.InvertsShape (S.blockSection T) :=
  fun v _ he ↦ S.isEquivalenceEdge_blockSection hT _
    (inert_map_of_fin_one (Over.forget ((outerProj k r).obj w)).op v (i := 0) (i' := 0) (𝟙 _)) he

/-- An algebra over the maps into a multi-simplex as a section over those into its first block of
the algebras of the shape of its last one. -/
noncomputable def splitOverSection
    (T : NerveSection (nerveMap (Over.forget w).op) ((S.gridDiagram (k + r)).obj j))
    (hT : T.PreservesCocartesian (inert (k + r))) :
    NerveSection (nerveMap (Over.forget ((outerProj k r).obj w)).op)
      (((S.shapeAlgebras (overShape w)).gridDiagram k).obj j) :=
  S.splitSection (S.blockSection T) (S.invertsShape_blockSection hT)

theorem blockSection_app
    (T : NerveSection (nerveMap (Over.forget w).op) ((S.gridDiagram (k + r)).obj j))
    {m : SimplexCategoryᵒᵖ}
    (z : (nerve (Over ((outerProj k r).obj w))ᵒᵖ ⊗
      nerve (Over ((innerProj k r).obj w))ᵒᵖ).obj m) :
    (S.blockSection T).app z = T.app ((joinChains w).app m z) := rfl

theorem joinSection_splitOverSection
    (T : NerveSection (nerveMap (Over.forget w).op) ((S.gridDiagram (k + r)).obj j))
    (hT : T.PreservesCocartesian (inert (k + r))) :
    S.joinSection (S.splitOverSection T hT) = S.blockSection T :=
  S.joinSection_splitSection (S.blockSection T) (S.invertsShape_blockSection hT)

/-- An algebra is recovered from its split. -/
theorem overSection_splitOverSection
    (T : NerveSection (nerveMap (Over.forget w).op) ((S.gridDiagram (k + r)).obj j))
    (hT : T.PreservesCocartesian (inert (k + r))) :
    S.overSection w (S.splitOverSection T hT) = T := by
  refine NerveSection.ext (funext fun m ↦ funext fun σ ↦ ?_)
  rw [S.overSection_app, S.joinSection_splitOverSection T hT, S.blockSection_app]
  have key : ∀ (y : (nerve (Over w)ᵒᵖ).obj m) (hy : y = σ)
      (a : (chain (nerveMap (Over.forget w).op) y).right ⟶
        (chain (nerveMap (Over.forget w).op) σ).right),
      a = eqToHom (congrArg (fun z ↦ (chain (nerveMap (Over.forget w).op) z).right) hy) →
      (((S.gridDiagram (k + r)).obj j).map a).app m (T.app y) = T.app σ := by
    rintro y rfl a rfl
    simp
  refine key _ (joinChains_splitChains_app w σ) _ ?_
  exact joinSplitHom_app _

/-- The split of an algebra is an algebra. -/
theorem preservesCocartesian_splitOverSection
    (T : NerveSection (nerveMap (Over.forget w).op) ((S.gridDiagram (k + r)).obj j))
    (hT : T.PreservesCocartesian (inert (k + r))) :
    (S.splitOverSection T hT).PreservesCocartesian (inert k) := by
  intro e _ he
  let I := nerve (Over ((innerProj k r).obj w))ᵒᵖ
  have h₁ : ∀ v : I _⦋0⦌, SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((S.blockSection T).app
      (m := op ⦋1⦌) ((e, I.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v) : (_ ⊗ I) _⦋1⦌))) := fun v ↦
    S.isEquivalenceEdge_blockSection hT _ he
      (inert_map_of_fin_one (Over.forget ((innerProj k r).obj w)).op v (i := 0) (i' := 0) (𝟙 _))
  exact NerveSection.isEquivalenceEdge_pack (F := SegalGamma.gridsAt k j ⋙ S.gridDiagram r)
    (fun _ _ ↦ S.isQuasicategory _) _ (S.invertsShape_blockSection hT).invertsAtVertices e
    fun v ↦ SSet.isEquivalenceEdge_mk'_app (h₁ v) _

end SymmetricMonoidalQuasicategory

/-- Equivalent sections over the first block give equivalent sections over the multi-simplex. -/
theorem NerveSection.IsEquivalentTo.overSection {S : SymmetricMonoidalQuasicategory.{u}}
    {k r : ℕ} {j : SegalGamma} {w : MultiSimplex (k + r)}
    {s s' : NerveSection (nerveMap (Over.forget ((MultiSimplex.outerProj k r).obj w)).op)
      (((S.shapeAlgebras (SymmetricMonoidalQuasicategory.overShape w)).gridDiagram k).obj j)}
    (h : s.IsEquivalentTo s'.app) : (S.overSection w s).IsEquivalentTo (S.overSection w s').app :=
  NerveSection.IsEquivalentTo.pushAlong
    (G₀ := (Over.forget w).op ⋙ MultiSimplex.splitOp k r) (K := MultiSimplex.joinOp k r)
    (NerveSection.IsEquivalentTo.pullback (NerveSection.IsEquivalentTo.toComp h.joinSection)
      (SymmetricMonoidalQuasicategory.splitChains w))
      (Functor.whiskerLeft (Over.forget w).op (MultiSimplex.joinSplitHom k r))

end Canon
