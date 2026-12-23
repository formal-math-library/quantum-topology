import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.TrailingComposite

/-!
# Families of algebras of a shape as families over joined multi-simplices

A family with parameters in `P` of sections over the maps into `a` of the algebras of the shape of
the maps into `z` gives one over the maps into a multi-simplex with blocks `a` and `z`. This is a
bijection onto the families which are algebras at each parameter, and keeps the properties of
families of composite algebras.

## Main definitions

* `Canon.SymmetricMonoidalQuasicategory.spreadFamily`

## Main results

* `Canon.SymmetricMonoidalQuasicategory.spreadFamily_injective`
* `Canon.SymmetricMonoidalQuasicategory.exists_spreadFamily_eq`
* `Canon.SymmetricMonoidalQuasicategory.isCompositeAlgebra_spreadFamily_atPoint_iff`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon

open MultiSimplex

namespace MultiSimplex

variable {k r : ℕ} {w : MultiSimplex (k + r)} {a : MultiSimplex k} {z : MultiSimplex r}

/-- The two blocks of the maps into a multi-simplex, with parameters. -/
noncomputable def twoBlockMap (ea : (outerProj k r).obj w = a) (ez : (innerProj k r).obj w = z)
    {P P₀ : SSet.{0}} (ε : P ⟶ P₀) :
    nerve (Over w)ᵒᵖ ⊗ P ⟶ (nerve (Over a)ᵒᵖ ⊗ P₀) ⊗ nerve (Over z)ᵒᵖ :=
  lift (lift (fst _ _ ≫ nerveMap (Over.post (outerProj k r) ⋙ Over.map (eqToHom ea)).op)
      (snd _ _ ≫ ε))
    (fst _ _ ≫ nerveMap (Over.post (innerProj k r) ⋙ Over.map (eqToHom ez)).op)

theorem twoBlockMap_app (ea : (outerProj k r).obj w = a) (ez : (innerProj k r).obj w = z)
    {P P₀ : SSet.{0}} (ε : P ⟶ P₀) {m : SimplexCategoryᵒᵖ}
    (x : (nerve (Over w)ᵒᵖ ⊗ P).obj m) :
    (twoBlockMap ea ez ε).app m x =
      (((nerveMap (Over.post (outerProj k r) ⋙ Over.map (eqToHom ea)).op).app m x.1, ε.app m x.2),
        (nerveMap (Over.post (innerProj k r) ⋙ Over.map (eqToHom ez)).op).app m x.1) := rfl

/-- At the blocks themselves the maps are split. -/
theorem twoBlockMap_rfl_app {P P₀ : SSet.{0}} (ε : P ⟶ P₀) {m : SimplexCategoryᵒᵖ}
    (x : (nerve (Over w)ᵒᵖ ⊗ P).obj m) :
    (twoBlockMap (w := w) rfl rfl ε).app m x =
      (((SymmetricMonoidalQuasicategory.splitChains w).app m x.1 |>.1, ε.app m x.2),
        ((SymmetricMonoidalQuasicategory.splitChains w).app m x.1).2) := by
  refine Prod.ext (Prod.ext ?_ rfl) ?_
  · show (x.1 ⋙ (Over.post (outerProj k r) ⋙ Over.map (eqToHom rfl)).op : ComposableArrows _ _) =
      x.1 ⋙ (Over.post (outerProj k r)).op
    rw [eqToHom_refl, Over.mapId_eq]
    rfl
  · show (x.1 ⋙ (Over.post (innerProj k r) ⋙ Over.map (eqToHom rfl)).op : ComposableArrows _ _) =
      x.1 ⋙ (Over.post (innerProj k r)).op
    rw [eqToHom_refl, Over.mapId_eq]
    rfl

end MultiSimplex

namespace SymmetricMonoidalQuasicategory

open NerveSection
open SegalGamma (gridsAt)

variable (S : SymmetricMonoidalQuasicategory.{u}) {k r : ℕ} {j : SegalGamma}
  {w : MultiSimplex (k + r)} {a : MultiSimplex k} {z : MultiSimplex r}
  (ea : (outerProj k r).obj w = a) (ez : (innerProj k r).obj w = z) {P P₀ : SSet.{0}}
  (ε : P ⟶ P₀)

/-- A family of sections of algebras of a shape over the first block, as a family over the
multi-simplex. -/
noncomputable def spreadFamily
    (s : NerveSection (fst (nerve (Over a)ᵒᵖ) P₀ ≫ nerveMap (Over.forget a).op)
      (((S.shapeAlgebras (nerveMap (Over.forget z).op)).gridDiagram k).obj j)) :
    NerveSection (fst (nerve (Over w)ᵒᵖ) P ≫ nerveMap (Over.forget w).op)
      ((S.gridDiagram (k + r)).obj j) :=
  NerveSection.push (toComp (G₀ := splitOp k r)
      ((toComp (S.joinSection s)).pullback (twoBlockMap ea ez ε)))
    (Functor.whiskerRight (joinSplitHom k r) ((S.gridDiagram (k + r)).obj j))

theorem spreadFamily_app
    (s : NerveSection (fst (nerve (Over a)ᵒᵖ) P₀ ≫ nerveMap (Over.forget a).op)
      (((S.shapeAlgebras (nerveMap (Over.forget z).op)).gridDiagram k).obj j))
    {m : SimplexCategoryᵒᵖ} (x : (nerve (Over w)ᵒᵖ ⊗ P).obj m) :
    (S.spreadFamily ea ez ε s).app x = (((S.gridDiagram (k + r)).obj j).map
      ((joinSplitHom k r).app ((Over.forget w).op.obj
        (show ComposableArrows (Over w)ᵒᵖ m.unop.len from x.1).right))).app m
      ((S.joinSection s).app ((twoBlockMap ea ez ε).app m x)) := rfl

/-- At a parameter a spread family is the section over the multi-simplex of its values there. -/
theorem spreadFamily_atPoint
    (s : NerveSection (fst (nerve (Over ((outerProj k r).obj w))ᵒᵖ) P₀ ≫
      nerveMap (Over.forget ((outerProj k r).obj w)).op)
      (((S.shapeAlgebras (overShape w)).gridDiagram k).obj j)) (x : P _⦋0⦌) :
    (S.spreadFamily rfl rfl ε s).pullback (lift (𝟙 _) (SSet.const x)) =
      S.overSection w (s.pullback (lift (𝟙 _) (SSet.const (ε.app _ x)))) := by
  refine NerveSection.ext (funext fun m ↦ funext fun σ ↦ ?_)
  refine (S.spreadFamily_app rfl rfl ε s _).trans ?_
  refine Eq.trans ?_ (S.overSection_app w _ σ).symm
  refine congrArg ((((S.gridDiagram (k + r)).obj j).map _).app m) ?_
  refine eq_of_heq (app_congr_heq (S.joinSection s)
    (y := (lift (𝟙 _) (SSet.const (ε.app _ x)) ▷ _).app m ((splitChains w).app m σ)) ?_)
  refine (twoBlockMap_rfl_app ε _).trans ?_
  refine Prod.ext (Prod.ext rfl ?_) rfl
  exact NatTrans.naturality_apply ε _ x

variable {ea ez}

/-- A spread family is an algebra at a parameter exactly when the family is. -/
theorem preservesCocartesian_spreadFamily_atPoint_iff
    (s : NerveSection (fst (nerve (Over a)ᵒᵖ) P₀ ≫ nerveMap (Over.forget a).op)
      (((S.shapeAlgebras (nerveMap (Over.forget z).op)).gridDiagram k).obj j)) (x : P _⦋0⦌) :
    NerveSection.PreservesCocartesian (G := (Over.forget w).op)
        ((S.spreadFamily ea ez ε s).pullback (lift (𝟙 _) (SSet.const x))) (inert (k + r)) ↔
      NerveSection.PreservesCocartesian (G := (Over.forget a).op)
        (s.pullback (lift (𝟙 _) (SSet.const (ε.app _ x)))) (inert k) := by
  subst ea ez
  rw [S.spreadFamily_atPoint]
  refine ⟨fun h ↦ ?_, S.preservesCocartesian_overSection _⟩
  have := S.preservesCocartesian_splitOverSection _ h
  exact Eq.subst (motive := fun R : NerveSection (nerveMap (Over.forget
    ((outerProj k r).obj w)).op) _ ↦ R.PreservesCocartesian (inert k))
    (S.splitOverSection_overSection _ h) this

/-- With good relative tensor products and a block of zero lengths, a spread family is composite
at a parameter exactly when the family is. -/
theorem isCompositeAlgebra_spreadFamily_atPoint_iff (hz : ∀ i, (z i).len = 0) (hk : 1 ≤ k)
    (hgood : HasGoodEnRelativeTensorProducts (S.underlyingEn 1))
    {s : NerveSection (fst (nerve (Over a)ᵒᵖ) P₀ ≫ nerveMap (Over.forget a).op)
      (((S.shapeAlgebras (nerveMap (Over.forget z).op)).gridDiagram k).obj j)} {x : P _⦋0⦌}
    (halg : NerveSection.PreservesCocartesian (G := (Over.forget a).op)
      (s.pullback (lift (𝟙 _) (SSet.const (ε.app _ x)))) (inert k)) :
    IsCompositeAlgebra (k := w) ((S.spreadFamily ea ez ε s).pullback (lift (𝟙 _) (SSet.const x))) ↔
      IsCompositeAlgebra (k := a) (s.pullback (lift (𝟙 _) (SSet.const (ε.app _ x)))) := by
  subst ea ez
  rw [S.spreadFamily_atPoint]
  exact S.isCompositeAlgebra_overSection_iff (fun i ↦ hz i) hk hgood halg

/-- A spread family is an equivalence at the edges where the family is, beside degenerate ones. -/
theorem isEquivalenceEdge_spreadFamily
    (s : NerveSection (fst (nerve (Over a)ᵒᵖ) P₀ ≫ nerveMap (Over.forget a).op)
      (((S.shapeAlgebras (nerveMap (Over.forget z).op)).gridDiagram k).obj j))
    {c : (nerve (Over w)ᵒᵖ) _⦋0⦌} {f : P _⦋1⦌}
    (h : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (m := op ⦋1⦌)
      (((nerve (Over a)ᵒᵖ).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
        ((nerveMap (Over.post (outerProj k r) ⋙ Over.map (eqToHom ea)).op).app _ c),
          ε.app _ f) : (nerve (Over a)ᵒᵖ ⊗ P₀) _⦋1⦌)))) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((S.spreadFamily ea ez ε s).app (m := op ⦋1⦌)
      (((nerve (Over w)ᵒᵖ).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op c, f) :
        (nerve (Over w)ᵒᵖ ⊗ P) _⦋1⦌))) := by
  let A := nerveMap (Over.post (outerProj k r) ⋙ Over.map (eqToHom ea)).op
  let B := nerveMap (Over.post (innerProj k r) ⋙ Over.map (eqToHom ez)).op
  let d := (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
  let x : (nerve (Over w)ᵒᵖ ⊗ P) _⦋1⦌ := ((nerve (Over w)ᵒᵖ).map d c, f)
  let e : (nerve (Over a)ᵒᵖ ⊗ P₀) _⦋1⦌ := ((nerve (Over a)ᵒᵖ).map d (A.app _ c), ε.app _ f)
  let e' : (nerve (Over z)ᵒᵖ) _⦋1⦌ := (nerve (Over z)ᵒᵖ).map d (B.app _ c)
  have hd : e' ∈ inertEdges (nerveMap (Over.forget z).op) :=
    inert_map_of_fin_one (Over.forget z).op (B.app _ c) (i := 0) (i' := 0) (𝟙 _)
  have h₁ := S.isEquivalenceEdge_joinSection s (e := e) (f := e') h hd
  have hA : A.app (op ⦋1⦌) x.1 = e.1 := NatTrans.naturality_apply A d c
  have hB : B.app (op ⦋1⦌) x.1 = e' := NatTrans.naturality_apply B d c
  have hx : (twoBlockMap ea ez ε).app _ x = ((e, e') : ((nerve (Over a)ᵒᵖ ⊗ P₀) ⊗ _) _⦋1⦌) :=
    (twoBlockMap_app ea ez ε x).trans (Prod.ext (Prod.ext hA rfl) hB)
  have key : ∀ y, y = ((e, e') : ((nerve (Over a)ᵒᵖ ⊗ P₀) ⊗ _) _⦋1⦌) →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((S.joinSection s).app (m := op ⦋1⦌) y)) := by
    rintro y rfl
    exact h₁
  exact SSet.isEquivalenceEdge_mk'_app (key _ hx)
    (((S.gridDiagram (k + r)).obj j).map ((joinSplitHom k r).app ((Over.forget w).op.obj
      (show ComposableArrows (Over w)ᵒᵖ 1 from x.1).right)))

/-- Conversely the family is an equivalence where the spread one is, at all lifts. -/
theorem isEquivalenceEdge_of_spreadFamily
    (s : NerveSection (fst (nerve (Over a)ᵒᵖ) P₀ ≫ nerveMap (Over.forget a).op)
      (((S.shapeAlgebras (nerveMap (Over.forget z).op)).gridDiagram k).obj j))
    {c₀ : (nerve (Over a)ᵒᵖ) _⦋0⦌} {f : P _⦋1⦌}
    (h : ∀ c : (nerve (Over w)ᵒᵖ) _⦋0⦌,
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((S.spreadFamily ea ez ε s).app (m := op ⦋1⦌)
        (((nerve (Over w)ᵒᵖ).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op c, f) :
          (nerve (Over w)ᵒᵖ ⊗ P) _⦋1⦌)))) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (m := op ⦋1⦌)
      (((nerve (Over a)ᵒᵖ).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op c₀, ε.app _ f) :
        (nerve (Over a)ᵒᵖ ⊗ P₀) _⦋1⦌))) := by
  subst ea ez
  let K := nerve (Over ((outerProj k r).obj w))ᵒᵖ
  let X := nerve (Over ((innerProj k r).obj w))ᵒᵖ
  let e₀ : (K ⊗ P₀) _⦋1⦌ := (K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op c₀, ε.app _ f)
  rw [← NerveSection.pack_unpack (F := gridsAt k j ⋙ S.gridDiagram r) s]
  refine NerveSection.isEquivalenceEdge_pack (F := gridsAt k j ⋙ S.gridDiagram r)
    (fun _ _ ↦ S.isQuasicategory _) _ _ e₀ fun v ↦ ?_
  let e₁ : ((K ⊗ P₀) ⊗ X) _⦋1⦌ := (e₀, X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v)
  let c := (joinChains w).app (op ⦋0⦌) ((c₀, v) : (K ⊗ X) _⦋0⦌)
  let x : (nerve (Over w)ᵒᵖ ⊗ P) _⦋1⦌ :=
    ((nerve (Over w)ᵒᵖ).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op c, f)
  have hx : (twoBlockMap (w := w) rfl rfl ε).app _ x = e₁ := by
    have hc : (splitChains w).app (op ⦋0⦌) c = ((c₀, v) : (K ⊗ X) _⦋0⦌) :=
      splitChains_joinChains_app w _
    have hs : (splitChains w).app (op ⦋1⦌) x.1 =
        ((K ⊗ X).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (c₀, v) : (K ⊗ X) _⦋1⦌) :=
      (NatTrans.naturality_apply (splitChains w) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op c).trans
        (congrArg (fun q ↦ (K ⊗ X).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op q) hc)
    have hs₁ : ((splitChains w).app (op ⦋1⦌) x.1).1 = e₁.1.1 := congrArg Prod.fst hs
    have hs₂ : ((splitChains w).app (op ⦋1⦌) x.1).2 = e₁.2 := congrArg Prod.snd hs
    exact (twoBlockMap_rfl_app ε x).trans (Prod.ext (Prod.ext hs₁ rfl) hs₂)
  let η := (joinSplitHom k r).app ((Over.forget w).op.obj
    (show ComposableArrows (Over w)ᵒᵖ 1 from x.1).right)
  have hη : IsIso η := by
    rw [show η = eqToHom _ from joinSplitHom_app _]
    infer_instance
  have := hη
  have key : ∀ y, y = e₁ → SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((S.joinSection s).app
      (m := op ⦋1⦌) y)) → SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
        ((NerveSection.unpack (F := gridsAt k j ⋙ S.gridDiagram r) s).app (m := op ⦋1⦌) e₁)) := by
    rintro y rfl hy
    refine SSet.isEquivalenceEdge_of_edge_eq ?_ (SSet.isEquivalenceEdge_mk'_app hy
      ((S.gridJoinIso k r j).inv.app _))
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app ((S.gridJoinIso k r j).hom_inv_id_app _) (op ⦋1⦌)) _
  refine key _ hx (SSet.isEquivalenceEdge_of_edge_eq ?_ (SSet.isEquivalenceEdge_mk'_app (h c)
    (((S.gridDiagram (k + r)).obj j).map (@inv _ _ _ _ η hη))))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    ((((S.gridDiagram (k + r)).obj j).map_comp η (inv η)).symm.trans
      ((congrArg _ (@IsIso.hom_inv_id _ _ _ _ η hη)).trans
        (((S.gridDiagram (k + r)).obj j).map_id _)))
    (op ⦋1⦌)) _

variable [IsIso ε]

/-- A family is determined by its spread family. -/
theorem spreadFamily_injective :
    Function.Injective (S.spreadFamily (j := j) ea ez ε) := fun s s' h ↦ by
  subst ea ez
  refine S.joinSection_injective (NerveSection.ext (funext fun m ↦ funext fun y ↦ ?_))
  let x : (nerve (Over w)ᵒᵖ ⊗ P).obj m :=
    ((joinChains w).app m (y.1.1, y.2), (inv ε).app m y.1.2)
  have hs : (splitChains w).app m x.1 = ((y.1.1, y.2) :
      (nerve (Over ((outerProj k r).obj w))ᵒᵖ ⊗ nerve (Over ((innerProj k r).obj w))ᵒᵖ).obj m) :=
    splitChains_joinChains_app w _
  have hs₁ : ((splitChains w).app m x.1).1 = y.1.1 := congrArg Prod.fst hs
  have hs₂ : ((splitChains w).app m x.1).2 = y.2 := congrArg Prod.snd hs
  have hy : (twoBlockMap (w := w) rfl rfl ε).app m x = y := (twoBlockMap_rfl_app ε x).trans
    (Prod.ext (Prod.ext hs₁
      (ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id ε) m) _)) hs₂)
  let η := (joinSplitHom k r).app ((Over.forget w).op.obj
    (show ComposableArrows (Over w)ᵒᵖ m.unop.len from x.1).right)
  have hη : IsIso η := by
    rw [show η = eqToHom _ from joinSplitHom_app _]
    infer_instance
  have := hη
  have hi := ((isIso_iff_bijective _).1
    (inferInstance : IsIso ((((S.gridDiagram (k + r)).obj j).map η).app m))).1
      (((S.spreadFamily_app rfl rfl ε s x).symm.trans (congrArg (fun R : NerveSection
        (fst (nerve (Over w)ᵒᵖ) P ≫ nerveMap (Over.forget w).op) _ ↦ R.app x) h)).trans
          (S.spreadFamily_app rfl rfl ε s' x))
  exact eq_of_heq ((app_congr_heq (S.joinSection s) hy).symm.trans
    ((heq_of_eq hi).trans (app_congr_heq (S.joinSection s') hy)))

/-- Every family of algebras over the multi-simplex is spread from one. -/
theorem exists_spreadFamily_eq
    (T : NerveSection (fst (nerve (Over w)ᵒᵖ) P ≫ nerveMap (Over.forget w).op)
      ((S.gridDiagram (k + r)).obj j))
    (hT : ∀ x : P _⦋0⦌, NerveSection.PreservesCocartesian (G := (Over.forget w).op)
      (T.pullback (lift (𝟙 _) (SSet.const x))) (inert (k + r))) :
    ∃ s, S.spreadFamily ea ez ε s = T := by
  subst ea ez
  let Ψ : (nerve (Over ((outerProj k r).obj w))ᵒᵖ ⊗ P₀) ⊗
      nerve (Over ((innerProj k r).obj w))ᵒᵖ ⟶ nerve (Over w)ᵒᵖ ⊗ P :=
    lift (fst _ _ ▷ _ ≫ joinChains w) (fst _ _ ≫ snd _ _ ≫ inv ε)
  let U : NerveSection (pairMap (fst (nerve (Over ((outerProj k r).obj w))ᵒᵖ) P₀ ≫
      nerveMap (Over.forget ((outerProj k r).obj w)).op) (overShape w) ≫ nerveMap (joinOp k r))
      ((S.gridDiagram (k + r)).obj j) := T.pullback Ψ
  have hU : S.InvertsShape U := fun v e he ↦ by
    let x := (inv ε).app _ v.2
    have key : ∀ y : P _⦋1⦌, y = P.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (T.app (m := op ⦋1⦌) (((joinChains w).app (op ⦋1⦌)
          (((nerve (Over ((outerProj k r).obj w))ᵒᵖ).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v.1,
            e) : (_ ⊗ nerve (Over ((innerProj k r).obj w))ᵒᵖ) _⦋1⦌), y) :
              (nerve (Over w)ᵒᵖ ⊗ P) _⦋1⦌))) := by
      rintro y rfl
      exact S.invertsShape_blockSection (hT x) v.1 e he
    exact key _ (NatTrans.naturality_apply (inv ε) _ v.2)
  refine ⟨S.splitSection U hU, NerveSection.ext (funext fun m ↦ funext fun x ↦ ?_)⟩
  refine (S.spreadFamily_app rfl rfl ε _ x).trans ?_
  have hJ := congrArg (fun R : NerveSection _ _ ↦ R.app ((twoBlockMap (w := w) rfl rfl ε).app m x))
    (S.joinSection_splitSection U hU)
  refine (congrArg _ hJ).trans ?_
  have hΨ : ∀ y, Ψ.app m y =
      ((joinChains w).app m (y.1.1, y.2), (inv ε).app m y.1.2) := fun _ ↦ rfl
  have hy : Ψ.app m ((twoBlockMap (w := w) rfl rfl ε).app m x) = x := by
    refine (congrArg (fun y ↦ Ψ.app m y) (twoBlockMap_rfl_app ε x)).trans ((hΨ _).trans ?_)
    exact Prod.ext (joinChains_splitChains_app w x.1)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id ε) m) x.2)
  have key : ∀ (y : (nerve (Over w)ᵒᵖ ⊗ P).obj m) (hy : y = x)
      (b : (chain (fst _ P ≫ nerveMap (Over.forget w).op) y).right ⟶
        (chain (fst _ P ≫ nerveMap (Over.forget w).op) x).right),
      b = eqToHom (congrArg (fun z ↦ (chain (fst _ P ≫ nerveMap (Over.forget w).op) z).right) hy) →
      (((S.gridDiagram (k + r)).obj j).map b).app m (T.app y) = T.app x := by
    rintro y rfl b rfl
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (((S.gridDiagram (k + r)).obj j).map_id _) m) _
  exact key _ hy _ (joinSplitHom_app _)

end SymmetricMonoidalQuasicategory

end Canon
