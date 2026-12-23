import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.BindingCellMaps
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.BindingData

/-!
# Binding data of chains from binding squares of points

Two squares of points of composite algebras pasting to the degenerate square of a side, with a
path from that side to an edge between folds, give binding data of the arrow of this edge.

## Main definitions and results

* `HigherCat.Bridge.BindingSquares`, `HigherCat.Bridge.edgeArrow`, `HigherCat.Bridge.pathFold`
* `HigherCat.Bridge.bindingChains`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

open Canon (bindingShape bindingMap)
open GammaFibred GammaFibred.Fam PointedMorita

variable (S : Canon.SymmetricMonoidalQuasicategory.{u})
  (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn 2))

/-- The points at `⟨1⟩` over a pair of indices. -/
abbrev CellPoint (a b : ℕ) : Type u :=
  ((S.moritaGamma 2).obj
    (toCanonGamma.obj ((1 : ℕ) : SegalGamma), op (bindingShape a b))) _⦋0⦌

/-- The faces of two squares, their pasting and their sides. -/
structure BindingSquares (w w' : CellPoint S 1 1) (t : CellPoint S 1 2) (Eh : CellPoint S 1 0)
    (Ev : CellPoint S 0 1) (s s' : CellPoint S 0 0) : Prop where
  edge_start : S.restrictPoint (bindingMap (SimplexCategory.δ 1) (𝟙 ⦋0⦌)) Eh = s
  edge_end : S.restrictPoint (bindingMap (SimplexCategory.δ 0) (𝟙 ⦋0⦌)) Eh = s'
  side_start : S.restrictPoint (bindingMap (𝟙 ⦋0⦌) (SimplexCategory.δ 1)) Ev = s
  side_end : S.restrictPoint (bindingMap (𝟙 ⦋0⦌) (SimplexCategory.δ 0)) Ev = s'
  start_snd : S.restrictPoint (bindingMap (𝟙 ⦋1⦌) (SimplexCategory.δ 1)) w = Eh
  end_snd : S.restrictPoint (bindingMap (𝟙 ⦋1⦌) (SimplexCategory.δ 0)) w =
    S.restrictPoint (bindingMap (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌)) s'
  start_fst : S.restrictPoint (bindingMap (SimplexCategory.δ 1) (𝟙 ⦋1⦌)) w = Ev
  end_fst : S.restrictPoint (bindingMap (SimplexCategory.δ 0) (𝟙 ⦋1⦌)) w =
    S.restrictPoint (bindingMap (𝟙 ⦋0⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) s'
  start_snd' : S.restrictPoint (bindingMap (𝟙 ⦋1⦌) (SimplexCategory.δ 1)) w' =
    S.restrictPoint (bindingMap (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌)) s
  end_snd' : S.restrictPoint (bindingMap (𝟙 ⦋1⦌) (SimplexCategory.δ 0)) w' = Eh
  start_fst' : S.restrictPoint (bindingMap (SimplexCategory.δ 1) (𝟙 ⦋1⦌)) w' =
    S.restrictPoint (bindingMap (𝟙 ⦋0⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) s
  end_fst' : S.restrictPoint (bindingMap (SimplexCategory.δ 0) (𝟙 ⦋1⦌)) w' = Ev
  paste_first : S.restrictPoint (bindingMap (𝟙 ⦋1⦌) (SimplexCategory.δ 2)) t = w'
  paste_second : S.restrictPoint (bindingMap (𝟙 ⦋1⦌) (SimplexCategory.δ 0)) t = w
  paste_outer : S.restrictPoint (bindingMap (𝟙 ⦋1⦌) (SimplexCategory.δ 1)) t =
    S.restrictPoint (bindingMap (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋1⦌)) Ev

/-- The fold of a point at the indices `([0], [0], [0])`. -/
noncomputable abbrev foldImage {k : ℕ}
    (z : ((S.moritaGamma 2).obj (toCanonGamma.obj (k : SegalGamma), op (bindingShape 0 0))) _⦋0⦌) :
    CellPoint S 0 0 :=
  imagePoint S (SegalGamma.foldMorphism k) (bindingMap (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)) z

variable {k l : ℕ}
  {z : ((S.moritaGamma 2).obj (toCanonGamma.obj (k : SegalGamma), op (bindingShape 0 0))) _⦋0⦌}
  {z' : ((S.moritaGamma 2).obj (toCanonGamma.obj (l : SegalGamma), op (bindingShape 0 0))) _⦋0⦌}

/-- The arrow of chains of an edge between folds, from the entries at the one end to those at the
other. -/
noncomputable def edgeArrow (c : CellPoint S 0 1)
    (h₁ : S.restrictPoint (bindingMap (𝟙 ⦋0⦌) (SimplexCategory.δ 1)) c = foldImage S z)
    (h₀ : S.restrictPoint (bindingMap (𝟙 ⦋0⦌) (SimplexCategory.δ 0)) c = foldImage S z') :
    (weakCalculus (isSegalDiagram_bindingCells S hgood)).Mor 0 :=
  Mor.ofFold (hasSegalEquivalences_hoFunctor (isSegalDiagram_bindingCells S hgood))
    (z := chainObj S hgood (k : SegalGamma) 0 z) (w := chainObj S hgood (l : SegalGamma) 0 z')
    (eqToHom (map_chainObj S hgood (SegalGamma.foldMorphism k) (𝟙 ⦋0⦌) z) ≫
      squareHom S hgood c h₁ h₀ ≫
        eqToHom (map_chainObj S hgood (SegalGamma.foldMorphism l) (𝟙 ⦋0⦌) z').symm)

/-- The arrow of ground chains of a path from a point to the fold of entries. -/
noncomputable def pathFold {s : CellPoint S 0 0}
    (γ : ((S.moritaGamma 2).obj
      (toCanonGamma.obj ((1 : ℕ) : SegalGamma), op (bindingShape 0 0))) _⦋1⦌)
    (h₁ : ((S.moritaGamma 2).obj
      (toCanonGamma.obj ((1 : ℕ) : SegalGamma), op (bindingShape 0 0))).δ 1 γ = s)
    (h₀ : ((S.moritaGamma 2).obj
      (toCanonGamma.obj ((1 : ℕ) : SegalGamma), op (bindingShape 0 0))).δ 0 γ = foldImage S z) :
    (groundCalculus (isSegalDiagram_bindingCells S hgood)).Mor 0 :=
  Mor.ofFold
    (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground (isSegalDiagram_bindingCells S hgood)))
    (z := groundObj S hgood ((1 : ℕ) : SegalGamma) 0 s)
    (w := groundObj S hgood (k : SegalGamma) 0 z)
    (eqToHom (Fam.fold_one _) ≫ groundPath S hgood γ h₁ h₀ ≫
        eqToHom (map_groundObj S hgood (SegalGamma.foldMorphism k) (𝟙 ⦋0⦌) z).symm)

/-- The restriction of a path of edges to an end. -/
noncomputable abbrev endPath (i : Fin 2)
    (γ : ((S.moritaGamma 2).obj
      (toCanonGamma.obj ((1 : ℕ) : SegalGamma), op (bindingShape 0 1))) _⦋1⦌) :
    ((S.moritaGamma 2).obj
      (toCanonGamma.obj ((1 : ℕ) : SegalGamma), op (bindingShape 0 0))) _⦋1⦌ :=
  ((S.moritaGamma 2).map
    (Prod.mkHom (𝟙 _) (bindingMap (𝟙 ⦋0⦌) (SimplexCategory.δ i)).op)).app _ γ

variable {w w' : CellPoint S 1 1} {t : CellPoint S 1 2} {Eh : CellPoint S 1 0}
  {Ev : CellPoint S 0 1} {s s' : CellPoint S 0 0}

/-- A map of simplicial sets commutes with the faces of a simplex. -/
theorem δ_app {K L : SSet.{u}} (φ : K ⟶ L) (j : Fin 2) (γ : K _⦋1⦌) :
    L.δ j (φ.app _ γ) = φ.app _ (K.δ j γ) :=
  (ConcreteCategory.congr_hom (φ.naturality (SimplexCategory.δ j).op) γ).symm

/-- The ends of the restrictions of a path of edges. -/
theorem δ_endPath (i j : Fin 2)
    (γ : ((S.moritaGamma 2).obj
      (toCanonGamma.obj ((1 : ℕ) : SegalGamma), op (bindingShape 0 1))) _⦋1⦌)
    {e : CellPoint S 0 1}
    (he : ((S.moritaGamma 2).obj
      (toCanonGamma.obj ((1 : ℕ) : SegalGamma), op (bindingShape 0 1))).δ j γ = e) :
    ((S.moritaGamma 2).obj
      (toCanonGamma.obj ((1 : ℕ) : SegalGamma), op (bindingShape 0 0))).δ j (endPath S i γ) =
      S.restrictPoint (bindingMap (𝟙 ⦋0⦌) (SimplexCategory.δ i)) e := by
  subst he
  exact δ_app _ j γ

/-- Restrictions of points compose. -/
theorem restrictPoint_restrictPoint {q : Canon.SegalGamma} {u v v' : Canon.MultiSimplex 3}
    (g : v' ⟶ v) (h : v ⟶ u) (x : ((S.moritaGamma 2).obj (q, op u)) _⦋0⦌) :
    S.restrictPoint g (S.restrictPoint h x) = S.restrictPoint (g ≫ h) x := by
  unfold Canon.SymmetricMonoidalQuasicategory.restrictPoint
  rw [show (Prod.mkHom (𝟙 q) (g ≫ h).op : (q, op u) ⟶ (q, op v')) =
      Prod.mkHom (𝟙 q) h.op ≫ Prod.mkHom (𝟙 q) g.op by simp, Functor.map_comp]
  rfl

/-- The maps of the two indices commute. -/
theorem bindingMap_comm {a a' b b' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (η : ⦋b'⦌ ⟶ ⦋b⦌) :
    bindingMap (𝟙 ⦋a'⦌) η ≫ bindingMap θ (𝟙 ⦋b⦌) = bindingMap θ (𝟙 ⦋b'⦌) ≫ bindingMap (𝟙 ⦋a⦌) η :=
  funext fun i => match i with
  | 0 => (Category.id_comp θ).trans (Category.comp_id θ).symm
  | 1 => (Category.comp_id η).trans (Category.id_comp η).symm
  | 2 => rfl

/-- The sides of a degenerate square. -/
theorem restrictPoint_deg {q : Canon.SegalGamma}
    {E : ((S.moritaGamma 2).obj (q, op (bindingShape 0 1))) _⦋0⦌} (η : ⦋0⦌ ⟶ ⦋1⦌)
    {e : ((S.moritaGamma 2).obj (q, op (bindingShape 0 0))) _⦋0⦌}
    (h : S.restrictPoint (bindingMap (𝟙 ⦋0⦌) η) E = e) :
    S.restrictPoint (bindingMap (𝟙 ⦋1⦌) η)
        (S.restrictPoint (bindingMap (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋1⦌)) E) =
      S.restrictPoint (bindingMap (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌)) e := by
  rw [← h, restrictPoint_restrictPoint, restrictPoint_restrictPoint, bindingMap_comm]

/-- Restricting a chain, as a chain. -/
theorem res_ofPoint_groundObj (θ : ⦋0⦌ ⟶ ⦋1⦌) (d : ⦋0⦌ ⟶ ⦋1⦌) (hd : θ = d) {e : CellPoint S 0 0}
    {E : CellPoint S 1 0} (h : S.restrictPoint (bindingMap d (𝟙 ⦋0⦌)) E = e) :
    (groundCalculus (isSegalDiagram_bindingCells S hgood)).res θ
        (Fam.ofPoint (groundObj S hgood ((1 : ℕ) : SegalGamma) 1 E)) =
      Fam.ofPoint (groundObj S hgood ((1 : ℕ) : SegalGamma) 0 e) := by
  subst hd h
  refine (Fam.ofPoint_res _ _).trans (congrArg Fam.ofPoint ?_)
  exact (map_groundObj S hgood (𝟙 _) θ E).trans (by simp [imagePoint])

/-- The chain of the ground chain of a point. -/
theorem ob_ofPoint_groundObj {j a : ℕ}
    (e : ((S.moritaGamma 2).obj (toCanonGamma.obj (j : SegalGamma), op (bindingShape a 0))) _⦋0⦌) :
    (groundHom (isSegalDiagram_bindingCells S hgood)).ob
        (Fam.ofPoint (groundObj S hgood (j : SegalGamma) a e)) =
      Fam.ofPoint (chainObj S hgood (j : SegalGamma) a e) :=
  (mapFam_ofPoint _ _).trans (congrArg Fam.ofPoint (groundMap_groundObj S hgood e))

/-- A degenerate chain. -/
theorem deg_ofPoint_chainObj (e : CellPoint S 0 0) :
    (weakCalculus (isSegalDiagram_bindingCells S hgood)).deg 1
        (Fam.ofPoint (chainObj S hgood ((1 : ℕ) : SegalGamma) 0 e)) =
      Fam.ofPoint (chainObj S hgood ((1 : ℕ) : SegalGamma) 1
        (S.restrictPoint (bindingMap (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌)) e)) := by
  refine (Fam.ofPoint_res _ _).trans (congrArg Fam.ofPoint ?_)
  exact (map_chainObj S hgood (𝟙 _) _ e).trans (by simp [imagePoint])

/-- The arrow of totals of a square of one entry. -/
noncomputable abbrev squareArrow {a : ℕ} (x : CellPoint S a 1) {e e' : CellPoint S a 0}
    (h₁ : S.restrictPoint (bindingMap (𝟙 _) (SimplexCategory.δ 1)) x = e)
    (h₀ : S.restrictPoint (bindingMap (𝟙 _) (SimplexCategory.δ 0)) x = e') :
    (weakCalculus (isSegalDiagram_bindingCells S hgood)).Mor a :=
  Mor.ofArrow (hasSegalEquivalences_hoFunctor (isSegalDiagram_bindingCells S hgood))
    (squareHom S hgood x h₁ h₀)

/-- Restricting a square, as a square. -/
theorem resM_squareArrow {a a' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (x : CellPoint S a 1)
    {e e' : CellPoint S a 0}
    (h₁ : S.restrictPoint (bindingMap (𝟙 _) (SimplexCategory.δ 1)) x = e)
    (h₀ : S.restrictPoint (bindingMap (𝟙 _) (SimplexCategory.δ 0)) x = e')
    {y : CellPoint S a' 1} (hy : S.restrictPoint (bindingMap θ (𝟙 ⦋1⦌)) x = y)
    {d d' : CellPoint S a' 0}
    (k₁ : S.restrictPoint (bindingMap (𝟙 _) (SimplexCategory.δ 1)) y = d)
    (k₀ : S.restrictPoint (bindingMap (𝟙 _) (SimplexCategory.δ 0)) y = d') :
    (weakCalculus (isSegalDiagram_bindingCells S hgood)).resM θ (squareArrow S hgood x h₁ h₀) =
      squareArrow S hgood y k₁ k₀ := by
  refine (Mor.resM_ofArrow _ θ.op _).trans (ofArrow_congr_arrow _ _ _ _ ?_)
  refine (arrow_map_squareHom S hgood (𝟙 _) θ x h₁ h₀).trans ?_
  rw [arrow_squareHom, ← hy]
  simp [imagePoint]

/-- The square of a degenerate point is an identity. -/
theorem squareArrow_eq_one {a : ℕ} (e : CellPoint S a 0) (x : CellPoint S a 1)
    (hx : x = S.restrictPoint (bindingMap (𝟙 _) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) e)
    {e₁ e₀ : CellPoint S a 0}
    (h₁ : S.restrictPoint (bindingMap (𝟙 _) (SimplexCategory.δ 1)) x = e₁)
    (h₀ : S.restrictPoint (bindingMap (𝟙 _) (SimplexCategory.δ 0)) x = e₀) :
    squareArrow S hgood x h₁ h₀ =
      (weakCalculus (isSegalDiagram_bindingCells S hgood)).one
        (Fam.ofPoint (chainObj S hgood ((1 : ℕ) : SegalGamma) a e)) := by
  refine Eq.trans (ofArrow_congr_arrow _ _ _ (𝟙 (chainObj S hgood _ a e)) ?_) (Mor.ofArrow_id _ _)
  refine (arrow_squareHom S hgood x h₁ h₀).trans (Eq.trans ?_
    ((HoPoint.arrow_id _).trans (HoArrow.id_eq_ofEdge _)).symm)
  rw [hx, ← toCells_restrictPoint_second]
  exact congrArg HoArrow.ofEdge (congrArg
    (fun d : ⦋1⦌ ⟶ ⦋0⦌ => ((((moritaCells S 2 1).obj _).obj (op ⦋a⦌)).map d.op).app (op ⦋0⦌)
      ((toCells S _ a 0).app (op ⦋0⦌) e)) (Subsingleton.elim _ _))

/-- A triangle pastes two squares. -/
theorem squareArrow_comp {a : ℕ} {x y v : CellPoint S a 1} {T : CellPoint S a 2}
    {d₀ d₁ d₂ : CellPoint S a 0}
    (hx : S.restrictPoint (bindingMap (𝟙 _) (SimplexCategory.δ 2)) T = x)
    (hy : S.restrictPoint (bindingMap (𝟙 _) (SimplexCategory.δ 0)) T = y)
    (hv : S.restrictPoint (bindingMap (𝟙 _) (SimplexCategory.δ 1)) T = v)
    (hx₁ : S.restrictPoint (bindingMap (𝟙 _) (SimplexCategory.δ 1)) x = d₀)
    (hx₀ : S.restrictPoint (bindingMap (𝟙 _) (SimplexCategory.δ 0)) x = d₁)
    (hy₁ : S.restrictPoint (bindingMap (𝟙 _) (SimplexCategory.δ 1)) y = d₁)
    (hy₀ : S.restrictPoint (bindingMap (𝟙 _) (SimplexCategory.δ 0)) y = d₂)
    (hv₁ : S.restrictPoint (bindingMap (𝟙 _) (SimplexCategory.δ 1)) v = d₀)
    (hv₀ : S.restrictPoint (bindingMap (𝟙 _) (SimplexCategory.δ 0)) v = d₂) :
    (weakCalculus (isSegalDiagram_bindingCells S hgood)).comp (squareArrow S hgood x hx₁ hx₀)
        (squareArrow S hgood y hy₁ hy₀) rfl = squareArrow S hgood v hv₁ hv₀ := by
  refine (Mor.ofArrow_comp _ _ _).symm.trans (congrArg (Mor.ofArrow _) ?_)
  have ht : ∀ i, (((((moritaCells S 2 1).obj ((1 : ℕ) : SegalGamma)).obj (op ⦋a⦌))).δ i).app
      (op ⦋0⦌) ((toCells S _ a 2).app (op ⦋0⦌) T) =
        (toCells S _ a 1).app (op ⦋0⦌)
          (S.restrictPoint (bindingMap (𝟙 _) (SimplexCategory.δ i)) T) :=
    fun i => toCells_restrictPoint_second S (SimplexCategory.δ i) T
  exact HoPoint.edgeHom_comp _ ((ht 2).trans (congrArg _ hx)) ((ht 0).trans (congrArg _ hy))
    ((ht 1).trans (congrArg _ hv)) _ _ _ _ _ _

/-- The arrow of a path in the ground diagram, among the cells. -/
theorem arrow_map_pathFold {e : CellPoint S 0 0}
    (γ : ((S.moritaGamma 2).obj
      (toCanonGamma.obj ((1 : ℕ) : SegalGamma), op (bindingShape 0 0))) _⦋1⦌)
    (h₁ : ((S.moritaGamma 2).obj
      (toCanonGamma.obj ((1 : ℕ) : SegalGamma), op (bindingShape 0 0))).δ 1 γ = e)
    (h₀ : ((S.moritaGamma 2).obj
      (toCanonGamma.obj ((1 : ℕ) : SegalGamma), op (bindingShape 0 0))).δ 0 γ = foldImage S z) :
    ∃ v : Fam.fold (chainObj S hgood ((1 : ℕ) : SegalGamma) 0 e) ⟶
        Fam.fold (chainObj S hgood (k : SegalGamma) 0 z),
      (groundHom (isSegalDiagram_bindingCells S hgood)).mor (pathFold S hgood γ h₁ h₀) =
          Mor.ofFold (hasSegalEquivalences_hoFunctor (isSegalDiagram_bindingCells S hgood)) v ∧
        HoPoint.arrow v = (pathArrow (SSet.yonedaEquiv.symm γ ≫ toCells S _ 0 0)).map
          (constMap (((moritaCells S 2 1).obj ((1 : ℕ) : SegalGamma)).obj (op ⦋0⦌))) := by
  have e₁ := (Fam.fold_one (chainObj S hgood ((1 : ℕ) : SegalGamma) 0 e)).trans
    (groundMap_groundObj S hgood e).symm
  have e₀ := (groundMap_groundObj S hgood (foldImage S z)).trans
    (map_chainObj S hgood (SegalGamma.foldMorphism k) (𝟙 ⦋0⦌) z).symm
  refine ⟨eqToHom e₁ ≫ _ ≫ eqToHom e₀, (Mor.map_ofFold _ _ _ _).trans (ofFold_congr_arrow
    (isSegalDiagram_bindingCells S hgood) _ _ _ (groundMap_groundObj S hgood e)
    (groundMap_groundObj S hgood z) ((HoPoint.arrow_congr _ _ _).trans
      ((HoPoint.arrow_map_congr _ _ _ _).trans (HoPoint.arrow_congr e₁ _ e₀).symm))),
    (HoPoint.arrow_congr e₁ _ e₀).trans (arrow_groundMap_groundPath S hgood γ h₁ h₀)⟩

/-- The identification is natural in the second index. -/
theorem toCells_comp_map (η : ⦋0⦌ ⟶ ⦋1⦌) :
    toCells S ((1 : ℕ) : SegalGamma) 0 1 ≫
        (((moritaCells S 2 1).obj ((1 : ℕ) : SegalGamma)).obj (op ⦋0⦌)).map η.op =
      (S.moritaGamma 2).map (Prod.mkHom (𝟙 _) (bindingMap (𝟙 ⦋0⦌) η).op) ≫
        toCells S ((1 : ℕ) : SegalGamma) 0 0 := by
  change (S.moritaGamma 2).map (Prod.mkHom (𝟙 _) (cellShapeHom 0 1).op) ≫
      (S.moritaGamma 2).map (Prod.mkHom (𝟙 _) ((cellIndexFunctor 1 3).map
        (Prod.mkHom (𝟙 ⦋0⦌) η : (⦋0⦌, ⦋0⦌) ⟶ (⦋0⦌, ⦋1⦌))).op) =
    (S.moritaGamma 2).map (Prod.mkHom (𝟙 _) (bindingMap (𝟙 ⦋0⦌) η).op) ≫
      (S.moritaGamma 2).map (Prod.mkHom (𝟙 _) (cellShapeHom 0 0).op)
  simp only [← Functor.map_comp]
  refine congrArg (S.moritaGamma 2).map (Prod.ext (by simp) ?_)
  simp only [prod_comp, ← op_comp]
  exact congrArg Quiver.Hom.op (cellShapeHom_naturality (𝟙 ⦋0⦌) η)

/-- A path of edges is a commutative square of the homotopy category of its row. -/
theorem comp_eq_comp_of_cellPath
    (γ : ((S.moritaGamma 2).obj
      (toCanonGamma.obj ((1 : ℕ) : SegalGamma), op (bindingShape 0 1))) _⦋1⦌)
    {p q p' q' : HoPoint ((isSegalDiagram_bindingCells S hgood).row ((1 : ℕ) : SegalGamma) (op ⦋0⦌))}
    (f : p ⟶ q) (hf : HoPoint.arrow f = HoArrow.ofEdge
      ((toCells S ((1 : ℕ) : SegalGamma) 0 1).app (op ⦋0⦌) (((S.moritaGamma 2).obj
        (toCanonGamma.obj ((1 : ℕ) : SegalGamma), op (bindingShape 0 1))).δ 1 γ)))
    (g : p' ⟶ q') (hg : HoPoint.arrow g = HoArrow.ofEdge
      ((toCells S ((1 : ℕ) : SegalGamma) 0 1).app (op ⦋0⦌) (((S.moritaGamma 2).obj
        (toCanonGamma.obj ((1 : ℕ) : SegalGamma), op (bindingShape 0 1))).δ 0 γ)))
    (u : p ⟶ p') (hu : HoPoint.arrow u =
      (pathArrow (SSet.yonedaEquiv.symm (endPath S 1 γ) ≫ toCells S _ 0 0)).map
        (constMap (((moritaCells S 2 1).obj ((1 : ℕ) : SegalGamma)).obj (op ⦋0⦌))))
    (v : q ⟶ q') (hv : HoPoint.arrow v =
      (pathArrow (SSet.yonedaEquiv.symm (endPath S 0 γ) ≫ toCells S _ 0 0)).map
        (constMap (((moritaCells S 2 1).obj ((1 : ℕ) : SegalGamma)).obj (op ⦋0⦌)))) :
    f ≫ v = u ≫ g := by
  have hend : ∀ i : Fin 2, SSet.yonedaEquiv.symm (endPath S i γ) ≫ toCells S _ 0 0 =
      (SSet.yonedaEquiv.symm γ ≫ toCells S ((1 : ℕ) : SegalGamma) 0 1) ≫
        (((moritaCells S 2 1).obj ((1 : ℕ) : SegalGamma)).obj (op ⦋0⦌)).map
          (SimplexCategory.δ i).op := fun i => by
    rw [Category.assoc, toCells_comp_map, ← Category.assoc]
    exact congrArg (· ≫ toCells S _ 0 0) (SSet.yonedaEquiv_symm_comp γ _).symm
  refine HoPoint.comp_eq_comp_of_edgePath
    (SSet.yonedaEquiv.symm γ ≫ toCells S ((1 : ℕ) : SegalGamma) 0 1)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ toCells S _ 0 1)
      (intervalVertex_zero_comp_edge (SSet.Edge.mk' γ))).trans (SSet.const_comp _ _)))
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ toCells S _ 0 1)
      (intervalVertex_one_comp_edge (SSet.Edge.mk' γ))).trans (SSet.const_comp _ _)))
    _ _ ((hend 1).trans ?_) ((hend 0).trans ?_) f hf g hg u hu v hv
  · rw [show SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 by decide]
  · rw [show SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 by decide]

/-- A path of edges is a commutative square of chains. -/
theorem comp_edgeArrow_eq {e e' : CellPoint S 0 0} (Ev c : CellPoint S 0 1)
    (k₁ : S.restrictPoint (bindingMap (𝟙 ⦋0⦌) (SimplexCategory.δ 1)) Ev = e)
    (k₀ : S.restrictPoint (bindingMap (𝟙 ⦋0⦌) (SimplexCategory.δ 0)) Ev = e')
    (h₁ : S.restrictPoint (bindingMap (𝟙 ⦋0⦌) (SimplexCategory.δ 1)) c = foldImage S z)
    (h₀ : S.restrictPoint (bindingMap (𝟙 ⦋0⦌) (SimplexCategory.δ 0)) c = foldImage S z')
    (γ : ((S.moritaGamma 2).obj
      (toCanonGamma.obj ((1 : ℕ) : SegalGamma), op (bindingShape 0 1))) _⦋1⦌)
    (hγ₁ : ((S.moritaGamma 2).obj
      (toCanonGamma.obj ((1 : ℕ) : SegalGamma), op (bindingShape 0 1))).δ 1 γ = Ev)
    (hγ₀ : ((S.moritaGamma 2).obj
      (toCanonGamma.obj ((1 : ℕ) : SegalGamma), op (bindingShape 0 1))).δ 0 γ = c) :
    ∀ (A : (weakCalculus (isSegalDiagram_bindingCells S hgood)).Mor 0)
      (_ : A = squareArrow S hgood Ev k₁ k₀) h h',
      (weakCalculus (isSegalDiagram_bindingCells S hgood)).comp
        ((groundHom (isSegalDiagram_bindingCells S hgood)).mor (pathFold S hgood (endPath S 1 γ)
          ((δ_endPath S 1 1 γ hγ₁).trans k₁) ((δ_endPath S 1 0 γ hγ₀).trans h₁)))
        (edgeArrow S hgood c h₁ h₀) h =
      (weakCalculus (isSegalDiagram_bindingCells S hgood)).comp A
        ((groundHom (isSegalDiagram_bindingCells S hgood)).mor (pathFold S hgood (endPath S 0 γ)
          ((δ_endPath S 0 1 γ hγ₁).trans k₀) ((δ_endPath S 0 0 γ hγ₀).trans h₀))) h' := by
  rintro A rfl h h'
  obtain ⟨u, eu, hu⟩ := arrow_map_pathFold S hgood (endPath S 1 γ)
    ((δ_endPath S 1 1 γ hγ₁).trans k₁) ((δ_endPath S 1 0 γ hγ₀).trans h₁)
  obtain ⟨u', eu', hu'⟩ := arrow_map_pathFold S hgood (endPath S 0 γ)
    ((δ_endPath S 0 1 γ hγ₁).trans k₀) ((δ_endPath S 0 0 γ hγ₀).trans h₀)
  have ev := ofArrow_eq_ofFold (isSegalDiagram_bindingCells S hgood)
    (hasSegalEquivalences_hoFunctor (isSegalDiagram_bindingCells S hgood))
    (squareHom S hgood Ev k₁ k₀)
    (eqToHom (Fam.fold_one _) ≫ squareHom S hgood Ev k₁ k₀ ≫ eqToHom (Fam.fold_one _).symm)
    (HoPoint.arrow_congr _ _ _)
  subst hγ₁ hγ₀
  exact (ofFold_comp_eq_comp (isSegalDiagram_bindingCells S hgood) _ ev eu' eu rfl
    (comp_eq_comp_of_cellPath S hgood γ
      _ ((HoPoint.arrow_congr _ _ _).trans (arrow_squareHom S hgood _ k₁ k₀))
      _ ((HoPoint.arrow_congr _ _ _).trans (arrow_squareHom S hgood _ h₁ h₀)) _ hu _ hu') h' h).symm

/-- **Binding data of chains.** -/
noncomputable def bindingChains (H : BindingSquares S w w' t Eh Ev s s') (c : CellPoint S 0 1)
    (h₁ : S.restrictPoint (bindingMap (𝟙 ⦋0⦌) (SimplexCategory.δ 1)) c = foldImage S z)
    (h₀ : S.restrictPoint (bindingMap (𝟙 ⦋0⦌) (SimplexCategory.δ 0)) c = foldImage S z')
    (γ : ((S.moritaGamma 2).obj
      (toCanonGamma.obj ((1 : ℕ) : SegalGamma), op (bindingShape 0 1))) _⦋1⦌)
    (hγ₁ : ((S.moritaGamma 2).obj
      (toCanonGamma.obj ((1 : ℕ) : SegalGamma), op (bindingShape 0 1))).δ 1 γ = Ev)
    (hγ₀ : ((S.moritaGamma 2).obj
      (toCanonGamma.obj ((1 : ℕ) : SegalGamma), op (bindingShape 0 1))).δ 0 γ = c) :
    BindingData (groundHom (isSegalDiagram_bindingCells S hgood)).toHom
      (edgeArrow S hgood c h₁ h₀) (Fam.ofPoint (groundObj S hgood (k : SegalGamma) 0 z))
      (Fam.ofPoint (groundObj S hgood (l : SegalGamma) 0 z')) where
  E := Fam.ofPoint (groundObj S hgood ((1 : ℕ) : SegalGamma) 1 Eh)
  p := pathFold S hgood (endPath S 1 γ) ((δ_endPath S 1 1 γ hγ₁).trans H.side_start)
    ((δ_endPath S 1 0 γ hγ₀).trans h₁)
  o := pathFold S hgood (endPath S 0 γ) ((δ_endPath S 0 1 γ hγ₁).trans H.side_end)
    ((δ_endPath S 0 0 γ hγ₀).trans h₀)
  src_p := (res_ofPoint_groundObj S hgood _ _ (by decide) H.edge_start).symm
  src_o := (res_ofPoint_groundObj S hgood _ _ (by decide) H.edge_end).symm
  tgt_p := rfl
  tgt_o := rfl
  f := squareArrow S hgood w H.start_snd H.end_snd
  f' := squareArrow S hgood w' H.start_snd' H.end_snd'
  src_f := (ob_ofPoint_groundObj S hgood Eh).symm
  tgt_f := ((congrArg _ (ob_ofPoint_groundObj S hgood s')).trans
    (deg_ofPoint_chainObj S hgood s')).symm
  f₁ := (resM_squareArrow S hgood _ w _ _
      ((congrArg (fun d => S.restrictPoint (bindingMap d (𝟙 ⦋1⦌)) w)
        (show vtx ![1] _ = SimplexCategory.δ 0 by decide)).trans H.end_fst) rfl rfl).trans
    ((squareArrow_eq_one S hgood s' _ rfl _ _).trans
      (congrArg _ (ob_ofPoint_groundObj S hgood s').symm))
  src_f' := ((congrArg _ (ob_ofPoint_groundObj S hgood s)).trans
    (deg_ofPoint_chainObj S hgood s)).symm
  tgt_f' := rfl
  f'₀ := (resM_squareArrow S hgood _ w' _ _
      ((congrArg (fun d => S.restrictPoint (bindingMap d (𝟙 ⦋1⦌)) w')
        (show vtx ![0] _ = SimplexCategory.δ 1 by decide)).trans H.start_fst') rfl rfl).trans
    ((squareArrow_eq_one S hgood s _ rfl _ _).trans
      (congrArg _ (ob_ofPoint_groundObj S hgood s).symm))
  f'₁ := (resM_squareArrow S hgood _ w' _ _
      ((congrArg (fun d => S.restrictPoint (bindingMap d (𝟙 ⦋1⦌)) w')
        (show vtx ![1] _ = SimplexCategory.δ 0 by decide)).trans H.end_fst')
      H.side_start H.side_end).trans
    (resM_squareArrow S hgood _ w _ _
      ((congrArg (fun d => S.restrictPoint (bindingMap d (𝟙 ⦋1⦌)) w)
        (show vtx ![0] _ = SimplexCategory.δ 1 by decide)).trans H.start_fst)
      H.side_start H.side_end).symm
  paste h :=
    (squareArrow_comp S hgood H.paste_first H.paste_second H.paste_outer H.start_snd'
      H.end_snd' H.start_snd H.end_snd (restrictPoint_deg S _ H.side_start)
      (restrictPoint_deg S _ H.side_end)).trans
    ((congrArg (SquareData.degM _ 1) (resM_squareArrow S hgood _ w _ _
      ((congrArg (fun d => S.restrictPoint (bindingMap d (𝟙 ⦋1⦌)) w)
        (show vtx ![0] _ = SimplexCategory.δ 1 by decide)).trans H.start_fst)
      H.side_start H.side_end)).trans
      (resM_squareArrow S hgood _ Ev H.side_start H.side_end rfl
        (restrictPoint_deg S _ H.side_start) (restrictPoint_deg S _ H.side_end))).symm
  link h h' := comp_edgeArrow_eq S hgood Ev c H.side_start H.side_end h₁ h₀ γ hγ₁ hγ₀ _
    (resM_squareArrow S hgood (vtx ![0]) w H.start_snd H.end_snd
      ((congrArg (fun d => S.restrictPoint (bindingMap d (𝟙 ⦋1⦌)) w)
        (show vtx ![0] (by decide) = SimplexCategory.δ 1 by decide)).trans H.start_fst)
      H.side_start H.side_end) h h'

end HigherCat.Bridge
