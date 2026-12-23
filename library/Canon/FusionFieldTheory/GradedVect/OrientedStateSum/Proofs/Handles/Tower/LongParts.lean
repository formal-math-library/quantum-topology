/-
The long part of a cut surface, moved, is the cell of its closed cell followed by the chain.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ValuesChain
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.FixedParts

/-!
# Long parts as closed cells

Let a member of natural surfaces have, on an edge between two vertices at the point, the line of a
closed cell as its face, and let its values over the interval be those of the natural paths.  If
the join of the chain of the closed cells is, at this cell, the path of that line, then the part
of the surface on the edge, moved along the values, is the cell of the closed cell followed by the
cell of its chain.

## Main results

* `FusionFieldTheory.CosliceTwo.SquareValues.surfaceHomAt_fixedHomAt_eq_closed`: **long parts.**
-/

open CategoryTheory CategoryTheory.Bicategory MonoidalCategory Simplicial Opposite HigherCat
  HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Codiagonal (pairIndex IsBelow)
open FusionFieldTheory.Handles (memberPath)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.CosliceTwo.SquareValues

variable {Z : Canon.GammaSpace.{0} 3} {m : ℕ} {z : ((levelsTotal Z m ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  (V : SquareValues (endsDomain Z m (totalPoint Z m z)) Y)
  {hW : IsMarked (pinnedMark (stepSpace Y))} {p : ((surfaces Z m z).obj (op ⦋0⦌)) _⦋0⦌}
  {x : 𝟙_ _ ⟶ endsDomain Z m (totalPoint Z m z)}
  (hx : markOfMap x = (surfaceData p).point (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_self _))

/-- **The part of a surface on the face of a closed cell, moved, is the cell of the closed cell
followed by the cell of its chain.** -/
theorem surfaceHomAt_fixedHomAt_eq_closed {A : SimplexCategoryᵒᵖ ⥤ SSet.{0}}
    {G : A ⟶ surfaces Z m z} {q : A ⟶ Canon.pathDiagram (values Y)} {W W₀ : SSet.{0}}
    {j : W ⟶ (surfaces Z m z).obj (op ⦋1⦌)}
    (hj : ∀ i : ⦋0⦌ ⟶ ⦋1⦌, j ≫ (surfaces Z m z).map i.op = SSet.const p)
    {G' U : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {i : U ⟶ G'}
    {c : endsDomain Z m (totalPoint Z m z) ⟶ G'} {p₀ : W ⟶ W₀} {S₀ : RectangleMaps G' W₀ ⦋1⦌}
    (K : ChainData (surfaceMaps j) (atChain 0 _ ≫ V.value) x i c p₀ S₀)
    (hp : K.path = (atChain 0 _ ≫ V.value) ≫ constPaths Y)
    {d : W _⦋0⦌} {y : (A.obj (op ⦋1⦌)) _⦋0⦌}
    (hy : j.app (op ⦋0⦌) d = (G.app (op ⦋1⦌)).app (op ⦋0⦌) y)
    (hK : ∀ hR₁ : (pathMaps q y).HasVertices fun _ ↦ V.pointMark p,
      memberPath (K.joinHomotopy ⟨V.head_start, V.head_end⟩ (V.markOfMap_value hx)) d =
        pinnedSide ⟨V.head_start, V.head_end⟩ hR₁)
    {N : ℕ} {ξ : (A.obj (op ⦋N⦌)) _⦋0⦌} {a b : Fin (N + 1)} (hab : a ≤ b)
    (hξ : (A.map (SimplexCategory.mkOfLe a b hab).op).app (op ⦋0⦌) ξ = y)
    {μ : (⦋0⦌ ⟶ ⦋N⦌) → levelPoint (stepSpace Y) 0} (hR : (pathMaps q ξ).HasVertices μ)
    {D' : RectangleData (endsDomain Z m (totalPoint Z m z)) ⦋N⦌}
    (k₀ : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋N⦌) (g : b' ⟶ ⦋N⦌) (h : IsBelow f g),
      intervalVertex 0 ≫ (pathMaps q ξ).map f g h = SSet.const (V.rectValue
        (surfaceData ((G.app (op ⦋N⦌)).app (op ⦋0⦌) ξ)) (SimplexCategory.const b' ⦋1⦌ 0) f g h))
    (k₁ : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋N⦌) (g : b' ⟶ ⦋N⦌) (h : IsBelow f g),
      intervalVertex 1 ≫ (pathMaps q ξ).map f g h =
        SSet.const (V.rectValue D' (SimplexCategory.const b' ⦋1⦌ 0) f g h))
    (ea : V.circleObj (surfaceData ((G.app (op ⦋N⦌)).app (op ⦋0⦌) ξ)) a = V.pointObj (hW := hW) p)
    (eb : V.circleObj (surfaceData ((G.app (op ⦋N⦌)).app (op ⦋0⦌) ξ)) b = V.pointObj (hW := hW) p)
    (ea' : V.circleObj D' a = V.pointObj (hW := hW) p)
    (eb' : V.circleObj D' b = V.pointObj (hW := hW) p)
    (ho : V.lastObj (surfaceData ((G.app (op ⦋N⦌)).app (op ⦋0⦌) ξ)) = V.pointEnd (hW := hW) p)
    (ha : (V.pointCircle (hW := hW) p).edge = (V.circleArr (hW := hW)
      (surfaceData ((G.app (op ⦋N⦌)).app (op ⦋0⦌) ξ)) a a le_rfl).edge)
    (hb : (V.pointCircle (hW := hW) p).edge = (V.circleArr (hW := hW)
      (surfaceData ((G.app (op ⦋N⦌)).app (op ⦋0⦌) ξ)) b b le_rfl).edge) :
    ∃ h : V.sideHomAt D' a b hab ea' eb' = V.closedRowsSide hx K (p₀.app (op ⦋0⦌) d),
      (V.surfaceHomAt (surfaceData ((G.app (op ⦋N⦌)).app (op ⦋0⦌) ξ)) a b hab ea eb ho ha hb ≫
          V.fixedHomAt hR k₀ k₁ a b hab ea eb ea' eb' ▷ V.pointCircle p) ≫
          eqToHom (congrArg (· ≫ V.pointCircle p) h) =
        V.closedHom hj d ≫ V.closedChain hx hj K d ▷ V.pointCircle p := by
  let φ := SimplexCategory.mkOfLe a b hab
  let D := surfaceData ((G.app (op ⦋N⦌)).app (op ⦋0⦌) ξ)
  let D₁ := surfaceData (j.app (op ⦋0⦌) d)
  have hD : D.comap φ = D₁ :=
    (surfaceData_map φ _).symm.trans (congrArg surfaceData
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (G.naturality φ.op) (op ⦋0⦌)) ξ).symm.trans
        ((congrArg ((G.app (op ⦋1⦌)).app (op ⦋0⦌)) hξ).trans hy.symm)))
  have he : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋1⦌) (g : b' ⟶ ⦋1⦌) (h : IsBelow f g),
      (pathMaps q ξ).map (f ≫ φ) (g ≫ φ) (h.postcomp φ) = (pathMaps q y).map f g h :=
    fun f g h ↦ (pathMaps_face q φ ξ f g h).trans
      (congrArg (fun t ↦ (pathMaps q t).map f g h) hξ)
  have hμ : ∀ l : ⦋0⦌ ⟶ ⦋1⦌, μ (l ≫ φ) = V.pointMark p := fun l ↦ by
    refine (eq_of_const_eq (((SSet.comp_const (intervalVertex 0) _).symm.trans
      (congrArg (intervalVertex 0 ≫ ·) (hR (l ≫ φ)).symm)).trans
        (k₀ _ _ (isBelow_self _)))).trans ?_
    obtain ⟨v, rfl⟩ : ∃ v : Fin 2, l = SimplexCategory.const ⦋0⦌ ⦋1⦌ v :=
      ⟨l.toOrderHom 0, SimplexCategory.eq_const_of_zero l⟩
    refine Eq.trans ?_ (V.pointMark_eq (hW := hW)).symm
    fin_cases v
    exacts [congrArg MarkedBicat.mark ea, congrArg MarkedBicat.mark eb]
  have hR₁ : (pathMaps q y).HasVertices fun _ ↦ V.pointMark p := fun v ↦
    (he v v (isBelow_self v)).symm.trans ((hR (v ≫ φ)).trans (congrArg SSet.const (hμ v)))
  have l₀ : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋1⦌) (g : b' ⟶ ⦋1⦌) (h : IsBelow f g),
      intervalVertex 0 ≫ (pathMaps q y).map f g h =
        SSet.const (V.rectValue D₁ (SimplexCategory.const b' ⦋1⦌ 0) f g h) := fun {a' b'} f g h ↦
    ((congrArg (intervalVertex 0 ≫ ·) (he f g h)).symm.trans (k₀ _ _ (h.postcomp φ))).trans
      (congrArg (fun t ↦ SSet.const (V.rectValue t (SimplexCategory.const b' ⦋1⦌ 0) f g h)) hD)
  have l₁ : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋1⦌) (g : b' ⟶ ⦋1⦌) (h : IsBelow f g),
      intervalVertex 1 ≫ (pathMaps q y).map f g h =
        SSet.const (V.rectValue (D'.comap φ) (SimplexCategory.const b' ⦋1⦌ 0) f g h) :=
    fun f g h ↦ (congrArg (intervalVertex 1 ≫ ·) (he f g h)).symm.trans (k₁ _ _ (h.postcomp φ))
  obtain ⟨h₂, hcell⟩ := V.surfaceHomAt_fixedHomAt_comap hR hR₁ k₀ k₁ l₀ l₁ hab hD rfl he hμ ea eb
    ea' eb' ho ha hb (V.circleObj_congr _ _ (point_vertex hj d 0))
    (V.circleObj_congr _ _ (point_vertex hj d 1)) ((V.circleObj_comap D' φ 0).trans ea')
    ((V.circleObj_comap D' φ 1).trans eb') (V.lastObj_congr _ _)
    (V.edge_circleArr_congr _ _ (point_vertex hj d 0)).symm
    (V.edge_circleArr_congr _ _ (point_vertex hj d 1)).symm
  have hrow : V.fixedRow hR₁ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
      (SimplexCategory.mkOfLe (0 : Fin 2) 1 (by decide))
        (isBelow_vertexLe (mkOfLe_le (by decide) le_rfl)) =
      memberPath (K.joinHomotopy ⟨V.head_start, V.head_end⟩ (V.markOfMap_value hx)) d := by
    have hid : SimplexCategory.mkOfLe (0 : Fin 2) 1 (by decide) = 𝟙 ⦋1⦌ :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by fin_cases x <;> rfl))
    refine (V.fixedRow_eq_pinnedSide hR₁ (by decide) hR₁ (fun f g h ↦ ?_) fun _ ↦ rfl).trans
      (hK hR₁).symm
    exact (pathMaps q y).map_congr ((congrArg (f ≫ ·) hid).trans (Category.comp_id f))
      ((congrArg (g ≫ ·) hid).trans (Category.comp_id g)) _ _
  have h₁ : V.sideHomAt (D'.comap φ) 0 1 (by decide) ((V.circleObj_comap D' φ 0).trans ea')
      ((V.circleObj_comap D' φ 1).trans eb') = V.closedRowsSide hx K (p₀.app (op ⦋0⦌) d) :=
    MarkedArr.ext' (((congrArg SSet.yonedaEquiv (V.comp_fixedRow hR₁ _ (D'.comap φ) l₁ _ _ _)).trans
      (SSet.yonedaEquiv_const _)).symm.trans ((congrArg (pathEnd · 1) hrow).trans
        (Handles.pathEnd_memberPath _ (K.incl_one_joinHomotopy _ _) d)))
  have transport : ∀ {a b : MarkedBicat hW} {f g g' : a ⟶ b} (u : f ⟶ g) (v : f ⟶ g') (e : g = g'),
      HoPoint.arrow (hZ := hW.isPinned.segal 1) u = HoPoint.arrow (hZ := hW.isPinned.segal 1) v →
        u ≫ eqToHom e = v := by
    rintro a b f g g' u v rfl e
    exact (Category.comp_id u).trans (HoPoint.arrow_injective e)
  have hfix : V.fixedHomAt hR₁ l₀ l₁ 0 1 (by decide) (V.circleObj_congr _ _ (point_vertex hj d 0))
      (V.circleObj_congr _ _ (point_vertex hj d 1)) ((V.circleObj_comap D' φ 0).trans ea')
      ((V.circleObj_comap D' φ 1).trans eb') ≫ eqToHom h₁ = V.closedChain hx hj K d := by
    refine transport _ _ h₁ ?_
    unfold fixedHomAt fixedSideCell closedChain
    refine (HoPoint.arrow_pathCell _ _ _).trans (Eq.trans ?_ (K.arrow_chainCell _ _ _ hp _).symm)
    exact congrArg (fun t ↦ (pathArrow t).map (constMap _)) hrow
  refine ⟨h₂.symm.trans h₁, ?_⟩
  have gen : ∀ {f o : MarkedBicat hW} {g : f ⟶ f} {t s r : f ⟶ f} {c c' : f ⟶ o} (σ : c ⟶ g ≫ c')
      (α : g ⟶ t) (e : t = s) (e' : t = r) (γ : g ⟶ r), α ≫ eqToHom e' = γ →
      ((σ ≫ α ▷ c') ≫ eqToHom (congrArg (· ≫ c') e)) ≫
        eqToHom (congrArg (· ≫ c') (e.symm.trans e')) = σ ≫ γ ▷ c' := by
    intro f o g t s r c c' σ α e e' γ hγ
    subst e e'
    simp only [eqToHom_refl, Category.comp_id] at hγ ⊢
    rw [hγ]
  rw [← hcell]
  exact gen _ _ h₂ h₁ _ hfix

end FusionFieldTheory.CosliceTwo.SquareValues
