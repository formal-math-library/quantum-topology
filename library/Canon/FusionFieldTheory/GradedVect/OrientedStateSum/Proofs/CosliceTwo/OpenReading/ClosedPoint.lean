/-
The readings of the arrows of surfaces in the base made constant at the point.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ClosedChain
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.LineJoins
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.PointedHomotopy
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.ConstantPoint

/-!
# Readings constant at the point of closed surfaces

The point of closed surfaces with ends at a unit lies, among the edges of the base family, in the
units, which are contractible.  So when values of the arrows of surfaces read in a second diagram
factor through the edges of the base up to homotopy, they do so by paths constant at the point
after the reading is made constant on the units, and with the join of surfaces to lines of the
base this gives the chain of closed surfaces.

## Main results

* `FusionFieldTheory.CosliceTwo.exists_pair_points`: points from vertices.
* `FusionFieldTheory.CosliceTwo.exists_endsBase_point`: **the point is a unit of the base.**
* `FusionFieldTheory.CosliceTwo.exists_chainData`: **joins from readings.**
* `FusionFieldTheory.CosliceTwo.exists_closedChainData`: **the joins of closed surfaces.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace HigherCat.Bridge
open CartesianMonoidalCategory (toUnit toUnit_unique)
open CobordismLow.Local (IsTarget)
open FusionFieldTheory.Codiagonal (pairIndex IsBelow)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

section Points

variable {E G U : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}

/-- The mark of the point under a vertex is the vertex. -/
theorem markOfMap_pointMapOf_vertex (e : (E.obj (op (pairIndex ⦋0⦌ ⦋0⦌))) _⦋0⦌) :
    markOfMap (pointMapOf E ((E.map zeroToPair.op).app (op ⦋0⦌) e)) = e := by
  have h : zeroToPair.op ≫ (toZero (pairIndex ⦋0⦌ ⦋0⦌)).op = 𝟙 _ :=
    Quiver.Hom.unop_inj (funext fun i ↦ by
      fin_cases i <;> exact SimplexCategory.isTerminalZero.hom_ext _ _)
  refine Eq.trans (ConcreteCategory.congr_hom (NatTrans.congr_app
    (SSet.const_comp (X := 𝟙_ SSet.{0}) ((E.map zeroToPair.op).app (op ⦋0⦌) e)
      (E.map (toZero (pairIndex ⦋0⦌ ⦋0⦌)).op)) (op ⦋0⦌)) PUnit.unit) ?_
  have hc : ∀ y : (E.obj (op (pairIndex ⦋0⦌ ⦋0⦌))) _⦋0⦌,
      ((SSet.const y : 𝟙_ SSet.{0} ⟶ _).app (op ⦋0⦌)) PUnit.unit = y := fun y ↦ by
    change (E.obj (op (pairIndex ⦋0⦌ ⦋0⦌))).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
    rw [show (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) from
      Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _),
      CategoryTheory.Functor.map_id]
    rfl
  refine (hc _).trans ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((E.map_comp zeroToPair.op (toZero (pairIndex ⦋0⦌ ⦋0⦌)).op).symm.trans
      ((congrArg (fun t ↦ E.map t) h).trans (E.map_id _))) (op ⦋0⦌)) e)

/-- **Points from vertices**: a vertex whose image is in a part gives a point whose image is a
point of the part. -/
theorem exists_pair_points (c : E ⟶ G) (i : U ⟶ G) {e : (E.obj (op (pairIndex ⦋0⦌ ⦋0⦌))) _⦋0⦌}
    {u : (U.obj (op (pairIndex ⦋0⦌ ⦋0⦌))) _⦋0⦌}
    (h : (c.app _).app (op ⦋0⦌) e = (i.app _).app (op ⦋0⦌) u) :
    ∃ (x : 𝟙_ _ ⟶ E) (z : 𝟙_ _ ⟶ U), markOfMap x = e ∧ x ≫ c = z ≫ i := by
  refine ⟨pointMapOf E ((E.map zeroToPair.op).app (op ⦋0⦌) e),
    pointMapOf U ((U.map zeroToPair.op).app (op ⦋0⦌) u), markOfMap_pointMapOf_vertex e, ?_⟩
  rw [pointMapOf_comp, pointMapOf_comp]
  refine congrArg (pointMapOf G) ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (c.naturality zeroToPair.op) (op ⦋0⦌))
    e).trans ((congrArg ((G.map zeroToPair.op).app (op ⦋0⦌)) h).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (i.naturality zeroToPair.op) (op ⦋0⦌))
        u).symm)

/-- A point of a contractible diagram is a weak equivalence. -/
theorem isLevelwiseWeakEquivalence_point (z : 𝟙_ _ ⟶ U)
    (h : ∀ q, IsWeakEquivalence (toUnit (U.obj q))) :
    Canon.IsLevelwiseWeakEquivalence z := fun q ↦ (Bridge.isWeakEquivalence_iff _).2
  (IsWeakEquivalence.of_comp_right (h q) ((congrArg IsWeakEquivalence
    (toUnit_unique (z.app q ≫ toUnit _) (𝟙 _))).mpr (isWeakEquivalence_id _)))

end Points

section Family

variable {T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)}

/-- The units among the closed edges of a family are a subdiagram. -/
theorem mono_familyUnit : Mono (familyUnit T) :=
  have : IsSplitMono (familyLabel T ⦋1⦌) :=
    IsSplitMono.mk' ⟨(T.obj (op ⦋1⦌)).map (SegalGamma.zeroHom (1 : ℕ)), by
      rw [← Functor.map_comp, SegalGamma.unitHom_comp_zeroHom, CategoryTheory.Functor.map_id]⟩
  have w : familyLabel T ⦋1⦌ ≫
      CartesianMonoidalCategory.lift (familyEnd T 1 0) (familyEnd T 1 1) =
      CartesianMonoidalCategory.lift (familyEnd T 0 0) (familyEnd T 0 1) ≫
        (familyLabel T ⦋0⦌ ⊗ₘ familyLabel T ⦋0⦌) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
      simp [(T.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ _).op).naturality]
  have e : familyUnit T ≫ hoPullbackFunctor.fst _ _ = familyLabel T ⦋1⦌ :=
    NatTrans.ext (funext fun q ↦ hoPullback.lift_fst (NatTrans.congr_app w q))
  mono_of_mono_fac e

/-- The replaced units of a family of targets are contractible. -/
theorem isWeakEquivalence_toUnit_familyUnits (hT : ∀ n, IsTarget (T.obj n))
    (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (toUnit ((((modelFamily T).obj (op ⦋1⦌)).obj ((0 : ℕ) : SegalGamma)).obj
      q)) :=
  CircleValue.isWeakEquivalence_toUnit_model_zero (hT (op ⦋1⦌)) q

end Family

section Surfaces

variable {Z : Canon.GammaSpace.{0} 3} {z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {p : ((surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋0⦌)) _⦋0⦌}
  {w : ((((familyObj (levels Z)).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌))) _⦋0⦌}
  (hpw : (lineOfSurface z₀ ⦋0⦌).app (op ⦋0⦌) p =
    ((relUnit (familyObjUnit (levels Z))).app (op (lineLevel ⦋0⦌))).app (op ⦋0⦌) w)

include hpw in
/-- **The point of closed surfaces over a unit is a unit among the edges of the base.** -/
theorem exists_endsBase_point :
    ∃ (x : 𝟙_ _ ⟶ endsDomain Z 1 (totalPoint Z 1 (totalUnitPoint z₀))) (z : 𝟙_ _ ⟶ _),
      markOfMap x = (surfaceData p).point (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_self _) ∧
        x ≫ endsBase z₀ = z ≫ familyUnit (modelFamily (baseFamily (firstTwo.obj Z))) := by
  refine exists_pair_points (endsBase z₀) _ (u := ((restrictPoint 0).app
    ((baseFamily (firstTwo.obj Z)).obj (op ⦋1⦌))).app (op ⦋0⦌)
      ((lineUnitsMap (levelsBase Z)).app (op ⦋0⦌) w)) ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (surfaceRestrict_endsBase z₀ (𝟙 ⦋0⦌)
    (𝟙 ⦋0⦌) (isBelow_self _)) (op ⦋0⦌)) p).trans ?_
  refine (congrArg (fun t ↦ (pointRestrict (baseFamily (firstTwo.obj Z))).app (op ⦋0⦌)
    ((linesMap (levelsBase Z) ⦋0⦌).app (op ⦋0⦌) t)) hpw).trans ?_
  refine (congrArg ((pointRestrict (baseFamily (firstTwo.obj Z))).app (op ⦋0⦌))
    (ConcreteCategory.congr_hom (NatTrans.congr_app (relUnit_app_map
      ((familyObjMap (levelsBase Z)).app ((0 : ℕ) : SegalGamma))
      ((familyObjMap (levelsBase Z)).app ((1 : ℕ) : SegalGamma))
      ((familyObjMap (levelsBase Z)).naturality (SegalGamma.unitHom (1 : ℕ)))
      (op (lineLevel ⦋0⦌))) (op ⦋0⦌)) w)).trans ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app relUnit_pointRestrict (op ⦋0⦌)) _

end Surfaces

section Reading

variable {E G U R Y H : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {W W₀ : SSet.{0}}
  {T : RectangleMaps E W ⦋1⦌} {v : E ⟶ Y} {x : 𝟙_ _ ⟶ E} {i : U ⟶ G} [Mono i] {c : E ⟶ G}
  {p₀ : W ⟶ W₀} {S₀ : RectangleMaps G W₀ ⦋1⦌}

/-- **Joins from readings.**  When values after a weak equivalence factor through a second diagram
up to homotopy and the point is a unit there, the values and a join of members to rows give the
chain of sides, with a reading which a moved weak equivalence carries to given values, constant
at the points. -/
theorem exists_chainData (hY : Canon.IsInjectivelyFibrant Y) (hH : Canon.IsInjectivelyFibrant H)
    {ψ : Y ⟶ H} (hψ : Canon.IsLevelwiseWeakEquivalence ψ) {z zR : 𝟙_ _ ⟶ U}
    (hz : Canon.IsLevelwiseWeakEquivalence z) (hx : x ≫ c = z ≫ i) {ι : R ⟶ G}
    {r : 𝟙_ _ ⟶ R} (hr : r ≫ ι = zR ≫ i) {κ : R ⟶ H} {g : G ⟶ H}
    (hg : SameClass (v ≫ ψ) (c ≫ g)) (hκ : SameClass (ι ≫ g) κ)
    (hT : ∀ b, T.map b b (isBelow_self b) = toUnit W ≫ x.app _)
    (L : RectangleMaps G (Δ[1] ⊗ W) ⦋1⦌)
    (h₀ : ∀ {a b : SimplexCategory} (f : a ⟶ ⦋1⦌) (g : b ⟶ ⦋1⦌) (h : IsBelow f g),
      pathSpace.incl W 0 ≫ L.map f g h = (T.postcomp c).map f g h)
    (h₁ : ∀ {a b : SimplexCategory} (f : a ⟶ ⦋1⦌) (g : b ⟶ ⦋1⦌) (h : IsBelow f g),
      pathSpace.incl W 1 ≫ L.map f g h = (S₀.precomp p₀).map f g h)
    (h₂ : ∀ b, ∃ l, L.map b b (isBelow_self b) = l ≫ i.app _)
    (hS : ∀ b, ∃ l, S₀.map b b (isBelow_self b) = l ≫ i.app _) :
    ∃ (K : ChainData T v x i c p₀ S₀) (ψ' : Y ⟶ H), SameClass ψ ψ' ∧
      markOfMap (r ≫ ι ≫ K.read) = markOfMap (x ≫ v) ∧ x ≫ v ≫ ψ' = r ≫ κ ∧
      ∃ q : R ⟶ Canon.pathDiagram H,
        q ≫ Canon.pathDiagram.eval H 0 = (ι ≫ K.read) ≫ ψ' ∧
          q ≫ Canon.pathDiagram.eval H 1 = κ ∧ r ≫ q = (r ≫ κ) ≫ constPaths H := by
  obtain ⟨g', ψ', hψ', hi, hp, ⟨q, q₀, q₁, hq⟩, q', q'₀, q'₁, hq'⟩ :=
    exists_pointed_reading hY hH v hψ c i hz hx hr hg hκ
  refine ⟨{ point_vertex := hT
            read := g'
            read_unit := hi
            path := q
            path_start := q₀
            path_end := q₁
            path_point := hq
            join := L
            join_start := h₀
            join_end := h₁
            join_vertex := h₂
            rows_vertex := hS }, ψ', hψ', ?_, hp, q', by rw [Category.assoc]; exact q'₀, q'₁,
      hq'⟩
  refine congrArg markOfMap ?_
  rw [← Category.assoc, hr, Category.assoc, hi, ← Category.assoc,
    toUnit_unique (zR ≫ toUnit U) (𝟙 _), Category.id_comp]

variable (D : ChainData T v x i c p₀ S₀)
  {J : HigherCat.decalage (firstLine.op ⋙ Y) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
    firstLine.op ⋙ Y} (hJ : IsHead J) {μ : levelPoint (stepSpace Y) 0}
  (hμ : markOfMap (x ≫ v) = μ)

omit [Mono i] in
/-- Rows which come from a part have the sides of their values through the part. -/
theorem ChainData.rowsMap_eq {S : RectangleMaps R W₀ ⦋1⦌} {ι : R ⟶ G}
    (hS : ∀ {a b : SimplexCategory} (f : a ⟶ ⦋1⦌) (g : b ⟶ ⦋1⦌) (h : IsBelow f g),
      S₀.map f g h = (S.postcomp ι).map f g h)
    (hv : (S.postcomp (ι ≫ D.read)).HasVertices fun _ ↦ μ) :
    D.rowsMap hJ hμ = pinnedSide hJ hv :=
  pinnedSide_congr hJ _ hv fun f g h ↦
    (congrArg (· ≫ D.read.app _) (hS f g h)).trans (Category.assoc _ _ _)

end Reading

section Closed

variable {Z : Canon.GammaSpace.{0} 3} {Y H R : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  {z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {p : ((surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋0⦌)) _⦋0⦌}
  {w : ((((familyObj (levels Z)).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌))) _⦋0⦌}
  (hpw : (lineOfSurface z₀ ⦋0⦌).app (op ⦋0⦌) p =
    ((relUnit (familyObjUnit (levels Z))).app (op (lineLevel ⦋0⦌))).app (op ⦋0⦌) w)
  (hT : ∀ n, IsTarget ((baseFamily (firstTwo.obj Z)).obj n))

include hpw hT in
/-- **The joins of closed surfaces.**  Strict surfaces over a unit joined among the edges of the
base to given lines at their parameters have the chain of sides for every value of their arrows
which factors, after a weak equivalence, through a reading of the edges of the base; the join is
any given one. -/
theorem exists_closedChainData (hY : Canon.IsInjectivelyFibrant Y)
    (hH : Canon.IsInjectivelyFibrant H)
    (v : endsDomain Z 1 (totalPoint Z 1 (totalUnitPoint z₀)) ⟶ Y) {ψ : Y ⟶ H}
    (hψ : Canon.IsLevelwiseWeakEquivalence ψ)
    {ι : R ⟶ familyEdges (modelFamily (baseFamily (firstTwo.obj Z)))} {r : 𝟙_ _ ⟶ R}
    {zR : 𝟙_ _ ⟶ ((modelFamily (baseFamily (firstTwo.obj Z))).obj (op ⦋1⦌)).obj
      ((0 : ℕ) : SegalGamma)}
    (hr : r ≫ ι = zR ≫ familyUnit (modelFamily (baseFamily (firstTwo.obj Z)))) {κ : R ⟶ H}
    {g : familyEdges (modelFamily (baseFamily (firstTwo.obj Z))) ⟶ H}
    (hg : SameClass (v ≫ ψ) (endsBase z₀ ≫ g)) (hκ : SameClass (ι ≫ g) κ) {W W₀ : SSet.{0}}
    {j : W ⟶ (surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋1⦌)}
    (hj : j ≫ surfaceVertices z₀ = SSet.const (p, p)) (p₀ : W ⟶ W₀)
    {x₀ : W₀ ⟶ (relHom (familyObjUnit (baseFamily (firstTwo.obj Z)))).obj (op (lineLevel ⦋1⦌))}
    {a₀ : W₀ ⟶ (((familyObj (baseFamily (firstTwo.obj Z))).obj (0 : ℕ)).curry _⦋1⦌).obj
        (op (lineLevel ⦋0⦌)) ⊗
      (((familyObj (baseFamily (firstTwo.obj Z))).obj (0 : ℕ)).curry _⦋1⦌).obj
        (op (lineLevel ⦋0⦌))}
    (ha₀ : x₀ ≫ lineEnds (familyObjUnit (baseFamily (firstTwo.obj Z))) =
      a₀ ≫ ((relUnit (familyObjUnit (baseFamily (firstTwo.obj Z)))).app (op (lineLevel ⦋0⦌)) ⊗ₘ
        (relUnit (familyObjUnit (baseFamily (firstTwo.obj Z)))).app (op (lineLevel ⦋0⦌))))
    (L : RectangleMaps (familyEdges (modelFamily (baseFamily (firstTwo.obj Z))))
      (Δ[1] ⊗ W) ⦋1⦌)
    (h₀ : ∀ {a b : SimplexCategory} (f : a ⟶ ⦋1⦌) (g : b ⟶ ⦋1⦌) (h : IsBelow f g),
      pathSpace.incl W 0 ≫ L.map f g h = ((surfaceMaps j).postcomp (endsBase z₀)).map f g h)
    (h₁ : ∀ {a b : SimplexCategory} (f : a ⟶ ⦋1⦌) (g : b ⟶ ⦋1⦌) (h : IsBelow f g),
      pathSpace.incl W 1 ≫ L.map f g h = ((lineMaps x₀).precomp p₀).map f g h)
    (h₂ : ∀ b, ∃ l, L.map b b (isBelow_self b) =
      l ≫ (familyUnit (modelFamily (baseFamily (firstTwo.obj Z)))).app _) :
    (∀ b : ⦋0⦌ ⟶ ⦋1⦌, j ≫ (surfaces Z 1 (totalUnitPoint z₀)).map b.op = SSet.const p) ∧
      ∃ (x : 𝟙_ _ ⟶ endsDomain Z 1 (totalPoint Z 1 (totalUnitPoint z₀)))
        (_ : markOfMap x = (surfaceData p).point (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_self _))
        (K : ChainData (surfaceMaps j) v x
          (familyUnit (modelFamily (baseFamily (firstTwo.obj Z)))) (endsBase z₀) p₀
          (lineMaps x₀))
        (ψ' : Y ⟶ H), SameClass ψ ψ' ∧ markOfMap (r ≫ ι ≫ K.read) = markOfMap (x ≫ v) ∧
          x ≫ v ≫ ψ' = r ≫ κ ∧
          ∃ q : R ⟶ Canon.pathDiagram H,
            q ≫ Canon.pathDiagram.eval H 0 = (ι ≫ K.read) ≫ ψ' ∧
              q ≫ Canon.pathDiagram.eval H 1 = κ ∧ r ≫ q = (r ≫ κ) ≫ constPaths H := by
  have hv : ∀ b : ⦋0⦌ ⟶ ⦋1⦌,
      j ≫ (surfaces Z 1 (totalUnitPoint z₀)).map b.op = SSet.const p := fun b ↦ by
    obtain ⟨e, rfl⟩ : ∃ e, b = SimplexCategory.const ⦋0⦌ ⦋1⦌ e :=
      ⟨b.toOrderHom 0, SimplexCategory.eq_const_of_zero b⟩
    fin_cases e
    · exact ((congrArg (j ≫ ·) (CartesianMonoidalCategory.lift_fst _ _).symm).trans
        (Category.assoc _ _ _).symm).trans ((congrArg (· ≫ _) hj).trans (SSet.const_comp _ _))
    · exact ((congrArg (j ≫ ·) (CartesianMonoidalCategory.lift_snd _ _).symm).trans
        (Category.assoc _ _ _).symm).trans ((congrArg (· ≫ _) hj).trans (SSet.const_comp _ _))
  obtain ⟨x, z, hx, hxc⟩ := exists_endsBase_point hpw
  have := mono_familyUnit (T := modelFamily (baseFamily (firstTwo.obj Z)))
  refine ⟨hv, x, hx, exists_chainData hY hH hψ
    (isLevelwiseWeakEquivalence_point z (isWeakEquivalence_toUnit_familyUnits hT)) hxc hr hg hκ
    (fun b ↦ ?_) L h₀ h₁ h₂ (exists_lineMaps_unit ha₀)⟩
  exact (surfaceMaps_self hv b).trans
    ((congrArg SSet.const hx.symm).trans (toUnit_comp_point x _).symm)

end Closed

end FusionFieldTheory.CosliceTwo
