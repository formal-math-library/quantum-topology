import Canon.CobordismGeneral.Values.Proofs.LowerUnits.PlanarConfigurations
import Canon.CobordismProgram.Host.Proofs.LowerUnits.RegularBoxes
import Canon.CobordismProgram.Host.Proofs.LevelModels

/-!
# Regular configurations from planar models, in a host

Intervals on the index of a configuration in two directions, read behind `j` intervals and in front
of a zero, and a function on the plane which gives on every coloured face a planar model without
critical points give a map of the configuration into every class of bordisms read in the two
directions. Models along a path give maps in one component, and the models of plane grids and curves
give the members of these. This is shown here in the classes of a host, for models level in the last
coordinate.
-/

open CategoryTheory MonoidalCategory Opposite Set Canon Canon.Bordism HigherCat CobordismLow

open CobordismGeneral.Generation

open CobordismLow.Opens (fieldBord)

open CobordismLow.Sites (intervalReading)

open scoped Simplicial

noncomputable section

open CobordismGeneral CobordismGeneral.Values

namespace CobordismProgram.Host

variable [Host]

variable {j c : ℕ} {P : Type} [TopologicalSpace P] {q : Coord 2 × P → ℝ}
  {B : C(P, FramingSpace (c + 2) (j + 3))}

variable {k k' : Fin 2 → SimplexCategory}

variable {E : MovingGrid P fun r ↦ ((planeIndex j).obj k r).len}
  (hq : IsSmoothAlongFibres q univ) (hc : c ≤ j + 1)

section Family

variable {m : ℕ} {o : Option (Fin m)}

variable [T2Space P] (tag : C(Coord (j + 3) × P, Fin (j + 3) → Coord (j + 3)))
  (h : o.isSome → IsRegularModel E q B) {a : SimplexCategory}
  (g : C(Canon.TopologicalSimplex a.len, P))

end Family

variable [T2Space P] (tag : C(Coord (j + 3) × P, Fin (j + 3) → Coord (j + 3))) [IsLevelModel B tag]
  {X : Local.Diagram 2} (ρ : X ⟶ Local.corep (Local.Index.mk 1 k))
  (hρ : ∀ {d : Local.Index 2} {l : SimplexCategoryᵒᵖ} (x : (X.obj d).obj l),
    (colour (k := k) ((ρ.app d).app l x : Local.Index.mk 1 k ⟶ d)).isSome →
      IsRegularModel (planeFace E ((ρ.app d).app l x : Local.Index.mk 1 k ⟶ d).2.unop) q B)
  {S : SSet.{0}} (Rd : DimensionOne.SimplexReading S P) (Q : ℕ)

/-- **The map of regular models over the faces of a configuration.** -/
def planarMap : X ⋙ tensorRight S ⟶ planeReading j ⋙ (criticalSub Q).toDiagram where
  app d :=
    { app := fun l ↦ ↾fun y ↦
        ⟨faceFamily hq hc tag (hρ y.1) (Rd.read y.2) (a := l.unop),
          show (criticalSub Q).Mem _ from Host.profile (d := (planeReading j).obj d) (l := l) (K :=
              Q) (tag := tag)
            (isProfileModel_planeFace hq hc (hρ y.1))
            (IsLevelModel.framing (tag := tag)) (IsLevelModel.label (B := B)) (Rd.read y.2)
            (hasCriticalPointsIn_faceFamily hq hc tag (hρ y.1) (Rd.read y.2)
                (CriticalData.IsInFiltration Q))⟩
      naturality := fun l l' u ↦ by
        ext y
        refine Subtype.ext ?_
        refine Eq.trans ?_ (Sites.labelled_comp_map
          (isProfileModel_planeFace hq hc (hρ y.1)).isPlaced (tag := fun _ ↦ tag)
          (fun _ ↦ tag.continuous.continuousOn) (Rd.read y.2) u.unop)
        have e : (ρ.app d).app l' ((X.obj d).map u y.1) = (ρ.app d).app l y.1 :=
          NatTrans.naturality_apply (ρ.app d) u y.1
        have hg : ∀ s, Rd.read ((S.map u) y.2) s =
            (Rd.read y.2).comp (Canon.TopologicalSimplex.map u.unop) s :=
          fun s ↦ congrFun (congrArg DFunLike.coe (Rd.read_map u y.2)) s
        refine faceFamily_congr hq hc tag (hρ ((X.obj d).map u y.1)) _ hq tag (hρ y.1)
          ((Rd.read y.2).comp (Canon.TopologicalSimplex.map u.unop)) ?_ ?_ (fun z s ↦ ?_)
          (fun s ↦ ?_) fun z s ↦ ?_
        · rw [e]
        · rw [e, ← Rd.read_map u y.2]
          rfl
        all_goals rw [← hg s]; rfl }
  naturality d d' u := by
    ext l y
    refine Subtype.ext (Eq.trans ?_ (Opens.fieldBord_map_apply ((planeReading j).map u) _).symm)
    have e : ((ρ.app d').app l ((X.map u).app l y.1) : Local.Index.mk 1 k ⟶ d') =
        ((ρ.app d).app l y.1 : Local.Index.mk 1 k ⟶ d) ≫ u :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (ρ.naturality u) l) y.1
    have hface : planeFace E (((ρ.app d).app l y.1 : Local.Index.mk 1 k ⟶ d) ≫ u).2.unop =
        planeFace (planeFace E ((ρ.app d).app l y.1 : Local.Index.mk 1 k ⟶ d).2.unop) u.2.unop := by
      change planeFace E (u.2.unop ≫ ((ρ.app d).app l y.1 : Local.Index.mk 1 k ⟶ d).2.unop) = _
      simp only [planeFace, Functor.map_comp]
      rfl
    refine Eq.trans ?_ (reindex_faceFamily hq hc tag (hρ y.1) (Rd.read y.2) u.2.unop
      (Bridge.toCanonGamma.map u.1).toFun ?_).symm
    · refine faceFamily_congr hq hc tag (hρ ((X.map u).app l y.1)) _ hq tag _ (Rd.read y.2) ?_ ?_
        (fun _ _ ↦ rfl) (fun _ ↦ rfl) fun _ _ ↦ rfl
      · exact (congrArg (colour (k := k)) e).trans (colour_comp _ u)
      · exact (congrArg (fun z : Local.Index.mk 1 k ⟶ d' ↦
          (planeFace E z.2.unop).grid (Rd.read y.2)) e).trans
            (congrArg (fun D ↦ MovingGrid.grid D (Rd.read y.2)) hface)
    · intro ho
      have := hρ ((X.map u).app l y.1) ((congrArg Option.isSome
        ((congrArg (colour (k := k)) e).trans (colour_comp _ u))).trans ho)
      rw [e, hface] at this
      exact this

section Members

variable {E₀ : MovingGrid PUnit fun r ↦ ((planeIndex j).obj k r).len}
  {q₀ : Coord 2 × PUnit → ℝ} {B₀ : C(PUnit, FramingSpace (c + 2) (j + 3))}
  (hq₀ : IsSmoothAlongFibres q₀ univ)
  (tag₀ : C(Coord (j + 3) × PUnit, Fin (j + 3) → Coord (j + 3))) [IsLevelModel B₀ tag₀]
  (hρ₀ : ∀ {d : Local.Index 2} {l : SimplexCategoryᵒᵖ} (x : (X.obj d).obj l),
    (colour (k := k) ((ρ.app d).app l x : Local.Index.mk 1 k ⟶ d)).isSome →
      IsRegularModel (planeFace E₀ ((ρ.app d).app l x : Local.Index.mk 1 k ⟶ d).2.unop) q₀ B₀)

/-- **The member of regular models at the one parameter.** -/
def planarMember : X ⟶ planeReading j ⋙ (criticalSub Q).toDiagram :=
  Local.insertParam X (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) : (Δ[0] : SSet.{0}) _⦋0⦌) ≫
    planarMap hq₀ hc tag₀ ρ hρ₀ pointReading Q

/-- The simplices of a member are the families of its faces. -/
theorem planarMember_app {d : Local.Index 2} {l : SimplexCategoryᵒᵖ} (x : (X.obj d).obj l) :
    ((((planarMember hc ρ Q hq₀ tag₀ hρ₀).app d).app l x).1 :
      StructuredFamily (fieldStructure (labelType (j + 3))) _ _ _) =
      faceFamily hq₀ hc tag₀ (hρ₀ x) (ContinuousMap.const _ ⟨⟩) (a := l.unop) :=
  rfl

variable {Et : MovingGrid unitInterval fun r ↦ ((planeIndex j).obj k r).len}
  {qt : Coord 2 × unitInterval → ℝ} {Bt : C(unitInterval, FramingSpace (c + 2) (j + 3))}
  (hqt : IsSmoothAlongFibres qt univ)
  (tagt : C(Coord (j + 3) × unitInterval, Fin (j + 3) → Coord (j + 3))) [IsLevelModel Bt tagt]
  (hρt : ∀ {d : Local.Index 2} {l : SimplexCategoryᵒᵖ} (x : (X.obj d).obj l),
    (colour (k := k) ((ρ.app d).app l x : Local.Index.mk 1 k ⟶ d)).isSome →
      IsRegularModel (planeFace Et ((ρ.app d).app l x : Local.Index.mk 1 k ⟶ d).2.unop) qt Bt)

/-- At a constant parameter a path of models gives the member there. -/
theorem planarMap_eq_planarMember {v : unitInterval}
    (hE : ∀ r y, E₀.lo r y ⟨⟩ = Et.lo r y v ∧ E₀.hi r y ⟨⟩ = Et.hi r y v)
    (he : ∀ z, q₀ (z, ⟨⟩) = qt (z, v)) (hB : B₀ ⟨⟩ = Bt v)
    (htag : ∀ u, tag₀ (u, ⟨⟩) = tagt (u, v)) {d : Local.Index 2} {l : SimplexCategoryᵒᵖ}
    (y : ((X ⋙ tensorRight (Δ[1] : SSet.{0})).obj d).obj l)
    (hy : ∀ s, edgeParam y.2 s = v) :
    ((planarMap hqt hc tagt ρ hρt intervalReading Q).app d).app l y =
      ((planarMember hc ρ Q hq₀ tag₀ hρ₀).app d).app l y.1 := by
  refine Subtype.ext (faceFamily_congr hqt hc tagt (hρt y.1) _ hq₀ tag₀ (hρ₀ y.1)
    (ContinuousMap.const _ ⟨⟩) rfl (funext fun r ↦ IntervalFamily.ext
      (funext fun i ↦ funext fun s ↦ ?_) (funext fun i ↦ funext fun s ↦ ?_)) (fun z s ↦ ?_)
      (fun s ↦ ?_) fun u s ↦ ?_)
  · exact (congrArg (fun t ↦ Et.lo r _ t) (hy s)).trans (hE r _).1.symm
  · exact (congrArg (fun t ↦ Et.hi r _ t) (hy s)).trans (hE r _).2.symm
  · exact (he z).trans (congrArg (fun t ↦ qt (z, t)) (hy s)).symm
  · exact hB.trans (congrArg Bt (hy s)).symm
  · exact (htag u).trans (congrArg (fun t ↦ tagt (u, t)) (hy s)).symm

variable {E₁ : MovingGrid PUnit fun r ↦ ((planeIndex j).obj k r).len}
  {q₁ : Coord 2 × PUnit → ℝ} {B₁ : C(PUnit, FramingSpace (c + 2) (j + 3))}
  (hq₁ : IsSmoothAlongFibres q₁ univ)
  (tag₁ : C(Coord (j + 3) × PUnit, Fin (j + 3) → Coord (j + 3))) [IsLevelModel B₁ tag₁]
  (hρ₁ : ∀ {d : Local.Index 2} {l : SimplexCategoryᵒᵖ} (x : (X.obj d).obj l),
    (colour (k := k) ((ρ.app d).app l x : Local.Index.mk 1 k ⟶ d)).isSome →
      IsRegularModel (planeFace E₁ ((ρ.app d).app l x : Local.Index.mk 1 k ⟶ d).2.unop) q₁ B₁)
  (hE₀ : ∀ r y, E₀.lo r y ⟨⟩ = Et.lo r y 0 ∧ E₀.hi r y ⟨⟩ = Et.hi r y 0)
  (he₀ : ∀ z, q₀ (z, ⟨⟩) = qt (z, 0)) (hB₀ : B₀ ⟨⟩ = Bt 0)
  (htag₀ : ∀ u, tag₀ (u, ⟨⟩) = tagt (u, 0))
  (hE₁ : ∀ r y, E₁.lo r y ⟨⟩ = Et.lo r y 1 ∧ E₁.hi r y ⟨⟩ = Et.hi r y 1)
  (he₁ : ∀ z, q₁ (z, ⟨⟩) = qt (z, 1)) (hB₁ : B₁ ⟨⟩ = Bt 1)
  (htag₁ : ∀ u, tag₁ (u, ⟨⟩) = tagt (u, 1))

include hqt hρt hE₀ he₀ hB₀ htag₀ hE₁ he₁ hB₁ htag₁ in
/-- **The members at the ends of a path of models lie in one component.** -/
theorem π₀_mk_ofHom_planarMember :
    SSet.π₀.mk (mapSpace.ofHom (planarMember hc ρ Q hq₀ tag₀ hρ₀)) =
      SSet.π₀.mk (mapSpace.ofHom (planarMember hc ρ Q hq₁ tag₁ hρ₁)) :=
  mapSpace.π₀_mk_ofHom_of_homotopy (planarMap hqt hc tagt ρ hρt intervalReading Q)
    (fun d ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      planarMap_eq_planarMember hc ρ Q hq₀ tag₀ hρ₀ hqt tagt hρt hE₀ he₀ hB₀ htag₀
        (((SSet.ι₀ : X.obj d ⟶ _).app l x) : ((X ⋙ tensorRight (Δ[1] : SSet.{0})).obj d).obj l)
        fun s ↦ Subtype.ext (edgeParam_ι₀ x s))
    fun d ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      planarMap_eq_planarMember hc ρ Q hq₁ tag₁ hρ₁ hqt tagt hρt hE₁ he₁ hB₁ htag₁
        (((SSet.ι₁ : X.obj d ⟶ _).app l x) : ((X ⋙ tensorRight (Δ[1] : SSet.{0})).obj d).obj l)
        fun s ↦ Subtype.ext (edgeParam_ι₁ x s)

end Members

variable {σ : ℝ} (hσ : |σ| = 1) {D₀ : MovingGrid PUnit fun r ↦ (k r).len} {f : ℝ × PUnit → ℝ}
  (hf : IsSmoothAlongFibres f univ)
  (hρf : ∀ {d : Local.Index 2} {l : SimplexCategoryᵒᵖ} (x : (X.obj d).obj l),
    (colour (k := k) ((ρ.app d).app l x : Local.Index.mk 1 k ⟶ d)).isSome →
      IsTransverse (faceGrid (k := k) D₀ ((ρ.app d).app l x : Local.Index.mk 1 k ⟶ d)) f)

/-- **The members of plane grids and curves are members of regular models.** -/
theorem planarMember_cellGrid (B : FramingSpace (c + 2) (j + 3))
    (t : C(Coord (j + 3), Fin (j + 3) → Coord (j + 3)))
    [IsLevelModel (ContinuousMap.const PUnit.{1} B) (t.comp ⟨Prod.fst, continuous_fst⟩)] :
    planarMember hc ρ Q (isSmoothAlongFibres_planeHeight hf)
        (t.comp ⟨Prod.fst, continuous_fst⟩)
        (fun x ↦ isRegularModel_cellGrid hc ρ hσ hf hρf (ContinuousMap.const _ B) x) =
      planeMember B t hc hσ Q ρ hf hρf := by
  refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    Subtype.ext ?_)
  rw [planarMember_app, planeMember_app, Values.faceFamily, Values.cellFamily]
  refine IsProfileModel.family_congr _ _ _ _ _ _ rfl ?_ (fun _ _ ↦ rfl) fun _ _ _ ↦ ⟨rfl, rfl⟩
  exact congrArg (fun D : MovingGrid PUnit fun r ↦ ((planeIndex j).obj _ r).len ↦
    D.grid (ContinuousMap.const _ ⟨⟩)) (reindex_cellGrid D₀ _ j)

end CobordismProgram.Host

end
