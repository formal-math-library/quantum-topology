import Canon.CobordismGeneral.Values.Proofs.LowerUnits.PlanarCells
import Canon.CobordismProgram.Host.Proofs.Forced.IdleEdge
import Canon.CobordismProgram.Host.Proofs.LevelModels

/-!
# Regular bordisms from curves in a plane of times, in a host

The last time `±(T - f X)` of the two times `X, T` before it, less squares of earlier ones and plus
the square of the rest, has no critical point. Over a plane grid transverse to the graph of `f` it
gives placed models, so plane grids and curves give maps into every class of bordisms read in the
two directions. Where the grid stays transverse with one of its directions whole, the bordisms are
degenerate in that direction, up to components. This is shown here in the classes of a host, for
models level in the last coordinate.
-/

open CategoryTheory MonoidalCategory Opposite Set Matrix Canon Canon.Bordism HigherCat CobordismLow

open CobordismGeneral.Generation

open CobordismLow.Opens (fieldBord)

open scoped Simplicial ContDiff

noncomputable section

open CobordismGeneral CobordismGeneral.Values

namespace CobordismProgram.Host

variable [Host]

variable {j c : ℕ} {P : Type} [TopologicalSpace P] {σ : ℝ} {f : ℝ × P → ℝ}

section Height

variable (hf : IsSmoothAlongFibres f univ)

end Height

variable {k : Fin 2 → SimplexCategory} {D : MovingGrid P fun r ↦ (k r).len}

variable [T2Space P] (B₀ : FramingSpace (c + 2) (j + 3))
  (tag₀ : C(Coord (j + 3), Fin (j + 3) → Coord (j + 3)))
  [IsLevelModel (ContinuousMap.const PUnit.{1} B₀) (tag₀.comp ⟨Prod.fst, continuous_fst⟩)] (hc : c ≤
      j + 1) (hσ : |σ| = 1)
  (hf : IsSmoothAlongFibres f univ)

section Family

variable {m : ℕ} {o : Option (Fin m)} (h : o.isSome → IsTransverse D f) {a : SimplexCategory}
  (g : C(Canon.TopologicalSimplex a.len, P))

end Family

variable {X : Local.Diagram 2} (ρ : X ⟶ Local.corep (Local.Index.mk 1 k))
  (hρ : ∀ {d : Local.Index 2} {l : SimplexCategoryᵒᵖ} (x : (X.obj d).obj l),
    (colour (k := k) ((ρ.app d).app l x : Local.Index.mk 1 k ⟶ d)).isSome →
      IsTransverse (faceGrid (k := k) D ((ρ.app d).app l x : Local.Index.mk 1 k ⟶ d)) f)
  {S : SSet.{0}} (Rd : DimensionOne.SimplexReading S P) (Q : ℕ)

/-- **The map of a curve over the faces of a plane grid.** -/
def planeMap : X ⋙ tensorRight S ⟶ planeReading j ⋙ (criticalSub Q).toDiagram where
  app d :=
    { app := fun l ↦ ↾fun y ↦
        ⟨cellFamily B₀ tag₀ hc hσ hf (hρ y.1) (Rd.read y.2) (a := l.unop),
          show (criticalSub Q).Mem _ from Host.profile (d := (planeReading j).obj d) (l := l) (K :=
              Q)
            (tag := tag₀.comp ⟨Prod.fst, continuous_fst⟩) (isProfileModel_cellGrid
                (ContinuousMap.const P B₀) hc hσ hf (hρ y.1))
            (IsLevelModel.framing (tag := tag₀.comp ⟨Prod.fst, continuous_fst⟩))
            (IsLevelModel.label (B := ContinuousMap.const P B₀)) (Rd.read y.2)
            (hasCriticalPointsIn_cellFamily B₀ tag₀ hc hσ hf (hρ y.1) (Rd.read y.2)
                (CriticalData.IsInFiltration Q))⟩
      naturality := fun l l' u ↦ by
        ext y
        refine Subtype.ext ?_
        refine Eq.trans ?_ (Sites.labelled_comp_map
          (isProfileModel_cellGrid (ContinuousMap.const P B₀) hc hσ hf (hρ y.1)).isPlaced
          (tag := fun _ q ↦ tag₀ q.1) (fun _ ↦ (tag₀.continuous.comp continuous_fst).continuousOn)
          (Rd.read y.2) u.unop)
        have e : (ρ.app d).app l' ((X.obj d).map u y.1) = (ρ.app d).app l y.1 :=
          NatTrans.naturality_apply (ρ.app d) u y.1
        refine (cellFamily_congr B₀ tag₀ hc hσ hf (hρ ((X.obj d).map u y.1)) _ hf (hρ y.1)
          ((Rd.read y.2).comp (Canon.TopologicalSimplex.map u.unop)) ?_ ?_ fun x s ↦ ?_)
        · rw [e]
        · rw [e, ← Rd.read_map u y.2]
          rfl
        · exact congrArg (fun t ↦ f (x, t)) (congrFun (congrArg DFunLike.coe (Rd.read_map u y.2))
            s).symm }
  naturality d d' u := by
    ext l y
    refine Subtype.ext (Eq.trans ?_ (Opens.fieldBord_map_apply ((planeReading j).map u) _).symm)
    have e : ((ρ.app d').app l ((X.map u).app l y.1) : Local.Index.mk 1 k ⟶ d') =
        ((ρ.app d).app l y.1 : Local.Index.mk 1 k ⟶ d) ≫ u :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (ρ.naturality u) l) y.1
    refine Eq.trans ?_ (reindex_cellFamily B₀ tag₀ hc hσ hf (hρ y.1) (Rd.read y.2) u.2.unop
      (Bridge.toCanonGamma.map u.1).toFun ?_).symm
    · refine cellFamily_congr B₀ tag₀ hc hσ hf (hρ ((X.map u).app l y.1)) _ hf _ (Rd.read y.2) ?_ ?_
        fun _ _ ↦ rfl
      · exact (congrArg (colour (k := k)) e).trans (colour_comp _ u)
      · exact congrArg (fun z ↦ (faceGrid (k := k) D z).grid (Rd.read y.2)) e
    · intro ho
      have := hρ ((X.map u).app l y.1) ((congrArg Option.isSome
        ((congrArg (colour (k := k)) e).trans (colour_comp _ u))).trans ho)
      rw [e] at this
      exact this

/-- **A member is degenerate in a direction which may be made whole**, up to components. -/
theorem exists_degenerate_planeMap {d d₀ : Local.Index 2} (u : d₀ ⟶ d) (w : d ⟶ d₀) (s : Fin 2)
    (hfst : (w ≫ u).1 = 𝟙 d.1) (hid : ∀ r, r ≠ s → (w ≫ u).2.unop r = 𝟙 _)
    (y : ((X ⋙ tensorRight S).obj d) _⦋0⦌)
    (hw : (colour (k := k) ((ρ.app d).app (op ⦋0⦌) y.1 : Local.Index.mk 1 k ⟶ d)).isSome →
      IsTransverse (wholeGrid (faceGrid (k := k) D
        ((ρ.app d).app (op ⦋0⦌) y.1 : Local.Index.mk 1 k ⟶ d)) s) f) :
    ∃ x : ((planeReading j ⋙ (criticalSub Q).toDiagram).obj d₀) _⦋0⦌,
      SSet.π₀.mk (((planeReading j ⋙ (criticalSub Q).toDiagram).map u).app (op ⦋0⦌) x) =
        SSet.π₀.mk (((planeMap B₀ tag₀ hc hσ hf ρ hρ Rd Q).app d).app (op ⦋0⦌) y) := by
  refine exists_π₀_mk_idle (n := j + 2) Q (planeDir j s).castSucc ((planeReading j).map u)
    ((planeReading j).map w) ?_ (fun i hi ↦ ?_)
    (((planeMap B₀ tag₀ hc hσ hf ρ hρ Rd Q).app d).app (op ⦋0⦌) y)
    (surjectsOntoTimesFrom_cellFamily B₀ tag₀ hc hσ hf (hρ y.1) _ s hw)
  · exact hfst
  · rw [← Functor.map_comp]
    exact planeIndex_map_eq_id j _ s hid i hi

end CobordismProgram.Host

end
