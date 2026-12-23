import Canon.CobordismGeneral.Generation.Proofs.Models.ProfileMap
import Canon.CobordismGeneral.Values.Proofs.FrameChange.Framings
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.MemberClasses

/-!
# Members at reflected parameters

When the grid and the profile of a map of models are the same at two parameters and the framing
at the second is the reflection of that at the first, the member at the second parameter is the
member at the first followed by the symmetry of labelled bordisms, also inside a class of
critical data which the symmetry keeps.

## Main results

* `CobordismGeneral.Values.insertParam_profileMap_reflect`
* `CobordismGeneral.Values.insertParam_reflect_of_comp_ι`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Local (insertParam)
open CobordismGeneral.Generation

noncomputable section

namespace CobordismGeneral.Values

variable {d k : ℕ} {P : Type} [TopologicalSpace P] [T2Space P]
  (B : C(P, FramingSpace k (d + 1))) {kk : Fin (d + 1) → SimplexCategory}
  {D : MovingGrid P fun r ↦ (kk r).len} {μ : (Fin d → ℝ) × P → ℝ} {c : ℕ}
  {X : Local.Diagram (d + 1)} (ρ : X ⟶ Local.corep (Local.Index.mk 1 kk))
  (hρ : ∀ {e : Local.Index (d + 1)} {l : SimplexCategoryᵒᵖ} (x : (X.obj e).obj l),
    IsProfileModel (faceGrid (k := kk) D ((ρ.app e).app l x : Local.Index.mk 1 kk ⟶ e))
      (timedRows B) μ (modelForm B c) (standardFrame d P)
      (colour (k := kk) ((ρ.app e).app l x : Local.Index.mk 1 kk ⟶ e)))
  {S : SSet.{0}} (Rd : DimensionOne.SimplexReading S P)

omit [T2Space P] in
/-- A simplex over a point is read as the constant at the value of the point. -/
theorem read_const (s : S _⦋0⦌) {X : SSet.{0}} {l : SimplexCategoryᵒᵖ} (x : X.obj l)
    (t : Canon.TopologicalSimplex l.unop.len) (v : Canon.TopologicalSimplex 0) :
    Rd.read ((SSet.const (X := X) s).app l x) t = Rd.read s v := by
  have : Subsingleton (Canon.TopologicalSimplex (unop (op ⦋0⦌ : SimplexCategoryᵒᵖ)).len) :=
    inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))
  change Rd.read (S.map _ s) t = _
  rw [Rd.read_map]
  exact congrArg (Rd.read s) (Subsingleton.elim _ _)

/-- **The member of a map of models at a reflected framing.** -/
theorem insertParam_profileMap_reflect (r : Fin (d + 1)) {s s' : S _⦋0⦌}
    (v : Canon.TopologicalSimplex 0) (hB : B (Rd.read s' v) = flipFraming r (B (Rd.read s v)))
    (hlo : ∀ i l, D.lo i l (Rd.read s' v) = D.lo i l (Rd.read s v))
    (hhi : ∀ i l, D.hi i l (Rd.read s' v) = D.hi i l (Rd.read s v))
    (hμ : ∀ y, μ (y, Rd.read s' v) = μ (y, Rd.read s v)) :
    insertParam X s' ≫ profileMap (framingLabel B) ρ hρ Rd =
      (insertParam X s ≫ profileMap (framingLabel B) ρ hρ Rd) ≫
        frameReflection ((r : ℕ) + 1) r := by
  refine NatTrans.ext (funext fun e ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  let z : Local.Index.mk 1 kk ⟶ e := (ρ.app e).app l x
  let g : ∀ t : S _⦋0⦌, C(Canon.TopologicalSimplex l.unop.len, P) :=
    fun t ↦ Rd.read ((SSet.const (X := X.obj e) t).app l x)
  have hg : ∀ t u, g t u = Rd.read t v := fun t u ↦ read_const Rd t x u v
  change (hρ x).family (framingLabel B).continuous.continuousOn (g s') (a := l.unop) =
    reflectLabelled ((r : ℕ) + 1) r
      ((hρ x).family (framingLabel B).continuous.continuousOn (g s) (a := l.unop))
  refine (reflect_framingModel r B B (hρ x).isPlaced (hρ x).isPlaced (g s) (g s')
    (fun u ↦ by rw [hg, hg, hB]) ?_ (fun u ↦ ?_) fun u y ↦ by rw [hg, hg, hμ]).symm
  · refine funext fun i ↦ IntervalFamily.ext (funext fun j ↦ funext fun u ↦ ?_)
      (funext fun j ↦ funext fun u ↦ ?_)
    · change D.lo i (Local.vertexMap z i j) (g s u) = D.lo i (Local.vertexMap z i j) (g s' u)
      rw [hg, hg, hlo]
    · change D.hi i (Local.vertexMap z i j) (g s u) = D.hi i (Local.vertexMap z i j) (g s' u)
      rw [hg, hg, hhi]
  · refine Set.ext fun t ↦ forall_congr' fun i ↦ ?_
    change t i ∈ Ioo (D.lo i (Local.vertexMap z i 0) (g s u))
        (D.hi i (Local.vertexMap z i (Fin.last _)) (g s u)) ↔
      t i ∈ Ioo (D.lo i (Local.vertexMap z i 0) (g s' u))
        (D.hi i (Local.vertexMap z i (Fin.last _)) (g s' u))
    rw [hg, hg, hlo, hhi]

omit [TopologicalSpace P] [T2Space P] in
/-- A reflected member of the labelled bordisms is one in a class which the reflection keeps. -/
theorem insertParam_reflect_of_comp_ι {Q : CriticalData (d + 1) → Prop}
    (hQ : IsReflectionStable Q) {j : ℕ} (r : Fin (d + 1)) {s s' : S _⦋0⦌}
    {w : X ⋙ tensorRight S ⟶ (criticalSub Q).toDiagram}
    {u : X ⋙ tensorRight S ⟶ Opens.fieldBord (labelType (d + 1))}
    (hw : w ≫ (criticalSub Q).ι = u)
    (h : insertParam X s' ≫ u = (insertParam X s ≫ u) ≫ frameReflection j r) :
    insertParam X s' ≫ w = (insertParam X s ≫ w) ≫ criticalReflection hQ j r := by
  rw [← cancel_mono (criticalSub Q).ι]
  simp only [Category.assoc, hw, h, criticalReflection_ι]
  rw [← reassoc_of% hw]

end CobordismGeneral.Values
