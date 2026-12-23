import Canon.Lemmas.Bordism.ExtendedSimplexGeometry
import Canon.Lemmas.CobordismProgram.ChangeOfBundle
import Canon.Lemmas.CobordismProgram.StrictLifts.LiftGraph
import Canon.Lemmas.CobordismProgram.StrictLifts.Paths

/-!
# Bundle maps at the starts of paths

A lift of the Gauss map of a smooth family to the space of paths has a bundle map to `θ*γ_d` at the
starts of its paths, and a lift of the Gauss map through `θ` at their ends.  When families of paths
with given starts exist over cubes, each bundle map comes from such a lift, which extends a given
one over the faces of the parameter simplex.

## Main definitions

* `CobordismProgram.StrictLifts.startPoint θ`: the bundle map at the starts of the paths.

## Main results

* `CobordismProgram.StrictLifts.exists_faces`: lifts over the faces fit together.
* `CobordismProgram.StrictLifts.exists_lift_family`: a lift over the faces extends.
-/

open Bundle CobordismProgram.BaseChange CobordismProgram.Topological HigherBord Set TopCat Topology
open scoped unitInterval

noncomputable section

namespace CobordismProgram.StrictLifts

variable {k l d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, infiniteGrassmannian d))

/-- The planes of the ends of the paths. -/
def endPlane : C(PathSpace θ, infiniteGrassmannian d) :=
  ⟨fun p ↦ θ p.1.1, by fun_prop⟩

/-- The image of a vector at the end of a path under the isomorphism at its start. -/
def startPoint (t : TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre (endPlane θ))) :
    TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) :=
  framePoint (pathStart θ t.proj) ⟨TangentialFibre.vec t.snd,
    (congrArg Subtype.val (t.proj.2.1 0)).symm ▸ TangentialFibre.vec_mem t.snd⟩

/-- The images of vectors are continuous. -/
theorem continuous_startPoint : Continuous (startPoint θ) := by
  have h : Continuous (TangentialFibre.incl (θ := endPlane θ)) := continuous_induced_dom
  have hp : Continuous fun t : TotalSpace _ (TangentialFibre (endPlane θ)) ↦ pathStart θ t.proj :=
    (pathStart θ).continuous.comp (continuous_fst.comp h)
  refine continuous_induced_rng.2 ((continuous_fst.comp (continuous_subtype_val.comp hp)).prodMk
    (continuous_pi fun n ↦ continuous_framePoint hp (fun n ↦ ?_) _ n))
  exact (continuous_apply n).comp (continuous_snd.comp h)

/-- On each fibre the images are given by a linear isomorphism. -/
theorem exists_startPoint_eq (p : PathSpace θ) :
    ∃ (b : X) (L : TangentialFibre (endPlane θ) p ≃ₗ[ℝ] TangentialFibre θ b), ∀ v,
      startPoint θ (TotalSpace.mk' _ p v) = TotalSpace.mk' _ b (L v) :=
  ⟨_, (LinearEquiv.ofEq _ _ (congrArg Subtype.val (p.2.1 0)).symm).trans
    (frameEquiv θ (pathStart θ p)).symm, fun _ ↦ rfl⟩

variable {θ}

/-- The frames of the bundle maps at the starts of the paths. -/
theorem isFrameAt_startPoint {S : Set (TotalInf k l)} (c : S → PathSpace θ) (x : S) :
    IsFrameAt (changeValue (startPoint θ) '' liftGraph (endPlane θ) c) x.1 (pathStart θ (c x)) :=
  fun v t ↦ by
    constructor
    · rintro ⟨⟨z, p, u⟩, ⟨hx, hp, hv⟩, e⟩
      obtain rfl : z = (x.1, v) := congrArg Prod.fst e
      obtain rfl : p = c x := hp
      obtain rfl : _ = t := congrArg Prod.snd e
      exact ⟨_, hv, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨((x.1, v), ⟨c x, ⟨w.1, (congrArg Subtype.val ((c x).2.1 0)) ▸ w.2⟩⟩),
        ⟨x.2, rfl, hw⟩, rfl⟩

/-- The coordinates of the zero vector vanish. -/
theorem place_zero : place (0 : (ℕ → ℝ) × (Fin k → ℝ)) = 0 :=
  funext fun n ↦ by simp [place]

/-- **Lifts over the faces.**  Lifts to the space of paths over the faces of a structured family,
with its isomorphisms at their starts, form a continuous map on the points over the faces. -/
theorem exists_faces (hp : HasCubeLifts (pathStart θ))
    {a : Fin (l + 2) → Set (GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre (endPlane θ)) k l)}
    {Ω : Fin (l + 2) → Set ((Fin k → ℝ) × ExtSimplex l)}
    (ha : ∀ j, IsStructuredFamily _ (TangentialFibre (endPlane θ)) d (Ω j) (a j))
    (hl : ∀ j, IsLift (a j))
    (hij : ∀ i j (z : GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre (endPlane θ)) k (l + 1)),
      z.1.1.2.2.1 i = 0 → z.1.1.2.2.1 j = 0 → GraphInf.map (Function.invFun i.succAbove) z ∈ a i →
        GraphInf.map (Function.invFun j.succAbove) z ∈ a j)
    {G : Set (GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) k (l + 1))}
    {g : Points G → FrameSpace θ} (hg : ∀ x, IsFrameAt G x.1 (g x))
    (h : ∀ j, changeValue (startPoint θ) '' a j = GraphInf.map j.succAbove ⁻¹' G) :
    ∃ g₀ : Points G → PathSpace θ, ContinuousOn g₀ (overFaces G) ∧
      (∀ y ∈ overFaces G, pathStart θ (g₀ y) = g y) ∧
        ∀ q : Points G → PathSpace θ, (∀ y ∈ overFaces G, q y = g₀ y) →
          ∀ j, GraphInf.map j.succAbove ⁻¹' liftGraph (endPlane θ) q = a j := by
  choose c hac _ using fun j ↦ (hl j).exists_eq_liftGraph (ha j)
  have hS : ∀ j x, x ∈ (fun z ↦ z.1.1) '' a j ↔
      TotalInf.map j.succAbove x ∈ (fun z ↦ z.1.1) '' G := fun j x ↦ by
    rw [← mem_image_preimage, ← h j, image_image]
    rfl
  have hface : ∀ (j : Fin (l + 2)) (y : TotalInf k (l + 1)), y.2.2.1 j = 0 →
      TotalInf.map j.succAbove (TotalInf.map (Function.invFun j.succAbove) y) = y :=
    fun j y hy ↦ Prod.ext rfl (Prod.ext rfl (ExtSimplex.map_faceProj j _ hy))
  have hmem : ∀ j (y : Points G), y.1.2.2.1 j = 0 →
      TotalInf.map (Function.invFun j.succAbove) y.1 ∈ (fun z ↦ z.1.1) '' a j :=
    fun j y hy ↦ (hS j _).2 ((hface j y.1 hy).symm ▸ y.2)
  have hc : ∀ y : Points G, ∃ p : PathSpace θ,
      ∀ j (hj : y.1.2.2.1 j = 0), p = c j ⟨_, hmem j y hj⟩ := fun y ↦ by
    by_cases hy : ∃ i, y.1.2.2.1 i = 0
    · obtain ⟨i, hi⟩ := hy
      refine ⟨c i ⟨_, hmem i y hi⟩, fun j hj ↦ ?_⟩
      obtain ⟨_, e, _⟩ := (hac j).subset (hij i j ((y.1, 0), ⟨c i ⟨_, hmem i y hi⟩, 0⟩) hi hj
        ((hac i).superset ⟨hmem i y hi, rfl, place_zero.symm⟩))
      exact e
    · exact ⟨(hp.nonempty (g y)).some, fun j hj ↦ (hy ⟨j, hj⟩).elim⟩
  choose g₀ hg₀ using hc
  refine ⟨g₀, ?_, ?_, fun q hq j ↦ ?_⟩
  · rw [overFaces, ofPred_exists]
    refine (locallyFinite_of_finite _).continuousOn_iUnion (fun j ↦ isClosed_eq
      ((continuous_apply j).comp (continuous_subtype_val.comp (by fun_prop))) continuous_const)
        fun j ↦ continuousOn_iff_continuous_domRestrict.2 ?_
    let φ (y : ({y | y.1.2.2.1 j = 0} : Set (Points G))) : Points (a j) :=
      ⟨_, hmem j y.1 y.2⟩
    have hφ : Continuous φ := Continuous.subtype_mk (Continuous.prodMk (by fun_prop)
      (Continuous.prodMk (by fun_prop) ((ExtSimplex.continuous_map _).comp (by fun_prop)))) _
    exact ((c j).continuous.comp hφ).congr fun y ↦ (hg₀ y.1 j y.2).symm
  · rintro y ⟨j, hj⟩
    rw [hg₀ y j hj]
    refine IsFrameAt.unique (G := changeValue (startPoint θ) '' a j)
      (x := TotalInf.map (Function.invFun j.succAbove) y.1) (fun v t ↦ ?_) fun v t ↦ ?_
    · exact (Set.ext_iff.1 (congrArg (changeValue (startPoint θ) '' ·) (hac j)) _).trans
        (isFrameAt_startPoint (c j) ⟨_, hmem j y hj⟩ v t)
    · exact ((Set.ext_iff.1 (h j) _).trans (iff_of_eq (congrArg (fun x ↦ ((x, v), t) ∈ G)
        (hface j y.1 hj)))).trans (hg y v t)
  · have key : ∀ x (hx : TotalInf.map j.succAbove x ∈ (fun z ↦ z.1.1) '' G),
        q ⟨_, hx⟩ = c j ⟨x, (hS j x).2 hx⟩ := fun x hx ↦ by
      have h₀ := ExtSimplex.map_succAbove_val_self j x.2.2
      exact (hq ⟨_, hx⟩ ⟨j, h₀⟩).trans ((hg₀ ⟨_, hx⟩ j h₀).trans (congrArg (c j)
        (Subtype.ext (Prod.ext rfl (Prod.ext rfl (ExtSimplex.faceProj_map j _))))))
    ext z
    refine Iff.trans ?_ (Set.ext_iff.1 (hac j) z).symm
    constructor
    · rintro ⟨hz, hp, hv⟩
      exact ⟨(hS j _).2 hz, hp.trans (key _ hz), hv⟩
    · rintro ⟨hz, hp, hv⟩
      have hz' := (hS j _).1 hz
      exact ⟨hz', hp.trans (key _ hz').symm, hv⟩

/-- **Lifts of one family.**  A lift to the space of paths over the faces of a structured family,
with its isomorphisms at the starts, extends to the family. -/
theorem exists_lift_family (hp : HasCubeLifts (pathStart θ)) {Ω : Set ((Fin k → ℝ) × ExtSimplex l)}
    {G : Set (GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) k l)}
    (hG : IsStructuredFamily (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d Ω G)
    {g : C(Points G, FrameSpace θ)} (hg : ∀ x, IsFrameAt G x.1 (g x)) {g₀ : Points G → PathSpace θ}
    (hg₀ : ContinuousOn g₀ (overFaces G)) (h₀ : ∀ y ∈ overFaces G, pathStart θ (g₀ y) = g y) :
    ∃ c : Points G → PathSpace θ, (∀ y ∈ overFaces G, c y = g₀ y) ∧
      IsStructuredFamily (EuclideanSpace ℝ (Fin d)) (TangentialFibre (endPlane θ)) d Ω
        (liftGraph (endPlane θ) c) ∧
          changeValue (startPoint θ) '' liftGraph (endPlane θ) c = G := by
  obtain ⟨c, hc₀, hc⟩ := hp.exists_lift_of_hasWalls hG.hasWalls hg₀ h₀
  refine ⟨c, hc₀, isStructuredFamily_liftGraph hG hg c fun x ↦
    ((c x).2.1 0).symm.trans (congrArg (frames θ) (hc x)), ?_⟩
  ext ⟨⟨x, v⟩, t⟩
  by_cases hx : x ∈ (fun z ↦ z.1.1) '' G
  · have h := isFrameAt_startPoint c ⟨x, hx⟩ v t
    rw [hc] at h
    exact h.trans (hg ⟨x, hx⟩ v t).symm
  · refine iff_of_false ?_ fun h ↦ hx ⟨_, h, rfl⟩
    rintro ⟨z, ⟨hz, -⟩, e⟩
    exact hx ((congrArg (fun z ↦ z.1.1) e : z.1.1 = x) ▸ hz)

end CobordismProgram.StrictLifts
