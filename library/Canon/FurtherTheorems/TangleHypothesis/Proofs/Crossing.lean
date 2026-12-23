import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.HoPoint
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.TriangleData
import Canon.Lemmas.HigherCat.AlgUpleNerve
import Canon.Lemmas.HigherCat.DiscreteComplete
import Canon.FurtherTheorems.TangleHypothesis.Proofs.Mates

/-!
# Maps out of a product with the walking arrow

A map `G` from the product of a bisimplicial space `P` with the walking arrow of the second
direction to a bisimplicial space `Y` is a transformation between two maps from `P` to `Y`. On a
point of `P` it gives an edge of the second direction of `Y`, the crossing at the point.

## Main definitions and results

* `FurtherTheorems.TangleHypothesis.arrowSpace`: the walking arrow.
* `FurtherTheorems.TangleHypothesis.crossing`: the edge at a point.
* `FurtherTheorems.TangleHypothesis.isIso_crossing`: the crossing at a left adjoint is invertible.
* `FurtherTheorems.TangleHypothesis.isInvertible_pairing`: values of a pairing at a left adjoint.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory

namespace FurtherTheorems.TangleHypothesis

universe u

/-- The walking arrow, as a simplicial space with discrete levels. -/
abbrev arrowSpace : SimplicialObject SSet.{u} :=
  (Δ[1] : SSet.{u}) ⋙ discrete

/-- The walking arrow is a Segal space. -/
theorem isSegalSpace_arrowSpace : IsSegalSpace arrowSpace.{u} :=
  (isSegalSpace_comp_discrete_of_isStrictSegal (nerve (ULift.{u} (Fin 2)))).of_iso
    (Functor.isoWhiskerRight (SSet.stdSimplex.isoNerve 1).symm discrete)

/-- Arrows of the walking arrow are determined by their ends. -/
theorem arrowSpace_ext {u v : HoArrow arrowSpace.{u}} (hs : u.src = v.src) (ht : u.tgt = v.tgt) :
    u = v := by
  obtain ⟨e, rfl⟩ := (HoArrow.discreteEquiv (Δ[1] : SSet.{u})).surjective u
  obtain ⟨e', rfl⟩ := (HoArrow.discreteEquiv (Δ[1] : SSet.{u})).surjective v
  refine congrArg _ (SSet.stdSimplex.ext _ _ fun i => ?_)
  fin_cases i
  · exact congrArg (fun x : (Δ[1] : SSet.{u}) _⦋0⦌ => x 0) hs
  · exact congrArg (fun x : (Δ[1] : SSet.{u}) _⦋0⦌ => x 0) ht

section Transformation

variable {A : SimplicialObject SSet.{u}}

/-- The constant map to the walking arrow at one of its ends. -/
noncomputable def toEnd (A : SimplicialObject SSet.{u}) (e : Fin 2) : A ⟶ arrowSpace.{u} where
  app a := SSet.const (SSet.stdSimplex.const 1 e a)
  naturality _ _ _ := rfl

/-- The inclusion at one end of the walking arrow. -/
noncomputable def atEnd (A : SimplicialObject SSet.{u}) (e : Fin 2) : A ⟶ A ⊗ arrowSpace.{u} :=
  lift (𝟙 A) (toEnd A e)

/-- The edge on a point in the direction of the walking arrow. -/
def crossEdge (x : (A _⦋0⦌) _⦋0⦌) : ((A ⊗ arrowSpace.{u}) _⦋1⦌) _⦋0⦌ :=
  ((A.σ 0).app (op ⦋0⦌) x, SSet.stdSimplex.objEquiv.symm (𝟙 _))

/-- The edge on a point starts at the first end of the walking arrow. -/
theorem src_crossEdge (x : (A _⦋0⦌) _⦋0⦌) :
    (HoArrow.ofEdge (crossEdge x)).src = ((atEnd A 0).app (op ⦋0⦌)).app (op ⦋0⦌) x := by
  refine Prod.ext (mapSpace.edgeSource_σ A x) ?_
  rfl

/-- The edge on a point ends at the second end of the walking arrow. -/
theorem tgt_crossEdge (x : (A _⦋0⦌) _⦋0⦌) :
    (HoArrow.ofEdge (crossEdge x)).tgt = ((atEnd A 1).app (op ⦋0⦌)).app (op ⦋0⦌) x := by
  refine Prod.ext (mapSpace.edgeTarget_σ A x) ?_
  rfl

/-- The first component of the edge on a point is degenerate. -/
theorem map_fst_crossEdge (x : (A _⦋0⦌) _⦋0⦌) :
    (HoArrow.ofEdge (crossEdge x)).map (fst A arrowSpace) = HoArrow.id x := by
  rw [HoArrow.map_ofEdge, HoArrow.id_eq_ofEdge]
  rfl

variable (hA : IsSegalSpace A)

/-- The class of the edge on a point in the direction of the walking arrow. -/
noncomputable def crossArrow (p : HoPoint hA) :
    (HoPoint.map (hZ' := isSegalSpace_tensor hA isSegalSpace_arrowSpace) (atEnd A 0)).obj p ⟶
      (HoPoint.map (atEnd A 1)).obj p :=
  (HoPoint.exists_arrow_eq (HoArrow.ofEdge (crossEdge p.point)) (src_crossEdge _)
    (tgt_crossEdge _)).choose

/-- The arrow of the class is that of the edge. -/
theorem arrow_crossArrow (p : HoPoint hA) :
    HoPoint.arrow (crossArrow hA p) = HoArrow.ofEdge (crossEdge p.point) :=
  (HoPoint.exists_arrow_eq (HoArrow.ofEdge (crossEdge p.point)) (src_crossEdge _)
    (tgt_crossEdge _)).choose_spec

variable {hA} in
/-- Composites with an identity. -/
theorem eq_of_isComposite_id {p q : HoPoint hA} {f : p ⟶ q} {w : HoArrow A} :
    (HoArrow.IsComposite (HoPoint.arrow f) (HoArrow.id q.point) w → w = HoPoint.arrow f) ∧
      (HoArrow.IsComposite (HoArrow.id p.point) (HoPoint.arrow f) w → w = HoPoint.arrow f) := by
  constructor <;> intro h
  · obtain ⟨k, rfl⟩ := HoPoint.exists_arrow_eq w (p := p) (q := q) h.endpoints.2.1 h.endpoints.2.2
    rw [← (HoPoint.isComposite_arrow_iff f (𝟙 q) k).1 h, Category.comp_id]
  · obtain ⟨k, rfl⟩ := HoPoint.exists_arrow_eq w (p := p) (q := q) h.endpoints.2.1 h.endpoints.2.2
    rw [← (HoPoint.isComposite_arrow_iff (𝟙 p) f k).1 h, Category.id_comp]

/-- Morphisms of the product with the walking arrow are determined by their first components. -/
theorem hoPoint_ext {hAI : IsSegalSpace (A ⊗ arrowSpace.{u})} {x y : HoPoint hAI} {g g' : x ⟶ y}
    (h : (HoPoint.arrow g).map (fst A arrowSpace) = (HoPoint.arrow g').map (fst A arrowSpace)) :
    g = g' :=
  HoPoint.arrow_injective (HoArrow.eq_of_map_fst_snd rfl rfl h (arrowSpace_ext rfl rfl))

/-- The first component at an end. -/
theorem map_atEnd_map_fst (e : Fin 2) (v : HoArrow A) :
    (v.map (atEnd A e)).map (fst A arrowSpace) = v := by
  rw [HoArrow.map_map, atEnd, lift_fst, HoPoint.map_id_arrow_eq]

/-- Crossing the walking arrow is natural. -/
theorem crossArrow_naturality {p q : HoPoint hA} (f : p ⟶ q) :
    (HoPoint.map (atEnd A 0)).map f ≫ crossArrow hA q =
      crossArrow hA p ≫ (HoPoint.map (atEnd A 1)).map f := by
  have h₁ := (HoPoint.isComposite_arrow ((HoPoint.map (atEnd A 0)).map f)
    (crossArrow hA q)).map (fst A arrowSpace)
  have h₂ := (HoPoint.isComposite_arrow (crossArrow hA p)
    ((HoPoint.map (atEnd A 1)).map f)).map (fst A arrowSpace)
  rw [arrow_crossArrow, map_fst_crossEdge, HoPoint.arrow_map, map_atEnd_map_fst] at h₁ h₂
  exact hoPoint_ext ((eq_of_isComposite_id.1 h₁).trans (eq_of_isComposite_id.2 h₂).symm)

include hA in
/-- An arrow of `A` at the start of the walking arrow, followed by the crossing at its target, is
the crossing at its source, followed by the arrow at the end. -/
theorem exists_isComposite_crossEdge (u : HoArrow A) :
    ∃ w : HoArrow (A ⊗ arrowSpace.{u}),
      HoArrow.IsComposite (u.map (atEnd A 0)) (HoArrow.ofEdge (crossEdge u.tgt)) w ∧
      HoArrow.IsComposite (HoArrow.ofEdge (crossEdge u.src)) (u.map (atEnd A 1)) w := by
  obtain ⟨f, hf⟩ := HoPoint.exists_arrow_eq (hZ := hA) u (p := ⟨u.src⟩) (q := ⟨u.tgt⟩) rfl rfl
  have h₁ := HoPoint.isComposite_arrow ((HoPoint.map (atEnd A 0)).map f) (crossArrow hA ⟨u.tgt⟩)
  have h₂ := HoPoint.isComposite_arrow (crossArrow hA ⟨u.src⟩) ((HoPoint.map (atEnd A 1)).map f)
  rw [← crossArrow_naturality, arrow_crossArrow, HoPoint.arrow_map, hf] at h₂
  rw [arrow_crossArrow, HoPoint.arrow_map, hf] at h₁
  exact ⟨_, h₁, h₂⟩

end Transformation

section Family

variable {P Y : SimplicialObject (SimplicialObject SSet.{u})}
  (G : P ⊗ (Functor.const SimplexCategoryᵒᵖ).obj arrowSpace.{u} ⟶ Y)

/-- The inclusions at the ends of the walking arrow. -/
noncomputable def atEnds (P : SimplicialObject (SimplicialObject SSet.{u})) (e : Fin 2) :
    P ⟶ P ⊗ (Functor.const SimplexCategoryᵒᵖ).obj arrowSpace.{u} where
  app b := atEnd (P.obj b) e
  naturality _ _ _ := rfl

/-- The edges on the points of a level in the direction of the walking arrow. -/
def crossing {N : ℕ} (x : levelPoint P N) : ((Y _⦋N⦌) _⦋1⦌) _⦋0⦌ :=
  ((G.app (op ⦋N⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) (crossEdge x)

/-- The crossings commute with the operators. -/
theorem map_crossing {N M : ℕ} (θ : ⦋M⦌ ⟶ ⦋N⦌) (x : levelPoint P N) :
    ((Y.map θ.op).app (op ⦋1⦌)).app (op ⦋0⦌) (crossing G x) = crossing G (levelMap θ x) := by
  refine (congrArg (fun t => (t.app (op ⦋1⦌)).app (op ⦋0⦌) (crossEdge x))
    (G.naturality θ.op)).symm.trans ?_
  refine congrArg (((G.app (op ⦋M⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)) (Prod.ext ?_ rfl)
  exact congrArg (fun t => t.app (op ⦋0⦌) x) ((P.map θ.op).naturality (SimplexCategory.σ 0).op)

/-- The arrow of a crossing is an image. -/
theorem ofEdge_crossing {N : ℕ} (x : levelPoint P N) : HoArrow.ofEdge (crossing G x) =
    (HoArrow.ofEdge (crossEdge x)).map (G.app (op ⦋N⦌)) :=
  (HoArrow.map_ofEdge (G.app (op ⦋N⦌)) (crossEdge x)).symm

/-- Arrows and crossings. -/
theorem exists_isComposite_crossing {N : ℕ} (hP : IsSegalSpace (P _⦋N⦌)) (u : HoArrow (P _⦋N⦌)) :
    ∃ w : HoArrow (Y _⦋N⦌),
      HoArrow.IsComposite (u.map ((atEnds P 0 ≫ G).app (op ⦋N⦌)))
        (HoArrow.ofEdge (crossing G u.tgt)) w ∧
      HoArrow.IsComposite (HoArrow.ofEdge (crossing G u.src))
        (u.map ((atEnds P 1 ≫ G).app (op ⦋N⦌))) w := by
  obtain ⟨w, h₁, h₂⟩ := exists_isComposite_crossEdge hP u
  have e (i : Fin 2) : u.map ((atEnds P i ≫ G).app (op ⦋N⦌)) =
      (u.map (atEnd (P _⦋N⦌) i)).map (G.app (op ⦋N⦌)) :=
    (HoArrow.map_map (atEnd (P _⦋N⦌) i) (G.app (op ⦋N⦌)) u).symm
  rw [e, e, ofEdge_crossing, ofEdge_crossing]
  exact ⟨_, h₁.map _, h₂.map _⟩

end Family

section Main

variable {P Y : SimplicialObject (SimplicialObject SSet.{u})}
  (G : P ⊗ (Functor.const SimplexCategoryᵒᵖ).obj arrowSpace.{u} ⟶ Y)
  {S : Type u} {σ : Y _⦋0⦌ ⟶ Bridge.discreteSpace S} (h : IsMarked σ)

/-- The crossing on a simplex, as a cell. -/
theorem exists_crossing_cell {N : ℕ} (x : levelPoint P N) :
    ∃ c : h.isPinned.Cell (mapPoint (atEnds P 0 ≫ G) x) (mapPoint (atEnds P 1 ≫ G) x),
      HoPoint.arrow c = HoArrow.ofEdge (crossing G x) := by
  rw [ofEdge_crossing]
  exact HoPoint.exists_arrow_eq _
    (congrArg (((G.app (op ⦋N⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)) (src_crossEdge x))
    (congrArg (((G.app (op ⦋N⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)) (tgt_crossEdge x))

/-- Two compositions with one result. -/
theorem comp_eq_comp_of_isComposite {Z : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z}
    {p q q' r : HoPoint hZ} {f : p ⟶ q} {g : q ⟶ r} {f' : p ⟶ q'} {g' : q' ⟶ r} {w : HoArrow Z}
    (h₁ : HoArrow.IsComposite (HoPoint.arrow f) (HoPoint.arrow g) w)
    (h₂ : HoArrow.IsComposite (HoPoint.arrow f') (HoPoint.arrow g') w) : f ≫ g = f' ≫ g' := by
  obtain ⟨k, rfl⟩ := HoPoint.exists_arrow_eq w (p := p) (q := r) h₁.endpoints.2.1 h₁.endpoints.2.2
  exact ((HoPoint.isComposite_arrow_iff f g k).1 h₁).trans
    ((HoPoint.isComposite_arrow_iff f' g' k).1 h₂).symm

include h in
/-- **Crossings are invertible at left adjoints.** -/
theorem isIso_crossing (hP : ∀ N : ℕ, IsSegalSpace (P _⦋N⦌)) {ω : levelPoint P 4}
    (hω : AdmitsAdjoints.IsAdjunctionCell P ω) :
    (HoArrow.ofEdge (crossing G (edgeOf P ω 1 2))).IsIso := by
  obtain ⟨η₀, ε₀, hω⟩ := (unitCounitCell_iff_exists_unitCounitCellOf ω).1 hω
  obtain ⟨hη₁, hη₂, hε₁, hε₂⟩ := hω.ends
  obtain ⟨a, b, _, _, η, ε, hd, hη, hε⟩ :=
    CobordismProgram.Noncompact.exists_isTriangleData_of_unitCounitCellOf h.isPinned
      (hω.map (atEnds P 0 ≫ G))
  obtain ⟨a', b', _, _, η', ε', hd', hη', hε'⟩ :=
    CobordismProgram.Noncompact.exists_isTriangleData_of_unitCounitCellOf h.isPinned
      (hω.map (atEnds P 1 ≫ G))
  obtain ⟨Φ, hΦ⟩ := exists_crossing_cell G h ω
  have he (i j : Fin 5) : HoPoint.arrow (edgeCell h.isPinned Φ i j) =
      HoArrow.ofEdge (crossing G (edgeOf P ω i j)) := by
    refine (h.isPinned.arrow_face _ _ _ Φ).trans ?_
    rw [hΦ, HoArrow.map_ofEdge]
    exact congrArg HoArrow.ofEdge (map_crossing G _ ω)
  have : IsIso (edgeCell h.isPinned Φ 1 2) := by
    refine isIso_edgeCell (h := h) hd hd' Φ ?_ ?_
    · obtain ⟨w, h₁, h₂⟩ := exists_isComposite_crossing G (hP 1) η₀
      rw [← hη, hη₂, ← he] at h₁
      rw [← hη', hη₁, ← he] at h₂
      exact comp_eq_comp_of_isComposite h₁ h₂
    · obtain ⟨w, h₁, h₂⟩ := exists_isComposite_crossing G (hP 1) ε₀
      rw [← hε, hε₂, ← he] at h₁
      rw [← hε', hε₁, ← he] at h₂
      exact comp_eq_comp_of_isComposite h₁ h₂
  rw [← he]
  exact (HoPoint.isIso_iff _).1 this

end Main

section Pairing

/-- The map from the walking arrow at an edge. -/
noncomputable def arrowMap {X : SimplicialObject SSet.{u}} (x : (X _⦋1⦌) _⦋0⦌) :
    arrowSpace.{u} ⟶ X where
  app a := discreteVertexMap fun θ : (Δ[1] : SSet.{u}).obj a =>
    (X.map (SSet.stdSimplex.objEquiv θ).op).app (op ⦋0⦌) x
  naturality a a' φ := discrete_source_hom_ext fun θ => by
    refine (discreteVertexMap_app_zero _ _).trans (Eq.trans ?_
      (congrArg ((X.map φ).app (op ⦋0⦌)) (discreteVertexMap_app_zero _ θ)).symm)
    exact congrArg (fun t => t.app (op ⦋0⦌) x) (X.map_comp (SSet.stdSimplex.objEquiv θ).op φ)

/-- The map from the walking arrow at an edge sends the edge of the walking arrow to it. -/
theorem arrowMap_edge {X : SimplicialObject SSet.{u}} (x : (X _⦋1⦌) _⦋0⦌) :
    ((arrowMap x).app (op ⦋1⦌)).app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = x := by
  refine (discreteVertexMap_app_zero _ _).trans ?_
  rw [Equiv.apply_symm_apply]
  exact congrArg (fun t => t.app (op ⦋0⦌) x) (X.map_id (op ⦋1⦌))

variable {P Q Y : SimplicialObject (SimplicialObject SSet.{u})}

/-- The map from the walking arrow of the second direction at an edge of level `(0, 1)`. -/
noncomputable def classify (x : ((Q _⦋0⦌) _⦋1⦌) _⦋0⦌) :
    (Functor.const SimplexCategoryᵒᵖ).obj arrowSpace.{u} ⟶ Q :=
  (Functor.const _).map (arrowMap x) ≫
    (Limits.coneOfDiagramInitial (Limits.initialOpOfTerminal SimplexCategory.isTerminalZero) Q).π

/-- A pairing with the edge `x` takes the crossings. -/
theorem crossing_classify (E : Q ⊗ P ⟶ Y) (x : ((Q _⦋0⦌) _⦋1⦌) _⦋0⦌) {N : ℕ} (p : levelPoint P N) :
    crossing (lift (snd _ _ ≫ classify x) (fst _ _) ≫ E) p =
      ((E.app (op ⦋N⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)
        ((((Q.map (SimplexCategory.const ⦋N⦌ ⦋0⦌ 0).op).app (op ⦋1⦌)).app (op ⦋0⦌) x,
          ((P _⦋N⦌).σ 0).app (op ⦋0⦌) p) :
          (((Q _⦋N⦌) _⦋1⦌) _⦋0⦌) × (((P _⦋N⦌) _⦋1⦌) _⦋0⦌)) := by
  refine congrArg (((E.app (op ⦋N⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)) (Prod.ext ?_ rfl)
  exact congrArg (((Q.map (SimplexCategory.const ⦋N⦌ ⦋0⦌ 0).op).app (op ⦋1⦌)).app (op ⦋0⦌))
    (arrowMap_edge x)

/-- A pairing with a left adjoint is invertible. -/
theorem isInvertible_pairing {S : Type u} {σ : Y _⦋0⦌ ⟶ Bridge.discreteSpace S} (h : IsMarked σ)
    (hP : ∀ N : ℕ, IsSegalSpace (P _⦋N⦌)) {ω : levelPoint P 4}
    (hω : AdmitsAdjoints.IsAdjunctionCell P ω) (E : Q ⊗ P ⟶ Y) (x : ((Q _⦋0⦌) _⦋1⦌) _⦋0⦌) :
    IsInvertible (Y _⦋1⦌) (((E.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)
      ((((Q.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app (op ⦋1⦌)).app (op ⦋0⦌) x,
        ((P _⦋1⦌).σ 0).app (op ⦋0⦌) (edgeOf P ω 1 2)) :
        (((Q _⦋1⦌) _⦋1⦌) _⦋0⦌) × (((P _⦋1⦌) _⦋1⦌) _⦋0⦌))) := by
  rw [← crossing_classify]
  exact (HoArrow.isIso_ofEdge_iff _).1 (isIso_crossing _ h hP hω)

end Pairing

end FurtherTheorems.TangleHypothesis
