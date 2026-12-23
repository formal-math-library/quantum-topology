import Canon.CobordismLow.DimensionOne.Proofs.Open.ArcCrossings
import Canon.CobordismLow.DimensionOne.Proofs.Open.SphereLists
import Canon.CobordismLow.DimensionOne.Proofs.Open.StraightenMap

/-!
# Contracting a sphere of arcs

A sphere of open bordisms given by arcs, on the same sides of the centres as over a base parameter
and through the crossings carried from the first vertex, is contracted by straightening the arcs.
The arrows traced by the vertices commute with the filling of the lists of the sphere.

## Main results

* `CobordismLow.DimensionOne.exists_contraction`: the contraction of such a sphere.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon.Bordism
open scoped unitInterval

namespace CobordismLow.DimensionOne

/-- The point of the boundary read off a boundary vertex is that vertex. -/
theorem boundaryPoint_boundaryVertex {l : ℕ} (hl : 1 ≤ l) (v : Fin (l + 1))
    (s : Canon.TopologicalSimplex 0) :
    (boundaryPoint (boundaryVertex hl v) s).1 = stdSimplex.vertex v := by
  change Canon.TopologicalSimplex.map _ s = _
  rw [show s = stdSimplex.vertex 0 from @Subsingleton.elim (stdSimplex ℝ (Fin 1)) _ _ _, map_vertex]
  rfl

variable {d : Index} {l : ℕ} {ρ : (∂Δ[l + 1] : SSet.{0}) ⟶ openBord.obj d}
  {τ : (Δ[l + 1] : SSet.{0}) ⟶ nerve (Lists.Family d.1 (d.2.unop 0).len)}
  {A : Arcs (BoundaryPoints (l + 1)) d.1}
  {D : IntervalData (BoundaryPoints (l + 1)) (d.2.unop 0).len}

/-- Arcs through the carried crossings contract a sphere by straightening, and the arrows traced
by the vertices commute with the filling. -/
theorem exists_contraction (hl : 1 ≤ l + 1) (w : ρ ≫ toListBord.app d = ∂Δ[l + 1].ι ≫ τ)
    (hA : A.IsCut D) (hL : 0 ≤ A.stop) (hlike : ∀ s₀, A.IsLike s₀ D.centre)
    (hρ : hA.toOpenBord (d := d) (boundaryReading (l + 1)) = ρ)
    (hknot : ∀ p ∈ ((simplexFunctor τ).obj 0).points, ∃ i u, u ∈ Icc 0 (A.stop i) ∧ ∀ f t,
      (A.point i (u, facePoint f t)).1 = (spherePt ρ τ f t p).2 ∧
        A.time i (u, facePoint f t) = D.centre p.1.1 (facePoint f t)) :
    ∃ (x : (openBord.obj d) _⦋0⦌) (S₂ : (∂Δ[l + 1] : SSet.{0}) ⊗ Δ[1] ⟶ openBord.obj d),
      SSet.ι₀ ≫ S₂ = ρ ∧ SSet.ι₁ ≫ S₂ = SSet.const x ∧
      ∀ η : ∀ v, (simplexFunctor τ).obj v ⟶ ((toListBord.app d).app _ x).obj 0,
        (∀ v, (S₂ ≫ toListBord.app d).app _ (traceEdge (boundaryVertex hl v)) =
          ComposableArrows.mk₁ (η v)) →
        ∀ v v' (h : v ≤ v'), (simplexFunctor τ).map (homOfLE h) ≫ η v' = η v := by
  set s₀ : BoundaryPoints (l + 1) := facePoint 0 (stdSimplex.vertex 0)
  obtain ⟨h₀, hm₀, hm₁⟩ := stage_zero_one
  have hlike₀ := hlike s₀
  obtain ⟨D', ε, hc, hr₀, hr₁, hB⟩ :=
    Arcs.IsTransversal.exists_isCut (D := D.straighten s₀) (A.straighten s₀)
      (hlike₀.isTransversal_straighten hA hL)
      ⟨fun q ↦ unitInterval.symm q.2, by fun_prop⟩ fun q hq ↦ by
        have hq' : q.2 = 0 := by
          simpa using congrArg unitInterval.symm (show unitInterval.symm q.2 = 1 from hq)
        obtain ⟨s, r⟩ := q
        obtain rfl : r = 0 := hq'
        intro hs
        rcases hs with hs | ⟨⟨⟨i, j, u⟩, q⟩, ⟨hu, hj, hv⟩, hqs⟩
        · obtain ⟨i, e, he⟩ := mem_iUnion₂.1 hs
          have ht : ∀ x, (A.straighten s₀).time i (x, s, 0) = A.time i (x, s) := fun x ↦ by
            erw [Arcs.time_straighten]
            simp [hm₀]
          simp only [mem_ofPred_eq] at he
          erw [ht] at he
          simp [IntervalData.straighten, hm₀,
            show (A.straighten s₀).stop i = A.stop i from rfl] at he
          cases e
          exacts [hA.start_notMem i s (by simpa using he), hA.stop_notMem i s (by simpa using he)]
        · obtain rfl : q = (s, (0 : I)) := hqs
          refine hA.regular hu j (u := u) (s := s) ?_ ?_
          · erw [Arcs.time_straighten] at hj
            simpa [IntervalData.straighten, hm₀] using hj
          · erw [Arcs.velocity_straighten] at hv
            simpa [hm₀] using hv
  have hr₀' : ∀ s, D'.radius (s, 0) = D.radius s := fun s ↦
    (hr₀ (s, 0) unitInterval.symm_zero).trans (by simp [IntervalData.straighten, hm₀])
  have hr₁' : ∀ s, D'.radius (s, 1) = D'.radius (s₀, 1) := fun s ↦ by
    rw [hr₁ (s, 1) unitInterval.symm_one, hr₁ (s₀, 1) unitInterval.symm_one]
    simp [IntervalData.straighten, hm₁]
  refine ⟨_, hB.toOpenBord (d := d) (boundaryReading (l + 1)).cylinder,
    (hA.ι₀_toOpenBord_straighten hB hc hr₀' _).trans hρ,
    hB.ι₁_toOpenBord_straighten hc hr₁' _, fun η hη ↦ ?_⟩
  -- each traced arrow sends the carried crossings to one place
  have key : ∀ p ∈ ((simplexFunctor τ).obj 0).points, ∃ c, ∀ v, Lists.Family.Hom.toFun (η v)
      (Lists.Family.Hom.toFun ((simplexFunctor τ).map (homOfLE (Fin.zero_le v))) p) = c := by
    intro p hp
    obtain ⟨i, u, hu, hiu⟩ := hknot p hp
    refine ⟨(p.1, ((A.straighten s₀).point i (u, s₀, 1)).1), fun v ↦ ?_⟩
    obtain ⟨f, hf⟩ := exists_ne v
    obtain ⟨x, hx⟩ := Fin.exists_succAbove_eq hf.symm
    obtain rfl : (SimplexCategory.δ f).toOrderHom x = v := hx
    set v := (SimplexCategory.δ f).toOrderHom x
    set q := Lists.Family.Hom.toFun ((simplexFunctor τ).map (homOfLE (Fin.zero_le v))) p
    have hqp : q.1 = p.1 := Lists.Family.Hom.mark_eq _ p
    set g := (boundaryReading (l + 1)).cylinder.read (traceEdge (boundaryVertex hl v))
    have hg : ∀ r, g r = (facePoint f (stdSimplex.vertex x), edgeParam
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) : (Δ[1] : SSet.{0}).obj (op ⦋1⦌)) r) := fun r ↦ by
      refine Prod.ext (Subtype.ext ?_) rfl
      change ((boundaryReading (l + 1)).read ((∂Δ[l + 1] : SSet.{0}).map _ _) r).1 = _
      rw [(boundaryReading (l + 1)).read_map]
      exact (boundaryPoint_boundaryVertex hl v _).trans (map_vertex _ x).symm
    have e : crossingArrows (k := fun i ↦ (d.2.unop i).len)
        (hB.hasNoCompactPiece_simplex g) (hB.simplex g).str = ComposableArrows.mk₁ (η v) := hη v
    have e₀ : crossingFamily (k := fun i ↦ (d.2.unop i).len) (hB.hasNoCompactPiece_simplex g)
        (hB.simplex g).str (stdSimplex.vertex 0) = (simplexFunctor τ).obj v :=
      Functor.congr_obj e 0
    have hη' : transportPt (k := fun i ↦ (d.2.unop i).len) (hB.simplex g).family (hB.simplex g).str
        (stdSimplex.vertex 0) (stdSimplex.vertex 1) q = Lists.Family.Hom.toFun (η v) q :=
      (congrArg (fun F ↦ Lists.Family.Hom.toFun F q)
        (Functor.congr_hom e (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))).trans
          (Lists.Family.toFun_eqToHom_comp _ _ _ _)
    have hqc : IsCrossing (k := fun i ↦ (d.2.unop i).len) (hB.simplex g).family (hB.simplex g).str
        (stdSimplex.vertex 0) q := by
      refine (mem_points_crossingFamily (k := fun i ↦ (d.2.unop i).len)
        (hB.hasNoCompactPiece_simplex g) _ _).1 ?_
      rw [e₀]
      exact Lists.Family.Hom.map_point ((simplexFunctor τ).map (homOfLE (Fin.zero_le v))) hp
    have hq : q = spherePt ρ τ f (stdSimplex.vertex x) p := toFun_map_vertex w f x hp
    have he₀ : edgeParam (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) :
        (Δ[1] : SSet.{0}).obj (op ⦋1⦌)) (stdSimplex.vertex 0) = 0 := by
      ext
      simp [edgeParam]
    have he₁ : edgeParam (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) :
        (Δ[1] : SSet.{0}).obj (op ⦋1⦌)) (stdSimplex.vertex 1) = 1 := by
      ext
      simp [edgeParam]
    have hpos : ((A.straighten s₀).point i (u, g (stdSimplex.vertex 0))).1 = q.2 := by
      rw [hg, he₀, hq, ← (hiu f _).1]
      refine congrArg Prod.fst (Eq.trans ?_ (inclLinear_shiftCoords_zero _ _))
      refine congrArg (inclLinear 1 _) (Prod.ext ?_ (funext fun n ↦ ?_))
      · simp [Arcs.straighten, h₀, hm₀]
      · obtain rfl : n = 0 := Fin.fin_one_eq_zero n
        simp [Arcs.straighten, Arcs.time, hm₀]
    rw [← hη', hB.transportPt_eq g hqc hu hpos (fun r ↦ ?_), hg, he₁, hqp]
    · refine Prod.ext rfl (congrArg (fun z ↦ (inclLinear 1 _ z).1) (Prod.ext ?_ ?_))
      · simp [Arcs.straighten, hm₁]
      · simp [Arcs.straighten, hm₁]
    · rw [hg, hc, hqp]
      exact (hlike₀.straighten_cases hu _ _ _).2.2 ((hiu f _).2)
  intro v v' h
  refine Lists.Family.hom_ext fun q hq ↦ (Lists.Family.toFun_comp _ _ hq).trans ?_
  obtain ⟨p, hp, rfl⟩ := Lists.Family.Hom.exists_point_eq
    ((simplexFunctor τ).map (homOfLE (Fin.zero_le v))) hq
  obtain ⟨c, hcv⟩ := key p hp
  rw [hcv v, ← Lists.Family.toFun_comp _ _ hp, ← Functor.map_comp]
  exact hcv v'

end CobordismLow.DimensionOne
