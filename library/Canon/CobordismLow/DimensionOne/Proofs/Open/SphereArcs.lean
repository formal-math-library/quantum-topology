import Canon.CobordismLow.DimensionOne.Proofs.Open.SphereArcSides
import Canon.CobordismLow.DimensionOne.Proofs.Open.Straighten
import Canon.CobordismLow.DimensionOne.Proofs.Open.SphereParameter

/-!
# The arcs of a shrunk sphere

A sphere of open bordisms which is another one restricted to smaller intervals is the map of
finitely many arcs, one through each list of the first vertex, on the same sides of the centres
over all boundary points.

## Main results

* `CobordismLow.DimensionOne.IsSphereShrinking.exists_arcs`: a shrunk sphere is a sphere of arcs.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism

namespace CobordismLow.DimensionOne

variable {d : Index} {l N : ℕ} {D D' : IntervalData (BoundaryPoints (l + 1)) (d.2.unop 0).len}
  {σw σs : (∂Δ[l + 1] : SSet.{0}) ⟶ openBord.obj d}
  {τ : (Δ[l + 1] : SSet.{0}) ⟶ nerve (Lists.Family d.1 (d.2.unop 0).len)} {β β' : Fin d.1}
  {c c' : List (Lists.Pt (d.2.unop 0).len)}

/-- A crossing of a list on the component of an arc of another list belongs to that list. -/
theorem SphereArc.eq_of_mem_component (H : IsSphereShrinking σw σs D D')
    (w : σs ≫ toListBord.app d = ∂Δ[l + 1].ι ≫ τ)
    (hc : c ∈ ((simplexFunctor τ).obj 0).lists β) (hc' : c' ∈ ((simplexFunctor τ).obj 0).lists β')
    (A : SphereArc D' σw σs τ N β c) {f : Fin (l + 2)} {t : Canon.TopologicalSimplex l}
    {e : Canon.Bordism.Ambient 1} {p q : Lists.Pt (d.2.unop 0).len} (hp : p ∈ c) (hq : q ∈ c')
    (hep : e ∈ connectedComponentIn (memberAt (sphereFace σw f).family t) (carriedPos σs τ f t p))
    (heq : e ∈ connectedComponentIn (memberAt (sphereFace σw f).family t) (carriedPos σs τ f t q)) :
    β = β' ∧ c = c' := by
  have hqc := isCrossing_spherePt w f t (Lists.Family.mem_points hc' hq)
  have hqm : carriedPos σs τ f t q ∈ memberAt (sphereFace σw f).family t :=
    ((H.shrinking f).mem_total_iff.1 hqc.1).1
  have hqcomp : carriedPos σs τ f t q ∈ connectedComponentIn
      (memberAt (sphereFace σw f).family t) (carriedPos σs τ f t p) := by
    rw [connectedComponentIn_eq hep, ← connectedComponentIn_eq heq]
    exact mem_connectedComponentIn hqm
  have hband : (carriedPos σs τ f t q).2 0 ∈ Ioo
      (D'.centre 0 (facePoint f t) - D'.radius (facePoint f t))
      (D'.centre (Fin.last _) (facePoint f t) + D'.radius (facePoint f t)) := by
    rw [H.time_carriedPos]
    constructor <;> linarith [D'.radius_pos (facePoint f t),
      D'.monotone_centre (facePoint f t) (Fin.zero_le q.1.1),
      D'.monotone_centre (facePoint f t) (Fin.le_last q.1.1)]
  obtain ⟨v, hv, hvq⟩ := A.cover f t _ p hp hqcomp hband
  obtain ⟨j, rfl, hj⟩ := A.centre v hv (facePoint f t) q.1.1
    ((congrArg (fun e ↦ e.2 0) hvq).trans (H.time_carriedPos f t q))
  rw [A.knot] at hvq
  have hjc := isCrossing_spherePt w f t (Lists.Family.mem_points hc (List.getElem_mem j.2))
  have hpt : spherePt σs τ f t c[j] = spherePt σs τ f t q := hjc.eq_of_site hqc <| Prod.ext
    ((congrArg Prod.fst (spherePt_mark f t c[j])).trans
      (hj.trans (congrArg Prod.fst (spherePt_mark f t q)).symm))
    (congrArg Prod.fst hvq)
  have := injOn_spherePt w f t (Lists.Family.mem_points hc (List.getElem_mem j.2))
    (Lists.Family.mem_points hc' hq) hpt
  exact ((simplexFunctor τ).obj 0).eq_of_site _ _ _ hc _ hc' _ (List.getElem_mem j.2) _ hq
    (congrArg Lists.site this)

/-- In a window every point of a member is on the component of a carried crossing. -/
theorem IsSphereShrinking.exists_mem_component (H : IsSphereShrinking σw σs D D')
    (w : σs ≫ toListBord.app d = ∂Δ[l + 1].ι ≫ τ) {f : Fin (l + 2)}
    {t : Canon.TopologicalSimplex l} {e : Canon.Bordism.Ambient 1}
    (he : e ∈ memberAt (sphereFace σw f).family t) :
    ∃ (β : Fin d.1) (c : List (Lists.Pt (d.2.unop 0).len)) (p : Lists.Pt (d.2.unop 0).len),
      c ∈ ((simplexFunctor τ).obj 0).lists β ∧ p ∈ c ∧
      e ∈ connectedComponentIn (memberAt (sphereFace σw f).family t) (carriedPos σs τ f t p) := by
  obtain ⟨⟨hlo₀, hlo⟩, hhi, hhi₀⟩ := H.window_lt (facePoint f t)
  have hmid : ∀ j, ((sphereFace σw f).family.intervals 0).midTime j t =
      D.centre j (facePoint f t) :=
    fun j ↦ by
      rw [H.intervals_wide]
      exact IntervalData.mid_grid (k := fun i ↦ (d.2.unop i).len) D _ j t
  have hr := D'.radius_pos (facePoint f t)
  obtain ⟨q, hq, hqc⟩ := (H.shrinking f).exists_crossing_mem_component
    (hasNoCompactPiece_sphereFace σw f) he
    (α := windowStart D D' (facePoint f t)) (β := windowEnd D D' (facePoint f t))
    (by rw [H.intervals_wide]; exact hlo₀) (by rw [hmid]; linarith) (by rw [hmid]; linarith)
    (by rw [H.intervals_wide]; exact hhi₀)
  obtain ⟨p, ⟨β, c, hc, hp⟩, rfl⟩ := exists_spherePt_eq w f t hq
  exact ⟨β, c, p, hc, hp, connectedComponentIn_eq hqc ▸ mem_connectedComponentIn he⟩

/-- Cut arcs which follow the framings of the wide sphere and cover it over the small intervals
give the small sphere. -/
theorem IsSphereShrinking.toOpenBord_eq (H : IsSphereShrinking σw σs D D')
    {A : Arcs (BoundaryPoints (l + 1)) d.1} (hA : A.IsCut D')
    (hmem : ∀ i {v : ℝ}, v ∈ Icc 0 (A.stop i) → ∀ f t,
      (A.point i (v, facePoint f t), t) ∈ (sphereFace σw f).family.part (A.label i) ∧
      A.speed i (v, facePoint f t) • inclLinear 1 A.coords (A.velocity i (v, facePoint f t)) =
        framingVec (sphereFace σw f).str (A.point i (v, facePoint f t), t))
    (hcover : ∀ f t e, e ∈ memberAt (sphereFace σw f).family t →
      e.2 0 ∈ Ioo (D'.centre 0 (facePoint f t) - D'.radius (facePoint f t))
        (D'.centre (Fin.last _) (facePoint f t) + D'.radius (facePoint f t)) →
      ∃ i v, v ∈ Icc 0 (A.stop i) ∧ A.point i (v, facePoint f t) = e) :
    hA.toOpenBord (d := d) (boundaryReading (l + 1)) = σs := by
  refine SSet.boundary.hom_ext fun f ↦ SSet.yonedaEquiv.injective (Subtype.ext ?_)
  have hread : (boundaryReading (l + 1)).read ((SSet.boundary.ι f).app _
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋l⦌))) = facePoint f :=
    ContinuousMap.ext fun t ↦ Subtype.ext rfl
  refine ((congrArg (fun g ↦ hA.simplex (k := fun i ↦ (d.2.unop i).len) (a := ⦋l⦌) g) hread).trans
    (hA.eq_simplex (k := fun i ↦ (d.2.unop i).len) (a := ⦋l⦌) (σ := sphereFace σs f) _
      (H.intervals_small f) (fun β₀ ↦ Set.ext fun x ↦ ?_) fun i u x hu hx ↦ ?_).symm :)
  · obtain ⟨e₀, t⟩ := x
    rw [(H.shrinking f).part_eq, H.intervals_small]
    constructor
    · rintro ⟨hpart, hbox⟩
      refine ⟨hbox, ?_⟩
      have hm : e₀ ∈ memberAt (sphereFace σw f).family t := mem_iUnion.2 ⟨β₀, hpart⟩
      have ht := (IntervalData.mem_box_grid (k := fun i ↦ (d.2.unop i).len) D' (facePoint f)
        (q := ((e₀.2, t) : (Fin 1 → ℝ) × Canon.TopologicalSimplex l))).1 hbox
      obtain ⟨i, v, hv, hve⟩ := hcover f t e₀ hm ht
      have hpart' := (hmem i hv f t).1
      rw [hve] at hpart'
      exact ⟨i, v, by_contra fun hne ↦
        disjoint_left.1 ((sphereFace σw f).family.disjoint hne) hpart' hpart, hv, hve⟩
    · rintro ⟨hbox, i, u, rfl, hu, he⟩
      have hpart' := (hmem i hu f t).1
      rw [show A.point i (u, facePoint f t) = e₀ from he] at hpart'
      exact ⟨hpart', hbox⟩
  · have hm := ((H.shrinking f).mem_total_iff.1 x.2).1
    have hv := (H.shrinking f).vec_eq _ hm x.2
    refine (congrFun hv 0).trans ?_
    refine (framingVec_of_mem _ hm).symm.trans ?_
    refine (congrArg (fun e ↦ framingVec (sphereFace σw f).str (e, x.1.2)) hx.symm).trans ?_
    exact (hmem i hu f x.1.2).2.symm

/-- A shrunk sphere is the sphere of arcs through its lists, on the same sides of the centres over
all boundary points and through the carried crossings. -/
theorem IsSphereShrinking.exists_arcs (H : IsSphereShrinking σw σs D D')
    (w : σs ≫ toListBord.app d = ∂Δ[l + 1].ι ≫ τ) :
    ∃ (A : Arcs (BoundaryPoints (l + 1)) d.1) (hA : A.IsCut D'),
      0 ≤ A.stop ∧ (∀ s₀, A.IsLike s₀ D'.centre) ∧
      hA.toOpenBord (d := d) (boundaryReading (l + 1)) = σs ∧
      ∀ p ∈ ((simplexFunctor τ).obj 0).points, ∃ i u, u ∈ Icc 0 (A.stop i) ∧ ∀ f t,
        (A.point i (u, facePoint f t)).1 = (spherePt σs τ f t p).2 ∧
          A.time i (u, facePoint f t) = D'.centre p.1.1 (facePoint f t) := by
  obtain ⟨N, hN, hS⟩ := exists_isTangentField_sphere σw
  obtain ⟨h, hh, hpos⟩ := exists_sphereParameter H.intervals_wide hN hS
    (fun s ↦ (H.window_lt s).1.1) H.windowStart_le fun s ↦ (H.window_lt s).2.2
  let e := (Fintype.equivFin (Σ β : Fin d.1, ((simplexFunctor τ).obj 0).lists β)).symm
  let B := fun i ↦ Classical.choice (H.exists_sphereArc w hN hS hh hpos (e i).2.2)
  let A : Arcs (BoundaryPoints (l + 1)) d.1 :=
    { num := Fintype.card (Σ β : Fin d.1, ((simplexFunctor τ).obj 0).lists β)
      coords := N
      label := fun i ↦ (e i).1
      stop := fun i ↦ ((e i).2.1.length : ℝ) + 1
      curve := fun i ↦ (B i).curve
      smooth := fun i ↦ (B i).smooth
      speed := fun i ↦ (B i).speed
      speed_pos := fun i ↦ (B i).speed_pos }
  have hmem : ∀ i {v : ℝ}, v ∈ Icc 0 (A.stop i) → ∀ f t,
      (A.point i (v, facePoint f t), t) ∈ (sphereFace σw f).family.total ∧
      A.speed i (v, facePoint f t) • inclLinear 1 N (A.velocity i (v, facePoint f t)) =
        framingVec (sphereFace σw f).str (A.point i (v, facePoint f t), t) := fun i v hv f t ↦
    ⟨mem_iUnion.2 ⟨_, (B i).mem_part v hv f t⟩, (B i).vec v hv f t⟩
  choose fi ti hfi using exists_facePoint_eq (l := l)
  have hA : A.IsCut D' := by
    constructor
    · intro s i i' u u' hu hu' he
      rw [← hfi s] at he
      obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ fun h0 : (e i).2.1 = [] ↦
        ((mem_lists_crossingFamily (k := fun i ↦ (d.2.unop i).len)
          (hasNoCompactPiece_sphereFace σs 0) _ (stdSimplex.vertex 0)).1
          (map_spherePt_mem_lists w 0 _ (e i).2.2)).1.1 (by rw [h0]; rfl)
      obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ fun h0 : (e i').2.1 = [] ↦
        ((mem_lists_crossingFamily (k := fun i ↦ (d.2.unop i).len)
          (hasNoCompactPiece_sphereFace σs 0) _ (stdSimplex.vertex 0)).1
          (map_spherePt_mem_lists w 0 _ (e i').2.2)).1.1 (by rw [h0]; rfl)
      have hb := (B i).mem_component u hu (fi s) (ti s) p hp
      rw [show (B i).curve (u, facePoint (fi s) (ti s)) =
        (B i').curve (u', facePoint (fi s) (ti s)) from he] at hb
      obtain ⟨hβ, hl⟩ := SphereArc.eq_of_mem_component H w (e i).2.2 (e i').2.2 (B i) hp hq hb
        ((B i').mem_component u' hu' (fi s) (ti s) q hq)
      obtain rfl : i = i' := e.injective (Sigma.subtype_ext hβ hl)
      exact ⟨rfl, (B i).injOn _ hu hu' he⟩
    · intro i u s hu h0
      obtain ⟨f, t, rfl⟩ := exists_facePoint_eq s
      obtain ⟨hm, hv⟩ := hmem i hu f t
      rw [h0, map_zero, smul_zero] at hv
      exact ((sphereFace σw f).str.linearIndependent ⟨_, hm⟩).ne_zero 0
        ((framingVec_of_mem _ hm).symm.trans hv.symm)
    · exact fun i s ↦ (B i).start_notMem s
    · exact fun i s ↦ (B i).stop_notMem s
    · intro i u s hu j hj h0
      obtain ⟨f, t, rfl⟩ := exists_facePoint_eq s
      obtain ⟨hm, hv⟩ := hmem i hu f t
      have ht : (A.point i (u, facePoint f t)).2 0 ∈
          Icc (((sphereFace σw f).family.intervals 0).lo j t)
            (((sphereFace σw f).family.intervals 0).hi j t) := by
        rw [H.intervals_wide, IntervalData.grid_lo, IntervalData.grid_hi, A.point_time,
          ← H.centre_eq]
        have := abs_le.1 hj
        constructor <;> linarith [H.radius_lt (facePoint f t)]
      refine (surjectsOntoTimesFrom_iff_vec (sphereFace σw f).str ⟨_, hm⟩).1
        ((sphereFace σw f).family.isBordismFamily_total.submersive _ hm 0 j ht) ?_
      refine (congrArg (fun v : Canon.Bordism.Ambient 1 ↦ v.2 0)
        ((framingVec_of_mem _ hm).symm.trans hv.symm)).trans ?_
      change A.speed i (u, facePoint f t) * (A.velocity i (u, facePoint f t)).2 0 = 0
      rw [h0, mul_zero]
  refine ⟨A, hA, fun i ↦ show (0 : ℝ) ≤ _ + 1 by positivity, fun s₀ i u hu s j ↦
    (B i).same_side H w (e i).2.2 hu s s₀ j,
    H.toOpenBord_eq hA (fun i v hv f t ↦ ⟨(B i).mem_part v hv f t, (B i).vec v hv f t⟩)
      fun f t e₀ he₀ ht ↦ ?_, fun p ⟨β₀, c₀, hc₀, hp⟩ ↦ ?_⟩
  · obtain ⟨β₁, c₁, p, hc₁, hp, hcomp⟩ := H.exists_mem_component w he₀
    obtain ⟨i, hi⟩ := e.surjective ⟨β₁, c₁, hc₁⟩
    obtain ⟨v, hv, hve⟩ := (B i).cover f t e₀ p (by rw [hi]; exact hp) hcomp ht
    exact ⟨i, v, hv, hve⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    obtain ⟨i, hi⟩ := e.surjective ⟨β₀, c₀, hc₀⟩
    have hj' : j < (e i).2.1.length := by rw [hi]; exact hj
    have hget : (e i).2.1[j] = c₀[j] :=
      List.getElem_of_eq (congrArg (fun x ↦ x.2.1) hi) _
    refine ⟨i, (j : ℝ) + 1, ⟨by positivity, show (j : ℝ) + 1 ≤ _ + 1 by
      have : (j : ℝ) ≤ (e i).2.1.length := by exact_mod_cast hj'.le
      linarith⟩, fun f t ↦ ?_⟩
    have hk : A.point i ((j : ℝ) + 1, facePoint f t) = carriedPos σs τ f t c₀[j] := by
      rw [← hget]
      exact (B i).knot ⟨j, hj'⟩ f t
    exact ⟨congrArg Prod.fst hk,
      (congrArg (fun e ↦ e.2 0) hk).trans (H.time_carriedPos f t c₀[j])⟩

end CobordismLow.DimensionOne
