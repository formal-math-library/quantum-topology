import Canon.CobordismGeneral.Generation.Proofs.Exports.PlanarData
import Canon.CobordismGeneral.Values.Proofs.Forced.IdleEdge
import Canon.CobordismGeneral.Values.Proofs.LowerUnits.PlaneIndex

/-!
# Regular bordisms from curves in a plane of times

The last time `±(T - f X)` of the two times `X, T` before it, less squares of earlier ones and
plus the square of the rest, has no critical point.  Over a plane grid transverse to the graph of
`f` it gives placed models, so plane grids and curves give maps into every class of bordisms read
in the two directions.  Where the grid stays transverse with one of its directions whole, the
bordisms are degenerate in that direction, up to components.

## Main definitions

* `CobordismGeneral.Values.planeHeight`, `cellFamily`: the function and the families.
* `CobordismGeneral.Values.planeMap`: the maps of diagrams.

## Main results

* `CobordismGeneral.Values.isPlanarModel_cellGrid`: the models.
* `CobordismGeneral.Values.cellFamily_congr`, `reindex_cellFamily`: their naturality.
* `CobordismGeneral.Values.exists_degenerate_planeMap`: degenerate members.
-/

open CategoryTheory MonoidalCategory Opposite Set Matrix Canon Canon.Bordism HigherCat CobordismLow
open CobordismGeneral.Generation
open CobordismLow.Opens (fieldBord)
open scoped Simplicial ContDiff

noncomputable section

namespace CobordismGeneral.Values

/-- The signed height of the plane over the graph of a function of the first time. -/
def planeHeight {P : Type} (σ : ℝ) (f : ℝ × P → ℝ) (z : Coord 2 × P) : ℝ :=
  σ * (z.1 1 - f (z.1 0, z.2))

variable {j c : ℕ} {P : Type} [TopologicalSpace P] {σ : ℝ} {f : ℝ × P → ℝ}

section Height

variable (hf : IsSmoothAlongFibres f univ)
include hf

/-- The height is smooth along fibres. -/
theorem isSmoothAlongFibres_planeHeight : IsSmoothAlongFibres (planeHeight σ f) univ := by
  have h₀ : IsSmoothAlongFibres (fun z : Coord 2 × P ↦ f (z.1 0, z.2)) univ :=
    (hf.comp_right isOpen_univ
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0)).mono fun _ _ ↦ trivial
  exact (IsSmoothAlongFibres.of_contDiff (g := fun x : Coord 2 × ℝ ↦ σ * (x.1 1 - x.2))
    (by fun_prop)).comp ((IsSmoothAlongFibres.of_contDiff contDiff_id).prodMk h₀) isOpen_univ
      isOpen_univ (mapsTo_univ _ _)

/-- Its values on vectors. -/
theorem fibreDeriv_planeHeight (z : Coord 2 × P) (w : Coord 2) :
    fibreDeriv (planeHeight σ f) z w =
      σ * (w 1 - deriv (fun X ↦ f (X, z.2)) (z.1 0) * w 0) := by
  have hg : ContDiff ℝ 1 fun X ↦ f (X, z.2) :=
    contDiff_iff_contDiffAt.2 fun X ↦ (hf.1 (X, z.2) trivial).of_le (WithTop.coe_le_coe.2 le_top)
  have h : HasFDerivAt (fun v ↦ planeHeight σ f (v, z.2))
      (σ • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 -
        deriv (fun X ↦ f (X, z.2)) (z.1 0) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0)) z.1 :=
    ((hasFDerivAt_apply (1 : Fin 2) z.1).sub
      (((hg.differentiable one_ne_zero _).hasDerivAt).comp_hasFDerivAt z.1
        (hasFDerivAt_apply (0 : Fin 2) z.1))).const_mul σ
  rw [fibreDeriv, h.fderiv]
  simp

/-- It has no critical point. -/
theorem fibreDeriv_planeHeight_ne_zero (hσ : |σ| = 1) (z : Coord 2 × P) :
    fibreDeriv (planeHeight σ f) z ≠ 0 := fun h ↦ by
  have h' := congrArg (fun L : Coord 2 →L[ℝ] ℝ ↦ L (Pi.single 1 1)) h
  simp [fibreDeriv_planeHeight hf] at h'
  simp [h'] at hσ

end Height

variable {k : Fin 2 → SimplexCategory} {D : MovingGrid P fun r ↦ (k r).len}

/-- **The models of transverse grids.** -/
theorem isPlanarModel_cellGrid (B : C(P, FramingSpace (c + 2) (j + 3))) (hc : c ≤ j + 1)
    (hσ : |σ| = 1) (hf : IsSmoothAlongFibres f univ) (h : IsTransverse D f) :
    IsPlanarModel (cellGrid D j) (planeHeight σ f) B := by
  have habs : ∀ z, |planeHeight σ f z| = |z.1 1 - f (z.1 0, z.2)| := fun z ↦ by
    rw [planeHeight, abs_mul, hσ, one_mul]
  have hspan : ∀ p, ∀ z ∈ planeSpan (cellGrid D j) p, z ∈ D.span p := fun p z hz s ↦ by
    obtain ⟨h₁, h₂⟩ := (cellGrid_plane D j (planeDir j s).castSucc s rfl).1 p
    exact ⟨h₁ ▸ (hz s).1, h₂ ▸ (hz s).2⟩
  have hlast : ∀ p, ∀ x ∈ lastSpan (cellGrid D j) p, |x| < 1 / 100 := fun p x hx ↦ by
    have h₁ := (cellGrid_last D j 0 p).1
    have h₂ := (cellGrid_last D j (Fin.last _) p).2
    refine abs_lt.2 ⟨?_, h₂ ▸ hx.2⟩
    have := hx.1
    rw [h₁] at this
    linarith
  refine
    { smooth := isSmoothAlongFibres_planeHeight hf
      le := hc
      untimed := fun i hi y p hx ↦ ?_
      timed := fun i hi _ y p z hz x hx ↦ ?_
      first_plane := fun y p z hz hy hI ↦ ?_
      second_plane := fun y p z hz hy hd hI ↦ ?_
      critical := fun y p z _ hd ↦ absurd hd (fibreDeriv_planeHeight_ne_zero hf hσ (z, p)) }
  · have := seven_le_abs_cellGrid D j i.castSucc (by simp; omega) y p 0 hx
    norm_num at this
  · have h7 := seven_le_abs_cellGrid D j i.castSucc (by simpa using hi) y p x hx
    have hq := (le_abs_self _).trans ((habs (z, p)).le.trans (h.bound p z (hspan p z hz)))
    rw [(cellGrid_last D j 0 p).1]
    nlinarith [sq_abs x, mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 7) h7]
  · obtain ⟨x, hlo, hhi⟩ := (cellGrid_plane D j (planeDir j 0).castSucc 0 rfl).2 y
    rw [hlo, hhi] at hy
    have := h.first x p z (hspan p z hz) hy
    have := hlast p _ hI
    rw [habs] at this
    linarith
  · obtain ⟨x, hlo, hhi⟩ := (cellGrid_plane D j (planeDir j 1).castSucc 1 rfl).2 y
    rw [hlo, hhi] at hy
    simp [fibreDeriv_planeHeight hf] at hd
    have hσ0 : σ ≠ 0 := fun e ↦ by simp [e] at hσ
    have := h.second x p z (hspan p z hz) hy (hd.resolve_left hσ0)
    have := hlast p _ hI
    rw [habs] at this
    linarith

/-- The models of grids which are transverse when there is a colour. -/
theorem isProfileModel_cellGrid (B : C(P, FramingSpace (c + 2) (j + 3))) (hc : c ≤ j + 1)
    (hσ : |σ| = 1) (hf : IsSmoothAlongFibres f univ) {m : ℕ} {o : Option (Fin m)}
    (h : o.isSome → IsTransverse D f) :
    IsProfileModel (cellGrid D j) (timedRows B) (planeProfile (planeHeight σ f)) (modelForm B c)
      (standardFrame (j + 2) P) o where
  smooth := isSmoothAlongFibres_planeProfile (isSmoothAlongFibres_planeHeight hf)
  nondeg := modelForm_nondeg B (by omega) fun hc' ↦ by omega
  continuousOn_frame := (standardFrame (j + 2) P).continuous.continuousOn
  frame_indep q _ := linearIndependent_standardFrame q
  regular ho :=
    ((isPlanarModel_cellGrid B hc hσ hf (h ho)).isProfileModel (standardFrame (j + 2) P).continuous
      linearIndependent_standardFrame (o := o)).regular ho

variable [T2Space P] (B₀ : FramingSpace (c + 2) (j + 3))
  (tag₀ : C(Coord (j + 3), Fin (j + 3) → Coord (j + 3))) (hc : c ≤ j + 1) (hσ : |σ| = 1)
  (hf : IsSmoothAlongFibres f univ)

section Family

variable {m : ℕ} {o : Option (Fin m)} (h : o.isSome → IsTransverse D f) {a : SimplexCategory}
  (g : C(Canon.TopologicalSimplex a.len, P))

/-- The labelled family of a curve over a plane grid, with given vectors and labels. -/
def cellFamily : StructuredFamily (fieldStructure (labelType (j + 3))) m
    (fun r ↦ ((planeIndex j).obj k r).len) a :=
  (isProfileModel_cellGrid (ContinuousMap.const P B₀) hc hσ hf h).family
    (tag := fun q ↦ tag₀ q.1) (tag₀.continuous.comp continuous_fst).continuousOn g

/-- The families have no critical points. -/
theorem hasCriticalPointsIn_cellFamily (Q : CriticalData (j + 3) → Prop) :
    HasCriticalPointsIn Q (cellFamily B₀ tag₀ hc hσ hf h g) :=
  IsProfileModel.hasCriticalPointsIn (isProfileModel_cellGrid _ hc hσ hf h)
    (tag := fun _ q ↦ tag₀ q.1)
    (fun _ ↦ (tag₀.continuous.comp continuous_fst).continuousOn) g fun _ u p _ hd _ _ _ _ ↦
      absurd ((profileDeriv_planeProfile_eq_zero_iff (isSmoothAlongFibres_planeHeight hf)
        (u, p)).1 hd).2.2 (fibreDeriv_planeHeight_ne_zero hf hσ _)

/-- **Families over the same intervals with the same curve are equal.** -/
theorem cellFamily_congr {P' : Type} [TopologicalSpace P'] [T2Space P'] {f' : ℝ × P' → ℝ}
    (hf' : IsSmoothAlongFibres f' univ) {D' : MovingGrid P' fun r ↦ (k r).len}
    {o' : Option (Fin m)} (h' : o'.isSome → IsTransverse D' f')
    (g' : C(Canon.TopologicalSimplex a.len, P')) (ho : o = o') (hI : D.grid g = D'.grid g')
    (he : ∀ X s, f' (X, g' s) = f (X, g s)) :
    cellFamily B₀ tag₀ hc hσ hf h g = cellFamily B₀ tag₀ hc hσ hf' h' g' := by
  refine IsProfileModel.family_congr _ _ _ _ _ _ ho (grid_cellGrid_congr D g g' hI j) (fun u s ↦ ?_)
    fun u s _ ↦ ⟨rfl, rfl⟩
  refine funext fun r ↦ ?_
  cases r using Fin.lastCases with
  | last =>
    simp only [profileTimes_last, planeProfile, planeHeight, he]
    rfl
  | cast r => simp only [profileTimes_castSucc]; rfl

/-- **Images of families under maps of vertices and colours.** -/
theorem reindex_cellFamily {k' : Fin 2 → SimplexCategory} (θ : k' ⟶ k) {m' : ℕ}
    (φ : Fin m → Option (Fin m'))
    (h' : (o.bind φ).isSome → IsTransverse (D.reindex fun r ↦ (θ r).toOrderHom) f) :
    (cellFamily B₀ tag₀ hc hσ hf h g).reindex φ
        (fun i ↦ ((planeIndex j).map θ i).toOrderHom) (𝟙 a) =
      cellFamily B₀ tag₀ hc hσ hf h' g := by
  have hsome : (o.bind φ).isSome → o.isSome := by
    cases o <;> simp
  refine (IsProfileModel.reindex_family (isProfileModel_cellGrid (ContinuousMap.const P B₀) hc hσ
    hf h) _ g φ _ ((isProfileModel_cellGrid _ hc hσ hf h).reindex _ hsome)).trans ?_
  exact IsProfileModel.family_congr _ _ _ _ _ _ rfl
    (congrArg (fun E : MovingGrid P fun r ↦ ((planeIndex j).obj k' r).len ↦ E.grid g)
      (reindex_cellGrid D θ j)) (fun _ _ ↦ rfl) fun _ _ _ ↦ ⟨rfl, rfl⟩

/-- Where the grid stays transverse with one direction whole, the times from there on are
submersive. -/
theorem surjectsOntoTimesFrom_cellFamily (s : Fin 2)
    (hw : o.isSome → IsTransverse (wholeGrid D s) f) (p : Point (j + 3) a.len)
    (hp : p ∈ (cellFamily B₀ tag₀ hc hσ hf h g).family.total) :
    SurjectsOntoTimesFrom (verticalTangent (cellFamily B₀ tag₀ hc hσ hf h g).family.total p)
      (planeDir j s).castSucc := by
  have hm := isProfileModel_cellGrid (ContinuousMap.const P B₀) hc hσ hf h
  obtain ⟨i, -, -, -⟩ := (hm.isPlaced.mem_total_family_iff g p).1 hp
  have hsome : o.isSome := by
    cases o
    · exact i.elim0
    · rfl
  have hP := Sites.isPatchOf_labelled hm.isPlaced (tag := fun _ q ↦ tag₀ q.1)
    (fun _ ↦ (tag₀.continuous.comp continuous_fst).continuousOn) g i
    fun i' ↦ (CobordismLow.Sites.subsingleton_toList o).elim i' i
  obtain ⟨q, hq, rfl⟩ : p ∈ _ '' _ := hP.image_eq.ge ⟨trivial, hp⟩
  intro w
  have hends := cellGrid_ends D (wholeGrid D s) (fun r x ↦ (wholeGrid_ends D s r x).1)
    (fun r x ↦ (wholeGrid_ends D s r x).2) j
  have hq' : profileTimes (timedRows (ContinuousMap.const P B₀)) (planeProfile (planeHeight σ f))
      (modelForm (ContinuousMap.const P B₀) c) (q.1, g q.2) ∈
        (cellGrid (wholeGrid D s) j).span (g q.2) := fun r ↦ by
    rw [← (hends r (g q.2)).1, ← (hends r (g q.2)).2]
    exact hq r
  obtain ⟨x, hlo, hhi⟩ :=
    (cellGrid_plane (wholeGrid D s) j (planeDir j s).castSucc s rfl).2 0
  obtain ⟨h₁, h₂⟩ := (cellGrid_plane D j (planeDir j s).castSucc s rfl).1 (g q.2)
  have hr := hq (planeDir j s).castSucc
  obtain ⟨v, hv⟩ := (isProfileModel_cellGrid (ContinuousMap.const P B₀) hc hσ hf hw).regular hsome
    (q.1, g q.2) hq' (planeDir j s).castSucc 0 (by
      rw [hlo, hhi]
      simp only [wholeGrid, if_true]
      exact ⟨(h₁ ▸ hr.1).le, (h₂ ▸ hr.2).le⟩) w
  have hφ := hasFDerivAt_profileParam (L := timedRows (ContinuousMap.const P B₀))
    (μ := planeProfile (planeHeight σ f)) (B := modelForm (ContinuousMap.const P B₀) c)
    (isSmoothAlongFibres_planeProfile (isSmoothAlongFibres_planeHeight hf)) (q.1, g q.2)
  refine ⟨_, (hP.verticalTangent_eq hq).symm ▸
    Submodule.mem_map_of_mem (LinearMap.mem_range_self _ v), fun r hr ↦ ?_⟩
  refine Eq.trans ?_ (hv r hr)
  exact congrArg (fun L : Coord (j + 3) →L[ℝ] (Fin (j + 3 + 1) → ℝ) × Coord (j + 3) ↦ (L v).2 r)
    hφ.fderiv

end Family

/-! ### The maps -/

variable {X : Local.Diagram 2} (ρ : X ⟶ Local.corep (Local.Index.mk 1 k))
  (hρ : ∀ {d : Local.Index 2} {l : SimplexCategoryᵒᵖ} (x : (X.obj d).obj l),
    (colour (k := k) ((ρ.app d).app l x : Local.Index.mk 1 k ⟶ d)).isSome →
      IsTransverse (faceGrid (k := k) D ((ρ.app d).app l x : Local.Index.mk 1 k ⟶ d)) f)
  {S : SSet.{0}} (Rd : DimensionOne.SimplexReading S P) (Q : CriticalData (j + 3) → Prop)

/-- **The map of a curve over the faces of a plane grid.** -/
def planeMap : X ⋙ tensorRight S ⟶ planeReading j ⋙ (criticalSub Q).toDiagram where
  app d :=
    { app := fun l ↦ ↾fun y ↦
        ⟨cellFamily B₀ tag₀ hc hσ hf (hρ y.1) (Rd.read y.2) (a := l.unop),
          hasCriticalPointsIn_cellFamily B₀ tag₀ hc hσ hf (hρ y.1) _ Q⟩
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

end CobordismGeneral.Values

end
