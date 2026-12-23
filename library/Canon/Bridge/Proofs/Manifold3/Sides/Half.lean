/-
The closed side of a surface given by a height function.
-/
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.Manifold.ProductLine

/-!
# The closed side of a surface

A continuous height near a surface that has in suitable charts `H² × ℝ` the sign of the last
coordinate cuts out a closed side `{0 ≤ f}`.  Along the rim of the surface the side has a corner,
which a change of coordinates smooths away, so the side is a 3-manifold whose boundary is the
surface with the part of the ambient boundary in the side, and that part is a 2-manifold whose
boundary is the rim.

## Main results

* `Canon.SurfaceSide.isManifold_side`
* `Canon.SurfaceSide.isManifold_edge`
-/

open Set Topology

noncomputable section

namespace Canon.SurfaceSide

/-- An ambient chart in which a subset is read as a model set gives a chart of the subset. -/
theorem exists_subsetChart {M P H : Type*} [TopologicalSpace M] [TopologicalSpace P]
    [TopologicalSpace H] {A : Set M} (φ : OpenPartialHomeomorph M P) (Q : Set P)
    (hA : ∀ x ∈ φ.source, x ∈ A ↔ φ x ∈ Q) (ψ : Q ≃ₜ H) (p : A) (hp : (p : M) ∈ φ.source) :
    ∃ e : OpenPartialHomeomorph A H, p ∈ e.source ∧
      ∀ y ∈ e.source, (y : M) ∈ φ.source ∧ ∀ h : φ y ∈ Q, e y = ψ ⟨φ y, h⟩ := by
  classical
  let f : A → H := fun y =>
    if h : φ y ∈ Q then ψ ⟨φ y, h⟩ else ψ ⟨φ p, (hA _ hp).1 p.2⟩
  let g : H → A := fun z =>
    if h : φ.symm (ψ.symm z : P) ∈ A then ⟨_, h⟩ else p
  have hf : ∀ y : A, (hy : (y : M) ∈ φ.source) → f y = ψ ⟨φ y, (hA _ hy).1 y.2⟩ := fun y hy => by
    simp [f, (hA _ hy).1 y.2]
  have hg : ∀ z, (ψ.symm z : P) ∈ φ.target → (g z : M) = φ.symm (ψ.symm z : P) := fun z hz => by
    have : φ.symm (ψ.symm z : P) ∈ A :=
      (hA _ (φ.map_target hz)).2 (by rw [φ.right_inv hz]; exact (ψ.symm z).2)
    simp [g, this]
  refine ⟨{
    toFun := f
    invFun := g
    source := Subtype.val ⁻¹' φ.source
    target := (fun z => (ψ.symm z : P)) ⁻¹' φ.target
    map_source' := fun y hy => by
      show (ψ.symm (f y) : P) ∈ φ.target
      rw [hf y hy, ψ.symm_apply_apply]
      exact φ.map_source hy
    map_target' := fun z hz => by
      show (g z : M) ∈ φ.source
      rw [hg z hz]
      exact φ.map_target hz
    left_inv' := fun y hy => Subtype.ext <| by
      have h : (ψ.symm (f y) : P) = φ y := by rw [hf y hy, ψ.symm_apply_apply]
      rw [hg _ (by rw [h]; exact φ.map_source hy), h, φ.left_inv hy]
    right_inv' := fun z hz => by
      have hs : (g z : M) ∈ φ.source := by rw [hg z hz]; exact φ.map_target hz
      rw [hf _ hs]
      refine ψ.symm.injective ?_
      rw [ψ.symm_apply_apply]
      exact Subtype.ext (by show φ (g z : M) = _; rw [hg z hz, φ.right_inv hz])
    open_source := φ.open_source.preimage continuous_subtype_val
    open_target := φ.open_target.preimage (continuous_subtype_val.comp ψ.symm.continuous)
    continuousOn_toFun := by
      refine continuousOn_iff_continuous_domRestrict.2 ?_
      have : Continuous fun y : ↥(Subtype.val ⁻¹' φ.source : Set A) =>
          ψ ⟨φ (y.1 : M), (hA _ y.2).1 y.1.2⟩ :=
        ψ.continuous.comp ((φ.continuousOn.comp_continuous
          (continuous_subtype_val.comp continuous_subtype_val) fun y => y.2).subtype_mk _)
      exact this.congr fun y => (hf y.1 y.2).symm
    continuousOn_invFun := by
      rw [IsEmbedding.subtypeVal.isInducing.continuousOn_iff]
      exact (φ.continuousOn_symm.comp (continuous_subtype_val.comp ψ.symm.continuous).continuousOn
        fun _ h => h).congr hg }, hp, fun y hy => ⟨hy, fun h => by simp [f, h]⟩⟩

/-- A half-plane times a half-line, with its corner smoothed, is the half-space. -/
def cornerHomeomorph :
    {y : EuclideanHalfSpace 2 × ℝ | 0 ≤ y.2} ≃ₜ EuclideanHalfSpace 3 where
  toFun y := ⟨!₂[min (y.1.1.1 0) y.1.2, y.1.1.1 0 - y.1.2, y.1.1.1 1], by
    simp [y.1.1.2, show (0 : ℝ) ≤ y.1.2 from y.2]⟩
  invFun v := ⟨(⟨!₂[v.1 0 + max (v.1 1) 0, v.1 2], by
      simp only [Matrix.cons_val_zero]
      linarith [v.2, le_max_right (v.1 1) 0]⟩, v.1 0 + max (-v.1 1) 0), by
    show (0 : ℝ) ≤ v.1 0 + max (-v.1 1) 0
    linarith [v.2, le_max_right (-v.1 1) 0]⟩
  left_inv y := by
    refine Subtype.ext (Prod.ext (Subtype.ext (PiLp.ext fun i => ?_)) ?_)
    · fin_cases i
      · show min (y.1.1.1 0) y.1.2 + max (y.1.1.1 0 - y.1.2) 0 = y.1.1.1 0
        rcases le_total (y.1.1.1 0) y.1.2 with h | h <;> simp [h]
      · rfl
    · show min (y.1.1.1 0) y.1.2 + max (-(y.1.1.1 0 - y.1.2)) 0 = y.1.2
      rcases le_total (y.1.1.1 0) y.1.2 with h | h <;> simp [h]
  right_inv v := by
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i
    · show min (v.1 0 + max (v.1 1) 0) (v.1 0 + max (-v.1 1) 0) = v.1 0
      rcases le_total 0 (v.1 1) with h | h <;> simp [h]
    · show v.1 0 + max (v.1 1) 0 - (v.1 0 + max (-v.1 1) 0) = v.1 1
      rcases le_total 0 (v.1 1) with h | h <;> simp [h]
    · rfl
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk ((Continuous.subtype_mk ?_ _).prodMk (by fun_prop)) _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop

/-- The part of the corner on the ambient boundary is a half-plane. -/
def edgeHomeomorph :
    {y : EuclideanHalfSpace 2 × ℝ | y.1.1 0 = 0 ∧ 0 ≤ y.2} ≃ₜ EuclideanHalfSpace 2 where
  toFun y := ⟨!₂[y.1.2, y.1.1.1 1], by simpa using y.2.2⟩
  invFun v := ⟨(⟨!₂[0, v.1 1], by simp⟩, v.1 0), rfl, v.2⟩
  left_inv y := by
    refine Subtype.ext (Prod.ext (Subtype.ext (PiLp.ext fun i => ?_)) rfl)
    fin_cases i
    · exact y.2.1.symm
    · rfl
  right_inv v := by
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i <;> rfl
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk ((Continuous.subtype_mk ?_ _).prodMk (by fun_prop)) _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop

/-- The bounding hyperplane of the half-space is the plane. -/
def hyperplaneHomeomorph :
    {v : EuclideanHalfSpace 3 | v.1 0 = 0} ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun v := !₂[v.1.1 1, v.1.1 2]
  invFun w := ⟨⟨!₂[0, w 0, w 1], by simp⟩, rfl⟩
  left_inv v := by
    refine Subtype.ext (Subtype.ext (PiLp.ext fun i => ?_))
    fin_cases i
    · exact v.2.symm
    all_goals rfl
  right_inv w := by
    refine PiLp.ext fun i => ?_
    fin_cases i <;> rfl
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop

variable {M : Type*} [TopologicalSpace M]

/-- In a chart `H² × ℝ` the boundary is where the half-plane coordinate vanishes. -/
theorem mem_manifoldBoundary_iff_chart (c : OpenPartialHomeomorph M (EuclideanHalfSpace 2 × ℝ))
    {x : M} (hx : x ∈ c.source) : x ∈ manifoldBoundary 3 M ↔ (c x).1.1 0 = 0 := by
  rw [OpenPartialHomeomorph.mem_manifoldBoundary_iff
      (c.transHomeomorph halfSpaceProdLine) (x := x) hx,
    mem_manifoldBoundary_halfSpace_iff]
  exact iff_of_eq (congrArg (· = 0) (halfSpaceProdLine_apply_zero (c x)))

variable {N S : Set M} {f : M → ℝ}

/-- The closed side is a manifold with boundary: the surface and the ambient boundary. -/
theorem isManifold_side (hM : IsTopologicalManifoldWithBoundary 3 M) (hN : IsOpen N)
    (hf : ContinuousOn f N) (hz : ∀ x ∈ N, f x = 0 ↔ x ∈ S)
    (hloc : ∀ s ∈ S, ∃ c : OpenPartialHomeomorph M (EuclideanHalfSpace 2 × ℝ),
      s ∈ c.source ∧ c.source ⊆ N ∧ ∀ x ∈ c.source,
        (0 ≤ f x ↔ 0 ≤ (c x).2) ∧ (f x ≤ 0 ↔ (c x).2 ≤ 0)) :
    IsTopologicalManifoldWithBoundary 3 {x | x ∈ N ∧ 0 ≤ f x} ∧
      ∀ x : {x | x ∈ N ∧ 0 ≤ f x}, x ∈ manifoldBoundary 3 {x | x ∈ N ∧ 0 ≤ f x} ↔
        (x : M) ∈ S ∨ (x : M) ∈ manifoldBoundary 3 M := by
  have := hM.t2Space
  have := hM.secondCountable
  set X : Set M := {x | x ∈ N ∧ 0 ≤ f x}
  have key : ∀ x : X, ∃ e : OpenPartialHomeomorph X (EuclideanHalfSpace 3), x ∈ e.source ∧
      (x ∈ manifoldBoundary 3 X ↔ (x : M) ∈ S ∨ (x : M) ∈ manifoldBoundary 3 M) := fun x => by
    by_cases hxS : (x : M) ∈ S
    · obtain ⟨c, hxc, hcN, hc⟩ := hloc _ hxS
      obtain ⟨e, hxe, he⟩ := exists_subsetChart (A := X) c {y | 0 ≤ y.2}
        (fun y hy => ⟨fun h => (hc y hy).1.1 h.2, fun h => ⟨hcN hy, (hc y hy).1.2 h⟩⟩)
        cornerHomeomorph x hxc
      refine ⟨e, hxe, iff_of_true ?_ (Or.inl hxS)⟩
      rw [OpenPartialHomeomorph.mem_manifoldBoundary_iff e hxe,
        mem_manifoldBoundary_halfSpace_iff, (he x hxe).2 ((hc _ hxc).1.1 x.2.2)]
      have h0 : (c x).2 = 0 := by
        have hf0 : f x = 0 := (hz _ x.2.1).2 hxS
        exact le_antisymm ((hc _ hxc).2.1 hf0.le) ((hc _ hxc).1.1 hf0.ge)
      show min ((c x).1.1 0) (c x).2 = 0
      rw [h0]
      exact min_eq_right (c x).1.2
    · have hpos : 0 < f x := x.2.2.lt_of_ne fun h => hxS ((hz _ x.2.1).1 h.symm)
      obtain ⟨d, hd⟩ := hM.exists_chart (x : M)
      let W : Set M := N ∩ f ⁻¹' Ioi 0
      have hW : IsOpen W := hf.isOpen_inter_preimage hN isOpen_Ioi
      obtain ⟨e, hxe, he⟩ := exists_subsetChart (A := X) (d.restrOpen W hW) univ
        (fun y hy => iff_of_true ⟨hy.2.1, le_of_lt hy.2.2⟩ (mem_univ _))
        (Homeomorph.Set.univ _) x ⟨hd, x.2.1, hpos⟩
      refine ⟨e, hxe, ?_⟩
      rw [OpenPartialHomeomorph.mem_manifoldBoundary_iff e hxe, (he x hxe).2 (mem_univ _)]
      simp only [hxS, false_or]
      exact (OpenPartialHomeomorph.mem_manifoldBoundary_iff d hd).symm
  refine ⟨⟨inferInstance, inferInstance, fun x => ?_⟩, fun x => ?_⟩
  · obtain ⟨e, he, -⟩ := key x
    exact ⟨e, he⟩
  · obtain ⟨-, -, he⟩ := key x
    exact he

/-- The part of the ambient boundary in the closed side is a surface with the rim as boundary. -/
theorem isManifold_edge (hM : IsTopologicalManifoldWithBoundary 3 M) (hN : IsOpen N)
    (hf : ContinuousOn f N) (hz : ∀ x ∈ N, f x = 0 ↔ x ∈ S)
    (hloc : ∀ s ∈ S, ∃ c : OpenPartialHomeomorph M (EuclideanHalfSpace 2 × ℝ),
      s ∈ c.source ∧ c.source ⊆ N ∧ ∀ x ∈ c.source,
        (0 ≤ f x ↔ 0 ≤ (c x).2) ∧ (f x ≤ 0 ↔ (c x).2 ≤ 0)) :
    IsTopologicalManifoldWithBoundary 2 {x | x ∈ N ∧ 0 ≤ f x ∧ x ∈ manifoldBoundary 3 M} ∧
      ∀ x : {x | x ∈ N ∧ 0 ≤ f x ∧ x ∈ manifoldBoundary 3 M},
        x ∈ manifoldBoundary 2 {x | x ∈ N ∧ 0 ≤ f x ∧ x ∈ manifoldBoundary 3 M} ↔ (x : M) ∈ S := by
  have := hM.t2Space
  have := hM.secondCountable
  set Y : Set M := {x | x ∈ N ∧ 0 ≤ f x ∧ x ∈ manifoldBoundary 3 M}
  have key : ∀ x : Y, ∃ e : OpenPartialHomeomorph Y (EuclideanHalfSpace 2), x ∈ e.source ∧
      (x ∈ manifoldBoundary 2 Y ↔ (x : M) ∈ S) := fun x => by
    by_cases hxS : (x : M) ∈ S
    · obtain ⟨c, hxc, hcN, hc⟩ := hloc _ hxS
      obtain ⟨e, hxe, he⟩ := exists_subsetChart (A := Y) c {y | y.1.1 0 = 0 ∧ 0 ≤ y.2}
        (fun y hy => ⟨fun h => ⟨(mem_manifoldBoundary_iff_chart c hy).1 h.2.2, (hc y hy).1.1 h.2.1⟩,
          fun h => ⟨hcN hy, (hc y hy).1.2 h.2, (mem_manifoldBoundary_iff_chart c hy).2 h.1⟩⟩)
        edgeHomeomorph x hxc
      refine ⟨e, hxe, iff_of_true ?_ hxS⟩
      rw [OpenPartialHomeomorph.mem_manifoldBoundary_iff e hxe,
        mem_manifoldBoundary_halfSpace_iff,
        (he x hxe).2 ⟨(mem_manifoldBoundary_iff_chart c hxc).1 x.2.2.2, (hc _ hxc).1.1 x.2.2.1⟩]
      have hf0 : f x = 0 := (hz _ x.2.1).2 hxS
      exact le_antisymm ((hc _ hxc).2.1 hf0.le) ((hc _ hxc).1.1 hf0.ge)
    · have hpos : 0 < f x := x.2.2.1.lt_of_ne fun h => hxS ((hz _ x.2.1).1 h.symm)
      obtain ⟨d, hd⟩ := hM.exists_chart (x : M)
      let W : Set M := N ∩ f ⁻¹' Ioi 0
      have hW : IsOpen W := hf.isOpen_inter_preimage hN isOpen_Ioi
      have hiff : ∀ y ∈ d.source, y ∈ manifoldBoundary 3 M ↔ (d y).1 0 = 0 := fun y hy => by
        rw [OpenPartialHomeomorph.mem_manifoldBoundary_iff d hy, mem_manifoldBoundary_halfSpace_iff]
      obtain ⟨e, hxe, -⟩ := exists_subsetChart (A := Y) (d.restrOpen W hW) {v | v.1 0 = 0}
        (fun y hy => ⟨fun h => (hiff y hy.1).1 h.2.2,
          fun h => ⟨hy.2.1, le_of_lt hy.2.2, (hiff y hy.1).2 h⟩⟩)
        hyperplaneHomeomorph x ⟨hd, x.2.1, hpos⟩
      refine ⟨e.trans euclideanToHalfSpace, by simp [hxe], iff_of_false ?_ hxS⟩
      exact fun h => h ⟨e, hxe⟩
  refine ⟨⟨inferInstance, inferInstance, fun x => ?_⟩, fun x => ?_⟩
  · obtain ⟨e, he, -⟩ := key x
    exact ⟨e, he⟩
  · obtain ⟨-, -, he⟩ := key x
    exact he

end Canon.SurfaceSide
