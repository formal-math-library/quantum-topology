import Canon.Bridge.Proofs.HigherBord.Embedded.Retime
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.Functor
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.VertexThickening
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.HomClasses

/-!
# Closed manifolds embedded at the middle times of objects

When a closed manifold is embedded onto the slice of an object at the midpoint of its interval,
the object read at times drawn to the midpoint is a path from it to the thickening of the manifold,
over any smaller interval. All these paths differ by the canonical classes between thickenings, so
the functor of closed manifolds takes the manifold canonically to the object.

## Main definitions

* `Canon.Bordism.IsMidSlice`: the manifold is embedded onto the slice at the midpoint.
* `Canon.Bordism.midPath`: the path to a thickening.
* `Canon.Bordism.midIso`: the isomorphism with the image of the manifold.

## Main results

* `Canon.Bordism.cls_midPath_comp_thickeningHom`.
* `Canon.Bordism.midIso_hom_comp_pathHom`.
-/

open CategoryTheory Simplicial Opposite Set
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Canon.Bordism

open PathGroupoid
open SimplicialSpace.HomotopyCategory (ofPaths pathHom ofPaths_map)

attribute [local instance] kanComplex_segalSpaces_pBordOfDim kanComplex_pBordOfDim
  Canon.TopologicalSimplex.uniqueZero

variable {d : ℕ}

/-! ### Weights -/

/-- A weight which runs through the unit interval in its first half and then stays. -/
def earlyWeight : C(I, I) :=
  ⟨fun a ↦ projIcc 0 1 zero_le_one (2 * (a : ℝ)), by fun_prop⟩

/-- A weight which stays in the first half and then runs through the unit interval. -/
def lateWeight : C(I, I) :=
  ⟨fun a ↦ projIcc 0 1 zero_le_one (2 * (a : ℝ) - 1), by fun_prop⟩

@[simp] theorem earlyWeight_zero : earlyWeight 0 = 0 := by
  simp [earlyWeight]

@[simp] theorem earlyWeight_one : earlyWeight 1 = 1 :=
  projIcc_of_right_le zero_le_one (by norm_num)

@[simp] theorem lateWeight_zero : lateWeight 0 = 0 :=
  projIcc_of_le_left zero_le_one (by norm_num)

@[simp] theorem lateWeight_one : lateWeight 1 = 1 :=
  projIcc_of_right_le zero_le_one (by norm_num)

/-! ### Objects drawn to their middle times -/

section Drawn

variable {k : Fin 1 → ℕ} (x : BordismFamilyOfDim (d + 1) 1 1 k 0) {b c : SimplexCategory}
  {J : IntervalGrid k 0}

/-- The times of an object drawn to its midpoint by the weight `μ`. -/
def drawnTimes (μ : C(TopologicalSimplex b.len, I)) (q : ℝ × TopologicalSimplex b.len) : ℝ :=
  q.1 + (μ q.2 : ℝ) * (x.midTime - q.1)

/-- The grid of the drawn object: from the intervals of `x` to those of `J`, by the weight `w`. -/
def drawnGrid (J : IntervalGrid k 0) (w : C(TopologicalSimplex b.len, I)) :
    IntervalGrid k b.len :=
  (IntervalGrid.reindex (b := ⦋0⦌) x.intervals (fun _ ↦ OrderHom.id)
      (SimplexCategory.const b ⦋0⦌ 0)).combine
    (IntervalGrid.reindex (b := ⦋0⦌) J (fun _ ↦ OrderHom.id) (SimplexCategory.const b ⦋0⦌ 0)) w

/-- Times drawn to the midpoint can be read on intervals inside that of the object. -/
theorem isRetiming_drawnTimes (hk : k 0 = 0) (hJ : J.Within x.intervals)
    (w μ : C(TopologicalSimplex b.len, I)) :
    IsRetiming x (drawnGrid x J w) (drawnTimes x μ) := by
  set v : TopologicalSimplex (⦋0⦌ : SimplexCategory).len := stdSimplex.vertex 0
  have hlast : Fin.last (k 0) = 0 := Fin.ext hk
  have hbox : ∀ t s,
      t ∈ Ioo ((drawnGrid x J w 0).lo 0 s) ((drawnGrid x J w 0).hi (Fin.last (k 0)) s) →
        drawnTimes x μ (t, s) ∈
          Ioo ((x.intervals 0).lo 0 v) ((x.intervals 0).hi (Fin.last (k 0)) v) := by
    intro t s ht
    have hs : TopologicalSimplex.map (SimplexCategory.const b ⦋0⦌ 0) s = v := eq_vertex_zero _
    replace ht : (1 - (w s : ℝ)) * (x.intervals 0).lo 0 v + w s * (J 0).lo 0 v < t ∧
        t < (1 - (w s : ℝ)) * (x.intervals 0).hi (Fin.last (k 0)) v +
          w s * (J 0).hi (Fin.last (k 0)) v := by
      rw [← hs]
      exact ht
    have hl := mul_le_mul_of_nonneg_left (hJ 0 0 v).1 (w s).2.1
    have hh := mul_le_mul_of_nonneg_left (hJ 0 (Fin.last (k 0)) v).2 (w s).2.1
    have hm : x.midTime ∈ Ioo ((x.intervals 0).lo 0 v) ((x.intervals 0).hi (Fin.last (k 0)) v) := by
      have h := x.midTime_mem
      rwa [eq_vertex_zero default] at h
    have ht' : t ∈ Ioo ((x.intervals 0).lo 0 v) ((x.intervals 0).hi (Fin.last (k 0)) v) :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h := (convex_Ioo _ _) ht' hm (sub_nonneg.2 (μ s).2.2) (μ s).2.1 (sub_add_cancel 1 _)
    simp only [smul_eq_mul] at h
    convert h using 1
    simp only [drawnTimes]
    ring
  refine ⟨IsSmoothAlongFibres.of_contDiff_param
      (g := fun q : ℝ × ℝ ↦ q.1 + q.2 * (x.midTime - q.1)) (by fun_prop)
      (φ := fun s ↦ (μ s : ℝ)) (continuous_subtype_val.comp μ.continuous) univ,
    hbox, fun t s ht _ ↦ ⟨0, ?_⟩, fun t s _ ht _ ↦ ⟨0, ?_⟩⟩
  all_goals
    have h := hbox t s ht
    rw [hlast] at h
    exact Ioo_subset_Icc_self h

/-- An object read at times drawn to its midpoint, over intervals inside its own. -/
def drawn (hk : k 0 = 0) (hJ : J.Within x.intervals) (w μ : C(TopologicalSimplex b.len, I)) :
    BordismFamilyOfDim (d + 1) 1 1 k b.len :=
  x.retime _ _ (isRetiming_drawnTimes x hk hJ w μ)

variable {x}

/-- The drawn object depends only on its grid and on the weight of its times. -/
theorem drawn_congr {J' : IntervalGrid k 0} {hk : k 0 = 0} {hJ : J.Within x.intervals}
    {hJ' : J'.Within x.intervals} {w w' μ μ' : C(TopologicalSimplex b.len, I)}
    (hw : drawnGrid x J w = drawnGrid x J' w') (hμ : μ = μ') :
    drawn x hk hJ w μ = drawn x hk hJ' w' μ' := by
  subst hμ
  exact BordismFamilyOfDim.retime_congr hw fun _ _ _ ↦ rfl

/-- Restricting a drawn object restricts the weights. -/
theorem drawn_reindex (hk : k 0 = 0) (hJ : J.Within x.intervals)
    (w μ : C(TopologicalSimplex c.len, I)) (θ : b ⟶ c) :
    (drawn x hk hJ w μ).reindex some (fun _ ↦ OrderHom.id) θ =
      drawn x hk hJ (w.comp (TopologicalSimplex.map θ)) (μ.comp (TopologicalSimplex.map θ)) := by
  refine BordismFamilyOfDim.retime_reindex _ _ _ _ (BordismFamilyOfDim.reindex_id x) ?_
    fun t s _ ↦ rfl
  rw [drawnGrid, drawnGrid, IntervalGrid.reindex_combine, IntervalGrid.reindex_reindex,
    IntervalGrid.reindex_reindex,
    SimplexCategory.eq_const_to_zero (θ ≫ SimplexCategory.const c ⦋0⦌ 0)]
  rfl

/-- An object drawn by the weights `0` is itself. -/
theorem drawn_of_zero (hk : k 0 = 0) (hJ : J.Within x.intervals)
    {w μ : C(TopologicalSimplex (⦋0⦌ : SimplexCategory).len, I)} (hw : ∀ s, w s = 0)
    (hμ : ∀ s, μ s = 0) : drawn x hk hJ w μ = x := by
  have hgrid : drawnGrid x J w = x.intervals := by
    rw [drawnGrid, IntervalGrid.combine_of_zero _ _ fun s ↦ by simp [hw],
      SimplexCategory.hom_zero_zero (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)]
    exact IntervalGrid.reindex_id (a := ⦋0⦌) x.intervals
  have h := isRetiming_drawnTimes x hk hJ w μ
  rw [hgrid] at h
  exact (BordismFamilyOfDim.retime_congr (h' := h) hgrid fun _ _ _ ↦ rfl).trans
    (BordismFamilyOfDim.retime_eq_self h fun t s ↦ by simp [drawnTimes, hμ])

end Drawn

/-! ### Closed manifolds at the midpoints -/

variable {x : ((segalSpaceOne d) _⦋0⦌) _⦋0⦌} {M : ClosedManifold d} {e : M.carrier → ℕ → ℝ}

/-- The closed manifold `M` is embedded by `e` onto the slice of the object `x` at the midpoint of
its interval. -/
def IsMidSlice (x : ((segalSpaceOne d) _⦋0⦌) _⦋0⦌) (M : ClosedManifold d)
    (e : M.carrier → ℕ → ℝ) : Prop :=
  (∃ N : ℕ, (∀ x j, N ≤ j → e x j = 0) ∧
      _root_.Manifold.IsSmoothEmbedding (𝓡 d) 𝓘(ℝ, Fin N → ℝ) ∞
        fun x (j : Fin N) ↦ e x j) ∧
    range e = {a | ((a, fun _ ↦ BordismFamilyOfDim.midTime (d := d) x), stdSimplex.vertex 0) ∈
      BordismFamilyOfDim.part (n := 1) (D := d + 1) x 0}

variable {b : SimplexCategory} {J : IntervalGrid (stepIndex ⦋0⦌) (⦋0⦌ : SimplexCategory).len}
  {w μ : C(TopologicalSimplex b.len, I)}

/-- Where the times are drawn to the midpoint the object is a product with the slice there. -/
theorem IsMidSlice.isProductOver_drawn (h : IsMidSlice x M e)
    (hJ : J.Within (BordismFamilyOfDim.intervals (D := d + 1) x)) (hμ : ∀ s, μ s = 1) :
    (drawn (d := d) x rfl hJ w μ).IsProductOver fun _ ↦ range e := fun β ↦ by
  obtain rfl : β = 0 := Subsingleton.elim _ _
  refine Set.ext fun p ↦ (BordismFamilyOfDim.mem_retime _).trans (and_congr_right fun _ ↦ ?_)
  rw [h.2]
  simp [BordismFamilyOfDim.retimePoint, drawnTimes, hμ]

variable (x J) in
/-- The end of the path from `x` towards its slice at the midpoint, over the intervals `J`. -/
def midEnd (hJ : J.Within (BordismFamilyOfDim.intervals (D := d + 1) x)) :
    ((segalSpaceOne d) _⦋0⦌) _⦋0⦌ :=
  drawn (b := ⦋0⦌) (d := d) x rfl hJ (.const _ 1) (.const _ 1)

/-- The path ends at a thickening. -/
theorem IsMidSlice.isThickening_midEnd (h : IsMidSlice x M e)
    (hJ : J.Within (BordismFamilyOfDim.intervals (D := d + 1) x)) :
    IsThickening (midEnd x J hJ) M e :=
  ⟨h.1, h.isProductOver_drawn hJ (fun _ ↦ rfl) 0⟩

/-- The weight of the intervals along the path. -/
def pathGridWeight : C(TopologicalSimplex (⦋1⦌ : SimplexCategory).len, I) :=
  earlyWeight.comp (simplexCoord (b := ⦋1⦌) (𝟙 ⦋1⦌) 1)

/-- The weight of the times along the path. -/
def pathTimeWeight : C(TopologicalSimplex (⦋1⦌ : SimplexCategory).len, I) :=
  lateWeight.comp (simplexCoord (b := ⦋1⦌) (𝟙 ⦋1⦌) 1)

/-- The coordinates at the two ends of the edge. -/
theorem simplexCoord_id_δ (i : Fin 2) (s : TopologicalSimplex (⦋0⦌ : SimplexCategory).len) :
    simplexCoord (b := ⦋1⦌) (𝟙 ⦋1⦌) 1 (TopologicalSimplex.map (SimplexCategory.δ i) s) =
      if i = 0 then 1 else 0 := by
  refine Subtype.ext ?_
  rw [← ContinuousMap.comp_apply, ← simplexCoord_comp, Category.comp_id]
  fin_cases i
  · simp [SimplexCategory.δ_zero_eq_const, simplexCoord_const]
  · simp [SimplexCategory.δ_one_eq_const, simplexCoord_const]

variable (x J) in
/-- The path from `x` to the thickening of its slice at the midpoint: first the intervals shrink to
those of `J` and then the times are drawn to the midpoint. -/
def midPath (hJ : J.Within (BordismFamilyOfDim.intervals (D := d + 1) x)) :
    SSet.Edge (X := (segalSpaceOne d) _⦋0⦌) x (midEnd x J hJ) :=
  SSet.Edge.mk (drawn (b := ⦋1⦌) (d := d) x rfl hJ (pathGridWeight) (pathTimeWeight))
    ((drawn_reindex (b := ⦋0⦌) rfl hJ _ _ (SimplexCategory.δ 1)).trans
      (drawn_of_zero rfl hJ (fun s ↦ by simp [pathGridWeight, simplexCoord_id_δ])
        fun s ↦ by simp [pathTimeWeight, simplexCoord_id_δ]))
    ((drawn_reindex (b := ⦋0⦌) rfl hJ _ _ (SimplexCategory.δ 0)).trans
      (congrArg₂ (drawn x rfl hJ)
        (ContinuousMap.ext fun s ↦ by simp [pathGridWeight, simplexCoord_id_δ])
        (ContinuousMap.ext fun s ↦ by simp [pathTimeWeight, simplexCoord_id_δ])))

/-- The paths from an object to the thickenings of its slice at the midpoint differ by the
canonical classes. -/
theorem cls_midPath_comp_thickeningHom (h : IsMidSlice x M e)
    (hJ : J.Within (BordismFamilyOfDim.intervals (D := d + 1) x)) :
    cls (midPath x J hJ) ≫ thickeningHom (h.isThickening_midEnd hJ)
        (h.isThickening_midEnd (IntervalGrid.within_refl _)) =
      cls (midPath x _
        (IntervalGrid.within_refl (BordismFamilyOfDim.intervals (D := d + 1) x))) := by
  let a : Fin 3 → C(TopologicalSimplex (⦋2⦌ : SimplexCategory).len, I) :=
    fun i ↦ simplexCoord (b := ⦋2⦌) (𝟙 ⦋2⦌) i
  let w := earlyWeight.comp (a 1)
  let μ := lateWeight.comp
    ((⟨unitInterval.symm, unitInterval.continuous_symm⟩ : C(I, I)).comp (a 0))
  let P := drawn (b := ⦋2⦌) (d := d) x rfl hJ w μ
  have hcoord : ∀ (j : Fin 3) (i : Fin 3) (s : TopologicalSimplex (⦋1⦌ : SimplexCategory).len),
      (a i (TopologicalSimplex.map (SimplexCategory.δ j) s) : ℝ) =
        j.insertNth (α := fun _ ↦ ℝ) 0 s.1 i :=
    fun j i s ↦ by
      simp [a, simplexCoord, TopologicalSimplex.map_δ_apply]
  have hsum : ∀ s : TopologicalSimplex (⦋1⦌ : SimplexCategory).len, s.1 0 + s.1 1 = 1 := fun s ↦
    (Fin.sum_univ_two _).symm.trans s.2.2
  have hμ₂ : ∀ j : Fin 3, j ≠ 0 → μ.comp (TopologicalSimplex.map (SimplexCategory.δ j)) =
      pathTimeWeight := fun j hj ↦ ContinuousMap.ext fun s ↦ by
    refine congrArg lateWeight (Subtype.ext ?_)
    show 1 - (a 0 _ : ℝ) = _
    rw [hcoord]
    have : j.insertNth (α := fun _ ↦ ℝ) 0 s.1 0 = s.1 0 := by
      fin_cases j <;> simp_all [Fin.insertNth, Fin.succAboveCases]
    rw [this, ← hsum s]
    simp [simplexCoord]
  have h₂ : P.reindex some (fun _ ↦ OrderHom.id) (SimplexCategory.δ (2 : Fin 3)) =
      (midPath x J hJ).edge := by
    refine (drawn_reindex rfl hJ _ _ _).trans (congrArg₂ (drawn x rfl hJ)
      (ContinuousMap.ext fun s ↦ congrArg earlyWeight (Subtype.ext ?_)) (hμ₂ 2 (by decide)))
    simp [hcoord, simplexCoord, Fin.insertNth, Fin.succAboveCases]
  have h₁ : P.reindex some (fun _ ↦ OrderHom.id) (SimplexCategory.δ (1 : Fin 3)) =
      (midPath x _
        (IntervalGrid.within_refl (BordismFamilyOfDim.intervals (D := d + 1) x))).edge := by
    refine (drawn_reindex rfl hJ _ _ _).trans
      (drawn_congr (hJ' := IntervalGrid.within_refl _) ?_ (hμ₂ 1 (by decide)))
    refine (IntervalGrid.combine_of_zero _ _ fun s ↦ ?_).trans (IntervalGrid.combine_self _ _).symm
    have ha : a 1 (TopologicalSimplex.map (SimplexCategory.δ (1 : Fin 3)) s) = 0 :=
      Subtype.ext (by simp [hcoord])
    simp [w, ha]
  have ht : ∀ i : Fin 3, P.reindex some (fun _ ↦ OrderHom.id) (SimplexCategory.const ⦋0⦌ ⦋2⦌ i) =
      drawn (b := ⦋0⦌) (d := d) x rfl hJ (.const _ (if i = 1 then 1 else 0))
        (.const _ (if i = 0 then 0 else 1)) := fun i ↦ by
    have hi : ∀ j s, a j (TopologicalSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ i) s) =
        if j = i then 1 else 0 := fun j s ↦ Subtype.ext (by
      simp [a, simplexCoord, map_const_eq_vertex, stdSimplex.vertex, Pi.single_apply]
      split_ifs <;> rfl)
    refine (drawn_reindex rfl hJ _ _ _).trans (congrArg₂ (drawn x rfl hJ)
      (ContinuousMap.ext fun s ↦ ?_) (ContinuousMap.ext fun s ↦ ?_))
    · show earlyWeight (a 1 _) = if i = 1 then 1 else 0
      rw [hi]
      by_cases h : i = 1 <;> simp [h, eq_comm (a := (1 : Fin 3))]
    · show lateWeight (unitInterval.symm (a 0 _)) = if i = 0 then 0 else 1
      rw [hi]
      by_cases h : i = 0 <;> simp [h, eq_comm (a := (0 : Fin 3))]
  let γ : SSet.Edge (X := (segalSpaceOne d) _⦋0⦌) (midEnd x J hJ)
      (midEnd x _ (IntervalGrid.within_refl (BordismFamilyOfDim.intervals (D := d + 1) x))) :=
    SSet.Edge.mk (P.reindex some (fun _ ↦ OrderHom.id) (SimplexCategory.δ (0 : Fin 3)))
      ((BordismFamilyOfDim.reindex_reindex _ _ _ _ _ _ _).trans ((congrArg _ (by decide)).trans
        (ht 1)))
      ((BordismFamilyOfDim.reindex_reindex _ _ _ _ _ _ _).trans ((congrArg _ (by decide)).trans
        ((ht 2).trans (drawn_congr (hJ' := IntervalGrid.within_refl _)
          ((IntervalGrid.combine_of_zero _ _ fun _ ↦ rfl).trans
            (IntervalGrid.combine_self _ _).symm) rfl))))
  have hγ : IsThickeningPath e e γ := by
    refine isThickeningPath_of_mem_productSubcomplex (h.isThickening_midEnd hJ) ?_
    show (P.reindex some (fun _ ↦ OrderHom.id) (SimplexCategory.δ (0 : Fin 3))).IsProductOver _
    refine (congrArg (BordismFamilyOfDim.IsProductOver _) (drawn_reindex rfl hJ w μ _)).mpr ?_
    exact h.isProductOver_drawn hJ fun s ↦ by
      have ha : a 0 (TopologicalSimplex.map (SimplexCategory.δ (0 : Fin 3)) s) = 0 :=
        Subtype.ext (by simp [hcoord])
      simp [μ, ha]
  rw [← hγ.cls_eq_thickeningHom (h.isThickening_midEnd hJ) (h.isThickening_midEnd _)]
  exact cls_comp (SSet.Edge.CompStruct.mk P h₂ rfl h₁)

variable (hP : (PBordOfDim (d + 1) 1).IsSymmetricMonoidalNFoldSegalSpace)

/-- The functor of closed manifolds takes a manifold embedded at the midpoint canonically to the
object. -/
def midIso (M : UnorientedBord d) (x : ((segalSpaceOne d) _⦋0⦌) _⦋0⦌)
    (e : M.manifold.carrier → ℕ → ℝ) (h : IsMidSlice x M.manifold e) :
    (bordismFunctor hP).obj M ≅ ⟨x⟩ :=
  bordismFunctorIso hP M _ e (h.isThickening_midEnd (IntervalGrid.within_refl _)) ≪≫
    ((ofPaths (hP.isSegalSpace_segalSpaces (SegalGamma.mk 1))).mapIso
      (asIso (cls (midPath x _ (IntervalGrid.within_refl _))))).symm

/-- Followed by the path to a thickening of the slice, the canonical isomorphism is that of the
thickening. -/
theorem midIso_hom_comp_pathHom (M : UnorientedBord d) {e : M.manifold.carrier → ℕ → ℝ}
    (h : IsMidSlice x M.manifold e) (hJ : J.Within (BordismFamilyOfDim.intervals (D := d + 1) x)) :
    (midIso hP M x e h).hom ≫ pathHom (midPath x J hJ) =
      (bordismFunctorIso hP M _ e (h.isThickening_midEnd hJ)).hom := by
  let F := ofPaths (hP.isSegalSpace_segalSpaces (SegalGamma.mk 1))
  let p := cls (midPath x _
    (IntervalGrid.within_refl (BordismFamilyOfDim.intervals (D := d + 1) x)))
  let hI := h.isThickening_midEnd
    (IntervalGrid.within_refl (BordismFamilyOfDim.intervals (D := d + 1) x))
  let q := cls (midPath x J hJ)
  have hc : q = CategoryStruct.comp p (thickeningHom hI (h.isThickening_midEnd hJ)) :=
    ((congrArg (fun z ↦ CategoryStruct.comp z (thickeningHom hI (h.isThickening_midEnd hJ)))
      (cls_midPath_comp_thickeningHom h hJ)).symm.trans ((Category.assoc _ _ _).trans
        ((congrArg (CategoryStruct.comp q) ((thickeningHom_comp (h.isThickening_midEnd hJ) hI
          (h.isThickening_midEnd hJ)).trans (thickeningHom_refl _))).trans
            (Category.comp_id q)))).symm
  refine ((congrArg (CategoryStruct.comp _) ((congrArg F.map hc).trans (F.map_comp _ _))).trans
    ((Category.assoc _ _ _).trans (congrArg (CategoryStruct.comp _)
      ((F.mapIso (asIso p)).inv_hom_id_assoc _)))).trans ?_
  exact congrArg Iso.hom (bordismFunctorIso_trans hP M hI (h.isThickening_midEnd hJ))

/-- The same for each path with the same edge. -/
theorem midIso_hom_comp_pathHom_of_edge (M : UnorientedBord d) {e : M.manifold.carrier → ℕ → ℝ}
    (h : IsMidSlice x M.manifold e) (hJ : J.Within (BordismFamilyOfDim.intervals (D := d + 1) x))
    {y : ((segalSpaceOne d) _⦋0⦌) _⦋0⦌} (γ : SSet.Edge x y)
    (hγ : γ.edge = (midPath x J hJ).edge) (hy : IsThickening y M.manifold e) :
    (midIso hP M x e h).hom ≫ pathHom γ = (bordismFunctorIso hP M y e hy).hom := by
  obtain rfl : y = midEnd x J hJ := γ.tgt_eq.symm.trans (hγ ▸ (midPath x J hJ).tgt_eq)
  rw [SSet.Edge.ext hγ]
  exact midIso_hom_comp_pathHom hP M h hJ

end Canon.Bordism
