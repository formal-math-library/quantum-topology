/-
The dual graph of the square torus.
-/
import Canon.BordismPresentation.StringNet.Witnesses.TorusCells

/-!
# The dual graph of the square torus

One vertex at the centre of the square and two closed edges, one across each side. A folded disc
at the centre shows the four half-edges as legs that point downwards.
-/

universe v u

namespace BordismPresentation.StringNet.Torus

open CategoryTheory MonoidalCategory Set Filter Topology
open scoped Manifold

/-- The centre of the square. -/
noncomputable def centre : ℂ := ⟨1 / 2, 1 / 2⟩

/-- The lift of the edge across a side: south from the centre, and east. -/
noncomputable def dualPath (e : Fin 2) (t : ℝ) : ℂ :=
  centre + t • ![-Complex.I, 1] e

/-- A lift of the star disc: a fold along the middle vertical followed by a linear map that takes
the two bent lines to the cross. -/
noncomputable def fold (z : ℂ) : ℂ :=
  let x := z.re - 1 / 2
  let y := z.im - 1 / 2 + 10 / 3 * |x|
  centre + ⟨-x / 6 - y / 10, x / 6 - y / 10⟩

/-- One half of the fold. -/
noncomputable def foldLinear (s : ℝ) : ℂ →ₗ[ℝ] ℂ where
  toFun z := ⟨-z.re / 6 - (z.im + s * z.re) / 10, z.re / 6 - (z.im + s * z.re) / 10⟩
  map_add' z w := by apply Complex.ext <;> simp <;> ring
  map_smul' c z := by apply Complex.ext <;> simp <;> ring

/-- The affine map of one half of the fold. -/
noncomputable def foldAffine (s : ℝ) : ℂ →ᵃ[ℝ] ℂ :=
  (foldLinear s).toAffineMap + AffineMap.const ℝ ℂ (centre - foldLinear s centre)

/-- Both halves keep the orientation. -/
theorem det_foldAffine (s : ℝ) : 0 < LinearMap.det (foldAffine s).linear := by
  have h : (foldAffine s).linear = foldLinear s := by simp [foldAffine]
  rw [h, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, foldLinear]
  ring_nf
  norm_num

/-- The fold is one of its halves at every point. -/
theorem fold_selection (z : ℂ) :
    fold z = foldAffine (10 / 3) z ∨ fold z = foldAffine (-(10 / 3)) z := by
  rcases le_total 0 (z.re - 1 / 2) with h | h
  · left
    apply Complex.ext <;>
      simp [fold, foldAffine, foldLinear, centre, abs_of_nonneg (by linarith : 0 ≤ z.re - 2⁻¹)] <;>
      ring
  · right
    apply Complex.ext <;>
      simp [fold, foldAffine, foldLinear, centre, abs_of_nonpos (by linarith : z.re - 2⁻¹ ≤ 0)] <;>
      ring

/-- The fold is continuous. -/
theorem continuous_fold : Continuous fold := by
  have : fold = fun z : ℂ => centre +
      (((-(z.re - 1 / 2) / 6 - (z.im - 1 / 2 + 10 / 3 * |z.re - 1 / 2|) / 10 : ℝ) : ℂ) +
        ((z.re - 1 / 2) / 6 - (z.im - 1 / 2 + 10 / 3 * |z.re - 1 / 2|) / 10 : ℝ) * Complex.I) := by
    funext z
    apply Complex.ext <;> simp [fold]
  rw [this]
  fun_prop

/-- The fold takes the square into the open square. -/
theorem fold_mem {z : ℂ} (hz : z ∈ unitSquare) : fold z ∈ openUnitSquare := by
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := hz
  rcases abs_cases (z.re - 1 / 2) with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
  · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [fold, centre, Complex.add_re, Complex.add_im, h] <;>
      linarith

/-- The fold is injective. -/
theorem injective_fold : Function.Injective fold := by
  intro z w h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [fold, centre, Complex.add_re, Complex.add_im] at hr hi
  have hx : z.re = w.re := by linarith
  rw [hx] at hr
  exact Complex.ext hx (by linarith)

/-- The fold followed by the quotient map is a disc that misses the vertex. -/
theorem isEmbeddedDisc_fold :
    IsEmbeddedDisc orientation (range decomposition.point)ᶜ (proj ∘ fold) where
  isPLMap := isPLMap_proj (continuous_fold.comp continuous_subtype_val) fun p => by
    classical
    exact ⟨univ, univ_mem, {foldAffine (10 / 3), foldAffine (-(10 / 3))}, fun y _ =>
      (fold_selection y.1).elim (fun h => ⟨_, by simp, h⟩) fun h => ⟨_, by simp, h⟩⟩
  injOn z hz w hw h := injective_fold (injOn_proj (fold_mem hz) (fold_mem hw) h)
  mapsTo z hz := by
    rintro ⟨v, hv⟩
    exact proj_ne (fold_mem hz) (Or.inl Complex.zero_re) (Eq.symm hv)
  positive z _ := by
    classical
    exact isPositiveAt_proj (a := foldAffine (10 / 3)) (det_foldAffine _)
      continuous_fold.continuousAt {foldAffine (-(10 / 3))}
      (fun b hb => (Finset.mem_singleton.1 hb) ▸ det_foldAffine _)
      (Eventually.of_forall fun y => (fold_selection y).elim (fun h => ⟨_, Or.inl rfl, h⟩)
        fun h => ⟨_, Or.inr (Finset.mem_singleton_self _), h⟩)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The outgoing colours at the centre, counterclockwise from the south. -/
abbrev dualEnds (X : Fin 2 → C) : List (C × Bool) :=
  [(X 0, true), (X 1, true), (X 0, false), (X 1, false)]

/-- The data of the dual graph. -/
noncomputable def dualData (X : Fin 2 → C) (c : 𝟙_ C ⟶ lineObj (dualEnds X)) : GraphData C T where
  numVertices := 1
  numEdges := 2
  vertex _ := proj centre
  edge e t := proj (dualPath e t)
  source _ := 0
  target _ := 0
  colour := X
  halfEdges _ := [(0, true), (1, true), (0, false), (1, false)]
  vertexColour _ := c

/-- The points at which the half-edges leave the folded disc. -/
noncomputable def dualLegs : List ℂ :=
  [⟨1 / 5, 0⟩, ⟨2 / 5, 0⟩, ⟨3 / 5, 0⟩, ⟨4 / 5, 0⟩]

/-- In the folded disc the dual graph is a star. -/
theorem isStar_dualData (X : Fin 2 → C) (c : 𝟙_ C ⟶ lineObj (dualEnds X)) :
    (dualData X c).IsStar (proj ∘ fold) unitSquare (0 : Fin 1) ⟨1 / 2, 1 / 2⟩ dualLegs := by
  refine ⟨?_, ?_, rfl, ?_, ?_, fun w _ => Subsingleton.elim (α := Fin 1) _ _, ?_⟩
  · rw [unitSquare, Complex.interior_reProdIm, interior_Icc]
    exact ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  · intro z hz
    rw [unitSquare, Complex.frontier_reProdIm, closure_Icc, frontier_Icc zero_le_one]
    left
    simp only [dualLegs, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;>
      exact ⟨⟨by norm_num, by norm_num⟩, by simp⟩
  · exact congrArg proj (by apply Complex.ext <;> norm_num [fold, centre])
  · intro i a z hi hz
    have key : ∀ (k : ℝ) (hk : k ∈ Ioc (0 : ℝ) 1) (e : Fin 2) (b : Bool) (q : ℂ),
        (∀ t ∈ Icc (0 : ℝ) 1, proj (dualPath e (cond b (k * t) (1 - k * t))) =
          proj (fold ((1 - t : ℝ) * (⟨1 / 2, 1 / 2⟩ : ℂ) + (t : ℝ) * q))) →
        ∃ ψ : ℝ → ℝ, ψ 0 = 0 ∧ StrictMonoOn ψ (Icc 0 1) ∧ ContinuousOn ψ (Icc 0 1) ∧
          MapsTo ψ (Icc 0 1) (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
            (dualData X c).germ (e, b) (ψ t) =
              (proj ∘ fold) ((1 - t : ℝ) * (⟨1 / 2, 1 / 2⟩ : ℂ) + (t : ℝ) * q) := by
      rintro k ⟨k0, k1⟩ e b q hq
      refine ⟨fun t => k * t, by simp, fun x _ y _ h => mul_lt_mul_of_pos_left h k0, by fun_prop,
        fun t ht => ⟨mul_nonneg k0.le ht.1, mul_le_one₀ k1 ht.1 ht.2⟩, hq⟩
    match i with
    | 0 =>
      obtain rfl : ((0 : Fin 2), true) = a := Option.some.inj hi
      obtain rfl : (⟨1 / 5, 0⟩ : ℂ) = z := Option.some.inj hz
      refine key (1 / 10) ⟨by norm_num, by norm_num⟩ _ _ _ fun t ht => congrArg proj ?_
      have hx : |((1 - t) * (1 / 2) + t * (1 / 5) - 1 / 2 : ℝ)| = 3 / 10 * t := by
        rw [abs_of_nonpos (by linarith [ht.1])]; ring
      apply Complex.ext <;> simp [fold, dualPath, centre] at hx ⊢ <;> rw [hx] <;> ring
    | 1 =>
      obtain rfl : ((1 : Fin 2), true) = a := Option.some.inj hi
      obtain rfl : (⟨2 / 5, 0⟩ : ℂ) = z := Option.some.inj hz
      refine key (1 / 30) ⟨by norm_num, by norm_num⟩ _ _ _ fun t ht => congrArg proj ?_
      have hx : |((1 - t) * (1 / 2) + t * (2 / 5) - 1 / 2 : ℝ)| = 1 / 10 * t := by
        rw [abs_of_nonpos (by linarith [ht.1])]; ring
      apply Complex.ext <;> simp [fold, dualPath, centre] at hx ⊢ <;> rw [hx] <;> ring
    | 2 =>
      obtain rfl : ((0 : Fin 2), false) = a := Option.some.inj hi
      obtain rfl : (⟨3 / 5, 0⟩ : ℂ) = z := Option.some.inj hz
      refine key (1 / 30) ⟨by norm_num, by norm_num⟩ _ _ _ fun t ht => ?_
      have hx : |((1 - t) * (1 / 2) + t * (3 / 5) - 1 / 2 : ℝ)| = 1 / 10 * t := by
        rw [abs_of_nonneg (by linarith [ht.1])]; ring
      refine proj_eq_iff.2 ⟨⟨0, ?_⟩, -1, ?_⟩ <;>
        simp [fold, dualPath, centre] at hx ⊢ <;> rw [hx] <;> ring
    | 3 =>
      obtain rfl : ((1 : Fin 2), false) = a := Option.some.inj hi
      obtain rfl : (⟨4 / 5, 0⟩ : ℂ) = z := Option.some.inj hz
      refine key (1 / 10) ⟨by norm_num, by norm_num⟩ _ _ _ fun t ht => ?_
      have hx : |((1 - t) * (1 / 2) + t * (4 / 5) - 1 / 2 : ℝ)| = 3 / 10 * t := by
        rw [abs_of_nonneg (by linarith [ht.1])]; ring
      refine proj_eq_iff.2 ⟨⟨1, ?_⟩, 0, ?_⟩ <;>
        simp [fold, dualPath, centre] at hx ⊢ <;> rw [hx] <;> ring
    | n + 4 => simp [dualLegs] at hz
  · intro e t _ ht
    obtain ⟨z, hz, hzt⟩ := ht
    have hz' := hz
    obtain ⟨⟨a0, a1⟩, b0, b1⟩ := hz
    obtain ⟨⟨f0, f1⟩, g0, g1⟩ := fold_mem hz'
    obtain ⟨⟨m, hm⟩, n, hn⟩ :=
      (proj_eq_iff (z := fold z) (w := dualPath e t)).1 hzt
    suffices hs : ∃ q ∈ dualLegs, z ∈ segment ℝ (⟨1 / 2, 1 / 2⟩ : ℂ) q by
      obtain ⟨q, hq, hseg⟩ := hs
      exact ⟨q, hq, z, hseg, hzt⟩
    have hon : (fold z).re = 1 / 2 ∨ (fold z).im = 1 / 2 := by
      change proj (fold z) = proj (dualPath e t) at hzt
      rcases Fin.exists_fin_two.1 (⟨(e : Fin 2), rfl⟩ : ∃ i : Fin 2, i = e) with rfl | rfl
      · left
        simp [dualPath, centre] at hm
        linarith [int_eq_zero (r := (fold z).re - 1 / 2) (m := m) (by linarith) (by linarith)
          (by linarith)]
      · right
        simp [dualPath, centre] at hn
        linarith [int_eq_zero (r := (fold z).im - 1 / 2) (m := n) (by linarith) (by linarith)
          (by linarith)]
    simp only [fold, centre, Complex.add_re, Complex.add_im] at hon
    have mk : ∀ q : ℂ, q ∈ dualLegs → z.re - 1 / 2 = (1 - 2 * z.im) * (q.re - 1 / 2) →
        q.im = 0 → z.im ≤ 1 / 2 → ∃ q ∈ dualLegs, z ∈ segment ℝ (⟨1 / 2, 1 / 2⟩ : ℂ) q := by
      intro q hq hx hq0 hy
      refine ⟨q, hq, 2 * z.im, 1 - 2 * z.im, by linarith, by linarith, by ring, ?_⟩
      apply Complex.ext <;> simp [hq0] <;> linarith
    rcases abs_cases (z.re - 1 / 2) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] at hon <;>
      rcases hon with hon | hon
    · exact mk ⟨3 / 5, 0⟩ (by simp [dualLegs]) (by simp; linarith) rfl (by linarith)
    · exact mk ⟨4 / 5, 0⟩ (by simp [dualLegs]) (by simp; linarith) rfl (by linarith)
    · exact mk ⟨1 / 5, 0⟩ (by simp [dualLegs]) (by simp; linarith) rfl (by linarith)
    · exact mk ⟨2 / 5, 0⟩ (by simp [dualLegs]) (by simp; linarith) rfl (by linarith)

/-- An edge across a side meets the two axes in its middle only. -/
theorem dualPath_axis (e : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {w : ℂ}
    (hw : w.re = 0 ∨ w.im = 0) (h : proj (dualPath e t) = proj w) : t = 1 / 2 := by
  obtain ⟨⟨m, hm⟩, n, hn⟩ := proj_eq_iff.1 h
  obtain ⟨t0, t1⟩ := ht
  rcases Fin.exists_fin_two.1 (⟨e, rfl⟩ : ∃ i : Fin 2, i = e) with rfl | rfl <;>
    simp [dualPath, centre] at hm hn <;> rcases hw with hw | hw
  · exact absurd (by linarith) (ne_int (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num) m)
  · linarith [int_eq_zero (r := 1 / 2 - t) (m := n) (by linarith) (by linarith) (by linarith)]
  · linarith [int_eq_zero (r := t - 1 / 2) (m := m - 1) (by linarith) (by linarith)
      (by push_cast; linarith)]
  · exact absurd (by linarith) (ne_int (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num) n)

/-- The edges across the sides are piecewise linear. -/
theorem isPLPath_dualPath (e : Fin 2) : IsPLPath fun t => proj (dualPath e t) := by
  refine isPLMap_proj (g := dualPath e) (by unfold dualPath; fun_prop) fun p => ?_
  exact PL.isAffineSelectionAt_of_eventually_eq_affine
    (((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (![-Complex.I, 1] e)).toAffineMap +
      AffineMap.const ℝ ℝ centre)
    (Eventually.of_forall fun t => by simp [dualPath, add_comm])

/-- The dual graph as a coloured graph on the torus without the vertex. -/
noncomputable def dualGraph (X : Fin 2 → C) (c : 𝟙_ C ⟶ lineObj (dualEnds X)) :
    ColouredGraph C orientation (range decomposition.point)ᶜ where
  toGraphData := dualData X c
  vertex_injective _ _ _ := Subsingleton.elim (α := Fin 1) _ _
  vertex_mem _ := by
    rintro ⟨v, hv⟩
    exact proj_ne (z := centre) ⟨⟨by norm_num [centre], by norm_num [centre]⟩,
      by norm_num [centre], by norm_num [centre]⟩ (Or.inl Complex.zero_re) (Eq.symm hv)
  isPLPath := isPLPath_dualPath
  edge_zero e := congrArg proj (by simp [dualPath])
  edge_one e := by
    refine proj_eq_iff.2 ?_
    rcases Fin.exists_fin_two.1 (⟨(e : Fin 2), rfl⟩ : ∃ i : Fin 2, i = e) with rfl | rfl
    · exact ⟨⟨0, by simp [dualPath, centre]⟩, -1, by simp [dualPath, centre]⟩
    · exact ⟨⟨1, by simp [dualPath, centre]⟩, 0, by simp [dualPath, centre]⟩
  edge_injOn e a ha b hb h := by
    obtain ⟨⟨m, hm⟩, n, hn⟩ := proj_eq_iff.1 h
    obtain ⟨a0, a1⟩ := ha
    obtain ⟨b0, b1⟩ := hb
    rcases Fin.exists_fin_two.1 (⟨(e : Fin 2), rfl⟩ : ∃ i : Fin 2, i = e) with rfl | rfl <;>
      simp [dualPath, centre] at hm hn <;>
      first
      | linarith [int_eq_zero (r := a - b) (m := m) (by linarith) (by linarith) (by linarith)]
      | linarith [int_eq_zero (r := b - a) (m := n) (by linarith) (by linarith) (by linarith)]
  edge_mem e t ht := by
    refine ⟨?_, ?_⟩
    · rintro ⟨v, hv⟩
      have h2 := dualPath_axis e (Ioo_subset_Icc_self ht) (Or.inl Complex.zero_re) (Eq.symm hv)
      obtain ⟨⟨m, hm⟩, n, hn⟩ := (proj_eq_iff (z := dualPath e t) (w := 0)).1 (Eq.symm hv)
      rcases Fin.exists_fin_two.1 (⟨(e : Fin 2), rfl⟩ : ∃ i : Fin 2, i = e) with rfl | rfl <;>
        simp [dualPath, centre, h2] at hm hn <;>
        first
        | exact ne_int (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num) m (by linarith)
        | exact ne_int (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num) n (by linarith)
    · rintro ⟨v, hv⟩
      obtain ⟨⟨m, hm⟩, n, hn⟩ := (proj_eq_iff (z := centre) (w := dualPath e t)).1 hv
      rcases Fin.exists_fin_two.1 (⟨(e : Fin 2), rfl⟩ : ∃ i : Fin 2, i = e) with rfl | rfl <;>
        simp [dualPath, centre] at hm hn <;>
        first
        | exact ne_int ht.1 ht.2 n (by linarith)
        | exact ne_int ht.1 ht.2 (-m) (by push_cast; linarith)
  edge_disjoint e e' hne t ht t' ht' h := by
    obtain ⟨⟨m, hm⟩, n, hn⟩ := (proj_eq_iff (z := dualPath e t) (w := dualPath e' t')).1 h
    rcases Fin.exists_fin_two.1 (⟨(e : Fin 2), rfl⟩ : ∃ i : Fin 2, i = e) with rfl | rfl <;>
      rcases Fin.exists_fin_two.1 (⟨(e' : Fin 2), rfl⟩ : ∃ i : Fin 2, i = e') with rfl | rfl
    · exact hne rfl
    · simp [dualPath, centre] at hm hn
      exact ne_int ht.1 ht.2 (-n) (by push_cast; linarith)
    · simp [dualPath, centre] at hm hn
      exact ne_int ht.1 ht.2 m (by linarith)
    · exact hne rfl
  nodup_halfEdges _ := by simp [dualData]
  mem_halfEdges v a := by
    obtain ⟨e, b⟩ := a
    rcases Fin.exists_fin_two.1 (⟨(e : Fin 2), rfl⟩ : ∃ i : Fin 2, i = e) with rfl | rfl <;>
      cases b <;>
      exact ⟨fun _ => Subsingleton.elim (α := Fin 1) _ _, fun _ => by
        change _ ∈ [((0 : Fin 2), true), (1, true), (0, false), (1, false)]
        repeat (first | exact List.Mem.head _ | apply List.Mem.tail)⟩
  star v := by
    have hv : v = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    subst hv
    refine ⟨proj ∘ fold, isEmbeddedDisc_fold, ?_⟩
    have hl : (List.range ((dualData X c).halfEdges (0 : Fin 1)).length).map (fun i =>
        (⟨(i + 1 : ℝ) / (((dualData X c).halfEdges (0 : Fin 1)).length + 1), 0⟩ : ℂ)) =
        dualLegs := by
      simp only [dualData, List.length_cons, List.length_nil, dualLegs]
      norm_num [List.range_succ]
    rw [hl]
    exact isStar_dualData X c

/-- The edges of the dual graph. -/
theorem dualGraph_edge (X : Fin 2 → C) (c : 𝟙_ C ⟶ lineObj (dualEnds X)) (e : Fin 2) :
    (dualGraph X c).edge (Equiv.refl (Fin 2) e) = fun t => proj (dualPath e t) := rfl

/-- An affine map of positive determinant with values in a square away from the vertex gives a
disc of the torus without the vertex. -/
theorem isEmbeddedDisc_proj_affine (a : ℂ →ᵃ[ℝ] ℂ) (ha : 0 < LinearMap.det a.linear)
    (hinj : InjOn (proj ∘ a) unitSquare) (hmem : ∀ z ∈ unitSquare, proj (a z) ≠ proj 0) :
    IsEmbeddedDisc orientation (range decomposition.point)ᶜ (proj ∘ a) where
  isPLMap := isPLMap_proj
    ((AffineMap.continuous_of_finiteDimensional a).comp continuous_subtype_val) fun p =>
      PL.isAffineSelectionAt_of_eventually_eq_affine a (Eventually.of_forall fun _ => rfl)
  injOn := hinj
  mapsTo z hz := by
    rintro ⟨v, hv⟩
    exact hmem z hz (Eq.symm hv)
  positive z _ := isPositiveAt_proj ha (AffineMap.continuous_of_finiteDimensional a).continuousAt
    ∅ (by simp) (Eventually.of_forall fun _ => ⟨_, Or.inl rfl, rfl⟩)

/-- The linear parts of the discs around the middles of the two positive darts. -/
noncomputable def crossingLinear : Fin 2 → (ℂ →ₗ[ℝ] ℂ) :=
  ![(1 / 2 : ℝ) • LinearMap.id,
    (1 / 2 : ℝ) • ((LinearMap.mul ℝ ℂ) Complex.I)]

/-- A disc around the middle of a positive dart, which it crosses from left to right. -/
noncomputable def crossing (e : Fin 2) : ℂ →ᵃ[ℝ] ℂ :=
  (crossingLinear e).toAffineMap +
    AffineMap.const ℝ ℂ (![(⟨1 / 2, 0⟩ : ℂ), ⟨0, 1 / 2⟩] e - crossingLinear e centre)

/-- The crossing discs keep the orientation. -/
theorem det_crossing (e : Fin 2) : 0 < LinearMap.det (crossing e).linear := by
  have hl : (crossing e).linear = crossingLinear e := by simp [crossing]
  rw [hl, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  fin_cases e <;> simp [LinearMap.toMatrix_apply, crossingLinear]

/-- The coordinates of the first crossing disc. -/
theorem crossing_zero (z : ℂ) : crossing 0 z = ⟨1 / 4 + z.re / 2, z.im / 2 - 1 / 4⟩ := by
  apply Complex.ext <;> simp [crossing, crossingLinear, centre] <;> ring

/-- The coordinates of the second crossing disc. -/
theorem crossing_one (z : ℂ) : crossing 1 z = ⟨1 / 4 - z.im / 2, 1 / 4 + z.re / 2⟩ := by
  apply Complex.ext <;> simp [crossing, crossingLinear, centre] <;> ring

/-- The crossing discs are discs of the torus without the vertex. -/
theorem isEmbeddedDisc_crossing (e : Fin 2) :
    IsEmbeddedDisc orientation (range decomposition.point)ᶜ (proj ∘ crossing e) := by
  refine isEmbeddedDisc_proj_affine _ (det_crossing e) ?_ ?_
  · rintro z ⟨⟨z0, z1⟩, z2, z3⟩ w ⟨⟨w0, w1⟩, w2, w3⟩ hzw
    obtain ⟨⟨m, hm⟩, n, hn⟩ := proj_eq_iff.1 hzw
    rcases Fin.exists_fin_two.1 (⟨e, rfl⟩ : ∃ i : Fin 2, i = e) with rfl | rfl <;>
      simp only [crossing_zero, crossing_one] at hm hn <;> refine Complex.ext ?_ ?_
    · linarith [int_eq_zero (r := (z.re - w.re) / 2) (m := m) (by linarith) (by linarith)
        (by linarith)]
    · linarith [int_eq_zero (r := (z.im - w.im) / 2) (m := n) (by linarith) (by linarith)
        (by linarith)]
    · linarith [int_eq_zero (r := (z.re - w.re) / 2) (m := n) (by linarith) (by linarith)
        (by linarith)]
    · linarith [int_eq_zero (r := (w.im - z.im) / 2) (m := m) (by linarith) (by linarith)
        (by linarith)]
  · rintro z ⟨⟨z0, z1⟩, z2, z3⟩ hzw
    obtain ⟨⟨m, hm⟩, n, hn⟩ := proj_eq_iff.1 hzw
    rcases Fin.exists_fin_two.1 (⟨e, rfl⟩ : ∃ i : Fin 2, i = e) with rfl | rfl <;>
      simp only [crossing_zero, crossing_one, Complex.zero_re, Complex.zero_im, sub_zero] at hm hn
    · exact ne_int (r := 1 / 4 + z.re / 2) (by linarith) (by linarith) m hm
    · exact ne_int (r := 1 / 4 + z.re / 2) (by linarith) (by linarith) n hn

/-- The arcs of the decomposition. -/
theorem decomposition_arc : decomposition.arc = arc := rfl

/-- The crossing discs follow the darts along their middle. -/
theorem arc_crossing (e : Fin 2) (u : ℝ) :
    arc (Fin.castLE (by norm_num) e) (1 / 4 + u / 2) = proj (crossing e ⟨u, 1 / 2⟩) := by
  unfold arc
  refine congrArg proj ?_
  rcases Fin.exists_fin_two.1 (⟨e, rfl⟩ : ∃ i : Fin 2, i = e) with rfl | rfl <;>
    apply Complex.ext <;> simp [crossing_zero, crossing_one, dir] <;> ring

/-- The crossing discs follow the edges of the dual graph across the darts. -/
theorem dualPath_crossing (e : Fin 2) (u : ℝ) :
    proj (dualPath e (1 / 4 + u / 2)) = proj (crossing e ⟨1 / 2, 1 - u⟩) := by
  refine proj_eq_iff.2 ?_
  rcases Fin.exists_fin_two.1 (⟨e, rfl⟩ : ∃ i : Fin 2, i = e) with rfl | rfl
  · exact ⟨⟨0, by simp [crossing_zero, dualPath, centre]; ring⟩, 0,
      by simp [crossing_zero, dualPath, centre]; ring⟩
  · exact ⟨⟨1, by simp [crossing_one, dualPath, centre]; ring⟩, 0,
      by simp [crossing_one, dualPath, centre]; ring⟩

/-- The graph above is the dual graph of the decomposition. -/
theorem isDualGraph_dualGraph (X : Fin 2 → C)
    (ψ : ∀ f, 𝟙_ C ⟶ _root_.StringNet.boundaryWord map mapOrientation base.1 X f)
    (h : lineObj (dualEnds X) = _root_.StringNet.boundaryWord map mapOrientation base.1 X 0) :
    IsDualGraph decomposition mapOrientation X ψ (dualGraph X (ψ 0 ≫ eqToHom h.symm)) := by
  refine ⟨Equiv.refl (Fin 1), Equiv.refl (Fin 2), fun _ => ⟨centre, ⟨⟨by norm_num [centre],
    by norm_num [centre]⟩, by norm_num [centre], by norm_num [centre]⟩, rfl⟩, fun _ => rfl,
    fun d hd => ?_, fun f => ?_⟩
  · obtain ⟨e, rfl, he⟩ : ∃ e : Fin 2, Fin.castLE (by norm_num) e = d ∧ map.edge d = e := by
      fin_cases d
      · exact ⟨0, rfl, rfl⟩
      · exact ⟨1, rfl, rfl⟩
      · simp [mapOrientation] at hd
      · simp [mapOrientation] at hd
    refine ⟨proj ∘ crossing e, fun u => 1 / 4 + u / 2, fun u => 1 / 4 + u / 2,
      isEmbeddedDisc_crossing e, fun x _ y _ h => by simp only; linarith,
      by fun_prop, fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩,
      fun x _ y _ h => by simp only; linarith, by fun_prop,
      fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩, fun u hu => ⟨?_, ?_⟩, ?_⟩
    · rw [decomposition_arc]
      exact arc_crossing e u
    · rw [he]
      refine (congrFun (dualGraph_edge X _ e) _).trans ?_
      exact dualPath_crossing e u
    · intro t ht
      rw [he]
      refine Iff.trans (Iff.of_eq (congrArg (· ∈ decomposition.skeleton)
        (congrFun (dualGraph_edge X _ e) t))) ?_
      constructor
      · rintro (⟨v, hv⟩ | hv)
        · have := dualPath_axis e ht (Or.inl Complex.zero_re) (Eq.symm hv)
          linarith
        · obtain ⟨d, s, -, hs⟩ := mem_iUnion.1 hv
          have := dualPath_axis e ht (smul_dir_axis d s) (Eq.symm hs)
          linarith
      · intro hte
        refine Or.inr (mem_iUnion.2 ⟨Fin.castLE (by norm_num) e, 1 / 2, ⟨by norm_num, by norm_num⟩,
          proj_eq_iff.2 ?_⟩)
        fin_cases e
        · exact ⟨⟨0, by simp [dir, dualPath, centre]⟩, 0, by simp [hte, dir, dualPath, centre]; ring⟩
        · exact ⟨⟨-1, by simp [hte, dir, dualPath, centre]; ring⟩, 0,
            by simp [hte, dir, dualPath, centre]⟩
  · obtain rfl : f = 0 := Subsingleton.elim _ _
    refine ⟨?_, h, ?_⟩
    · rw [walk_base]
      rfl
    · change (ψ 0 ≫ eqToHom h.symm) ≫ eqToHom h = ψ 0
      simp

/-- The boundary word of the square is the product of the four outgoing colours. -/
theorem lineObj_dualEnds (X : Fin 2 → C) :
    lineObj (dualEnds X) = _root_.StringNet.boundaryWord map mapOrientation base.1 X 0 := by
  unfold _root_.StringNet.boundaryWord
  rw [walk_base]
  rfl

end BordismPresentation.StringNet.Torus
