import Canon.FiniteTypeFoundations.SymplecticJacobi.Phi
import Canon.FiniteTypeFoundations.SymplecticJacobi.Product
import Canon.Lemmas.FiniteTypeFoundations.SymplecticJacobi.Probe
import Canon.Lemmas.RingTheory.GradedCompletion

/-!
# Tests for the map from boundary colours to symplectic Jacobi diagrams

The sign of the Euler characteristic on small graphs; a tripod goes to minus itself; struts go to
zero; a gluing counts one half; gluing a leg `i⁺` of one diagram to a leg `i⁻` of another matches
the product and the bracket of the images; on series only the degrees up to twice the internal
degree and only the part without struts count, so nothing of a series without strut component is
cut off; the map is linear.
-/

noncomputable section

namespace FiniteTypeFoundations.SymplecticJacobi.PhiSanity

open Jacobi Space

variable {H : Type} [AddCommGroup H] [Module ℚ H] (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ) {g : ℕ}

/-- The sign of the tree with one vertex is `-1`. -/
theorem eulerSign_tripod :
    eulerSign (Jacobi.Space.of ℚ 1 tripod) = - Jacobi.Space.of ℚ 1 tripod := by
  rw [eulerSign_of, Fintype.card_fin]; norm_num

/-- The sign of the theta graph, of Euler characteristic `-1`, is `-1`. -/
theorem eulerSign_theta :
    eulerSign (Jacobi.Space.of ℚ 2 theta) = - Jacobi.Space.of ℚ 2 theta := by
  rw [eulerSign_of, Fintype.card_fin]; norm_num

/-- The sign of two trees is `1`. -/
theorem eulerSign_two_tripods :
    eulerSign ((tripod.sum tripod).cls ℚ) = (tripod.sum tripod).cls ℚ := by
  rw [Diagram.cls, eulerSign_of]
  simp [show (-1 : ℚ) ^ 14 = 1 by norm_num]

/-- The Euler characteristic is the number of vertices, legs included, less that of edges; `S`
contains one half of each edge. -/
theorem eulerSign_of_edges {L : Type} [Fintype L] [DecidableEq L] {n : ℕ} (D : Diagram (Fin n) L)
    (S : Finset (HalfEdge (Fin n) L)) (hS : ∀ x, D.pair x ∈ S ↔ x ∉ S) :
    eulerSign (Jacobi.Space.of ℚ n D) =
      (-1 : ℚ) ^ ((n : ℤ) + Fintype.card L - S.card) • Jacobi.Space.of ℚ n D := by
  have h : Sᶜ.card = S.card := Finset.card_bij (fun x _ => D.pair x)
    (fun x hx => (hS x).2 (Finset.mem_compl.1 hx)) (fun _ _ _ _ h => D.pair.injective h)
    fun x hx => ⟨D.pair x, Finset.mem_compl.2 fun h => (hS x).1 h hx, D.pair_pair x⟩
  have h' := S.card_add_card_compl
  rw [h, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm] at h'
  rw [eulerSign_of, ← h', ← two_mul, Nat.mul_div_cancel_left _ two_pos, zpow_sub₀ (by norm_num),
    pow_add, ← Nat.cast_add, zpow_natCast, zpow_natCast]
  rcases neg_one_pow_eq_or ℚ S.card with e | e <;> simp [e, div_neg]

/-- A single edge with two legs, of Euler characteristic `1`, changes its sign. -/
theorem eulerSign_strut (D : Diagram (Fin 0) (Fin 2)) :
    eulerSign (Jacobi.Space.of ℚ 0 D) = - Jacobi.Space.of ℚ 0 D := by
  rw [eulerSign_of, Fintype.card_fin]; norm_num

/-- The sign is an involution. -/
theorem eulerSign_eulerSign {L : Type} [Fintype L] [DecidableEq L] (x : Jacobi.Space ℚ L) :
    eulerSign (eulerSign x) = x := by
  have key : (eulerSign (L := L)).comp eulerSign = LinearMap.id :=
    Jacobi.Space.hom_ext fun n D => by
      simp [LinearMap.comp_apply, smul_smul, ← pow_add, ← two_mul, pow_mul]
  exact LinearMap.congr_fun key x

/-- A graph with a strut component goes to zero. -/
theorem phi_strut (α β : Fin g → H) {n m : ℕ} (D : Diagram (Fin n) (Fin m))
    (col : Fin m → Fin g ⊕ Fin g) (hD : ¬ D.LegsOnVertices) :
    Space.chiInverseSPhi ω α β (DiagramSpace.of ℚ D col) = 0 := by
  rw [phi_of, Diagram.cls_fin, phiPoints, LinearMap.comp_apply, eulerSign_of, map_smul,
    chiInverse, LinearMap.comp_apply, strutFree_of, if_neg hD, map_zero, smul_zero]

/-- A diagram in which no leg `i⁻` can be glued to a leg `j⁺` only gets its sign and colours. -/
theorem phi_of_orthogonal (α β : Fin g → H) {n m : ℕ} (D : Diagram (Fin n) (Fin m))
    (col : Fin m → Fin g ⊕ Fin g) (hD : D.LegsOnVertices)
    (h : ∀ a b i j, col a = Sum.inr i → col b = Sum.inl j → ω (α i) (β j) = 0) :
    Space.chiInverseSPhi ω α β (DiagramSpace.of ℚ D col) =
      (-1 : ℚ) ^ (n + m + (3 * n + m) / 2) • ofFin D (fun l => Sum.elim β α (col l)) := by
  rw [phi_of, Diagram.cls_fin, phiPoints, LinearMap.comp_apply, eulerSign_of, map_smul,
    Fintype.card_fin, ← Diagram.cls_fin, chiInverse_cls _ _ _ _ hD,
    contraction_eq_ofSpace ω _ _ fun a b => ?_]
  · rw [Diagram.cls_fin, ofSpace_of]
  · by_cases hr : minusBeforePlus col a b
    · rcases ha : col a with i | i <;> rcases hb : col b with j | j <;>
        simp [minusBeforePlus, ha, hb] at hr
      simp [h a b i j ha hb]
    · rw [precedingHalf_of_not hr, zero_mul]

/-- The tripod with a leg `1⁻` goes to minus the tripod. -/
theorem phi_probe_minus :
    Space.chiInverseSPhi pairForm minusVectors plusVectors (DiagramSpace.of ℚ tripod colsMinus) = - ofFin tripod (probeColours 0) := by
  rw [phi_of_orthogonal _ _ _ _ _ tripod_legsOnVertices ?_]
  · rw [show (fun l => Sum.elim plusVectors minusVectors (colsMinus l)) = probeColours 0 by
      funext l; fin_cases l <;> rfl]
    norm_num
  · intro a b i j ha hb
    fin_cases a <;> simp [colsMinus] at ha
    fin_cases b <;> simp [colsMinus] at hb <;> subst ha <;> subst hb <;>
      simp [minusVectors, plusVectors, pairForm]

/-- The tripod with only legs `i⁺` goes to minus the tripod. -/
theorem phi_probe_plus :
    Space.chiInverseSPhi pairForm minusVectors plusVectors (DiagramSpace.of ℚ tripod colsPlus) = - ofFin tripod (probeColours 1) := by
  rw [phi_of_orthogonal _ _ _ _ _ tripod_legsOnVertices ?_]
  · rw [show (fun l => Sum.elim plusVectors minusVectors (colsPlus l)) = probeColours 1 by
      funext l; fin_cases l <;> rfl]
    norm_num
  · intro a b i j ha hb
    fin_cases a <;> simp [colsPlus] at ha

/-- The glued graph goes to minus the graph `H`. -/
theorem phi_probe_glued :
    so3Weight lastTwo (Space.chiInverseSPhi pairForm minusVectors plusVectors (DiagramSpace.of ℚ hGraph colsGlued)) = -1 := by
  rw [phi_of_orthogonal _ _ _ _ _ hGraph_legsOnVertices ?_]
  · rw [show (fun l => Sum.elim plusVectors minusVectors (colsGlued l)) =
      ![(Pi.single 2 1 : Fin 4 → ℚ), Pi.single 3 1, Pi.single 2 1, Pi.single 3 1] by
      funext l; fin_cases l <;> rfl, map_smul, so3Weight_hGraph_lastTwo]
    norm_num
  · intro a b i j ha hb
    fin_cases a <;> simp [colsGlued] at ha

/-- The two tripods side by side: the gluing of the leg `1⁻` to the leg `1⁺` counts one half. -/
theorem phi_probe_union :
    so3Weight lastTwo
      (Space.chiInverseSPhi pairForm minusVectors plusVectors (DiagramSpace.of ℚ (tripod.sum tripod) (Sum.elim colsMinus colsPlus))) = 1 / 2 := by
  rw [phi_of, phiPoints, LinearMap.comp_apply, eulerSign_two_tripods,
    chiInverse_cls _ _ _ _ (by intro l; rcases l with l | l <;> fin_cases l <;> exact ⟨_, rfl⟩),
    show (fun l => Sum.elim plusVectors minusVectors (Sum.elim colsMinus colsPlus l)) =
      Sum.elim (probeColours 0) (probeColours 1) by
      funext l; rcases l with l | l <;> fin_cases l <;> rfl,
    so3Weight_contraction_probe _ _ _ _ (Or.inl rfl) (by
      rintro (a | a) (b | b) hab <;> fin_cases a <;> fin_cases b <;>
        simp [pairForm, probeColours, Pi.single_apply, precedingHalf, minusBeforePlus, colsMinus,
          colsPlus] at hab ⊢)]
  simp [pairForm, precedingHalf, minusBeforePlus, colsMinus, colsPlus]

/-- The product that glues a leg `1⁺` of the first diagram to a leg `1⁻` of the second goes to the
product of the images. -/
theorem phi_probe_star :
    so3Weight lastTwo (Space.chiInverseSPhi pairForm minusVectors plusVectors (DiagramSpace.of ℚ (tripod.sum tripod) (Sum.elim colsMinus colsPlus))
      + Space.chiInverseSPhi pairForm minusVectors plusVectors (DiagramSpace.of ℚ hGraph colsGlued)) =
    so3Weight lastTwo (star pairForm (Space.chiInverseSPhi pairForm minusVectors plusVectors (DiagramSpace.of ℚ tripod colsPlus))
      (Space.chiInverseSPhi pairForm minusVectors plusVectors (DiagramSpace.of ℚ tripod colsMinus))) := by
  rw [map_add, phi_probe_union, phi_probe_glued, phi_probe_plus, phi_probe_minus]
  simp only [map_neg, LinearMap.neg_apply, neg_neg]
  rw [star_ofFin_union _ _ tripod_legsOnVertices _ _ tripod_legsOnVertices,
    so3Weight_contraction_probe _ _ _ _ (Or.inr rfl) (by
      rintro (a | a) (b | b) hab <;> fin_cases a <;> fin_cases b <;>
        simp [leftBeforeRight, pairForm, probeColours, Pi.single_apply] at hab ⊢)]
  simp [leftBeforeRight, pairForm]
  norm_num

/-- The commutator of that product goes to the bracket of the images. -/
theorem phi_probe_bracket :
    so3Weight lastTwo (Space.chiInverseSPhi pairForm minusVectors plusVectors (DiagramSpace.of ℚ hGraph colsGlued)) =
    so3Weight lastTwo (bracket pairForm (Space.chiInverseSPhi pairForm minusVectors plusVectors (DiagramSpace.of ℚ tripod colsPlus))
      (Space.chiInverseSPhi pairForm minusVectors plusVectors (DiagramSpace.of ℚ tripod colsMinus))) := by
  rw [phi_probe_glued, phi_probe_plus, phi_probe_minus, bracket_apply]
  simp only [map_neg, LinearMap.neg_apply, neg_neg, map_sub]
  rw [star_ofFin_union _ _ tripod_legsOnVertices _ _ tripod_legsOnVertices,
    star_ofFin_union _ _ tripod_legsOnVertices _ _ tripod_legsOnVertices,
    so3Weight_contraction_probe _ _ _ _ (Or.inr rfl) (by
      rintro (a | a) (b | b) hab <;> fin_cases a <;> fin_cases b <;>
        simp [leftBeforeRight, pairForm, probeColours, Pi.single_apply] at hab ⊢),
    so3Weight_contraction_probe _ _ _ _ (Or.inl rfl) (by
      rintro (a | a) (b | b) hab <;> fin_cases a <;> fin_cases b <;>
        simp [leftBeforeRight, pairForm, probeColours, Pi.single_apply] at hab ⊢)]
  simp [leftBeforeRight, pairForm]
  norm_num

/-- For a strict total order in which each `i⁻` is below each `j⁺`, and a form that is zero on two
`α`s and on two `β`s, the map is `χ⁻¹` after `s` on the recoloured and ordered diagram. -/
theorem phi_eq_chiInverse_of_refines (α β : Fin g → H) (hα : ∀ i j, ω (α i) (α j) = 0)
    (hβ : ∀ i j, ω (β i) (β j) = 0) {n m : ℕ} (D : Diagram (Fin n) (Fin m))
    (col : Fin m → Fin g ⊕ Fin g) (r : Fin m → Fin m → Prop) [IsStrictTotalOrder (Fin m) r]
    (hr : ∀ a b i j, col a = Sum.inr i → col b = Sum.inl j → r a b) :
    Space.chiInverseSPhi ω α β (DiagramSpace.of ℚ D col) =
      chiInverse ω r (fun l => Sum.elim β α (col l)) (eulerSign (Jacobi.Space.of ℚ n D)) := by
  classical
  rw [phi_of, Diagram.cls_fin, phiPoints, LinearMap.comp_apply]
  congr 1
  rw [chiInverse, chiInverse, contraction, contraction]
  congr 1
  refine Finset.sum_congr rfl fun P _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun p _ => ?_
  rcases ha : col p.1 with i | i <;> rcases hb : col p.2 with j | j
  · simp [ha, hb, hβ]
  · have hn : ¬ r p.1 p.2 := fun h => asymm h (hr _ _ _ _ hb ha)
    simp [precedingHalf, minusBeforePlus, ha, hn]
  · simp [precedingHalf, minusBeforePlus, ha, hb, hr _ _ _ _ ha hb]
  · simp [ha, hb, hα]

omit [Module ℚ H] [AddCommGroup H] in
/-- A diagram whose edges at legs all go to trivalent vertices has at most three legs a vertex. -/
theorem card_le_of_legsOnVertices {n : ℕ} {L : Type} [Fintype L] (D : Diagram (Fin n) L)
    (hD : D.LegsOnVertices) : Fintype.card L ≤ 3 * n := by
  choose f hf using hD
  have hinj : Function.Injective f := fun a b hab => by
    have h := congrArg D.pair ((hf a).trans ((congrArg Sum.inl hab).trans (hf b).symm))
    simpa [D.pair_pair] using h
  have := Fintype.card_le_of_injective f hinj
  simpa [mul_comm] using this

/-- In degrees above twice the internal degree nothing is left. -/
theorem phi_component_eq_zero (α β : Fin g → H) (k d : ℕ) (hd : 2 * k < d)
    (y : DiagramSpace ℚ (Fin g ⊕ Fin g))
    (hy : y ∈ DiagramSpace.degreePart ℚ (Fin g ⊕ Fin g) d) :
    Space.chiInverseSPhi ω α β (DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable k) y) = 0 := by
  refine DiagramSpace.degreePart_induction
    (P := fun y => Space.chiInverseSPhi ω α β (DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable k) y) = 0)
    hy (by simp) (fun n L _ _ G col hn => ?_) (fun a b ha hb => by simp [ha, hb])
    (fun r a ha => by simp [ha])
  rw [DiagramSpace.keep_of]
  split_ifs with h
  · rw [Nat.card_fin] at h
    subst h
    have hG : ¬ G.LegsOnVertices := fun hG => by
      have := card_le_of_legsOnVertices G hG
      omega
    rw [phi_of, Diagram.cls_fin, phiPoints, LinearMap.comp_apply, eulerSign_of, map_smul,
      chiInverse, LinearMap.comp_apply, strutFree_of, if_neg hG, map_zero, smul_zero]
  · exact map_zero _

/-- Only the part without struts of a series counts. -/
theorem series_phi_yPart (α β : Fin g → H) (x : JacobiSeries ℚ (Fin g ⊕ Fin g)) :
    Series.chiInverseSPhi ω α β (JacobiSeries.yPart ℚ (Fin g ⊕ Fin g) x) = Series.chiInverseSPhi ω α β x := by
  have key : ∀ k, ((Space.chiInverseSPhi ω α β).comp
        (DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable k))).comp
        (DiagramSpace.keep ℚ (DiagramSpace.isSubstantial_stable (Set.univ : Set (Fin g ⊕ Fin g)))) =
      (Space.chiInverseSPhi ω α β).comp (DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable k)) := fun k => by
    refine DiagramSpace.hom_ext fun n L _ _ G col => ?_
    simp only [LinearMap.comp_apply, DiagramSpace.keep_of]
    split_ifs with h1 h2 h2
    · rw [DiagramSpace.keep_of, if_pos h2]
    · rw [DiagramSpace.keep_of, if_neg h2]
    · have hG : ¬ G.LegsOnVertices := fun hG => h1 fun l l' hl => by
        obtain ⟨p, hp⟩ := hG l
        rw [hp] at hl
        cases hl
      rw [map_zero, map_zero, phi_of, Diagram.cls_fin, phiPoints, LinearMap.comp_apply,
        eulerSign_of, map_smul, chiInverse, LinearMap.comp_apply, strutFree_of, if_neg hG,
        map_zero, smul_zero]
    · simp
  funext k
  apply Subtype.ext
  simp only [Series.chiInverseSPhi]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [JacobiSeries.yPart, JacobiSeries.iDegreePart, GradedCompletion.component,
    GradedCompletion.mapL, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    AlgHom.toLinearMap_apply, Subalgebra.coe_val, LinearMap.coe_mk, AddHom.coe_mk,
    PowerSeries.coeff_mk]
  exact LinearMap.congr_fun (key k) _

/-- The term of internal degree `k` of a series concentrated in a degree `e ≤ 2 * k` is the image
of its part with `k` trivalent vertices. -/
theorem series_phi_ofHomogeneous (α β : Fin g → H) {e k : ℕ} (he : e ≤ 2 * k)
    (y : DiagramSpace.degreePart ℚ (Fin g ⊕ Fin g) e) :
    (Series.chiInverseSPhi ω α β
      (GradedCompletion.ofHomogeneous (DiagramSpace.degreePart ℚ (Fin g ⊕ Fin g)) e y) k :
        Space H) =
      Space.chiInverseSPhi ω α β (DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable k) y) := by
  simp only [Series.chiInverseSPhi, JacobiSeries.iDegreePart]
  rw [Finset.sum_eq_single e]
  · simp only [GradedCompletion.component, GradedCompletion.mapL, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply, Subalgebra.coe_val,
      LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk]
    rw [show PowerSeries.coeff e ((GradedCompletion.ofHomogeneous
          (DiagramSpace.degreePart ℚ (Fin g ⊕ Fin g)) e y : JacobiSeries ℚ (Fin g ⊕ Fin g)) :
          PowerSeries (DiagramSpace ℚ (Fin g ⊕ Fin g))) = (y : DiagramSpace ℚ (Fin g ⊕ Fin g)) from
      GradedCompletion.component_ofHomogeneous_self e y]
  · intro d _ hd
    simp only [GradedCompletion.component, GradedCompletion.mapL, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply, Subalgebra.coe_val,
      LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk]
    rw [show PowerSeries.coeff d ((GradedCompletion.ofHomogeneous
          (DiagramSpace.degreePart ℚ (Fin g ⊕ Fin g)) e y : JacobiSeries ℚ (Fin g ⊕ Fin g)) :
          PowerSeries (DiagramSpace ℚ (Fin g ⊕ Fin g))) = 0 from
      (GradedCompletion.component_ofHomogeneous e d y).trans (if_neg hd)]
    simp
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

/-- A tripod, as a series in degree two, has the term minus the tripod in internal degree one. -/
theorem series_phi_tripod (α β : Fin g → H) (i j l : Fin g) :
    (Series.chiInverseSPhi ω α β
      (GradedCompletion.ofHomogeneous (DiagramSpace.degreePart ℚ (Fin g ⊕ Fin g)) 2
        ⟨DiagramSpace.of ℚ tripod ![Sum.inl i, Sum.inl j, Sum.inl l],
          DiagramSpace.of_mem_degreePart _ _ (by simp)⟩) 1 : Space H) =
      - ofFin tripod ![β i, β j, β l] := by
  rw [series_phi_ofHomogeneous ω α β (by norm_num), DiagramSpace.keep_of, if_pos (by simp),
    phi_of_orthogonal ω α β tripod _ tripod_legsOnVertices ?_]
  · rw [show (fun x => Sum.elim β α (![Sum.inl i, Sum.inl j, Sum.inl l] x)) = ![β i, β j, β l] by
      funext x; fin_cases x <;> rfl]
    norm_num
  · intro a b i' j' ha hb
    fin_cases a <;> simp at ha

/-- In numbers: two tripods side by side have degree four, the largest that reaches internal
degree two, and their series has there the term of the two tripods, with its one gluing. -/
theorem series_phi_two_tripods :
    so3Weight lastTwo ((Series.chiInverseSPhi pairForm minusVectors plusVectors
      (GradedCompletion.ofHomogeneous (DiagramSpace.degreePart ℚ (Fin 3 ⊕ Fin 3)) 4
        ⟨DiagramSpace.of ℚ (tripod.sum tripod) (Sum.elim colsMinus colsPlus),
          DiagramSpace.of_mem_degreePart _ _ (by simp)⟩) 2 : Space (Fin 4 → ℚ))) = 1 / 2 := by
  rw [series_phi_ofHomogeneous _ _ _ (by norm_num), DiagramSpace.keep_of, if_pos (by simp),
    phi_probe_union]

/-- **Nothing is cut off**: the term of internal degree `k` is the sum over any longer range of
degrees of the images of the parts with `k` trivalent vertices. -/
theorem series_phi_no_truncation (α β : Fin g → H) (k N : ℕ) (hN : 2 * k < N)
    (x : JacobiSeries ℚ (Fin g ⊕ Fin g)) :
    (Series.chiInverseSPhi ω α β x k : Space H) = ∑ d ∈ Finset.range N,
      Space.chiInverseSPhi ω α β (GradedCompletion.component
        (DiagramSpace.degreePart ℚ (Fin g ⊕ Fin g)) d
        (JacobiSeries.iDegreePart ℚ (Fin g ⊕ Fin g) k x)) := by
  simp only [Series.chiInverseSPhi]
  refine Finset.sum_subset (fun d hd => Finset.mem_range.2 ?_) fun d _ hd => ?_
  · have := Finset.mem_range.1 hd
    omega
  · rw [Finset.mem_range, not_lt] at hd
    rw [JacobiSeries.iDegreePart, GradedCompletion.component_mapL]
    exact phi_component_eq_zero ω α β k d hd _ (GradedCompletion.component_mem _ _)

/-- **The source's domain**: on a series without strut component the `Y`-reduction changes
nothing, so there the map is the degreewise extension of the map on diagrams. -/
theorem yPart_eq_self (x : JacobiSeries ℚ (Fin g ⊕ Fin g))
    (hx : x ∈ JacobiSeries.substantial ℚ Set.univ) :
    JacobiSeries.yPart ℚ (Fin g ⊕ Fin g) x = x := by
  refine GradedCompletion.ext fun d => ?_
  rw [JacobiSeries.yPart, GradedCompletion.component_mapL]
  have hd := JacobiSeries.mem_substantial.mp hx d
  generalize GradedCompletion.component (DiagramSpace.degreePart ℚ (Fin g ⊕ Fin g)) d x = z at hd ⊢
  induction hd using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨n, m, G, col, hG, rfl⟩ := hy
    rw [DiagramSpace.keep_of, if_pos hG]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, ha, hb]
  | smul r a _ ha => rw [map_smul, ha]

/-- The map on series is linear. -/
theorem series_phi_linear (α β : Fin g → H) (r : ℚ) (x y : JacobiSeries ℚ (Fin g ⊕ Fin g)) :
    Series.chiInverseSPhi ω α β (r • x + y) =
      r • Series.chiInverseSPhi ω α β x + Series.chiInverseSPhi ω α β y := by
  funext k
  refine Subtype.ext ?_
  simp only [Series.chiInverseSPhi, Pi.add_apply, Pi.smul_apply, Submodule.coe_add,
    Submodule.coe_smul, map_add, map_smul, Finset.sum_add_distrib, Finset.smul_sum]

/-- **The default off the source's domain**: two series with the same `Y`-reduction have one
image, and a series all of whose diagrams have a strut component goes to zero. -/
theorem series_phi_default (α β : Fin g → H) (x y : JacobiSeries ℚ (Fin g ⊕ Fin g))
    (h : JacobiSeries.yPart ℚ (Fin g ⊕ Fin g) y = 0) :
    Series.chiInverseSPhi ω α β (x + y) = Series.chiInverseSPhi ω α β x := by
  rw [← series_phi_yPart, map_add, h, add_zero, series_phi_yPart]

end FiniteTypeFoundations.SymplecticJacobi.PhiSanity

end
