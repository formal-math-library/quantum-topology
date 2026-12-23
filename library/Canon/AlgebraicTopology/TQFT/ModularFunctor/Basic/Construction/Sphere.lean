import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Existence
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A sphere as an extended surface

The boundary of the tetrahedron, with one triangle positive on each face, is realised as an
extended surface without boundary circles; pushed out radially it is the unit sphere of `ℝ³`.

## Main statements

* `SphereSurface.exists_sphere`: an extended surface without circles whose carrier is
  homeomorphic to the unit sphere.
-/

noncomputable section

open Set Topology StandardSurfaceConstruction

namespace SphereSurface

/-- The positively ordered triangles of the boundary of the tetrahedron. -/
def triangles : List (Fin 4 × Fin 4 × Fin 4) :=
  [(1, 2, 3), (2, 3, 1), (3, 1, 2), (0, 3, 2), (3, 2, 0), (2, 0, 3),
    (0, 1, 3), (1, 3, 0), (3, 0, 1), (0, 2, 1), (2, 1, 0), (1, 0, 2)]

/-- The boundary of the tetrahedron as a triangulated surface without boundary. -/
def tetra : Tri (Fin 4) Empty where
  pos f := (f 0, f 1, f 2) ∈ triangles
  bd i := i.elim

/-- The boundary of the tetrahedron is a triangulated surface. -/
theorem tetra_good : tetra.Good where
  inj := by
    show ∀ f : Fin 3 → Fin 4, (f 0, f 1, f 2) ∈ triangles → Function.Injective f
    decide
  cyc := by
    show ∀ f : Fin 3 → Fin 4, (f 0, f 1, f 2) ∈ triangles →
      (f (finRotate 3 0), f (finRotate 3 1), f (finRotate 3 2)) ∈ triangles
    decide
  asym := by
    show ∀ f : Fin 3 → Fin 4, (f 0, f 1, f 2) ∈ triangles →
      ¬ (f (Equiv.swap (0 : Fin 3) 1 0), f (Equiv.swap (0 : Fin 3) 1 1),
        f (Equiv.swap (0 : Fin 3) 1 2)) ∈ triangles
    decide
  opp := by
    show ∀ a b p q : Fin 4, (a, p, q) ∈ triangles → (b, p, q) ∈ triangles → a = b
    decide
  cover := by
    show ∀ v : Fin 4, ∃ p q, (v, p, q) ∈ triangles
    decide
  link v p q hp hq := by
    have key : ∀ v p q : Fin 4, p ≠ v → q ≠ v →
        p = q ∨ (v, p, q) ∈ triangles ∨ (v, q, p) ∈ triangles := by decide
    have adj : ∀ v p x : Fin 4,
        (v, p, x) ∈ triangles ∨ (v, x, p) ∈ triangles → p ≠ v := by decide
    obtain ⟨x, hx⟩ := hp
    obtain ⟨y, hy⟩ := hq
    rcases key v p q (adj v p x hx) (adj v q y hy) with rfl | h | h
    · exact .refl _
    · exact .rel _ _ h
    · exact .symm _ _ (.rel _ _ h)
  bd_edge i := i.elim
  bd_all := by
    intro a p q hf h
    have key : ∀ a p q : Fin 4, (a, p, q) ∈ triangles → ∃ b, (b, q, p) ∈ triangles := by decide
    obtain ⟨b, hb⟩ := key a p q hf
    exact (h b hb).elim
  bd_inj x := x.1.elim

/-- The point of space with barycentric coordinates `w` in a regular tetrahedron about the
origin. -/
def point (w : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[w 0 + w 1 - w 2 - w 3, w 0 - w 1 + w 2 - w 3, w 0 - w 1 - w 2 + w 3]

/-- The barycentric coordinates of the point are continuous. -/
theorem continuous_point : Continuous point := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- Weights of a point on the boundary of the tetrahedron. -/
def IsWeight (w : Fin 4 → ℝ) : Prop :=
  (∀ v, 0 ≤ w v) ∧ ∑ v, w v = 1 ∧ ∃ v, w v = 0

/-- The radial projection of the boundary of the tetrahedron. -/
def radial (w : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ‖point w‖⁻¹ • point w

/-- No point of the boundary of the tetrahedron is the centre. -/
theorem point_ne_zero {w : Fin 4 → ℝ} (hw : IsWeight w) : point w ≠ 0 := by
  intro h
  obtain ⟨hn, hs, v, hv⟩ := hw
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
  simp [point] at h0 h1 h2
  rw [Fin.sum_univ_four] at hs
  fin_cases v <;> simp at hv <;> linarith

/-- The radial projection is one to one. -/
theorem radial_inj {w w' : Fin 4 → ℝ} (hw : IsWeight w) (hw' : IsWeight w')
    (h : radial w = radial w') : w = w' := by
  set c := ‖point w'‖ * ‖point w‖⁻¹ with hc
  have hc0 : 0 < c := mul_pos (norm_pos_iff.2 (point_ne_zero hw'))
    (inv_pos.2 (norm_pos_iff.2 (point_ne_zero hw)))
  have hp : point w' = c • point w := by
    have := congrArg (fun x => ‖point w'‖ • x) h
    simp only [radial, smul_smul] at this
    rw [mul_inv_cancel₀ (norm_ne_zero_iff.2 (point_ne_zero hw')), one_smul] at this
    rw [hc]
    exact this.symm
  obtain ⟨hn, hs, v, hv⟩ := hw
  obtain ⟨hn', hs', u, hu⟩ := hw'
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) hp
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) hp
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) hp
  simp [point] at h0 h1 h2
  rw [Fin.sum_univ_four] at hs hs'
  set k := (1 - c) / 4 with hk
  have hall : ∀ i, w' i = c * w i + k := by
    intro i
    fin_cases i <;> simp [hk] <;> nlinarith
  have hk1 : k ≤ 0 := by
    have := hall u
    nlinarith [mul_nonneg hc0.le (hn u)]
  have hk2 : 0 ≤ k := by
    have := hall v
    rw [hv, mul_zero, zero_add] at this
    exact this ▸ hn' v
  have hk0 : k = 0 := le_antisymm hk1 hk2
  have hc1 : c = 1 := by rw [hk] at hk0; linarith
  funext i
  rw [hall i, hc1, hk0, one_mul, add_zero]

/-- Every point of the sphere is a radial projection. -/
theorem radial_surj {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ = 1) :
    ∃ w, IsWeight w ∧ radial w = x := by
  let a : Fin 4 → ℝ := ![(x 0 + x 1 + x 2) / 4, (x 0 - x 1 - x 2) / 4, (-x 0 + x 1 - x 2) / 4,
    (-x 0 - x 1 + x 2) / 4]
  obtain ⟨v, -, hv⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  set S := ∑ i, (a i - a v) with hS
  have hS0 : 0 < S := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i hi => sub_nonneg.2 (hv i hi)) fun h => ?_
    have hz : ∀ i, a i = a v := fun i => sub_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i hi => sub_nonneg.2 (hv i hi)).1 h.symm i
        (Finset.mem_univ i))
    have h0 := hz 0
    have h1 := hz 1
    have h2 := hz 2
    have h3 := hz 3
    simp [a] at h0 h1 h2 h3
    have hzero : x = 0 := by
      ext i
      fin_cases i <;> simp <;> linarith
    rw [hzero, norm_zero] at hx
    exact zero_ne_one hx
  have hpt : point (fun i => S⁻¹ * (a i - a v)) = S⁻¹ • x := by
    ext i
    fin_cases i <;> simp [point, a] <;> ring
  refine ⟨fun i => S⁻¹ * (a i - a v),
    ⟨fun i => mul_nonneg (inv_nonneg.2 hS0.le) (sub_nonneg.2 (hv i (Finset.mem_univ i))),
      by rw [← Finset.mul_sum, ← hS, inv_mul_cancel₀ hS0.ne'], v, by simp⟩, ?_⟩
  rw [radial, hpt, norm_smul, hx, Real.norm_of_nonneg (inv_nonneg.2 hS0.le), mul_one, inv_inv,
    smul_smul, mul_inv_cancel₀ hS0.ne', one_smul]

/-- The radial projection has norm one. -/
theorem norm_radial {w : Fin 4 → ℝ} (hw : IsWeight w) : ‖radial w‖ = 1 := by
  rw [radial, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (point_ne_zero hw))]

/-- The radial projection is continuous along weights that vary continuously. -/
theorem continuous_radial {X : Type} [TopologicalSpace X] {b : X → Fin 4 → ℝ} (hb : Continuous b)
    (hw : ∀ t, IsWeight (b t)) : Continuous fun t => radial (b t) :=
  ((continuous_point.comp hb).norm.inv₀ fun t => norm_ne_zero_iff.2 (point_ne_zero (hw t))).smul
    (continuous_point.comp hb)

/-- A flux without sources on the boundary of the tetrahedron is a coboundary. -/
theorem tetra_crossFree : tetra.CrossFree := by
  intro α ha ht _
  have e : ∀ p q r, (p, q, r) ∈ triangles → α p q + α q r + α r p = 0 := ht
  suffices h : ∀ p q, α p q = α 0 q - α 0 p from ⟨α 0, fun _ p q _ => h p q⟩
  have h1 := e 0 3 2 (by decide)
  have h2 := e 0 1 3 (by decide)
  have h3 := e 0 2 1 (by decide)
  intro p q
  fin_cases p <;> fin_cases q <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    linarith [ha 0 0, ha 1 1, ha 2 2, ha 3 3, ha 0 1, ha 0 2, ha 0 3, ha 1 2, ha 1 3, ha 2 3]

/-- An extended surface without boundary circles whose carrier is homeomorphic to the unit
sphere of `ℝ³` exists. -/
theorem exists_sphere : ∃ Y : ExtendedSurface, IsEmpty Y.boundaryIndex ∧
    Nonempty (Y.carrier ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨Y, ⟨R⟩, -, -⟩ := RealEx_h _ _ tetra tetra_good tetra_crossFree
  obtain ⟨F1, F2, F3, F4, -, F6⟩ := RealFacts_h _ _ tetra Y R tetra_good
  choose w f hw hf hs using F1
  have hwt : ∀ x, IsWeight (w x) := fun x => by
    refine ⟨(hw x).1, (hw x).2.1, ?_⟩
    obtain ⟨v, hv⟩ : ∃ v, v ∉ range (f x) := by
      by_contra hc
      push Not at hc
      have := Fintype.card_le_of_surjective (f x) hc
      simp at this
    exact ⟨v, hs x v hv⟩
  let Φ : Y.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun x =>
    ⟨radial (w x), mem_sphere_zero_iff_norm.2 (norm_radial (hwt x))⟩
  have hbij : Function.Bijective Φ := by
    constructor
    · intro x y hxy
      have h := radial_inj (hwt x) (hwt y) (congrArg Subtype.val hxy)
      exact F3 x y (w x) (hw x) (h ▸ hw y)
    · intro z
      obtain ⟨u, ⟨hu0, hu1, v, hv⟩, hur⟩ := radial_surj (mem_sphere_zero_iff_norm.1 z.2)
      obtain ⟨g, hg, hgv⟩ : ∃ g, tetra.pos g ∧ ∀ v', v' ∉ range g → v' = v := by
        revert v
        show ∀ v : Fin 4, u v = 0 → ∃ g : Fin 3 → Fin 4, (g 0, g 1, g 2) ∈ triangles ∧ _
        intro v _
        have key : ∀ v : Fin 4, ∃ g : Fin 3 → Fin 4, (g 0, g 1, g 2) ∈ triangles ∧
            ∀ v', (∀ i, g i ≠ v') → v' = v := by decide
        obtain ⟨g, hg, hgv⟩ := key v
        exact ⟨g, hg, fun v' h => hgv v' fun i hi => h ⟨i, hi⟩⟩
      obtain ⟨x, hx⟩ := F2 u g hu0 hu1 hg fun v' h => hgv v' h ▸ hv
      refine ⟨x, Subtype.ext ?_⟩
      rw [show Φ x = ⟨radial (w x), _⟩ from rfl]
      show radial (w x) = _
      rw [F4 x (w x) u (hw x) hx, hur]
  have hcont : Continuous Φ := by
    refine F6 _ Φ fun g hg c hc => ?_
    have hinj := tetra_good.inj g hg
    let b : stdPLTriangle → Fin 4 → ℝ := fun t v =>
      ∑ i, if g i = v then (t : Fin (2 + 1) → ℝ) i else 0
    have hb : ∀ t, R.IsPt (c t) (b t) := fun t => by
      refine ⟨fun v => Finset.sum_nonneg fun i _ => ?_, ?_, ?_⟩
      · split_ifs
        · exact t.2.1 i
        · exact le_rfl
      · simp only [b]
        rw [Finset.sum_comm]
        simp
      · rw [hc t]
        simp only [b, Finset.sum_smul, ite_smul, zero_smul]
        rw [Finset.sum_comm]
        simp
    have hb' : ∀ t, w (c t) = b t := fun t => F4 (c t) _ _ (hw _) (hb t)
    have hbc : Continuous b := continuous_pi fun v => continuous_finsetSum _ fun i _ => by
      split_ifs
      · exact (continuous_apply i).comp continuous_subtype_val
      · exact continuous_const
    refine Continuous.subtype_mk ?_ _
    show Continuous fun t => radial (w (c t))
    simp only [hb']
    exact continuous_radial hbc fun t => hb' t ▸ hwt (c t)
  have : CompactSpace Y.carrier := (IsoLaws_h.2.2.2 Y).1
  exact ⟨Y, R.idx.symm.isEmpty,
    ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ hbij) hcont⟩⟩

end SphereSurface
