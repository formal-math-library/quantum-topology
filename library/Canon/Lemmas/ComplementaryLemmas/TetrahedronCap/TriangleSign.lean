/-
The sign of a triangle embedded in the boundary of a tetrahedron.
-/
import Canon.Lemmas.ComplementaryLemmas.TetrahedronCap.Surface
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.JacobianDegree

/-!
# The sign of a triangle in the boundary of a tetrahedron

A triangle embedded in the boundary of a tetrahedron spans a cone at the centre. This cone is the
image of an octant of `ℝ³` under an injective map, whose local degree does not change in an
isotopy of the triangle. For a flat triangle it is the sign of a determinant. So no isotopy moves a
positive triangle to a negative one.
-/

open Set Topology Geometry Geometry.SimplicialComplex AlgebraicTopology
open Hyperbolic FiniteTypeFoundations.LocalDegree

noncomputable section

namespace ComplementaryLemmas.TetrahedronCap

/-- The open octant of `ℝ³`. -/
def octant : Set E3 := {p | ∀ i, 0 < p i}

theorem isOpen_octant : IsOpen octant := by
  simp only [octant, ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)

theorem sum_pos (p : octant) : 0 < ∑ i, p.1 i :=
  Finset.sum_pos (fun i _ => p.2 i) Finset.univ_nonempty

/-- The point of the triangle on the ray through a point of the octant. -/
def rayPoint (p : octant) : stdSimplex ℝ (Fin 3) :=
  ⟨fun i => p.1 i / ∑ j, p.1 j, fun i => (div_pos (p.2 i) (sum_pos p)).le, by
    rw [← Finset.sum_div, div_self (sum_pos p).ne']⟩

theorem continuous_rayPoint : Continuous rayPoint := by
  refine Continuous.subtype_mk (continuous_pi fun i => Continuous.div ?_ ?_ fun p =>
    (sum_pos p).ne') _
  all_goals fun_prop

/-- The projection of `ℝ⁴` to `ℝ³` along the diagonal. -/
def flatten : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E3 where
  toFun x := WithLp.toLp 2 fun i => x i.succ - x 0
  map_add' x y := by
    ext i
    simp
    ring
  map_smul' c x := by
    ext i
    simp
    ring

/-- The rays from the centre meet the boundary of the tetrahedron in one point. -/
theorem eq_of_smul_flatten_eq {x y : surface.carrier} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : r • flatten x.1 = s • flatten y.1) : r = s ∧ x = y := by
  obtain ⟨hx, hx1, k, -, hk⟩ := (mem_space_facets _).1 x.2
  obtain ⟨hy, hy1, l, -, hl⟩ := (mem_space_facets _).1 y.2
  have h' : ∀ i : Fin 3, r * (x.1 i.succ - x.1 0) = s * (y.1 i.succ - y.1 0) :=
    congrFun (congrArg WithLp.ofLp h)
  have e : ∀ i : Fin 4, r * x.1 i - s * y.1 i = r * x.1 0 - s * y.1 0 := fun i =>
    Fin.cases rfl (fun i => by linarith [h' i]) i
  have ek := e k
  have el := e l
  rw [hk, mul_zero, zero_sub] at ek
  rw [hl, mul_zero, sub_zero] at el
  have e0 : ∀ i, r * x.1 i = s * y.1 i := fun i => by
    linarith [e i, mul_nonneg hs.le (hy k), mul_nonneg hr.le (hx l)]
  have hrs : r = s := by
    have h := Finset.sum_congr rfl fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) => e0 i
    rwa [← Finset.mul_sum, ← Finset.mul_sum, hx1, hy1, mul_one, mul_one] at h
  exact ⟨hrs, Subtype.ext (PiLp.ext fun i => mul_left_cancel₀ hs.ne' (hrs ▸ e0 i))⟩

/-- The cone at the centre over a triangle in the boundary of the tetrahedron. -/
def cone (c : stdSimplex ℝ (Fin 3) → surface.carrier) (p : octant) : E3 :=
  (∑ i, p.1 i) • flatten (c (rayPoint p)).1

theorem cone_injective {c : stdSimplex ℝ (Fin 3) → surface.carrier} (hc : Function.Injective c) :
    Function.Injective (cone c) := fun p q h => by
  obtain ⟨hs, hpq⟩ := eq_of_smul_flatten_eq (sum_pos p) (sum_pos q) h
  refine Subtype.ext (PiLp.ext fun i => ?_)
  have h : p.1 i / ∑ j, p.1 j = q.1 i / ∑ j, q.1 j :=
    congrFun (congrArg Subtype.val (hc hpq)) i
  rwa [hs, div_left_inj' (sum_pos q).ne'] at h

/-- The middle of the octant. -/
def centre : octant := ⟨WithLp.toLp 2 fun _ => 1, fun _ => one_pos⟩

/-- The standard classes at the points of the octant. -/
theorem exists_octantClass : ∃ μ : ClassFamily 3 octant, ∀ p, (homologyAlong.map ℤ Subtype.val
    continuous_subtype_val Subtype.val_injective p 3).hom (μ p) = stdClass p.1 :=
  homologyAlong.exists_map_eq (R := ℤ) (Subtype.val : octant → E3)
    isOpen_octant.isOpenEmbedding_subtypeVal stdClass

/-- The standard classes at the points of the octant, in its own local homology. -/
def octantClass : ClassFamily 3 octant :=
  exists_octantClass.choose

/-- The sign of a triangle in the boundary of the tetrahedron: the degree of its cone. -/
def HasSign (c : C(stdSimplex ℝ (Fin 3), surface.carrier)) (ε : ℤ) : Prop :=
  Carries octantClass (ε • stdClass) (fun p => cone c p - cone c centre) centre

/-- The cones of the triangles of an isotopy depend continuously on the time. -/
theorem continuous_cone (H : C(unitInterval × stdSimplex ℝ (Fin 3), surface.carrier)) :
    Continuous fun q : octant × unitInterval => cone (fun x => H (q.2, x)) q.1 := by
  have h1 : Continuous fun q : octant × unitInterval => ∑ i, q.1.1 i := by fun_prop
  exact h1.smul (flatten.continuous_of_finiteDimensional.comp (continuous_subtype_val.comp
    (H.continuous.comp (continuous_snd.prodMk (continuous_rayPoint.comp continuous_fst)))))

/-- **An isotopy keeps the sign of a triangle.** -/
theorem HasSign.isotopic {c c' : C(stdSimplex ℝ (Fin 3), surface.carrier)} {ε : ℤ}
    (hc : HasSign c ε) (h : IsotopicThroughSimplexEmbeddings c c') : HasSign c' ε := by
  obtain ⟨H, hH, h0, h1⟩ := h
  let G : C(octant × unitInterval, E3) :=
    ⟨fun q => cone (fun x => H (q.2, x)) q.1 - cone (fun x => H (q.2, x)) centre,
      (continuous_cone H).sub
        ((continuous_cone H).comp (continuous_const.prodMk continuous_snd : Continuous
          fun q : octant × unitInterval => (centre, q.2)))⟩
  have hG : ∀ t, Function.Injective fun p => G (p, t) := fun t p q hpq =>
    cone_injective (hH t).injective (sub_left_injective hpq)
  have e0 : (fun p => G (p, 0)) = fun p => cone c p - cone c centre := by
    rw [← show (fun x => H (0, x)) = c from funext h0]
    rfl
  have e1 : (fun p => G (p, 1)) = fun p => cone c' p - cone c' centre := by
    rw [← show (fun x => H (1, x)) = c' from funext h1]
    rfl
  unfold HasSign at hc ⊢
  rw [← e0] at hc
  rw [← e1]
  have hid := homologyAlong.map_eq_of_eq_id ℤ (id : octant → octant) continuous_id
    Function.injective_id (fun _ => rfl) octantClass centre
  have hGc : ∀ t, Continuous fun p => G (p, t) := fun t => G.continuous.comp (by fun_prop)
  have hz : ∀ t, G (centre, t) = 0 := fun t => sub_self _
  refine Carries.intro (e := id) IsOpenEmbedding.id centre (hGc 1) (hG 1) _ hid ?_
  refine (homologyAlong.map_eq_iff_of_homotopy _ _ _ (hGc 0) (hG 0) (hGc 1) (hG 1)
    ((hz 0).trans (hz 1).symm) G (fun _ => rfl) (fun _ => rfl) (fun p hp t h => ?_) _).1
    (hc.map_eq (e := id) IsOpenEmbedding.id (hGc 0) (hG 0) _ hid)
  exact hp (hG t (h.trans ((hz 0).trans (hz t).symm)))

/-- The coordinates after the flattening of the vertices of a triangle with the vertices
`e_{π 1}, e_{π 2}, e_{π 3}`. -/
def vertexMatrix (π : Equiv.Perm (Fin 4)) : Matrix (Fin 3) (Fin 3) ℤ :=
  .of fun i j => (if π j.succ = i.succ then 1 else 0) - if π j.succ = 0 then 1 else 0

theorem det_vertexMatrix : ∀ π, (vertexMatrix π).det = Equiv.Perm.sign π := by
  simp only [Matrix.det_fin_three, vertexMatrix]
  decide

/-- A flat triangle has the sign of the order of its vertices. -/
theorem hasSign_of_isChartOfSign {c : C(stdSimplex ℝ (Fin 3), surface.carrier)} {ε : ℤˣ}
    (h : surface.pl.IsChartOfSign surface.orientation ε c) : HasSign c ε := by
  obtain ⟨v, hv, hc⟩ := h
  obtain ⟨π, -, rfl, rfl⟩ := (toFun_orientation_eq_iff v ε).1 hv
  let M : Matrix (Fin 3) (Fin 3) ℝ := (vertexMatrix π).map (Int.cast : ℤ → ℝ)
  have hM : M.det = (Equiv.Perm.sign π : ℤ) := by
    rw [← det_vertexMatrix]
    exact (Int.cast_det _).symm
  have hcl : ∀ x l, (c x).1 l = ∑ j, x.1 j * if π j.succ = l then 1 else 0 := fun x l => by
    rw [show (c x).1 = ∑ j, x.1 j • unit (π j.succ) from hc x]
    simp [Pi.single_apply, eq_comm]
  have hcone : ∀ p, cone c p = Matrix.toEuclideanCLM (𝕜 := ℝ) M p.1 := fun p => by
    refine PiLp.ext fun i => ?_
    show (∑ j, p.1 j) * ((c (rayPoint p)).1 i.succ - (c (rayPoint p)).1 0) =
      ∑ j, M i j * p.1 j
    rw [hcl, hcl, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_sub, ← mul_assoc, show (rayPoint p).1 j = p.1 j / ∑ j, p.1 j from rfl,
      mul_div_cancel₀ _ (sum_pos p).ne', mul_comm]
    simp [M, vertexMatrix]
  have hdet : (SignType.sign M.det : ℤ) = (Equiv.Perm.sign π : ℤ) ∧ M.det ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [hM, h] <;> simp
  have h1 : Carries octantClass stdClass Subtype.val centre :=
    Carries.intro (e := id) IsOpenEmbedding.id centre continuous_subtype_val Subtype.val_injective _
      (homologyAlong.map_eq_of_eq_id ℤ (id : octant → octant) continuous_id
        Function.injective_id (fun _ => rfl) octantClass centre) (exists_octantClass.choose_spec _)
  have h2 := carries_comp_degree (b := 1) (carries_toEuclideanCLM M hdet.2 centre.1) (by
    rw [one_smul]
    exact carries_add_left (-Matrix.toEuclideanCLM (𝕜 := ℝ) M centre.1) _)
  rw [mul_one, hdet.1] at h2
  refine (h1.comp h2).congr (.of_forall fun p => ?_)
  show _ = cone c p - cone c centre
  rw [hcone, hcone, sub_eq_neg_add]
  rfl

/-- The surface has a positive triangle. -/
theorem exists_isChartOfSign_one : ∃ c, surface.pl.IsChartOfSign surface.orientation 1 c := by
  obtain ⟨c, hc⟩ := exists_flat (B := (Finset.univ : Finset (Fin 4))) (k := 0)
    (Fin.succ_injective 3) (Finset.mem_univ _) fun ⟨i, hi⟩ => Fin.succ_ne_zero i hi
  exact ⟨c, fun i => unit i.succ, (toFun_orientation_eq_iff _ 1).2
    ⟨1, Finset.mem_univ _, map_one _, rfl⟩, hc⟩

/-- **The identity does not reverse the orientation**: a positive triangle in the boundary of the
tetrahedron is not isotopic to a negative one. -/
theorem not_mapsOrientation_neg_one : ¬ surface.pl.MapsOrientation surface.orientation surface.pl
    surface.orientation (-1) (ContinuousMap.id _) := fun h => by
  obtain ⟨c, hc⟩ := exists_isChartOfSign_one
  obtain ⟨c', hc', hcc'⟩ := h c hc
  have key : ∀ {c c'}, Relation.ReflTransGen IsotopicThroughSimplexEmbeddings c c' →
      HasSign c (1 : ℤˣ) → HasSign c' (1 : ℤˣ) := fun h hc => by
    induction h with
    | refl => exact hc
    | tail _ h ih => exact ih.isotopic h
  have h := (hasSign_of_isChartOfSign hc').unique (key hcc' (hasSign_of_isChartOfSign hc))
  exact absurd (eq_of_smul_stdClass (.inr rfl) (.inl rfl) h) (by decide)

/-- **No cylinder with the sign `-1` belongs to the identity.** -/
theorem toHomeomorph_ne_refl (φ : surface.CylinderBordism surface (-1)) :
    φ.toHomeomorph ≠ Homeomorph.refl _ := fun h => by
  have h' := φ.mapsOrientation
  rw [h] at h'
  exact not_mapsOrientation_neg_one h'

end ComplementaryLemmas.TetrahedronCap
