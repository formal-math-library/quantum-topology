import Canon.Geometry.Hyperbolic.FigureEight
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Compactification.OnePoint.Sphere

noncomputable section

open scoped MatrixGroups Matrix OnePoint UpperHalfPlane

namespace Matrix.SpecialLinearGroup

/-- The cat map `[[2, 1], [1, 1]]`. -/
private def catMap : SL(2, ℤ) := ⟨!![2, 1; 1, 1], by norm_num [Matrix.det_fin_two_of]⟩

/-- The cat map is hyperbolic (`tr² - 4 = 5 > 0`).
Catalogue: qt-con-mapping-torus-of-an-anosov-automorphism-of-the-torus. -/
theorem catMap_isHyperbolic : (catMap : Matrix (Fin 2) (Fin 2) ℤ).IsHyperbolic := by
  simp [Matrix.IsHyperbolic, Matrix.discr_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two,
    catMap]

/-- The monodromy of `M_A`, `A` the cat map: `(v, 1) ~ (A v, 0)`, for `v = (1/3, 0)`,
`A v = (2/3, 1/3)`.
Catalogue: qt-con-mapping-torus-of-an-anosov-automorphism-of-the-torus. -/
theorem anosovMappingTorus_monodromy :
    (Quot.mk _ (![1 / 3, 0], 1) : AnosovMappingTorus catMap catMap_isHyperbolic) =
      Quot.mk _ (![2 / 3, 1 / 3], 0) := by
  refine Quot.sound (Or.inr (Prod.ext (funext fun i => ?_) (by norm_num)))
  fin_cases i <;> norm_num [catMap, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The monodromy of `M_A` for the non-symmetric `A = [[2, 1], [3, 2]]`: `(v, 1) ~ (A v, 0)`, for
`v = (1/3, 0)`, `A v = (2/3, 1)`, the column action `A v` and not the row action `v A`.
Catalogue: qt-con-mapping-torus-of-an-anosov-automorphism-of-the-torus. -/
theorem anosovMappingTorus_monodromy_asymmetric
    (h : ((⟨!![2, 1; 3, 2], by decide⟩ : SL(2, ℤ)) :
      Matrix (Fin 2) (Fin 2) ℤ).IsHyperbolic) :
    (Quot.mk _ ((![1 / 3, 0] : Fin 2 → ℝ), (1 : ℝ)) :
      Matrix.SpecialLinearGroup.AnosovMappingTorus ⟨!![2, 1; 3, 2], by decide⟩ h) =
    Quot.mk _ ((![2 / 3, 1] : Fin 2 → ℝ), (0 : ℝ)) := by
  refine Quot.sound (Or.inr (Prod.ext (funext fun i => ?_) (by norm_num)))
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The fibre is the torus `ℝ²/ℤ²`: `(1/3, 0)` and `(4/3, 0)` are the same point.
Catalogue: qt-con-mapping-torus-of-an-anosov-automorphism-of-the-torus. -/
theorem anosovMappingTorus_lattice :
    (Quot.mk _ (![1 / 3, 0], 0) : AnosovMappingTorus catMap catMap_isHyperbolic) =
      Quot.mk _ (![4 / 3, 0], 0) := by
  refine Quot.sound (Or.inl ⟨![1, 0], Prod.ext (funext fun i => ?_) rfl⟩)
  fin_cases i <;> norm_num

/-- The levels `0` and `1/2` of the fibration over the circle are different fibres.
Catalogue: qt-con-mapping-torus-of-an-anosov-automorphism-of-the-torus. -/
theorem anosovMappingTorus_level_ne :
    (Quot.mk _ (0, 0) : AnosovMappingTorus catMap catMap_isHyperbolic) ≠
      Quot.mk _ (0, 1 / 2) := by
  intro h
  have h' := congrArg (Quot.lift (fun p : (Fin 2 → ℝ) × ℝ => Int.fract p.2) (by
    rintro p q (⟨n, rfl⟩ | rfl)
    · rfl
    · exact (Int.fract_sub_one p.2).symm)) h
  have h2 : Int.fract (1 / 2 : ℝ) = 1 / 2 := Int.fract_eq_self.2 ⟨by norm_num, by norm_num⟩
  simp only [Int.fract_zero] at h'
  rw [h2] at h'
  norm_num at h'

end Matrix.SpecialLinearGroup

namespace FigureEightKnot

/-- Each face of tetrahedron `1` is glued to exactly one face of tetrahedron `0`.
Catalogue: qt-con-the-figure-eight-knot-complement-as-t-2-x-i-with-boundary-id. -/
theorem gluing_face_bijective : Function.Bijective fun j => gluing.vertexMap (0, j) j := by
  decide

/-- The first edge class has valence 6: the edge `{0, 1}` of tetrahedron `0` is carried by the
face gluings through six edges of the two tetrahedra back to itself.
Catalogue: qt-con-the-figure-eight-knot-complement-as-t-2-x-i-with-boundary-id. -/
theorem gluing_edge_class_one :
    ({0, 1} : Finset (Fin 4)).image (gluing.vertexMap (0, 2)) = {1, 2} ∧
    ({1, 2} : Finset (Fin 4)).image (gluing.vertexMap (0, 0)) = {1, 2} ∧
    ({1, 2} : Finset (Fin 4)).image (gluing.vertexMap (0, 3)) = {0, 3} ∧
    ({2, 3} : Finset (Fin 4)).image (gluing.vertexMap (0, 1)) = {0, 3} ∧
    ({2, 3} : Finset (Fin 4)).image (gluing.vertexMap (0, 0)) = {1, 3} ∧
    ({0, 1} : Finset (Fin 4)).image (gluing.vertexMap (0, 3)) = {1, 3} := by
  decide

/-- The second edge class has valence 6: the edge `{0, 2}` of tetrahedron `0` is carried by the
face gluings through six edges of the two tetrahedra back to itself.
Catalogue: qt-con-the-figure-eight-knot-complement-as-t-2-x-i-with-boundary-id. -/
theorem gluing_edge_class_two :
    ({0, 2} : Finset (Fin 4)).image (gluing.vertexMap (0, 1)) = {0, 2} ∧
    ({1, 3} : Finset (Fin 4)).image (gluing.vertexMap (0, 2)) = {0, 2} ∧
    ({1, 3} : Finset (Fin 4)).image (gluing.vertexMap (0, 0)) = {2, 3} ∧
    ({0, 3} : Finset (Fin 4)).image (gluing.vertexMap (0, 1)) = {2, 3} ∧
    ({0, 3} : Finset (Fin 4)).image (gluing.vertexMap (0, 2)) = {0, 1} ∧
    ({0, 2} : Finset (Fin 4)).image (gluing.vertexMap (0, 3)) = {0, 1} := by
  decide

/-- One cusp: the face gluings chain the eight ideal vertices of the two tetrahedra into one
closed cycle, so all eight corners lie at a single cusp.
Catalogue: qt-con-the-figure-eight-knot-complement-as-t-2-x-i-with-boundary-id. -/
theorem gluing_one_cusp :
    gluing.vertexMap (0, 1) 0 = 2 ∧ gluing.vertexMap (0, 0) 1 = 2 ∧
    gluing.vertexMap (0, 3) 1 = 3 ∧ gluing.vertexMap (0, 0) 3 = 3 ∧
    gluing.vertexMap (0, 2) 3 = 0 ∧ gluing.vertexMap (0, 1) 2 = 0 ∧
    gluing.vertexMap (0, 0) 2 = 1 ∧ gluing.vertexMap (0, 2) 0 = 1 := by
  decide

/-- The face `j` of tetrahedron `0` is glued by `σⱼ`, and the faces of tetrahedron `1` by the
inverse maps. -/
theorem gluing_vertexMap :
    (∀ j, gluing.vertexMap (0, j) = gluingPerm j) ∧
      ∀ j, gluing.vertexMap (gluing.partner (0, j)) = (gluingPerm j)⁻¹ := by
  decide

/-- Every face is glued to a face of the other tetrahedron, and every gluing map reverses the
orientation, so that the glued space is orientable. -/
theorem gluing_partner_fst_ne_and_sign :
    (∀ f, (gluing.partner f).1 ≠ f.1) ∧ ∀ f, Equiv.Perm.sign (gluing.vertexMap f) = -1 := by
  decide

/-- One step of a face gluing on vertices: if the vertex `a` lies on the face opposite `b`, it is
the vertex `σ(a)` of the tetrahedron glued along that face. -/
private lemma gluing_vertex_step (t : Fin 2) (a b : Fin 4) (hab : a ≠ b) :
    gluing.vertex t a = gluing.vertex (gluing.partner (t, b)).1 (gluing.vertexMap (t, b) a) :=
  Quot.sound ⟨b, Pi.single_eq_of_ne hab.symm _, rfl, fun c => by
    change (Pi.single (gluing.vertexMap (t, b) a) (1 : ℝ) : Fin 4 → ℝ) (gluing.vertexMap (t, b) c) =
      (Pi.single a (1 : ℝ) : Fin 4 → ℝ) c
    rw [Pi.single_apply, Pi.single_apply]
    simp only [EmbeddingLike.apply_eq_iff_eq]⟩

/-- One cusp: in the space glued from the two tetrahedra all eight vertices are one point. -/
theorem gluing_vertex_eq (t : Fin 2) (a : Fin 4) : gluing.vertex t a = gluing.vertex 0 0 := by
  have h1 : gluing.vertex 0 0 = gluing.vertex 1 2 := gluing_vertex_step 0 0 1 (by decide)
  have h2 : gluing.vertex 0 1 = gluing.vertex 1 2 := gluing_vertex_step 0 1 0 (by decide)
  have h3 : gluing.vertex 0 1 = gluing.vertex 1 3 := gluing_vertex_step 0 1 3 (by decide)
  have h4 : gluing.vertex 0 3 = gluing.vertex 1 3 := gluing_vertex_step 0 3 0 (by decide)
  have h5 : gluing.vertex 0 3 = gluing.vertex 1 0 := gluing_vertex_step 0 3 2 (by decide)
  have h6 : gluing.vertex 0 2 = gluing.vertex 1 0 := gluing_vertex_step 0 2 1 (by decide)
  have h7 : gluing.vertex 0 2 = gluing.vertex 1 1 := gluing_vertex_step 0 2 0 (by decide)
  fin_cases t <;> fin_cases a
  · rfl
  · exact h2.trans h1.symm
  · exact h6.trans (h5.symm.trans (h4.trans (h3.symm.trans (h2.trans h1.symm))))
  · exact h4.trans (h3.symm.trans (h2.trans h1.symm))
  · exact h5.symm.trans (h4.trans (h3.symm.trans (h2.trans h1.symm)))
  · exact h7.symm.trans (h6.trans (h5.symm.trans (h4.trans (h3.symm.trans (h2.trans h1.symm)))))
  · exact h1.symm
  · exact h3.symm.trans (h2.trans h1.symm)

/-- The first cohomology of the glued complex (with its single vertex) vanishes for every
coefficient group: a function `c t a b` on the oriented edges of the two tetrahedra that is
additive on each tetrahedron and compatible with the four face gluings is zero. This tells the
figure-eight gluing from its sister `m003`, which has one cusp, odd face maps and two edges of
valence `6` as well, but a non-zero class with coefficients `ℤ/5`. -/
theorem gluing_cocycle_eq_zero {A : Type*} [AddCommGroup A] (c : Fin 2 → Fin 4 → Fin 4 → A)
    (hadd : ∀ t a b d, c t a b + c t b d = c t a d)
    (hglue : ∀ (t : Fin 2) (j a b : Fin 4), a ≠ j → b ≠ j →
      c (gluing.partner (t, j)).1 (gluing.vertexMap (t, j) a) (gluing.vertexMap (t, j) b) =
        c t a b) :
    ∀ t a b, c t a b = 0 := by
  have hself : ∀ t a, c t a a = 0 := fun t a => by simpa using hadd t a a a
  have hanti : ∀ t a b, c t b a = -c t a b := fun t a b => by
    have h := hadd t b a b
    rw [hself] at h
    exact eq_neg_of_add_eq_zero_left h
  have g1 : c 1 2 1 = c 0 1 2 := hglue 0 0 1 2 (by decide) (by decide)
  have g2 : c 1 2 3 = c 0 1 3 := hglue 0 0 1 3 (by decide) (by decide)
  have g3 : c 1 1 3 = c 0 2 3 := hglue 0 0 2 3 (by decide) (by decide)
  have g4 : c 1 2 0 = c 0 0 2 := hglue 0 1 0 2 (by decide) (by decide)
  have g6 : c 1 0 3 = c 0 2 3 := hglue 0 1 2 3 (by decide) (by decide)
  have g7 : c 1 1 2 = c 0 0 1 := hglue 0 2 0 1 (by decide) (by decide)
  have g8 : c 1 1 0 = c 0 0 3 := hglue 0 2 0 3 (by decide) (by decide)
  have g9 : c 1 2 0 = c 0 1 3 := hglue 0 2 1 3 (by decide) (by decide)
  have g10 : c 1 1 3 = c 0 0 1 := hglue 0 3 0 1 (by decide) (by decide)
  have g11 : c 1 1 0 = c 0 0 2 := hglue 0 3 0 2 (by decide) (by decide)
  have h12 : c 0 1 2 = -c 0 0 1 := by rw [← g1, hanti 1 1 2, g7]
  have h23 : c 0 2 3 = c 0 0 1 := g3.symm.trans g10
  have h13 : c 0 1 3 = c 0 0 2 := g9.symm.trans g4
  have h03 : c 0 0 3 = c 0 0 2 := g8.symm.trans g11
  have e02 : c 0 0 2 = 0 := by
    have h := hadd 0 0 1 2
    rw [h12, add_neg_cancel] at h
    exact h.symm
  have e01 : c 0 0 1 = 0 := by
    have h := hadd 0 0 1 3
    rwa [h13, h03, e02, add_zero] at h
  have e03 : c 0 0 3 = 0 := h03.trans e02
  have e13 : c 0 1 3 = 0 := h13.trans e02
  have e12 : c 0 1 2 = 0 := by rw [h12, e01, neg_zero]
  have e23 : c 0 2 3 = 0 := h23.trans e01
  have key : ∀ t a b, a < b → c t a b = 0 := by
    intro t a b hab
    fin_cases t <;> fin_cases a <;> fin_cases b <;>
      first
      | exact absurd hab (by decide)
      | exact e01 | exact e02 | exact e03 | exact e12 | exact e13 | exact e23
      | exact (hanti 1 1 0 ▸ neg_eq_zero.mpr (g8.trans e03) : c 1 0 1 = 0)
      | exact (hanti 1 2 0 ▸ neg_eq_zero.mpr (g4.trans e02) : c 1 0 2 = 0)
      | exact g6.trans e23
      | exact g7.trans e01
      | exact g3.trans e23
      | exact g2.trans e13
  intro t a b
  rcases lt_trichotomy a b with h | rfl | h
  · exact key t a b h
  · exact hself t a
  · rw [hanti, key t b a h, neg_zero]

/-- The sister of the figure-eight gluing (the gluing of the manifold `m003`): the face `j` of
either tetrahedron is glued to the face `j` of the other one by the transposition `τⱼ`, where
`τ₀ = (2 3)`, `τ₁ = (0 2)`, `τ₂ = (1 3)` and `τ₃ = (0 1)`. -/
def sisterGluing : TetrahedralGluing (Fin 2) where
  partner f := (f.1 + 1, f.2)
  vertexMap f := ![Equiv.swap 2 3, Equiv.swap 0 2, Equiv.swap 1 3, Equiv.swap 0 1] f.2
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

/-- The sister gluing passes the first incidence test of the figure-eight gluing: every face is
glued to a face of the other tetrahedron, by a map of the same sign. -/
theorem sisterGluing_partner_fst_ne_and_sign :
    ∀ f, (sisterGluing.partner f).1 ≠ f.1 ∧
      Equiv.Perm.sign (sisterGluing.vertexMap f) = Equiv.Perm.sign (gluing.vertexMap f) := by
  decide

/-- The sister gluing has one cusp, as the figure-eight gluing has: its face gluings chain the
eight ideal vertices of the two tetrahedra into one closed cycle. -/
theorem sisterGluing_one_cusp :
    sisterGluing.vertexMap (0, 2) 0 = 0 ∧ sisterGluing.vertexMap (0, 3) 1 = 0 ∧
    sisterGluing.vertexMap (0, 0) 1 = 1 ∧ sisterGluing.vertexMap (0, 2) 3 = 1 ∧
    sisterGluing.vertexMap (0, 1) 3 = 3 ∧ sisterGluing.vertexMap (0, 0) 2 = 3 ∧
    sisterGluing.vertexMap (0, 3) 2 = 2 ∧ sisterGluing.vertexMap (0, 1) 0 = 2 := by
  decide

/-- The first edge class of the sister gluing has valence `6`, as for the figure-eight gluing:
the edge `{0, 1}` of the tetrahedron `0` is carried by the face gluings through six edges of the
two tetrahedra back to itself. -/
theorem sisterGluing_edge_class_one :
    ({0, 1} : Finset (Fin 4)).image (sisterGluing.vertexMap (0, 3)) = {0, 1} ∧
    ({0, 3} : Finset (Fin 4)).image (sisterGluing.vertexMap (0, 2)) = {0, 1} ∧
    ({0, 3} : Finset (Fin 4)).image (sisterGluing.vertexMap (0, 1)) = {2, 3} ∧
    ({2, 3} : Finset (Fin 4)).image (sisterGluing.vertexMap (0, 0)) = {2, 3} ∧
    ({2, 3} : Finset (Fin 4)).image (sisterGluing.vertexMap (0, 1)) = {0, 3} ∧
    ({0, 1} : Finset (Fin 4)).image (sisterGluing.vertexMap (0, 2)) = {0, 3} := by
  decide

/-- The second edge class of the sister gluing has valence `6`, as for the figure-eight gluing:
the edge `{0, 2}` of the tetrahedron `0` is carried by the face gluings through six edges of the
two tetrahedra back to itself. -/
theorem sisterGluing_edge_class_two :
    ({0, 2} : Finset (Fin 4)).image (sisterGluing.vertexMap (0, 1)) = {0, 2} ∧
    ({1, 2} : Finset (Fin 4)).image (sisterGluing.vertexMap (0, 3)) = {0, 2} ∧
    ({1, 2} : Finset (Fin 4)).image (sisterGluing.vertexMap (0, 0)) = {1, 3} ∧
    ({1, 3} : Finset (Fin 4)).image (sisterGluing.vertexMap (0, 2)) = {1, 3} ∧
    ({1, 3} : Finset (Fin 4)).image (sisterGluing.vertexMap (0, 0)) = {1, 2} ∧
    ({0, 2} : Finset (Fin 4)).image (sisterGluing.vertexMap (0, 3)) = {1, 2} := by
  decide

/-- The cocycles of a gluing of two tetrahedra with values in `A`: the functions on the oriented
edges of the two tetrahedra that are additive on each tetrahedron and compatible with the face
gluings. -/
def cocycles (g : TetrahedralGluing (Fin 2)) (A : Type*) [AddCommGroup A] :
    Set (Fin 2 → Fin 4 → Fin 4 → A) :=
  {c | (∀ t a b d, c t a b + c t b d = c t a d) ∧
    ∀ (t : Fin 2) (j a b : Fin 4), a ≠ j → b ≠ j →
      c (g.partner (t, j)).1 (g.vertexMap (t, j) a) (g.vertexMap (t, j) b) = c t a b}

/-- The figure-eight gluing has no cocycle but zero, for every coefficient group. -/
theorem cocycles_gluing (A : Type*) [AddCommGroup A] : cocycles gluing A = {0} := by
  ext c
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact funext fun t => funext fun a => funext fun b => gluing_cocycle_eq_zero c h.1 h.2 t a b
  · rw [Set.mem_singleton_iff.1 h]
    exact ⟨fun _ _ _ _ => add_zero _, fun _ _ _ _ _ _ => rfl⟩

/-- The sister gluing has a cocycle with values in `ℤ/5` that is not zero: the differences of
the vertex labels `0, 1, 3, 4` on the tetrahedron `0` and `0, 4, 2, 1` on the tetrahedron `1`. -/
theorem exists_mem_cocycles_sisterGluing :
    ∃ c ∈ cocycles sisterGluing (ZMod 5), c 0 0 1 = 1 := by
  refine ⟨fun t a b => (![![0, 1, 3, 4], ![0, 4, 2, 1]] : Fin 2 → Fin 4 → ZMod 5) t b -
    (![![0, 1, 3, 4], ![0, 4, 2, 1]] : Fin 2 → Fin 4 → ZMod 5) t a, ⟨fun t a b d => ?_, ?_⟩, ?_⟩
  · simp only []
    ring
  · decide
  · decide

/-- The cocycles with values in `ℤ/5` tell the figure-eight gluing from its sister. -/
theorem cocycles_gluing_ne_cocycles_sisterGluing :
    cocycles gluing (ZMod 5) ≠ cocycles sisterGluing (ZMod 5) := by
  intro h
  obtain ⟨c, hc, hc1⟩ := exists_mem_cocycles_sisterGluing
  rw [← h, cocycles_gluing, Set.mem_singleton_iff] at hc
  rw [hc] at hc1
  exact absurd hc1 (by decide)

/-- The figure-eight gluing is not isomorphic to its sister: an isomorphism of gluings carries
the non-zero cocycle of the sister to a cocycle of the figure-eight gluing. -/
theorem not_isIso_gluing_sisterGluing : ¬ gluing.IsIso sisterGluing := by
  rintro ⟨e, π, h⟩
  obtain ⟨c, ⟨hadd, hglue⟩, hc⟩ := exists_mem_cocycles_sisterGluing
  have h0 := gluing_cocycle_eq_zero (fun t a b => c (e t) (π t a) (π t b))
    (fun t a b d => hadd _ _ _ _)
    (fun t j a b ha hb => by
      obtain ⟨h₁, h₂⟩ := h (t, j)
      have h₃ := hglue (e t) (π t j) (π t a) (π t b) ((π t).injective.ne ha)
        ((π t).injective.ne hb)
      dsimp only at h₁ h₂
      rw [h₁, h₂] at h₃
      simpa using h₃)
  have h₄ := h0 (e.symm 0) ((π (e.symm 0)).symm 0) ((π (e.symm 0)).symm 1)
  simp only [Equiv.apply_symm_apply] at h₄
  rw [hc] at h₄
  exact absurd h₄ (by decide)

/-- The labelling `l` of the four face pairings of a gluing of two tetrahedra, by elements of an
abelian group, is a cocycle of the dual complex of the complement: its values add up to `0` along
every closed walk around an edge.  Such a walk starts at an edge `i₀ j₀` of the tetrahedron `0`,
leaves through a face `a₀` that contains this edge, comes back through the other face `b₀` at the
edge `i₁ j₁`, and so on; after three round trips it is back at `i₀ j₀`.  The values are added
with the sign `+` for leaving and `-` for coming back. -/
def IsEdgeWalkCocycle (g : TetrahedralGluing (Fin 2)) {A : Type*} [AddCommGroup A]
    (l : Fin 4 → A) : Prop :=
  ∀ i₀ j₀ : Fin 4, i₀ ≠ j₀ → ∀ a₀, a₀ ≠ i₀ → a₀ ≠ j₀ → ∀ b₀, b₀ ≠ a₀ →
    ∀ i₁, g.vertexMap (0, b₀) i₁ = g.vertexMap (0, a₀) i₀ →
    ∀ j₁, g.vertexMap (0, b₀) j₁ = g.vertexMap (0, a₀) j₀ →
    b₀ ≠ i₁ → b₀ ≠ j₁ → ∀ a₁, a₁ ≠ i₁ → a₁ ≠ j₁ → a₁ ≠ b₀ → ∀ b₁, b₁ ≠ a₁ →
    ∀ i₂, g.vertexMap (0, b₁) i₂ = g.vertexMap (0, a₁) i₁ →
    ∀ j₂, g.vertexMap (0, b₁) j₂ = g.vertexMap (0, a₁) j₁ →
    b₁ ≠ i₂ → b₁ ≠ j₂ → ∀ a₂, a₂ ≠ i₂ → a₂ ≠ j₂ → a₂ ≠ b₁ → ∀ b₂, b₂ ≠ a₂ → b₂ ≠ a₀ →
    g.vertexMap (0, b₂) i₀ = g.vertexMap (0, a₂) i₂ →
    g.vertexMap (0, b₂) j₀ = g.vertexMap (0, a₂) j₂ → b₂ ≠ i₀ → b₂ ≠ j₀ →
    l a₀ - l b₀ + l a₁ - l b₁ + l a₂ - l b₂ = 0

/-- **The first cohomology of the complement.**  The complement of the knot is the glued complex
without its vertex; it retracts onto the dual complex, which has a vertex for each tetrahedron,
an edge for each of the four face pairings and a two-cell for each of the two edges.  A cochain
labels the four face pairings by elements `l c` of an abelian group.  A closed walk around an
edge starts at an edge `i₀ j₀` of the tetrahedron `0`, leaves through a face `a₀` that contains
this edge, comes back through the other face `b₀` at the edge `i₁ j₁`, and so on; after three
round trips it is back at `i₀ j₀`.  The labelling is a cocycle when its values, with the sign
`+` for leaving and `-` for coming back, add up to `0` along every such walk, and this holds
exactly when the faces `1` and `2` have one label and the faces `0` and `3` have one label. -/
theorem gluing_complement_firstCohomology_cocycle_iff {A : Type*} [AddCommGroup A]
    (l : Fin 4 → A) : IsEdgeWalkCocycle gluing l ↔ l 2 = l 1 ∧ l 3 = l 0 := by
  unfold IsEdgeWalkCocycle
  constructor
  · intro h
    have hA := h 0 1 (by decide) 2 (by decide) (by decide) 0 (by decide) 2 (by decide) 1
      (by decide) (by decide) (by decide) 3 (by decide) (by decide) (by decide) 1 (by decide) 2
      (by decide) 3 (by decide) (by decide) (by decide) 0 (by decide) (by decide) (by decide) 3
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hB := h 0 2 (by decide) 1 (by decide) (by decide) 2 (by decide) 1 (by decide) 3
      (by decide) (by decide) (by decide) 0 (by decide) (by decide) (by decide) 1 (by decide) 0
      (by decide) 3 (by decide) (by decide) (by decide) 2 (by decide) (by decide) (by decide) 3
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    constructor
    · rw [← sub_eq_zero, ← hA]
      abel
    · rw [← sub_eq_zero, ← neg_eq_zero, ← hB]
      abel
  · rintro ⟨h21, h30⟩
    have D : ∀ i₀ j₀ : Fin 4, i₀ ≠ j₀ → ∀ a₀, a₀ ≠ i₀ → a₀ ≠ j₀ → ∀ b₀, b₀ ≠ a₀ →
        ∀ i₁, gluing.vertexMap (0, b₀) i₁ = gluing.vertexMap (0, a₀) i₀ →
        ∀ j₁, gluing.vertexMap (0, b₀) j₁ = gluing.vertexMap (0, a₀) j₀ →
        b₀ ≠ i₁ → b₀ ≠ j₁ → ∀ a₁, a₁ ≠ i₁ → a₁ ≠ j₁ → a₁ ≠ b₀ → ∀ b₁, b₁ ≠ a₁ →
        ∀ i₂, gluing.vertexMap (0, b₁) i₂ = gluing.vertexMap (0, a₁) i₁ →
        ∀ j₂, gluing.vertexMap (0, b₁) j₂ = gluing.vertexMap (0, a₁) j₁ →
        b₁ ≠ i₂ → b₁ ≠ j₂ → ∀ a₂, a₂ ≠ i₂ → a₂ ≠ j₂ → a₂ ≠ b₁ → ∀ b₂, b₂ ≠ a₂ → b₂ ≠ a₀ →
        gluing.vertexMap (0, b₂) i₀ = gluing.vertexMap (0, a₂) i₂ →
        gluing.vertexMap (0, b₂) j₀ = gluing.vertexMap (0, a₂) j₂ → b₂ ≠ i₀ → b₂ ≠ j₀ →
        (![0, 1, 1, 0] a₀ - ![0, 1, 1, 0] b₀ + ![0, 1, 1, 0] a₁ - ![0, 1, 1, 0] b₁ +
          ![0, 1, 1, 0] a₂ - ![0, 1, 1, 0] b₂ : ℤ) = 0 := by
      set_option synthInstance.maxSize 4096 in
      set_option synthInstance.maxHeartbeats 400000 in
      set_option maxRecDepth 100000 in
      decide
    have key : ∀ c : Fin 4, l c = l 0 + (![0, 1, 1, 0] c : ℤ) • (l 1 - l 0) := by
      intro c
      fin_cases c <;> simp [h21, h30]
    intro i₀ j₀ h1 a₀ h2 h3 b₀ h4 i₁ h5 j₁ h6 h7 h8 a₁ h9 h10 h11 b₁ h12 i₂ h13 j₂ h14 h15 h16 a₂
      h17 h18 h19 b₂ h20 h21' h22 h23 h24 h25
    have hD := D i₀ j₀ h1 a₀ h2 h3 b₀ h4 i₁ h5 j₁ h6 h7 h8 a₁ h9 h10 h11 b₁ h12 i₂ h13 j₂ h14 h15
      h16 a₂ h17 h18 h19 b₂ h20 h21' h22 h23 h24 h25
    have e : l a₀ - l b₀ + l a₁ - l b₁ + l a₂ - l b₂ =
        (![0, 1, 1, 0] a₀ - ![0, 1, 1, 0] b₀ + ![0, 1, 1, 0] a₁ - ![0, 1, 1, 0] b₁ +
          ![0, 1, 1, 0] a₂ - ![0, 1, 1, 0] b₂ : ℤ) • (l 1 - l 0) := by
      rw [key a₀, key b₀, key a₁, key b₁, key a₂, key b₂]
      module
    rw [e, hD, zero_smul]

/-- **The first homology of the complement of the figure-eight knot is `ℤ`.**  The coboundaries
of the dual complex are the constant labellings, since every face pairing leads from the
tetrahedron `0` to the tetrahedron `1`.  Every cocycle of the complement with values in an
abelian group `A` differs by a constant labelling from exactly one of the cocycles
`(0, b, b, 0)`: the first cohomology group with coefficients in `A` is `A` itself, for every `A`,
so that the first homology group is `ℤ`, as for every knot complement. -/
theorem gluing_complement_firstCohomology_existsUnique {A : Type*} [AddCommGroup A]
    (l : Fin 4 → A) (h : IsEdgeWalkCocycle gluing l) :
    ∃! b : A, ∃ a : A, ∀ c, l c = a + ![0, b, b, 0] c := by
  obtain ⟨h21, h30⟩ := (gluing_complement_firstCohomology_cocycle_iff l).1 h
  refine ⟨l 1 - l 0, ⟨l 0, fun c => ?_⟩, ?_⟩
  · fin_cases c <;> simp [h21, h30]
  · rintro b ⟨a, ha⟩
    have h0 := ha 0
    have h1 := ha 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_zero] at h0 h1
    rw [h1, h0]
    abel

/-- The complement of the sister gluing has another first cohomology: with coefficients in `ℤ/5`
the labelling `(0, 0, 3, 1)` of its face pairings adds up to `0` along every closed walk around
an edge, and it is not constant on the faces `1`, `2` or on the faces `0`, `3`, nor is it a
constant labelling plus a cocycle `(0, b, b, 0)`.  The first homology group of the sister is
`ℤ ⊕ ℤ/5`. -/
theorem sisterGluing_complement_firstCohomology_zmod_five :
    ∃ l : Fin 4 → ZMod 5,
      IsEdgeWalkCocycle sisterGluing l ∧ l 0 = 0 ∧ l 1 = 0 ∧ l 2 = 3 ∧ l 3 = 1 := by
  refine ⟨![0, 0, 3, 1], ?_, rfl, rfl, rfl, rfl⟩
  unfold IsEdgeWalkCocycle
  set_option synthInstance.maxSize 4096 in
  set_option synthInstance.maxHeartbeats 400000 in
  set_option maxRecDepth 100000 in
  decide

/-- The level `1/2`. -/
private def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

private lemma half_ne_one : half ≠ 1 := fun h => by
  have := congrArg Subtype.val h
  norm_num [half] at this

/-- A point of the corner `(0, 0)` whose largest coordinate is `μ 1`. -/
private def c₀ : CornerTriangle :=
  ⟨(0, 0, ![0, 1 / 2, 1 / 4, 1 / 4]), fun l => by fin_cases l <;> norm_num,
    by simp [Fin.sum_univ_four]; norm_num, by simp⟩

/-- Its flip partner in the corner `(0, 1)`. -/
private def c₁ : CornerTriangle :=
  ⟨(0, 1, ![1 / 2, 0, 1 / 4, 1 / 4]), fun l => by fin_cases l <;> norm_num,
    by simp [Fin.sum_univ_four]; norm_num, by simp⟩

private lemma flipRel_c₀_c₁ : FlipRel c₀ c₁ :=
  ⟨1, by decide, fun l => by fin_cases l <;> simp [c₀] <;> norm_num,
    Prod.ext rfl (Prod.ext rfl (funext fun l => by
      fin_cases l <;> simp [c₀, c₁, Equiv.swap_apply_def]))⟩

private lemma sideRel_not_interior {c d : CornerTriangle} (h : SideRel c d) :
    ¬(∀ l, l ≠ c.1.2.1 → 0 < c.1.2.2 l) ∧ ¬(∀ l, l ≠ d.1.2.1 → 0 < d.1.2.2 l) := by
  obtain ⟨-, j, hj, hμ, hd⟩ := h
  refine ⟨fun H => (H j hj).ne' hμ, fun H => ?_⟩
  have h1 : d.1.2.1 = gluing.vertexMap (c.1.1, j) c.1.2.1 := by rw [hd]
  have h2 : d.1.2.2 (gluing.vertexMap (c.1.1, j) j) = 0 := by rw [hd]; simpa using hμ
  exact (H _ (by rw [h1]; exact (gluing.vertexMap (c.1.1, j)).injective.ne hj)).ne' h2

open Classical in
/-- The corner of a point of `T² × [0, 1)` interior to its corner triangle. -/
private def interiorCorner (p : CornerTriangle × unitInterval) : Option (Fin 2 × Fin 4) :=
  if p.2 ≠ 1 ∧ ∀ l, l ≠ p.1.1.2.1 → 0 < p.1.1.2.2 l then some (p.1.1.1, p.1.1.2.1) else none

/-- The hexagon flips are made at the top `T² × {1}` and only there: `c₀` and its flip partner
`c₁` are identified at level `1` (the image of the spine) and not at level `1/2` (the image of
the cusp torus).
Catalogue: qt-con-the-figure-eight-knot-complement-as-t-2-x-i-with-boundary-id. -/
theorem torusProductModel_flip_top :
    spineInclusion (Quot.mk _ c₀) = spineInclusion (Quot.mk _ c₁) ∧
      peripheralTorus (Quot.mk _ c₀) ≠ peripheralTorus (Quot.mk _ c₁) := by
  refine ⟨Quot.sound (Or.inr ⟨flipRel_c₀_c₁, rfl, rfl⟩), fun h => ?_⟩
  have h' := congrArg (Quot.lift interiorCorner (by
    rintro p q (⟨h, -⟩ | ⟨-, hp, hq⟩)
    · obtain ⟨h1, h2⟩ := sideRel_not_interior h
      simp only [interiorCorner, h1, h2, and_false, if_false]
    · simp only [interiorCorner, hp, hq, ne_eq, not_true_eq_false, false_and, if_false])) h
  change interiorCorner (c₀, half) = interiorCorner (c₁, half) at h'
  rw [interiorCorner, if_pos ⟨half_ne_one, fun l hl => by
      fin_cases l <;> simp [c₀] at hl ⊢⟩, interiorCorner,
    if_pos ⟨half_ne_one, fun l hl => by fin_cases l <;> simp [c₁] at hl ⊢⟩] at h'
  have := congrArg Prod.snd (Option.some.inj h')
  exact absurd this (by simp [c₀, c₁])

/-- A point of face `0` of tetrahedron `0` (corner `(0, 1)`, spine point `(0, 3, 1, 3)/7`). -/
private def e₀ : CornerTriangle :=
  ⟨(0, 1, ![0, 0, 1 / 4, 3 / 4]), fun l => by fin_cases l <;> norm_num,
    by simp [Fin.sum_univ_four]; norm_num, by simp⟩

/-- Its image under `σ₀ = (1 2)` (corner `(1, 2)`, spine point `(0, 1, 3, 3)/7`). -/
private def e₁ : CornerTriangle :=
  ⟨(1, 2, ![0, 1 / 4, 0, 3 / 4]), fun l => by fin_cases l <;> norm_num,
    by simp [Fin.sum_univ_four]; norm_num, by simp⟩

/-- In the spine, the point `(0, 3, 1, 3)/7` of face `0` of tetrahedron `0` is the point
`(0, 1, 3, 3)/7` of face `0` of tetrahedron `1` (the gluing `σ₀ = (1 2)`).
Catalogue: qt-con-spine-of-the-figure-eight-knot-complement. -/
theorem spine_face_gluing : spineInclusion (Quot.mk _ e₀) = spineInclusion (Quot.mk _ e₁) :=
  congrArg spineInclusion (Quot.sound (Or.inl ⟨rfl, 0, by decide, by simp [e₀], Prod.ext rfl
    (Prod.ext (by decide)
      (funext fun l => by fin_cases l <;> simp [e₀, e₁, gluing, gluingPerm]))⟩))


open Classical in
/-- For a spine point interior to its tetrahedron: the tetrahedron and the set of indices of the
largest barycentric coordinates. -/
private def topVertices (c : CornerTriangle) : Option (Fin 2 × Set (Fin 4)) :=
  if ∀ l, l ≠ c.1.2.1 → 0 < c.1.2.2 l then
    some (c.1.1, {l | l = c.1.2.1 ∨ ∀ l', c.1.2.2 l' ≤ c.1.2.2 l}) else none

private lemma topVertices_flip {c d : CornerTriangle} (h : FlipRel c d) :
    topVertices c = topVertices d := by
  revert h
  obtain ⟨⟨k, i, μ⟩, -, -, -⟩ := c
  obtain ⟨⟨k', i', μ'⟩, -, -, -⟩ := d
  rintro ⟨j, hj, hmax, hd⟩
  simp only [Prod.mk.injEq] at hd hj hmax
  obtain ⟨rfl, rfl, rfl⟩ := hd
  have hs : ∀ l, l ≠ i → l ≠ i' → Equiv.swap i i' l = l := fun l h1 h2 =>
    Equiv.swap_apply_of_ne_of_ne h1 h2
  by_cases hI : ∀ l, l ≠ i → 0 < μ l
  · have hI' : ∀ l, l ≠ i' → 0 < (μ ∘ Equiv.swap i i') l := fun l hl => by
      by_cases li : l = i
      · subst li; simpa using hI i' hj
      · simpa [hs l li hl] using hI l li
    simp only [topVertices, if_pos hI, if_pos hI']
    congr 2
    ext l
    simp only [Set.mem_ofPred_eq, Function.comp_apply]
    have hre : (∀ l', μ (Equiv.swap i i' l') ≤ μ (Equiv.swap i i' l)) ↔
        ∀ l', μ l' ≤ μ (Equiv.swap i i' l) :=
      ⟨fun H l' => by simpa using H (Equiv.swap i i' l'), fun H l' => H _⟩
    rw [hre]
    by_cases li : l = i
    · subst li; simp [hmax]
    · by_cases lj : l = i'
      · subst lj; simp [hmax]
      · simp [li, lj, hs l li lj]
  · have hI' : ¬∀ l, l ≠ i' → 0 < (μ ∘ Equiv.swap i i') l := fun H => hI fun l hl => by
      by_cases lj : l = i'
      · subst lj; simpa using H i (Ne.symm hj)
      · simpa [hs l hl lj] using H l lj
    simp only [topVertices, if_neg hI, if_neg hI']

/-- The level of a point of the model. -/
private def level : TorusProductModel → unitInterval :=
  Quot.lift Prod.snd (by rintro p q (⟨-, h⟩ | ⟨-, hp, hq⟩); exacts [h, hp.trans hq.symm])

/-- The spine is the top level `T² × {1}` of the model. -/
theorem spineInclusion_level (y : Spine) : level (spineInclusion y) = 1 := by
  induction y using Quot.ind
  rfl

open Classical in
/-- The point of the spine at a point of the top `T² × {1}`; `none` below the top. -/
private def atTop : TorusProductModel → Option Spine :=
  Quot.lift (fun p => if p.2 = 1 then some (Quot.mk _ p.1) else none) (by
    rintro p q (⟨h, hs⟩ | ⟨h, hp, hq⟩)
    · simp only [hs]
      split_ifs
      · exact congrArg some (Quot.sound (Or.inl h))
      · rfl
    · simp only [hp, hq, if_true]
      exact congrArg some (Quot.sound (Or.inr h)))

/-- The spine is embedded as a set: the gluings of the model at the level `1` are exactly the
side gluings and the flips, which are already made in the spine. -/
theorem spineInclusion_injective : Function.Injective spineInclusion := by
  intro x y h
  induction x using Quot.ind
  induction y using Quot.ind
  have h' := congrArg atTop h
  change (if (1 : unitInterval) = 1 then some _ else none) =
    (if (1 : unitInterval) = 1 then some _ else none) at h'
  rw [if_pos rfl, if_pos rfl] at h'
  exact Option.some.inj h'

/-- A point of the corner `(0, 0)` whose largest coordinate is `μ 2`, not `μ 1`. -/
private def f₀ : CornerTriangle :=
  ⟨(0, 0, ![0, 1 / 4, 1 / 2, 1 / 4]), fun l => by fin_cases l <;> norm_num,
    by simp [Fin.sum_univ_four]; norm_num, by simp⟩

/-- Its would-be flip partner in the corner `(0, 1)` across the non-maximal coordinate `μ 1`. -/
private def f₁ : CornerTriangle :=
  ⟨(0, 1, ![1 / 4, 0, 1 / 2, 1 / 4]), fun l => by fin_cases l <;> norm_num,
    by simp [Fin.sum_univ_four]; norm_num, by simp⟩

/-- `f₀` and `f₁` are different points of the spine (they are the spine points
`(2, 1, 2, 1)/6` and `(1, 2, 2, 1)/6`).
Catalogue: qt-con-spine-of-the-figure-eight-knot-complement. -/
theorem spine_no_flip_off_maximum :
    spineInclusion (Quot.mk _ f₀) ≠ spineInclusion (Quot.mk _ f₁) := by
  intro h
  have h := spineInclusion_injective h
  have h' := congrArg (Quot.lift topVertices (by
    rintro c d (h | h)
    · obtain ⟨h1, h2⟩ := sideRel_not_interior h
      simp only [topVertices, if_neg h1, if_neg h2]
    · exact topVertices_flip h)) h
  change topVertices f₀ = topVertices f₁ at h'
  rw [topVertices, if_pos fun l hl => by fin_cases l <;> simp [f₀] at hl ⊢,
    topVertices, if_pos fun l hl => by fin_cases l <;> simp [f₁] at hl ⊢] at h'
  have hmem : (0 : Fin 4) ∈ {l | l = f₁.1.2.1 ∨ ∀ l', f₁.1.2.2 l' ≤ f₁.1.2.2 l} := by
    have hs := congrArg Prod.snd (Option.some.inj h')
    simp only at hs
    rw [← hs]
    exact Or.inl rfl
  rcases hmem with h0 | h0
  · exact absurd h0 (by simp [f₁])
  · have := h0 2
    change (1 / 2 : ℝ) ≤ 1 / 4 at this
    norm_num at this

/-- A point of the corner `(0, 0)` at which the coordinates `μ 1` and `μ 2` tie for the largest:
a point of an edge of a hexagon. -/
private def t₀ : CornerTriangle :=
  ⟨(0, 0, ![0, 2 / 5, 2 / 5, 1 / 5]), fun l => by fin_cases l <;> norm_num,
    by simp [Fin.sum_univ_four]; norm_num, by simp⟩

/-- Its flip partner in the corner `(0, 1)`. -/
private def t₁ : CornerTriangle :=
  ⟨(0, 1, ![2 / 5, 0, 2 / 5, 1 / 5]), fun l => by fin_cases l <;> norm_num,
    by simp [Fin.sum_univ_four]; norm_num, by simp⟩

/-- Its flip partner in the corner `(0, 2)`. -/
private def t₂ : CornerTriangle :=
  ⟨(0, 2, ![2 / 5, 2 / 5, 0, 1 / 5]), fun l => by fin_cases l <;> norm_num,
    by simp [Fin.sum_univ_four]; norm_num, by simp⟩

/-- On an edge of a hexagon, where two coordinates tie for the largest, the flip is made across
each of them: the point `(0, 2/5, 2/5, 1/5)` of the corner `0` is one point of the spine with
both of its partners in the corners `1` and `2` (the three are the point `(2, 2, 2, 1)/7`
of the tetrahedron, seen from the corners `0`, `1` and `2`). -/
theorem spine_flip_tie :
    spineInclusion (Quot.mk _ t₀) = spineInclusion (Quot.mk _ t₁) ∧
      spineInclusion (Quot.mk _ t₀) = spineInclusion (Quot.mk _ t₂) :=
  ⟨congrArg spineInclusion (Quot.sound (Or.inr ⟨1, by decide,
      fun l => by fin_cases l <;> simp [t₀] <;> norm_num,
      Prod.ext rfl (Prod.ext rfl (funext fun l => by
        fin_cases l <;> simp [t₀, t₁, Equiv.swap_apply_def]))⟩)),
    congrArg spineInclusion (Quot.sound (Or.inr ⟨2, by decide,
      fun l => by fin_cases l <;> simp [t₀] <;> norm_num,
      Prod.ext rfl (Prod.ext rfl (funext fun l => by
        fin_cases l <;> simp [t₀, t₂, Equiv.swap_apply_def]))⟩))⟩

/-- The centre of the corner triangle at the corner `i` of the tetrahedron `t`. -/
private def centre (t : Fin 2) (i : Fin 4) : CornerTriangle :=
  ⟨(t, i, fun l => if l = i then 0 else 1 / 3), fun l => by
    change (0 : ℝ) ≤ if l = i then 0 else 1 / 3
    split_ifs <;> norm_num,
    by fin_cases i <;> simp [Fin.sum_univ_four] <;> norm_num, if_pos rfl⟩

/-- The spine has two vertices, the centres of the two tetrahedra: the centres of the four corner
triangles of one tetrahedron are one point of the spine (the point `(1, 1, 1, 1)/4`, where
all four coordinates tie), and the two tetrahedra give different points. -/
theorem spine_two_vertices :
    (∀ t i j, spineInclusion (Quot.mk _ (centre t i)) = spineInclusion (Quot.mk _ (centre t j))) ∧
      spineInclusion (Quot.mk _ (centre 0 0)) ≠ spineInclusion (Quot.mk _ (centre 1 0)) := by
  refine ⟨fun t i j => ?_, fun h => ?_⟩
  · rcases eq_or_ne j i with rfl | hji
    · rfl
    · refine congrArg spineInclusion (Quot.sound (Or.inr ⟨j, hji, fun l => ?_, ?_⟩))
      · change (if l = i then (0 : ℝ) else 1 / 3) ≤ if j = i then 0 else 1 / 3
        rw [if_neg hji]
        split_ifs <;> norm_num
      · refine Prod.ext rfl (Prod.ext rfl (funext fun l => ?_))
        change (if l = j then (0 : ℝ) else 1 / 3) = if Equiv.swap i j l = i then 0 else 1 / 3
        by_cases hl : l = j
        · rw [if_pos hl, if_pos (by rw [hl, Equiv.swap_apply_right])]
        · rw [if_neg hl, if_neg (by rwa [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left])]
  · have h := spineInclusion_injective h
    have h' := congrArg (Quot.lift (fun c => (topVertices c).map Prod.fst) (by
      rintro c d (h | h)
      · obtain ⟨h1, h2⟩ := sideRel_not_interior h
        simp only [topVertices, if_neg h1, if_neg h2]
      · rw [topVertices_flip h])) h
    change (topVertices (centre 0 0)).map Prod.fst = (topVertices (centre 1 0)).map Prod.fst at h'
    rw [topVertices, if_pos fun l hl => by
        change (0 : ℝ) < if l = 0 then 0 else 1 / 3
        rw [if_neg (show ¬l = 0 from hl)]; norm_num,
      topVertices, if_pos fun l hl => by
        change (0 : ℝ) < if l = 0 then 0 else 1 / 3
        rw [if_neg (show ¬l = 0 from hl)]; norm_num] at h'
    exact absurd (Option.some.inj h') (by decide)

/-- `S₁` is the level `T² × {1/2}`.
Catalogue: qt-con-six-incompressible-and-incompressible-surfaces-in-the-figure. -/
theorem peripheralTorus_level (x : CuspTorus) : level (peripheralTorus x) = half := by
  induction x using Quot.ind
  rfl

/-- `S₁` misses the spine (so it is not the top level `T² × {1}`).
Catalogue: qt-con-six-incompressible-and-incompressible-surfaces-in-the-figure. -/
theorem peripheralTorus_ne_spineInclusion (x : CuspTorus) (y : Spine) :
    peripheralTorus x ≠ spineInclusion y := by
  intro h
  have h' := congrArg level h
  rw [peripheralTorus_level] at h'
  induction y using Quot.ind
  exact half_ne_one h'

open Classical in
/-- The point of the cusp torus under a point of `T² × [0, 1)`; `none` on the top `T² × {1}`. -/
private def belowTop : TorusProductModel → Option CuspTorus :=
  Quot.lift (fun p => if p.2 = 1 then none else some (Quot.mk _ p.1)) (by
    rintro p q (⟨h, hs⟩ | ⟨-, hp, hq⟩)
    · simp only [hs]
      split_ifs
      · rfl
      · exact congrArg some (Quot.sound h)
    · simp only [hp, hq, if_true])

/-- `S₁` is embedded as a set: distinct points of the cusp torus go to distinct points of the
level `T² × {1/2}` (the side gluings keep the level and the flips act only at level `1`).
Catalogue: qt-con-six-incompressible-and-incompressible-surfaces-in-the-figure. -/
theorem peripheralTorus_injective : Function.Injective peripheralTorus := by
  intro x y h
  induction x using Quot.ind
  induction y using Quot.ind
  have h' := congrArg belowTop h
  change (if half = 1 then none else some _) = (if half = 1 then none else some _) at h'
  rw [if_neg half_ne_one, if_neg half_ne_one] at h'
  exact Option.some.inj h'

/-- The collar of the boundary torus: the point of the model over a point of the cusp torus, at a
level below the top. -/
private def collar (x : CuspTorus × {s : unitInterval // s ≠ 1}) : TorusProductModel :=
  Quot.lift (fun c : CornerTriangle => (Quot.mk _ (c, x.2.1) : TorusProductModel))
    (fun _ _ h => Quot.sound (Or.inl ⟨h, rfl⟩)) x.1

/-- Removing the spine from the model leaves the cusp torus times `[0, 1)`, as a set: the collar
map from `CuspTorus × [0, 1)` is injective, and its image is the complement of the spine. -/
theorem range_collar :
    Function.Injective collar ∧ Set.range collar = (Set.range spineInclusion)ᶜ := by
  have hlevel : ∀ x, level (collar x) = x.2.1 := by
    rintro ⟨x, s⟩
    induction x using Quot.ind
    rfl
  have hbelow : ∀ x, belowTop (collar x) = some x.1 := by
    rintro ⟨x, s, hs⟩
    induction x using Quot.ind
    exact if_neg hs
  refine ⟨fun x y h => Prod.ext (Option.some.inj ((hbelow x).symm.trans
      ((congrArg belowTop h).trans (hbelow y))))
      (Subtype.ext ((hlevel x).symm.trans ((congrArg level h).trans (hlevel y)))), ?_⟩
  ext p
  constructor
  · rintro ⟨x, rfl⟩ ⟨y, hy⟩
    have h := congrArg level hy
    rw [spineInclusion_level, hlevel] at h
    exact x.2.2 h.symm
  · intro hp
    induction p using Quot.ind with
    | mk p =>
      obtain ⟨c, s⟩ := p
      by_cases hs : s = 1
      · exact absurd ⟨Quot.mk _ c, by rw [hs]; rfl⟩ hp
      · exact ⟨(Quot.mk _ c, ⟨s, hs⟩), rfl⟩

/-- The cusp torus and the model are compact: the eight corner triangles are closed and bounded
in `ℝ⁴`. -/
theorem compactSpace_cuspTorus_model : CompactSpace CuspTorus ∧ CompactSpace TorusProductModel := by
  have h1 : IsClosed {c : Fin 2 × Fin 4 × (Fin 4 → ℝ) | ∀ l, 0 ≤ c.2.2 l} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun l => isClosed_le continuous_const (by fun_prop)
  have h2 : IsClosed {c : Fin 2 × Fin 4 × (Fin 4 → ℝ) | ∑ l, c.2.2 l = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have h3 : IsClosed {c : Fin 2 × Fin 4 × (Fin 4 → ℝ) | c.2.2 c.2.1 = 0} := by
    have h : {c : Fin 2 × Fin 4 × (Fin 4 → ℝ) | c.2.2 c.2.1 = 0} =
        ⋃ i : Fin 4, {c | c.2.1 = i} ∩ {c | c.2.2 i = 0} := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨i, hi, h⟩ => hi ▸ h⟩
    rw [h]
    exact isClosed_iUnion_of_finite fun i =>
      (isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_eq (by fun_prop) continuous_const)
  have : CompactSpace CornerTriangle := by
    refine isCompact_iff_compactSpace.1 (IsCompact.of_isClosed_subset
      (isCompact_univ.prod (isCompact_univ.prod
        (isCompact_univ_pi fun _ : Fin 4 => isCompact_Icc (a := (0 : ℝ)) (b := 1))))
      (h1.inter (h2.inter h3)) ?_)
    rintro c ⟨h0, h1, -⟩
    refine ⟨Set.mem_univ _, Set.mem_univ _, fun l _ => ⟨h0 l, ?_⟩⟩
    rw [← h1]
    exact Finset.single_le_sum (fun l' _ => h0 l') (Finset.mem_univ l)
  exact ⟨Quot.compactSpace, Quot.compactSpace⟩

/-- The vertex `l` of the corner triangle at the ideal vertex `i` of the tetrahedron `t`. -/
private def cornerVertex (t : Fin 2) (i l : Fin 4) (h : l ≠ i := by decide) : CornerTriangle :=
  ⟨(t, i, Pi.single l 1), fun x => by
    change 0 ≤ (Pi.single l (1 : ℝ) : Fin 4 → ℝ) x
    rw [Pi.single_apply]; split_ifs <;> norm_num, by simp, by simp [h.symm]⟩

/-- The side gluing along the face `j` of tetrahedron `0` carries the vertex `l` of the corner
at `i` to the vertex `σⱼ(l)` of the corner at `σⱼ(i)` of tetrahedron `1`. -/
private lemma sideRel_cornerVertex {i l : Fin 4} (j : Fin 4) (hli : l ≠ i) (hji : j ≠ i)
    (hjl : j ≠ l) {i' l' : Fin 4} (hl' : l' ≠ i') (hi : gluing.vertexMap (0, j) i = i')
    (hl : gluing.vertexMap (0, j) l = l') :
    SideRel (cornerVertex 0 i l hli) (cornerVertex 1 i' l' hl') := by
  subst hi hl
  refine ⟨rfl, j, hji, by simp [cornerVertex, hjl],
    Prod.ext rfl (Prod.ext rfl (funext fun x => ?_))⟩
  simp [cornerVertex, Pi.single_apply, Equiv.symm_apply_eq]

/-- The class, one of four, of the vertex `l` of the corner triangle at the corner `i` of the
tetrahedron `t` (the entries with `l = i` are not used). -/
private def vertexLabel : Fin 2 → Fin 4 → Fin 4 → Fin 4 :=
  ![![![0, 0, 1, 1], ![2, 0, 2, 1], ![3, 0, 0, 0], ![3, 3, 2, 0]],
    ![![0, 3, 3, 0], ![1, 0, 0, 0], ![1, 2, 0, 1], ![2, 2, 3, 0]]]

/-- The face gluings respect the labels. -/
private lemma vertexLabel_gluing : ∀ i l j : Fin 4, l ≠ i → j ≠ i → j ≠ l →
    vertexLabel (gluing.partner (0, j)).1 (gluing.vertexMap (0, j) i)
      (gluing.vertexMap (0, j) l) = vertexLabel 0 i l := by
  decide

/-- The labels of a point of a corner triangle: the label of the vertex if it is one, and no
label otherwise. -/
private def vertexLabels (c : CornerTriangle) : Set (Fin 4) :=
  {k | ∃ l, l ≠ c.1.2.1 ∧ c.1.2.2 = Pi.single l 1 ∧ vertexLabel c.1.1 c.1.2.1 l = k}

private lemma vertexLabels_sideRel {c d : CornerTriangle} (h : SideRel c d) :
    vertexLabels c = vertexLabels d := by
  revert h
  obtain ⟨⟨t, i, μ⟩, -, -, -⟩ := c
  obtain ⟨⟨t', i', μ'⟩, -, -, -⟩ := d
  rintro ⟨h0, j, hj, hμ, hd⟩
  simp only [Prod.mk.injEq] at hd h0 hj hμ
  obtain ⟨rfl, rfl, rfl⟩ := hd
  subst h0
  ext k
  simp only [vertexLabels, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨l, hl, rfl, rfl⟩
    have hjl : j ≠ l := fun e => by rw [e, Pi.single_eq_same] at hμ; exact one_ne_zero hμ
    exact ⟨gluing.vertexMap (0, j) l, (gluing.vertexMap (0, j)).injective.ne hl,
      funext fun x => by simp [Pi.single_apply, Equiv.symm_apply_eq],
      vertexLabel_gluing i l j hl hj hjl⟩
  · rintro ⟨l', hl', hμ', rfl⟩
    have hμ2 : μ = Pi.single ((gluing.vertexMap (0, j)).symm l') 1 := funext fun x => by
      have h1 := congrFun hμ' (gluing.vertexMap (0, j) x)
      simpa [Pi.single_apply, Equiv.eq_symm_apply] using h1
    subst hμ2
    have hl : (gluing.vertexMap (0, j)).symm l' ≠ i := fun e => hl' (by rw [← e]; simp)
    have hjl : j ≠ (gluing.vertexMap (0, j)).symm l' := fun e => by
      rw [← e, Pi.single_eq_same] at hμ; exact one_ne_zero hμ
    refine ⟨_, hl, rfl, ?_⟩
    rw [← vertexLabel_gluing i _ j hl hj hjl, Equiv.apply_symm_apply]

private lemma vertexLabels_cornerVertex (t : Fin 2) (i l : Fin 4) (h : l ≠ i) :
    vertexLabels (cornerVertex t i l h) = {vertexLabel t i l} := by
  ext k
  simp only [vertexLabels, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨l', -, he, rfl⟩
    have h1 := congrFun he l
    change (Pi.single l (1 : ℝ) : Fin 4 → ℝ) l = (Pi.single l' (1 : ℝ) : Fin 4 → ℝ) l at h1
    rw [Pi.single_eq_same, Pi.single_apply] at h1
    split_ifs at h1 with hll
    · subst hll; rfl
    · exact absurd h1 one_ne_zero
  · rintro rfl
    exact ⟨l, h, rfl, rfl⟩

/-- Representatives of the four vertices of the triangulated cusp torus. -/
private def vertexRep : Fin 4 → CornerTriangle :=
  ![cornerVertex 0 0 1, cornerVertex 0 0 2, cornerVertex 0 1 0, cornerVertex 0 2 0]

/-- The vertex `l` of the corner triangle at the corner `i` of the tetrahedron `t`, as a point
of the cusp torus. -/
private def cuspVertex (t : Fin 2) (i l : Fin 4) (h : l ≠ i := by decide) : CuspTorus :=
  Quot.mk _ (cornerVertex t i l h)

/-- One side gluing on vertices. -/
private lemma cuspVertex_step {i l : Fin 4} (j : Fin 4) {i' l' : Fin 4}
    (hli : l ≠ i := by decide) (hji : j ≠ i := by decide) (hjl : j ≠ l := by decide)
    (hl' : l' ≠ i' := by decide) (hi : gluing.vertexMap (0, j) i = i' := by decide)
    (hl : gluing.vertexMap (0, j) l = l' := by decide) :
    cuspVertex 0 i l hli = cuspVertex 1 i' l' hl' :=
  Quot.sound (sideRel_cornerVertex j hli hji hjl hl' hi hl)

/-- Every vertex of the eight corner triangles is one of four points of `CuspTorus`, by chains
of side gluings (each of the four classes has six corners). -/
private lemma cuspVertex_eq : ∀ t i l (h : l ≠ i),
    cuspVertex t i l h = Quot.mk _ (vertexRep (vertexLabel t i l)) := by
  have e001 : cuspVertex 0 0 1 = cuspVertex 0 0 1 := rfl
  have e112 : cuspVertex 1 1 2 = cuspVertex 0 0 1 :=
    (cuspVertex_step 2 : cuspVertex 0 0 1 = cuspVertex 1 1 2).symm.trans e001
  have e113 : cuspVertex 1 1 3 = cuspVertex 0 0 1 :=
    (cuspVertex_step 3 : cuspVertex 0 0 1 = cuspVertex 1 1 3).symm.trans e001
  have e021 : cuspVertex 0 2 1 = cuspVertex 0 0 1 :=
    (cuspVertex_step 0 : cuspVertex 0 2 1 = cuspVertex 1 1 2).trans e112
  have e023 : cuspVertex 0 2 3 = cuspVertex 0 0 1 :=
    (cuspVertex_step 0 : cuspVertex 0 2 3 = cuspVertex 1 1 3).trans e113
  have e103 : cuspVertex 1 0 3 = cuspVertex 0 0 1 :=
    (cuspVertex_step 3 : cuspVertex 0 2 1 = cuspVertex 1 0 3).symm.trans e021
  have e002 : cuspVertex 0 0 2 = cuspVertex 0 0 2 := rfl
  have e120 : cuspVertex 1 2 0 = cuspVertex 0 0 2 :=
    (cuspVertex_step 1 : cuspVertex 0 0 2 = cuspVertex 1 2 0).symm.trans e002
  have e110 : cuspVertex 1 1 0 = cuspVertex 0 0 2 :=
    (cuspVertex_step 3 : cuspVertex 0 0 2 = cuspVertex 1 1 0).symm.trans e002
  have e013 : cuspVertex 0 1 3 = cuspVertex 0 0 2 :=
    (cuspVertex_step 2 : cuspVertex 0 1 3 = cuspVertex 1 2 0).trans e120
  have e003 : cuspVertex 0 0 3 = cuspVertex 0 0 2 :=
    (cuspVertex_step 2 : cuspVertex 0 0 3 = cuspVertex 1 1 0).trans e110
  have e123 : cuspVertex 1 2 3 = cuspVertex 0 0 2 :=
    (cuspVertex_step 0 : cuspVertex 0 1 3 = cuspVertex 1 2 3).symm.trans e013
  have e010 : cuspVertex 0 1 0 = cuspVertex 0 1 0 := rfl
  have e121 : cuspVertex 1 2 1 = cuspVertex 0 1 0 :=
    (cuspVertex_step 2 : cuspVertex 0 1 0 = cuspVertex 1 2 1).symm.trans e010
  have e131 : cuspVertex 1 3 1 = cuspVertex 0 1 0 :=
    (cuspVertex_step 3 : cuspVertex 0 1 0 = cuspVertex 1 3 1).symm.trans e010
  have e012 : cuspVertex 0 1 2 = cuspVertex 0 1 0 :=
    (cuspVertex_step 0 : cuspVertex 0 1 2 = cuspVertex 1 2 1).trans e121
  have e032 : cuspVertex 0 3 2 = cuspVertex 0 1 0 :=
    (cuspVertex_step 0 : cuspVertex 0 3 2 = cuspVertex 1 3 1).trans e131
  have e130 : cuspVertex 1 3 0 = cuspVertex 0 1 0 :=
    (cuspVertex_step 3 : cuspVertex 0 1 2 = cuspVertex 1 3 0).symm.trans e012
  have e020 : cuspVertex 0 2 0 = cuspVertex 0 2 0 := rfl
  have e102 : cuspVertex 1 0 2 = cuspVertex 0 2 0 :=
    (cuspVertex_step 1 : cuspVertex 0 2 0 = cuspVertex 1 0 2).symm.trans e020
  have e101 : cuspVertex 1 0 1 = cuspVertex 0 2 0 :=
    (cuspVertex_step 3 : cuspVertex 0 2 0 = cuspVertex 1 0 1).symm.trans e020
  have e031 : cuspVertex 0 3 1 = cuspVertex 0 2 0 :=
    (cuspVertex_step 2 : cuspVertex 0 3 1 = cuspVertex 1 0 2).trans e102
  have e030 : cuspVertex 0 3 0 = cuspVertex 0 2 0 :=
    (cuspVertex_step 2 : cuspVertex 0 3 0 = cuspVertex 1 0 1).trans e101
  have e132 : cuspVertex 1 3 2 = cuspVertex 0 2 0 :=
    (cuspVertex_step 0 : cuspVertex 0 3 1 = cuspVertex 1 3 2).symm.trans e031
  intro t i l h
  fin_cases t <;> fin_cases i <;> fin_cases l <;>
    first
    | exact absurd rfl h
    | exact e001
    | exact e002
    | exact e003
    | exact e010
    | exact e012
    | exact e013
    | exact e020
    | exact e021
    | exact e023
    | exact e030
    | exact e031
    | exact e032
    | exact e101
    | exact e102
    | exact e103
    | exact e110
    | exact e112
    | exact e113
    | exact e120
    | exact e121
    | exact e123
    | exact e130
    | exact e131
    | exact e132

/-- The triangulated cusp torus has exactly four vertices, each with six corners around it: the
`24` vertices of the eight corner triangles are four points of `CuspTorus`, and these four are
different (with its `12` glued sides and `8` triangles this gives `4 - 12 + 8 = 0`, the Euler
characteristic of a torus). -/
theorem cuspTorus_four_vertices :
    (∀ t i l (h : l ≠ i), ∃ k, @Eq CuspTorus (Quot.mk _ (cornerVertex t i l h))
      (Quot.mk _ (vertexRep k))) ∧
    (@Function.Injective (Fin 4) CuspTorus fun k => Quot.mk _ (vertexRep k)) ∧
    ∀ k : Fin 4, (Finset.univ.filter fun p : Fin 2 × Fin 4 × Fin 4 =>
      p.2.2 ≠ p.2.1 ∧ vertexLabel p.1 p.2.1 p.2.2 = k).card = 6 := by
  refine ⟨fun t i l h => ⟨_, cuspVertex_eq t i l h⟩, fun k k' hkk => ?_, by decide⟩
  have h' := congrArg (Quot.lift vertexLabels fun _ _ h => vertexLabels_sideRel h) hkk
  change vertexLabels (vertexRep k) = vertexLabels (vertexRep k') at h'
  have hrep : ∀ k : Fin 4, vertexLabels (vertexRep k) = {k} := fun k => by
    fin_cases k <;> exact vertexLabels_cornerVertex _ _ _ (by decide)
  rw [hrep, hrep] at h'
  exact Set.singleton_injective h'

/-- The hexagon, one of two, whose centre is a vertex of the cusp torus with the given label. -/
private def hexOf : Fin 4 → Fin 2 := ![0, 1, 0, 1]

/-- The two ends of an edge of a tetrahedron are the centres of hexagons that are flipped onto
each other. -/
private lemma hexOf_vertexLabel_symm : ∀ (t : Fin 2) (i l : Fin 4), l ≠ i →
    hexOf (vertexLabel t l i) = hexOf (vertexLabel t i l) := by
  decide

private lemma single_comp_swap (i l : Fin 4) :
    (Pi.single l (1 : ℝ) : Fin 4 → ℝ) ∘ Equiv.swap i l = Pi.single i 1 := funext fun x => by
  rw [Function.comp_apply, Pi.single_apply, Pi.single_apply]
  by_cases hx : x = i
  · rw [if_pos hx, if_pos (by rw [hx, Equiv.swap_apply_left])]
  · rw [if_neg hx, if_neg (by rwa [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right])]

private lemma flipRel_cornerVertex (t : Fin 2) (i l : Fin 4) (h : l ≠ i) :
    FlipRel (cornerVertex t i l h) (cornerVertex t l i h.symm) := by
  refine ⟨l, h, fun x => ?_, Prod.ext rfl (Prod.ext rfl (single_comp_swap i l).symm)⟩
  change (Pi.single l (1 : ℝ) : Fin 4 → ℝ) x ≤ (Pi.single l (1 : ℝ) : Fin 4 → ℝ) l
  rw [Pi.single_eq_same, Pi.single_apply]
  split_ifs <;> norm_num

private lemma hexLabels_flipRel {c d : CornerTriangle} (h : FlipRel c d) :
    hexOf '' vertexLabels c = hexOf '' vertexLabels d := by
  revert h
  obtain ⟨⟨t, i, μ⟩, -, -, -⟩ := c
  obtain ⟨⟨t', i', μ'⟩, -, -, -⟩ := d
  rintro ⟨j, hj, hmax, hd⟩
  simp only [Prod.mk.injEq] at hd hj hmax
  obtain ⟨rfl, rfl, rfl⟩ := hd
  have key : ∀ l : Fin 4, μ = Pi.single l 1 → i' = l := fun l hl => by
    have h1 := hmax l
    rw [hl, Pi.single_eq_same, Pi.single_apply] at h1
    by_contra hne
    rw [if_neg hne] at h1
    norm_num at h1
  ext k
  simp only [vertexLabels, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨l, hl, rfl, rfl⟩, rfl⟩
    obtain rfl := key l rfl
    exact ⟨_, ⟨i, hl.symm, single_comp_swap i i', rfl⟩, hexOf_vertexLabel_symm t' i i' hl⟩
  · rintro ⟨_, ⟨l', hl', hμ', rfl⟩, rfl⟩
    have hμ2 : μ = Pi.single (Equiv.swap i i' l') 1 := funext fun x => by
      have h1 := congrFun hμ' (Equiv.swap i i' x)
      simpa [Pi.single_apply, Equiv.swap_apply_eq_iff] using h1
    have h2 := key _ hμ2
    have h3 : l' = i := by
      rw [eq_comm, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at h2
      exact h2
    subst h3
    rw [Equiv.swap_apply_left] at hμ2
    exact ⟨_, ⟨i', hj, hμ2, rfl⟩, (hexOf_vertexLabel_symm t' l' i' hj).symm⟩

/-- The spine has two hexagons: their centres are the images of the `24` vertices of the corner
triangles, which are two points of the spine. -/
theorem spine_two_hexagons :
    (∀ t i l (h : l ≠ i), ∃ k : Fin 2, spineInclusion (Quot.mk _ (cornerVertex t i l h)) =
      spineInclusion (Quot.mk _ (vertexRep (Fin.castSucc (Fin.castSucc k))))) ∧
    spineInclusion (Quot.mk _ (vertexRep 0)) ≠ spineInclusion (Quot.mk _ (vertexRep 1)) := by
  refine ⟨fun t i l h => ?_, fun h => ?_⟩
  · have h1 : spineInclusion (Quot.mk _ (cornerVertex t i l h)) =
        spineInclusion (Quot.mk _ (vertexRep (vertexLabel t i l))) :=
      congrArg (fun x : CuspTorus => spineInclusion
        (Quot.map id (fun _ _ h => Or.inl h) x : Spine)) (cuspVertex_eq t i l h)
    have h2 : spineInclusion (Quot.mk _ (vertexRep 2)) = spineInclusion (Quot.mk _ (vertexRep 0)) :=
      congrArg spineInclusion (Quot.sound (Or.inr (flipRel_cornerVertex 0 1 0 (by decide))))
    have h3 : spineInclusion (Quot.mk _ (vertexRep 3)) = spineInclusion (Quot.mk _ (vertexRep 1)) :=
      congrArg spineInclusion (Quot.sound (Or.inr (flipRel_cornerVertex 0 2 0 (by decide))))
    generalize vertexLabel t i l = k at h1
    fin_cases k
    exacts [⟨0, h1⟩, ⟨1, h1⟩, ⟨0, h1.trans h2⟩, ⟨1, h1.trans h3⟩]
  · have h' := congrArg (Quot.lift (fun c => hexOf '' vertexLabels c) (by
      rintro c d (h | h)
      · rw [vertexLabels_sideRel h]
      · exact hexLabels_flipRel h)) (spineInclusion_injective h)
    change hexOf '' vertexLabels (cornerVertex 0 0 1) = hexOf '' vertexLabels (cornerVertex 0 0 2)
      at h'
    rw [vertexLabels_cornerVertex, vertexLabels_cornerVertex, Set.image_singleton,
      Set.image_singleton] at h'
    exact absurd (Set.singleton_injective h') (by decide)

/-- The midpoint of the side in the face `j` of the corner triangle at the corner `i` of the
tetrahedron `t`. -/
private def sideMidpoint (t : Fin 2) (i j : Fin 4) (h : j ≠ i := by decide) : CornerTriangle :=
  ⟨(t, i, fun l => if l = i ∨ l = j then 0 else 1 / 2), fun l => by
    change (0 : ℝ) ≤ if l = i ∨ l = j then 0 else 1 / 2
    split_ifs <;> norm_num,
    by
      revert h
      fin_cases i <;> fin_cases j <;> intro h <;>
        first
        | exact absurd rfl h
        | (simp [Fin.sum_univ_four]; norm_num),
    if_pos (Or.inl rfl)⟩

/-- The pair of glued faces, one of four, to which the face `j` of the tetrahedron `t` belongs. -/
private def faceLabel : Fin 2 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![0, 1, 3, 2]]

/-- The face gluings respect the labels. -/
private lemma faceLabel_gluing : ∀ j : Fin 4,
    faceLabel (gluing.partner (0, j)).1 (gluing.vertexMap (0, j) j) = faceLabel 0 j := by
  decide

/-- The labels of a point of a corner triangle: the label of the face if it is the midpoint of a
side, and no label otherwise. -/
private def faceLabels (c : CornerTriangle) : Set (Fin 4) :=
  {k | ∃ j, j ≠ c.1.2.1 ∧ (c.1.2.2 = fun l => if l = c.1.2.1 ∨ l = j then 0 else 1 / 2) ∧
    faceLabel c.1.1 j = k}

private lemma faceLabels_sideMidpoint (t : Fin 2) (i j : Fin 4) (h : j ≠ i) :
    faceLabels (sideMidpoint t i j h) = {faceLabel t j} := by
  ext k
  change (∃ j', j' ≠ i ∧ ((fun l => if l = i ∨ l = j then (0 : ℝ) else 1 / 2) =
    fun l => if l = i ∨ l = j' then 0 else 1 / 2) ∧ faceLabel t j' = k) ↔ k = faceLabel t j
  constructor
  · rintro ⟨j', hj', he, rfl⟩
    have h1 := congrFun he j'
    simp only [or_true, if_true] at h1
    split_ifs at h1 with hj
    · rw [hj.resolve_left hj']
    · norm_num at h1
  · rintro rfl
    exact ⟨j, h, rfl, rfl⟩

private lemma exists_ne_ne : ∀ i j : Fin 4, ∃ l, l ≠ i ∧ l ≠ j := by decide

private lemma faceLabels_sideRel {c d : CornerTriangle} (h : SideRel c d) :
    faceLabels c = faceLabels d := by
  revert h
  obtain ⟨⟨t, i, μ⟩, -, -, -⟩ := c
  obtain ⟨⟨t', i', μ'⟩, -, -, -⟩ := d
  rintro ⟨h0, j, hj, hμ, hd⟩
  simp only [Prod.mk.injEq] at hd h0 hj hμ
  obtain ⟨rfl, rfl, rfl⟩ := hd
  subst h0
  ext k
  change (∃ j', j' ≠ i ∧ (μ = fun l => if l = i ∨ l = j' then 0 else 1 / 2) ∧
      faceLabel 0 j' = k) ↔
    ∃ j₁, j₁ ≠ gluing.vertexMap (0, j) i ∧ (μ ∘ (gluing.vertexMap (0, j)).symm =
      fun l => if l = gluing.vertexMap (0, j) i ∨ l = j₁ then 0 else 1 / 2) ∧
      faceLabel (gluing.partner (0, j)).1 j₁ = k
  constructor
  · rintro ⟨j', hj', rfl, rfl⟩
    have hjj : j = j' := by
      by_contra hne
      simp only [if_neg (not_or.2 ⟨hj, hne⟩)] at hμ
      norm_num at hμ
    subst hjj
    refine ⟨gluing.vertexMap (0, j) j, (gluing.vertexMap (0, j)).injective.ne hj,
      funext fun x => ?_, faceLabel_gluing j⟩
    simp only [Function.comp_apply, Equiv.symm_apply_eq]
  · rintro ⟨j₁, hj₁, hμ', rfl⟩
    have hμ2 : μ = fun x => if x = i ∨ x = (gluing.vertexMap (0, j)).symm j₁ then 0 else 1 / 2 :=
      funext fun x => by
        have h1 := congrFun hμ' (gluing.vertexMap (0, j) x)
        simpa [Equiv.eq_symm_apply] using h1
    have hjj : j = (gluing.vertexMap (0, j)).symm j₁ := by
      by_contra hne
      have h1 := congrFun hμ2 j
      rw [hμ, if_neg (not_or.2 ⟨hj, hne⟩)] at h1
      norm_num at h1
    refine ⟨j, hj, by rw [hμ2, ← hjj], ?_⟩
    rw [← (Equiv.eq_symm_apply _).1 hjj]
    exact (faceLabel_gluing j).symm

private lemma faceLabels_flipRel {c d : CornerTriangle} (h : FlipRel c d) :
    faceLabels c = faceLabels d := by
  revert h
  obtain ⟨⟨t, i, μ⟩, -, -, -⟩ := c
  obtain ⟨⟨t', i', μ'⟩, -, -, -⟩ := d
  rintro ⟨j, hj, hmax, hd⟩
  simp only [Prod.mk.injEq] at hd hj hmax
  obtain ⟨rfl, rfl, rfl⟩ := hd
  ext k
  change (∃ j', j' ≠ i ∧ (μ = fun l => if l = i ∨ l = j' then 0 else 1 / 2) ∧
      faceLabel t' j' = k) ↔
    ∃ j₁, j₁ ≠ i' ∧ (μ ∘ Equiv.swap i i' = fun l => if l = i' ∨ l = j₁ then 0 else 1 / 2) ∧
      faceLabel t' j₁ = k
  constructor
  · rintro ⟨j', hj', rfl, rfl⟩
    obtain ⟨l, hli, hlj⟩ := exists_ne_ne i j'
    have hjj : i' ≠ j' := fun e => by
      have h1 := hmax l
      simp only [if_neg (not_or.2 ⟨hli, hlj⟩), if_pos (Or.inr e)] at h1
      norm_num at h1
    refine ⟨j', hjj.symm, funext fun x => ?_, rfl⟩
    simp only [Function.comp_apply, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hj' hjj.symm]
  · rintro ⟨j₁, hj₁, hμ', rfl⟩
    have hμ2 : μ = fun x => if x = i ∨ x = Equiv.swap i i' j₁ then 0 else 1 / 2 :=
      funext fun x => by
        have h1 := congrFun hμ' (Equiv.swap i i' x)
        simpa [Equiv.swap_apply_eq_iff] using h1
    have hji : j₁ ≠ i := fun e => by
      obtain ⟨l, hli, hlj⟩ := exists_ne_ne i i'
      have h1 := hmax l
      simp only [hμ2, e, Equiv.swap_apply_left, if_neg (not_or.2 ⟨hli, hlj⟩), or_true,
        if_true] at h1
      norm_num at h1
    rw [Equiv.swap_apply_of_ne_of_ne hji hj₁] at hμ2
    exact ⟨j₁, hji, hμ2, rfl⟩

/-- Representatives of the midpoints of the four edges of the spine. -/
private def edgeRep : Fin 4 → CornerTriangle :=
  ![sideMidpoint 0 1 0, sideMidpoint 0 0 1, sideMidpoint 0 0 2, sideMidpoint 0 0 3]

/-- The flips carry the midpoint of the side in the face `j` at one corner to the midpoint of
the side in the same face at another corner. -/
private lemma spine_sideMidpoint_flip (t : Fin 2) (i i' j : Fin 4) (h : j ≠ i) (h' : j ≠ i') :
    spineInclusion (Quot.mk _ (sideMidpoint t i j h)) =
      spineInclusion (Quot.mk _ (sideMidpoint t i' j h')) := by
  rcases eq_or_ne i' i with rfl | hii
  · rfl
  · refine congrArg spineInclusion (Quot.sound (Or.inr ⟨i', hii, fun l => ?_, ?_⟩))
    · change (if l = i ∨ l = j then (0 : ℝ) else 1 / 2) ≤ if i' = i ∨ i' = j then 0 else 1 / 2
      rw [if_neg (not_or.2 ⟨hii, h'.symm⟩)]
      split_ifs <;> norm_num
    · refine Prod.ext rfl (Prod.ext rfl (funext fun l => ?_))
      change (if l = i' ∨ l = j then (0 : ℝ) else 1 / 2) =
        if Equiv.swap i i' l = i ∨ Equiv.swap i i' l = j then 0 else 1 / 2
      simp only [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne h h']

/-- The side gluing along the face `j` carries the midpoint of the side in that face. -/
private lemma spine_sideMidpoint_side (i j : Fin 4) (h : j ≠ i) {i' j' : Fin 4} (h' : j' ≠ i')
    (hi : gluing.vertexMap (0, j) i = i') (hj : gluing.vertexMap (0, j) j = j') :
    spineInclusion (Quot.mk _ (sideMidpoint 0 i j h)) =
      spineInclusion (Quot.mk _ (sideMidpoint 1 i' j' h')) := by
  subst hi hj
  refine congrArg spineInclusion (Quot.sound (Or.inl ⟨rfl, j, h, if_pos (Or.inr rfl),
    Prod.ext rfl (Prod.ext rfl (funext fun x => ?_))⟩))
  change (if x = gluing.vertexMap (0, j) i ∨ x = gluing.vertexMap (0, j) j then (0 : ℝ)
    else 1 / 2) = if (gluing.vertexMap (0, j)).symm x = i ∨
      (gluing.vertexMap (0, j)).symm x = j then 0 else 1 / 2
  simp only [Equiv.symm_apply_eq]

/-- The spine has four edges, one for each pair of glued faces: their midpoints are the images of
the `24` midpoints of the sides of the corner triangles, which are four points of the spine,
pairwise different (with the two hexagons and the two vertices this gives `2 - 4 + 2 = 0`). -/
theorem spine_four_edges :
    (∀ t i j (h : j ≠ i), spineInclusion (Quot.mk _ (sideMidpoint t i j h)) =
      spineInclusion (Quot.mk _ (edgeRep (faceLabel t j)))) ∧
    Function.Injective fun k : Fin 4 => spineInclusion (Quot.mk _ (edgeRep k)) := by
  have h0 : ∀ i j (h : j ≠ i), spineInclusion (Quot.mk _ (sideMidpoint 0 i j h)) =
      spineInclusion (Quot.mk _ (edgeRep j)) := fun i j h => by
    fin_cases j
    · exact spine_sideMidpoint_flip 0 i 1 0 h (by decide)
    · exact spine_sideMidpoint_flip 0 i 0 1 h (by decide)
    · exact spine_sideMidpoint_flip 0 i 0 2 h (by decide)
    · exact spine_sideMidpoint_flip 0 i 0 3 h (by decide)
  have hf0 : ∀ j : Fin 4, faceLabel 0 j = j := by decide
  refine ⟨fun t i j h => ?_, fun k k' hkk => ?_⟩
  · obtain rfl | rfl : t = 0 ∨ t = 1 := by revert t; decide
    · rw [hf0]
      exact h0 i j h
    · have hσ : ∀ j : Fin 4, gluing.vertexMap (0, faceLabel 1 j) (faceLabel 1 j) = j := by decide
      have hne : (gluing.vertexMap (0, faceLabel 1 j)).symm i ≠ faceLabel 1 j := fun e => by
        rw [Equiv.symm_apply_eq, hσ] at e
        exact h e.symm
      exact (spine_sideMidpoint_side _ (faceLabel 1 j) hne.symm h (Equiv.apply_symm_apply _ _)
        (hσ j)).symm.trans (h0 _ _ _)
  · have h' := congrArg (Quot.lift faceLabels (by
      rintro c d (h | h)
      exacts [faceLabels_sideRel h, faceLabels_flipRel h])) (spineInclusion_injective hkk)
    change faceLabels (edgeRep k) = faceLabels (edgeRep k') at h'
    have hrep : ∀ k : Fin 4, faceLabels (edgeRep k) = {k} := fun k => by
      fin_cases k <;> exact faceLabels_sideMidpoint _ _ _ (by decide)
    rw [hrep, hrep] at h'
    exact Set.singleton_injective h'

/-- The image in the cusp torus of the corner triangle at the corner `a.2` of the tetrahedron
`a.1`. -/
private def triangleImage (a : Fin 2 × Fin 4) : Set CuspTorus :=
  Quot.mk _ '' {c : CornerTriangle | c.1.1 = a.1 ∧ c.1.2.1 = a.2}

private lemma isPreconnected_triangleImage (a : Fin 2 × Fin 4) :
    IsPreconnected (triangleImage a) := by
  have hK : Convex ℝ {μ : Fin 4 → ℝ | (∀ l, 0 ≤ μ l) ∧ ∑ l, μ l = 1 ∧ μ a.2 = 0} := by
    intro x hx y hy r r' hr hr' hrr
    refine ⟨fun l => add_nonneg (mul_nonneg hr (hx.1 l)) (mul_nonneg hr' (hy.1 l)), ?_, ?_⟩
    · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hx.2.1, hy.2.1, hrr]
    · simp [hx.2.2, hy.2.2]
  have : PreconnectedSpace {μ : Fin 4 → ℝ | (∀ l, 0 ≤ μ l) ∧ ∑ l, μ l = 1 ∧ μ a.2 = 0} :=
    isPreconnected_iff_preconnectedSpace.1 hK.isPreconnected
  have hf : Continuous fun μ : {μ : Fin 4 → ℝ | (∀ l, 0 ≤ μ l) ∧ ∑ l, μ l = 1 ∧ μ a.2 = 0} =>
      (⟨(a.1, a.2, μ.1), μ.2⟩ : CornerTriangle) :=
    Continuous.subtype_mk (by fun_prop) _
  have hr : {c : CornerTriangle | c.1.1 = a.1 ∧ c.1.2.1 = a.2} =
      Set.range fun μ : {μ : Fin 4 → ℝ | (∀ l, 0 ≤ μ l) ∧ ∑ l, μ l = 1 ∧ μ a.2 = 0} =>
        (⟨(a.1, a.2, μ.1), μ.2⟩ : CornerTriangle) := by
    ext c
    constructor
    · obtain ⟨⟨t, i, μ⟩, hc⟩ := c
      rintro ⟨rfl, rfl⟩
      exact ⟨⟨μ, hc⟩, rfl⟩
    · rintro ⟨μ, rfl⟩
      exact ⟨rfl, rfl⟩
  rw [triangleImage, hr]
  exact (isPreconnected_range hf).image _ continuous_quot_mk.continuousOn

/-- The triangle at the corner `i` of the tetrahedron `0` meets, in the cusp torus, the triangle
to which its side in the face `j` is glued. -/
private lemma triangleImage_adjacent (i j : Fin 4) (hji : j ≠ i) :
    (triangleImage (0, i) ∩ triangleImage (1, gluing.vertexMap (0, j) i)).Nonempty := by
  obtain ⟨l, hli, hlj⟩ : ∃ l : Fin 4, l ≠ i ∧ l ≠ j := by revert i j; decide
  exact ⟨Quot.mk _ (cornerVertex 0 i l hli), ⟨_, ⟨rfl, rfl⟩, rfl⟩,
    ⟨cornerVertex 1 (gluing.vertexMap (0, j) i) (gluing.vertexMap (0, j) l)
      ((gluing.vertexMap (0, j)).injective.ne hli), ⟨rfl, rfl⟩,
      (Quot.sound (sideRel_cornerVertex j hli hji hlj.symm _ rfl rfl)).symm⟩⟩

/-- The cusp torus is connected: each of the eight corner triangles is, and they are glued to one
another along their sides. -/
theorem connectedSpace_cuspTorus : ConnectedSpace CuspTorus := by
  have hsymm : Std.Symm fun a b : Fin 2 × Fin 4 =>
      (triangleImage a ∩ triangleImage b).Nonempty :=
    ⟨fun a b h => (Set.inter_comm (triangleImage b) (triangleImage a)).symm ▸ h⟩
  have hsymm' := Relation.ReflTransGen.stdSymm (r := fun a b : Fin 2 × Fin 4 =>
      (triangleImage a ∩ triangleImage b).Nonempty)
  have hadj : ∀ i j : Fin 4, j ≠ i → Relation.ReflTransGen
      (fun a b : Fin 2 × Fin 4 => (triangleImage a ∩ triangleImage b).Nonempty)
      (0, i) (1, gluing.vertexMap (0, j) i) :=
    fun i j h => .single (triangleImage_adjacent i j h)
  have hback := fun i j h => hsymm'.symm _ _ (hadj i j h)
  have e12 : Relation.ReflTransGen _ ((0 : Fin 2), (0 : Fin 4)) ((1 : Fin 2), (2 : Fin 4)) :=
    hadj 0 1 (by decide)
  have e11 : Relation.ReflTransGen _ ((0 : Fin 2), (0 : Fin 4)) ((1 : Fin 2), (1 : Fin 4)) :=
    hadj 0 2 (by decide)
  have e02 : Relation.ReflTransGen _ ((0 : Fin 2), (0 : Fin 4)) ((0 : Fin 2), (2 : Fin 4)) :=
    e11.trans (hback 2 0 (by decide))
  have e01 : Relation.ReflTransGen _ ((0 : Fin 2), (0 : Fin 4)) ((0 : Fin 2), (1 : Fin 4)) :=
    e12.trans (hback 1 0 (by decide))
  have e13 : Relation.ReflTransGen _ ((0 : Fin 2), (0 : Fin 4)) ((1 : Fin 2), (3 : Fin 4)) :=
    e01.trans (hadj 1 3 (by decide))
  have e10 : Relation.ReflTransGen _ ((0 : Fin 2), (0 : Fin 4)) ((1 : Fin 2), (0 : Fin 4)) :=
    e02.trans (hadj 2 1 (by decide))
  have e03 : Relation.ReflTransGen _ ((0 : Fin 2), (0 : Fin 4)) ((0 : Fin 2), (3 : Fin 4)) :=
    e13.trans (hback 3 0 (by decide))
  have h0 : ∀ a : Fin 2 × Fin 4, Relation.ReflTransGen
      (fun a b : Fin 2 × Fin 4 => (triangleImage a ∩ triangleImage b).Nonempty) (0, 0) a := by
    rintro ⟨t, i⟩
    fin_cases t <;> fin_cases i
    exacts [.refl, e01, e02, e03, e10, e11, e12, e13]
  have hpre := IsPreconnected.iUnion_of_reflTransGen isPreconnected_triangleImage
    fun a b => (hsymm'.symm _ _ (h0 a)).trans (h0 b)
  have huniv : (⋃ a, triangleImage a) = Set.univ := Set.eq_univ_of_forall fun x => by
    induction x using Quot.ind with
    | mk c => exact Set.mem_iUnion.2 ⟨(c.1.1, c.1.2.1), c, ⟨rfl, rfl⟩, rfl⟩
  rw [huniv] at hpre
  exact { toPreconnectedSpace := ⟨hpre⟩, toNonempty := ⟨Quot.mk _ c₀⟩ }

/-- The point of the corner `(1, 0)` with the coordinates of `c₀` carried by `σ₀ = (1 2)`: the
point to which `c₀` would go if the whole corner `(0, 0)` were glued across its own face `0`. -/
private def g₀ : CornerTriangle :=
  ⟨(1, 0, ![0, 1 / 4, 1 / 2, 1 / 4]), fun l => by fin_cases l <;> norm_num,
    by simp [Fin.sum_univ_four]; norm_num, by simp⟩

open Classical in
/-- A point interior to its corner triangle; `none` on the sides. -/
private def interiorPoint (c : CornerTriangle) : Option CornerTriangle :=
  if ∀ l, l ≠ c.1.2.1 → 0 < c.1.2.2 l then some c else none

/-- The corner triangles are glued along their sides only: the interior point `c₀` of the
corner `(0, 0)` and the interior point `g₀` of the corner `(1, 0)` are different points of the
cusp torus. -/
theorem cuspTorus_interior_ne : @Ne CuspTorus (Quot.mk _ c₀) (Quot.mk _ g₀) := by
  intro h
  have h' := congrArg (Quot.lift interiorPoint (by
    intro c d hcd
    obtain ⟨h1, h2⟩ := sideRel_not_interior hcd
    simp only [interiorPoint, if_neg h1, if_neg h2])) h
  change interiorPoint c₀ = interiorPoint g₀ at h'
  rw [interiorPoint, if_pos fun l hl => by fin_cases l <;> simp [c₀] at hl ⊢, interiorPoint,
    if_pos fun l hl => by fin_cases l <;> simp [g₀] at hl ⊢] at h'
  have := congrArg (fun c : CornerTriangle => c.1.1) (Option.some.inj h')
  exact absurd this (by simp [c₀, g₀])

/-- The cusp torus, the spine and the product model each have more than one point: the flip
partners `c₀`, `c₁` stay apart on the cusp torus and at the level `1/2`, and `f₀`, `f₁` in the
spine. -/
theorem nontrivial_cuspTorus_spine_model :
    Nontrivial CuspTorus ∧ Nontrivial Spine ∧ Nontrivial TorusProductModel :=
  ⟨⟨⟨Quot.mk _ c₀, Quot.mk _ c₁, fun h =>
      torusProductModel_flip_top.2 (congrArg peripheralTorus h)⟩⟩,
    ⟨⟨Quot.mk _ f₀, Quot.mk _ f₁, fun h => spine_no_flip_off_maximum (congrArg spineInclusion h)⟩⟩,
    ⟨⟨_, _, torusProductModel_flip_top.2⟩⟩⟩

end FigureEightKnot

namespace DehnSurgeryCoefficient

/-- `(1, 0)`, the meridian filling (giving `S³` for a knot), is primitive.
Catalogue: qt-not-dehn-surgery-coefficients. -/
theorem isPrimitive_one_zero :
    IsPrimitive ((![1, 0] : Fin 2 → ℝ) : OnePoint (Fin 2 → ℝ)) :=
  ⟨1, 0, isCoprime_one_left, by simp⟩

/-- There are continuum many coefficients: the two entries of a coefficient are real numbers,
not only integers.
Catalogue: qt-not-dehn-surgery-coefficients. -/
theorem mk_eq_continuum : Cardinal.mk DehnSurgeryCoefficient = Cardinal.continuum := by
  have h1 : Cardinal.mk DehnSurgeryCoefficient = Cardinal.mk (Fin 2 → ℝ) + 1 := Cardinal.mk_option
  have h2 : Cardinal.mk (Fin 2 → ℝ) = Cardinal.continuum := by
    rw [Cardinal.mk_arrow, Cardinal.mk_real]
    simp only [Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_continuum]
    exact_mod_cast Cardinal.power_nat_eq Cardinal.aleph0_le_continuum (n := 2) (by norm_num)
  rw [h1, h2]
  exact_mod_cast Cardinal.continuum_add_nat 1

/-- `∞`, the end left unfilled, is not primitive: `M_∞` is not closed.
Catalogue: qt-not-dehn-surgery-coefficients. -/
theorem not_isPrimitive_infty : ¬IsPrimitive ∞ := by
  rintro ⟨a, b, -, h⟩
  exact OnePoint.infty_ne_coe _ h

/-- `(2, 0)` is integral but not primitive.
Catalogue: qt-not-dehn-surgery-coefficients. -/
theorem not_isPrimitive_two_zero :
    ¬IsPrimitive ((![2, 0] : Fin 2 → ℝ) : OnePoint (Fin 2 → ℝ)) := by
  rintro ⟨a, b, ⟨u, v, huv⟩, h⟩
  have h' := OnePoint.coe_injective h
  have ha : (a : ℝ) = 2 := by simpa using (congrFun h' 0).symm
  have hb : (b : ℝ) = 0 := by simpa using (congrFun h' 1).symm
  have ha' : a = 2 := by exact_mod_cast ha
  have hb' : b = 0 := by exact_mod_cast hb
  subst ha' hb'
  omega

/-- The Dehn surgery coefficients form a compact space. -/
theorem compactSpace : CompactSpace DehnSurgeryCoefficient := inferInstance

/-- The space of Dehn surgery coefficients is Hausdorff. -/
theorem t2Space : T2Space DehnSurgeryCoefficient := inferInstance

/-- The space of Dehn surgery coefficients is connected. -/
theorem connectedSpace : ConnectedSpace DehnSurgeryCoefficient := inferInstance

/-- The space of Dehn surgery coefficients is a sphere `S²`: it is homeomorphic to the unit sphere
of Euclidean `3`-space. -/
theorem nonempty_homeomorph_sphere :
    Nonempty (DehnSurgeryCoefficient ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  ⟨onePointEquivSphereOfFinrankEq (by simp)⟩

/-- A pair `(a, b)` of real numbers is a coefficient different from `∞`. -/
theorem pair_ne_infty (a b : ℝ) : ((![a, b] : Fin 2 → ℝ) : DehnSurgeryCoefficient) ≠ ∞ :=
  OnePoint.coe_ne_infty _

/-- Two pairs give the same coefficient only if they agree entry by entry, in the given order:
`(1, 0)` and `(0, 1)` are different coefficients. -/
theorem pair_eq_pair_iff (a b a' b' : ℝ) :
    ((![a, b] : Fin 2 → ℝ) : DehnSurgeryCoefficient) =
      ((![a', b'] : Fin 2 → ℝ) : DehnSurgeryCoefficient) ↔ a = a' ∧ b = b' := by
  rw [OnePoint.coe_eq_coe]
  constructor
  · intro h
    exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- A coefficient has one of two forms: it is the symbol `∞` or a pair `(a, b)` of real
numbers. -/
theorem eq_infty_or_exists_pair (d : DehnSurgeryCoefficient) :
    d = ∞ ∨ ∃ a b : ℝ, d = ((![a, b] : Fin 2 → ℝ) : DehnSurgeryCoefficient) := by
  induction d using OnePoint.rec with
  | infty => exact Or.inl rfl
  | coe v =>
    refine Or.inr ⟨v 0, v 1, ?_⟩
    congr 1
    ext i
    fin_cases i <;> rfl

/-- The pairs of real numbers sit in the space of coefficients as the plane `ℝ²`: the map
`(a, b) ↦ (a, b)` is an open embedding of `ℝ × ℝ`. -/
theorem isOpenEmbedding_pair :
    Topology.IsOpenEmbedding
      (fun ab : ℝ × ℝ => ((![ab.1, ab.2] : Fin 2 → ℝ) : DehnSurgeryCoefficient)) :=
  OnePoint.isOpenEmbedding_coe.comp (Homeomorph.finTwoArrow (X := ℝ)).symm.isOpenEmbedding

/-- The pairs of real numbers are dense among the coefficients: `∞` is a limit of pairs. -/
theorem denseRange_pair :
    DenseRange (fun ab : ℝ × ℝ => ((![ab.1, ab.2] : Fin 2 → ℝ) : DehnSurgeryCoefficient)) :=
  (OnePoint.denseRange_coe (X := Fin 2 → ℝ)).comp
    (Homeomorph.finTwoArrow (X := ℝ)).symm.surjective.denseRange OnePoint.continuous_coe

/-- The point `∞` is the point at infinity of the plane: the coefficients `(n, 0)` tend to `∞`
as `n` grows. -/
theorem tendsto_pair_natCast_zero :
    Filter.Tendsto (fun n : ℕ => ((![(n : ℝ), 0] : Fin 2 → ℝ) : DehnSurgeryCoefficient))
      Filter.atTop (nhds ∞) := by
  refine OnePoint.tendsto_coe_infty.comp ?_
  rw [Filter.coclosedCompact_eq_cocompact]
  refine tendsto_cocompact_of_tendsto_dist_comp_atTop 0 ?_
  refine Filter.tendsto_atTop_mono (fun n => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
  rw [dist_zero_right]
  calc (n : ℝ) = ‖(![(n : ℝ), 0] : Fin 2 → ℝ) 0‖ := by simp
    _ ≤ ‖(![(n : ℝ), 0] : Fin 2 → ℝ)‖ := norm_le_pi_norm _ 0

/-- Removing two points from the space of coefficients leaves a connected space, as for the
sphere `S²` and unlike the circle. -/
theorem isConnected_compl_pair (d d' : DehnSurgeryCoefficient) :
    IsConnected ({d, d'}ᶜ : Set DehnSurgeryCoefficient) := by
  obtain ⟨hfin, hrank⟩ : ((fun v : Fin 2 → ℝ => (v : OnePoint (Fin 2 → ℝ))) ⁻¹' {d, d'}).Finite ∧
      1 < Module.rank ℝ (Fin 2 → ℝ) :=
    ⟨(Set.toFinite {d, d'}).preimage OnePoint.coe_injective.injOn, by rw [rank_fin_fun]; norm_num⟩
  refine ((hfin.countable.isConnected_compl_of_one_lt_rank hrank).image _
    OnePoint.continuous_coe.continuousOn).subset_closure ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact hv
  · rw [((OnePoint.denseRange_coe (X := Fin 2 → ℝ)).dense_image OnePoint.continuous_coe
      (hfin.countable.dense_compl ℝ)).closure_eq]
    exact Set.subset_univ _

end DehnSurgeryCoefficient

namespace UpperHalfPlane

private lemma busemann_infty : busemann ∞ = fun w => -Real.log (Complex.imCLM w) := by
  funext w; simp [busemann]

private lemma busemann_zero : busemann ((0 : ℝ) : OnePoint ℝ) = fun w =>
    Real.log ((Complex.reCLM w - 0) ^ 2 + Complex.imCLM w ^ 2) - Real.log (Complex.imCLM w) := by
  funext w; simp [busemann]

/-- For `x₀ = ∞`, `ω_i(-i) = 1`: `-i` is the unit vector at `i` of the geodesic leaving `∞`.
Catalogue: qt-con-limiting-closed-1-form-at-a-parabolic-fixed-point. -/
theorem horocyclicOneForm_infty_geodesic : horocyclicOneForm ∞ I (-Complex.I) = 1 := by
  have h : HasFDerivAt (fun w => -Real.log (Complex.imCLM w)) _ Complex.I :=
    ((Complex.imCLM.hasFDerivAt (x := Complex.I)).log (by simp)).neg
  rw [horocyclicOneForm, coe_I, busemann_infty, h.fderiv]
  norm_num

/-- For `x₀ = ∞`, `ω_i(1) = 0`: `1` is tangent to the horocycle `Im z = 1` centred at `∞`.
Catalogue: qt-con-limiting-closed-1-form-at-a-parabolic-fixed-point. -/
theorem horocyclicOneForm_infty_horocycle : horocyclicOneForm ∞ I 1 = 0 := by
  have h : HasFDerivAt (fun w => -Real.log (Complex.imCLM w)) _ Complex.I :=
    ((Complex.imCLM.hasFDerivAt (x := Complex.I)).log (by simp)).neg
  rw [horocyclicOneForm, coe_I, busemann_infty, h.fderiv]
  norm_num

/-- For `x₀ = 0`, `ω_i(i) = 1`: `i` is the unit vector at `i` of the geodesic `iℝ₊` leaving `0`.
Catalogue: qt-con-limiting-closed-1-form-at-a-parabolic-fixed-point. -/
theorem horocyclicOneForm_zero_geodesic :
    horocyclicOneForm ((0 : ℝ) : OnePoint ℝ) I Complex.I = 1 := by
  have h : HasFDerivAt (fun w => Real.log ((Complex.reCLM w - 0) ^ 2 + Complex.imCLM w ^ 2) -
      Real.log (Complex.imCLM w)) _ Complex.I :=
    ((((Complex.reCLM.hasFDerivAt (x := Complex.I)).sub_const (0 : ℝ)).pow 2).add
      ((Complex.imCLM.hasFDerivAt (x := Complex.I)).pow 2) |>.log (by simp)).sub
      ((Complex.imCLM.hasFDerivAt (x := Complex.I)).log (by simp))
  rw [horocyclicOneForm, coe_I, busemann_zero, h.fderiv]
  norm_num

/-- For `x₀ = 0`, `ω_i(1) = 0`: `1` is tangent at `i` to the horocycle `|z - i/2| = 1/2` at `0`.
Catalogue: qt-con-limiting-closed-1-form-at-a-parabolic-fixed-point. -/
theorem horocyclicOneForm_zero_horocycle :
    horocyclicOneForm ((0 : ℝ) : OnePoint ℝ) I 1 = 0 := by
  have h : HasFDerivAt (fun w => Real.log ((Complex.reCLM w - 0) ^ 2 + Complex.imCLM w ^ 2) -
      Real.log (Complex.imCLM w)) _ Complex.I :=
    ((((Complex.reCLM.hasFDerivAt (x := Complex.I)).sub_const (0 : ℝ)).pow 2).add
      ((Complex.imCLM.hasFDerivAt (x := Complex.I)).pow 2) |>.log (by simp)).sub
      ((Complex.imCLM.hasFDerivAt (x := Complex.I)).log (by simp))
  rw [horocyclicOneForm, coe_I, busemann_zero, h.fderiv]
  norm_num

/-- For `x₀ = 1`, `ω_i(1) = -1`: at `i` the vector `1` points towards `1`, so the distance from
the horocycles centred at `1` falls at unit rate.
Catalogue: qt-con-limiting-closed-1-form-at-a-parabolic-fixed-point. -/
theorem horocyclicOneForm_one_I_one :
    UpperHalfPlane.horocyclicOneForm ((1 : ℝ) : OnePoint ℝ) UpperHalfPlane.I 1 = -1 := by
  have hb : busemann ((1 : ℝ) : OnePoint ℝ) = fun w =>
      Real.log ((Complex.reCLM w - 1) ^ 2 + Complex.imCLM w ^ 2) -
        Real.log (Complex.imCLM w) := by
    funext w; simp [busemann]
  have h : HasFDerivAt (fun w => Real.log ((Complex.reCLM w - 1) ^ 2 + Complex.imCLM w ^ 2) -
      Real.log (Complex.imCLM w)) _ Complex.I :=
    ((((Complex.reCLM.hasFDerivAt (x := Complex.I)).sub_const (1 : ℝ)).pow 2).add
      ((Complex.imCLM.hasFDerivAt (x := Complex.I)).pow 2) |>.log (by norm_num)).sub
      ((Complex.imCLM.hasFDerivAt (x := Complex.I)).log (by simp))
  rw [horocyclicOneForm, coe_I, hb, h.fderiv]
  norm_num

end UpperHalfPlane
