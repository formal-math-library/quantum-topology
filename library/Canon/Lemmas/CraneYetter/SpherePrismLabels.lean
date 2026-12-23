/-
Labellings of the triangles of the prism over the boundary of the 4-simplex.
-/
import Canon.Lemmas.CraneYetter.CylinderScaling
import Canon.Lemmas.CraneYetter.StatePointed
import Canon.Lemmas.Triangulation.Prism

/-!
# Labellings of the triangles of the prism over the three-sphere

A labelling `l` of the ordered triangles by an abelian group is balanced when
`l(abc) + l(acd) = l(abd) + l(bcd)` on every tetrahedron `a < b < c < d`.

* `CraneYetter.exists_edgeSum_eq`: when a least vertex forms a simplex with every edge and every
  triangle, a balanced labelling is `m(ab) + m(bc) - m(ac)` for labels `m` of pairs of vertices.
* `CraneYetter.exists_balanced_prism`: two balanced labellings of the boundary of the 4-simplex
  are the restrictions of one balanced labelling of the prism over it to its two ends.
* `CraneYetter.labelCrossing_edgeSum`: for such a labelling the crossings of a 4-simplex are
  a ratio of values on its five tetrahedra.
* `CraneYetter.finprod_labelCrossing_spherePrism`: the crossings of all 4-simplices of the prism
  multiply to the crossing of `01234` at the top over that at the bottom.
-/

open PreAbstractSimplicialComplex TensorCat

namespace CraneYetter

variable {G : Type*} [AddCommGroup G]

section EdgeSum

variable {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}

/-- The sum `m(ab) + m(bc) - m(ac)` of labels of pairs of vertices on a triangle `abc`. -/
def edgeSum (m : V → V → G) (a b c : V) : G :=
  m a b + m b c - m a c

omit [LinearOrder V] in
/-- Sums of labels of pairs of vertices are balanced on every tetrahedron. -/
theorem edgeSum_balanced (m : V → V → G) (a b c d : V) :
    edgeSum m a b c + edgeSum m a c d = edgeSum m a b d + edgeSum m b c d := by
  unfold edgeSum
  abel

/-- When a least vertex forms a simplex with every edge and every triangle, a balanced
labelling of the triangles comes from labels of pairs of vertices. -/
theorem exists_edgeSum_eq (z : V) (hz : ∀ x, z ≤ x)
    (hcone : ∀ s ∈ K.faces, s.card ≤ 3 → insert z s ∈ K.faces) (g : K.OrdTriangle → G)
    (hg : ∀ τ : K.OrdTetrahedron, g τ.face3 + g τ.face1 = g τ.face2 + g τ.face0) :
    ∃ m : V → V → G, ∀ t, edgeSum m t.1.1 t.1.2.1 t.1.2.2 = g t := by
  classical
  refine ⟨fun x y =>
    if h : z < x ∧ x < y ∧ ({z, x, y} : Finset V) ∈ K.faces then g ⟨(z, x, y), h⟩ else 0,
    fun t => ?_⟩
  obtain ⟨⟨a, b, c⟩, hab, hbc, hf⟩ := t
  have hb : z < b := lt_of_le_of_lt (hz a) hab
  have hac : a < c := lt_trans hab hbc
  by_cases ha : z < a
  · have h4 : ({z, a, b, c} : Finset V) ∈ K.faces := hcone _ hf Finset.card_le_three
    have h3 : ∀ x y : V, x ∈ ({a, b, c} : Finset V) → y ∈ ({a, b, c} : Finset V) →
        ({z, x, y} : Finset V) ∈ K.faces := fun x y hx hy =>
      mem_faces_of_subset h4 (Finset.insert_subset_insert _ (Finset.insert_subset hx
        (Finset.singleton_subset_iff.2 hy))) (Finset.insert_nonempty _ _)
    simp only [edgeSum]
    rw [dif_pos ⟨ha, hab, h3 a b (by simp) (by simp)⟩,
      dif_pos ⟨hb, hbc, h3 b c (by simp) (by simp)⟩, dif_pos ⟨ha, hac, h3 a c (by simp) (by simp)⟩]
    exact sub_eq_of_eq_add' (hg ⟨(z, a, b, c), ha, hab, hbc, h4⟩)
  · obtain rfl : a = z := le_antisymm (not_lt.1 ha) (hz a)
    simp only [edgeSum]
    rw [dif_neg fun h => ha h.1, dif_pos ⟨hb, hbc, hf⟩, dif_neg fun h => ha h.1, zero_add,
      sub_zero]

variable {k : Type*} [Field k] (b : Bicharacter G k)

/-- The value `b(δm(abc), m(ad) - m(ac))` of labels of pairs of vertices on a tetrahedron. -/
def tetrahedronCrossing (m : V → V → G) (τ : K.OrdTetrahedron) : kˣ :=
  b.toFun (edgeSum m τ.1.1 τ.1.2.1 τ.1.2.2.1) (m τ.1.1 τ.1.2.2.2 - m τ.1.1 τ.1.2.2.1)

omit [LinearOrder V] in
/-- The values on the five tetrahedra of five vertices multiply, with alternating exponents, to
the crossings of the 4-simplex on them. -/
theorem tetrahedronCrossing_alternating (m : V → V → G) (x₀ x₁ x₂ x₃ x₄ : V) :
    b.toFun (edgeSum m x₀ x₁ x₂) (m x₀ x₃ - m x₀ x₂) *
          b.toFun (edgeSum m x₀ x₁ x₃) (m x₀ x₄ - m x₀ x₃) *
          b.toFun (edgeSum m x₁ x₂ x₃) (m x₁ x₄ - m x₁ x₃) *
          (b.toFun (edgeSum m x₀ x₁ x₂) (m x₀ x₄ - m x₀ x₂))⁻¹ *
        (b.toFun (edgeSum m x₀ x₂ x₃) (m x₀ x₄ - m x₀ x₃))⁻¹ =
      b.toFun (edgeSum m x₁ x₂ x₃) (edgeSum m x₀ x₃ x₄) *
        (b.toFun (edgeSum m x₁ x₂ x₃) (edgeSum m x₁ x₃ x₄))⁻¹ := by
  let β : G →+ G →+ Additive kˣ := AddMonoidHom.mk'
    (fun x => AddMonoidHom.mk' (fun y => Additive.ofMul (b.toFun x y))
      fun y y' => congrArg Additive.ofMul (b.map_add_right x y y'))
    fun x x' => AddMonoidHom.ext fun y => congrArg Additive.ofMul (b.map_add_left x x' y)
  have hβ : ∀ x y, Additive.ofMul (b.toFun x y) = β x y := fun _ _ => rfl
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv, hβ, edgeSum, map_add, map_sub, AddMonoidHom.add_apply,
    AddMonoidHom.sub_apply]
  abel

/-- For labels that come from pairs of vertices the crossings of a 4-simplex are the ratio of
the values on its tetrahedra. -/
theorem labelCrossing_edgeSum (m : V → V → G) (l : K.OrdTriangle → G)
    (hl : ∀ t, edgeSum m t.1.1 t.1.2.1 t.1.2.2 = l t) (ξ : K.OrdFourSimplex) :
    IsInvariantValue.labelCrossing b l ξ = faceRatio (tetrahedronCrossing b m) ξ := by
  simp only [IsInvariantValue.labelCrossing, ← hl]
  obtain ⟨⟨x₀, x₁, x₂, x₃, x₄⟩, h⟩ := ξ
  exact (tetrahedronCrossing_alternating b m x₀ x₁ x₂ x₃ x₄).symm

end EdgeSum

section Sphere

open TriangulationB

/-- Four vertices or fewer span a simplex of the boundary of the 4-simplex. -/
theorem mem_faces_sphere {s : Finset (Fin (simplexBoundaryB 3).numVertices)} (hs : s.Nonempty)
    (hc : s.card ≤ 4) : s ∈ (simplexBoundaryB 3).faces :=
  AbstractSimplicialComplex.mem_faces_simplexBoundary.2 ⟨hs, fun h => by
    rw [h] at hc
    exact absurd hc (by decide)⟩

/-- The first vertex of the boundary of the 4-simplex. -/
def sphereBase : Fin (simplexBoundaryB 3).numVertices :=
  ⟨0, Nat.succ_pos _⟩

/-- The triangle of three increasing vertices of the boundary of the 4-simplex. -/
def sphereTriangle (a b c : Fin (simplexBoundaryB 3).numVertices) (hab : a < b) (hbc : b < c) :
    (simplexBoundaryB 3).complex.toPreAbstractSimplicialComplex.OrdTriangle :=
  ⟨(a, b, c), hab, hbc,
    mem_faces_sphere (Finset.insert_nonempty _ _) (Finset.card_le_three.trans (by norm_num))⟩

/-- The crossings `b(g₁₂₃, g₀₃₄) b(g₁₂₃, g₁₃₄)⁻¹` of the 4-simplex `01234` that the boundary
bounds, in a labelling `g` of the boundary. -/
def sphereCrossing {k : Type*} [Field k] (b : Bicharacter G k)
    (g : (simplexBoundaryB 3).complex.toPreAbstractSimplicialComplex.OrdTriangle → G) : kˣ :=
  b.toFun (g (sphereTriangle (1 : Fin (3 + 2)) (2 : Fin (3 + 2)) (3 : Fin (3 + 2)) (by decide) (by decide)))
      (g (sphereTriangle (0 : Fin (3 + 2)) (3 : Fin (3 + 2)) (4 : Fin (3 + 2)) (by decide) (by decide))) *
    (b.toFun
      (g (sphereTriangle (1 : Fin (3 + 2)) (2 : Fin (3 + 2)) (3 : Fin (3 + 2)) (by decide) (by decide)))
      (g (sphereTriangle (1 : Fin (3 + 2)) (3 : Fin (3 + 2)) (4 : Fin (3 + 2)) (by decide) (by decide))))⁻¹

/-- A balanced labelling of the boundary of the 4-simplex comes from labels of pairs. -/
theorem exists_edgeSum_sphere
    (g : (simplexBoundaryB 3).complex.toPreAbstractSimplicialComplex.OrdTriangle → G)
    (hg : ∀ τ : (simplexBoundaryB 3).complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
      g τ.face3 + g τ.face1 = g τ.face2 + g τ.face0) :
    ∃ m, ∀ t, edgeSum m t.1.1 t.1.2.1 t.1.2.2 = g t :=
  exists_edgeSum_eq sphereBase (fun x => Nat.zero_le x.1)
    (fun _ _ hc => mem_faces_sphere (Finset.insert_nonempty _ _)
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ hc))) g hg

/-- A balanced labelling of the prism over the boundary of the 4-simplex comes from labels of
pairs: the bottom copy of the first vertex forms a simplex with every triangle. -/
theorem exists_edgeSum_prism
    (g : (simplexBoundaryB 3).prism.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTriangle
      → G)
    (hg : ∀ τ : (simplexBoundaryB 3).prism.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
      g τ.face3 + g τ.face1 = g τ.face2 + g τ.face0) :
    ∃ m, ∀ t, edgeSum m t.1.1 t.1.2.1 t.1.2.2 = g t := by
  refine exists_edgeSum_eq (Fin.castAdd _ sphereBase) (fun x => Nat.zero_le x.1)
    (fun s hs hc => ?_) g hg
  have h := ((simplexBoundaryB 3).mem_prism_faces_iff).1 hs
  refine ((simplexBoundaryB 3).mem_prism_faces_iff).2 ⟨?_, fun i j hi hj => ?_⟩
  · exact mem_faces_sphere ((Finset.insert_nonempty _ _).image _)
      (Finset.card_image_le.trans ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ hc)))
  · rcases Finset.mem_insert.1 hi with hi | hi
    · exact absurd hi.symm (castAdd_ne_natAdd sphereBase i)
    · rcases Finset.mem_insert.1 hj with hj | hj
      · rw [Fin.castAdd_inj.1 hj]
        exact Nat.zero_le i.1
      · exact h.2 i j hi hj

/-- Two balanced labellings of the boundary of the 4-simplex are the two ends of a balanced
labelling of the prism over it. -/
theorem exists_balanced_prism
    (gt gb : (simplexBoundaryB 3).complex.toPreAbstractSimplicialComplex.OrdTriangle → G)
    (ht : ∀ τ : (simplexBoundaryB 3).complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
      gt τ.face3 + gt τ.face1 = gt τ.face2 + gt τ.face0)
    (hb : ∀ τ : (simplexBoundaryB 3).complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
      gb τ.face3 + gb τ.face1 = gb τ.face2 + gb τ.face0) :
    ∃ e : (simplexBoundaryB 3).prism.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTriangle
        → G,
      (∀ τ : (simplexBoundaryB 3).prism.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
          e τ.face3 + e τ.face1 = e τ.face2 + e τ.face0) ∧
        (∀ t h, e ⟨((simplexBoundaryB 3).prism.top t.1.1, (simplexBoundaryB 3).prism.top t.1.2.1,
            (simplexBoundaryB 3).prism.top t.1.2.2), h⟩ = gt t) ∧
        ∀ t h, e ⟨((simplexBoundaryB 3).prism.bottom t.1.1,
            (simplexBoundaryB 3).prism.bottom t.1.2.1,
            (simplexBoundaryB 3).prism.bottom t.1.2.2), h⟩ = gb t := by
  obtain ⟨mt, hmt⟩ := exists_edgeSum_sphere gt ht
  obtain ⟨mb, hmb⟩ := exists_edgeSum_sphere gb hb
  let m : Fin (simplexBoundaryB 3).prism.toTriangulationB.numVertices →
      Fin (simplexBoundaryB 3).prism.toTriangulationB.numVertices → G := fun x y =>
    Fin.addCases (motive := fun _ => G)
      (fun i => Fin.addCases (motive := fun _ => G) (fun j => mb i j) (fun _ => 0) y)
      (fun i => Fin.addCases (motive := fun _ => G) (fun _ => 0) (fun j => mt i j) y) x
  have htop : ∀ i j, m ((simplexBoundaryB 3).prism.top i) ((simplexBoundaryB 3).prism.top j) =
      mt i j := fun i j =>
    (Fin.addCases_right i).trans (Fin.addCases_right j)
  have hbot : ∀ i j, m ((simplexBoundaryB 3).prism.bottom i)
      ((simplexBoundaryB 3).prism.bottom j) = mb i j := fun i j =>
    (Fin.addCases_left i).trans (Fin.addCases_left j)
  exact ⟨fun t => edgeSum m t.1.1 t.1.2.1 t.1.2.2, fun _ => edgeSum_balanced m _ _ _ _,
    fun t _ => by simp only [edgeSum, htop, ← hmt], fun t _ => by simp only [edgeSum, hbot, ← hmb]⟩

open Classical in
/-- Over the prism on the boundary of the 4-simplex the crossings of a balanced labelling, those
of negative 4-simplices inverted, multiply to the crossing of `01234` at the top over that at
the bottom. -/
theorem finprod_labelCrossing_spherePrism {k : Type*} [Field k] (b : Bicharacter G k)
    (ε : (simplexBoundaryB 3).prism.Orientation (simplexBoundaryB.orientation 3))
    (l : (simplexBoundaryB 3).prism.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTriangle
      → G)
    (gt gb : (simplexBoundaryB 3).complex.toPreAbstractSimplicialComplex.OrdTriangle → G)
    (hl : ∀ τ : (simplexBoundaryB 3).prism.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
      l τ.face3 + l τ.face1 = l τ.face2 + l τ.face0)
    (ht : ∀ t h, l ⟨((simplexBoundaryB 3).prism.top t.1.1, (simplexBoundaryB 3).prism.top t.1.2.1,
      (simplexBoundaryB 3).prism.top t.1.2.2), h⟩ = gt t)
    (hb : ∀ t h, l ⟨((simplexBoundaryB 3).prism.bottom t.1.1,
      (simplexBoundaryB 3).prism.bottom t.1.2.1,
      (simplexBoundaryB 3).prism.bottom t.1.2.2), h⟩ = gb t) :
    (∏ᶠ ξ : (simplexBoundaryB 3).prism.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
      if ∃ t : (simplexBoundaryB 3).prism.toTriangulationB.Simplex 4,
          (∀ i, t.vertex i = ξ.toFun i) ∧ ε.sign t = 1
        then IsInvariantValue.labelCrossing b l ξ
        else (IsInvariantValue.labelCrossing b l ξ)⁻¹) =
      sphereCrossing b gt * (sphereCrossing b gb)⁻¹ := by
  let Z := (simplexBoundaryB 3).prism
  obtain ⟨m, hm⟩ := exists_edgeSum_prism l hl
  simp only [labelCrossing_edgeSum b m l hm]
  rw [finprod_faceRatio_cylinder Z ε, ← finprod_comp_equiv (simplexBoundaryB.facetEquiv 3),
    finprod_eq_prod_of_fintype]
  -- the values on the five tetrahedra of an end multiply to the crossing of that end
  have hend : ∀ (φ : Fin (simplexBoundaryB 3).numVertices ↪o
        Fin Z.toTriangulationB.numVertices)
      (hφ : ∀ s ∈ (simplexBoundaryB 3).faces, s.map φ.toEmbedding ∈ Z.toTriangulationB.faces)
      (g : (simplexBoundaryB 3).complex.toPreAbstractSimplicialComplex.OrdTriangle → G),
      (∀ t h, l ⟨(φ t.1.1, φ t.1.2.1, φ t.1.2.2), h⟩ = g t) →
      ∏ a : Fin (3 + 2),
        tetrahedronCrossing b m (ordTetrahedronEquiv ((simplexBoundaryB.facetEquiv 3 a).map φ hφ)) ^
          (((simplexBoundaryB.orientation 3).sign (simplexBoundaryB.facetEquiv 3 a) : ℤˣ) : ℤ) =
        sphereCrossing b g := by
    intro φ hφ g hg
    obtain ⟨f, hf⟩ : ∃ f : Fin (3 + 2) → Fin Z.toTriangulationB.numVertices, ∀ i, φ i = f i :=
      ⟨fun i => φ i, fun _ => rfl⟩
    have hv : ∀ a : Fin (3 + 2),
        tetrahedronCrossing b m (ordTetrahedronEquiv ((simplexBoundaryB.facetEquiv 3 a).map φ hφ)) =
          b.toFun (edgeSum m (f (a.succAbove 0)) (f (a.succAbove 1)) (f (a.succAbove 2)))
            (m (f (a.succAbove 0)) (f (a.succAbove 3)) -
              m (f (a.succAbove 0)) (f (a.succAbove 2))) := fun a => by
      let s := simplexBoundaryB.facetEquiv 3 a
      have hvx : ∀ i, (s.map φ hφ).vertex i = f (a.succAbove i) := fun i =>
        ((Simplex.map_vertex φ hφ s i).trans (congrArg φ (simplexBoundaryB.facet_vertex a i))).trans
          (hf _)
      change b.toFun (edgeSum m ((s.map φ hφ).vertex 0) ((s.map φ hφ).vertex 1)
        ((s.map φ hφ).vertex 2))
        (m ((s.map φ hφ).vertex 0) ((s.map φ hφ).vertex 3) -
          m ((s.map φ hφ).vertex 0) ((s.map φ hφ).vertex 2)) = _
      rw [hvx, hvx, hvx, hvx]
    have hg' : ∀ (x y z : Fin (simplexBoundaryB 3).numVertices) (hxy : x < y) (hyz : y < z),
        g (sphereTriangle x y z hxy hyz) = edgeSum m (f x) (f y) (f z) := fun x y z hxy hyz =>
      ((hg _ ⟨φ.strictMono hxy, φ.strictMono hyz, by
        have h := hφ _ (sphereTriangle x y z hxy hyz).2.2.2
        simp only [Finset.map_insert, Finset.map_singleton] at h
        exact h⟩).symm.trans (hm _).symm).trans (by rw [← hf, ← hf, ← hf]; rfl)
    refine (Finset.prod_congr rfl fun a _ => congrArg₂ (fun u n => u ^ n) (hv a)
      (congrArg (fun u : ℤˣ => (u : ℤ)) (simplexBoundaryB.orientation_sign_facet a))).trans ?_
    rw [Fin.prod_univ_five]
    refine Eq.trans ?_ (congrArg₂ (fun u v : kˣ => u * v⁻¹)
      (congrArg₂ b.toFun (hg' (1 : Fin (3 + 2)) (2 : Fin (3 + 2)) (3 : Fin (3 + 2)) _ _)
        (hg' (0 : Fin (3 + 2)) (3 : Fin (3 + 2)) (4 : Fin (3 + 2)) _ _))
      (congrArg₂ b.toFun (hg' (1 : Fin (3 + 2)) (2 : Fin (3 + 2)) (3 : Fin (3 + 2)) _ _)
        (hg' (1 : Fin (3 + 2)) (3 : Fin (3 + 2)) (4 : Fin (3 + 2)) _ _))).symm
    refine Eq.trans ?_ (tetrahedronCrossing_alternating b m (f 0) (f 1) (f 2) (f 3) (f 4))
    have hs : (0 : Fin (3 + 2)).succAbove 0 = 1 ∧
        (0 : Fin (3 + 2)).succAbove 1 = 2 ∧
        (0 : Fin (3 + 2)).succAbove 2 = 3 ∧
        (0 : Fin (3 + 2)).succAbove 3 = 4 ∧
        (1 : Fin (3 + 2)).succAbove 0 = 0 ∧
        (1 : Fin (3 + 2)).succAbove 1 = 2 ∧
        (1 : Fin (3 + 2)).succAbove 2 = 3 ∧
        (1 : Fin (3 + 2)).succAbove 3 = 4 ∧
        (2 : Fin (3 + 2)).succAbove 0 = 0 ∧
        (2 : Fin (3 + 2)).succAbove 1 = 1 ∧
        (2 : Fin (3 + 2)).succAbove 2 = 3 ∧
        (2 : Fin (3 + 2)).succAbove 3 = 4 ∧
        (3 : Fin (3 + 2)).succAbove 0 = 0 ∧
        (3 : Fin (3 + 2)).succAbove 1 = 1 ∧
        (3 : Fin (3 + 2)).succAbove 2 = 2 ∧
        (3 : Fin (3 + 2)).succAbove 3 = 4 ∧
        (4 : Fin (3 + 2)).succAbove 0 = 0 ∧
        (4 : Fin (3 + 2)).succAbove 1 = 1 ∧
        (4 : Fin (3 + 2)).succAbove 2 = 2 ∧
        (4 : Fin (3 + 2)).succAbove 3 = 3 := by
      decide
    simp only [hs]
    norm_num
    ac_rfl
  simp only [mul_zpow, inv_zpow, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  rw [hend Z.top Z.top_mem gt ht, hend Z.bottom Z.bottom_mem gb hb]

end Sphere

/-- The bicharacter `ω ^ (x y)` on `ℤ/3` of the cube root of unity `ω`. -/
noncomputable abbrev omegaBicharacter : Bicharacter (ZMod 3) ℂ :=
  Bicharacter.ofRootOfUnity 3 TensorCat.Pointed.omega TensorCat.Pointed.omega_pow_three

end CraneYetter
