import Canon.Topology.FiberBundle.UniversalPrincipalBundle
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion

open Finset CategoryTheory Simplicial

noncomputable section

universe u
namespace AbstractSimplicialComplex
variable {ι : Type*} [DecidableEq ι] (K : AbstractSimplicialComplex ι) (G : Type*) [Group G]

/-- A lattice gauge field on `K`: `g i j ∈ G` on every link `{i, j} ∈ K`, with `g i i = 1`,
`g j i = (g i j)⁻¹`, and the value `1` off the links.
See more: dijkgraaf-witten-topological-gauge-theories, Eq. (6.22)-(6.23).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (8.67)-(8.68), prose.
Catalogue: qt-def-lattice-gauge-theory. -/
@[ext]
structure LatticeGaugeField where
  /-- The link variable `g_ij`. -/
  toFun : ι → ι → G
  map_self (i : ι) : toFun i i = 1
  map_swap (i j : ι) : toFun j i = (toFun i j)⁻¹
  map_of_notMem (i j : ι) : ({i, j} : Finset ι) ∉ K → toFun i j = 1

namespace LatticeGaugeField

variable {K G}

/-- A lattice gauge field is applied as its link variables, `g i j = g.toFun i j`.
See more: dijkgraaf-witten-topological-gauge-theories, Eq. (6.22)-(6.23).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (8.67)-(8.68), prose.
Catalogue: qt-def-lattice-gauge-theory. -/
instance : CoeFun (K.LatticeGaugeField G) fun _ ↦ ι → ι → G := ⟨toFun⟩

/-- The trivial gauge field, `g i j = 1`.
See more: dijkgraaf-witten-topological-gauge-theories, Eq. (6.22)-(6.23).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (8.67)-(8.68), prose.
Catalogue: qt-def-lattice-gauge-theory. -/
instance : One (K.LatticeGaugeField G) :=
  ⟨⟨fun _ _ ↦ 1, fun _ ↦ rfl, fun _ _ ↦ inv_one.symm, fun _ _ _ ↦ rfl⟩⟩

open Classical in
/-- The gauge transformation by `h : ι → G`: `g i j ↦ h i * g i j * (h j)⁻¹` on links.
See more: dijkgraaf-witten-topological-gauge-theories, Eq. (6.22)-(6.23).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (8.67)-(8.68), prose.
Catalogue: qt-def-lattice-gauge-theory. -/
def gaugeTransform (h : ι → G) (g : K.LatticeGaugeField G) : K.LatticeGaugeField G where
  toFun i j := if ({i, j} : Finset ι) ∈ K then h i * g i j * (h j)⁻¹ else 1
  map_self i := by
    simp only [mem_singleton, insert_eq_of_mem, show g i i = 1 from g.map_self i, mul_one,
      mul_inv_cancel, ite_self]
  map_swap i j := by
    rw [Finset.pair_comm j i]
    split_ifs
    · simp only [show g j i = (g i j)⁻¹ from g.map_swap i j, mul_assoc, mul_inv_rev, inv_inv]
    · simp only [inv_one]
  map_of_notMem _ _ h := by simp only [h, ↓reduceIte]

/-- The curvature `f_ijk = g i j * g j k * g k i` of the plaquette `(i, j, k)`, the holonomy
around its boundary (defined up to conjugation by the base vertex).
See more: dijkgraaf-witten-topological-gauge-theories, Eq. (6.22)-(6.23).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (8.67)-(8.68), prose.
Catalogue: qt-def-lattice-gauge-theory. -/
def curvature (g : K.LatticeGaugeField G) (i j k : ι) : G := g i j * g j k * g k i

/-- `g` is flat: `f_ijk = 1` on every 2-simplex `{i, j, k}` of `K`.
See more: dijkgraaf-witten-topological-gauge-theories, Eq. (6.22)-(6.23).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (8.67)-(8.68), prose.
Catalogue: qt-def-lattice-gauge-theory. -/
def IsFlat (g : K.LatticeGaugeField G) : Prop :=
  ∀ i j k, ({i, j, k} : Finset ι) ∈ K → g.curvature i j k = 1

end LatticeGaugeField

/-- The geometric realization `|K| ⊆ ℝ^{(ι)}`, Mathlib's `Geometry.SimplicialComplex.onFinsupp`
(vertex `i` at the basis vector `e_i`), with the topology induced by `ι →₀ ℝ ↪ ι → ℝ` (the
usual topology when `K` is finite).
See more: dijkgraaf-witten-topological-gauge-theories, p. 45, prose.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §8.5.4, prose.
Catalogue: qt-con-canonical-classifying-map-associated-to-a-flat-lattice-gauge. -/
def Realization : Type _ :=
  (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex).space

/-- The topology of `|K|`, induced by the coordinates `x ↦ x i`.
See more: dijkgraaf-witten-topological-gauge-theories, p. 45, prose.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §8.5.4, prose.
Catalogue: qt-con-canonical-classifying-map-associated-to-a-flat-lattice-gauge. -/
instance : TopologicalSpace K.Realization :=
  TopologicalSpace.induced (fun x : K.Realization ↦ ⇑(x.1 : ι →₀ ℝ)) inferInstance

end AbstractSimplicialComplex

namespace ContinuousMap

/-- The restriction `σ ∘ f_*` of a singular simplex to the face spanned by the vertices `f`.
See more: dijkgraaf-witten-topological-gauge-theories, p. 45, prose.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §8.5.4, prose.
Catalogue: qt-con-canonical-classifying-map-associated-to-a-flat-lattice-gauge. -/
def restrictSimplex {X : Type*} [TopologicalSpace X] {m n : ℕ} (σ : C(stdSimplex ℝ (Fin n), X))
    (f : Fin m → Fin n) : C(stdSimplex ℝ (Fin m), X) :=
  σ.comp ⟨stdSimplex.map f, stdSimplex.continuous_map f⟩

end ContinuousMap

namespace UniversalPrincipalBundle
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (U : UniversalPrincipalBundle G)

/-- `g` is the holonomy of the path `c` in `BG`: `c` lifts to `EG` from `e₀` (vertex `0`)
to `g • e₀` (vertex `1`); for a loop at `* = [e₀]` this is `[c] ∈ π₁(BG, *) ≅ G`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §8.5.3, prose.
See more: dijkgraaf-witten-topological-gauge-theories, p. 43, prose.
Catalogue: qt-con-lattice-gauge-field-extracted-from-a-classifying-map. -/
def IsHolonomy (e₀ : U.E) (c : C(stdSimplex ℝ (Fin 2), U.base)) (g : G) : Prop :=
  ∃ c' : C(stdSimplex ℝ (Fin 2), U.E), (∀ t, Quotient.mk _ (c' t) = c t) ∧
    c' (stdSimplex.vertex 0) = e₀ ∧ c' (stdSimplex.vertex 1) = g • e₀

/-- The holonomy `g_σ` of a path `c` in `BG` (a chosen `g` with `U.IsHolonomy c g`).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §8.5.3, prose.
See more: dijkgraaf-witten-topological-gauge-theories, p. 43, prose.
Catalogue: qt-con-lattice-gauge-field-extracted-from-a-classifying-map. -/
def holonomy (e₀ : U.E) (c : C(stdSimplex ℝ (Fin 2), U.base)) : G :=
  Classical.epsilon (U.IsHolonomy e₀ c)

/-- The lattice gauge field of a classifying map `γ : M → BG` on a triangulation with edge
simplices `e i j` (from `V_i` to `V_j`) and vertices sent to `*`: `g i j = [γ ∘ e i j]`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §8.5.3, prose.
See more: dijkgraaf-witten-topological-gauge-theories, p. 43, prose.
Catalogue: qt-con-lattice-gauge-field-extracted-from-a-classifying-map. -/
def latticeGaugeField (e₀ : U.E) {ι M : Type*} [TopologicalSpace M] (γ : C(M, U.base))
    (e : ι → ι → C(stdSimplex ℝ (Fin 2), M)) (i j : ι) : G :=
  U.holonomy e₀ (γ.comp (e i j))

/-- The fixed choices behind the canonical classifying map: loops `u_g` at `*` of holonomy
`g`, 2-simplices `v(g, h)` filling `u_g, u_h, u_{gh}`, 3-simplices `w(g, h, k)` with faces
`v(h, k), v(gh, k), v(g, hk), v(g, h)`.
See more: dijkgraaf-witten-topological-gauge-theories, p. 45, prose.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §8.5.4, prose.
Catalogue: qt-con-canonical-classifying-map-associated-to-a-flat-lattice-gauge. -/
structure CanonicalFillings (e₀ : U.E) where
  /-- The path `u_g`. -/
  path : G → C(stdSimplex ℝ (Fin 2), U.base)
  isHolonomy_path (g : G) : U.IsHolonomy e₀ (path g) g
  /-- The filling `v(g, h)`. -/
  fill₂ : G → G → C(stdSimplex ℝ (Fin 3), U.base)
  fill₂_edge (g h : G) : (fill₂ g h).restrictSimplex ![0, 1] = path g ∧
    (fill₂ g h).restrictSimplex ![1, 2] = path h ∧
    (fill₂ g h).restrictSimplex ![0, 2] = path (g * h)
  /-- The filling `w(g, h, k)`. -/
  fill₃ : G → G → G → C(stdSimplex ℝ (Fin 4), U.base)
  fill₃_face (g h k : G) : (fill₃ g h k).restrictSimplex ![1, 2, 3] = fill₂ h k ∧
    (fill₃ g h k).restrictSimplex ![0, 2, 3] = fill₂ (g * h) k ∧
    (fill₃ g h k).restrictSimplex ![0, 1, 3] = fill₂ g (h * k) ∧
    (fill₃ g h k).restrictSimplex ![0, 1, 2] = fill₂ g h

/-- The canonical classifying map of a flat gauge field on the tetrahedron
`T = [v₀ < ⋯ < v₃]`: `w(g v₀ v₁, g v₁ v₂, g v₂ v₃)`.
See more: dijkgraaf-witten-topological-gauge-theories, p. 45, prose.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §8.5.4, prose.
Catalogue: qt-con-canonical-classifying-map-associated-to-a-flat-lattice-gauge. -/
def CanonicalFillings.simplex {U : UniversalPrincipalBundle G} {e₀ : U.E}
    (F : U.CanonicalFillings e₀)
    {ι : Type*} [LinearOrder ι] {K : AbstractSimplicialComplex ι} (g : K.LatticeGaugeField G)
    (T : Finset ι) (hT : T.card = 4) : C(stdSimplex ℝ (Fin 4), U.base) :=
  let v := T.orderEmbOfFin hT
  F.fill₃ (g (v 0) (v 1)) (g (v 1) (v 2)) (g (v 2) (v 3))

namespace CanonicalFillings
variable {U} {e₀ : U.E}

/-- The canonical map on an ordered `(n-1)`-simplex with edge labels `a i j`: the base point
`*` for a vertex, `u_{a₀₁}`, `v(a₀₁, a₁₂)`, `w(a₀₁, a₁₂, a₂₃)` (and `*` above dimension 3).
See more: dijkgraaf-witten-topological-gauge-theories, p. 45, prose.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §8.5.4, prose.
Catalogue: qt-con-canonical-classifying-map-associated-to-a-flat-lattice-gauge. -/
def piece (F : U.CanonicalFillings e₀) (n : ℕ) (a : Fin n → Fin n → G) :
    C(stdSimplex ℝ (Fin n), U.base) :=
  match n, a with
  | 2, a => F.path (a 0 1)
  | 3, a => F.fill₂ (a 0 1) (a 1 2)
  | 4, a => F.fill₃ (a 0 1) (a 1 2) (a 2 3)
  | _, _ => ContinuousMap.const _ (Quotient.mk _ e₀)

end CanonicalFillings
end UniversalPrincipalBundle

namespace AbstractSimplicialComplex.Realization
variable {ι : Type*} [DecidableEq ι] {K : AbstractSimplicialComplex ι}

/-- The coordinate `x ↦ x i` of `|K|` is continuous.
See more: dijkgraaf-witten-topological-gauge-theories, p. 45, prose.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §8.5.4, prose.
Catalogue: qt-con-canonical-classifying-map-associated-to-a-flat-lattice-gauge. -/
private theorem continuous_apply (i : ι) : Continuous fun x : K.Realization ↦ (x.1 : ι →₀ ℝ) i :=
  (_root_.continuous_apply i).comp continuous_induced_dom

/-- A point of `|K|` has nonnegative coordinates with sum `1`, supported on a face of `K`.
See more: dijkgraaf-witten-topological-gauge-theories, p. 45, prose.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §8.5.4, prose.
Catalogue: qt-con-canonical-classifying-map-associated-to-a-flat-lattice-gauge. -/
private theorem exists_face (x : K.Realization) :
    (∀ i, 0 ≤ (x.1 : ι →₀ ℝ) i) ∧ ∑ i ∈ x.1.support, (x.1 : ι →₀ ℝ) i = 1 ∧
      ∃ T ∈ K, x.1.support ⊆ T := by
  obtain ⟨s, hs, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.1 x.2
  obtain ⟨T, hT, rfl⟩ := hs
  let C : Set (ι →₀ ℝ) :=
    {y | (∀ i, 0 ≤ y i) ∧ (∀ i ∉ T, y i = 0) ∧ ∑ i ∈ T, y i = 1}
  have hC : Convex ℝ C := by
    intro y hy z hz a b ha hb hab
    refine ⟨fun i ↦ ?_, fun i hi ↦ ?_, ?_⟩
    · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hy.1 i)) (mul_nonneg hb (hz.1 i))
    · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hy.2.1 i hi, hz.2.1 i hi,
        mul_zero, add_zero]
    · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, sum_add_distrib,
        ← mul_sum, hy.2.2, hz.2.2, mul_one, hab]
  have hsub : ((T.image fun i ↦ Finsupp.single i (1 : ℝ) : Finset (ι →₀ ℝ)) : Set _) ⊆ C := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
    refine ⟨fun i ↦ ?_, fun i hi ↦ ?_, ?_⟩
    · rw [Finsupp.single_apply]; split_ifs; exacts [zero_le_one, le_rfl]
    · rw [Finsupp.single_apply, if_neg]; rintro rfl; exact hi hj
    · simp only [Finsupp.single_apply, sum_ite_eq, if_pos hj]
  have hxC := convexHull_min hsub hC hx
  have hsupp : x.1.support ⊆ T := fun i hi ↦ by
    by_contra h; exact Finsupp.mem_support_iff.1 hi (hxC.2.1 i h)
  refine ⟨hxC.1, ?_, T, hT, hsupp⟩
  rw [← hxC.2.2]
  exact sum_subset hsupp fun i _ hi ↦ Finsupp.notMem_support_iff.1 hi

end AbstractSimplicialComplex.Realization

namespace UniversalPrincipalBundle.CanonicalFillings
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {U : UniversalPrincipalBundle G} {e₀ : U.E} (F : U.CanonicalFillings e₀)

/-- Both ends of `u_g` are the base point `* = [e₀]`.
See more: dijkgraaf-witten-topological-gauge-theories, p. 45, prose.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §8.5.4, prose.
Catalogue: qt-con-canonical-classifying-map-associated-to-a-flat-lattice-gauge. -/
private theorem path_vertex (g : G) (i : Fin 2) :
    F.path g (stdSimplex.vertex i) = Quotient.mk _ e₀ := by
  obtain ⟨c, hc, h0, h1⟩ := F.isHolonomy_path g
  rw [← hc]
  fin_cases i
  · exact congrArg _ h0
  · exact (congrArg _ h1).trans (Quotient.sound (MulAction.mem_orbit _ g))

/-- A codimension-one face of the canonical map of a flat simplex is the canonical map of the
face.
See more: dijkgraaf-witten-topological-gauge-theories, p. 45, prose.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §8.5.4, prose.
Catalogue: qt-con-canonical-classifying-map-associated-to-a-flat-lattice-gauge. -/
private theorem restrictSimplex_piece_succAbove {n : ℕ} (hn : n + 1 ≤ 4)
    (a : Fin (n + 1) → Fin (n + 1) → G) (ha : ∀ i j k, a i j * a j k = a i k)
    (k : Fin (n + 1)) :
    (F.piece (n + 1) a).restrictSimplex k.succAbove =
      F.piece n fun i j ↦ a (k.succAbove i) (k.succAbove j) := by
  obtain _ | _ | _ | _ | n := n
  · ext p
    have := p.2.2
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_ne_one] at this
  · ext p
    have hp : p = stdSimplex.vertex 0 := by
      ext j
      fin_cases j
      have h := p.2.2
      rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
      show _ = (Pi.single (0 : Fin (0 + 1)) (1 : ℝ) : Fin (0 + 1) → ℝ) 0
      rw [Pi.single_eq_same]
      exact h
    subst hp
    show F.path (a 0 1) (stdSimplex.map k.succAbove (stdSimplex.vertex 0)) = _
    rw [stdSimplex.map_vertex]
    exact F.path_vertex _ _
  · fin_cases k
    · have e : (Fin.succAbove 0 : Fin 2 → Fin 3) = ![1, 2] := by
        funext i; fin_cases i <;> rfl
      simp only [Fin.zero_eta, e]
      exact (F.fill₂_edge _ _).2.1
    · have e : (Fin.succAbove 1 : Fin 2 → Fin 3) = ![0, 2] := by
        funext i; fin_cases i <;> rfl
      simp only [Fin.mk_one, e]
      exact (F.fill₂_edge _ _).2.2.trans (congrArg F.path (ha 0 1 2))
    · have e : (Fin.succAbove 2 : Fin 2 → Fin 3) = ![0, 1] := by
        funext i; fin_cases i <;> rfl
      simp only [Fin.reduceFinMk, e]
      exact (F.fill₂_edge _ _).1
  · fin_cases k
    · have e : (Fin.succAbove 0 : Fin 3 → Fin 4) = ![1, 2, 3] := by
        funext i; fin_cases i <;> rfl
      simp only [Fin.zero_eta, e]
      exact (F.fill₃_face _ _ _).1
    · have e : (Fin.succAbove 1 : Fin 3 → Fin 4) = ![0, 2, 3] := by
        funext i; fin_cases i <;> rfl
      simp only [Fin.mk_one, e]
      exact (F.fill₃_face _ _ _).2.1.trans (congrArg (F.fill₂ · _) (ha 0 1 2))
    · have e : (Fin.succAbove 2 : Fin 3 → Fin 4) = ![0, 1, 3] := by
        funext i; fin_cases i <;> rfl
      simp only [Fin.reduceFinMk, e]
      exact (F.fill₃_face _ _ _).2.2.1.trans (congrArg (F.fill₂ _) (ha 1 2 3))
    · have e : (Fin.succAbove 3 : Fin 3 → Fin 4) = ![0, 1, 2] := by
        funext i; fin_cases i <;> rfl
      simp only [Fin.reduceFinMk, e]
      exact (F.fill₃_face _ _ _).2.2.2
  · omega

/-- Every face of the canonical map of a flat simplex (of dimension at most 3) is the canonical
map of the face.
See more: dijkgraaf-witten-topological-gauge-theories, p. 45, prose.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §8.5.4, prose.
Catalogue: qt-con-canonical-classifying-map-associated-to-a-flat-lattice-gauge. -/
private theorem restrictSimplex_piece {m n : ℕ} (hn : n ≤ 4) (a : Fin n → Fin n → G)
    (ha : ∀ i j k, a i j * a j k = a i k) (f : Fin m → Fin n) (hf : StrictMono f) :
    (F.piece n a).restrictSimplex f = F.piece m fun i j ↦ a (f i) (f j) := by
  induction n generalizing m with
  | zero =>
    obtain rfl : m = 0 := by
      simpa only [Fintype.card_fin, Fintype.card_eq_zero, nonpos_iff_eq_zero] using
        Fintype.card_le_of_injective f hf.injective
    ext p
    have := p.2.2
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_ne_one] at this
  | succ n ih =>
    by_cases hmn : m = n + 1
    · subst hmn
      obtain rfl : f = id := by
        rw [orderEmbOfFin_unique (card_fin _) (fun _ ↦ mem_univ _) hf,
          ← orderEmbOfFin_unique (card_fin _) (fun _ ↦ mem_univ _) strictMono_id]
      ext p
      simp only [ContinuousMap.restrictSimplex, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk, stdSimplex.map_id_apply, id]
    · obtain ⟨k, hk⟩ : ∃ k, ∀ i, f i ≠ k := by
        by_contra h
        push Not at h
        have := Fintype.card_le_of_surjective f fun k ↦ (h k).imp fun _ ↦ id
        have := Fintype.card_le_of_injective f hf.injective
        simp only [Fintype.card_fin] at *
        omega
      choose f' hf' using fun i ↦ Fin.exists_succAbove_eq (hk i)
      have hf'm : StrictMono f' := fun i j hij ↦
        (Fin.strictMono_succAbove k).lt_iff_lt.1 (by rw [hf', hf']; exact hf hij)
      have hff' : f = k.succAbove ∘ f' := funext fun i ↦ (hf' i).symm
      have hcomp : (F.piece (n + 1) a).restrictSimplex f =
          ((F.piece (n + 1) a).restrictSimplex k.succAbove).restrictSimplex f' := by
        ext p
        simp only [ContinuousMap.restrictSimplex, ContinuousMap.comp_apply,
          ContinuousMap.coe_mk, stdSimplex.map_comp_apply, hff']
      rw [hcomp, F.restrictSimplex_piece_succAbove (by omega) a ha k,
        ih (by omega) (fun i j ↦ a (k.succAbove i) (k.succAbove j))
        (fun i j l ↦ ha _ _ _) f' hf'm]
      simp only [hff', Function.comp_apply]

section OnFace
variable {ι : Type*} [LinearOrder ι] {K : AbstractSimplicialComplex ι}

/-- For a flat field on `K` of dimension at most 3, reading the canonical map on any face `T`
containing the support of `x` (barycentric coordinates `p`) gives the same point as reading it
on the support itself (barycentric coordinates `q`).
See more: dijkgraaf-witten-topological-gauge-theories, p. 45, prose.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §8.5.4, prose.
Catalogue: qt-con-canonical-classifying-map-associated-to-a-flat-lattice-gauge. -/
private theorem onFace_eq (g : K.LatticeGaugeField G) (hg : g.IsFlat)
    (hK : ∀ s ∈ K, s.card ≤ 4) {T : Finset ι} (hTK : T ∈ K) {n : ℕ} (hT : T.card = n)
    (x : ι →₀ ℝ) (hx : x.support ⊆ T) (p : stdSimplex ℝ (Fin n))
    (hp : ∀ j, p j = x (T.orderEmbOfFin hT j)) (q : stdSimplex ℝ (Fin x.support.card))
    (hq : ∀ j, q j = x (x.support.orderEmbOfFin rfl j)) :
    F.piece n (fun i j ↦ g (T.orderEmbOfFin hT i) (T.orderEmbOfFin hT j)) p =
      F.piece _ (fun i j ↦ g (x.support.orderEmbOfFin rfl i) (x.support.orderEmbOfFin rfl j))
        q := by
  let e := T.orderIsoOfFin hT
  let f : Fin x.support.card → Fin n := fun i ↦
    e.symm ⟨x.support.orderEmbOfFin rfl i, hx (x.support.orderEmbOfFin_mem rfl i)⟩
  have hvf : ∀ i, T.orderEmbOfFin hT (f i) = x.support.orderEmbOfFin rfl i := fun i ↦ by
    rw [← coe_orderIsoOfFin_apply]
    exact congrArg Subtype.val (e.apply_symm_apply _)
  have hf : StrictMono f := fun i j hij ↦ e.symm.strictMono <| by
    show x.support.orderEmbOfFin rfl i < x.support.orderEmbOfFin rfl j
    exact (x.support.orderEmbOfFin rfl).strictMono hij
  have hbary : p = stdSimplex.map f q := by
    ext j
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    by_cases hj : ∃ i, f i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [sum_eq_single_of_mem i ?_ ?_]
      rotate_left
      · simp only [mem_filter, mem_univ, true_and]
      · intro b hb hne
        simp only [mem_filter, mem_univ, true_and] at hb
        exact absurd (hf.injective hb) hne
      rw [hp, hq, hvf]
    · push Not at hj
      rw [sum_eq_zero fun i hi ↦ absurd (mem_filter.1 hi).2 (hj i), hp]
      refine Finsupp.notMem_support_iff.1 fun hmem ↦ ?_
      obtain ⟨i, hi⟩ := (x.support.orderIsoOfFin rfl).surjective ⟨_, hmem⟩
      refine hj i ((T.orderEmbOfFin hT).injective ?_)
      rw [hvf, ← coe_orderIsoOfFin_apply, hi]
  have hmul : ∀ {i j k : ι}, i ∈ T → j ∈ T → k ∈ T → g i j * g j k = g i k := by
    intro i j k hi hj hk
    have hmem : ({i, j, k} : Finset ι) ∈ K := K.isRelLowerSet_faces.mem_of_le hTK
      (fun x hx ↦ by
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption) (insert_nonempty _ _)
    have h := hg i j k hmem
    rwa [AbstractSimplicialComplex.LatticeGaugeField.curvature, g.map_swap i k,
      mul_inv_eq_one] at h
  have hflat : ∀ i j k, g (T.orderEmbOfFin hT i) (T.orderEmbOfFin hT j) *
      g (T.orderEmbOfFin hT j) (T.orderEmbOfFin hT k) =
        g (T.orderEmbOfFin hT i) (T.orderEmbOfFin hT k) := fun i j k ↦
    hmul (T.orderEmbOfFin_mem hT i) (T.orderEmbOfFin_mem hT j) (T.orderEmbOfFin_mem hT k)
  rw [hbary]
  change (F.piece n _).restrictSimplex f q = _
  rw [F.restrictSimplex_piece (hT ▸ hK T hTK) _ hflat f hf]
  simp only [hvf]

end OnFace

end UniversalPrincipalBundle.CanonicalFillings

namespace AbstractSimplicialComplex
variable {ι : Type*} [LinearOrder ι] {K : AbstractSimplicialComplex ι}

namespace Realization

/-- The barycentric coordinates `(x(v₀), …, x(v_{n-1}))` of a point of `|K|` supported on
`T = [v₀ < ⋯ < v_{n-1}]`.
See more: dijkgraaf-witten-topological-gauge-theories, p. 45, prose.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §8.5.4, prose.
Catalogue: qt-con-canonical-classifying-map-associated-to-a-flat-lattice-gauge. -/
def bary (T : Finset ι) {n : ℕ} (hT : T.card = n) (x : K.Realization) (hx : x.1.support ⊆ T) :
    stdSimplex ℝ (Fin n) :=
  ⟨fun j ↦ (x.1 : ι →₀ ℝ) (T.orderEmbOfFin hT j), fun j ↦ (exists_face x).1 _, by
    have hs : ∑ i ∈ T, (x.1 : ι →₀ ℝ) i = 1 :=
      (sum_subset hx fun i _ hi ↦ Finsupp.notMem_support_iff.1 hi).symm.trans (exists_face x).2.1
    refine Eq.trans ?_ ((sum_coe_sort T _).trans hs)
    exact Fintype.sum_equiv (T.orderIsoOfFin hT).toEquiv _ _ fun j ↦ rfl⟩

end Realization

/-- The characteristic map `Δⁿ⁻¹ → |K|`, `p ↦ Σ pⱼ e_{vⱼ}`, of the face `T = [v₀ < ⋯ < v_{n-1}]`
of `K`.
See more: dijkgraaf-witten-topological-gauge-theories, p. 45, prose.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §8.5.4, prose.
Catalogue: qt-con-canonical-classifying-map-associated-to-a-flat-lattice-gauge. -/
def simplexMap {T : Finset ι} (hTK : T ∈ K) {n : ℕ} (hT : T.card = n) :
    C(stdSimplex ℝ (Fin n), K.Realization) where
  toFun p := ⟨∑ j, p j • Finsupp.single (T.orderEmbOfFin hT j) (1 : ℝ), by
    refine Geometry.SimplicialComplex.convexHull_subset_space
      (K := Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex)
      (s := T.image fun i ↦ Finsupp.single i (1 : ℝ)) (Set.mem_image_of_mem _ hTK) ?_
    refine (convex_convexHull ℝ _).sum_mem (fun j _ ↦ p.2.1 j) p.2.2 fun j _ ↦ ?_
    exact subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _
      (T.orderEmbOfFin_mem hT j)))⟩
  continuous_toFun := by
    refine continuous_induced_rng.2 ?_
    show Continuous fun p : stdSimplex ℝ (Fin n) ↦
      ⇑(∑ j, p j • Finsupp.single (T.orderEmbOfFin hT j) (1 : ℝ))
    simp only [Finsupp.coe_finsetSum, Finsupp.coe_smul]
    exact continuous_finsetSum _ fun j _ ↦
      ((_root_.continuous_apply j).comp continuous_subtype_val).smul continuous_const

end AbstractSimplicialComplex

namespace UniversalPrincipalBundle.CanonicalFillings
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {U : UniversalPrincipalBundle G} {e₀ : U.E}

section CanonicalMap
open AbstractSimplicialComplex
variable (F : U.CanonicalFillings e₀) {ι : Type*} [LinearOrder ι] {K : AbstractSimplicialComplex ι}

/-- The canonical map read on the face `T = [v₀ < ⋯ < v_{n-1}]` at a point `x` of `|K|`
supported on `T`: `piece` of the labels `g vᵢ vⱼ` at the barycentric coordinates of `x`.
See more: dijkgraaf-witten-topological-gauge-theories, p. 45, prose.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §8.5.4, prose.
Catalogue: qt-con-canonical-classifying-map-associated-to-a-flat-lattice-gauge. -/
def onFace (g : K.LatticeGaugeField G) (T : Finset ι) {n : ℕ} (hT : T.card = n)
    (x : K.Realization) (hx : x.1.support ⊆ T) : U.base :=
  F.piece n (fun i j ↦ g (T.orderEmbOfFin hT i) (T.orderEmbOfFin hT j))
    (Realization.bary T hT x hx)

/-- The canonical classifying map `γ : |K| → BG` of a flat lattice gauge field `g` on a finite
complex `K` of dimension at most 3: on the simplex `[v₀ < ⋯ < v_{n-1}]` of `K` it is `*`,
`u_{g v₀v₁}`, `v(g v₀v₁, g v₁v₂)` or `w(g v₀v₁, g v₁v₂, g v₂v₃)` in barycentric coordinates;
these agree on common faces because `g` is flat.
See more: dijkgraaf-witten-topological-gauge-theories, p. 45, prose.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §8.5.4, prose.
Catalogue: qt-con-canonical-classifying-map-associated-to-a-flat-lattice-gauge. -/
def canonicalMap [Finite ι] (hK : ∀ s ∈ K, s.card ≤ 4) (g : K.LatticeGaugeField G)
    (hg : g.IsFlat) : C(K.Realization, U.base) where
  toFun x := F.onFace g x.1.support rfl x subset_rfl
  continuous_toFun := by
    let C : {T // T ∈ K} → Set K.Realization := fun T ↦ {x | x.1.support ⊆ T.1}
    have : Finite (Finset ι) := by have := Fintype.ofFinite ι; infer_instance
    refine LocallyFinite.continuous (f := C) (locallyFinite_of_finite _) ?_ (fun T ↦ ?_)
      (fun T ↦ ?_)
    · refine Set.eq_univ_of_forall fun x ↦ ?_
      obtain ⟨T, hT, hxT⟩ := (Realization.exists_face x).2.2
      exact Set.mem_iUnion.2 ⟨⟨T, hT⟩, hxT⟩
    · have : C T = ⋂ i, ⋂ (_ : i ∉ T.1), {x | (x.1 : ι →₀ ℝ) i = 0} := by
        ext x
        simp only [C, Set.mem_ofPred_eq, Set.mem_iInter]
        exact ⟨fun h i hi ↦ Finsupp.notMem_support_iff.1 fun h' ↦ hi (h h'),
          fun h i hi ↦ by_contra fun h' ↦ Finsupp.mem_support_iff.1 hi (h i h')⟩
      rw [this]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
        isClosed_eq (Realization.continuous_apply i) continuous_const
    · rw [continuousOn_iff_continuous_domRestrict]
      have hc : Continuous fun y : C T ↦ Realization.bary T.1 rfl y.1 y.2 :=
        Continuous.subtype_mk (continuous_pi fun j ↦
          (Realization.continuous_apply _).comp continuous_subtype_val) _
      exact ((F.piece _ _).continuous.comp hc).congr fun y ↦
        F.onFace_eq g hg hK T.2 rfl y.1.1 y.2 _ (fun _ ↦ rfl) _ (fun _ ↦ rfl)

end CanonicalMap
end UniversalPrincipalBundle.CanonicalFillings

namespace TopCat
/-- `W = Π_i W(T_i)^{t_i}` for `[M] = Σ t_i T_i`, `W(T_i) = α(γ|T_i)` the value of a 3-cochain.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (8.70).
Catalogue: qt-def-topological-action-as-a-product-of-tetrahedron-weights. -/
def tetrahedronProduct {X : TopCat.{u}} {A ι : Type*} [CommGroup A]
    (α : (toSSet.obj X) _⦋3⦌ → A) (σ : ι → (toSSet.obj X) _⦋3⦌) (c : ι →₀ ℤ) :
    A :=
  c.prod fun T t ↦ α (σ T) ^ t

end TopCat

namespace DijkgraafWitten
variable {ι : Type*} [LinearOrder ι] {K : AbstractSimplicialComplex ι} {G A : Type*} [Group G]
  [CommGroup A]

/-- The action `W(M) = Π_i W(T_i)^{ε_i}` of an oriented triangulated `M`, possibly with
boundary, from the tetrahedra `T_i ∈ facets`, their signs `ε_i` and weights `W(T_i)`.
See more: dijkgraaf-witten-topological-gauge-theories, Eq. (6.25).
Catalogue: qt-def-topological-action-as-a-product-over-simplices-for-manifolds. -/
def latticeAction (W : Finset ι → A) (facets : Finset (Finset ι)) (ε : Finset ι → ℤˣ) :
    A :=
  ∏ T ∈ facets, W T ^ (ε T : ℤ)

/-- The weight `W(T) = α(g, h, k)` of `T = [v₀ < ⋯ < v₃]`, `g = g v₀ v₁`,
`h = g v₁ v₂`, `k = g v₂ v₃` (edges from `v₀` carry `g, gh, ghk` when flat); `1` unless
`T` has 4 vertices.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (8.71), Fig. 21.
See more: dijkgraaf-witten-topological-gauge-theories, Eq. (6.26), Fig. 2.
Catalogue: qt-def-explicit-tetrahedron-weight-w-t-alpha-g-h-k. -/
def tetrahedronWeight (α : (Fin 3 → G) → A) (g : K.LatticeGaugeField G) (T : Finset ι) :
    A :=
  if hT : T.card = 4 then
    let v := T.orderEmbOfFin hT
    α ![g (v 0) (v 1), g (v 1) (v 2), g (v 2) (v 3)]
  else 1

/-- `α` is in symmetric gauge: `α(g, g⁻¹, h) = α(g, h, h⁻¹) = 1` for all `g, h`.
See more: dijkgraaf-witten-topological-gauge-theories, Eq. (6.30).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (8.75)-(8.76), prose.
Catalogue: qt-def-a-symmetric-real-gauge-choice-for-the-3-cocycle. -/
def IsSymmetricGauge (α : (Fin 3 → G) → A) : Prop :=
  ∀ g h : G, α ![g, g⁻¹, h] = 1 ∧ α ![g, h, h⁻¹] = 1

end DijkgraafWitten
