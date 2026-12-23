/-
Tests for extended surfaces with coloured marked points.
-/
import Canon.FurtherNotions.MarkedExtendedSurface
import Canon.Lemmas.Bordism.MarkedMorphismLaws
import Canon.Lemmas.Bordism.PushLagrangian
import Canon.Lemmas.Bordism.StandardSurfaceObj
import Canon.Lemmas.Bordism.TorusIntersectionForm
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.RealLagrangian
import Canon.Lemmas.FurtherNotions.RationalLagrangian
import Canon.Lemmas.Topology.TorusChain.Genus

/-!
# Tests for extended surfaces with coloured marked points

* The example: the torus `ℝ² / ℤ²` with the line of a winding class, marked at some of its points
  with a direction and a colour at each.
* There can be any number of marked points, with any colours, and none; this holds for the torus,
  the sphere and every other surface that is not empty.
* Every closed oriented surface occurs, for example that of genus `g`.  On the boundary of a
  handlebody one can take the subspace of the classes that extend over the handlebody.
* The subspace has half the dimension of the first cohomology.  Over the torus it is a line, and
  every line occurs.  So the torus with the zero subspace and the torus with its whole first
  cohomology are no such surfaces.
* The marked points, their directions and their colours are part of the surface: on the torus, two
  choices give the same surface exactly when they are equal.  Directions are rays, neither lines nor
  vectors: a tangent vector and its double give the same surface, a tangent vector and its opposite
  do not.
* Without marked points the surface is an extended surface and nothing more.
* The e-surfaces of Gilmer, Masbaum and van Wamelen, which have a Lagrangian subspace of the first
  rational cohomology and colours up to `p - 2`, are those of these surfaces whose colours are at
  most `p - 2` and whose subspace is spanned by rational classes.
* The points of colour `0` can be erased; this changes nothing exactly when there are none.
* The marked surfaces of Andersen and Ueno, which have a Lagrangian subgroup of the first integral
  homology and no colours, are those of these surfaces whose marked points have the colour `0` and
  whose subspace is the real span of such a subgroup.
-/

namespace FurtherNotions.MarkedExtendedSurface

open AlgebraicTopology BordismB FarTopology.ConformalBlocks Set
open Manifold.FlatTorus (not_isLagrangian_periodForm_bot not_isLagrangian_periodForm_top
  isLagrangian_periodForm_span_singleton)
open scoped Manifold

section Torus

/-- The torus `ℝ² / ℤ²` with the line of the class `u`, without marked points. -/
noncomputable abbrev lineTorus (u : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1)
    (hu : u ≠ 0) : ExtendedSurface :=
  ⟨flatTorus, Submodule.span ℝ {u}, _, isIntersectionForm_flatTorus_periodForm ℝ,
    isLagrangian_periodForm_span_singleton hu⟩

variable {u : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1} (hu : u ≠ 0)

/-- The torus `ℝ² / ℤ²` with the line of the class `u`, marked at the points of `P` with the ray of
the vector `v` and the colour `c` at each of them. -/
noncomputable def torus (P : Finset (Manifold.FlatTorus 2)) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ≠ 0) (c : ℕ) : MarkedExtendedSurface where
  toExtendedSurface := lineTorus u hu
  points := P
  ray _ := rayOfNeZero ℝ v hv
  colour _ := c

/-- **The marked points are part of the surface.** -/
theorem torus_points_eq_iff (P Q : Finset (Manifold.FlatTorus 2)) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ≠ 0) (c : ℕ) : torus hu P hv c = torus hu Q hv c ↔ P = Q :=
  ⟨fun h => eq_of_heq (mk.inj h).2.1, fun h => h ▸ rfl⟩

/-- **The direction at a marked point is part of the surface, as a ray.** -/
theorem torus_ray_eq_iff (q : Manifold.FlatTorus 2) {v w : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0)
    (hw : w ≠ 0) (c : ℕ) : torus hu {q} hv c = torus hu {q} hw c ↔ SameRay ℝ v w := by
  refine ⟨fun h => (ray_eq_iff hv hw).1 ?_, fun h => ?_⟩
  · exact congrFun (eq_of_heq (mk.inj h).2.2.1) ⟨q, Finset.mem_singleton_self q⟩
  · exact congrArg (fun r => (⟨lineTorus u hu, {q}, fun _ => r, fun _ => c⟩ :
      MarkedExtendedSurface)) ((ray_eq_iff hv hw).2 h)

/-- A tangent vector and its double give the same surface, a tangent vector and its opposite give
different ones. -/
theorem torus_ray_smul_neg (q : Manifold.FlatTorus 2) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0)
    (c : ℕ) :
    torus hu {q} hv c = torus hu {q} (smul_ne_zero (two_ne_zero (α := ℝ)) hv) c ∧
      torus hu {q} hv c ≠ torus hu {q} (neg_ne_zero.2 hv) c :=
  ⟨(torus_ray_eq_iff hu q hv _ c).2 (SameRay.sameRay_pos_smul_right v two_pos),
    fun h => hv (eq_zero_of_sameRay_self_neg ((torus_ray_eq_iff hu q hv _ c).1 h))⟩

/-- On every surface the opposite of the direction at a marked point is another direction: it is a
ray and no line. -/
theorem ray_ne_neg (Y : MarkedExtendedSurface) (x : Y.points) : Y.ray x ≠ -Y.ray x :=
  Module.Ray.ne_neg_self _

/-- **The colour of a marked point is part of the surface.** -/
theorem torus_colour_eq_iff (q : Manifold.FlatTorus 2) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0)
    (c d : ℕ) : torus hu {q} hv c = torus hu {q} hv d ↔ c = d :=
  ⟨fun h => congrFun (eq_of_heq (mk.inj h).2.2.2) ⟨q, Finset.mem_singleton_self q⟩,
    fun h => h ▸ rfl⟩

/-- **Any number of marked points, with any colours**: for all `c₁, …, cₙ` the torus with the line
of `u` can be marked at `n` points of these colours. -/
theorem exists_colour_eq {n : ℕ} (c : Fin n → ℕ) :
    ∃ (S : MarkedExtendedSurface) (e : Fin n ≃ S.points),
      S.toExtendedSurface = lineTorus u hu ∧ ∀ i, S.colour (e i) = c i := by
  have := Manifold.FlatTorus.infinite_two
  obtain ⟨P, hP⟩ := Infinite.exists_subset_card_eq (Manifold.FlatTorus 2) n
  let e := (P.equivFinOfCardEq hP).symm
  exact ⟨{ torus hu P Manifold.FlatTorus.single_zero_one_ne_zero 0 with colour := c ∘ e.symm }, e,
    rfl, fun i => congrArg c (e.symm_apply_apply i)⟩

/-- **Over the torus the subspace is a line**, and every line occurs. -/
theorem exists_lagrangian_torus_iff
    (L : Submodule ℝ (singularCohomologyB ℝ flatTorus.carrier ℝ 1)) :
    (∃ Y : MarkedExtendedSurface, Y.surface = flatTorus ∧
      HEq Y.lagrangian L) ↔ ∃ u ≠ 0, L = Submodule.span ℝ {u} := by
  constructor
  · rintro ⟨⟨⟨M, N, β, hβ, hN⟩, P, r, c⟩, h, hL⟩
    cases h
    cases hL
    obtain rfl := hβ.eq (k := 1) (isIntersectionForm_flatTorus_periodForm ℝ)
    obtain ⟨u, hu, h0⟩ := N.ne_bot_iff.1 fun h => not_isLagrangian_periodForm_bot ℝ (h ▸ hN)
    have hle : Submodule.span ℝ {u} ≤ N := (Submodule.span_singleton_le_iff_mem u N).2 hu
    exact ⟨u, h0, le_antisymm ((isLagrangian_periodForm_span_singleton h0).2 N hle hN.1) hle⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨lineTorus u hu, rfl, HEq.rfl⟩

/-- **Two failures**: neither the torus with the zero subspace nor the torus with its whole first
cohomology is such a surface. -/
theorem not_heq_lagrangian_torus (Y : MarkedExtendedSurface)
    (h : Y.surface = flatTorus) :
    ¬ HEq Y.lagrangian
        (⊥ : Submodule ℝ (singularCohomologyB ℝ flatTorus.carrier ℝ 1)) ∧
      ¬ HEq Y.lagrangian
        (⊤ : Submodule ℝ (singularCohomologyB ℝ flatTorus.carrier ℝ 1)) := by
  obtain ⟨⟨M, N, β, hβ, hN⟩, P, r, c⟩ := Y
  cases h
  obtain rfl := hβ.eq (k := 1) (isIntersectionForm_flatTorus_periodForm ℝ)
  exact ⟨fun h => not_isLagrangian_periodForm_bot ℝ (eq_of_heq h ▸ hN),
    fun h => not_isLagrangian_periodForm_top ℝ (eq_of_heq h ▸ hN)⟩

end Torus

/-- A closed surface with a point has infinitely many. -/
private theorem infinite_carrier (M : BordismB.ClosedOrientedManifold 2) [Nonempty M.carrier] :
    Infinite M.carrier := by
  obtain ⟨x⟩ := ‹Nonempty M.carrier›
  let e := chartAt (EuclideanSpace ℝ (Fin 2)) x
  have h : e.target.Infinite :=
    infinite_of_mem_nhds (e x) (e.open_target.mem_nhds (e.map_source (mem_chart_source _ x)))
  rw [← e.image_source_eq_target] at h
  exact infinite_univ_iff.1 (h.of_image.mono (subset_univ _))

/-- **Every surface can be marked**: on an extended surface with a point, for example the sphere,
there are `n` points with any given colours `c₁, …, cₙ`. -/
theorem exists_toExtendedSurface_eq (Y : ExtendedSurface) [Nonempty Y.surface.carrier] {n : ℕ}
    (c : Fin n → ℕ) : ∃ (S : MarkedExtendedSurface) (e : Fin n ≃ S.points),
      S.toExtendedSurface = Y ∧ ∀ i, S.colour (e i) = c i := by
  have := infinite_carrier Y.surface
  obtain ⟨P, hP⟩ := Infinite.exists_subset_card_eq Y.surface.carrier n
  let e := (P.equivFinOfCardEq hP).symm
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 2))
  exact ⟨⟨Y, P, fun _ => rayOfNeZero ℝ v hv, c ∘ e.symm⟩, e, rfl,
    fun i => congrArg c (e.symm_apply_apply i)⟩

/-- **Every closed oriented surface** is the surface of one without marked points. -/
theorem exists_surface_eq (M : BordismB.ClosedOrientedManifold 2) :
    ∃ Y : ExtendedSurface, (unmarked Y).surface = M := by
  obtain ⟨β, hβ⟩ := CurveGlueing.exists_isCupPairing_one ℝ M
  have := singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) M.carrier
  obtain ⟨L, hL, h⟩ := wellFounded_gt.has_min
    {L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1) | ∀ a ∈ L, ∀ b ∈ L, β a b = 0}
    ⟨⊥, fun a ha b _ => by simp [(Submodule.mem_bot ℝ).1 ha]⟩
  exact ⟨⟨M, L, β, hβ, hL, fun N hN hLN => not_lt_iff_le_imp_ge.1 (h N hLN) hN⟩, rfl⟩

/-- The example `Σ_g`: a surface of genus `g + 1` without marked points. -/
theorem exists_isOfType (g : ℕ) :
    ∃ Y : ExtendedSurface, Surface.IsOfType (unmarked Y).surface.carrier (g + 1) 0 0 :=
  have ⟨Y, hY⟩ := exists_surface_eq (StandardSurface.bordismObj (g + 1))
  ⟨Y, hY ▸ StandardSurface.TorusChain.Genus.isOfType_succ g⟩

/-- The example of a handlebody: the boundary of a compact oriented 3-manifold `H`, with the
subspace of the classes that extend over `H`.  These are dual to the classes of the first homology
that vanish in `H`. -/
theorem exists_lagrangian_heq_range {M : BordismB.ClosedOrientedManifold 2}
    (H : BordismB (.empty 2) M) : ∃ Y : ExtendedSurface, (unmarked Y).surface = M ∧
      HEq (unmarked Y).lagrangian (LinearMap.range (singularCohomologyB.map ℝ ℝ 1 H.outEnd)) := by
  obtain ⟨β, hβ⟩ := CurveGlueing.exists_isCupPairing_one ℝ M
  obtain ⟨β₀, hβ₀, hL₀⟩ := ExtendedSurface.empty.isLagrangian
  have : Subsingleton (singularCohomologyB ℝ ExtendedSurface.empty.surface.carrier ℝ 1) := by
    have := isEmpty_singularSimplex (X := (ClosedOrientedManifold.empty 2).carrier) 1
    change Subsingleton (singularCohomologyB ℝ (ClosedOrientedManifold.empty 2).carrier ℝ 1)
    unfold singularCohomologyB
    infer_instance
  rw [Subsingleton.elim ExtendedSurface.empty.lagrangian ⊤] at hL₀
  exact ⟨⟨M, _, β, hβ, H.isLagrangianB_pushLagrangian hβ₀ hβ hL₀⟩, rfl,
    heq_of_eq <| show H.pushLagrangian ⊤ = _ by
      rw [BordismB.pushLagrangian, Submodule.comap_top, Submodule.map_top]⟩

/-- **The subspace has half the dimension** of the first cohomology. -/
theorem two_mul_finrank_lagrangian (Y : MarkedExtendedSurface) :
    2 * Module.finrank ℝ Y.lagrangian =
      Module.finrank ℝ (singularCohomologyB ℝ Y.surface.carrier ℝ 1) :=
  have ⟨_, hβ, hL⟩ := Y.isLagrangian
  have := singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) Y.surface.carrier
  hL.two_mul_finrank hβ.isAlt hβ.nondegenerate

/-- **Without marked points** the surface is an extended surface and nothing more. -/
theorem eq_unmarked_iff (Y : MarkedExtendedSurface) :
    Y = Y.toExtendedSurface ↔ Y.points = ∅ := by
  refine ⟨fun h => h ▸ rfl, fun h => ?_⟩
  obtain ⟨Y, P, r, c⟩ := Y
  obtain rfl : P = ∅ := h
  simp only [unmarked, mk.injEq, heq_eq_eq, true_and]
  exact ⟨funext fun p => absurd p.2 (Finset.notMem_empty _),
    funext fun p => absurd p.2 (Finset.notMem_empty _)⟩

/-- An integral class lies in the Lagrangian subgroup of a marked surface exactly when its real
class lies in the real span of the subgroup. -/
theorem mem_lagrangian_iff_mem_span (S : MarkedSurface)
    (a : singularCohomologyB ℤ S.surface.carrier ℤ 1) :
    a ∈ S.lagrangian ↔ intClassMap S.surface.carrier 1 a ∈
      Submodule.span ℝ (intClassMap S.surface.carrier 1 '' S.lagrangian) := by
  refine ⟨fun h => Submodule.subset_span ⟨a, h, rfl⟩, fun h =>
    S.mem_lagrangian_of_forall_cupForm_eq_zero a fun b hb => ?_⟩
  obtain ⟨β, hβ, hL⟩ := isLagrangianB_span_intClassMap S
  have h₀ := hL.1 _ h _ (Submodule.subset_span ⟨b, hb, rfl⟩)
  rw [cupPairing_apply_intClassMap S hβ] at h₀
  exact_mod_cast h₀

/-- The extended surface of a marked surface of Andersen and Ueno, with the same marked points and
directions and with all colours `0`: its subspace is the real span of the Lagrangian subgroup. -/
noncomputable def ofMarkedSurface (S : MarkedSurface) : MarkedExtendedSurface where
  surface := S.surface
  lagrangian := Submodule.span ℝ (intClassMap S.surface.carrier 1 '' S.lagrangian)
  isLagrangian := isLagrangianB_span_intClassMap S
  points := S.points
  ray := S.ray
  colour _ := 0

/-- **The marked surfaces of Andersen and Ueno** are, one to one, the extended surfaces whose marked
points have the colour `0` and whose subspace is the real span of a Lagrangian subgroup of the first
integral homology, taken component by component. -/
theorem bijOn_ofMarkedSurface : BijOn ofMarkedSurface univ
    {Y | (∀ p, Y.colour p = 0) ∧ ∃ L, Y.surface.IsCupLagrangian L ∧
      Y.lagrangian = Submodule.span ℝ (intClassMap Y.surface.carrier 1 '' L)} := by
  refine ⟨fun S _ => ⟨fun _ => rfl, S.lagrangian, S.isIntegralLagrangian, rfl⟩,
    fun S _ S' _ h => ?_, ?_⟩
  · have hS := mem_lagrangian_iff_mem_span S
    have hS' := mem_lagrangian_iff_mem_span S'
    obtain ⟨M, P, V, L, hL⟩ := S
    obtain ⟨M', P', V', L', hL'⟩ := S'
    obtain ⟨hY, hP, hV, -⟩ := mk.inj h
    obtain ⟨rfl, hspan⟩ := ExtendedSurface.mk.inj hY
    obtain rfl := eq_of_heq hP
    obtain rfl := eq_of_heq hV
    obtain rfl : L = L' := Submodule.ext fun a => (hS a).trans
      ((iff_of_eq (congrArg (intClassMap M.carrier 1 a ∈ ·) (eq_of_heq hspan))).trans
        (hS' a).symm)
    rfl
  · rintro ⟨⟨M, N, _⟩, P, V, c⟩ ⟨hc, hN⟩
    obtain ⟨L, hL, rfl⟩ : ∃ L, M.IsCupLagrangian L ∧
      N = Submodule.span ℝ (intClassMap M.carrier 1 '' L) := hN
    obtain rfl : c = fun _ => 0 := funext hc
    exact ⟨⟨M, P, V, L, hL⟩, mem_univ _, rfl⟩

section ESurface

/-- The **e-surfaces** of Gilmer, Masbaum and van Wamelen for the odd number `p`: closed oriented
surfaces with a Lagrangian subspace of the first rational cohomology and finitely many points, each
with a direction and a colour from `0` to `p - 2`. -/
structure ESurface (p : ℕ) where
  /-- The closed oriented surface. -/
  surface : BordismB.ClosedOrientedManifold 2
  /-- The subspace of the first rational cohomology. -/
  lagrangian : Submodule ℚ (singularCohomologyB ℚ surface.carrier ℚ 1)
  /-- The subspace is Lagrangian for the intersection form. -/
  isLagrangian : ∃ β : LinearMap.BilinForm ℚ (singularCohomologyB ℚ surface.carrier ℚ 1),
    surface.IsCupPairing (p := 1) (q := 1) ℚ β ∧ β.IsLagrangianB lagrangian
  /-- The banded points. -/
  points : Finset surface.carrier
  /-- The directions of the bands. -/
  ray : ∀ x : points, Module.RaySpace (TangentSpace (𝓡 2) (x : surface.carrier))
  /-- The colours of the points. -/
  colour : points → ℕ
  /-- The colours are at most `p - 2`. -/
  colour_add_two_le : ∀ x, colour x + 2 ≤ p

variable {p : ℕ}

/-- The marked surface of an e-surface: its subspace is the real span of the rational one. -/
noncomputable def ofESurface (S : ESurface p) : MarkedExtendedSurface where
  surface := S.surface
  lagrangian := Submodule.span ℝ (realClassMap S.surface.carrier 1 '' S.lagrangian)
  isLagrangian := have ⟨_, hβ, hL⟩ := S.isLagrangian; isLagrangianB_span_realClassMap hβ hL
  points := S.points
  ray := S.ray
  colour := S.colour

/-- The rational classes in the subspace of the marked surface are those of the rational one. -/
private theorem mem_lagrangian_ofESurface_iff (S : ESurface p)
    (a : singularCohomologyB ℚ S.surface.carrier ℚ 1) :
    realClassMap S.surface.carrier 1 a ∈ (ofESurface S).lagrangian ↔ a ∈ S.lagrangian :=
  have ⟨_, hβ, hL⟩ := S.isLagrangian
  realClassMap_mem_span_iff hβ hL

/-- **The e-surfaces of Gilmer, Masbaum and van Wamelen** are, one to one, the marked surfaces with
colours up to `p - 2` whose subspace is spanned by rational classes. -/
theorem bijOn_ofESurface (p : ℕ) : BijOn (ofESurface (p := p)) univ
    {Y | (∀ x, Y.colour x + 2 ≤ p) ∧ Y.lagrangian = Submodule.span ℝ
      (realClassMap Y.surface.carrier 1 ''
        Y.lagrangian.comap (realClassMap Y.surface.carrier 1))} := by
  refine ⟨fun S _ => ⟨S.colour_add_two_le, congrArg
    (fun L : Submodule ℚ (singularCohomologyB ℚ S.surface.carrier ℚ 1) =>
      Submodule.span ℝ (realClassMap S.surface.carrier 1 '' L))
    (Submodule.ext (mem_lagrangian_ofESurface_iff S)).symm⟩, fun S _ S' _ h => ?_, ?_⟩
  · have hS := mem_lagrangian_ofESurface_iff S
    have hS' := mem_lagrangian_ofESurface_iff S'
    obtain ⟨M, L, hL, P, r, c, hc⟩ := S
    obtain ⟨M', L', hL', P', r', c', hc'⟩ := S'
    obtain ⟨hY, hP, hr, hcol⟩ := mk.inj h
    obtain ⟨rfl, hspan⟩ := ExtendedSurface.mk.inj hY
    obtain rfl := eq_of_heq hP
    obtain rfl := eq_of_heq hr
    obtain rfl := eq_of_heq hcol
    obtain rfl : L = L' := Submodule.ext fun a => (hS a).symm.trans
      ((iff_of_eq (congrArg (realClassMap M.carrier 1 a ∈ ·) (eq_of_heq hspan))).trans (hS' a))
    rfl
  · rintro ⟨⟨M, N, hN⟩, P, r, c⟩ ⟨hc, h⟩
    refine ⟨⟨M, N.comap (realClassMap M.carrier 1), exists_isLagrangianB_comap_realClassMap hN h, P,
      r, c, hc⟩, mem_univ _, ?_⟩
    simp only [ofESurface, mk.injEq, ExtendedSurface.mk.injEq, heq_eq_eq, true_and, and_true]
    exact h.symm

end ESurface

/-- The surface `Y` with the marked points of the set `Q` only. -/
def restrict (Y : MarkedExtendedSurface) (Q : Finset Y.surface.carrier) (hQ : Q ⊆ Y.points) :
    MarkedExtendedSurface where
  toExtendedSurface := Y.toExtendedSurface
  points := Q
  ray x := Y.ray ⟨x, hQ x.2⟩
  colour x := Y.colour ⟨x, hQ x.2⟩

/-- The surface `Y` without its marked points of colour `0`. -/
def eraseZero (Y : MarkedExtendedSurface) : MarkedExtendedSurface :=
  Y.restrict (({x | Y.colour x ≠ 0} : Finset Y.points).map (Function.Embedding.subtype _))
    fun _ hx => have ⟨y, _, hy⟩ := Finset.mem_map.1 hx; hy ▸ y.2

/-- **Points of colour `0` can be erased**: no point of this colour stays, and a surface is left as
it is exactly when it has none. -/
theorem eraseZero_eq_iff (Y : MarkedExtendedSurface) :
    (∀ x, Y.eraseZero.colour x ≠ 0) ∧ (Y.eraseZero = Y ↔ ∀ x, Y.colour x ≠ 0) := by
  have h (x : Y.eraseZero.points) : Y.eraseZero.colour x ≠ 0 := by
    obtain ⟨_, hx⟩ := x
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
    exact (Finset.mem_filter.1 hy).2
  have hQ (Q : Finset Y.surface.carrier) (hQ : Q = Y.points) : Y.restrict Q hQ.le = Y := by
    subst hQ
    rfl
  refine ⟨h, fun hY => hY ▸ h, fun hY => hQ _ ?_⟩
  rw [Finset.filter_true_of_mem fun x _ => hY x]
  exact Finset.attach_map_val

end FurtherNotions.MarkedExtendedSurface
