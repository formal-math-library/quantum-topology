import Canon.CombinatorialMap.Basic.Sanity
import Canon.CombinatorialMap.Surface
import Canon.Lemmas.CombinatorialMap.TwoSurfaces
import Canon.Lemmas.CombinatorialMap.SmallMaps
import Canon.Lemmas.CombinatorialMap.SurfaceMoves

/-!
# Tests for maps with homeomorphic surfaces

The relation is an equivalence, the moves M1 and M2 keep it, a map and its dual decompose one
surface, and for a connected map it is equality of the genus. The segment, the loop, the theta graph and the tetrahedron lie on
spheres, which no torus is; two tori are not one torus, two spheres are not one sphere, and two
tori are not a sphere with a surface of genus two, although both have two components and Euler
characteristic zero.
-/

namespace CombinatorialMapB

namespace SurfaceTest

open BasicTest

section General

variable {D V E F D' V' E' F' D'' V'' E'' F'' : Type*} [Finite D] [Finite D'] [Finite D'']

/-- A map decomposes the surface that it decomposes. -/
theorem haveHomeomorphicSurfaces_refl (M : CombinatorialMapB D V E F) :
    M.HaveHomeomorphicSurfaces M :=
  ⟨Equiv.refl _, fun _ => rfl⟩

/-- The relation is symmetric. -/
theorem haveHomeomorphicSurfaces_symm {M : CombinatorialMapB D V E F}
    {M' : CombinatorialMapB D' V' E' F'} (h : M.HaveHomeomorphicSurfaces M') :
    M'.HaveHomeomorphicSurfaces M := by
  obtain ⟨σ, hσ⟩ := h
  exact ⟨σ.symm, fun c => by rw [hσ (σ.symm c), σ.apply_symm_apply]⟩

/-- The relation is transitive. -/
theorem haveHomeomorphicSurfaces_trans {M : CombinatorialMapB D V E F}
    {M' : CombinatorialMapB D' V' E' F'} {M'' : CombinatorialMapB D'' V'' E'' F''}
    (h : M.HaveHomeomorphicSurfaces M') (h' : M'.HaveHomeomorphicSurfaces M'') :
    M.HaveHomeomorphicSurfaces M'' := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨τ, hτ⟩ := h'
  exact ⟨σ.trans τ, fun c => (hσ c).trans (hτ (σ c))⟩

theorem componentEulerChar_of_subsingleton (M : CombinatorialMapB D V E F)
    [Subsingleton M.Component] (c : M.Component) :
    M.componentEulerChar c = (Nat.card V : ℤ) - Nat.card E + Nat.card F := by
  have h : {d | M.component d = c} = Set.univ :=
    Set.eq_univ_of_forall fun d => Subsingleton.elim (M.component d) c
  simp only [componentEulerChar, h, Set.image_univ, M.vert_surjective.range_eq,
    M.edge_surjective.range_eq, M.face_surjective.range_eq, Set.ncard_univ]

/-- For a connected map the surfaces are homeomorphic exactly when the genus is the same. -/
theorem haveHomeomorphicSurfaces_iff_hasGenus {M : CombinatorialMapB D V E F} {g : ℕ}
    (h : M.HasGenus g) (M' : CombinatorialMapB D' V' E' F') :
    M.HaveHomeomorphicSurfaces M' ↔ M'.HasGenus g := by
  obtain ⟨⟨d⟩, hconn, hχ⟩ := h
  have : Subsingleton M.Component := ⟨fun a b => Quotient.inductionOn₂' a b fun x y => by
    obtain ⟨s, hs, hsx⟩ := hconn y x
    exact Quotient.sound' ⟨⟨s, hs⟩, hsx⟩⟩
  constructor
  · rintro ⟨σ, hσ⟩
    have : Subsingleton M'.Component := σ.symm.subsingleton
    obtain ⟨d', -⟩ := Quotient.exists_rep (σ (M.component d))
    refine ⟨⟨d'⟩, fun x y => ?_, ?_⟩
    · obtain ⟨⟨s, hs⟩, hsx⟩ := Quotient.exact' (Subsingleton.elim (M'.component y) (M'.component x))
      exact ⟨s, hs, hsx⟩
    · rw [← componentEulerChar_of_subsingleton M' (σ (M.component d)), ← hσ,
        componentEulerChar_of_subsingleton]
      exact hχ
  · rintro ⟨⟨d'⟩, hconn', hχ'⟩
    have : Subsingleton M'.Component := ⟨fun a b => Quotient.inductionOn₂' a b fun x y => by
      obtain ⟨s, hs, hsx⟩ := hconn' y x
      exact Quotient.sound' ⟨⟨s, hs⟩, hsx⟩⟩
    refine ⟨⟨fun _ => M'.component d', fun _ => M.component d, fun _ => Subsingleton.elim _ _,
      fun _ => Subsingleton.elim _ _⟩, fun c => ?_⟩
    rw [componentEulerChar_of_subsingleton, componentEulerChar_of_subsingleton]
    exact hχ.trans hχ'.symm

/-- Erasing an edge with two faces on its sides, or a vertex of valency two, keeps the surface. -/
theorem haveHomeomorphicSurfaces_of_move {D V E F D' V' E' F' : Type} [Finite D] [Finite D']
    {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
    (h : M.IsEdgeErasure M' ι d ∨ M.IsVertexErasure M' ι d) :
    M'.HaveHomeomorphicSurfaces M :=
  h.elim (fun h => h.haveHomeomorphicSurfaces) fun h => h.haveHomeomorphicSurfaces

/-- A map and its dual are drawn on one surface. -/
theorem haveHomeomorphicSurfaces_dual (M : CombinatorialMapB D V E F) :
    M.HaveHomeomorphicSurfaces M.dual := by
  have hG : Subgroup.closure {M.dual.rot, M.dual.flip} = Subgroup.closure {M.rot, M.flip} := by
    have hr : M.rot ∈ Subgroup.closure {M.rot, M.flip} :=
      Subgroup.subset_closure (Set.mem_insert ..)
    have hf : M.flip ∈ Subgroup.closure {M.rot, M.flip} :=
      Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
    refine le_antisymm ?_ ?_ <;> rw [Subgroup.closure_le] <;> rintro π (rfl | rfl)
    · exact mul_mem (inv_mem hr) hf
    · exact hf
    · have h : M.rot = M.dual.flip * M.dual.rot⁻¹ := by
        change M.rot = M.flip * (M.rot⁻¹ * M.flip)⁻¹
        rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
      rw [SetLike.mem_coe, h]
      exact mul_mem (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl))
        (inv_mem (Subgroup.subset_closure (Set.mem_insert ..)))
    · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  have hiff : ∀ a b : D, MulAction.orbitRel (Subgroup.closure {M.rot, M.flip}) D a b ↔
      MulAction.orbitRel (Subgroup.closure {M.dual.rot, M.dual.flip}) D a b := fun a b => by
    rw [hG]
  refine ⟨Quotient.congrRight hiff, fun c => Quotient.inductionOn' c fun d => ?_⟩
  have hS : {x | M.dual.component x = M.dual.component d} =
      {x | M.component x = M.component d} := Set.ext fun x =>
    ⟨fun h => Quotient.sound' ((hiff x d).2 (Quotient.exact' h)),
      fun h => Quotient.sound' ((hiff x d).1 (Quotient.exact' h))⟩
  change M.componentEulerChar (M.component d) = M.dual.componentEulerChar (M.dual.component d)
  have hflip : M.flip '' {x | M.component x = M.component d} =
      {x | M.component x = M.component d} := by
    have key : ∀ x, M.component (M.flip x) = M.component x := fun x =>
      Quotient.sound' ⟨⟨M.flip, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩, rfl⟩
    ext y
    exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ (key x).trans hx,
      fun hy => ⟨M.flip y, (key y).trans hy, M.flip_flip y⟩⟩
  simp only [componentEulerChar, hS]
  have hface : M.dual.face '' {x | M.component x = M.component d} =
      M.vert '' {x | M.component x = M.component d} :=
    (Set.image_comp M.vert M.flip _).trans (congrArg _ hflip)
  rw [hface, show M.dual.vert = M.face from rfl, show M.dual.edge = M.edge from rfl]
  ring

theorem component_eq_iff_of_invariant {ι : Type*} {M : CombinatorialMapB D V E F} (κ : D → ι)
    (hr : ∀ x, κ (M.rot x) = κ x) (hf : ∀ x, κ (M.flip x) = κ x)
    (hc : ∀ x y, κ x = κ y → ∃ i j : ℕ, M.flip^[j] (M.rot^[i] x) = y) (x y : D) :
    M.component x = M.component y ↔ κ x = κ y := by
  constructor
  · intro h
    obtain ⟨⟨s, hs⟩, rfl⟩ := Quotient.exact' h
    change κ (s y) = κ y
    have key : ∀ z, κ (s z) = κ z := by
      refine Subgroup.closure_induction (p := fun (π : Equiv.Perm D) _ => ∀ z, κ (π z) = κ z)
        ?_ (fun _ => rfl) (fun π ρ _ _ hπ hρ z => ?_) (fun π _ hπ z => ?_) hs
      · rintro π (rfl | rfl)
        exacts [hr, hf]
      · rw [Equiv.Perm.mul_apply, hπ, hρ]
      · rw [← hπ, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    exact key y
  · intro h
    obtain ⟨i, j, hij⟩ := hc y x h.symm
    have hrot : M.rot ∈ Subgroup.closure {M.rot, M.flip} :=
      Subgroup.subset_closure (Set.mem_insert ..)
    have hflip : M.flip ∈ Subgroup.closure {M.rot, M.flip} :=
      Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
    refine Quotient.sound' ⟨⟨M.flip ^ j * M.rot ^ i,
      Subgroup.mul_mem _ (Subgroup.pow_mem _ hflip j) (Subgroup.pow_mem _ hrot i)⟩, ?_⟩
    change (M.flip ^ j * M.rot ^ i) y = x
    rw [Equiv.Perm.mul_apply, ← Equiv.Perm.iterate_eq_pow, ← Equiv.Perm.iterate_eq_pow, hij]

end General

/-! ### Examples -/

theorem segmentSphere_hasGenus : segmentSphere.HasGenus 0 := by
  refine ⟨⟨0⟩, fun d d' => ?_, ?_⟩
  · by_cases h : d = d'
    · exact ⟨1, Subgroup.one_mem _, h⟩
    · refine ⟨segmentSphere.flip, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl), ?_⟩
      revert d d'
      decide
  · simp [Nat.card_eq_fintype_card]

/-- The segment and the loop lie on one sphere, and so do the theta graph and the tetrahedron. -/
theorem spheres :
    segmentSphere.HaveHomeomorphicSurfaces loopSphere ∧
      segmentSphere.HaveHomeomorphicSurfaces thetaSphere ∧
        thetaSphere.HaveHomeomorphicSurfaces tetrahedron := by
  have hθ : thetaSphere.HasGenus 0 :=
    ⟨⟨0⟩, thetaSphere_connected, by simp [Nat.card_eq_fintype_card]⟩
  refine ⟨(haveHomeomorphicSurfaces_iff_hasGenus segmentSphere_hasGenus loopSphere).2
      ⟨⟨0⟩, fun d d' => ?_, by simp [Nat.card_eq_fintype_card]⟩,
    (haveHomeomorphicSurfaces_iff_hasGenus segmentSphere_hasGenus thetaSphere).2 hθ,
    (haveHomeomorphicSurfaces_iff_hasGenus hθ tetrahedron).2
      ⟨⟨0⟩, tetrahedron_connected, by simp [Nat.card_eq_fintype_card]⟩⟩
  by_cases h : d = d'
  · exact ⟨1, Subgroup.one_mem _, h⟩
  · refine ⟨loopSphere.flip, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl), ?_⟩
    revert d d'
    decide

/-- A torus is no sphere. -/
theorem not_segmentSphere_thetaTorus :
    ¬ segmentSphere.HaveHomeomorphicSurfaces thetaTorus := fun h => by
  have h1 := ((haveHomeomorphicSurfaces_iff_hasGenus segmentSphere_hasGenus thetaTorus).1 h).2.2
  simp [Nat.card_eq_fintype_card] at h1

/-- The square with glued sides and the theta graph lie on one torus. -/
theorem tori : torus.HaveHomeomorphicSurfaces thetaTorus :=
  (haveHomeomorphicSurfaces_iff_hasGenus torus_hasGenus thetaTorus).2
    ⟨⟨0⟩, thetaTorus_connected, by simp [Nat.card_eq_fintype_card]⟩

/-- Two spheres are not one sphere. -/
theorem not_segment_twoSegments : ¬ segment.HaveHomeomorphicSurfaces twoSegments := fun h =>
  not_twoSegments_hasGenus 0
    ((haveHomeomorphicSurfaces_iff_hasGenus segment_hasGenus twoSegments).1 h)

/-- Two tori are not one torus, in either order. -/
theorem not_torus_twoTori :
    ¬ torus.HaveHomeomorphicSurfaces twoTori ∧ ¬ twoTori.HaveHomeomorphicSurfaces torus :=
  ⟨fun h => not_twoTori_hasGenus 1
      ((haveHomeomorphicSurfaces_iff_hasGenus torus_hasGenus twoTori).1 h),
    fun h => not_twoTori_hasGenus 1 ((haveHomeomorphicSurfaces_iff_hasGenus torus_hasGenus
      twoTori).1 (haveHomeomorphicSurfaces_symm h))⟩

/-- Two tori are not a sphere and a surface of genus two, although both surfaces have two
components and Euler characteristic zero. -/
theorem not_twoSquareTori_sphereAndDouble :
    ¬ twoSquareTori.HaveHomeomorphicSurfaces sphereAndDouble := by
  rintro ⟨σ, hσ⟩
  have hT := component_eq_iff_of_invariant (M := twoSquareTori) (fun x => x.1) (fun _ => rfl)
    (fun _ => rfl) fun x y h => by
      have key : ∀ x y : ZMod 2 × ZMod 4, x.1 = y.1 → ∃ i : Fin 4, twoSquareTori.rot^[i.1] x = y := by
        decide
      obtain ⟨i, hi⟩ := key x y h
      exact ⟨i, 0, hi⟩
  have hS := component_eq_iff_of_invariant (M := sphereAndDouble) (fun x => x.isLeft)
    (by decide) (by decide) fun x y h => by
      have key : ∀ x y : ZMod 8 ⊕ ZMod 2, x.isLeft = y.isLeft → ∃ i : Fin 8, ∃ j : Fin 2,
          sphereAndDouble.flip^[j.1] (sphereAndDouble.rot^[i.1] x) = y := by decide
      obtain ⟨i, j, hij⟩ := key x y h
      exact ⟨i, j, hij⟩
  have h := hσ (σ.symm (sphereAndDouble.component (Sum.inr 0)))
  rw [σ.apply_symm_apply] at h
  obtain ⟨d, hd⟩ := Quotient.exists_rep (σ.symm (sphereAndDouble.component (Sum.inr 0)))
  rw [← hd, show (Quotient.mk _ d : twoSquareTori.Component) = twoSquareTori.component d from rfl] at h
  have h0 : ∀ a : ZMod 2, (twoSquareTori.vert '' {x | x.1 = a}).toFinset.card = 1 ∧
      (twoSquareTori.edge '' {x | x.1 = a}).toFinset.card = 2 ∧
      (twoSquareTori.face '' {x | x.1 = a}).toFinset.card = 1 := by decide
  have h2 : (sphereAndDouble.vert '' {x | x.isLeft = false}).toFinset.card = 2 ∧
      (sphereAndDouble.edge '' {x | x.isLeft = false}).toFinset.card = 1 ∧
      (sphereAndDouble.face '' {x | x.isLeft = false}).toFinset.card = 1 := by decide
  simp only [componentEulerChar, hT, hS, Sum.isLeft_inr] at h
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card',
    Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card',
    (h0 d.1).1, (h0 d.1).2.1, (h0 d.1).2.2, h2.1, h2.2.1, h2.2.2] at h
  omega

end SurfaceTest

end CombinatorialMapB
