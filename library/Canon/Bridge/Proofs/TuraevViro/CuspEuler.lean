/-
The cusps of an ideal triangulation of a 3-manifold bounded by tori: their cusp triangulations
have Euler characteristic zero, and there are as many edges as tetrahedra.
-/
import Canon.Bridge.Proofs.TuraevViro.CuspSurface
import Canon.Bridge.Proofs.TuraevViro.Gluing
import Canon.Lemmas.ThreeDIndex.CuspKernel
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.EdgeRings
import Canon.TuraevViro.IdealTriangulation

/-!
# The Euler characteristic of a cusp

For an ideal triangulation, the surface at a vertex class is a connected component of the
boundary.  If that component is a torus, twice the number of edge ends at the class equals the
number of corners in it; summed over the classes this gives as many edges as tetrahedra.  The
count of ends uses that no edge is glued to itself reversed, as the orientation shows.

## Main results

* `TuraevViro.GluedTetrahedra.two_mul_sum_count_ends`
* `TuraevViro.GluedTetrahedra.card_edge_eq_card_tet`
-/

noncomputable section

open Set Topology

namespace Canon

/-- The torus has Euler characteristic `0`. -/
theorem hasEulerChar_circle_prod_circle : HasEulerChar (Circle × Circle) 0 := by
  let v : ℂ := 1
  have hv : ‖v‖ = 1 := norm_one
  let S := Metric.sphere (0 : ℂ) 1
  let p : S := ⟨v, mem_sphere_zero_iff_norm.2 hv⟩
  let q : S := ⟨-v, mem_sphere_zero_iff_norm.2 (by rw [norm_neg, hv])⟩
  have hpq : p ≠ q := fun h ↦ ne_neg_self (one_ne_zero (α := ℂ)) (congrArg Subtype.val h)
  have hp : ContractibleSpace ↥({p}ᶜ : Set S) := contractibleSpace_sphere_compl hv
  have hq : ContractibleSpace ↥({q}ᶜ : Set S) :=
    contractibleSpace_sphere_compl (v := -v) (by rw [norm_neg, hv])
  have hfr : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have hrank : Module.finrank ℝ (ℝ ∙ v)ᗮ = 1 :=
    Submodule.finrank_orthogonal_span_singleton (one_ne_zero (α := ℂ))
  obtain ⟨u, hu⟩ : ∃ u : (ℝ ∙ v)ᗮ, ‖u‖ = 1 := by
    have : Nontrivial (ℝ ∙ v)ᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    exact exists_norm_eq _ zero_le_one
  have : Finite (Metric.sphere (0 : (ℝ ∙ v)ᗮ) 1) := by
    refine (Set.Finite.subset ((Set.finite_singleton (-u)).insert u) fun w hw ↦ ?_).to_subtype
    obtain ⟨t, rfl⟩ := exists_smul_eq_of_finrank_eq_one hrank
      (show u ≠ 0 from fun h ↦ by simp [h] at hu) w
    have h1 := mem_sphere_zero_iff_norm.1 hw
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs] at h1
    rcases eq_or_eq_neg_of_abs_eq h1 with rfl | rfl <;> simp
  have prodSet : ∀ A : Set S, ↥((univ : Set S) ×ˢ A) ≃ₜ S × A := fun A ↦
    { toFun := fun x ↦ (x.1.1, ⟨x.1.2, x.2.2⟩)
      invFun := fun x ↦ ⟨(x.1, x.2.1), trivial, x.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hS : HasEulerChar S 0 := hasEulerChar_circle.of_homeomorph (Homeomorph.refl Circle)
  have hI : HasEulerChar
      ↥((univ ×ˢ ({p}ᶜ : Set S)) ∩ (univ ×ˢ ({q}ᶜ : Set S)) : Set (S × S)) 0 := by
    have h := (hS.prod_finite (Metric.sphere (0 : (ℝ ∙ v)ᗮ) 1)).of_homotopyEquiv
      ((ContinuousMap.HomotopyEquiv.refl S).prodCongr (equatorHomotopyEquiv v hv)).symm
    rw [mul_zero] at h
    exact h.of_homeomorph ((prodSet _).symm.trans (Homeomorph.setCongr prod_inter))
  have h := ((hS.prod_contractible (Y := ↥({p}ᶜ : Set S))).of_homeomorph
    (prodSet _).symm).of_cover (isOpen_univ.prod isOpen_compl_singleton)
      (isOpen_univ.prod isOpen_compl_singleton)
      (by
        rw [← prod_union, ← compl_inter, singleton_inter_eq_empty.2 (by simpa using hpq),
          compl_empty, univ_prod_univ])
      ((hS.prod_contractible (Y := ↥({q}ᶜ : Set S))).of_homeomorph (prodSet _).symm) hI
  simpa using h.of_homeomorph (Homeomorph.refl (Circle × Circle) : S × S ≃ₜ Circle × Circle)

namespace TetrahedralGluing

variable (G : TetrahedralGluing) (c : G.Vertex)

/-- The surface at a vertex is not empty. -/
theorem nonempty_cuspSurface : (G.cuspSurface c).Nonempty := by
  obtain ⟨⟨t, a⟩, rfl⟩ := Quot.exists_rep c
  refine ⟨Quot.mk _ ⟨⟨t, fun v ↦ if v = a then 2 / 3 else 1 / 9, fun v ↦ ?_, ?_⟩, fun v _ ↦ ?_⟩,
    a, rfl, if_pos rfl⟩
  · dsimp only
    split_ifs <;> norm_num
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    simp only [if_true]
    rw [Finset.sum_congr rfl fun v hv ↦ if_neg (Finset.ne_of_mem_erase hv), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ a)]
    norm_num
  · show (if v = a then (2 / 3 : ℝ) else 1 / 9) ≤ 2 / 3
    split_ifs <;> norm_num

variable {G c}

/-- The surface at an ideal vertex lies in the truncation triangles. -/
theorem cuspSurface_subset (hideal : ∀ t v, G.vertex t v = c → G.IsIdealCorner t v) :
    G.cuspSurface c ⊆ G.truncationTriangles := by
  intro y hy
  obtain ⟨p, rfl⟩ := Quot.exists_rep y
  obtain ⟨a, hc, ha⟩ := (hy : G.OnCusp c p)
  exact ⟨p, rfl, a, hideal _ _ hc, ha⟩

/-- The surface at a vertex is connected. -/
theorem isPreconnected_cuspSurface : IsPreconnected (G.cuspSurface c) := by
  classical
  -- a truncation triangle
  let tri : G.Tetrahedron × Fin 4 → Set G.GluedSpace := fun z ↦
    Quot.mk G.PointRel '' {p | p.1.1 = z.1 ∧ (p.1.2 : Fin 4 → ℝ) z.2 = 2 / 3}
  have hconv : ∀ z, IsPreconnected (tri z) := by
    rintro ⟨t, a⟩
    let K : Set (Fin 4 → ℝ) := {x ∈ stdSimplex ℝ (Fin 4) | x a = 2 / 3}
    have hK : Convex ℝ K := fun x hx y hy u v hu hv huv ↦
      ⟨convex_stdSimplex ℝ _ hx.1 hy.1 hu hv huv, by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.2, hy.2]
        rw [← add_mul, huv, one_mul]⟩
    have : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.1 hK.isPreconnected
    have hle : ∀ x : K, G.IsUntruncated t x.1 := fun x v _ ↦ by
      by_cases hva : v = a
      · rw [hva, x.2.2]
      · have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {a, v})
          fun i _ _ ↦ x.2.1.1 i
        rw [Finset.sum_pair (Ne.symm hva), x.2.1.2, x.2.2] at this
        linarith
    let f : K → G.GluedSpace := fun x ↦ Quot.mk _ ⟨⟨t, x.1, x.2.1⟩, hle x⟩
    have hf : Continuous f := continuous_quot_mk.comp
      ((continuous_sigmaMk.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _)
    have : tri (t, a) = range f := by
      refine Set.ext fun y ↦ ⟨?_, ?_⟩
      · rintro ⟨⟨⟨t', x⟩, hp⟩, ⟨rfl, ha⟩, rfl⟩
        exact ⟨⟨x.1, x.2, ha⟩, rfl⟩
      · rintro ⟨x, rfl⟩
        exact ⟨_, ⟨rfl, x.2.2⟩, rfl⟩
    rw [this]
    exact isPreconnected_range hf
  have hsub : ∀ z : G.Tetrahedron × Fin 4, G.vertex z.1 z.2 = c → tri z ⊆ G.cuspSurface c := by
    rintro z hz y ⟨p, ⟨ht, ha⟩, rfl⟩
    exact ⟨z.2, by rw [ht, hz], ha⟩
  have hmeet : ∀ z z', G.VertexRel z z' → (tri z ∩ tri z').Nonempty := by
    rintro ⟨t, a⟩ _ ⟨i, hi, rfl⟩
    change i ≠ a at hi
    let x : Fin 4 → ℝ := fun v ↦ if v = a then 2 / 3 else if v = i then 0 else 1 / 6
    have hx : x ∈ stdSimplex ℝ (Fin 4) := by
      refine ⟨fun v ↦ by simp only [x]; split_ifs <;> norm_num, ?_⟩
      simp only [x, Fin.sum_univ_four]
      revert hi
      fin_cases a <;> fin_cases i <;> simp +decide <;> norm_num
    let p : G.TruncatedPieces :=
      ⟨⟨t, x, hx⟩, fun v _ ↦ by show x v ≤ 2 / 3; simp only [x]; split_ifs <;> norm_num⟩
    have hpi : (p.1.2 : Fin 4 → ℝ) i = 0 := by
      show x i = 0
      simp [x, hi]
    let y : Fin 4 → ℝ := x ∘ (G.vertexMap (t, i)).symm
    have hy : y ∈ stdSimplex ℝ (Fin 4) :=
      ⟨fun v ↦ hx.1 _, ((G.vertexMap (t, i)).symm.sum_comp x).trans hx.2⟩
    let q : G.TruncatedPieces :=
      ⟨⟨(G.partner (t, i)).1, y, hy⟩, fun v _ ↦ by
        show x _ ≤ 2 / 3; simp only [x]; split_ifs <;> norm_num⟩
    refine ⟨Quot.mk _ p, ⟨p, ⟨rfl, if_pos rfl⟩, rfl⟩, q, ⟨rfl, ?_⟩, (Quot.sound ⟨i, hpi, rfl,
      fun v ↦ ?_⟩).symm⟩
    · show y (G.vertexMap (t, i) a) = _
      simp [y, x]
    · show y (G.vertexMap (t, i) v) = x v
      simp [y]
  obtain ⟨y₀, hy₀⟩ := G.nonempty_cuspSurface c
  refine isPreconnected_of_forall y₀ fun y hy ↦ ?_
  obtain ⟨p₀, rfl⟩ := Quot.exists_rep y₀
  obtain ⟨p, rfl⟩ := Quot.exists_rep y
  obtain ⟨a₀, hc₀, ha₀⟩ := (hy₀ : G.OnCusp c p₀)
  obtain ⟨a, hc, ha⟩ := (hy : G.OnCusp c p)
  have key : ∀ z z', Relation.EqvGen G.VertexRel z z' → G.vertex z.1 z.2 = c →
      ∃ u ⊆ G.cuspSurface c, tri z ⊆ u ∧ tri z' ⊆ u ∧ IsPreconnected u := by
    intro z z' h
    induction h with
    | rel z z' h =>
      exact fun hz ↦ ⟨tri z ∪ tri z', union_subset (hsub z hz) (hsub z'
        ((Quot.sound h).symm.trans hz)), subset_union_left, subset_union_right,
        (hconv z).union' (hmeet z z' h) (hconv z')⟩
    | refl z => exact fun hz ↦ ⟨tri z, hsub z hz, subset_rfl, subset_rfl, hconv z⟩
    | symm z z' h ih =>
      intro hz
      obtain ⟨u, hu, h1, h2, hp⟩ := ih ((Quot.eqvGen_sound h).trans hz)
      exact ⟨u, hu, h2, h1, hp⟩
    | trans z z' z'' h _ ih ih' =>
      intro hz
      obtain ⟨u, hu, h1, h2, hp⟩ := ih hz
      obtain ⟨w, hw, h3, h4, hq⟩ := ih' ((Quot.eqvGen_sound h).symm.trans hz)
      have hne : (tri z').Nonempty := by
        obtain ⟨⟨t, a⟩, rfl⟩ : ∃ x, x = z' := ⟨z', rfl⟩
        obtain ⟨i, hi⟩ := exists_ne a
        exact (hmeet _ _ ⟨i, hi, rfl⟩).mono inter_subset_left
      exact ⟨u ∪ w, union_subset hu hw, h1.trans subset_union_left,
        h4.trans subset_union_right, hp.union' (hne.mono (subset_inter h2 h3)) hq⟩
  obtain ⟨u, hu, h1, h2, hp⟩ := key (p₀.1.1, a₀) (p.1.1, a)
    (Quot.eqvGen_exact (hc₀.trans hc.symm)) hc₀
  exact ⟨u, hu, h1 ⟨p₀, ⟨rfl, ha₀⟩, rfl⟩, h2 ⟨p, ⟨rfl, ha⟩, rfl⟩, hp⟩

/-- The surface at an ideal vertex is a component of the truncation triangles. -/
theorem cuspSurface_eq_connectedComponentIn
    (hideal : ∀ t v, G.vertex t v = c → G.IsIdealCorner t v)
    {y : G.GluedSpace} (hy : y ∈ G.cuspSurface c) :
    G.cuspSurface c = connectedComponentIn G.truncationTriangles y := by
  have hyT := cuspSurface_subset hideal hy
  refine (isPreconnected_cuspSurface.subset_connectedComponentIn hy
    (cuspSurface_subset hideal)).antisymm ?_
  -- the other classes make up a closed set
  let B : Set G.GluedSpace := ⋃ d : {d : G.Vertex // d ≠ c}, G.cuspSurface d
  have hB : IsClosed B := isClosed_iUnion_of_finite fun d ↦ G.isClosed_cuspSurface d
  have hcov : connectedComponentIn G.truncationTriangles y ⊆ G.cuspSurface c ∪ B := fun x hx ↦ by
    obtain ⟨p, rfl, v, -, hv⟩ := connectedComponentIn_subset _ _ hx
    by_cases h : G.vertex p.1.1 v = c
    · exact Or.inl ⟨v, h, hv⟩
    · exact Or.inr (mem_iUnion.2 ⟨⟨_, h⟩, v, rfl, hv⟩)
  have hdisj : Disjoint (G.cuspSurface c) B := disjoint_left.2 fun x hx hxB ↦ by
    obtain ⟨d, hd⟩ := mem_iUnion.1 hxB
    obtain ⟨p, rfl⟩ := Quot.exists_rep x
    obtain ⟨a, hca, ha⟩ := (hx : G.OnCusp c p)
    obtain ⟨b, hdb, hb⟩ := (hd : G.OnCusp d p)
    exact d.2 (hdb.symm.trans (eq_of_eq_two_thirds p ha hb ▸ hca))
  intro x hx
  by_contra hxc
  obtain ⟨z, -, hz⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn _ _
    (G.isClosed_cuspSurface c) hB hcov ⟨y, mem_connectedComponentIn hyT, hy⟩
    ⟨x, hx, (hcov hx).resolve_left hxc⟩
  exact disjoint_left.1 hdisj hz.1 hz.2

/-- The corner and the two-element set of a flag, up to gluing. -/
def cellOfFlagClass (x : G.Flag) (hx : G.orderVertex x = c) : G.CuspFlagClass c {2} :=
  Quot.mk _ ⟨(x.1, x.2 0, ⟨fun k ↦ ⟨{x.2 0, x.2 1}, by
    rw [Finset.card_pair (x.2.injective.ne (by decide)), Finset.mem_singleton.1 k.2]⟩,
    fun _ _ _ ↦ subset_rfl⟩), hx, fun _ ↦ Finset.mem_insert_self _ _⟩

/-- The classes of the two-element flags at `c` are the ends of edges at `c`. -/
theorem card_cuspFlagClass_two :
    Nat.card (G.CuspFlagClass c {2}) =
      Nat.card {x : G.Cell {2, 3} //
        Cell.lift G.orderVertex
          (fun j hj x ↦ G.orderVertex_move (by revert hj; revert j; decide) x) x = c} := by
  classical
  let k₀ : ({2} : Finset ℕ) := ⟨2, by simp⟩
  have hk : ∀ k : ({2} : Finset ℕ), k = k₀ := fun k ↦ Subtype.ext (Finset.mem_singleton.1 k.2)
  have huniq : ∀ π π' : Equiv.Perm (Fin 4), π 0 = π' 0 → π 1 = π' 1 →
      π' = π ∨ π' = π * Equiv.swap 2 3 := by decide +kernel
  have hex : ∀ a b : Fin 4, a ≠ b → ∃ π : Equiv.Perm (Fin 4), π 0 = a ∧ π 1 = b := by
    decide +kernel
  -- the order of a flag
  have hord : ∀ z : G.CuspFlag c {2}, ∃ π : Equiv.Perm (Fin 4),
      π 0 = z.1.2.1 ∧ (z.1.2.2.1 k₀).1 = {π 0, π 1} := fun z ↦ by
    obtain ⟨b, hb⟩ := Finset.card_eq_one.1 (show ((z.1.2.2.1 k₀).1.erase z.1.2.1).card = 1 by
      rw [Finset.card_erase_of_mem (z.2.2 k₀), (z.1.2.2.1 k₀).2]; rfl)
    have hbne : b ≠ z.1.2.1 := Finset.ne_of_mem_erase (hb ▸ Finset.mem_singleton_self b)
    obtain ⟨π, h0, h1⟩ := hex _ _ hbne.symm
    exact ⟨π, h0, by rw [h0, h1, ← hb, Finset.insert_erase (z.2.2 k₀)]⟩
  choose ord hord0 hord1 using hord
  let lift : G.Cell {2, 3} → G.Vertex := Cell.lift G.orderVertex
    (fun j hj x ↦ G.orderVertex_move (by revert hj; revert j; decide) x)
  have hcellEq : ∀ t π π', π 0 = π' 0 → ({π 0, π 1} : Finset (Fin 4)) = {π' 0, π' 1} →
      G.cell {2, 3} (t, π) = G.cell {2, 3} (t, π') := fun t π π' h0 hs ↦ by
    have h1 : π 1 = π' 1 := by
      have : π 1 ∈ ({π' 0, π' 1} : Finset (Fin 4)) := hs ▸ by simp
      rcases Finset.mem_insert.1 this with h | h
      · exact absurd (h.trans h0.symm) (π.injective.ne (by decide))
      · exact Finset.mem_singleton.1 h
    rcases huniq π π' h0 h1 with rfl | rfl
    · rfl
    · rw [show (t, π * Equiv.swap 2 3) = G.move 2 (t, π) by rw [G.move_of_ne (by decide)]; rfl,
        cell_move G (by simp)]
  let toCell : G.CuspFlag c {2} → {x : G.Cell {2, 3} // lift x = c} := fun z ↦
    ⟨G.cell {2, 3} (z.1.1, ord z), by
      show G.vertex z.1.1 (ord z 0) = c
      rw [hord0, z.2.1]⟩
  have happ : ∀ (a b : G.Cell {2, 3}) (e : a = b) (f : lift a = c → G.CuspFlagClass c {2})
      (hy : lift b = c), Eq.ndrec (motive := fun x ↦ lift x = c → G.CuspFlagClass c {2}) f e hy =
        f (e.symm ▸ hy) := by
    rintro a _ rfl f hy; rfl
  refine Nat.card_congr
    { toFun := Quot.lift toCell ?_
      invFun := fun x ↦ Quot.recOn (motive := fun x ↦ lift x = c → G.CuspFlagClass c {2}) x.1
        (fun x hx ↦ cellOfFlagClass x hx) ?_ x.2
      left_inv := ?_
      right_inv := ?_ }
  · rintro z z' ⟨i, hi, hz⟩
    refine Subtype.ext ?_
    show G.cell {2, 3} (z.1.1, ord z) = G.cell {2, 3} (z'.1.1, ord z')
    obtain ⟨π, hπ0, hπ1, hπ3⟩ : ∃ π : Equiv.Perm (Fin 4),
        π 0 = ord z 0 ∧ π 1 = ord z 1 ∧ π 3 = i := by
      have key : ∀ π : Equiv.Perm (Fin 4), ∀ i, i ≠ π 0 → i ≠ π 1 →
          ∃ ρ : Equiv.Perm (Fin 4), ρ 0 = π 0 ∧ ρ 1 = π 1 ∧ ρ 3 = i := by decide +kernel
      have hi' := hi k₀
      rw [hord1] at hi'
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi'
      exact key _ i hi'.1 hi'.2
    rw [hcellEq z.1.1 (ord z) π hπ0.symm (by rw [hπ0, hπ1]),
      ← cell_move G (j := 3) (by simp) (z.1.1, π), move_three]
    simp only [hπ3]
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hz
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
    rw [h1]
    refine hcellEq _ _ _ ?_ ?_
    · show G.vertexMap (z.1.1, i) (π 0) = ord z' 0
      rw [hπ0, hord0, hord0, h3]
    · show ({G.vertexMap (z.1.1, i) (π 0), G.vertexMap (z.1.1, i) (π 1)} : Finset (Fin 4)) = _
      have := congrArg (fun F : TopFlag {2} ↦ (F.1 k₀).1) h4
      simp only [TopFlag.map] at this
      rw [← hord1 z', this, hord1, hπ0, hπ1]
      simp [Finset.map_insert]
  · rintro x y ⟨j, hj, rfl⟩
    funext hy
    refine (happ _ _ _ _ hy).trans ?_
    rcases (show j = 2 ∨ j = 3 by simpa using hj) with rfl | rfl
    · refine congrArg (Quot.mk _) (Subtype.ext
        (Prod.ext ?_ (Prod.ext ?_ (Subtype.ext (funext fun k ↦ Subtype.ext ?_)))))
      · show x.1 = (G.move 2 x).1
        rw [G.move_of_ne (by decide)]
      · show x.2 0 = (G.move 2 x).2 0
        rw [G.move_of_ne (by decide)]
        simp [Equiv.swap_apply_def]
      · show ({x.2 0, x.2 1} : Finset (Fin 4)) = {(G.move 2 x).2 0, (G.move 2 x).2 1}
        rw [G.move_of_ne (by decide)]
        simp [Equiv.swap_apply_def]
    · refine Quot.sound ⟨x.2 3, fun k ↦ by simp [x.2.injective.eq_iff],
        Prod.ext ?_ (Prod.ext ?_ (Subtype.ext (funext fun k ↦ Subtype.ext ?_)))⟩
      · exact (congrArg Prod.fst (G.move_three x)).trans rfl
      · show (G.move 3 x).2 0 = G.vertexMap (x.1, x.2 3) (x.2 0)
        simp [move_three]
      · show ({(G.move 3 x).2 0, (G.move 3 x).2 1} : Finset (Fin 4)) =
          ({x.2 0, x.2 1} : Finset (Fin 4)).map (G.vertexMap (x.1, x.2 3)).toEmbedding
        simp [move_three, Finset.map_insert]
  · rintro ⟨z⟩
    refine congrArg (Quot.mk _) (Subtype.ext (Prod.ext rfl (Prod.ext (hord0 z)
      (Subtype.ext (funext fun k ↦ Subtype.ext ?_)))))
    show ({ord z 0, ord z 1} : Finset (Fin 4)) = (z.1.2.2.1 k).1
    rw [hk k, hord1]
  · rintro ⟨x, hx⟩
    induction x using Quot.ind with | mk f => ?_
    refine Subtype.ext ?_
    let z : G.CuspFlag c {2} := ⟨(f.1, f.2 0, ⟨fun k ↦ ⟨{f.2 0, f.2 1}, by
      rw [Finset.card_pair (f.2.injective.ne (by decide)), Finset.mem_singleton.1 k.2]⟩,
      fun _ _ _ ↦ subset_rfl⟩), hx, fun _ ↦ Finset.mem_insert_self _ _⟩
    exact hcellEq f.1 (ord z) f.2 (hord0 z) (hord1 z).symm

end TetrahedralGluing

end Canon

namespace TuraevViro.GluedTetrahedra

open Canon Finset

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- Vertex classes in the two models. -/
def otherClassEquiv : T.VertexClass ≃ T.toOtherGluing.Vertex where
  toFun := Quot.lift (fun x ↦ Quot.mk _ x) fun _ _ h ↦ Quot.sound (T.vertexRel_of_vertexStep h)
  invFun := Quot.lift (fun x ↦ Quot.mk _ x) fun _ _ h ↦
    (T.vertexStep_of_vertexRel h).elim (fun h ↦ Quot.sound h) fun h ↦ (Quot.sound h).symm
  left_inv := Quot.ind fun _ ↦ rfl
  right_inv := Quot.ind fun _ ↦ rfl

/-- An oriented triangulation is a signed gluing. -/
theorem isSigned_one (hsign : ∀ f, Equiv.Perm.sign (T.perm f) = -1) :
    T.toOtherGluing.IsSigned fun _ ↦ 1 := fun p ↦ by
  obtain ⟨⟨f, b⟩, rfl⟩ := T.side.surjective p
  rw [toOtherGluing_vertexMap_side]
  cases b <;> simp [sideMap, hsign]


/-- The classes at the ends of an edge, read from its two ends in the other model. -/
theorem ends_eq (hsign : ∀ f, Equiv.Perm.sign (T.perm f) = -1) (e : T.Edge) :
    (T.ends e).map T.otherClassEquiv =
      s(T.toOtherGluing.orderVertex
          (T.toOtherGluing.ringEquiv (T.isSigned_one hsign) ⟨T.otherEdgeEquiv e, 0, false⟩),
        T.toOtherGluing.orderVertex
          (T.toOtherGluing.ringEquiv (T.isSigned_one hsign) ⟨T.otherEdgeEquiv e, 0, true⟩)) := by
  set G := T.toOtherGluing
  have hσ := T.isSigned_one hsign
  obtain ⟨t, a, b, hab, rfl⟩ := T.exists_joinEdge e
  have hex : ∀ a b : Fin 4, a ≠ b → ∃ π : Equiv.Perm (Fin 4), π 0 = a ∧ π 1 = b := by
    decide +kernel
  obtain ⟨π, h0, h1⟩ := hex a b hab
  have hE : G.flagEdge (t, π) = T.otherEdgeEquiv (T.joinEdge t a b) := by
    rw [show T.joinEdge t a b = T.edge t ⟨{a, b}, card_pair hab⟩ from
      congrArg (T.edge t) (Subtype.ext (by simp [TetEdge.join, TetEdge.mk', hab])),
      otherEdgeEquiv_edge]
    exact congrArg (Quot.mk _) (Prod.ext rfl (Subtype.ext (by
      simp [TetrahedralGluing.orderEdge, h0, h1])))
    exact hab
  obtain ⟨⟨E, k, β⟩, hx⟩ := (G.ringEquiv hσ).surjective (t, π)
  have hEe : E = T.otherEdgeEquiv (T.joinEdge t a b) := by
    rw [← hE, ← hx]
    cases β <;> simp [TetrahedralGluing.ringEquiv_apply, TetrahedralGluing.ringPoint,
      TetrahedralGluing.flagEdge_move, TetrahedralGluing.flagEdge_ringFlag]
  have hv : ∀ β', G.orderVertex (G.ringEquiv hσ ⟨E, k, β'⟩) =
      G.orderVertex (G.ringEquiv hσ ⟨E, 0, β'⟩) := fun β' ↦ by
    have h : G.cell {2, 3} (G.ringEquiv hσ ⟨E, k, β'⟩) =
        G.cell {2, 3} (G.ringEquiv hσ ⟨E, 0, β'⟩) := by
      refine (G.edgeEndEquiv hσ).injective ?_
      show ((((G.ringEquiv hσ).symm (G.ringEquiv hσ ⟨E, k, β'⟩)).1,
          ((G.ringEquiv hσ).symm (G.ringEquiv hσ ⟨E, k, β'⟩)).2.2) : G.Edge × Bool) =
        (((G.ringEquiv hσ).symm (G.ringEquiv hσ ⟨E, 0, β'⟩)).1,
          ((G.ringEquiv hσ).symm (G.ringEquiv hσ ⟨E, 0, β'⟩)).2.2)
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact congrArg (TetrahedralGluing.Cell.lift G.orderVertex fun j hj x ↦
      G.orderVertex_move (by revert hj; revert j; decide) x) h
  have hfirst : G.orderVertex (t, π) = T.otherClassEquiv (Quot.mk _ (t, a)) := by
    show G.vertex t (π 0) = _
    rw [h0]
    rfl
  have hsecond : G.orderVertex (G.move 0 (t, π)) = T.otherClassEquiv (Quot.mk _ (t, b)) := by
    rw [G.move_of_ne (by decide)]
    show G.vertex t ((π * Equiv.swap 0 1 : Equiv.Perm (Fin 4)) 0) = _
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, h1]
    rfl
  rw [← hx] at hfirst hsecond
  rw [G.move_zero_ringEquiv hσ] at hsecond
  rw [hv] at hfirst hsecond
  rw [T.ends_joinEdge t hab, Sym2.map_mk, ← hfirst, ← hsecond, ← hEe]
  cases β
  · rfl
  · exact Sym2.eq_swap

/-- **A torus cusp has Euler characteristic zero:** twice the number of edge ends at a vertex
class is the number of corners in it. -/
theorem two_mul_sum_count_ends (hideal : T.IsIdeal)
    (hsign : ∀ f, Equiv.Perm.sign (T.perm f) = -1)
    (hM : IsTopologicalManifoldWithBoundary 3 M)
    (htorus : ∀ x ∈ manifoldBoundary 3 M,
      Nonempty (connectedComponentIn (manifoldBoundary 3 M) x ≃ₜ Circle × Circle))
    [DecidableEq T.VertexClass] (c : T.VertexClass) :
    2 * ∑ e : T.Edge, (T.ends e).toMultiset.count c =
      (univ.filter fun x : T.Tet × Fin 4 ↦ (Quot.mk _ x : T.VertexClass) = c).card := by
  classical
  set G := T.toOtherGluing
  have hσ := T.isSigned_one hsign
  let e : G.GluedSpace ≃ₜ M := T.otherSpaceHomeomorph.symm.trans T.homeo
  have := hM.t2Space
  have : T2Space G.GluedSpace := e.isEmbedding.t2Space
  set d := T.otherClassEquiv c
  obtain ⟨y, hy⟩ := G.nonempty_cuspSurface d
  have hcomp : e '' G.cuspSurface d = connectedComponentIn (manifoldBoundary 3 M) (e y) := by
    rw [TetrahedralGluing.cuspSurface_eq_connectedComponentIn (G := G)
        (fun t v _ ↦ hideal.1 t v) hy,
      ← G.image_truncationTriangles_eq_manifoldBoundary e hM]
    exact e.image_connectedComponentIn
      (TetrahedralGluing.cuspSurface_subset (G := G) (fun t v _ ↦ hideal.1 t v) hy)
  obtain ⟨τ⟩ := htorus (e y) (by
    rw [← G.image_truncationTriangles_eq_manifoldBoundary e hM]
    exact Set.mem_image_of_mem e
      (TetrahedralGluing.cuspSurface_subset (G := G) (fun t v _ ↦ hideal.1 t v) hy))
  have hzero : HasEulerChar ↥(G.cuspSurface d) 0 :=
    hasEulerChar_circle_prod_circle.of_homeomorph
      (((e.image _).trans (Homeomorph.setCongr hcomp)).trans τ).symm
  obtain ⟨χ, hχ, hcount⟩ := G.hasEulerChar_cuspSurface (c := d)
  rw [hχ.unique hzero, TetrahedralGluing.card_cuspFlagClass_two] at hcount
  -- the ends at the class
  let endVertex : G.Edge × Bool → G.Vertex :=
    fun p ↦ G.orderVertex (G.ringEquiv hσ ⟨p.1, 0, p.2⟩)
  rw [← Nat.card_congr (Equiv.subtypeEquiv (p := fun p ↦ endVertex p = d)
    (G.edgeEndEquiv hσ).symm fun p ↦ Iff.rfl)] at hcount
  have hends : Nat.card {p : G.Edge × Bool // endVertex p = d} =
      ∑ f : T.Edge, (T.ends f).toMultiset.count c := by
    let e' : {p : G.Edge × Bool // endVertex p = d} ≃
        Σ f : T.Edge, {b : Bool // endVertex (T.otherEdgeEquiv f, b) = d} :=
      { toFun := fun p ↦ ⟨T.otherEdgeEquiv.symm p.1.1, p.1.2, by simpa using p.2⟩
        invFun := fun p ↦ ⟨(T.otherEdgeEquiv p.1, p.2.1), p.2.2⟩
        left_inv := fun p ↦ Subtype.ext (by simp)
        right_inv := fun _ ↦ Sigma.subtype_ext (by simp) rfl }
    rw [Nat.card_congr e', Nat.card_sigma]
    refine sum_congr rfl fun f _ ↦ ?_
    have h := T.ends_eq hsign f
    have hmap : ∀ z : Sym2 T.VertexClass, z.toMultiset.count c =
        (z.map T.otherClassEquiv).toMultiset.count d := by
      intro z
      induction z using Sym2.ind with
      | _ x y => simp [Sym2.toMultiset, d, List.count_cons]
    rw [hmap, h, Nat.card_eq_fintype_card]
    show Fintype.card {b : Bool // endVertex (T.otherEdgeEquiv f, b) = d} =
      (s(endVertex (T.otherEdgeEquiv f, false),
        endVertex (T.otherEdgeEquiv f, true))).toMultiset.count d
    generalize hx : endVertex (T.otherEdgeEquiv f, false) = x
    generalize hy : endVertex (T.otherEdgeEquiv f, true) = y
    rw [Fintype.card_subtype, card_filter, Fintype.sum_bool, hx, hy]
    have hsym : (s(x, y)).toMultiset = {x, y} := rfl
    by_cases h1 : d = x <;> by_cases h2 : d = y <;>
      simp [hsym, Multiset.count_cons, Multiset.count_singleton, h1, h2, Ne.symm, eq_comm]
  have hcorners : Nat.card {x : G.Tetrahedron × Fin 4 // G.vertex x.1 x.2 = d} =
      (univ.filter fun x : T.Tet × Fin 4 ↦ (Quot.mk _ x : T.VertexClass) = c).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact congrArg card (filter_congr fun x _ ↦ T.otherClassEquiv.injective.eq_iff
      (a := Quot.mk _ x) (b := c))
  omega

/-- **As many edges as tetrahedra.** -/
theorem card_edge_eq_card_tet (hideal : T.IsIdeal)
    (hsign : ∀ f, Equiv.Perm.sign (T.perm f) = -1)
    (hM : IsTopologicalManifoldWithBoundary 3 M)
    (htorus : ∀ x ∈ manifoldBoundary 3 M,
      Nonempty (connectedComponentIn (manifoldBoundary 3 M) x ≃ₜ Circle × Circle)) :
    Fintype.card T.Edge = Fintype.card T.Tet := by
  classical
  have h := sum_congr rfl fun c (_ : c ∈ (univ : Finset T.VertexClass)) ↦
    T.two_mul_sum_count_ends hideal hsign hM htorus c
  rw [← card_eq_sum_card_fiberwise fun x _ ↦ mem_univ (Quot.mk _ x : T.VertexClass), ← mul_sum,
    Finset.sum_comm, sum_congr rfl fun e _ ↦
      (Multiset.sum_count_eq_card (s := univ) fun a _ ↦ mem_univ a).trans (Sym2.card_toMultiset _),
    sum_const, card_univ, card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul] at h
  omega

end TuraevViro.GluedTetrahedra

end
