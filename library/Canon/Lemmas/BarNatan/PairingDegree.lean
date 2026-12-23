/-
Homogeneous morphisms of degree zero between pairings.
-/
import Canon.Lemmas.BarNatan.GradedCob

/-!
# Morphisms of degree zero between pairings

A smoothing without loops is a pairing of the boundary points.  In `BarNatan.Cob3l k` a
homogeneous morphism of degree `0` from a pairing to itself is an integer multiple of the
identity (`BarNatan.Cob3l.exists_eq_zsmul_id_of_mem_homogeneous`); between two different
pairings there is no nonzero homogeneous morphism of degree `0`
(`BarNatan.Cob3l.eq_zero_of_mem_homogeneous_of_pair_ne`): in a cobordism between them the
component through a boundary point whose two partners differ contains four boundary points, so
it has negative weight, the other components through boundary points have weight at most `0`,
and a cobordism of degree `0` must then have a closed sphere.  The two statements are repeated
in the category `BarNatan.GCob3l k` of smoothings with degree shifts.
-/

open CategoryTheory

namespace BarNatan

variable {k : ℕ}

namespace Cobordism

open Finset

variable {O O' : Smoothing k}

/-- A component through a vertical line has weight at most `0`: it is bounded by at least one
circle and contains at least two vertical lines. -/
theorem partWeight_cls_inl_nonpos (C : Cobordism O O') (i : Fin k) :
    partWeight O O' (C.genus (Sum.inl i)) (C.cls (Sum.inl i)) ≤ 0 := by
  have h1 := C.one_le_circleCount_cls i
  have h2 := C.one_le_pointCount_cls_div_two i
  unfold partWeight
  omega

/-- A component through the vertical line over a boundary point whose partners in the two
smoothings differ contains at least four vertical lines: those over the point, over its two
partners, and over the partner in the bottom smoothing of its partner in the top smoothing. -/
theorem two_le_pointCount_cls_div_two (C : Cobordism O O') {i : Fin k}
    (h : O.pair i ≠ O'.pair i) : 2 ≤ pointCount (C.cls (Sum.inl i)) / 2 := by
  have hsub : ({i, O.pair i, O'.pair i, O.pair (O'.pair i)} : Finset (Fin k)) ⊆
      univ.filter fun j : Fin k => (Sum.inl j : Port O O') ∈ C.cls (Sum.inl i) := by
    intro j hj
    simp only [mem_insert, mem_singleton] at hj
    refine mem_filter.2 ⟨mem_univ _, (mem_cls C).2 ?_⟩
    rcases hj with rfl | rfl | rfl | rfl
    · exact C.rel.refl _
    · exact C.rel_pair i
    · exact C.rel_pair' i
    · exact C.rel.trans (C.rel_pair' i) (C.rel_pair _)
  have h4 : ({i, O.pair i, O'.pair i, O.pair (O'.pair i)} : Finset (Fin k)).card = 4 := by
    have h1 : i ≠ O.pair i := fun h1 => O.pair_ne i h1.symm
    have h2 : i ≠ O'.pair i := fun h2 => O'.pair_ne i h2.symm
    have h3 : i ≠ O.pair (O'.pair i) := fun h3 =>
      h ((congrArg O.pair h3).trans (O.pair_pair _))
    have h5 : O.pair i ≠ O.pair (O'.pair i) := fun h5 => by
      have h6 := congrArg O.pair h5
      rw [O.pair_pair, O.pair_pair] at h6
      exact h2 h6
    have h6 : O'.pair i ≠ O.pair (O'.pair i) := fun h6 => O.pair_ne _ h6.symm
    rw [card_insert_of_notMem (by simp [h1, h2, h3]), card_insert_of_notMem (by simp [h, h5]),
      card_pair h6]
  have h2 := card_le_card hsub
  rw [h4] at h2
  exact (Nat.le_div_iff_mul_le (by decide)).2 h2

/-- **A cobordism of degree `0` between two different pairings has a closed sphere.**  The
component through a boundary point whose two partners differ has negative weight, the other
components have weight at most `0`, so some closed component has positive Euler
characteristic. -/
theorem zero_mem_closed_of_degree_eq_zero [IsEmpty O.Loop] [IsEmpty O'.Loop]
    (C : Cobordism O O') (h : O.pair ≠ O'.pair) (hd : C.degree = 0) : 0 ∈ C.closed := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  -- the components through boundary points have weight at most `0`
  have hnonpos : ∀ r ∈ univ.image C.cls, partWeight O O' (r.sup C.genus) r ≤ 0 := by
    intro r hr
    obtain ⟨x, -, rfl⟩ := mem_image.1 hr
    rw [sup_genus_cls]
    rcases x with j | l | l
    · exact C.partWeight_cls_inl_nonpos j
    · exact isEmptyElim l
    · exact isEmptyElim l
  -- the component through `i` has negative weight
  have hneg : partWeight O O' ((C.cls (Sum.inl i)).sup C.genus) (C.cls (Sum.inl i)) ≤ -1 := by
    have h1 := C.one_le_circleCount_cls i
    have h2 := C.two_le_pointCount_cls_div_two hi
    unfold partWeight
    omega
  have hsum : ∑ r ∈ univ.image C.cls, partWeight O O' (r.sup C.genus) r ≤ -1 := by
    rw [← add_sum_erase _ _ (mem_image_of_mem C.cls (mem_univ (Sum.inl i)))]
    have hrest : ∑ r ∈ (univ.image C.cls).erase (C.cls (Sum.inl i)),
        partWeight O O' (r.sup C.genus) r ≤ 0 :=
      sum_nonpos fun r hr => hnonpos r (mem_of_mem_erase hr)
    omega
  by_contra h0
  -- without a sphere the closed components have Euler characteristic at most `0`
  have hclosed : (C.closed.map fun g : ℕ => 2 - 2 * (g : ℤ)).sum ≤ 0 := by
    have := Multiset.sum_le_card_nsmul (C.closed.map fun g : ℕ => 2 - 2 * (g : ℤ)) 0
      (fun y hy => by
        obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.1 hy
        have hg0 : g ≠ 0 := fun hg0 => h0 (hg0 ▸ hg)
        omega)
    rwa [smul_zero] at this
  unfold degree at hd
  omega

end Cobordism

/-- **There is no nonzero morphism of degree `0` between two different pairings**: in
`Cob3l k`, a homogeneous morphism of degree `0` between two smoothings without loops whose
arcs differ is zero. -/
theorem Cob3l.eq_zero_of_mem_homogeneous_of_pair_ne {O O' : Smoothing k} [IsEmpty O.Loop]
    [IsEmpty O'.Loop] (h : O.pair ≠ O'.pair) {f : Cob3l.of O ⟶ Cob3l.of O'}
    (hf : f ∈ Cob3l.homogeneous O O' 0) : f = 0 := by
  refine AddSubgroup.closure_induction (p := fun f _ => f = 0) ?_ rfl ?_ ?_ hf
  · rintro f ⟨C, hC, rfl⟩
    exact Cob3l.homMk_eq_zero_of_sphere C (C.zero_mem_closed_of_degree_eq_zero h hC)
  · rintro x y _ _ rfl rfl
    exact add_zero 0
  · rintro x _ rfl
    exact neg_zero

/-- In the category of smoothings with degree shifts, every morphism between two smoothings
without loops, with the same shift and different arcs, is zero. -/
theorem GCob3l.eq_zero_of_pair_ne {X Y : GCob3l k} (hX : IsEmpty X.smoothing.Loop)
    (hY : IsEmpty Y.smoothing.Loop) (hn : X.shift = Y.shift)
    (h : X.smoothing.pair ≠ Y.smoothing.pair) (f : X ⟶ Y) : f = 0 := by
  have hf := GCob3l.Hom.val_mem f
  rw [hn, sub_self] at hf
  exact GCob3l.hom_ext (Cob3l.eq_zero_of_mem_homogeneous_of_pair_ne h hf)

/-- In the category of smoothings with degree shifts, every endomorphism of a smoothing
without loops is an integer multiple of the identity. -/
theorem GCob3l.exists_eq_zsmul_id (X : GCob3l k) (hX : IsEmpty X.smoothing.Loop) (f : X ⟶ X) :
    ∃ n : ℤ, f = n • 𝟙 X := by
  have hf := GCob3l.Hom.val_mem f
  rw [sub_self] at hf
  obtain ⟨n, hn⟩ := Cob3l.exists_eq_zsmul_id_of_mem_homogeneous hf
  refine ⟨n, GCob3l.hom_ext (hn.trans ?_)⟩
  exact ((congrArg (n • ·) ((GCob3l.forget k).map_id X).symm).trans
    ((GCob3l.forget k).map_zsmul (f := 𝟙 X) (r := n)).symm)

end BarNatan
