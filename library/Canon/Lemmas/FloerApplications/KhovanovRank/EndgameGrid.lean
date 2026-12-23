/-
Totals of tilde and hat grid homology of a knot over a field.
-/
import Canon.Lemmas.Dowlin.TildeDelta
import Canon.Lemmas.Dowlin.WeightedComplex
import Canon.Lemmas.GridConcordance.Mirror.SignedHatMirror

/-!
# Total tilde and hat grid homology of a knot

For a grid diagram of a knot and a field, the total tilde homology is the homology of the weighted
grid complex with weight zero on the marks and one elsewhere, and has `2 ^ (n - 1)` times the
dimension of the total hat homology.  Over the field with two elements the total hat homology
depends on the knot alone and is that of the mirror image, so a bound on the tilde homology of one
grid diagram of the mirror image bounds the hat homology of every grid diagram of the knot.

## Main results

* `FarFloer.KhovanovRank.finrank_homologyIn_weightedBoundary_eq`: tilde as a weighted complex.
* `FarFloer.KhovanovRank.finrank_hat_le_of_tilde_bound`: the bound passed on.
-/

open scoped Manifold DirectSum
open Finset

namespace FarFloer.KhovanovRank

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {n n' : ℕ}
  {G : Grid.Diagram n} {G' : Grid.Diagram n'} (k : Type) [Field k]

/-- The bidegrees of the grid states of a diagram. -/
noncomputable def stateBidegrees (G : Grid.Diagram n) : Finset (ℤ × ℤ) :=
  univ.image fun x => (G.maslov x, G.totalAlexander x)

/-- Hat homology of a diagram of a knot lives in the bidegrees of its states. -/
theorem subsingleton_hat_of_notMem (hG : G.Presents K) {S : Grid.EmptyRectB n → ℤˣ}
    (hS : Grid.IsSignFunction k S) (c : Fin n) {b : ℤ × ℤ} (hb : b ∉ stateBidegrees G) :
    Subsingleton (G.gridHomology k S {c} b.1 fun _ => (b.2 : ℚ)) := by
  have := G.finite_gridHomology k S {c} b.1 fun _ => (b.2 : ℚ)
  refine (Module.finrank_zero_iff (R := k)).1 (by_contra fun h => hb ?_)
  obtain ⟨x, hM, hA⟩ := GridConcordance.exists_maslov_eq_of_finrank_singleton_ne_zero k G
    hG.comp_eq hS c b.1 b.2 h
  have hA' := congrFun hA (G.comp c)
  rw [G.alexander_eq_totalAlexander hG.comp_eq] at hA'
  exact mem_image.2 ⟨x, mem_univ x, Prod.ext hM (by exact_mod_cast hA')⟩

/-- The total hat homology of a diagram of a knot is finite-dimensional. -/
theorem finite_hat (hG : G.Presents K) {S : Grid.EmptyRectB n → ℤˣ}
    (hS : Grid.IsSignFunction k S) (c : Fin n) :
    Module.Finite k (⨁ MA : ℤ × ℤ, G.gridHomology k S {c} MA.1 fun _ => (MA.2 : ℚ)) := by
  have : ∀ MA : ℤ × ℤ, Module.Finite k (G.gridHomology k S {c} MA.1 fun _ => (MA.2 : ℚ)) :=
    fun MA => G.finite_gridHomology k S {c} _ _
  refine Grid.finite_directSum_of_finite_nontrivial (R := k) _
    ((stateBidegrees G).finite_toSet.subset fun b hb => ?_)
  have : Nontrivial (G.gridHomology k S {c} b.1 fun _ => (b.2 : ℚ)) := hb
  by_contra h
  exact not_subsingleton _ (subsingleton_hat_of_notMem k hG hS c (by simpa using h))

/-- The total hat homology is the sum of the dimensions in the bidegrees. -/
theorem finrank_hat_eq_finsum (hG : G.Presents K) {S : Grid.EmptyRectB n → ℤˣ}
    (hS : Grid.IsSignFunction k S) (c : Fin n) :
    Module.finrank k (⨁ MA : ℤ × ℤ, G.gridHomology k S {c} MA.1 fun _ => (MA.2 : ℚ)) =
      ∑ᶠ MA : ℤ × ℤ, Module.finrank k (G.gridHomology k S {c} MA.1 fun _ => (MA.2 : ℚ)) := by
  have : ∀ MA : ℤ × ℤ, Module.Finite k (G.gridHomology k S {c} MA.1 fun _ => (MA.2 : ℚ)) :=
    fun MA => G.finite_gridHomology k S {c} _ _
  have := finite_hat k hG hS c
  rw [Module.finrank_directSum_of_subsingleton (R := k) _ (stateBidegrees G) fun b hb =>
    subsingleton_hat_of_notMem k hG hS c hb]
  refine (finsum_eq_sum_of_support_subset _ fun b hb => ?_).symm
  by_contra h
  exact hb (haveI := subsingleton_hat_of_notMem k hG hS c (b := b) (by simpa using h)
    Module.finrank_zero_of_subsingleton)

/-- **Tilde against hat.** The dimensions of tilde homology in all bidegrees add up to
`2 ^ (n - 1)` times the total hat homology. -/
theorem finsum_finrank_univ (hG : G.Presents K) {S : Grid.EmptyRectB n → ℤˣ}
    (hS : Grid.IsSignFunction k S) (c : Fin n) :
    ∑ᶠ MA : ℤ × ℤ, Module.finrank k (G.gridHomology k S univ MA.1 fun _ => (MA.2 : ℚ)) =
      2 ^ (n - 1) *
        Module.finrank k (⨁ MA : ℤ × ℤ, G.gridHomology k S {c} MA.1 fun _ => (MA.2 : ℚ)) := by
  rw [finrank_hat_eq_finsum k hG hS c]
  obtain ⟨m, rfl⟩ := hG.exists_add_two
  let F : ℤ × ℤ → ℕ := fun MA =>
    Module.finrank k (G.gridHomology k S {c} MA.1 fun _ => (MA.2 : ℚ))
  let τ : ℕ → ℤ × ℤ ≃ ℤ × ℤ := fun j => Equiv.addRight ((j : ℤ), (j : ℤ))
  have hF : (Function.support F).Finite := (stateBidegrees G).finite_toSet.subset fun b hb => by
    by_contra h
    exact hb (haveI := subsingleton_hat_of_notMem k hG hS c (b := b) (by simpa using h)
      Module.finrank_zero_of_subsingleton)
  calc ∑ᶠ MA : ℤ × ℤ, Module.finrank k (G.gridHomology k S univ MA.1 fun _ => (MA.2 : ℚ))
      = ∑ᶠ MA, ∑ j ∈ range (m + 2), (m + 1).choose j * F (τ j MA) := finsum_congr fun MA => by
        rw [GridConcordance.finrank_gridHomology_univ_eq_sum_choose k G hG.comp_eq hS c]
        exact sum_congr rfl fun j _ => congrArg _
          (GridConcordance.finrank_gridHomology_congr _ _ _ rfl (by simp [τ]))
    _ = ∑ j ∈ range (m + 2), ∑ᶠ MA, (m + 1).choose j * F (τ j MA) := by
        refine finsum_sum_comm _ _ fun j _ => ?_
        exact (hF.preimage (τ j).injective.injOn).subset fun MA h => right_ne_zero_of_mul h
    _ = ∑ j ∈ range (m + 2), (m + 1).choose j * ∑ᶠ MA, F MA := sum_congr rfl fun j _ => by
        rw [← mul_finsum, finsum_comp_equiv (τ j)]
    _ = 2 ^ (m + 2 - 1) * ∑ᶠ MA, F MA := by
        rw [← sum_mul, Nat.sum_range_choose]
        rfl

/-- The grid complex with all variables put to zero, on the states alone, is the weighted complex
with weight zero on the marks and one elsewhere. -/
theorem blockedBoundary_univ_comp_lmapDomain {A : Type*} [CommRing A] (G : Grid.Diagram n)
    (S : Grid.SignAssignment n) {w : Fin n × Fin n → A} (hO : ∀ i, w (i, G.O i) = 0)
    (hX : ∀ i, w (i, G.X i) = 0)
    (h1 : ∀ p : Fin n × Fin n, p.2 ≠ G.O p.1 → p.2 ≠ G.X p.1 → w p = 1) :
    G.blockedBoundary A S.sign univ ∘ₗ
        Finsupp.lmapDomain A A (fun x : Equiv.Perm (Fin n) => (x, (0 : Fin n → ℕ))) =
      Finsupp.lmapDomain A A (fun x : Equiv.Perm (Fin n) => (x, (0 : Fin n → ℕ))) ∘ₗ
        Grid.weightedBoundary S w := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  change G.blockedBoundary A S.sign univ (Finsupp.mapDomain _ (Finsupp.single x 1)) =
    Finsupp.mapDomain (fun x => (x, (0 : Fin n → ℕ)))
      (Grid.rectCount S _ (Finsupp.single x 1))
  rw [Finsupp.mapDomain_single, G.blockedBoundary_single, Grid.rectCount_single,
    Finsupp.mapDomain_finsetSum]
  simp only [Grid.cellWeight_eq_ite G hO hX h1, apply_ite (Finsupp.single _),
    Finsupp.single_zero, smul_ite, smul_zero, apply_ite (Finsupp.mapDomain _),
    Finsupp.mapDomain_zero, Finsupp.smul_single, Finsupp.mapDomain_single, zsmul_eq_mul, mul_one,
    one_mul]
  rw [sum_ite, sum_const_zero, add_zero, filter_filter]
  refine sum_congr (filter_congr fun r _ => by simp) fun r hr => ?_
  obtain ⟨-, -, hO'⟩ := (mem_filter.1 hr).2
  exact congrArg (fun g => Finsupp.single g _)
    (Prod.ext rfl (funext fun i => by simp [G.rectExponent_eq_zero (hO' i)]))

/-- **The tilde complex as a weighted complex**, in total. -/
theorem finrank_homologyIn_weightedBoundary_eq (hG : G.Presents K) (S : Grid.SignAssignment n)
    {w : Fin n × Fin n → k} (hO : ∀ i, w (i, G.O i) = 0) (hX : ∀ i, w (i, G.X i) = 0)
    (h1 : ∀ p : Fin n × Fin n, p.2 ≠ G.O p.1 → p.2 ≠ G.X p.1 → w p = 1) :
    Module.finrank k (SubquotientHomology.homologyIn (Grid.weightedBoundary S w) ⊤ ⊤) =
      ∑ᶠ MA : ℤ × ℤ, Module.finrank k (G.gridHomology k S.sign univ MA.1 fun _ => (MA.2 : ℚ)) := by
  classical
  obtain ⟨m, rfl⟩ := hG.exists_add_two
  let bl := G.blockedBoundary k S.sign univ
  let W := Grid.weightedBoundary S w
  let ι := Finsupp.lmapDomain k k fun x : Equiv.Perm (Fin (m + 2)) => (x, (0 : Fin (m + 2) → ℕ))
  have hιinj : Function.Injective ι :=
    Finsupp.mapDomain_injective fun x y h => congrArg Prod.fst h
  have hinter : bl ∘ₗ ι = ι ∘ₗ W := blockedBoundary_univ_comp_lmapDomain G S hO hX h1
  let X : ℤ × ℤ → Set (Equiv.Perm (Fin (m + 2))) :=
    fun b => {x | G.maslov x = b.1 ∧ G.totalAlexander x = b.2}
  have hgen : ∀ (x : Equiv.Perm (Fin (m + 2))) (M A : ℤ),
      G.generatorDegree (x, 0) = (M, fun _ => (A : ℚ)) ↔
        G.maslov x = M ∧ G.totalAlexander x = A := fun x M A => by
    rw [G.generatorDegree_zero, Prod.mk.injEq]
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h => funext fun c => ?_⟩
    · have := congrFun h (G.comp 0)
      rw [G.alexander_eq_totalAlexander hG.comp_eq] at this
      exact_mod_cast this
    · rw [G.alexander_eq_totalAlexander hG.comp_eq, h]
  have hpiece : ∀ b : ℤ × ℤ, G.gradedPiece k univ b.1 (fun _ => (b.2 : ℚ)) =
      (Finsupp.supported k k (X b)).map ι := fun b => by
    rw [Finsupp.lmapDomain_supported]
    refine congrArg (Finsupp.supported k k) (Set.ext fun g => ⟨fun hg => ?_, ?_⟩)
    · have h0 : g = (g.1, 0) := Prod.ext rfl (funext fun i => hg.1 i (mem_univ i))
      exact ⟨g.1, (hgen g.1 _ _).1 (h0 ▸ hg.2), h0.symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨fun i _ => rfl, (hgen x _ _).2 hx⟩
  have hpieceRank : ∀ b : ℤ × ℤ,
      Module.finrank k (G.gradedPiece k univ b.1 fun _ => (b.2 : ℚ)) =
        Module.finrank k (Finsupp.supported k k (X b)) := fun b => by
    rw [hpiece, (Submodule.equivMapOfInjective ι hιinj _).symm.finrank_eq]
  have hmapRank : ∀ b : ℤ × ℤ,
      Module.finrank k ((G.gradedPiece k univ b.1 fun _ => (b.2 : ℚ)).map bl) =
        Module.finrank k ((Finsupp.supported k k (X b)).map W) := fun b => by
    rw [hpiece, ← Submodule.map_comp, hinter, Submodule.map_comp,
      (Submodule.equivMapOfInjective ι hιinj _).symm.finrank_eq]
  have hW : ∀ b : ℤ × ℤ, (Finsupp.supported k k (X b)).map W ≤
      Finsupp.supported k k (X (b.1 - 1, b.2)) := fun b => by
    have h : ((Finsupp.supported k k (X b)).map W).map ι ≤
        (Finsupp.supported k k (X (b.1 - 1, b.2))).map ι := by
      rw [← Submodule.map_comp, ← hinter, Submodule.map_comp, ← hpiece, ← hpiece]
      refine Submodule.map_le_iff_le_comap.2 fun v hv => ?_
      refine G.blockedBoundary_mem_gradedPiece k S.sign univ ?_
      rwa [sub_add_cancel]
    exact (Submodule.map_le_map_iff_of_injective hιinj _ _).1 h
  have hsq : (⊤ : Submodule k _).map W ≤ LinearMap.ker W ⊓ ⊤ := by
    rw [inf_top_eq]
    rintro _ ⟨v, -, rfl⟩
    refine LinearMap.mem_ker.2 (hιinj ?_)
    rw [map_zero, ← LinearMap.comp_apply ι, ← hinter, LinearMap.comp_apply,
      ← LinearMap.comp_apply ι, ← hinter, LinearMap.comp_apply]
    exact LinearMap.congr_fun (G.blockedBoundary_comp_blockedBoundary_of_isSignFunction k
      (S.isSignFunction k) univ) _
  have key := GridConcordance.finrank_cyclesModBoundaries_add W ⊤ ⊤ hsq
  -- the bidegrees of the states and those one step below
  let t : Finset (ℤ × ℤ) := stateBidegrees G ∪ (stateBidegrees G).image fun b => (b.1 - 1, b.2)
  have hcover : (⊤ : Submodule k (Equiv.Perm (Fin (m + 2)) →₀ k)) =
      Finsupp.supported k k (⋃ b ∈ t, X b) := by
    rw [← Finsupp.supported_univ (R := k) (M := k)]
    refine congrArg _ (Set.eq_univ_of_forall fun x => Set.mem_iUnion₂.2 ?_).symm
    exact ⟨(G.maslov x, G.totalAlexander x),
      mem_union_left _ (mem_image_of_mem _ (mem_univ x)), rfl, rfl⟩
  let up : ℤ × ℤ → ℤ × ℤ := fun b => (b.1 + 1, b.2)
  have hcover' : (⊤ : Submodule k (Equiv.Perm (Fin (m + 2)) →₀ k)) =
      Finsupp.supported k k (⋃ b ∈ t, X (up b)) := by
    rw [← Finsupp.supported_univ (R := k) (M := k)]
    refine congrArg _ (Set.eq_univ_of_forall fun x => Set.mem_iUnion₂.2 ?_).symm
    exact ⟨(G.maslov x - 1, G.totalAlexander x), mem_union_right _
      (mem_image_of_mem _ (mem_image_of_mem _ (mem_univ x))), by simp [up], rfl⟩
  have hdisj : ∀ (f : ℤ × ℤ → ℤ × ℤ), Function.Injective f → ∀ a ∈ t, ∀ b ∈ t, a ≠ b →
      Disjoint (X (f a)) (X (f b)) := fun f hf a _ b _ hab => Set.disjoint_left.2 fun x ha hb =>
    hab (hf (Prod.ext (ha.1.symm.trans hb.1) (ha.2.symm.trans hb.2)))
  have hA := KnotFloer.finrank_map_supported_biUnion W t X (fun b => X (b.1 - 1, b.2))
    (fun b _ => hW b) (hdisj _ fun a b h => by simpa [Prod.ext_iff] using h)
  have hB := KnotFloer.finrank_map_supported_biUnion W t (fun b => X (up b)) X
    (fun b _ => (hW (up b)).trans_eq (by simp [up])) (hdisj id Function.injective_id)
  have hC := KnotFloer.finrank_map_supported_biUnion (LinearMap.id (R := k)) t X X
    (fun b _ => (Submodule.map_id _).le) (hdisj id Function.injective_id)
  rw [Submodule.map_id, sum_congr rfl fun b _ => congrArg (fun P : Submodule k _ =>
    Module.finrank k P) (Submodule.map_id (Finsupp.supported k k (X b)))] at hC
  rw [← hcover] at hA hC
  rw [← hcover'] at hB
  have hb : ∀ b : ℤ × ℤ,
      Module.finrank k (G.gridHomology k S.sign univ b.1 fun _ => (b.2 : ℚ)) +
          Module.finrank k ((Finsupp.supported k k (X b)).map W) +
          Module.finrank k ((Finsupp.supported k k (X (up b))).map W) =
        Module.finrank k (Finsupp.supported k k (X b)) := fun b => by
    rw [← hmapRank, ← hmapRank, ← hpieceRank]
    exact GridConcordance.finrank_gridHomology_add_rank_add_rank G k (S.isSignFunction k) univ
      b.1 _
  have hsum : ∑ b ∈ t, Module.finrank k (G.gridHomology k S.sign univ b.1 fun _ => (b.2 : ℚ)) +
      ∑ b ∈ t, Module.finrank k ((Finsupp.supported k k (X b)).map W) +
      ∑ b ∈ t, Module.finrank k ((Finsupp.supported k k (X (up b))).map W) =
        ∑ b ∈ t, Module.finrank k (Finsupp.supported k k (X b)) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun b _ => hb b
  rw [finsum_eq_sum_of_support_subset _ (s := t) fun b h => ?_]
  · change Module.finrank k (Grid.cyclesModBoundaries W ⊤ ⊤) = _
    omega
  · have := hb b
    obtain ⟨x, hx⟩ : (X b).Nonempty := Set.nonempty_iff_ne_empty.2 fun he => by
      rw [he, Finsupp.supported_empty, finrank_bot] at this
      simp only [Function.mem_support] at h
      omega
    exact mem_union_left _ (mem_image.2 ⟨x, mem_univ x, Prod.ext hx.1 hx.2⟩)

/-- **Invariance over two elements.** Two grid diagrams of one knot have hat homology of the same
dimension in every bidegree. -/
theorem finrank_gridHomology_two_eq_of_presents (h : G.Presents K) (h' : G'.Presents K)
    {S : Grid.EmptyRectB n → ℤˣ} {S' : Grid.EmptyRectB n' → ℤˣ} (c : Fin n) (c' : Fin n')
    (d : ℤ) (a : ℚ) :
    Module.finrank (ZMod 2) (G.gridHomology (ZMod 2) S {c} d fun _ => a) =
      Module.finrank (ZMod 2) (G'.gridHomology (ZMod 2) S' {c'} d fun _ => a) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  obtain ⟨u, L, hL, hLK⟩ := Grid.Diagram.presents_iff_exists_presentsAt.1 h
  obtain ⟨u', L', hL', hLK'⟩ := Grid.Diagram.presents_iff_exists_presentsAt.1 h'
  let e := (Equiv.ofBijective _ hL.1).symm
  let e' := (Equiv.ofBijective _ hL'.1).symm
  have he : ∀ i, e (G.comp (u i)) = i := (Equiv.ofBijective _ hL.1).symm_apply_apply
  have he' : ∀ i, e' (G'.comp (u' i)) = i := (Equiv.ofBijective _ hL'.1).symm_apply_apply
  have hmove := Grid.Diagram.lMoveEquiv_of_presentsAt K G G' u u' ⟨L, hL, hLK⟩
    ⟨L', hL', hLK'⟩ (fun i => e (G.comp i)) (fun i => e' (G'.comp i))
    (fun i => by rw [G.comp_next]) he (fun i => by rw [G'.comp_next]) he'
  obtain ⟨-, hhat⟩ := (Grid.Diagram.isMoveInvariant_minusHatEquiv (ZMod 2)).of_lMoveEquiv hmove e
    (fun _ => rfl) e' (fun _ => rfl) u he u' he' (Grid.isSignFunction_of_two_eq_zero h2 S)
    (Grid.isSignFunction_of_two_eq_zero h2 S')
  have him : ∀ {N : ℕ} (v : Fin 1 → Fin N), univ.image v = {v 0} := fun v => by
    rw [univ_unique, image_singleton, Fin.default_eq_zero]
  obtain ⟨f⟩ := hhat d fun _ => a
  rw [him u, him u'] at f
  rw [GridConcordance.finrank_gridHomology_singleton_eq (ZMod 2) G h.comp_eq
      (Grid.isSignFunction_of_two_eq_zero h2 S) c (u 0),
    GridConcordance.finrank_gridHomology_singleton_eq (ZMod 2) G' h'.comp_eq
      (Grid.isSignFunction_of_two_eq_zero h2 S') c' (u' 0)]
  exact (f.toLinearEquiv fun c x => (f.toAddMonoidHom.toZModLinearMap 2).map_smul c x).finrank_eq

/-- The total hat homology over two elements of the mirror image is that of the knot. -/
theorem finrank_hat_two_sphereMirror (h : G.Presents K) (h' : G'.Presents K.sphereMirror)
    (S : Grid.SignAssignment n) (S' : Grid.SignAssignment n') (c : Fin n) (c' : Fin n') :
    Module.finrank (ZMod 2)
        (⨁ MA : ℤ × ℤ, G'.gridHomology (ZMod 2) S'.sign {c'} MA.1 fun _ => (MA.2 : ℚ)) =
      Module.finrank (ZMod 2)
        (⨁ MA : ℤ × ℤ, G.gridHomology (ZMod 2) S.sign {c} MA.1 fun _ => (MA.2 : ℚ)) := by
  obtain ⟨m, rfl⟩ := h.exists_add_two
  rw [finrank_hat_eq_finsum (ZMod 2) h' (S'.isSignFunction _) c',
    finrank_hat_eq_finsum (ZMod 2) h (S.isSignFunction _) c,
    ← finsum_comp_equiv (Equiv.neg (ℤ × ℤ))]
  refine finsum_congr fun MA => ?_
  rw [finrank_gridHomology_two_eq_of_presents h' (GridConcordance.presents_reflectCols h)
    (S' := (GridConcordance.reflectSignAssignment S).sign) c' c,
    GridConcordance.finrank_gridHomology_singleton_reflectCols (ZMod 2) G h.comp_eq S _ c c]
  exact GridConcordance.finrank_gridHomology_congr _ _ _ (by simp) (by simp)

/-- **A bound on tilde passed on.** If the weighted complex with weight zero on the marks of one
grid diagram of the mirror image has homology at most `2 ^ (n - 1) * b`, then the total hat
homology over two elements of every grid diagram of the knot is at most `b`. -/
theorem finrank_hat_le_of_tilde_bound (h : G.Presents K.sphereMirror) (h' : G'.Presents K)
    (S : Grid.SignAssignment n) (S' : Grid.SignAssignment n') (c' : Fin n')
    {w : Fin n × Fin n → ZMod 2} (hO : ∀ i, w (i, G.O i) = 0) (hX : ∀ i, w (i, G.X i) = 0)
    (h1 : ∀ p : Fin n × Fin n, p.2 ≠ G.O p.1 → p.2 ≠ G.X p.1 → w p = 1) {b : ℕ}
    (hb : Module.finrank (ZMod 2)
      (SubquotientHomology.homologyIn (Grid.weightedBoundary S w) ⊤ ⊤) ≤ 2 ^ (n - 1) * b) :
    Module.finrank (ZMod 2)
        (⨁ MA : ℤ × ℤ, G'.gridHomology (ZMod 2) S'.sign {c'} MA.1 fun _ => (MA.2 : ℚ)) ≤ b := by
  obtain ⟨m, rfl⟩ := h.exists_add_two
  rw [finrank_homologyIn_weightedBoundary_eq (ZMod 2) h S hO hX h1,
    finsum_finrank_univ (ZMod 2) h (S.isSignFunction _) 0,
    finrank_hat_two_sphereMirror h' h S' S c' 0] at hb
  exact Nat.le_of_mul_le_mul_left hb (by positivity)

end FarFloer.KhovanovRank
