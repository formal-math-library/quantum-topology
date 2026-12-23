/-
The total tilde homology modulo two as the homology of a weighted matrix.
-/
import Canon.Lemmas.Dowlin.TildeDelta
import Canon.Lemmas.Dowlin.WeightedMatrix
import Canon.Khovanov.UnknotDetection.Proofs.TildeTotal

/-!
# The tilde complex modulo two as a matrix

Over two elements, with weight zero on the marks and one elsewhere, the weighted matrix of a grid
diagram of a knot is the tilde complex, so the homology of its action on row vectors has the
dimension of the total tilde homology.

## Main results

* `FarTopology.KH.finrank_weightedMatrix_homology`.
-/

open Finset
open scoped Manifold DirectSum

namespace FarTopology.KH

/-- The dimension of the homology of a square zero endomorphism. -/
theorem finrank_ker_quotient_range_add {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [Module.Finite k V] (T : V →ₗ[k] V) (h : T ∘ₗ T = 0) :
    Module.finrank k (LinearMap.ker T ⧸ (LinearMap.range T).submoduleOf (LinearMap.ker T)) +
      2 * Module.finrank k (LinearMap.range T) = Module.finrank k V := by
  have hle : LinearMap.range T ≤ LinearMap.ker T := LinearMap.range_le_ker_iff.2 h
  have h₁ := ((LinearMap.range T).submoduleOf (LinearMap.ker T)).finrank_quotient_add_finrank
  rw [(Submodule.submoduleOfEquivOfLe hle).finrank_eq] at h₁
  have h₂ := T.finrank_range_add_finrank_ker
  omega

variable {n : ℕ} {G : Grid.Diagram n}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **The total tilde homology modulo two** is the homology of the weighted matrix with weight
zero on the marks and one elsewhere. -/
theorem finrank_weightedMatrix_homology (hG : G.Presents K) (S : Grid.SignAssignment n)
    {w : Fin n × Fin n → ZMod 2} (hO : ∀ i, w (i, G.O i) = 0) (hX : ∀ i, w (i, G.X i) = 0)
    (h1 : ∀ p : Fin n × Fin n, p.2 ≠ G.O p.1 → p.2 ≠ G.X p.1 → w p = 1) :
    Module.finrank (ZMod 2)
        (LinearMap.ker (Grid.weightedMatrix S w).vecMulLinear ⧸
          (LinearMap.range (Grid.weightedMatrix S w).vecMulLinear).submoduleOf
            (LinearMap.ker (Grid.weightedMatrix S w).vecMulLinear)) =
      Module.finrank (ZMod 2) (⨁ MA : ℤ × ℤ,
        G.gridHomology (ZMod 2) (fun _ => 1) univ MA.1 fun _ => (MA.2 : ℚ)) := by
  classical
  obtain ⟨m, rfl⟩ := hG.exists_add_two
  let bl := G.blockedBoundary (ZMod 2) S.sign univ
  let W := Grid.weightedBoundary S w
  let j : Equiv.Perm (Fin (m + 2)) → Equiv.Perm (Fin (m + 2)) × (Fin (m + 2) → ℕ) :=
    fun x => (x, 0)
  let ι := Finsupp.lmapDomain (ZMod 2) (ZMod 2) j
  have hjinj : Function.Injective j := fun x y h => congrArg Prod.fst h
  have hιinj : Function.Injective ι := Finsupp.mapDomain_injective hjinj
  have hinter : bl ∘ₗ ι = ι ∘ₗ W := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    change bl (Finsupp.mapDomain j (Finsupp.single x 1)) =
      Finsupp.mapDomain j (Grid.rectCount S _ (Finsupp.single x 1))
    rw [Finsupp.mapDomain_single, G.blockedBoundary_single, Grid.rectCount_single]
    change _ = Finsupp.mapDomain.addMonoidHom j _
    rw [map_sum]
    simp only [Grid.cellWeight_eq_ite G hO hX h1, apply_ite (Finsupp.single _),
      Finsupp.single_zero, smul_ite, smul_zero, apply_ite (Finsupp.mapDomain.addMonoidHom j),
      map_zero, Finsupp.smul_single, Finsupp.mapDomain.addMonoidHom_apply,
      Finsupp.mapDomain_single, zsmul_eq_mul, mul_one, one_mul]
    rw [sum_ite, sum_const_zero, add_zero, filter_filter]
    refine sum_congr (filter_congr fun r _ => ?_) fun r hr => ?_
    · simp [j]
    · obtain ⟨-, -, hO'⟩ := (mem_filter.1 hr).2
      refine congrArg (fun g => Finsupp.single g _) (Prod.ext rfl (funext fun i => ?_))
      simp [j, G.rectExponent_eq_zero (hO' i)]
  let X : ℤ × ℤ → Set (Equiv.Perm (Fin (m + 2))) :=
    fun b => {x | G.maslov x = b.1 ∧ G.totalAlexander x = b.2}
  have hpiece : ∀ b : ℤ × ℤ, G.gradedPiece (ZMod 2) univ b.1 (fun _ => (b.2 : ℚ)) =
      (Finsupp.supported (ZMod 2) (ZMod 2) (X b)).map ι := fun b => by
    rw [Finsupp.lmapDomain_supported]
    have hgen : ∀ x,
        G.generatorDegree (x, 0) = (b.1, fun _ => (b.2 : ℚ)) ↔ x ∈ X b := fun x => by
      rw [G.generatorDegree_zero, Prod.mk.injEq]
      refine and_congr_right fun _ => ⟨fun h => ?_, fun h => funext fun c => ?_⟩
      · have := congrFun h (G.comp 0)
        rw [G.alexander_eq_totalAlexander hG.comp_eq] at this
        exact_mod_cast this
      · rw [G.alexander_eq_totalAlexander hG.comp_eq, h]
    refine congrArg (Finsupp.supported (ZMod 2) (ZMod 2)) (Set.ext fun g => ⟨fun hg => ?_, ?_⟩)
    · have h0 : g = (g.1, 0) := Prod.ext rfl (funext fun i => hg.1 i (mem_univ i))
      exact ⟨g.1, (hgen g.1).1 (h0 ▸ hg.2), h0.symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨fun i _ => rfl, (hgen x).2 hx⟩
  have hpieceRank : ∀ b : ℤ × ℤ,
      Module.finrank (ZMod 2) (G.gradedPiece (ZMod 2) univ b.1 fun _ => (b.2 : ℚ)) =
        Module.finrank (ZMod 2) (Finsupp.supported (ZMod 2) (ZMod 2) (X b)) := fun b => by
    rw [hpiece, (Submodule.equivMapOfInjective ι hιinj _).symm.finrank_eq]
  have hmapRank : ∀ b : ℤ × ℤ,
      Module.finrank (ZMod 2) ((G.gradedPiece (ZMod 2) univ b.1 fun _ => (b.2 : ℚ)).map bl) =
        Module.finrank (ZMod 2) ((Finsupp.supported (ZMod 2) (ZMod 2) (X b)).map W) := fun b => by
    rw [hpiece, ← Submodule.map_comp, hinter, Submodule.map_comp,
      (Submodule.equivMapOfInjective ι hιinj _).symm.finrank_eq]
  have hW : ∀ b : ℤ × ℤ, (Finsupp.supported (ZMod 2) (ZMod 2) (X b)).map W ≤
      Finsupp.supported (ZMod 2) (ZMod 2) (X (b.1 - 1, b.2)) := fun b => by
    have h : ((Finsupp.supported (ZMod 2) (ZMod 2) (X b)).map W).map ι ≤
        (Finsupp.supported (ZMod 2) (ZMod 2) (X (b.1 - 1, b.2))).map ι := by
      rw [← Submodule.map_comp, ← hinter, Submodule.map_comp, ← hpiece, ← hpiece]
      refine Submodule.map_le_iff_le_comap.2 fun v hv => ?_
      refine G.blockedBoundary_mem_gradedPiece (ZMod 2) S.sign univ ?_
      rwa [sub_add_cancel]
    exact (Submodule.map_le_map_iff_of_injective hιinj _ _).1 h
  have hsq : W ∘ₗ W = 0 := by
    refine LinearMap.ext fun v => hιinj ?_
    rw [LinearMap.comp_apply, LinearMap.zero_apply, map_zero, ← LinearMap.comp_apply ι,
      ← hinter, LinearMap.comp_apply, ← LinearMap.comp_apply ι, ← hinter, LinearMap.comp_apply]
    exact LinearMap.congr_fun (G.blockedBoundary_comp_blockedBoundary_of_isSignFunction (ZMod 2)
      (S.isSignFunction (ZMod 2)) univ) _
  -- the action on row vectors is the boundary
  let e : (Equiv.Perm (Fin (m + 2)) →₀ ZMod 2) ≃ₗ[ZMod 2] (Equiv.Perm (Fin (m + 2)) → ZMod 2) :=
    Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) _
  have hT : (Grid.weightedMatrix S w).vecMulLinear ∘ₗ e.toLinearMap = e.toLinearMap ∘ₗ W := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lsingle_apply, e,
      Finsupp.linearEquivFunOnFinite_single, Matrix.vecMulLinear_apply, Matrix.single_one_vecMul]
    rfl
  have hT' : (Grid.weightedMatrix S w).vecMulLinear =
      e.toLinearMap ∘ₗ W ∘ₗ e.symm.toLinearMap := by
    rw [← LinearMap.comp_assoc, ← hT, LinearMap.comp_assoc, e.comp_symm, LinearMap.comp_id]
  have hker : (Grid.weightedMatrix S w).vecMulLinear ∘ₗ (Grid.weightedMatrix S w).vecMulLinear =
      0 := by
    refine LinearMap.ext fun v => ?_
    rw [hT']
    simp [show ∀ u, W (W u) = 0 from fun u => LinearMap.congr_fun hsq u]
  have hrank : Module.finrank (ZMod 2) (LinearMap.range (Grid.weightedMatrix S w).vecMulLinear) =
      Module.finrank (ZMod 2) (LinearMap.range W) := by
    rw [hT', LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ e.symm.range,
      e.finrank_map_eq]
  have hdim := finrank_ker_quotient_range_add _ hker
  rw [hrank, e.symm.finrank_eq] at hdim
  -- the finitely many bidegrees
  let all : Finset (ℤ × ℤ) := univ.image fun x => (G.maslov x, G.totalAlexander x)
  let t : Finset (ℤ × ℤ) := all ∪ all.image fun b => (b.1 - 1, b.2)
  let up : ℤ × ℤ → ℤ × ℤ := fun b => (b.1 + 1, b.2)
  have hmem : ∀ x, x ∈ X (G.maslov x, G.totalAlexander x) := fun x => ⟨rfl, rfl⟩
  have hcover : Set.univ = ⋃ b ∈ t, X b := (Set.eq_univ_of_forall fun x => Set.mem_iUnion₂.2
    ⟨(G.maslov x, G.totalAlexander x), mem_union_left _ (mem_image_of_mem _ (mem_univ x)),
      hmem x⟩).symm
  have hcover' : Set.univ = ⋃ b ∈ t, X (up b) := (Set.eq_univ_of_forall fun x =>
    Set.mem_iUnion₂.2 ⟨(G.maslov x - 1, G.totalAlexander x),
      mem_union_right _ (mem_image_of_mem _ (mem_image_of_mem _ (mem_univ x))),
      by simpa [up] using hmem x⟩).symm
  have hdisj : ∀ (f : ℤ × ℤ → ℤ × ℤ), Function.Injective f → ∀ a ∈ t, ∀ b ∈ t, a ≠ b →
      Disjoint (X (f a)) (X (f b)) := fun f hf a _ b _ hab => Set.disjoint_left.2 fun x ha hb =>
    hab (hf (Prod.ext (ha.1.symm.trans hb.1) (ha.2.symm.trans hb.2)))
  have hA := KnotFloer.finrank_map_supported_biUnion W t X (fun b => X (b.1 - 1, b.2))
    (fun b _ => hW b) (hdisj _ fun a b h => by simpa [Prod.ext_iff] using h)
  have hB := KnotFloer.finrank_map_supported_biUnion W t (fun b => X (up b)) X
    (fun b _ => (hW (up b)).trans_eq (by simp [up])) (hdisj id Function.injective_id)
  have hC := KnotFloer.finrank_map_supported_biUnion (LinearMap.id (R := ZMod 2)) t X X
    (fun b _ => (Submodule.map_id _).le) (hdisj id Function.injective_id)
  rw [Submodule.map_id, sum_congr rfl fun b _ => congrArg (fun P : Submodule (ZMod 2) _ =>
    Module.finrank (ZMod 2) P) (Submodule.map_id (Finsupp.supported (ZMod 2) (ZMod 2) (X b)))] at hC
  rw [← hcover, Finsupp.supported_univ] at hA hC
  rw [← hcover', Finsupp.supported_univ] at hB
  rw [Submodule.map_top] at hA hB
  rw [finrank_top] at hC
  have hsum : ∑ b ∈ t,
        Module.finrank (ZMod 2) (G.gridHomology (ZMod 2) S.sign univ b.1 fun _ => (b.2 : ℚ)) +
      ∑ b ∈ t, Module.finrank (ZMod 2) ((Finsupp.supported (ZMod 2) (ZMod 2) (X b)).map W) +
      ∑ b ∈ t, Module.finrank (ZMod 2) ((Finsupp.supported (ZMod 2) (ZMod 2) (X (up b))).map W) =
        ∑ b ∈ t, Module.finrank (ZMod 2) (Finsupp.supported (ZMod 2) (ZMod 2) (X b)) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [← hmapRank, ← hmapRank, ← hpieceRank]
    exact GridConcordance.finrank_gridHomology_add_rank_add_rank G (ZMod 2)
      (S.isSignFunction (ZMod 2)) univ b.1 _
  have hfin : ∀ b : ℤ × ℤ, Module.Finite (ZMod 2)
      (G.gridHomology (ZMod 2) (fun _ => 1) univ b.1 fun _ => (b.2 : ℚ)) :=
    fun b => G.finite_gridHomology (ZMod 2) _ univ _ _
  have hsub : ∀ b, b ∉ t → Subsingleton
      (G.gridHomology (ZMod 2) (fun _ => 1) univ b.1 fun _ => (b.2 : ℚ)) := fun b hb => by
    rw [G.gridHomology_eq_of_two_eq_zero (by decide) (fun _ => 1) S.sign]
    have := G.finite_gridHomology (ZMod 2) S.sign univ b.1 fun _ => (b.2 : ℚ)
    refine Module.finrank_zero_iff (R := ZMod 2).1 ?_
    have hle := GridConcordance.finrank_gridHomology_add_rank_add_rank G (ZMod 2)
      (S.isSignFunction (ZMod 2)) univ b.1 fun _ => (b.2 : ℚ)
    have hX0 : X b = ∅ := Set.eq_empty_of_forall_notMem fun x hx => hb (mem_union_left _
      (mem_image.2 ⟨x, mem_univ x, Prod.ext hx.1 hx.2⟩))
    rw [hpieceRank, hX0, Finsupp.supported_empty, finrank_bot] at hle
    omega
  rw [Module.finrank_directSum_of_subsingleton _ t hsub, sum_congr rfl fun b _ => by
    rw [G.gridHomology_eq_of_two_eq_zero (by decide) (fun _ => 1) S.sign]]
  change _ + 2 * _ = _ at hdim
  omega

end FarTopology.KH
