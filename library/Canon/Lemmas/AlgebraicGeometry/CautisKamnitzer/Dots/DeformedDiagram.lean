/-
The varieties of chains with a deformed shift, as diagrams of graded rings.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.DeformedChart

/-!
# Deformed diagrams

For `n < N` and a direction `c` the intersections of charts, with the dual numbers over their
rings, form a diagram of graded rings: restriction and action classify the deformed chains.  The
parameter `ε` has weight `-d`, as `t ^ (-d)` is the factor by which the torus moves `z`.  Setting
`ε` to zero gives a morphism from `Y_n` whose pullback of functions is surjective with kernel the
multiples of `ε`.

## Main definitions

* `CautisKamnitzer.deformedRes`, `CautisKamnitzer.deformedCoaction`
* `CautisKamnitzer.chartDeformation`: the deformed diagram.
* `CautisKamnitzer.chartDeformationIncl`: the closed morphism from the undeformed one.

## Main results

* `CautisKamnitzer.fst_deformedRes`, `CautisKamnitzer.eps_mem_piece`
-/

noncomputable section

open DualNumber TrivSqZeroExt LaurentPolynomial LaurentCoaction AlgebraicGeometry GradedRingDiagram
  Submodule

namespace CautisKamnitzer

open Chain

variable {N n : ℕ} (hn : n < N) (c : Fin n → ℂ)

/-- A smaller intersection has exactly one map from a larger which keeps `ε` and carries one
deformed chain to the other. -/
theorem existsUnique_deformedRes {U V : ChartSet n} (h : U ≤ V) :
    ∃! φ : (chartOverlap hn.le U)[ε] →ₐ[ℂ] (chartOverlap hn.le V)[ε],
      φ ε = ε ∧ ∀ k ≤ n, coordMap φ.toRingHom (chartDeformedChain hn c U k) =
        chartDeformedChain hn c V k :=
  (isUniversalDeformed_chartDeformedChain hn c U).2.2 _ _ eps_mul_eps _
    (isUniversalDeformed_chartDeformedChain hn c V).1 fun s hs =>
      (isUniversalDeformed_chartDeformedChain hn c V).2.1 s (Finset.image_subset_image h hs)

/-- The restriction of deformed functions. -/
def deformedRes {U V : ChartSet n} (h : U ≤ V) :
    (chartOverlap hn.le U)[ε] →ₐ[ℂ] (chartOverlap hn.le V)[ε] :=
  Exists.choose (existsUnique_deformedRes hn c h)

/-- It keeps `ε`. -/
theorem deformedRes_eps {U V : ChartSet n} (h : U ≤ V) : deformedRes hn c h ε = ε :=
  (Exists.choose_spec (existsUnique_deformedRes hn c h)).1.1

/-- It carries one deformed chain to the other. -/
theorem coordMap_deformedRes {U V : ChartSet n} (h : U ≤ V) {k : ℕ} (hk : k ≤ n) :
    coordMap (deformedRes hn c h).toRingHom (chartDeformedChain hn c U k) =
      chartDeformedChain hn c V k :=
  (Exists.choose_spec (existsUnique_deformedRes hn c h)).1.2 k hk

/-- The parameter and the deformed chain determine the maps out of a deformed ring. -/
theorem isDetectedBy_chartDeformedChain (U : ChartSet n) :
    IsDetectedBy ε (chartDeformedChain hn c U) n :=
  (isUniversalDeformed_chartDeformedChain hn c U).isDetectedBy

/-- **Without `ε` it is the restriction.** -/
theorem fst_deformedRes {U V : ChartSet n} (h : U ≤ V) (x : (chartOverlap hn.le U)[ε]) :
    (deformedRes hn c h x).fst = chartRes hn.le h x.fst := by
  refine DFunLike.congr_fun (isDetectedBy_chartDeformedChain hn c U _
    ((fstHom ℂ _ (chartOverlap hn.le V)).comp (deformedRes hn c h))
    ((chartRes hn.le h).comp (fstHom ℂ _ (chartOverlap hn.le U))) ?_ fun k hk => ?_) x
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, deformedRes_eps]
    show fst (ε : (chartOverlap hn.le V)[ε]) = chartRes hn.le h (fst ε)
    rw [fst_eps, fst_eps, map_zero]
  · rw [← coordMap_algHom_comp, ← coordMap_algHom_comp, coordMap_deformedRes hn c h hk,
      coordMap_fst_chartDeformedChain hn c V hk, coordMap_fst_chartDeformedChain hn c U hk,
      ← member_map, map_chartRes]

variable (d : ℤ) (w : Fin 2 → ℤ)

/-- The action of the torus on deformed functions: it scales the deformed chain by `T` and gives
`ε` the weight `-d`. -/
def deformedCoaction (U : ChartSet n) :
    (chartOverlap hn.le U)[ε] →ₐ[ℂ] ((chartOverlap hn.le U)[ε])[T;T⁻¹] :=
  ((isUniversalDeformed_chartDeformedChain hn c U).exists_isWeightCoaction
    (isWeight_neg_torusWeight d w)).choose

/-- What it is. -/
theorem isWeightCoaction_deformedCoaction (U : ChartSet n) :
    IsWeightCoaction (fun p => -torusWeight d w p) (-d) ε (chartDeformedChain hn c U) n
      (deformedCoaction hn c d w U) :=
  ((isUniversalDeformed_chartDeformedChain hn c U).exists_isWeightCoaction
    (isWeight_neg_torusWeight d w)).choose_spec

/-- **The varieties `Y_n` with the deformed shift**: the dual numbers over the rings of the charts,
`ε` of weight `-d`. -/
def chartDeformation : GradedRingDiagram (ChartSet n) where
  ring U := (chartOverlap hn.le U)[ε]
  res h := deformedRes hn c h
  res_self U f := DFunLike.congr_fun
    (isDetectedBy_chartDeformedChain hn c U _ (deformedRes hn c le_rfl) (AlgHom.id ℂ _)
      (deformedRes_eps hn c le_rfl) fun _ hk =>
        (coordMap_deformedRes hn c le_rfl hk).trans (coordMap_id _).symm) f
  res_trans {U V W} h h' f := DFunLike.congr_fun
    (isDetectedBy_chartDeformedChain hn c U _ ((deformedRes hn c h').comp (deformedRes hn c h))
      (deformedRes hn c (h.trans h'))
      (by rw [AlgHom.comp_apply, deformedRes_eps, deformedRes_eps, deformedRes_eps])
      fun k hk => by
        rw [← coordMap_algHom_comp, coordMap_deformedRes hn c h hk,
          coordMap_deformedRes hn c h' hk, coordMap_deformedRes hn c (h.trans h') hk]) f
  coaction := deformedCoaction hn c d w
  isCoaction U :=
    (isWeightCoaction_deformedCoaction hn c d w U).isCoaction
      (isDetectedBy_chartDeformedChain hn c U)
  res_equivariant {U V} h :=
    (isWeightCoaction_deformedCoaction hn c d w U).natural
      (isDetectedBy_chartDeformedChain hn c U) (isWeightCoaction_deformedCoaction hn c d w V)
      (deformedRes_eps hn c h) fun _ hk => coordMap_deformedRes hn c h hk

/-- The weight of `ε`. -/
theorem eps_mem_piece (U : ChartSet n) :
    (ε : (chartOverlap hn.le U)[ε]) ∈ (chartDeformation hn c d w).piece U (-d) :=
  (isWeightCoaction_deformedCoaction hn c d w U).1

/-- **Setting `ε` to zero** is a morphism from `Y_n` to its deformation. -/
def chartDeformationIncl :
    GradedRingDiagram.Map (chartDiagram hn.le d w) (chartDeformation hn c d w) where
  base U := U
  base_monotone := monotone_id
  app U := fstHom ℂ (chartOverlap hn.le U) (chartOverlap hn.le U)
  natural h f := (fst_deformedRes hn c h f).symm
  equivariant U :=
    (isWeightCoaction_deformedCoaction hn c d w U).natural
      (isDetectedBy_chartDeformedChain hn c U)
      (isWeightCoaction_member (he := isWeight_neg_torusWeight d w)
        (chartCoaction_spec hn.le d w U).1)
      (φ := fstHom ℂ (chartOverlap hn.le U) (chartOverlap hn.le U)) fst_eps
      fun _ hk => coordMap_fst_chartDeformedChain hn c U hk

/-- Pulling deformed functions back to `Y_n` is surjective. -/
theorem surjective_app_chartDeformationIncl (U : ChartSet n) :
    Function.Surjective ((chartDeformationIncl hn c d w).app U) :=
  show Function.Surjective (fstHom ℂ (chartOverlap hn.le U) (chartOverlap hn.le U)) from
    fun r => ⟨(inl r : (chartOverlap hn.le U)[ε]), rfl⟩

/-- It kills precisely the multiples of `ε`. -/
theorem fstHom_eq_zero_iff (U : ChartSet n) (f : (chartOverlap hn.le U)[ε]) :
    fstHom ℂ (chartOverlap hn.le U) (chartOverlap hn.le U) f = 0 ↔ ∃ g, g * ε = f := by
  refine ⟨fun h => ⟨inl f.snd, ?_⟩, ?_⟩
  · have h' : f.fst = 0 := h
    ext <;> simp [h']
  · rintro ⟨g, rfl⟩
    show fst (g * ε) = 0
    simp

end CautisKamnitzer

end
