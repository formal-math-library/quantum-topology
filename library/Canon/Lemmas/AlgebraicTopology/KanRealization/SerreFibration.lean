/-
The realisation of a fibration that is trivial over the simplices is a Serre fibration.
-/
import Canon.Lemmas.AlgebraicTopology.KanRealization.CellTransport
import Canon.Lemmas.AlgebraicTopology.KanRealization.Extend
import Canon.Lemmas.AlgebraicTopology.KanRealization.Maps
import Canon.Lemmas.AlgebraicTopology.KanRealization.Product
import Canon.Topology.Category.DeltaGenerated.Quillen.Cube

/-!
# Realisations of locally trivial maps of simplicial sets

A map `p : E ⟶ B` whose pullback to every simplex of `B` is a product realises to a Serre
fibration.  The realisation of the pullback to a simplex is homeomorphic to the closed set of
compatible pairs, so that the realised map has a continuous fibre coordinate over each closed
simplex; these give transports over finite unions of cells, and compact sets meet finitely many.

## Main results

* `SSet.simplexMap_injective_of_pos`: simplices that agree at an interior point are equal.
* `SSet.exists_simplex_chart`: the chart over a simplex.
* `SSet.isSerreFibration_toTop_map_of_trivial`: the Serre fibration.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory Set

namespace SSet

/-- Two simplices of the same dimension with the same image at an interior point are equal. -/
theorem simplexMap_injective_of_pos {X : SSet.{u}} {n : ℕ} {a b : X _⦋n⦌}
    {s : _root_.stdSimplex ℝ (Fin (n + 1))} (hs : ∀ j, 0 < s j)
    (h : simplexMap a s = simplexMap b s) : a = b := by
  classical
  obtain ⟨l, f, hf, x, rfl⟩ := X.exists_nonDegenerate a
  obtain ⟨m, g, hg, y, rfl⟩ := X.exists_nonDegenerate b
  rw [simplexMap_map, simplexMap_map] at h
  have hh := eq_of_simplexMap_eq x y _ _ (stdSimplex_map_pos_of_epi f hs)
    (stdSimplex_map_pos_of_epi g hs) h
  obtain rfl : l = m := congrArg Sigma.fst hh
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and, Prod.mk.injEq] at hh
  obtain ⟨rfl, hfg⟩ := hh
  suffices f = g by rw [this]
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  -- the least index where two such maps differ would have a different weight
  by_contra hne
  obtain ⟨i, hi, hmin⟩ := (Finset.univ.filter fun i => f i ≠ g i).exists_min_image id
    ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩⟩
  replace hi := (Finset.mem_filter.1 hi).2
  have hlt : ∀ i' < i, f i' = g i' := fun i' hi' => by_contra fun h' =>
    absurd (hmin i' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)) (not_le.2 hi')
  have key : ∀ φ ψ : ⦋n⦌ ⟶ ⦋l⦌, (∀ i' < i, φ i' = ψ i') → φ i < ψ i →
      _root_.stdSimplex.map φ s ≠ _root_.stdSimplex.map ψ s := by
    intro φ ψ hφψ hlt' heq
    have h1 := congrArg (fun z : _root_.stdSimplex ℝ (Fin (l + 1)) => z (φ i)) heq
    simp only [_root_.stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply] at h1
    refine absurd h1 (ne_of_gt (Finset.sum_lt_sum_of_subset (i := i) ?_ ?_ ?_ (hs i) ?_))
    · intro i' hi'
      have hi'' := (Finset.mem_filter.1 hi').2
      have hlt'' : i' < i := by
        by_contra hle
        exact absurd (ψ.toOrderHom.monotone (not_lt.1 hle)) (not_le.2 (hi''.symm ▸ hlt'))
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hφψ i' hlt'').trans hi''⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
    · exact fun hmem => hlt'.ne' (Finset.mem_filter.1 hmem).2
    · exact fun j _ _ => (hs j).le
  rcases lt_or_gt_of_ne hi with h' | h'
  · exact key f g hlt h' hfg
  · exact key g f (fun i' hi' => (hlt i' hi').symm) h' hfg.symm

variable {E B : SSet.{u}}

/-- The two coordinates of a point of the realisation of a product with a simplex. -/
private theorem prodHomeomorph_trans_symm (X : SSet.{u}) (n : ℕ)
    (z : SSet.toTop.obj X × _root_.stdSimplex ℝ (Fin (n + 1))) :
    SSet.toTop.map (fst X Δ[n]) (((prodHomeomorph X n).trans
        ((Homeomorph.refl _).prodCongr (SimplexCategory.toTopHomeo.{u} ⦋n⦌))).symm z) = z.1 ∧
      SimplexCategory.toTopHomeo.{u} ⦋n⦌ (SSet.toTop.map (snd X Δ[n])
        (((prodHomeomorph X n).trans
          ((Homeomorph.refl _).prodCongr (SimplexCategory.toTopHomeo.{u} ⦋n⦌))).symm z)) = z.2 := by
  obtain ⟨w, rfl⟩ := ((prodHomeomorph X n).trans
    ((Homeomorph.refl _).prodCongr (SimplexCategory.toTopHomeo.{u} ⦋n⦌))).surjective z
  rw [Homeomorph.symm_apply_apply]
  simp [prodHomeomorph_apply]

/-- The chart over a simplex to which the map pulls back to a product: a closed embedding of the
product of the realised fibre and the simplex onto the compatible pairs. -/
theorem exists_simplex_chart (p : E ⟶ B) {n : ℕ} (σ : B _⦋n⦌) {F : SSet.{u}}
    {θ : F ⊗ Δ[n] ⟶ E} (h : IsPullback θ (snd F Δ[n]) p (yonedaEquiv.symm σ)) :
    ∃ a : C(SSet.toTop.obj F × _root_.stdSimplex ℝ (Fin (n + 1)), SSet.toTop.obj E),
      Topology.IsClosedEmbedding (fun z => (a z, z.2)) ∧
      range (fun z => (a z, z.2)) = {z | SSet.toTop.map p z.1 = simplexMap σ z.2} ∧
      ∀ {k : ℕ} (z : (F ⊗ Δ[n] : SSet.{u}) _⦋k⦌) (t : _root_.stdSimplex ℝ (Fin (k + 1))),
        a (simplexMap z.1 t, _root_.stdSimplex.map (stdSimplex.objEquiv z.2) t) =
          simplexMap (θ.app _ z) t := by
  classical
  set ι : F ⊗ Δ[n] ⟶ E ⊗ Δ[n] := lift θ (snd F Δ[n]) with hι
  have hmono : Mono ι := ⟨fun u v huv => h.hom_ext
    (by simpa [hι] using huv =≫ fst E Δ[n]) (by simpa [hι] using huv =≫ snd E Δ[n])⟩
  set K := SimplexCategory.toTopHomeo.{u} ⦋n⦌ with hK
  set Φ := (prodHomeomorph F n).trans ((Homeomorph.refl _).prodCongr K) with hΦ
  set Ψ := (prodHomeomorph E n).trans ((Homeomorph.refl _).prodCongr K) with hΨ
  set a : C(SSet.toTop.obj F × _root_.stdSimplex ℝ (Fin (n + 1)), SSet.toTop.obj E) :=
    (SSet.toTop.map θ).hom.comp ⟨Φ.symm, Φ.symm.continuous⟩ with ha
  have hΦ2 : ∀ z, K (SSet.toTop.map (snd F Δ[n]) (Φ.symm z)) = z.2 := fun z =>
    (prodHomeomorph_trans_symm F n z).2
  have hcomp : (fun z => (a z, z.2)) = Ψ ∘ SSet.toTop.map ι ∘ Φ.symm := by
    funext z
    have h1 : SSet.toTop.map (fst E Δ[n]) (SSet.toTop.map ι (Φ.symm z)) = a z := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, hι, lift_fst]
      rfl
    have h2 : K (SSet.toTop.map (snd E Δ[n]) (SSet.toTop.map ι (Φ.symm z))) = z.2 := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, hι, lift_snd, hΦ2]
    simp [hΨ, prodHomeomorph_apply, h1, h2]
  have hσ : ∀ w, SSet.toTop.map (yonedaEquiv.symm σ) w = simplexMap σ (K w) := fun w => by
    rw [simplexMap_apply, hK, Homeomorph.symm_apply_apply]
  refine ⟨a, ?_, Set.ext fun z => ⟨?_, fun hz => ?_⟩, fun {k} z t => ?_⟩
  · rw [hcomp]
    exact Ψ.isClosedEmbedding.comp ((isClosedEmbedding_toTop_map ι).comp Φ.symm.isClosedEmbedding)
  · rintro ⟨w, rfl⟩
    show SSet.toTop.map p (a w) = simplexMap σ w.2
    rw [← hΦ2 w, ← hσ, ← ConcreteCategory.comp_apply (SSet.toTop.map (snd F Δ[n])),
      ← Functor.map_comp, ← h.w, Functor.map_comp]
    rfl
  · obtain ⟨k, y, s, hs, hys⟩ :
        ∃ k, ∃ (y : (E ⊗ Δ[n] : SSet.{u}) _⦋k⦌) (s : _root_.stdSimplex ℝ (Fin (k + 1))),
          (∀ j, 0 < s j) ∧ simplexMap y s = Ψ.symm z := by
      obtain ⟨y, s, hs, hys⟩ := exists_cell (Ψ.symm z)
      exact ⟨_, y.1, s, hs, hys⟩
    have hz1 : z.1 = simplexMap ((fst E Δ[n]).app (op ⦋k⦌) y) s := by
      rw [← toTop_map_simplexMap, hys]
      exact (prodHomeomorph_trans_symm E n z).1.symm
    have hz2 : z.2 = K (simplexMap ((snd E Δ[n]).app (op ⦋k⦌) y) s) := by
      rw [← toTop_map_simplexMap, hys]
      exact (prodHomeomorph_trans_symm E n z).2.symm
    have hyσ : p.app _ ((fst E Δ[n]).app (op ⦋k⦌) y) =
        (yonedaEquiv.symm σ).app _ ((snd E Δ[n]).app (op ⦋k⦌) y) := by
      refine simplexMap_injective_of_pos hs ?_
      rw [← toTop_map_simplexMap p, ← toTop_map_simplexMap (yonedaEquiv.symm σ), hσ, ← hz1, ← hz2]
      exact hz
    let l := h.lift (yonedaEquiv.symm ((fst E Δ[n]).app (op ⦋k⦌) y))
      (yonedaEquiv.symm ((snd E Δ[n]).app (op ⦋k⦌) y)) (by
        apply yonedaEquiv.injective
        simpa [yonedaEquiv_comp] using hyσ)
    have hl1 : θ.app _ (yonedaEquiv l) = (fst E Δ[n]).app (op ⦋k⦌) y := by
      rw [← yonedaEquiv_comp, h.lift_fst, Equiv.apply_symm_apply]
    have hl2 : (snd F Δ[n]).app _ (yonedaEquiv l) = (snd E Δ[n]).app (op ⦋k⦌) y := by
      rw [← yonedaEquiv_comp, h.lift_snd, Equiv.apply_symm_apply]
    refine ⟨Φ (simplexMap (yonedaEquiv l) s), Prod.ext ?_ ?_⟩
    · show SSet.toTop.map θ (Φ.symm (Φ _)) = z.1
      rw [Homeomorph.symm_apply_apply, toTop_map_simplexMap, hl1, hz1]
    · show (Φ (simplexMap (yonedaEquiv l) s)).2 = z.2
      rw [← hΦ2, Homeomorph.symm_apply_apply, toTop_map_simplexMap, hl2, hz2]
  · have hz : Φ (simplexMap z t) =
        (simplexMap z.1 t, _root_.stdSimplex.map (stdSimplex.objEquiv z.2) t) := by
      have h2 := congrArg Prod.snd (prodHomeomorph_apply F n (simplexMap z t))
      refine Prod.ext ?_ ?_
      · change (prodHomeomorph F n (simplexMap z t)).1 = _
        rw [prodHomeomorph_apply, toTop_map_simplexMap]
        rfl
      · refine (congrArg K h2).trans ?_
        refine (congrArg K (toTop_map_simplexMap _ z t)).trans ?_
        exact toTopHomeo_simplexMap _ t
    show SSet.toTop.map θ (Φ.symm _) = _
    rw [← hz, Homeomorph.symm_apply_apply, toTop_map_simplexMap]

/-- A map of simplicial sets whose pullback to every simplex is a product realises to a Serre
fibration. -/
theorem isSerreFibration_toTop_map_of_trivial (p : E ⟶ B)
    (h : ∀ (n : ℕ) (σ : B _⦋n⦌), ∃ (F : SSet.{u}) (θ : F ⊗ Δ[n] ⟶ E),
      IsPullback θ (snd F Δ[n]) p (yonedaEquiv.symm σ)) :
    DeltaGeneratedQuillen.IsSerreFibration (SSet.toTop.map p).hom := by
  classical
  have : T2Space (SSet.toTop.obj B) := t2Space_toTop
  refine Topology.isSerreFibration_of_hasCompactTransport _ fun L hL x hx => ?_
  obtain ⟨A, hA, hcov⟩ := exists_finite_cells hL
  have hsub : L ⊆ ⋃ c ∈ hA.toFinset, range (simplexMap c.2.1) := fun y hy => by
    obtain ⟨c, hc, t, -, hct⟩ := hcov y hy
    exact mem_iUnion₂.2 ⟨c, hA.mem_toFinset.2 hc, t, hct⟩
  refine Exists.imp
    (fun V hV => ⟨hV.1, hV.2.1, hV.2.2.mono (inter_subset_inter_right _ hsub)⟩)
    (exists_hasCompactTransport_cells (SSet.toTop.map p).hom (fun n σ => ?_) _ x (hsub hx))
  obtain ⟨F, θ, hθ⟩ := h n σ.1
  obtain ⟨a, ha, hrange, -⟩ := exists_simplex_chart p σ.1 hθ
  have hap : ∀ w, SSet.toTop.map p (a w) = simplexMap σ.1 w.2 := fun w => by
    have h1 : (a w, w.2) ∈ range (fun z => (a z, z.2)) := mem_range_self w
    rwa [hrange] at h1
  have hex : ∀ t e, SSet.toTop.map p e = simplexMap σ.1 t → ∃ f, a (f, t) = e := by
    intro t e he
    obtain ⟨⟨f, t'⟩, hw⟩ : (e, t) ∈ range (fun z => (a z, z.2)) := by rw [hrange]; exact he
    simp only [Prod.mk.injEq] at hw
    obtain ⟨hw, rfl⟩ := hw
    exact ⟨f, hw⟩
  let κ : _root_.stdSimplex ℝ (Fin (n + 1)) → _root_.stdSimplex ℝ (Fin (n + 1)) →
      SSet.toTop.obj E → SSet.toTop.obj E := fun t' t e =>
    if he : SSet.toTop.map p e = simplexMap σ.1 t then a ((hex t e he).choose, t') else e
  have hκ : ∀ t' t f, κ t' t (a (f, t)) = a (f, t') := by
    intro t' t f
    have he := hap (f, t)
    have hf : (hex t _ he).choose = f := congrArg Prod.fst (ha.injective
      (a₁ := ((hex t _ he).choose, t)) (a₂ := (f, t)) (Prod.ext (hex t _ he).choose_spec rfl))
    simp only [κ, dif_pos he, hf]
  refine ⟨κ, fun t' t e he => ?_, fun t e he => ?_, fun t'' t' t e he => ?_, ?_⟩
  · obtain ⟨f, rfl⟩ := hex t e he
    rw [hκ]; exact hap _
  · obtain ⟨f, rfl⟩ := hex t e he
    exact hκ t t f
  · obtain ⟨f, rfl⟩ := hex t e he
    rw [hκ, hκ, hκ]
  · intro Z _ _ _ t' t e he
    choose f hf using fun z => hex (t z) (e z) (he z)
    have hfc : Continuous fun z => (f z, t z) := by
      refine ha.isEmbedding.continuous_iff.2 ?_
      refine (e.continuous.prodMk t.continuous).congr fun z => ?_
      simp [hf z]
    refine (a.continuous.comp ((continuous_fst.comp hfc).prodMk t'.continuous)).congr fun z => ?_
    simp only [Function.comp_apply, ← hf z, hκ]

end SSet
