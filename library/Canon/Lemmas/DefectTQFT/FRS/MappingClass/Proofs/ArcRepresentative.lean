/-
Isomorphisms of world sheets made to carry arcs to arcs by an isotopy.
-/
import Canon.Lemmas.DefectTQFT.FRS.MappingClass.Follow
import Canon.Lemmas.DefectTQFT.FRS.MappingClass.Proofs.ArcIsotopy

/-!
# Isomorphisms of world sheets and arcs

The insertions of a world sheet keep only the directions of the arc germs of the source.  Every
isomorphism of world sheets is isotopic to one which carries given arcs with these directions to
given ones.

## Main results

* `DefectTQFT.FRS.WorldSheet.exists_isotopy_map_arcs`: an isotopy of a world sheet.
* `DefectTQFT.FRS.WorldSheet.Iso.exists_isIsotopic_map_arcs`: the isomorphism.
-/

open CategoryTheory MonoidalCategory MonObj Set Filter Function
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.WorldSheet

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X Y : WorldSheet k A}

/-- **From arcs to arcs.**  Arcs through the insertions with their directions are carried to other
such arcs by an isotopy of the world sheet which keeps the insertions and their directions. -/
theorem exists_isotopy_map_arcs {a b : Y.Bulk ⊕ Y.Bdry → ℝ → Y.carrier}
    (ha : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (a i)) (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (b i))
    (ha0 : ∀ i, a i 0 = Sum.elim Y.bulkPt Y.bdryPt i)
    (hb0 : ∀ i, b i 0 = Sum.elim Y.bulkPt Y.bdryPt i)
    (hav : ∀ i, ∃ c > (0 : ℝ),
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (a i) 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) =
        c • Sum.elim (fun i => tangentCoord (Y.bulkVec i)) (fun i => tangentCoord (Y.bdryVec i)) i)
    (hbv : ∀ i, ∃ c > (0 : ℝ),
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (b i) 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) =
        c • Sum.elim (fun i => tangentCoord (Y.bulkVec i)) (fun i => tangentCoord (Y.bdryVec i)) i)
    (hab : ∀ i s, a (.inr i) s ∈ (𝓡∂ 2).boundary Y.carrier)
    (hbb : ∀ i s, b (.inr i) s ∈ (𝓡∂ 2).boundary Y.carrier) :
    ∃ ψ : ℝ → Y.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Y.carrier,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun z : ℝ × Y.carrier => ψ z.1 z.2) ∧
      ψ 0 = Diffeomorph.refl (𝓡∂ 2) Y.carrier ∞ ∧
      (∀ t i, ψ t (Sum.elim Y.bulkPt Y.bdryPt i) = Sum.elim Y.bulkPt Y.bdryPt i) ∧
      (∀ t i, ∃ c > (0 : ℝ),
        tangentCoord (mfderiv (𝓡∂ 2) (𝓡∂ 2) (ψ t) (Y.bulkPt i) (Y.bulkVec i)) =
          c • tangentCoord (Y.bulkVec i)) ∧
      ∀ i, ∀ᶠ s in 𝓝 0, ψ 1 (a i s) = b i s := by
  classical
  set P : Y.Bulk ⊕ Y.Bdry → Y.carrier := Sum.elim Y.bulkPt Y.bdryPt with hP
  have hPi : Injective P := Y.bulkPt_injective.sumElim Y.bdryPt_injective fun i j h =>
    (𝓡∂ 2).disjoint_interior_boundary.le_bot ⟨Y.bulkPt_interior i, h ▸ Y.bdryPt_boundary j⟩
  obtain ⟨U, hU, hUd⟩ := (finite_range P).t2_separation
  have hPU : ∀ {i j}, j ≠ i → P j ∉ U (P i) := fun {i j} hij h =>
    disjoint_left.1 (hUd (mem_range_self j) (mem_range_self i) (hPi.ne hij)) (hU _).1 h
  -- one insertion
  have hone : ∀ i, ∃ χ : ℝ → Y.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Y.carrier,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun z : ℝ × Y.carrier => χ z.1 z.2) ∧
      χ 0 = Diffeomorph.refl (𝓡∂ 2) Y.carrier ∞ ∧
      (∀ x ∉ U (P i), ∀ᶠ y in 𝓝 x, ∀ t, χ t y = y) ∧ (∀ t, χ t (P i) = P i) ∧
      (∀ t j, i = .inl j → ∃ c > (0 : ℝ),
        tangentCoord (mfderiv (𝓡∂ 2) (𝓡∂ 2) (χ t) (Y.bulkPt j) (Y.bulkVec j)) =
          c • tangentCoord (Y.bulkVec j)) ∧
      ∀ᶠ s in 𝓝 0, χ 1 (a i s) = b i s := by
    rintro (i | i)
    · obtain ⟨χ, h1, h2, h3, h4, h5⟩ := Surface.exists_isotopy_map_arc (ha (.inl i)) (hb (.inl i))
        (Y.bulkPt_interior i) (ha0 _) (hb0 _) (Y.bulkVec_ne_zero i) (hav _) (hbv _)
        (hU (P (.inl i))).2 (hU (P (.inl i))).1
      refine ⟨χ, h1, h2, h3, fun t => (h4 t).1, ?_, h5⟩
      rintro t _ ⟨⟩
      exact (h4 t).2
    · obtain ⟨χ, h1, h2, h3, h4, h5⟩ := Surface.exists_isotopy_map_boundary_arc (ha (.inr i))
        (hb (.inr i)) (hab i) (hbb i) (ha0 _) (hb0 _) (Y.bdryVec_ne_zero i) (hav _) (hbv _)
        (hU (P (.inr i))).2 (hU (P (.inr i))).1
      exact ⟨χ, h1, h2, h3, h4, fun _ _ h => (Sum.inr_ne_inl h).elim, h5⟩
  have hid : ∀ {φ : Y.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Y.carrier} {j},
      (∀ᶠ y in 𝓝 (Y.bulkPt j), φ y = y) → ∃ c > (0 : ℝ),
        tangentCoord (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ (Y.bulkPt j) (Y.bulkVec j)) =
          c • tangentCoord (Y.bulkVec j) := fun {φ j} h => by
    have h1 : HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) φ (Y.bulkPt j) _ :=
      (hasMFDerivAt_id (Y.bulkPt j)).congr_of_eventuallyEq h
    rw [h1.mfderiv]
    exact ⟨1, one_pos, (one_smul ℝ _).symm⟩
  -- all insertions
  suffices h : ∀ s : Finset (Y.Bulk ⊕ Y.Bdry), ∃ ψ : ℝ → Y.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Y.carrier,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun z : ℝ × Y.carrier => ψ z.1 z.2) ∧
      ψ 0 = Diffeomorph.refl (𝓡∂ 2) Y.carrier ∞ ∧ (∀ t i, ψ t (P i) = P i) ∧
      (∀ t i, ∃ c > (0 : ℝ),
        tangentCoord (mfderiv (𝓡∂ 2) (𝓡∂ 2) (ψ t) (Y.bulkPt i) (Y.bulkVec i)) =
          c • tangentCoord (Y.bulkVec i)) ∧
      (∀ i ∉ s, ∀ᶠ y in 𝓝 (P i), ∀ t, ψ t y = y) ∧ ∀ i ∈ s, ∀ᶠ s in 𝓝 0, ψ 1 (a i s) = b i s by
    obtain ⟨ψ, h1, h2, h3, h4, -, h5⟩ := h Finset.univ
    exact ⟨ψ, h1, h2, h3, h4, fun i => h5 i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => Diffeomorph.refl (𝓡∂ 2) Y.carrier ∞, contMDiff_snd, rfl, fun _ _ => rfl,
      fun _ _ => hid (.of_forall fun _ => rfl), fun _ _ => .of_forall fun _ _ => rfl, by simp⟩
  | insert i s hi ih =>
    obtain ⟨ψ, h1, h2, h3, h4, h5, h6⟩ := ih
    obtain ⟨χ, g1, g2, g3, g4, g5, g6⟩ := hone i
    have hrest : ∀ j ≠ i, ∀ᶠ y in 𝓝 (P j), ∀ t, χ t y = y := fun j hj => g3 _ (hPU hj)
    have hat : Tendsto (a i) (𝓝 0) (𝓝 (P i)) := (ha i).continuous.tendsto' _ _ (ha0 i)
    refine ⟨fun t => (ψ t).trans (χ t), g1.comp (contMDiff_fst.prodMk h1), ?_, fun t j => ?_,
      fun t j => ?_, fun j hj => ?_, fun j hj => ?_⟩
    · show (ψ 0).trans (χ 0) = _
      rw [h2, g2]
      rfl
    · show χ t (ψ t (P j)) = P j
      rw [h3]
      by_cases hj : j = i
      · exact hj ▸ g4 t
      · exact (hrest j hj).self_of_nhds t
    · refine Manifold.exists_mfderiv_trans_eq_smul _ _ (h3 t (.inl j)) (h4 t j) ?_
      by_cases hj : i = .inl j
      · exact g5 t j hj
      · exact hid ((hrest (.inl j) (Ne.symm hj)).mono fun y hy => hy t)
    · obtain ⟨hji, hjs⟩ := not_or.1 (mt Finset.mem_insert.2 hj)
      filter_upwards [h5 j hjs, hrest j hji] with y e1 e2 t
      exact (congrArg (χ t) (e1 t)).trans (e2 t)
    · rcases Finset.mem_insert.1 hj with rfl | hjs
      · filter_upwards [hat.eventually (h5 j hi), g6] with s e1 e2
        exact (congrArg (χ 1) (e1 1)).trans e2
      · have hbt : Tendsto (b j) (𝓝 0) (𝓝 (P j)) := (hb j).continuous.tendsto' _ _ (hb0 j)
        filter_upwards [h6 j hjs, hbt.eventually (hrest j (ne_of_mem_of_not_mem hjs hi))]
          with s e1 e2
        exact (congrArg (χ 1) e1).trans (e2 1)

/-- **Isomorphisms that carry arcs to arcs.**  Let `α` and `β` be smooth arcs through the insertions
of `X` and `Y` with their directions, those of boundary insertions inside the boundary.  Every
isomorphism from `X` to `Y` is isotopic to one which carries the arcs of `X`, near the insertions,
to those of `Y`, with their parameters. -/
theorem Iso.exists_isIsotopic_map_arcs (f : Iso X Y) {α : X.Bulk ⊕ X.Bdry → ℝ → X.carrier}
    {β : Y.Bulk ⊕ Y.Bdry → ℝ → Y.carrier} (hα : ∀ b, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (α b))
    (hβ : ∀ b, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (β b))
    (hα0 : ∀ b, α b 0 = Sum.elim X.bulkPt X.bdryPt b)
    (hβ0 : ∀ b, β b 0 = Sum.elim Y.bulkPt Y.bdryPt b)
    (hαv : ∀ b, ∃ c > (0 : ℝ),
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (α b) 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) =
        c • Sum.elim (fun b => tangentCoord (X.bulkVec b)) (fun b => tangentCoord (X.bdryVec b)) b)
    (hβv : ∀ b, ∃ c > (0 : ℝ),
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (β b) 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) =
        c • Sum.elim (fun b => tangentCoord (Y.bulkVec b)) (fun b => tangentCoord (Y.bdryVec b)) b)
    (hαb : ∀ b s, α (.inr b) s ∈ (𝓡∂ 2).boundary X.carrier)
    (hβb : ∀ b s, β (.inr b) s ∈ (𝓡∂ 2).boundary Y.carrier) :
    ∃ g : Iso X Y, f.IsIsotopic g ∧
      ∀ b, ∀ᶠ s in 𝓝 0, g.toDiffeomorph (α b s) = β (Sum.map g.bulkEquiv g.bdryEquiv b) s := by
  let e : X.Bulk ⊕ X.Bdry ≃ Y.Bulk ⊕ Y.Bdry := Equiv.sumCongr f.bulkEquiv f.bdryEquiv
  have hpt : ∀ b, f.toDiffeomorph (Sum.elim X.bulkPt X.bdryPt b) =
      Sum.elim Y.bulkPt Y.bdryPt (e b) := by
    rintro (b | b)
    exacts [f.map_bulkPt b, f.map_bdryPt b]
  have hvec : ∀ {a : ℝ → X.carrier} {p : X.carrier} {u v : EuclideanSpace ℝ (Fin 2)},
      ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ a → a 0 = p → (∃ c > (0 : ℝ),
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) a 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) = c • u) →
      (∃ c > (0 : ℝ),
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) f.toDiffeomorph p u : EuclideanSpace ℝ (Fin 2)) = c • v) →
      ∃ c > (0 : ℝ), (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s => f.toDiffeomorph (a s)) 0 (1 : ℝ) :
        EuclideanSpace ℝ (Fin 2)) = c • v := by
    rintro a _ u v ha rfl ⟨c, hc, h⟩ ⟨d, hd, h'⟩
    refine ⟨c * d, mul_pos hc hd, (mfderiv_comp_apply (0 : ℝ) (f.toDiffeomorph.mdifferentiable
      (by simp) (a 0)) (ha.mdifferentiable (by simp) 0) (1 : ℝ)).trans ?_⟩
    rw [mul_smul, ← h']
    exact (congrArg (mfderiv (𝓡∂ 2) (𝓡∂ 2) f.toDiffeomorph (a 0)) h).trans (map_smul _ c u)
  obtain ⟨ψ, hψ, hψ0, hψp, hψv, hψα⟩ := exists_isotopy_map_arcs
    (a := fun i s => f.toDiffeomorph (α (e.symm i) s)) (b := β)
    (fun i => f.toDiffeomorph.contMDiff.comp (hα _)) hβ
    (fun i => by rw [hα0, hpt, e.apply_symm_apply]) hβ0
    (fun i => by
      obtain ⟨b, rfl⟩ := e.surjective i
      rw [e.symm_apply_apply]
      rcases b with b | b
      exacts [hvec (hα _) (hα0 _) (hαv _) (f.map_bulkVec b),
        hvec (hα _) (hα0 _) (hαv _) (f.map_bdryVec b)]) hβv
    (fun i s => (IsLocalDiffeomorph.preimage_boundary (by simp)
      f.toDiffeomorph.isLocalDiffeomorph).ge (hαb _ s)) hβb
  obtain ⟨F, hF0, hF, hFb, hFd⟩ := exists_follow f hψ hψ0 (fun t b => hψp t (.inl b)) hψv
    fun t b => hψp t (.inr b)
  refine ⟨F 1, ⟨F, hF0, rfl, ?_⟩, fun b => ?_⟩
  · refine (hψ.comp (contMDiff_fst.prodMk (f.toDiffeomorph.contMDiff.comp contMDiff_snd))).congr
      fun p => ?_
    rw [hF]
    rfl
  · filter_upwards [hψα (e b)] with s hs
    rw [e.symm_apply_apply] at hs
    rw [hF, hFb, hFd]
    exact hs

end DefectTQFT.FRS.WorldSheet

end
