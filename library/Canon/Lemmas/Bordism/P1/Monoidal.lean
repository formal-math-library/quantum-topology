/-
Disjoint unions and relabelled ends of bordisms with p₁-structure.
-/
import Canon.Bordism.P1.DisjointUnion
import Canon.Bordism.P1.Relabel
import Canon.Lemmas.Bordism.P1.GluingCongr

/-!
# Disjoint unions and relabelled ends of bordisms with `p₁`-structure

Disjoint union and relabelling of the ends respect equivalence and gluing of bordisms with
`p₁`-structure.

## Main results

* `Manifold.P1Lift.Homotopic.sum`, `Manifold.P1Lift.comap_sum`: disjoint unions of
  homotopic structures and of pull-backs.
* `BordismB.P1Cobordism.Equiv.sum`, `BordismB.P1Cobordism.IsGluing.sum`: disjoint unions of
  equivalent bordisms and of gluings.
* `BordismB.P1Cobordism.IsGluing.relabelIn`, `BordismB.P1Cobordism.IsGluing.relabelOut`,
  `BordismB.P1Cobordism.IsGluing.relabelOut_left_iff`: relabelled ends of gluings.
-/

open Set Function Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.P1Lift

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I 1 M']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H'}
  {N N' : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  [TopologicalSpace N'] [ChartedSpace H' N'] [IsManifold J 1 N']
  {o : Orientation I M} {o' : Orientation I M'} {q : Orientation J N} {q' : Orientation J N'}
  {k : ℕ}

/-- The disjoint union of two continuous families of `p₁`-structures is continuous. -/
theorem continuous_sum {T : Type*} [TopologicalSpace T] {α : T → P1Lift o k}
    {β : T → P1Lift o' k}
    (hα : Continuous fun q : T × (Fin k → ℝ) × TangentBundle I M =>
      (α q.1).toFun q.2.2.proj (q.2.1, q.2.2.2))
    (hβ : Continuous fun q : T × (Fin k → ℝ) × TangentBundle I M' =>
      (β q.1).toFun q.2.2.proj (q.2.1, q.2.2.2)) :
    Continuous fun q : T × (Fin k → ℝ) × TangentBundle I (M ⊕ M') =>
      ((α q.1).sum (β q.1)).toFun q.2.2.proj (q.2.1, q.2.2.2) := by
  refine continuous_iff_continuousAt.2 ?_
  rintro ⟨t, a, x | y, w⟩
  · have hG := hα.comp ((continuous_fst (Y := (Fin k → ℝ) × TangentBundle I (M ⊕ M'))).prodMk
      ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_tangentMap_sumElim_id_const x).comp (continuous_snd.comp continuous_snd))))
    refine hG.continuousAt.congr ?_
    filter_upwards [(isOpen_range_inl.preimage ((FiberBundle.continuous_proj _ _).comp
      (continuous_snd.comp continuous_snd))).mem_nhds ⟨x, rfl⟩] with q hq
    obtain ⟨s, b, p, v⟩ := q
    obtain ⟨z, rfl⟩ := hq
    simp only [Function.comp_apply]
    rw [tangentMap_sumElim_id_const_inl]
    rfl
  · have hG := hβ.comp ((continuous_fst (Y := (Fin k → ℝ) × TangentBundle I (M ⊕ M'))).prodMk
      ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_tangentMap_sumElim_const_id y).comp (continuous_snd.comp continuous_snd))))
    refine hG.continuousAt.congr ?_
    filter_upwards [(isOpen_range_inr.preimage ((FiberBundle.continuous_proj _ _).comp
      (continuous_snd.comp continuous_snd))).mem_nhds ⟨y, rfl⟩] with q hq
    obtain ⟨s, b, p, v⟩ := q
    obtain ⟨z, rfl⟩ := hq
    simp only [Function.comp_apply]
    rw [tangentMap_sumElim_const_id_inr]
    rfl

/-- Disjoint unions of homotopic `p₁`-structures are homotopic. -/
theorem Homotopic.sum {α α' : P1Lift o k} {β β' : P1Lift o' k} (h : α.Homotopic α')
    (h' : β.Homotopic β') : (α.sum β).Homotopic (α'.sum β') := by
  obtain ⟨F, rfl, rfl, hF, hb⟩ := h
  obtain ⟨G, rfl, rfl, hG, hb'⟩ := h'
  refine ⟨fun t => (F t).sum (G t), rfl, rfl, continuous_sum hF hG, fun t x hx => ?_⟩
  rw [ModelWithCorners.boundary_disjointUnion] at hx
  rcases hx with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · exact hb t x hx
  · exact hb' t x hx

/-- The pull-back of a disjoint union of `p₁`-structures along a disjoint union of maps. -/
theorem comap_sum (γ : P1Lift q k) (δ : P1Lift q' k) {f : M → N} {g : M' → N'}
    (hf : o.Preserves q f) (hg : o'.Preserves q' g)
    (hfg : (o.sum o').Preserves (q.sum q') (Sum.map f g))
    (hfc : ContMDiff I J 1 f) (hgc : ContMDiff I J 1 g) (hfgc : ContMDiff I J 1 (Sum.map f g)) :
    (γ.sum δ).comap hfg hfgc γ.add_finrank =
      (γ.comap hf hfc γ.add_finrank).sum (δ.comap hg hgc γ.add_finrank) := by
  refine ext_toFun (funext fun x => LinearMap.ext fun u => ?_)
  rcases x with x | x
  · have h := (mfderiv_comp_inl (I := I) (I₂ := J) (Sum.map f g) x).symm.trans
      (mfderiv_inl_comp (I := J) (M' := N') f x)
    exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) =>
      γ.toFun (f x) (u.1, L u.2)) h
  · have h := (mfderiv_comp_inr (I := I) (I₂ := J) (Sum.map f g) x).symm.trans
      (mfderiv_inr_comp (I := J) (M := N) g x)
    exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) =>
      δ.toFun (g x) (u.1, L u.2)) h

end Manifold.P1Lift

namespace BordismB.P1Cobordism

variable {M N P M' N' P' : P1Surface}

/-- A diffeomorphism that preserves orientation, commutes with the collars and pulls the
`p₁`-structure back exactly is an equivalence. -/
theorem Equiv.of_forall {W W' : P1Cobordism M N}
    (ψ : W.bordism.carrier ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ W'.bordism.carrier)
    (hψ : W.bordism.orientation.Preserves W'.bordism.orientation ψ)
    (hin : ∀ p, ψ (W.bordism.inCollar p) = W'.bordism.inCollar p)
    (hout : ∀ p, ψ (W.bordism.outCollar p) = W'.bordism.outCollar p)
    (h : ∀ (x : W.bordism.carrier) (u : (Fin 0 → ℝ) × TangentSpace (𝓡∂ 3) x),
      W.p1Structure.toFun x u =
        W'.p1Structure.toFun (ψ x) (u.1, mfderiv (𝓡∂ 3) (𝓡∂ 3) ψ x u.2)) : W.Equiv W' :=
  ⟨ψ, hψ, ⟨1, one_pos, fun p _ => hin p⟩, ⟨1, one_pos, fun p _ => hout p⟩, W.p1Structure, h,
    P1Lift.homotopic_equivalence.refl _⟩

/-- Relabelling the incoming end respects equivalence. -/
theorem Equiv.relabelIn {W W' : P1Cobordism M N} (h : W.Equiv W')
    (f : M'.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.manifold.carrier) (hf : M'.Preserves M f) :
    (W.relabelIn f hf).Equiv (W'.relabelIn f hf) := by
  obtain ⟨ψ, hψ, ⟨ε, hε, hin⟩, h⟩ := h
  exact ⟨ψ, hψ, ⟨ε, hε, fun p hp => hin (p.1, f p.2) hp⟩, h⟩

/-- Relabelling the outgoing end respects equivalence. -/
theorem Equiv.relabelOut {W W' : P1Cobordism M N} (h : W.Equiv W')
    (g : N.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N'.manifold.carrier) (hg : N.Preserves N' g) :
    (W.relabelOut g hg).Equiv (W'.relabelOut g hg) := by
  obtain ⟨ψ, hψ, hin, ⟨ε, hε, hout⟩, h⟩ := h
  exact ⟨ψ, hψ, hin, ⟨ε, hε, fun p hp => hout (p.1, g.symm p.2) hp⟩, h⟩

section Gluing

variable {W₁ : P1Cobordism M N} {W₂ : P1Cobordism N P} {X : P1Cobordism M P}
  {j₁ : W₁.bordism.carrier → X.bordism.carrier} {j₂ : W₂.bordism.carrier → X.bordism.carrier}

/-- A gluing relabelled at the incoming end is a gluing of the relabelled pieces. -/
theorem IsGluing.relabelIn (h : W₁.IsGluing W₂ X j₁ j₂)
    (f : M'.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.manifold.carrier) (hf : M'.Preserves M f) :
    (W₁.relabelIn f hf).IsGluing W₂ (X.relabelIn f hf) j₁ j₂ :=
  ⟨h.1.relabelIn f hf.orientation, h.2⟩

/-- A gluing relabelled at the outgoing end is a gluing of the relabelled pieces. -/
theorem IsGluing.relabelOut (h : W₁.IsGluing W₂ X j₁ j₂)
    (g : P.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ P'.manifold.carrier) (hg : P.Preserves P' g) :
    W₁.IsGluing (W₂.relabelOut g hg) (X.relabelOut g hg) j₁ j₂ :=
  ⟨h.1.relabelOut g hg.orientation, h.2⟩

end Gluing

/-- Relabelling the middle end on the first or on the second bordism is the same for gluings. -/
theorem IsGluing.relabelOut_left_iff {W₁ : P1Cobordism M N} {W₂ : P1Cobordism N' P}
    {X : P1Cobordism M P} {j₁ : W₁.bordism.carrier → X.bordism.carrier}
    {j₂ : W₂.bordism.carrier → X.bordism.carrier}
    (g : N.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N'.manifold.carrier) (hg : N.Preserves N' g) :
    (W₁.relabelOut g hg).IsGluing W₂ X j₁ j₂ ↔ W₁.IsGluing (W₂.relabelIn g hg) X j₁ j₂ :=
  and_congr_left' (BordismB.IsGluing.relabelOut_left_iff g hg.orientation)

/-- Disjoint unions of equivalent bordisms are equivalent. -/
theorem Equiv.sum {W V : P1Cobordism M N} {W' V' : P1Cobordism M' N'} (h : W.Equiv V)
    (h' : W'.Equiv V') : (W.sum W').Equiv (V.sum V') := by
  obtain ⟨ψ, hψ, ⟨ε₁, hε₁, hin⟩, ⟨ε₂, hε₂, hout⟩, h⟩ := h
  obtain ⟨ψ', hψ', ⟨ε₁', hε₁', hin'⟩, ⟨ε₂', hε₂', hout'⟩, h'⟩ := h'
  have hs : (W.sum W').bordism.orientation.Preserves (V.sum V').bordism.orientation
      (Diffeomorph.sumCongr ψ ψ') := Orientation.Preserves.sumMap hψ hψ'
  refine ⟨Diffeomorph.sumCongr ψ ψ', hs,
    ⟨min ε₁ ε₁', lt_min hε₁ hε₁', ?_⟩, ⟨min ε₂ ε₂', lt_min hε₂ hε₂', ?_⟩,
    (exists_pullback_iff hs).2 ?_⟩
  · rintro ⟨t, x | x⟩ hp
    · exact congrArg Sum.inl (hin (t, x) (lt_of_lt_of_le hp (min_le_left _ _)))
    · exact congrArg Sum.inr (hin' (t, x) (lt_of_lt_of_le hp (min_le_right _ _)))
  · rintro ⟨t, x | x⟩ hp
    · exact congrArg Sum.inl (hout (t, x) (lt_of_lt_of_le hp (min_le_left _ _)))
    · exact congrArg Sum.inr (hout' (t, x) (lt_of_lt_of_le hp (min_le_right _ _)))
  · have hc := P1Lift.comap_sum V.p1Structure V'.p1Structure hψ hψ' hs
      (ψ.contMDiff.of_le (by simp)) (ψ'.contMDiff.of_le (by simp))
      ((Diffeomorph.sumCongr ψ ψ').contMDiff.of_le (by simp))
    refine hc ▸ ((exists_pullback_iff hψ).1 h).sum ((exists_pullback_iff hψ').1 h')

/-- **The interchange law**: a disjoint union of gluings is a gluing of the disjoint unions. -/
theorem IsGluing.sum {W₁ : P1Cobordism M N} {W₂ : P1Cobordism N P} {X : P1Cobordism M P}
    {j₁ : W₁.bordism.carrier → X.bordism.carrier} {j₂ : W₂.bordism.carrier → X.bordism.carrier}
    {W₁' : P1Cobordism M' N'} {W₂' : P1Cobordism N' P'} {X' : P1Cobordism M' P'}
    {j₁' : W₁'.bordism.carrier → X'.bordism.carrier}
    {j₂' : W₂'.bordism.carrier → X'.bordism.carrier}
    (h : W₁.IsGluing W₂ X j₁ j₂) (h' : W₁'.IsGluing W₂' X' j₁' j₂') :
    (W₁.sum W₁').IsGluing (W₂.sum W₂') (X.sum X') (Sum.map j₁ j₁') (Sum.map j₂ j₂') := by
  obtain ⟨h, φ, hφ, h₁, h₂⟩ := isGluing_iff.1 h
  obtain ⟨h', φ', hφ', h₁', h₂'⟩ := isGluing_iff.1 h'
  refine isGluing_iff.2 ⟨h.sum h', φ.sum φ', hφ.sum hφ', ?_, ?_⟩
  · refine (P1Lift.comap_sum φ φ' h.preserves_left h'.preserves_left _
      (h.contMDiff_left.of_le (by simp)) (h'.contMDiff_left.of_le (by simp)) _).trans ?_
    exact congrArg₂ P1Lift.sum h₁ h₁'
  · refine (P1Lift.comap_sum φ φ' h.preserves_right h'.preserves_right _
      (h.contMDiff_right.of_le (by simp)) (h'.contMDiff_right.of_le (by simp)) _).trans ?_
    exact congrArg₂ P1Lift.sum h₂ h₂'

end BordismB.P1Cobordism
