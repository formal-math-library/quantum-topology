/-
Gluing surfaces with bands along a common end.
-/
import Canon.Bordism.Gluing
import Canon.DefectTQFT.RTDefect.Proofs.Topology.BandSurface
import Canon.Lemmas.Manifold.GluedManifold

/-!
# Gluing surfaces with bands

Surfaces with bands in two bordisms which have the same circles on the common end glue to one in
the glued bordism.  The two-sided collar of the circles in the glued surface lies in the bicollar
of the common end, so the band stays smooth and keeps its whole length.

## Main results

* `FieldTheoryResults.RTDefect.exists_gluedSurface`: the glued surface.
-/

open Set Function Filter Topology CategoryTheory MonoidalCategory BordismB
open DefectTQFT DefectTQFT.RTDefect
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {S S' S'' : BordismB.ExtendedSurface}

omit [Preadditive C] [MonoidalPreadditive C] in
/-- **Surfaces with bands glue along the circles of the common end.** -/
theorem exists_gluedSurface {P : CircleModel θ S} {Q : CircleModel θ S'} {R : CircleModel θ S''}
    {V : BordismB S.surface S'.surface} {V' : BordismB S'.surface S''.surface}
    {X : BordismB S.surface S''.surface} {j₁ : V.carrier → X.carrier}
    {j₂ : V'.carrier → X.carrier} (hX : BordismB.IsGluing V V' X j₁ j₂)
    {A B : Type} [TopologicalSpace A] [T2Space A] [CompactSpace A]
    [ChartedSpace (EuclideanHalfSpace 2) A] [IsManifold (𝓡∂ 2) ∞ A]
    [TopologicalSpace B] [T2Space B] [CompactSpace B]
    [ChartedSpace (EuclideanHalfSpace 2) B] [IsManifold (𝓡∂ 2) ∞ B]
    {cA : A × ℝ → V.carrier}
    {rA : Fin P.count ⊕ Fin Q.count → EuclideanHalfSpace 1 × Circle → A}
    {colA : A → WallAlgebra θ} (hA : IsBandSurface P Q V cA rA colA)
    {cB : B × ℝ → V'.carrier}
    {rB : Fin Q.count ⊕ Fin R.count → EuclideanHalfSpace 1 × Circle → B}
    {colB : B → WallAlgebra θ} (hB : IsBandSurface Q R V' cB rB colB) :
    ∃ (L : Type) (_ : TopologicalSpace L) (_ : T2Space L) (_ : CompactSpace L)
      (_ : ChartedSpace (EuclideanHalfSpace 2) L) (_ : IsManifold (𝓡∂ 2) ∞ L)
      (c : L × ℝ → X.carrier)
      (rim : Fin P.count ⊕ Fin R.count → EuclideanHalfSpace 1 × Circle → L)
      (col : L → WallAlgebra θ) (f : A → L) (g : B → L),
      IsBandSurface P R X c rim col ∧
      (Continuous f ∧ Injective f ∧ Continuous g ∧ Injective g ∧ range f ∪ range g = univ) ∧
      ((∀ x r, c (f x, r) = j₁ (cA (x, r))) ∧ ∀ z r, c (g z, r) = j₂ (cB (z, r))) ∧
      (col ∘ f = colA ∧ col ∘ g = colB) ∧
      ((∀ x, (∀ i z, x ≠ rA (.inr i) (Manifold.halfLineMk 0, z)) →
          IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ f x) ∧
        ∀ x, (∀ i z, x ≠ rB (.inl i) (Manifold.halfLineMk 0, z)) →
          IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ g x) ∧
      (∀ i q, rim (.inl i) q = f (rA (.inl i) q)) ∧ ∀ i q, rim (.inr i) q = g (rB (.inr i) q) := by
  classical
  let N := Σ _ : Fin Q.count, Circle
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) N := sigmaChartedSpace _
  have hmk : ∀ i : Fin Q.count, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞
      (Sigma.mk (β := fun _ : Fin Q.count => Circle) i) := fun i =>
    isLocalDiffeomorph_sigmaMk (fun _ : Fin Q.count => Circle) (𝓡 1) (n := ∞) i
  let c₁ : EuclideanHalfSpace 1 × N → A := fun p => rA (.inr p.2.1) (p.1, p.2.2)
  let c₂ : EuclideanHalfSpace 1 × N → B := fun p => rB (.inl p.2.1) (p.1, p.2.2)
  have hc₁ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c₁ := fun ⟨w, i, z⟩ =>
    IsLocalDiffeomorphAt.of_comp_right
      (p := Prod.map id (Sigma.mk (β := fun _ : Fin Q.count => Circle) i)) (g := c₁) (x := (w, z))
      (((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph w).prodMap (hmk i z))
      (hA.isLocalDiffeomorph_rim (.inr i) (w, z))
  have hc₂ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c₂ := fun ⟨w, i, z⟩ =>
    IsLocalDiffeomorphAt.of_comp_right
      (p := Prod.map id (Sigma.mk (β := fun _ : Fin Q.count => Circle) i)) (g := c₂) (x := (w, z))
      (((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph w).prodMap (hmk i z))
      (hB.isLocalDiffeomorph_rim (.inl i) (w, z))
  have hi₁ : Injective c₁ := by
    rintro ⟨w, i, z⟩ ⟨w', i', z'⟩ h
    have h' := hA.injective_rim (a₁ := ⟨.inr i, (w, z)⟩) (a₂ := ⟨.inr i', (w', z')⟩) h
    simp only [Sigma.mk.injEq, Sum.inr.injEq] at h'
    obtain ⟨rfl, h'⟩ := h'
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (eq_of_heq h')
    rfl
  have hi₂ : Injective c₂ := by
    rintro ⟨w, i, z⟩ ⟨w', i', z'⟩ h
    have h' := hB.injective_rim (a₁ := ⟨.inl i, (w, z)⟩) (a₂ := ⟨.inl i', (w', z')⟩) h
    simp only [Sigma.mk.injEq, Sum.inl.injEq] at h'
    obtain ⟨rfl, h'⟩ := h'
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (eq_of_heq h')
    rfl
  let a : N → A := fun n => c₁ (Manifold.halfLineMk 0, n)
  let b : N → B := fun n => c₂ (Manifold.halfLineMk 0, n)
  have h₁ : ∀ n, c₁ (Manifold.halfLineMk 0, n) = a n := fun _ => rfl
  have h₂ : ∀ n, c₂ (Manifold.halfLineMk 0, n) = b n := fun _ => rfl
  have ha : IsClosedEmbedding a :=
    Manifold.isClosedEmbedding_of_collar hc₁.contMDiff.continuous hi₁ h₁
  have hb : IsClosedEmbedding b :=
    Manifold.isClosedEmbedding_of_collar hc₂.contMDiff.continuous hi₂ h₂
  obtain ⟨δ, hδ, hpA⟩ := hA.exists_doubleCollar
  obtain ⟨δ', hδ', hpB⟩ := hB.exists_doubleCollar
  have h0 : ∀ {d : ℝ}, 0 < d → (Manifold.halfLineMk 0).1 0 < d := fun hd =>
    (Manifold.halfLineCoord_mk_of_nonneg le_rfl).trans_lt hd
  have hseam : ∀ n r, j₁ (cA (a n, r)) = j₂ (cB (b n, r)) := fun n r =>
    (hX.eq_iff _ _).2 ⟨Q.annulus n.1 (n.2, r), hpA (.inr n.1) _ (h0 hδ) n.2 r,
      hpB (.inl n.1) _ (h0 hδ') n.2 r⟩
  let _ : ChartedSpace (EuclideanHalfSpace 2) (GluedSpace a b) :=
    Manifold.gluedChartedSpace hc₁ hi₁ hc₂ hi₂ h₁ h₂
  have hL : IsManifold (𝓡∂ 2) ∞ (GluedSpace a b) :=
    Manifold.isManifold_gluedChartedSpace hc₁ hi₁ hc₂ hi₂ h₁ h₂
  have hT : T2Space (GluedSpace a b) := GluedSpace.t2Space ha hb
  have hinl : ∀ x, x ∉ range a → IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (GluedSpace.inl a b) x :=
    fun x hx => Manifold.isLocalDiffeomorphAt_glue_inl hc₁ hi₁ hc₂ hi₂ h₁ h₂ hx
  have hinr : ∀ x, x ∉ range b → IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (GluedSpace.inr a b) x :=
    fun x hx => Manifold.isLocalDiffeomorphAt_glue_inr hc₁ hi₁ hc₂ hi₂ h₁ h₂ hx
  let β : ℝ × N → GluedSpace a b := Manifold.glueBicollar a b c₁ c₂
  have hβ : ∀ p, IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 1)) (𝓡∂ 2) ∞ β p :=
    Manifold.isLocalDiffeomorphAt_glueBicollar hc₁ hi₁ hc₂ hi₂ h₁ h₂
  have hβ0 : ∀ n, β (0, n) = GluedSpace.inl a b (a n) := fun n => by
    show Manifold.glueBicollar a b c₁ c₂ (0, n) = _
    rw [Manifold.glueBicollar_of_nonpos le_rfl, neg_zero]
  have hna : ∀ i q, rA (.inl i) q ∉ range a := fun i q ⟨n, hn⟩ =>
    Sum.inr_ne_inl (congrArg Sigma.fst (hA.injective_rim
      (a₁ := ⟨.inr n.1, (Manifold.halfLineMk 0, n.2)⟩) (a₂ := ⟨.inl i, q⟩) hn))
  have hnb : ∀ i q, rB (.inr i) q ∉ range b := fun i q ⟨n, hn⟩ =>
    Sum.inl_ne_inr (congrArg Sigma.fst (hB.injective_rim
      (a₁ := ⟨.inl n.1, (Manifold.halfLineMk 0, n.2)⟩) (a₂ := ⟨.inr i, q⟩) hn))
  -- the parts of the bands in the common end
  have endA : ∀ x r y, cA (x, r) = V.outCollar (Manifold.halfLineMk 0, y) →
      ∃ n : N, x = a n ∧ y = Q.annulus n.1 (n.2, r) := fun x r y h => by
    obtain ⟨b', z, rfl, hw⟩ := hA.eq_rim (w := Sum.inr y) h
    rcases b' with i | i
    · cases hw
    · exact ⟨⟨i, z⟩, rfl, Sum.inr_injective hw⟩
  have endB : ∀ x r y, cB (x, r) = V'.inCollar (Manifold.halfLineMk 0, y) →
      ∃ n : N, x = b n ∧ y = Q.annulus n.1 (n.2, r) := fun x r y h => by
    obtain ⟨b', z, rfl, hw⟩ := hB.eq_rim (w := Sum.inl y) h
    rcases b' with i | i
    · exact ⟨⟨i, z⟩, rfl, Sum.inl_injective hw⟩
    · cases hw
  have hmeet : ∀ x r z r', j₁ (cA (x, r)) = j₂ (cB (z, r')) →
      (GluedSpace.inl a b x, r) = (GluedSpace.inr a b z, r') := fun x r z r' h => by
    obtain ⟨y, hy, hy'⟩ := (hX.eq_iff _ _).1 h
    obtain ⟨n, rfl, hn⟩ := endA x r y hy
    obtain ⟨n', rfl, hn'⟩ := endB z r' y hy'
    have h' := Q.injective (a₁ := (n.1, (n.2, r))) (a₂ := (n'.1, (n'.2, r'))) (hn.symm.trans hn')
    obtain ⟨i, z⟩ := n
    obtain ⟨i', z'⟩ := n'
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl, rfl⟩ := h'
    exact Prod.ext (GluedSpace.inl_seam (a := a) (b := b) _) rfl
  let c : GluedSpace a b × ℝ → X.carrier := fun p =>
    GluedSpace.desc (fun x r => j₁ (cA (x, r))) (fun z r => j₂ (cB (z, r)))
      (fun n => funext (hseam n)) p.1 p.2
  -- the band at the common circles
  have hcs : ∀ n r, IsLocalDiffeomorphAt ((𝓡∂ 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) ∞ c
      (GluedSpace.inl a b (a n), r) := fun n r => by
    let h : (ℝ × N) × ℝ → ℝ × S'.surface.carrier := fun p =>
      (p.1.1, Q.annulus p.1.2.1 (p.1.2.2, p.2))
    have hh : IsLocalDiffeomorphAt ((𝓘(ℝ).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓘(ℝ).prod (𝓡 2)) ∞ h
        ((0, n), r) := by
      obtain ⟨i, z⟩ := n
      refine IsLocalDiffeomorphAt.of_comp_right
        (p := Prod.map (Prod.map id (Sigma.mk (β := fun _ : Fin Q.count => Circle) i)) id)
        (g := h) (x := ((0, z), r))
        ((((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph 0).prodMap (hmk i z)).prodMap
          ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph r)) ?_
      let σ : ((ℝ × Circle) × ℝ) ≃ₘ^∞⟮(𝓘(ℝ).prod (𝓡 1)).prod 𝓘(ℝ),
          𝓘(ℝ).prod ((𝓡 1).prod 𝓘(ℝ))⟯ ℝ × (Circle × ℝ) :=
        { toEquiv := Equiv.prodAssoc ℝ Circle ℝ
          contMDiff_toFun := (contMDiff_fst.comp contMDiff_fst).prodMk
            ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)
          contMDiff_invFun := (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
            (contMDiff_snd.comp contMDiff_snd) }
      exact (σ.isLocalDiffeomorph ((0, z), r)).comp (𝓘(ℝ).prod (𝓡 2)) (ℝ × S'.surface.carrier)
        (((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph 0).prodMap
          (Q.isLocalDiffeomorph i (z, r)))
    have key : IsLocalDiffeomorphAt ((𝓘(ℝ).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) ∞
        (c ∘ Prod.map β id) ((0, n), r) := by
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (hh.comp (𝓡∂ (2 + 1)) X.carrier
          (hX.isLocalDiffeomorphAt_bicollar (Q.annulus n.1 (n.2, r)))) ?_
      have ho : IsOpen {p : (ℝ × N) × ℝ | |p.1.1| < min δ δ'} :=
        isOpen_lt (continuous_abs.comp (continuous_fst.comp continuous_fst)) continuous_const
      filter_upwards [ho.mem_nhds
        (show |(0 : ℝ)| < min δ δ' by simpa using lt_min hδ hδ')] with p hp
      obtain ⟨⟨t, m⟩, s⟩ := p
      have htA : |t| < δ := lt_of_lt_of_le hp (min_le_left _ _)
      have htB : |t| < δ' := lt_of_lt_of_le hp (min_le_right _ _)
      show BordismB.bicollar V V' j₁ j₂ (t, Q.annulus m.1 (m.2, s)) = c (β (t, m), s)
      by_cases ht : t ≤ 0
      · rw [BordismB.bicollar, if_pos ht,
          show β (t, m) = GluedSpace.inl a b (c₁ (Manifold.halfLineMk (-t), m)) from
            Manifold.glueBicollar_of_nonpos ht m]
        exact congrArg j₁ (hpA (.inr m.1) _ ((Manifold.halfLineCoord_mk_of_nonneg
          (neg_nonneg.2 ht)).trans_lt (lt_of_le_of_lt (neg_le_abs t) htA)) m.2 s).symm
      · rw [BordismB.bicollar, if_neg ht,
          show β (t, m) = GluedSpace.inr a b (c₂ (Manifold.halfLineMk t, m)) from
            Manifold.glueBicollar_of_nonneg h₁ h₂ (le_of_not_ge ht) m]
        exact congrArg j₂ (hpB (.inl m.1) _ ((Manifold.halfLineCoord_mk_of_nonneg
          (le_of_not_ge ht)).trans_lt (lt_of_le_of_lt (le_abs_self t) htB)) m.2 s).symm
    rw [← hβ0 n]
    exact IsLocalDiffeomorphAt.of_comp_right (p := Prod.map β id) (g := c) (x := ((0, n), r))
      ((hβ (0, n)).prodMap ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph r)) key
  have hoffA : ∀ x r, x ∉ range a → cA (x, r) ∉ V.outCollar '' {p | p.1.1 0 = 0} :=
    fun x r hx ⟨⟨w, y⟩, hw, e⟩ => by
      obtain rfl : w = Manifold.halfLineMk 0 :=
        (Manifold.halfLineMk_coord w).symm.trans (congrArg Manifold.halfLineMk hw)
      obtain ⟨n, rfl, -⟩ := endA x r y e.symm
      exact hx (mem_range_self n)
  have hoffB : ∀ x r, x ∉ range b → cB (x, r) ∉ V'.inCollar '' {p | p.1.1 0 = 0} :=
    fun x r hx ⟨⟨w, y⟩, hw, e⟩ => by
      obtain rfl : w = Manifold.halfLineMk 0 :=
        (Manifold.halfLineMk_coord w).symm.trans (congrArg Manifold.halfLineMk hw)
      obtain ⟨n, rfl, -⟩ := endB x r y e.symm
      exact hx (mem_range_self n)
  have hc : IsLocalDiffeomorph ((𝓡∂ 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) ∞ c := by
    rintro ⟨l, r⟩
    rcases GluedSpace.exists_inl_or_inr l with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · by_cases hx : x ∈ range a
      · obtain ⟨n, rfl⟩ := hx
        exact hcs n r
      · exact IsLocalDiffeomorphAt.of_comp_right (p := Prod.map (GluedSpace.inl a b) id) (g := c)
          (x := (x, r))
          ((hinl x hx).prodMap ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph r))
          ((hA.isLocalDiffeomorph (x, r)).comp (𝓡∂ (2 + 1)) X.carrier
            (hX.isLocalDiffeomorphAt_left _ (hoffA x r hx)))
    · by_cases hx : x ∈ range b
      · obtain ⟨n, rfl⟩ := hx
        rw [← GluedSpace.inl_seam]
        exact hcs n r
      · exact IsLocalDiffeomorphAt.of_comp_right (p := Prod.map (GluedSpace.inr a b) id) (g := c)
          (x := (x, r))
          ((hinr x hx).prodMap ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph r))
          ((hB.isLocalDiffeomorph (x, r)).comp (𝓡∂ (2 + 1)) X.carrier
            (hX.isLocalDiffeomorphAt_right _ (hoffB x r hx)))
  have hci : Injective c := by
    rintro ⟨l, r⟩ ⟨l', r'⟩ h
    rcases GluedSpace.exists_inl_or_inr l with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
      rcases GluedSpace.exists_inl_or_inr l' with ⟨x', rfl⟩ | ⟨x', rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hA.injective (hX.injective_left h))
      rfl
    · exact hmeet x r x' r' h
    · exact (hmeet x' r' x r h.symm).symm
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hB.injective (hX.injective_right h))
      rfl
  let rim : Fin P.count ⊕ Fin R.count → EuclideanHalfSpace 1 × Circle → GluedSpace a b :=
    Sum.elim (fun i q => GluedSpace.inl a b (rA (.inl i) q))
      fun i q => GluedSpace.inr a b (rB (.inr i) q)
  let col : GluedSpace a b → WallAlgebra θ := GluedSpace.desc colA colB fun n =>
    (hA.colour_rim (.inr n.1) _).trans (hB.colour_rim (.inl n.1) _).symm
  obtain ⟨ε, hε, hin⟩ := hX.exists_inCollar
  obtain ⟨ε', hε', hout⟩ := hX.exists_outCollar
  refine ⟨GluedSpace a b, inferInstance, hT, inferInstance, inferInstance, hL, c, rim, col,
    GluedSpace.inl a b, GluedSpace.inr a b,
    { isLocalDiffeomorph := hc
      injective := hci
      isLocalDiffeomorph_rim := ?_
      injective_rim := ?_
      boundary_eq := ?_
      exists_product := ?_
      isLocallyConstant := fun s =>
        GluedSpace.isOpen_iff.2 ⟨hA.isLocallyConstant s, hB.isLocallyConstant s⟩
      colour_rim := ?_ },
    ⟨GluedSpace.continuous_inl, GluedSpace.inl_injective ha.injective hb.injective,
      GluedSpace.continuous_inr, GluedSpace.inr_injective ha.injective hb.injective, ?_⟩,
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩, ⟨rfl, rfl⟩,
    ⟨fun x hx => hinl x fun ⟨n, hn⟩ => hx n.1 n.2 hn.symm,
      fun x hx => hinr x fun ⟨n, hn⟩ => hx n.1 n.2 hn.symm⟩, fun _ _ => rfl, fun _ _ => rfl⟩
  · rintro (i | i) q
    · exact (hA.isLocalDiffeomorph_rim (.inl i) q).comp (𝓡∂ 2) _ (hinl _ (hna i q))
    · exact (hB.isLocalDiffeomorph_rim (.inr i) q).comp (𝓡∂ 2) _ (hinr _ (hnb i q))
  · rintro ⟨i | i, q⟩ ⟨i' | i', q'⟩ h
    · have h' := hA.injective_rim (a₁ := ⟨.inl i, q⟩) (a₂ := ⟨.inl i', q'⟩)
        (GluedSpace.inl_injective ha.injective hb.injective h)
      simp only [Sigma.mk.injEq, Sum.inl.injEq] at h' ⊢
      exact h'
    · obtain ⟨n, hn, -⟩ := (GluedSpace.inl_eq_inr_iff ha.injective hb.injective).1 h
      exact absurd ⟨n, hn.symm⟩ (hna i q)
    · obtain ⟨n, hn, -⟩ := (GluedSpace.inl_eq_inr_iff ha.injective hb.injective).1 h.symm
      exact absurd ⟨n, hn.symm⟩ (hna i' q')
    · have h' := hB.injective_rim (a₁ := ⟨.inr i, q⟩) (a₂ := ⟨.inr i', q'⟩)
        (GluedSpace.inr_injective ha.injective hb.injective h)
      simp only [Sigma.mk.injEq, Sum.inr.injEq] at h' ⊢
      exact h'
  · intro l hl
    have hseam' : ∀ n, GluedSpace.inl a b (a n) ∉ (𝓡∂ 2).boundary (GluedSpace a b) := fun n hn =>
      (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
        (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ).prod (𝓡 1)) (x := ((0 : ℝ), n)))
        (((hβ (0, n)).isBoundaryPoint_iff (n := ∞) (by simp)).2 ((hβ0 n).symm ▸ hn))
    rcases GluedSpace.exists_inl_or_inr l with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · by_cases hx : x ∈ range a
      · obtain ⟨n, rfl⟩ := hx
        exact absurd hl (hseam' n)
      · obtain ⟨b' | b', z, rfl⟩ := hA.boundary_eq x
          (((hinl x hx).isBoundaryPoint_iff (n := ∞) (by simp)).2 hl)
        · exact ⟨.inl b', z, rfl⟩
        · exact absurd ⟨⟨b', z⟩, rfl⟩ hx
    · by_cases hx : x ∈ range b
      · obtain ⟨n, rfl⟩ := hx
        exact absurd hl (GluedSpace.inl_seam (a := a) (b := b) n ▸ hseam' n)
      · obtain ⟨b' | b', z, rfl⟩ := hB.boundary_eq x
          (((hinr x hx).isBoundaryPoint_iff (n := ∞) (by simp)).2 hl)
        · exact absurd ⟨⟨b', z⟩, rfl⟩ hx
        · exact ⟨.inr b', z, rfl⟩
  · refine ⟨min (min δ δ') (min ε ε'), lt_min (lt_min hδ hδ') (lt_min hε hε'),
      fun w hw z r => ⟨fun i => ?_, fun i => ?_⟩⟩
    · show j₁ (cA (rA (.inl i) (w, z), r)) = _
      rw [hpA (.inl i) w (hw.trans_le ((min_le_left _ _).trans (min_le_left _ _))) z r]
      exact hin _ (hw.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    · show j₂ (cB (rB (.inr i) (w, z), r)) = _
      rw [hpB (.inr i) w (hw.trans_le ((min_le_left _ _).trans (min_le_right _ _))) z r]
      exact hout _ (hw.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  · rintro (i | i) q
    · exact hA.colour_rim (.inl i) q
    · exact hB.colour_rim (.inr i) q
  · refine eq_univ_of_forall fun l => ?_
    rcases GluedSpace.exists_inl_or_inr l with ⟨x, rfl⟩ | ⟨x, rfl⟩
    exacts [.inl (mem_range_self x), .inr (mem_range_self x)]

end FieldTheoryResults.RTDefect

end
