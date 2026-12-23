/-
A Seifert fibration with orientable base and `b = 0` as a filled product.
-/
import Canon.Bridge.Proofs.Export.Surgery.SeifertFilling
import Canon.Bridge.Proofs.Export.Surgery.SeifertFillingTori
import Canon.Bridge.Proofs.Export.Surgery.SeifertOrientation
import Canon.Bridge.Proofs.Surface.CutSystem.Transport
import Canon.Bridge.Proofs.Surface.CutSystem.Transport.Basic
import Canon.Lemmas.Export.Surgery.SeifertSection
import Canon.Lemmas.Export.Surgery.SeifertTube
import Canon.Lemmas.Manifold3.SeifertFibred.Classification
import Canon.Lemmas.Manifold3.SeifertInvariants.Neg

/-!
# Fillings of Seifert fibrations

For invariants with `b = 0` the manifold is the product over the base less discs, filled along the
slopes `α/β`.

## Main results

* `Export.exists_seifertFillingData`: the filling.
-/

noncomputable section

open Set Metric Topology Filter Manifold3
open scoped Manifold ContDiff Pointwise

namespace Export

variable {T : Canon.ClosedOrientedManifold 3} [T2Space T.carrier]
  {S : SeifertFibration T.carrier} {I : SeifertSymbol}

/-- **The filling of a fibration with `b = 0`.** -/
theorem exists_seifertFillingData
    (h : S.HasInvariants (Manifold.Orientation.ofOther T.orientation) I) (hb : I.b = 0)
    (hor : I.orientableBase = true) {n : ℕ} {pp : Fin n → ℕ} {qq : Fin n → ℤ}
    (hpq : I.pairs = Finset.univ.val.map fun i => (pp i, qq i)) :
    ∃ D : SeifertFillingData T, D.genus = I.genus ∧
      ∃ hn : D.count = n, ∀ i, D.p i = pp (Fin.cast hn i) ∧ D.q i = qq (Fin.cast hn i) := by
  classical
  set oT := Manifold.Orientation.ofOther T.orientation with hoT
  have hB := h.1
  obtain ⟨r, V, σ, β, hV, hpos, hσ, hβ, hb0, hpairs⟩ := h.exists_mirror
  rw [if_pos hor] at hB
  -- the tubes in the given order
  obtain ⟨π, hπ⟩ := Multiset.exists_equiv_of_map_univ_eq (hpq.symm.trans hpairs)
  obtain ⟨f⟩ := hB.nonempty_homeomorph_standardCollar
  obtain ⟨s₁, hs₁, hidx₁⟩ := SeifertFibration.exists_isSectionOn_of_isSectionOff hV.1 hpos hσ hβ
  simp only [neg_neg] at hidx₁
  have := S.t2Space_fibreSpace
  -- the section over the centre of index zero
  obtain ⟨j₀, hj₀, hj₀0⟩ := (V 0).exists_isTubeChart
  rw [hV.2.1] at hj₀
  obtain ⟨s, hs, hidx⟩ := exists_isSectionOn_erase hj₀
    ((V 0).isPositiveAt_openTube_iff.2 (hpos 0)) hs₁
    (by rw [hj₀0, ← hb, hb0]; exact hidx₁ 0)
  let b : Fin n → Quotient S.fibres := fun i => S.fibreMk (V (π i).succ).centre
  have hb_inj : Function.Injective b := fun i k h =>
    π.injective (Fin.succ_injective _ (hV.injective_centre h))
  set R := (range b)ᶜ with hR
  have hRo : IsOpen R := (finite_range b).isClosed.isOpen_compl
  have hE : R ⊆ univ \ ((range fun i => S.fibreMk (V i).centre) \ {j₀ 0}) := by
    rintro x hx
    refine ⟨mem_univ _, fun ⟨⟨i, hi⟩, hne⟩ => ?_⟩
    cases i using Fin.cases with
    | zero => exact hne (hi.symm.trans hj₀0.symm)
    | succ i => exact hx ⟨π.symm i, by simpa [b] using hi⟩
  -- the product, positive over the positive discs of the base
  let P := (fun c : ℂ → _ => f ∘ c) ''
    {c | Canon.IsPositiveDiscChart (Canon.StandardCollar.surface I.genus) c}
  obtain ⟨F, hFc, hFi, hFmk, hF1, hFs, hFp⟩ := exists_positiveProduct (P := P) (-oT) (R := R)
    (s := s)
    (by rintro _ ⟨c, hc, rfl⟩; exact f.isOpenEmbedding.comp hc.isOpenEmbedding)
    (fun x O hO => by
      obtain ⟨c, hc, hc0, hcO⟩ := Canon.exists_isPositiveDiscChart _ (f.symm x)
        (f.continuous.continuousAt.preimage_mem_nhds ((f.apply_symm_apply x).symm ▸ hO))
      exact ⟨f ∘ c, ⟨c, hc, rfl⟩, by simp [hc0], by
        rintro _ ⟨v, rfl⟩
        exact hcO ⟨v, rfl⟩⟩)
    (by
      rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ v hv
      simp only [range_comp, Function.comp_apply, f.injective.mem_set_image] at hv
      obtain ⟨U, G, hU, hvU, hGc, hG, hGo⟩ := exists_change_positiveDiscChart hc hd hv
      exact ⟨U, G, hU, hvU, hGc, fun w hw => congrArg f (hG w hw), hGo⟩)
    hRo (fun x hx => hV.mem_regularPart_iff.2 fun i h => hx
      ⟨π.symm i, by simpa [b] using h.symm⟩)
    (hs.continuousOn.mono hE) fun x hx => hs.fibreMk_eq x (hE hx)
  -- disjoint discs about the centres
  obtain ⟨O, hO, hOd⟩ := (finite_range fun i => f.symm (b i)).t2_separation
  choose c hc hc0 hcO using fun i => Canon.exists_isPositiveDiscChart
    (Canon.StandardCollar.surface I.genus) (f.symm (b i)) ((hO _).2.mem_nhds (hO _).1)
  have hfc0 : ∀ i, f (c i 0) = b i := fun i => by simp [hc0]
  have hdisj : Pairwise fun i k => Disjoint (range (c i)) (range (c k)) := fun i k hik =>
    (hOd ⟨i, rfl⟩ ⟨k, rfl⟩ fun h => hik (hb_inj (f.symm.injective h))).mono (hcO i) (hcO k)
  have hcR : ∀ i, ∀ v ≠ 0, f (c i v) ∈ R := by
    rintro i v hv ⟨k, hk⟩
    rw [← hfc0 k] at hk
    have hk' := f.injective hk
    rcases eq_or_ne k i with rfl | hki
    · exact hv ((hc k).injective hk').symm
    · exact disjoint_left.1 (hdisj hki) ⟨0, hk'⟩ ⟨v, rfl⟩
  -- the tubes
  have htube : ∀ i : Fin n, ∃ (κ : ℝ) (a p : ℤ)
      (τ : Circle × closedBall (0 : ℂ) 1 → T.carrier), 0 < κ ∧
      a * ((V (π i).succ).α : ℤ) - β (π i).succ * p = 1 ∧ IsClosedEmbedding τ ∧
      range τ = S.fibreMk ⁻¹' ((f ∘ c i) '' closedBall 0 κ) ∧
      (∀ x, ‖(x.2 : ℂ)‖ < 1 → S.fibreMk (τ x) ∈ (f ∘ c i) '' ball 0 κ) ∧
      ∀ z w : Circle, τ (z, ⟨w, mem_closedBall_zero_iff.2 (Circle.norm_coe w).le⟩) =
        F (f (c i ((κ : ℂ) * ((w ^ (V (π i).succ).α * z ^ (-p) : Circle) : ℂ))),
          w ^ (-β (π i).succ) * z ^ a) := fun i => by
    obtain ⟨j, hj, hj0⟩ := (V (π i).succ).exists_isTubeChart
    refine exists_productTube hFc hFi hFmk hF1 (f.isOpenEmbedding.comp (hc i).isOpenEmbedding)
      (hcR i) (fun a => hFp _ ⟨c i, hc i, rfl⟩ a) hs ?_ hj (by rw [hj0, Function.comp_apply, hfc0])
    rw [Function.comp_apply, hfc0]
    exact hidx _ ⟨(π i).succ, rfl⟩ (fun h => Fin.succ_ne_zero (π i)
      (hV.injective_centre (h.trans hj₀0))) _ (hidx₁ (π i).succ)
  choose κ a p τ hκ hdet hτ hτr hτo hτb using htube
  -- the smaller discs
  let d : Fin n → ℂ → (Canon.StandardCollar.surface I.genus).carrier :=
    fun i w => c i ((κ i : ℂ) * w)
  have hd : ∀ i, Canon.IsPositiveDiscChart _ (d i) := fun i => by
    simpa [d, div_eq_mul_inv, mul_comm] using (hc i).comp_affine 0 (inv_pos.2 (hκ i))
  have hdd : Pairwise fun i k => Disjoint (range (d i)) (range (d k)) := fun i k hik =>
    (hdisj hik).mono (range_comp_subset_range _ (c i)) (range_comp_subset_range _ (c k))
  have hdR : ∀ i, ∀ v ≠ 0, f (d i v) ∈ R := fun i v hv =>
    hcR i _ (mul_ne_zero (Complex.ofReal_ne_zero.2 (hκ i).ne') hv)
  have hd0 : ∀ i, f (d i 0) = b i := fun i => by simp [d, hfc0]
  have hdb : ∀ i : Fin n, (f ∘ c i) '' closedBall 0 (κ i) = f '' (d i '' closedBall 0 1) ∧
      (f ∘ c i) '' ball 0 (κ i) = f '' (d i '' ball 0 1) := fun i => by
    have hm : ∀ A : Set ℂ, d i '' A = c i '' (κ i • A) := fun A => by
      simp [d, ← Set.image_smul, image_image, Complex.real_smul]
    simp [hm, image_image, smul_unitClosedBall, smul_unitBall (hκ i).ne', abs_of_pos (hκ i)]
  let G : (Canon.StandardCollar.surface I.genus).carrier × Circle → T.carrier :=
    fun x => F (f x.1, x.2⁻¹)
  have hmem : ∀ x, x ∈ (range fun i => d i 0)ᶜ ↔ f x ∈ R := fun x => by
    simp [hR, ← hd0, f.injective.eq_iff]
  have hrim : ∀ i, ∀ w : Circle, d i w ∈ (⋃ j, d j '' ball 0 1)ᶜ := fun i w hw => by
    obtain ⟨j, v, hv, e⟩ := mem_iUnion.1 hw
    rcases eq_or_ne j i with rfl | hji
    · obtain rfl := (hd j).injective e
      exact (mem_ball_zero_iff.1 hv).ne (Circle.norm_coe w)
    · exact disjoint_left.1 (hdd hji) ⟨v, e⟩ ⟨_, rfl⟩
  have hfill := isDehnFillingBy_of_productTube (F := G) (π := f.symm ∘ S.fibreMk)
    (R := (range fun i => d i 0)ᶜ) (c := d)
    (τ := fun i x => τ i (x.1⁻¹, x.2)) (p := fun i => (V (π i).succ).α) (q := fun i => β (π i).succ)
    (a := a) (b := p) (f.symm.continuous.comp S.continuous_fibreMk)
    (hFc.comp ((f.continuous.comp continuous_fst).prodMk continuous_snd.inv).continuousOn
      fun x hx => ⟨(hmem _).1 hx.1, mem_univ _⟩)
    (fun x hx y hy e => by
      have := hFi ⟨(hmem _).1 hx.1, mem_univ _⟩ ⟨(hmem _).1 hy.1, mem_univ _⟩ e
      simpa [Prod.ext_iff] using this)
    (fun x hx u => by simp [G, hFmk _ ((hmem _).1 hx)])
    (fun y hy => by
      obtain ⟨u, hu⟩ := hFs y (by simpa using (hmem _).1 hy)
      exact ⟨u⁻¹, by simpa [G] using hu⟩)
    (fun i => (hd i).isOpenEmbedding) hdd (fun i v hv => (hmem _).2 (hdR i v hv))
    (fun x hx => by
      obtain ⟨i, hi⟩ := not_not.1 hx
      exact ⟨i, hi⟩)
    (fun i => (hτ i).comp ((Homeomorph.inv Circle).prodCongr (Homeomorph.refl _)).isClosedEmbedding)
    (fun i => by
      rw [show (fun x : Canon.SolidTorus => τ i (x.1⁻¹, x.2)) =
        τ i ∘ (Homeomorph.inv Circle).prodCongr (Homeomorph.refl _) from rfl,
        (Homeomorph.surjective _).range_comp, hτr, preimage_comp, f.preimage_symm,
        ← (hdb i).1])
    (fun i x hx => by
      have := hτo i (x.1⁻¹, x.2) hx
      rwa [(hdb i).2, ← f.preimage_symm] at this)
    (fun i t => by
      show τ i (t.1⁻¹, ⟨t.2, _⟩) = _
      rw [hτb]
      simp [G, d, mul_comm])
    hdet (fun i => ⟨a i, -p i, by linear_combination hdet i⟩) hrim
  refine ⟨⟨I.genus, n, fun i => (V (π i).succ).α, fun i => β (π i).succ, d, G,
    fun i x => τ i (x.1⁻¹, x.2), fun i => two_pos.trans_le (hV.2.2.1 (π i)),
    fun i => ⟨a i, -p i, by linear_combination hdet i⟩, hd, hdd, ?_, ?_, hrim, hfill, ?_⟩, rfl,
    rfl, fun i => Prod.ext_iff.1 (hπ i)⟩
  · exact hFc.comp ((f.continuous.comp continuous_fst).prodMk continuous_snd.inv).continuousOn
      fun x hx => ⟨(hmem _).1 hx.1, mem_univ _⟩
  · intro x hx y hy e
    have := hFi ⟨(hmem _).1 hx.1, mem_univ _⟩ ⟨(hmem _).1 hy.1, mem_univ _⟩ e
    simpa [Prod.ext_iff] using this
  · intro e he hav v
    rw [show T.orientation = oT.toOther from rfl]
    refine isTopologicallyOrientationPreservingAt_of_isPositiveAt (ψ := fun a => G (e a.1, a.2)) ?_
    rw [← isPositiveAt_neg_neg, isPositiveAt_neg_iff_inv]
    have := hFp (f ∘ e) ⟨e, he, rfl⟩
      (invTorus ((Canon.solidTorusCoord v).2, (Canon.solidTorusCoord v).1))
      ((hmem _).1 fun ⟨i, hi⟩ => hav i ⟨_, hi.symm⟩)
    simpa [G, Function.comp_def, invTorus] using this

end Export

end
