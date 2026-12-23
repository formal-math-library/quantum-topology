/-
Every bordism has collars.
-/
import Canon.Lemmas.DefectTQFT.Bord.CollarGerm
import Canon.Lemmas.FieldTheoryResults.RTDefect.EndPrisms

/-!
# Every bordism has collars

A bordism is isomorphic, relative to its ends, to itself with a cylinder attached to each end.  The
halves of the cylinders at the ends are collars there.

## Main results

* `DefectTQFT.StratifiedComplex.IsProduct.keepsAt`: the product in a complex keeps the strata.
* `DefectTQFT.DefectBordism.nonempty_collars`: every bordism has collars.
-/

open Set Topology Filter FieldTheoryResults.RTDefect

noncomputable section

universe u

namespace DefectTQFT

open StratifiedComplex Prebordism

namespace StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {M : StratifiedComplex L (c + 1)} {J : Set ℝ}
  {κ : ℤˣ}

/-- The map of a product into a complex that presents it keeps the strata. -/
theorem IsProduct.keepsAt {K : StratifiedComplex L c} {i o : ℕ → ℕ} {g : ℕ → (ℕ → ℝ) × ℝ}
    {a b β : ℝ} (h : IsProduct M K i o g a b) (hJ : ∀ t : J, 0 ≤ ((κ : ℤ) : ℝ) * (t : ℝ))
    {f : M.Space × J → K.Space} (hf : ∀ q, evalAt K g (f q) = (q.1.1, (q.2 : ℝ) + β))
    (q : M.Space × J) : (Collar.coordinates M hJ).KeepsAt K.coordinates f q := by
  classical
  have hc : Continuous (evalAt K g) := continuous_finsetSum _ fun v _ =>
    ((continuous_apply v).comp continuous_subtype_val).smul continuous_const
  have hfc : Continuous f := by
    rw [(hc.isClosedEmbedding h.injective).isEmbedding.isInducing.continuous_iff,
      show evalAt K g ∘ f = _ from funext hf]
    exact (continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_subtype_val.comp continuous_snd).add continuous_const)
  obtain ⟨A, hA⟩ := M.exists_affine_prodCoordinates_symm ((κ : ℤ) : ℝ) β
  have hA' (q : M.Space × J) : A ((Collar.coordinates M hJ).val q) = evalAt K g (f q) := by
    rw [val_prodCoordinates, hA, ← mul_assoc, Collar.sign_mul_sign, one_mul, hf]
  let B (t : Finset ℕ) : (ℕ → ℝ) →ᵃ[ℝ] (ℕ → ℝ) :=
    if ht : t ∈ K.faces then (exists_affine_inverse h.injective ht).choose.comp A else 0
  refine ⟨.of_forall fun _ => hfc.continuousAt, ⟨univ, univ_mem, K.vertexFinset.powerset.image B,
    fun y _ => ⟨B (K.support (f y).1), Finset.mem_image_of_mem _ (Finset.mem_powerset.2
      (Finset.filter_subset _ _)), ?_⟩⟩, .of_forall fun y => h.labelAt_eq _ _ (by rw [hf]),
    univ, univ_mem, fun k s t hs ht p hk hp hv hv' => ?_⟩
  · have ht : K.support (f y).1 ∈ K.faces := (f y).2.2.2.1
    simp only [B, dif_pos ht, AffineMap.comp_apply, hA']
    exact ((exists_affine_inverse h.injective ht).choose_spec (f y) subset_rfl).symm
  obtain ⟨-, hps, hpt, σ, hσ, hσc⟩ := hp.vertex ⟨0, hk⟩
  have htT : K.IsTop t := ⟨σ, by
    rw [← support_eq_of_iff _ hpt]
    exact (h.labelAt_eq _ _ (by rw [hf])).trans hσ, by omega⟩
  have htK := subset_vertexFinset htT.mem_faces
  obtain ⟨u, k, huk, rfl, rfl, huT, huM, hpu⟩ := exists_of_isFrame hk hs hp
  rw [Collar.vol_coordinates huk huM hs hpu] at hv ⊢
  have hpt' (a) : K.support (f (p a)).1 ⊆ t := (support_eq_of_iff _ (hp.vertex a).2.2.1).le
  have hfp (a) : ((p a).1.1, ((p a).2 : ℝ) + β) = ∑ v ∈ t, (f (p a)).1 v • g v := by
    rw [← hf, evalAt_eq_sum K g _ htK (hpt' a)]
  obtain ⟨u', hu', hgu, hpos⟩ := h.frame_pos t k ht htT
  obtain rfl : u = u' := Finset.eq_of_subset_of_card_le (fun v hv => by
    by_contra hvu
    have h1 := (hps v).2 (Finset.mem_insert_of_mem hv)
    rw [val_prodCoordinates, Function.update_of_ne (lt_nextVertex (huM hv)).ne] at h1
    refine h1 ((congrFun (congrArg Prod.fst (hfp ⟨0, hk⟩)) v).trans ?_)
    simp only [Prod.fst_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun w hw => by simp [hgu w hw v hvu]) (hu'.trans huk.symm).le
  have hdet : prodDet u huk (fun a => prodVal (p a)) =
      frameDet t ht (fun a => (f (p a)).1) * (productFrame g t ht u hu').det := by
    have h1 := prodDet_of_height huk (y := fun a => (p a).1.1) (t := fun a => ((p a).2 : ℝ))
      (α := 1) (β := β) (fun a => sum_eq_one M (p a).1 huM (hpu a)) fun a => by rw [one_mul]
    rw [one_mul] at h1
    refine h1.symm.trans ?_
    simp only [hfp]
    rw [prodDet, frameDet, ← Matrix.det_mul]
    congr 1
    ext a b
    have key (x : ℕ → ℝ) : ∑ v ∈ t, x v = ∑ j, x (t.orderEmbOfFin ht j) := by
      conv_lhs => rw [← Finset.map_orderEmbOfFin_univ t ht, Finset.sum_map]
      rfl
    refine Fin.lastCases ?_ (fun l => ?_) b
    · simp [Matrix.mul_apply, productFrame, Prod.snd_sum, key]
    · simp [Matrix.mul_apply, productFrame, Prod.fst_sum, key]
  rw [hdet]
  refine lt_of_lt_of_eq (mul_pos hpos (mul_self_pos.2 (Coordinates.vol_ne_zero_iff.1 hv'))) ?_
  change _ = _ * (((K.orient t : ℤ) : ℝ) * frameDet t ht fun a => (f (p a)).1)
  simp only [coordinates, Function.comp_apply]
  ring

/-- The half of a product at an end of a complex is a collar there if near the end there is nothing
else. -/
def collarPrism {n : ℕ} {D : DefectData.{u} n} {M : StratifiedComplex D.Label 1}
    {P : StratifiedComplex D.Label 0} {r f : ℕ → ℕ} (hr : StrictMono r)
    (hsub : Sub ((prism M).map r) P) {e : ℕ} (he : e = 0 ∨ e = 2)
    (hstar : ∀ s ∈ P.faces, ∀ v ∈ M.vertices, r (3 * v + e) ∈ s → s ∈ ((prism M).map r).faces)
    (hJ : ∀ t : J, 0 ≤ ((κ : ℤ) : ℝ) * (t : ℝ))
    (hJe : ∀ t, t ∈ J ↔ t + e ∈ Icc (0 : ℝ) 2 ∧ |t| < 1)
    (hzero : ∀ q, (q.2 : ℝ) = e → (prismMap hr hsub q).1 = markPoint f M.vertexFinset q.1.1) :
    Collar M J P f :=
  let σ (t : J) : Icc (0 : ℝ) 2 := ⟨t + e, ((hJe t).1 t.2).1⟩
  have hσ : IsEmbedding σ := .of_comp (by fun_prop) continuous_subtype_val
    ((Homeomorph.addRight (e : ℝ)).isEmbedding.comp .subtypeVal)
  have hval (q : M.Space × J) : evalAt (prism M) (prismPlace 0 2)
      ((prismSpace M).symm (Prod.map id σ q)) = (q.1.1, (q.2 : ℝ) + e) := by
    have h := (prismSpace M).apply_symm_apply (Prod.map id σ q)
    exact Prod.ext (congrArg (fun p : M.Space × Icc (0 : ℝ) 2 => p.1.1) h)
      (congrArg (fun p : M.Space × Icc (0 : ℝ) 2 => (p.2 : ℝ)) h)
  .ofKeepsAt (f := prismMap hr hsub ∘ Prod.map id σ) hJ
    ⟨(isClosedEmbedding_prismMap hr hsub).isEmbedding.comp (IsEmbedding.id.prodMap hσ), by
      rw [range_comp, show range (Prod.map (id : M.Space → M.Space) σ) =
        {q | |(q.2 : ℝ) - e| < 1} from ext fun q => ⟨?_, fun h => ?_⟩]
      · exact isOpen_image_prismMap hr hsub he hstar
          (isOpen_lt ((by fun_prop : Continuous fun q : M.Space × Icc (0 : ℝ) 2 =>
            |(q.2 : ℝ) - e|)) continuous_const) fun q hq => hq
      · rintro ⟨q, rfl⟩
        simpa [σ] using ((hJe q.2).1 q.2.2).2
      · exact ⟨(q.1, ⟨q.2 - e, (hJe _).2 ⟨by simp, h⟩⟩), Prod.ext rfl
          (Subtype.ext (sub_add_cancel _ _))⟩⟩
    (fun q => by
      obtain ⟨i, hi⟩ := exists_iso_map (prism M) (f := r) hr.injective.injOn
      refine (((Coordinates.keepsAt_of_val_eq (f := hsub.point) (.of_forall fun y =>
        ⟨rfl, hsub.labelAt_point y⟩) fun y s σ hs hσ hc => hsub.orient_eq s ⟨σ, ?_, by omega⟩).comp
          (i.keepsAt _)).comp ((isProduct_prism two_pos).keepsAt hJ hval q)).congr
            (.of_forall fun q => Subtype.ext (hi _).symm)
      exact (congrArg _ (support_eq_of_iff y hs)).symm.trans hσ)
    (fun q => by
      let a : (ℕ → ℝ) →ᵃ[ℝ] (ℕ → ℝ) × ℝ := (∑ v ∈ (prism M).vertexFinset,
        (LinearMap.proj (r v) : (ℕ → ℝ) →ₗ[ℝ] ℝ).smulRight (prismPlace 0 2 v)).toAffineMap +
          AffineMap.const ℝ (ℕ → ℝ) ((0 : ℕ → ℝ), -(e : ℝ))
      refine PL.isAffineSelectionAt_of_eventually_eq_affine a (.of_forall fun q => ?_)
      have h : ∑ v ∈ (prism M).vertexFinset, (prismMap hr hsub (Prod.map id σ q)).1 (r v) •
          prismPlace 0 2 v = (q.1.1, (q.2 : ℝ) + e) := (hval q).symm ▸ Finset.sum_congr rfl
        fun v hv => congrArg (· • prismPlace 0 2 v) (markPoint_apply hr.injective.injOn hv _)
      simp [a, h, prodVal])
    fun q hq => by
      refine (hzero (q.1, σ q.2) ?_)
      simp [σ, hq]

end StratifiedComplex

namespace DefectBordism

variable {n : ℕ} {D : DefectData.{u} n} {M N : DefectObj D}

/-- **Existence of collars**: the ends of every bordism have disjoint collars. -/
theorem nonempty_collars (W : DefectBordism M N) : Nonempty W.Collars := by
  have hJ₁ (t : Ico (0 : ℝ) 1) : 0 ≤ (((1 : ℤˣ) : ℤ) : ℝ) * (t : ℝ) := by simpa using t.2.1
  have hJ₂ (t : Ioc (-1 : ℝ) 0) : 0 ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * (t : ℝ) := by simpa using t.2.2
  let γ : Collar M.complex (Ico 0 1) W.collaredBordism.complex W.collaredBordism.inMap :=
    collarPrism strictMono_nine (sub_inPrism W) (Or.inl rfl)
      (fun _ hs _ _ hv => star_inPrism W hs hv) hJ₁ (fun t => ⟨fun h => ⟨by
        constructor <;> simp <;> linarith [h.1, h.2], abs_lt.2 ⟨by linarith [h.1], h.2⟩⟩, fun h =>
          ⟨by simpa using h.1.1, (abs_lt.1 h.2).2⟩⟩) fun ⟨x, t⟩ ht => by
      obtain rfl : t = ⟨0, by norm_num⟩ := Subtype.ext (by simpa using ht)
      exact inPrism_zero W x
  let γ' : Collar N.complex (Ioc (-1) 0) W.collaredBordism.complex W.collaredBordism.outMap :=
    collarPrism strictMono_three_add_two (sub_outPrism W) (Or.inr rfl)
      (fun _ hs _ _ hv => star_outPrism W hs hv) hJ₂ (fun t => ⟨fun h => ⟨by
        constructor <;> simp <;> linarith [h.1, h.2], abs_lt.2 ⟨h.1, by linarith [h.2]⟩⟩, fun h =>
          ⟨(abs_lt.1 h.2).1, by simpa using h.1.2⟩⟩) fun ⟨x, t⟩ ht => by
      obtain rfl : t = ⟨2, by norm_num⟩ := Subtype.ext (by simpa using ht)
      exact outPrism_two W x
  obtain ⟨e, he, he'⟩ := isoRelEnds_collared W
  refine ⟨γ.mapIso hJ₁ e he, γ'.mapIso hJ₂ e he', ?_⟩
  refine disjoint_left.2 ?_
  rintro _ ⟨q, rfl⟩ ⟨q', hq'⟩
  exact inPrism_ne_outPrism W _ _ (e.toHomeomorph.injective hq').symm

end DefectBordism

end DefectTQFT

end
