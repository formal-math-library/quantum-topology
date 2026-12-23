/-
The two sides of a split block and their rims.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.Blocks

/-!
# Sides of a block

Each side of a split block is the cone from the centre of its face on its rim.  Leaving out the
centre from each chain matches the rim inside with the boundary of the face and the rim around
with the base of the cell dual to the face, which is a copy of its link.

## Main definitions and results

* `HandleCalculus.eraseMap`: the map leaving out the centre.
* `HandleCalculus.isPiecewiseAffineBijOn_eraseMap`: it matches the chains.
* `HandleCalculus.isPiecewiseAffineBijOn_eraseMap_lowRim`,
  `HandleCalculus.isPiecewiseAffineBijOn_eraseMap_upRim`: the two rims.
* `HandleCalculus.chainSet_eq_coneOver`, `HandleCalculus.isRadialBase_chainSet`: the cones.
-/

noncomputable section

open Set Function Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines (chainSet chain_weights_unique chainSet_subset_space)

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

section Cone

variable {T : SimplicialComplex ℝ E} {c : Finset E → E} {s : Finset E} {S : Set (Finset E)}

/-- The chain set of faces around `s` is radial from its centre off that centre. -/
theorem isRadialBase_chainSet (hc : IsCentreMap T c) (hs : s ∈ T.faces) (hS : ∀ r ∈ S, s ⊆ r) :
    IsRadialBase (c s) (chainSet T c (S \ {s})) := by
  have hsub : chainSet T c (S \ {s}) ⊆ (upperLink T c hc s).space := by
    rw [space_upperLink hc]
    exact chainSet_mono fun r hr ↦ (hS r hr.1).ssubset_of_ne (Ne.symm hr.2)
  obtain ⟨hn, hray⟩ := isRadialBase_upperLink (hc := hc) hs
  exact ⟨fun h ↦ hn (hsub h), fun b hb b' hb' ↦ hray b (hsub hb) b' (hsub hb')⟩

/-- The chain set of faces around `s` is the cone from its centre on the rest. -/
theorem chainSet_eq_coneOver (hs : s ∈ T.faces) (hsS : s ∈ S)
    (hS : ∀ r ∈ S, s ⊆ r) (hne : (chainSet T c (S \ {s})).Nonempty) :
    chainSet T c S = coneOver (c s) (chainSet T c (S \ {s})) := by
  refine Subset.antisymm (fun y hy ↦ ?_) ?_
  · obtain ⟨C, ⟨hC, hCS⟩, hyC⟩ := mem_iUnion₂.1 hy
    have hsubC : ((C.image c : Finset E) : Set E) ⊆
        insert (c s) ((C.erase s).image c : Finset E) := fun z hz ↦ by
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hz
      rcases eq_or_ne r s with rfl | hne
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ (Finset.mem_image_of_mem c (Finset.mem_erase.2 ⟨hne, hr⟩))
    have hy' := convexHull_mono hsubC hyC
    rcases (C.erase s).eq_empty_or_nonempty with he | he
    · rw [he, Finset.image_empty, Finset.coe_empty, insert_empty_eq, convexHull_singleton,
        mem_singleton_iff] at hy'
      obtain ⟨b, hb⟩ := hne
      simpa [hy'] using add_smul_mem_coneOver (v := c s) hb
        (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
    · rw [convexHull_insert (Finset.coe_nonempty.2 (he.image c)), convexJoin_singleton_left,
        mem_iUnion₂] at hy'
      obtain ⟨b, hb, hyb⟩ := hy'
      rw [segment_eq_image'] at hyb
      obtain ⟨u, hu, rfl⟩ := hyb
      exact add_smul_mem_coneOver (mem_iUnion₂.2 ⟨C.erase s, ⟨hC.mono (Finset.erase_subset s C),
        fun r hr ↦ ⟨hCS (Finset.mem_of_mem_erase hr), Finset.ne_of_mem_erase hr⟩⟩, hb⟩) hu
  · rintro _ ⟨⟨b, u⟩, ⟨hb, hu⟩, rfl⟩
    obtain ⟨C, ⟨hC, hCS⟩, hbC⟩ := mem_iUnion₂.1 hb
    have hchain : IsFaceChain T (insert s C) := by
      refine ⟨(Finset.forall_mem_insert _ _ _).2 ⟨hs, hC.1⟩, fun a ha b hb ↦ ?_⟩
      rcases Finset.mem_insert.1 ha with rfl | ha' <;> rcases Finset.mem_insert.1 hb with rfl | hb'
      · exact .inl subset_rfl
      · exact .inl (hS b (hCS hb').1)
      · exact .inr (hS a (hCS ha').1)
      · exact hC.2 a ha' b hb'
    refine mem_iUnion₂.2 ⟨insert s C, ⟨hchain, ?_⟩, ?_⟩
    · rw [Finset.coe_insert]
      exact insert_subset hsS (hCS.trans sdiff_subset)
    · exact (convex_convexHull ℝ _).add_smul_sub_mem (subset_convexHull ℝ _ (by simp))
        (convexHull_mono
          (Finset.coe_subset.2 (Finset.image_subset_image (Finset.subset_insert _ _)))
          hbC) hu

end Cone

variable {K : SimplicialComplex ℝ E} {c c₁ : Finset E → E} {hc : IsCentreMap K c} {σ : Finset E}

/-- The map of `K₁` that leaves out the centre of `σ` from each chain, linear on chains. -/
def eraseMap (σ : Finset E) (hc₁ : IsCentreMap (derived K c hc) c₁) : E → E :=
  vertexMap (derived (derived K c hc) c₁ hc₁) fun z ↦
    c₁ ((invFunOn c₁ (derived K c hc).faces z).erase (c σ))

variable [FiniteDimensional ℝ E] {R : Set (Finset E)}

/-- Leaving out the centre matches the chains through it with those of the chains it extends. -/
theorem isPiecewiseAffineBijOn_eraseMap (hK : K.faces.Finite)
    (hc₁ : IsCentreMap (derived K c hc) c₁) (hne : ∀ r ∈ R, r.Nonempty)
    (hR : ∀ r ∈ R, r ∈ (derived K c hc).faces →
      c σ ∉ r ∧ insert (c σ) r ∈ (derived K c hc).faces) :
    IsPiecewiseAffineBijOn (eraseMap σ hc₁)
      (chainSet (derived K c hc) c₁ {r | c σ ∈ r ∧ r.erase (c σ) ∈ R})
      (chainSet (derived K c hc) c₁ R) := by
  have himage : ∀ {C : Finset (Finset E)}, IsFaceChain (derived K c hc) C →
      ↑C ⊆ {r : Finset E | c σ ∈ r ∧ r.erase (c σ) ∈ R} →
      IsFaceChain (derived K c hc) (C.image (·.erase (c σ))) := fun hC hCS ↦ by
    refine ⟨?_, ?_⟩ <;> simp only [Finset.forall_mem_image]
    · exact fun r hr ↦ (derived K c hc).down_closed (hC.1 r hr) (Finset.erase_subset _ _)
        (hne _ (hCS hr).2)
    · exact fun r hr q hq ↦ (hC.2 r hr q hq).imp (Finset.erase_subset_erase _)
        (Finset.erase_subset_erase _)
  have hval : ∀ {C : Finset (Finset E)}, IsFaceChain (derived K c hc) C →
      ∀ {l : Finset E → ℝ}, (∀ r ∈ C, 0 ≤ l r) → ∑ r ∈ C, l r = 1 →
      eraseMap σ hc₁ (∑ r ∈ C, l r • c₁ r) = ∑ r ∈ C, l r • c₁ (r.erase (c σ)) := by
    intro C hC l hl hl1
    refine (vertexMap_sum_smul hc₁ (h := fun r ↦ r) (by rwa [Finset.image_id']) hl hl1 _).trans ?_
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [hc₁.injOn.leftInvOn_invFunOn (hC.1 r hr)]
  refine ⟨(isPiecewiseAffineOn_vertexMap (finite_derived (finite_derived hK)) _).mono
    ((isSubdivision_derived hc₁).space_eq.symm ▸ chainSet_subset_space hc₁),
    fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨C, l, hC, hCS, hl, -, hl1, rfl⟩ := exists_weights_of_mem_chainSet hc₁ hx
    rw [hval hC (fun r _ ↦ hl r) hl1]
    exact sum_smul_mem_chainSet (himage hC hCS) (fun r hr ↦ (hCS hr).2) (fun r _ ↦ hl r) hl1
  · obtain ⟨C, l, hC, hCS, hl, hl0, hl1, rfl⟩ := exists_weights_of_mem_chainSet hc₁ hx
    obtain ⟨D, m, hD, hDS, hm, hm0, hm1, rfl⟩ := exists_weights_of_mem_chainSet hc₁ hy
    rw [hval hC (fun r _ ↦ hl r) hl1, hval hD (fun r _ ↦ hm r) hm1] at hxy
    have hinjC : InjOn (fun r : Finset E ↦ r.erase (c σ)) ↑C := fun r hr q hq h ↦ by
      rw [← Finset.insert_erase (hCS hr).1, ← Finset.insert_erase (hCS hq).1,
        show r.erase (c σ) = q.erase (c σ) from h]
    have hinjD : InjOn (fun r : Finset E ↦ r.erase (c σ)) ↑D := fun r hr q hq h ↦ by
      rw [← Finset.insert_erase (hDS hr).1, ← Finset.insert_erase (hDS hq).1,
        show r.erase (c σ) = q.erase (c σ) from h]
    -- the weights of the shortened chains, carried back
    let push : Finset (Finset E) → (Finset E → ℝ) → Finset E → ℝ := fun C l a ↦
      if a ∈ C.image (·.erase (c σ)) then l (insert (c σ) a) else 0
    have hpush : ∀ {C : Finset (Finset E)} (l : Finset E → ℝ),
        ↑C ⊆ {r : Finset E | c σ ∈ r ∧ r.erase (c σ) ∈ R} →
          ∀ r ∈ C, push C l (r.erase (c σ)) = l r :=
      fun l hCS r hr ↦ by
        simp only [push, Finset.mem_image_of_mem (·.erase (c σ)) hr, if_true,
          Finset.insert_erase (hCS hr).1]
    have huniq : push C l = push D m := by
      refine chain_weights_unique hc₁ (himage hC hCS) (himage hD hDS) (fun a ↦ ?_) (fun a ↦ ?_)
        (fun a ha ↦ if_neg ha) (fun a ha ↦ if_neg ha) ?_ ?_ ?_
      · simp only [push]; split_ifs <;> simp [hl]
      · simp only [push]; split_ifs <;> simp [hm]
      · rw [Finset.sum_image hinjC, Finset.sum_congr rfl (hpush l hCS), hl1]
      · rw [Finset.sum_image hinjD, Finset.sum_congr rfl (hpush m hDS), hm1]
      · rw [Finset.sum_image hinjC, Finset.sum_image hinjD,
          Finset.sum_congr rfl fun r hr ↦ by rw [hpush l hCS r hr],
          Finset.sum_congr (s₁ := D) rfl fun r hr ↦ by rw [hpush m hDS r hr]]
        exact hxy
    have hlm : ∀ r ∈ C ∪ D, l r = m r := fun r hr ↦ by
      have hr' : c σ ∈ r ∧ r.erase (c σ) ∈ R :=
        (Finset.mem_union.1 hr).elim (fun h ↦ hCS h) (fun h ↦ hDS h)
      have hout : ∀ {C : Finset (Finset E)} (l : Finset E → ℝ), (∀ q ∉ C, l q = 0) →
          push C l (r.erase (c σ)) = l r := fun {C} l hl0 ↦ by
        simp only [push, Finset.insert_erase hr'.1]
        split_ifs with h
        · rfl
        · exact (hl0 r fun h' ↦ h (Finset.mem_image_of_mem _ h')).symm
      rw [← hout l hl0, ← hout m hm0, huniq]
    rw [Finset.sum_subset (s₁ := C) (s₂ := C ∪ D) Finset.subset_union_left
        fun r _ hr ↦ by rw [hl0 r hr, zero_smul],
      Finset.sum_subset (s₁ := D) (s₂ := C ∪ D) Finset.subset_union_right
        fun r _ hr ↦ by rw [hm0 r hr, zero_smul]]
    exact Finset.sum_congr rfl fun r hr ↦ by rw [hlm r hr]
  · obtain ⟨C, l, hC, hCR, hl, -, hl1, rfl⟩ := exists_weights_of_mem_chainSet hc₁ hy
    have hins : ∀ r ∈ C, c σ ∉ r := fun r hr ↦ (hR r (hCR hr) (hC.1 r hr)).1
    have hinj : InjOn (insert (c σ) : Finset E → Finset E) ↑C := fun r hr q hq h ↦ by
      rw [← Finset.erase_insert (hins r hr), h, Finset.erase_insert (hins q hq)]
    have hC' : IsFaceChain (derived K c hc) (C.image (insert (c σ))) := by
      refine ⟨?_, ?_⟩ <;> simp only [Finset.forall_mem_image]
      · exact fun r hr ↦ (hR r (hCR hr) (hC.1 r hr)).2
      · exact fun r hr q hq ↦ (hC.2 r hr q hq).imp (Finset.insert_subset_insert _)
          (Finset.insert_subset_insert _)
    have hsum : ∑ r ∈ C.image (insert (c σ)), l (r.erase (c σ)) = 1 := by
      rw [Finset.sum_image hinj, ← hl1]
      exact Finset.sum_congr rfl fun r hr ↦ by rw [Finset.erase_insert (hins r hr)]
    refine ⟨∑ r ∈ C.image (insert (c σ)), l (r.erase (c σ)) • c₁ r,
      sum_smul_mem_chainSet (h := fun r ↦ r) (S := {r | c σ ∈ r ∧ r.erase (c σ) ∈ R})
        (by rwa [Finset.image_id']) (fun r hr ↦ ?_) (fun r _ ↦ hl _) hsum, ?_⟩
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hr
      exact ⟨Finset.mem_insert_self _ _, by rw [Finset.erase_insert (hins q hq)]; exact hCR hq⟩
    · rw [hval hC' (fun r _ ↦ hl _) hsum, Finset.sum_image hinj]
      exact Finset.sum_congr rfl fun r hr ↦ by rw [Finset.erase_insert (hins r hr)]

variable (hσ : σ ∈ K.faces) (hK : K.faces.Finite)
include hσ hK

/-- The rim inside is a copy of the boundary of the face. -/
theorem isPiecewiseAffineBijOn_eraseMap_lowRim (hc₁ : IsCentreMap (derived K c hc) c₁) :
    IsPiecewiseAffineBijOn (eraseMap σ hc₁)
      (chainSet (derived K c hc) c₁ (lowChains K c σ \ {{c σ}}))
      (⋃ τ ∈ {τ ∈ K.faces | τ ⊂ σ}, convexHull ℝ (τ : Set E)) := by
  have h := isPiecewiseAffineBijOn_eraseMap (σ := σ) hK hc₁
    (R := {r | r.Nonempty ∧ ∀ τ ∈ K.faces, c τ ∈ r → τ ⊂ σ}) (fun r hr ↦ hr.1) fun r hr hrK ↦ ?_
  · rw [show (⋃ τ ∈ {τ ∈ K.faces | τ ⊂ σ}, convexHull ℝ (τ : Set E)) =
      chainSet (derived K c hc) c₁ {r | r.Nonempty ∧ ∀ τ ∈ K.faces, c τ ∈ r → τ ⊂ σ} from ?_]
    · rwa [chainSet_congr (S := lowChains K c σ \ {{c σ}})
        (S' := {r | c σ ∈ r ∧ r.erase (c σ) ∈
          {r | r.Nonempty ∧ ∀ τ ∈ K.faces, c τ ∈ r → τ ⊂ σ}}) fun r hr ↦ ?_]
      refine ⟨fun ⟨hl, hne⟩ ↦ ⟨hl.1, ?_, fun τ hτ hτr ↦ ?_⟩, fun ⟨hσr, hne, hlt⟩ ↦ ?_⟩
      · obtain ⟨z, hz, hzσ⟩ := (ne_singleton_iff hl.1).1 hne
        exact ⟨z, Finset.mem_erase.2 ⟨hzσ, hz⟩⟩
      · obtain ⟨hne', hτr⟩ := Finset.mem_erase.1 hτr
        exact (hl.2 τ hτ hτr).ssubset_of_ne fun h ↦ hne' (by rw [h])
      · refine ⟨⟨hσr, fun τ hτ hτr ↦ ?_⟩, fun h ↦ ?_⟩
        · rcases eq_or_ne (c τ) (c σ) with he | he
          · rw [hc.injOn hτ hσ he]
          · exact (hlt τ hτ (Finset.mem_erase.2 ⟨he, hτr⟩)).subset
        · rw [mem_singleton_iff.1 h] at hne
          simp at hne
    · rw [show (⋃ τ ∈ {τ ∈ K.faces | τ ⊂ σ}, convexHull ℝ (τ : Set E)) =
        chainSet K c {τ | τ ⊂ σ} from (chainSet_eq_biUnion (S := {τ | τ ⊂ σ}) hc
          fun r hr q hq _ ↦ hq.trans_ssubset hr).symm, chainSet_eq_chainSet_derived hc hc₁]
      exact chainSet_congr fun r hr ↦
        ⟨fun h ↦ ⟨(derived K c hc).nonempty_of_mem_faces hr, h⟩, And.right⟩
  · obtain ⟨C, hC, hCne, rfl⟩ := mem_derived.1 hrK
    refine ⟨fun h ↦ (hr.2 σ hσ h).ne rfl, mem_derived.2 ⟨insert σ C,
      ⟨(Finset.forall_mem_insert _ _ _).2 ⟨hσ, hC.1⟩, fun a ha b hb ↦ ?_⟩,
      Finset.insert_nonempty _ _, Finset.image_insert ..⟩⟩
    rcases Finset.mem_insert.1 ha with ha' | ha' <;> rcases Finset.mem_insert.1 hb with hb' | hb'
    · exact .inl (ha'.trans hb'.symm).le
    · exact .inr (ha' ▸ (hr.2 b (hC.1 b hb') (Finset.mem_image_of_mem c hb')).subset)
    · exact .inl (hb' ▸ (hr.2 a (hC.1 a ha') (Finset.mem_image_of_mem c ha')).subset)
    · exact hC.2 a ha' b hb'

/-- The rim around is a copy of the base of the cell dual to the face. -/
theorem isPiecewiseAffineBijOn_eraseMap_upRim (hc₁ : IsCentreMap (derived K c hc) c₁) :
    IsPiecewiseAffineBijOn (eraseMap σ hc₁)
      (chainSet (derived K c hc) c₁ (upChains K c σ \ {{c σ}}))
      (upperLink K c hc σ).space := by
  have h := isPiecewiseAffineBijOn_eraseMap (σ := σ) hK hc₁
    (R := {r | r.Nonempty ∧ ∀ τ ∈ K.faces, c τ ∈ r → σ ⊂ τ}) (fun r hr ↦ hr.1) fun r hr hrK ↦ ?_
  · rw [show (upperLink K c hc σ).space =
      chainSet (derived K c hc) c₁ {r | r.Nonempty ∧ ∀ τ ∈ K.faces, c τ ∈ r → σ ⊂ τ} from ?_]
    · rwa [chainSet_congr (S := upChains K c σ \ {{c σ}})
        (S' := {r | c σ ∈ r ∧ r.erase (c σ) ∈
          {r | r.Nonempty ∧ ∀ τ ∈ K.faces, c τ ∈ r → σ ⊂ τ}}) fun r hr ↦ ?_]
      refine ⟨fun ⟨hl, hne⟩ ↦ ⟨hl.1, ?_, fun τ hτ hτr ↦ ?_⟩, fun ⟨hσr, hne, hlt⟩ ↦ ?_⟩
      · obtain ⟨z, hz, hzσ⟩ := (ne_singleton_iff hl.1).1 hne
        exact ⟨z, Finset.mem_erase.2 ⟨hzσ, hz⟩⟩
      · obtain ⟨hne', hτr⟩ := Finset.mem_erase.1 hτr
        exact (hl.2 τ hτ hτr).ssubset_of_ne fun h ↦ hne' (by rw [h])
      · refine ⟨⟨hσr, fun τ hτ hτr ↦ ?_⟩, fun h ↦ ?_⟩
        · rcases eq_or_ne (c τ) (c σ) with he | he
          · rw [hc.injOn hτ hσ he]
          · exact (hlt τ hτ (Finset.mem_erase.2 ⟨he, hτr⟩)).subset
        · rw [mem_singleton_iff.1 h] at hne
          simp at hne
    · rw [space_upperLink hc, chainSet_eq_chainSet_derived hc hc₁]
      exact chainSet_congr fun r hr ↦
        ⟨fun h ↦ ⟨(derived K c hc).nonempty_of_mem_faces hr, h⟩, And.right⟩
  · obtain ⟨C, hC, hCne, rfl⟩ := mem_derived.1 hrK
    refine ⟨fun h ↦ (hr.2 σ hσ h).ne rfl, mem_derived.2 ⟨insert σ C,
      ⟨(Finset.forall_mem_insert _ _ _).2 ⟨hσ, hC.1⟩, fun a ha b hb ↦ ?_⟩,
      Finset.insert_nonempty _ _, Finset.image_insert ..⟩⟩
    rcases Finset.mem_insert.1 ha with ha' | ha' <;> rcases Finset.mem_insert.1 hb with hb' | hb'
    · exact .inl (ha'.trans hb'.symm).le
    · exact .inl (ha' ▸ (hr.2 b (hC.1 b hb') (Finset.mem_image_of_mem c hb')).subset)
    · exact .inr (hb' ▸ (hr.2 a (hC.1 a ha') (Finset.mem_image_of_mem c ha')).subset)
    · exact hC.2 a ha' b hb'

end HandleCalculus
