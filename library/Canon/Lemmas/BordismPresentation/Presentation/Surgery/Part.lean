/-
Parts of a bordism between two levels of a function.
-/
import Canon.Lemmas.BordismPresentation.Generation.Morse.Decomposition
import Canon.Bordism.Ends
import Canon.Lemmas.Bordism.CollarGerm

/-!
# Parts of a bordism between two levels

A bordism `V` with a map `j` into a bordism `W` is the part of `W` between the levels `c < d` of
a function `f` when `j` is a smooth embedding onto the points with values in `[c, d]` which
preserves orientation and along which `f` is `c` plus, respectively `d` minus, the collar
coordinate at the two ends.

## Main definitions

* `BordismPresentation.IsPart W f c d V j`.

## Main results

* `BordismPresentation.IsPart.isMorseFunctionOn`: a Morse function restricts to a Morse function
  on a part, with the critical points of the part.
* `BordismPresentation.IsPart.comp`: a part of a part is a part.
* `BordismPresentation.IsPart.congr`: a part is a part of every function with the same levels.
* `BordismPresentation.IsPart.diffeomorph_comp`: parts are carried along diffeomorphisms.
* `BordismPresentation.IsMorseFunctionOn.isPart_id`: a bordism is the part between its ends.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter BordismB

noncomputable section

namespace BordismPresentation

variable {m : ℕ} {M N A B : ClosedOrientedManifold m}

/-- `V`, mapped by `j` into `W`, is the part of `W` between the levels `c < d` of `f`: the map
is an injective smooth map with smooth inverse onto the points with values in `[c, d]`, an
orientation preserving local diffeomorphism off the boundary, and near the two ends `f` is `c`
plus and `d` minus the collar coordinate. -/
structure IsPart (W : BordismB M N) (f : W.carrier → ℝ) (c d : ℝ) (V : BordismB A B)
    (j : V.carrier → W.carrier) : Prop where
  /-- The two levels are distinct and in order. -/
  lt : c < d
  /-- The map is smooth. -/
  contMDiff : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j
  /-- The map is injective. -/
  injective : Injective j
  /-- The inverse of the map is smooth on the image. -/
  contMDiffOn_invFun : ∀ [Nonempty V.carrier],
    ContMDiffOn (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (invFun j) (range j)
  /-- Off the boundary the map is a local diffeomorphism. -/
  isLocalDiffeomorphAt : ∀ v, v ∉ (𝓡∂ (m + 1)).boundary V.carrier →
    IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j v
  /-- Off the boundary the map preserves orientation. -/
  preservesAt : ∀ v, v ∉ (𝓡∂ (m + 1)).boundary V.carrier →
    V.orientation.PreservesAt W.orientation j v
  /-- The image consists of the points with values between the levels. -/
  range_eq : range j = f ⁻¹' Icc c d
  /-- Near the incoming end the function is `c` plus the collar coordinate. -/
  inCollar : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × A.carrier, p.1.1 0 < ε →
    f (j (V.inCollar p)) = c + p.1.1 0
  /-- Near the outgoing end the function is `d` minus the collar coordinate. -/
  outCollar : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × B.carrier, p.1.1 0 < ε →
    f (j (V.outCollar p)) = d - p.1.1 0
  /-- Off the boundary the values lie strictly between the levels. -/
  mem_Ioo : ∀ v, v ∉ (𝓡∂ (m + 1)).boundary V.carrier → f (j v) ∈ Ioo c d

namespace IsPart

variable {W : BordismB M N} {f : W.carrier → ℝ} {c d : ℝ} {V : BordismB A B}
  {j : V.carrier → W.carrier}

/-- The values on a part lie between its levels. -/
theorem apply_mem_Icc (h : IsPart W f c d V j) (v : V.carrier) : f (j v) ∈ Icc c d := by
  have h1 : j v ∈ f ⁻¹' Icc c d := h.range_eq ▸ mem_range_self v
  exact h1

/-- The incoming end of a part lies on the lower level. -/
theorem apply_inEnd (h : IsPart W f c d V j) (x : A.carrier) : f (j (V.inEnd x)) = c := by
  obtain ⟨ε, hε, he⟩ := h.inCollar
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
  have h1 := he (Manifold.halfLineMk 0, x) (by rw [h0]; exact hε)
  rw [h0, add_zero] at h1
  exact h1

/-- The outgoing end of a part lies on the upper level. -/
theorem apply_outEnd (h : IsPart W f c d V j) (y : B.carrier) : f (j (V.outEnd y)) = d := by
  obtain ⟨ε, hε, he⟩ := h.outCollar
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
  have h1 := he (Manifold.halfLineMk 0, y) (by rw [h0]; exact hε)
  rw [h0, sub_zero] at h1
  exact h1

/-- A point of a part is on its boundary exactly when its value is one of the levels. -/
theorem mem_boundary_iff (h : IsPart W f c d V j) (v : V.carrier) :
    v ∈ (𝓡∂ (m + 1)).boundary V.carrier ↔ f (j v) = c ∨ f (j v) = d := by
  constructor
  · intro hv
    rw [V.boundary_eq] at hv
    rcases hv with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · obtain ⟨ε, hε, he⟩ := h.inCollar
      left
      rw [he p (by rw [show p.1.1 0 = 0 from hp]; exact hε), show p.1.1 0 = 0 from hp, add_zero]
    · obtain ⟨ε, hε, he⟩ := h.outCollar
      right
      rw [he p (by rw [show p.1.1 0 = 0 from hp]; exact hε), show p.1.1 0 = 0 from hp, sub_zero]
  · intro hv
    by_contra hb
    obtain ⟨h1, h2⟩ := h.mem_Ioo v hb
    rcases hv with hv | hv
    · exact h1.ne' hv
    · exact h2.ne hv

/-- A point of a part on the lower level is a point of the incoming end. -/
theorem exists_inEnd_eq (h : IsPart W f c d V j) {v : V.carrier} (hv : f (j v) = c) :
    ∃ x, V.inEnd x = v := by
  have hb := (h.mem_boundary_iff v).2 (Or.inl hv)
  rw [V.boundary_eq] at hb
  rcases hb with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · exact ⟨p.2, congrArg V.inCollar (Prod.ext (Manifold.halfLine_ext
      ((Manifold.halfLineCoord_mk_of_nonneg le_rfl).trans hp.symm)) rfl)⟩
  · obtain ⟨ε, hε, he⟩ := h.outCollar
    rw [he p (by rw [show p.1.1 0 = 0 from hp]; exact hε), show p.1.1 0 = 0 from hp,
      sub_zero] at hv
    exact absurd hv h.lt.ne'

/-- A point of a part on the upper level is a point of the outgoing end. -/
theorem exists_outEnd_eq (h : IsPart W f c d V j) {v : V.carrier} (hv : f (j v) = d) :
    ∃ y, V.outEnd y = v := by
  have hb := (h.mem_boundary_iff v).2 (Or.inr hv)
  rw [V.boundary_eq] at hb
  rcases hb with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · obtain ⟨ε, hε, he⟩ := h.inCollar
    rw [he p (by rw [show p.1.1 0 = 0 from hp]; exact hε), show p.1.1 0 = 0 from hp,
      add_zero] at hv
    exact absurd hv h.lt.ne
  · exact ⟨p.2, congrArg V.outCollar (Prod.ext (Manifold.halfLine_ext
      ((Manifold.halfLineCoord_mk_of_nonneg le_rfl).trans hp.symm)) rfl)⟩

/-- **A Morse function restricts to a part.**  Its critical points there are those of the
function which lie in the part. -/
theorem isMorseFunctionOn (h : IsPart W f c d V j) {a b : ℝ}
    (hf : IsMorseFunctionOn W f a b) :
    IsMorseFunctionOn V (f ∘ j) c d ∧
      {v | Manifold.IsCriticalPoint (𝓡∂ (m + 1)) (f ∘ j) v} =
        j ⁻¹' {x | Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x} :=
  hf.comp h.lt h.contMDiff h.isLocalDiffeomorphAt h.inCollar h.outCollar h.mem_Ioo

/-- The image of the critical points of the restriction of a Morse function to a part consists
of the critical points with values between the levels. -/
theorem image_criticalPoints (h : IsPart W f c d V j) {a b : ℝ}
    (hf : IsMorseFunctionOn W f a b) :
    j '' {v | Manifold.IsCriticalPoint (𝓡∂ (m + 1)) (f ∘ j) v} =
      {x | Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x ∧ f x ∈ Icc c d} := by
  rw [(h.isMorseFunctionOn hf).2, image_preimage_eq_inter_range, h.range_eq]
  rfl

/-- **A part of a part is a part.** -/
theorem comp {A' B' : ClosedOrientedManifold m} {V' : BordismB A' B'}
    {j' : V'.carrier → V.carrier} {c' d' : ℝ} (h : IsPart W f c d V j)
    (h' : IsPart V (f ∘ j) c' d' V' j') (hc : c ≤ c') (hd : d' ≤ d) :
    IsPart W f c' d' V' (j ∘ j') := by
  have hint : ∀ w, w ∉ (𝓡∂ (m + 1)).boundary V'.carrier →
      j' w ∉ (𝓡∂ (m + 1)).boundary V.carrier := fun w hw hb => by
    obtain ⟨h1, h2⟩ := h'.mem_Ioo w hw
    rcases (h.mem_boundary_iff _).1 hb with he | he
    · exact (hc.trans_lt h1).ne' he
    · exact (h2.trans_le hd).ne he
  refine ⟨h'.lt, h.contMDiff.comp h'.contMDiff, h.injective.comp h'.injective, fun [_] => ?_,
    fun w hw => IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) W.carrier (h'.isLocalDiffeomorphAt w hw)
      (h.isLocalDiffeomorphAt _ (hint w hw)), fun w hw => ?_, ?_, h'.inCollar, h'.outCollar,
    h'.mem_Ioo⟩
  · have : Nonempty V.carrier := Nonempty.map j' ‹_›
    have hmaps : MapsTo (invFun j) (range (j ∘ j')) (range j') := by
      rintro _ ⟨w, rfl⟩
      exact ⟨w, (leftInverse_invFun h.injective (j' w)).symm⟩
    refine (h'.contMDiffOn_invFun.comp
      (h.contMDiffOn_invFun.mono (range_comp_subset_range j' j)) hmaps).congr ?_
    rintro _ ⟨w, rfl⟩
    rw [leftInverse_invFun (h.injective.comp h'.injective) w, comp_apply, comp_apply,
      leftInverse_invFun h.injective, leftInverse_invFun h'.injective]
  · exact Manifold.Orientation.PreservesAt.comp (h.preservesAt _ (hint w hw))
      (h'.preservesAt w hw) ((h.contMDiff _).mdifferentiableAt (by simp))
      ((h'.contMDiff w).mdifferentiableAt (by simp))
  · rw [range_comp, h'.range_eq, preimage_comp, image_preimage_eq_inter_range, h.range_eq,
      inter_eq_left]
    exact preimage_mono (Icc_subset_Icc hc hd)

/-- **Parts depend only on the levels.**  A part of `f` is a part of every function with the
same points between the levels, values strictly between the levels at the points where `f` has
such values, and equal to `f` near the two levels. -/
theorem congr (h : IsPart W f c d V j) {g : W.carrier → ℝ}
    (hrange : g ⁻¹' Icc c d = f ⁻¹' Icc c d) (hmem : ∀ x, f x ∈ Ioo c d → g x ∈ Ioo c d)
    (hend : ∀ x, f x = c ∨ f x = d → g =ᶠ[𝓝 x] f) : IsPart W g c d V j := by
  have hj : ∀ v, v ∈ (𝓡∂ (m + 1)).boundary V.carrier → ∀ᶠ w in 𝓝 v, g (j w) = f (j w) :=
    fun v hv => h.contMDiff.continuous.continuousAt.eventually
      (hend _ ((h.mem_boundary_iff v).1 hv))
  have hin0 : ∀ x, V.inCollar (Manifold.halfLineMk 0, x) ∈
      (𝓡∂ (m + 1)).boundary V.carrier := fun x =>
    (h.mem_boundary_iff _).2 (Or.inl (h.apply_inEnd x))
  have hout0 : ∀ y, V.outCollar (Manifold.halfLineMk 0, y) ∈
      (𝓡∂ (m + 1)).boundary V.carrier := fun y =>
    (h.mem_boundary_iff _).2 (Or.inr (h.apply_outEnd y))
  refine ⟨h.lt, h.contMDiff, h.injective, h.contMDiffOn_invFun, h.isLocalDiffeomorphAt,
    h.preservesAt, h.range_eq.trans hrange.symm, ?_, ?_, fun v hv => hmem _ (h.mem_Ioo v hv)⟩
  · obtain ⟨δ, hδ, hO⟩ := Manifold.exists_forall_halfLineCoord_lt_mem
      (O := interior {p | g (j (V.inCollar p)) = f (j (V.inCollar p))}) isOpen_interior
      fun x => mem_interior_iff_mem_nhds.2
        (V.isLocalDiffeomorph_inCollar.contMDiff.continuous.continuousAt.eventually
          (hj _ (hin0 x)))
    obtain ⟨ε, hε, he⟩ := h.inCollar
    refine ⟨min ε δ, lt_min hε hδ, fun p hp => ?_⟩
    have h2 : g (j (V.inCollar p)) = f (j (V.inCollar p)) :=
      (interior_subset (s := {p | g (j (V.inCollar p)) = f (j (V.inCollar p))})
        (hO p (hp.trans_le (min_le_right _ _))) :)
    rw [h2]
    exact he p (hp.trans_le (min_le_left _ _))
  · obtain ⟨δ, hδ, hO⟩ := Manifold.exists_forall_halfLineCoord_lt_mem
      (O := interior {p | g (j (V.outCollar p)) = f (j (V.outCollar p))}) isOpen_interior
      fun y => mem_interior_iff_mem_nhds.2
        (V.isLocalDiffeomorph_outCollar.contMDiff.continuous.continuousAt.eventually
          (hj _ (hout0 y)))
    obtain ⟨ε, hε, he⟩ := h.outCollar
    refine ⟨min ε δ, lt_min hε hδ, fun p hp => ?_⟩
    have h2 : g (j (V.outCollar p)) = f (j (V.outCollar p)) :=
      (interior_subset (s := {p | g (j (V.outCollar p)) = f (j (V.outCollar p))})
        (hO p (hp.trans_le (min_le_right _ _))) :)
    rw [h2]
    exact he p (hp.trans_le (min_le_left _ _))

/-- **Parts are carried along diffeomorphisms** which preserve orientation. -/
theorem diffeomorph_comp {M' N' : ClosedOrientedManifold m} {W' : BordismB M' N'}
    (h : IsPart W f c d V j) (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier)
    (hψ : W.orientation.Preserves W'.orientation ψ) {g : W'.carrier → ℝ}
    (hg : ∀ x, g (ψ x) = f x) : IsPart W' g c d V (ψ ∘ j) := by
  refine ⟨h.lt, ψ.contMDiff.comp h.contMDiff, (EquivLike.injective ψ).comp h.injective,
    fun [_] => ?_,
    fun v hv => IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) W'.carrier (h.isLocalDiffeomorphAt v hv)
      (ψ.isLocalDiffeomorph _), fun v hv => Manifold.Orientation.PreservesAt.comp (hψ _)
      (h.preservesAt v hv) (ψ.mdifferentiable (by simp) _)
      ((h.contMDiff v).mdifferentiableAt (by simp)), ?_, ?_, ?_, fun v hv => ?_⟩
  · have hmaps : MapsTo ψ.symm (range (ψ ∘ j)) (range j) := by
      rintro _ ⟨v, rfl⟩
      exact ⟨v, (ψ.symm_apply_apply (j v)).symm⟩
    refine (h.contMDiffOn_invFun.comp ψ.symm.contMDiff.contMDiffOn hmaps).congr ?_
    rintro _ ⟨v, rfl⟩
    rw [leftInverse_invFun ((EquivLike.injective ψ).comp h.injective) v, comp_apply, comp_apply,
      ψ.symm_apply_apply, leftInverse_invFun h.injective]
  · rw [range_comp, h.range_eq]
    ext x
    refine ⟨?_, fun hx => ⟨ψ.symm x, ?_, ψ.apply_symm_apply x⟩⟩
    · rintro ⟨y, hy, rfl⟩
      show g (ψ y) ∈ Icc c d
      rw [hg]
      exact hy
    · show f (ψ.symm x) ∈ Icc c d
      rw [← hg, ψ.apply_symm_apply]
      exact hx
  · obtain ⟨ε, hε, he⟩ := h.inCollar
    exact ⟨ε, hε, fun p hp => (hg _).trans (he p hp)⟩
  · obtain ⟨ε, hε, he⟩ := h.outCollar
    exact ⟨ε, hε, fun p hp => (hg _).trans (he p hp)⟩
  · rw [comp_apply, hg]
    exact h.mem_Ioo v hv

end IsPart

/-- **A bordism is the part between its two ends** of any Morse function. -/
theorem IsMorseFunctionOn.isPart_id {W : BordismB M N} {f : W.carrier → ℝ} {a b : ℝ}
    (h : IsMorseFunctionOn W f a b) : IsPart W f a b W id := by
  refine ⟨h.lt, contMDiff_id, injective_id, fun [_] => ?_,
    fun v _ => (Diffeomorph.refl (𝓡∂ (m + 1)) W.carrier ∞).isLocalDiffeomorph v,
    fun v _ => Manifold.Orientation.preservesAt_id _ v, ?_, h.inCollar, h.outCollar,
    fun v hv => h.mem_Ioo v hv⟩
  · exact contMDiffOn_id.congr fun x _ => leftInverse_invFun injective_id x
  · rw [range_id, eq_comm, eq_univ_iff_forall]
    exact h.apply_mem_Icc

end BordismPresentation
