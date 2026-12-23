import Canon.Bordism.OpenClosed.Operators
import Canon.AlgebraicTopology.TQFT.OpenClosed.FieldTheory.Widening.Disc
import Canon.Lemmas.Bordism.CircleBordismSurface
import Canon.Lemmas.Bordism.HandledCount

/-!
# Tests of the operators of open-closed cobordisms

* A bordism from one circle to one circle gives an open-closed cobordism with one incoming and
  one outgoing closed string.  For the pair of pants after the reversed pair of pants this is a
  genus-one operator; for the cylinder it is none, as the handle has more classes of maps to
  the circle.
* A genus-one operator is connected and has no free boundary and no interval.
* The disc with two incoming intervals is an open pairing and the one with two outgoing
  intervals an open copairing; the half-strip, with one of each, is neither, and no cobordism is
  a pairing and a copairing.  The two intervals of a pairing may be listed in the other order.
-/

noncomputable section

namespace OpenClosedBorderedSurface.OperatorsSanity

open Set Function Module
open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

open OpenClosedTopologicalFieldTheory OpenClosedHalfStrip

/-! ### The genus-one operator -/

/-- The composite of the reversed pair of pants and the pair of pants is a genus-one
operator. -/
theorem isGenusOneOperator_glue :
    IsGenusOneOperator (ofBordism (BordismB.glue BordismB.copants BordismB.pants))
      (fun _ => (0 : Fin 2)) (fun _ => (1 : Fin 2)) := by
  refine ⟨isEnumeration_ofBordism _, rfl, Diffeomorph.refl (𝓡∂ 2) _ ∞,
    Manifold.Orientation.preserves_diffeomorph_refl _, ?_, ?_⟩
  · exact (image_id _).trans (range_inMap _)
  · exact (image_id _).trans (range_outMap _)

/-- A genus-one operator exists. -/
theorem exists_isGenusOneOperator :
    ∃ (S : OpenClosedBorderedSurface.{0} Unit) (inc out : Fin 1 → Fin S.n),
      IsGenusOneOperator S inc out :=
  ⟨_, _, _, isGenusOneOperator_glue⟩

/-- The handle has one component, of genus one. -/
theorem genus_glue_copants_pants :
    Fintype.card (ConnectedComponents (BordismB.glue BordismB.copants BordismB.pants).carrier) = 1 ∧
      ∑ c, BordismB.genus (BordismB.glue BordismB.copants BordismB.pants) c = 1 := by
  have h : (BordismB.handle : BordismB.circle ⟶ BordismB.circle) =
      BordismB.Hom.mk (BordismB.glue BordismB.copants BordismB.pants) :=
    BordismB.Hom.mk_comp_mk_eq_of_isGluing (BordismB.isGluing_glue _ _)
  have h1 := BordismB.compCount_handle
  have h2 := BordismB.genusSum_handle
  rw [h] at h1 h2
  exact ⟨h1, h2⟩

/-- A genus-one operator is connected. -/
theorem preconnectedSpace_of_isGenusOneOperator {S : OpenClosedBorderedSurface.{0} Unit}
    {inc out : Fin 1 → Fin S.n} (h : IsGenusOneOperator S inc out) :
    PreconnectedSpace S.W := by
  obtain ⟨-, -, f, -⟩ := h
  have := Fintype.card_le_one_iff_subsingleton.1 genus_glue_copants_pants.1.le
  refine preconnectedSpace_iff_connectedComponent.2 fun x => eq_univ_of_forall fun y => ?_
  have e := f.toHomeomorph.connectedComponentsEquiv
  have : Subsingleton (ConnectedComponents S.W) := e.subsingleton
  exact ConnectedComponents.coe_eq_coe'.1 (Subsingleton.elim _ _)

/-- A genus-one operator has no free boundary and no interval. -/
theorem label_eq_none_and_ends_eq_empty {S : OpenClosedBorderedSurface.{0} Unit}
    {inc out : Fin 1 → Fin S.n} (h : IsGenusOneOperator S inc out) (k : Fin S.n) :
    S.label k = none ∧ (S.piece k).ends = ∅ := by
  obtain ⟨⟨hi, ho, hin, hout, -, -⟩, hn, -⟩ := h
  have hne : inc 0 ≠ out 0 := fun e => by
    have h1 := (hin 0).2.1
    have h2 := (hout 0).2.1
    have h3 := (hin 0).2.2
    rw [← e] at h2
    rcases hp : S.piece (inc 0) with ⟨C, δ | ⟨x, y⟩⟩
    · rw [hp] at h1 h2
      exact Bool.false_ne_true ((h2 : δ = false).symm.trans h1)
    · rw [hp] at h3
      exact (Set.insert_nonempty x {y}).ne_empty h3
  rcases (show k = inc 0 ∨ k = out 0 by
    have := k.isLt; have := (inc 0).isLt; have := (out 0).isLt
    simp only [Fin.ext_iff, ne_eq] at hne ⊢
    omega) with rfl | rfl
  · exact ⟨(hin 0).1, (hin 0).2.2⟩
  · exact ⟨(hout 0).1, (hout 0).2.2⟩

/-- The classes of maps to the circle of a cylinder are read off on the incoming circle. -/
theorem exists_injective_cylinder :
    ∃ L : Bruschlinsky.H1 (BordismB.ofDiffeo (Diffeomorph.refl (𝓡 1) BordismB.circle.carrier ∞)
        (Manifold.Orientation.preserves_diffeomorph_refl BordismB.circle.orientation)).carrier →ₗ[ℤ] ℤ,
      Injective L := by
  set f := Diffeomorph.refl (𝓡 1) BordismB.circle.carrier ∞
  set hf := Manifold.Orientation.preserves_diffeomorph_refl BordismB.circle.orientation
  have : ConnectedSpace BordismB.circle.carrier := inferInstanceAs (ConnectedSpace Circle)
  refine ⟨Bruschlinsky.degree (BordismB.endCircles (BordismB.ofDiffeo f hf)
    (Sum.inl (ConnectedComponents.mk (1 : Circle)))), ?_⟩
  rw [injective_iff_map_eq_zero]
  intro α hα
  have hmem : α ∈ Bruschlinsky.kernel (BordismB.endCircles (BordismB.ofDiffeo f hf)) := by
    have hall : ∀ i, Bruschlinsky.degree (BordismB.endCircles (BordismB.ofDiffeo f hf) i) α = 0 := by
      rintro (i | j)
      · rw [Subsingleton.elim i (ConnectedComponents.mk (1 : Circle))]
        exact hα
      · rw [Subsingleton.elim j
          (f.toHomeomorph.connectedComponentsEquiv (ConnectedComponents.mk (1 : Circle))),
          BordismB.degree_endCircles_ofDiffeo_inr, Bruschlinsky.degree_pullback]
        exact hα
    simpa [Bruschlinsky.kernel] using hall
  rw [(BordismB.isSurface_ofDiffeo f hf).2] at hmem
  exact hmem

/-- The cylinder is no genus-one operator. -/
theorem not_isGenusOneOperator_cylinder (inc out : Fin 1 → Fin 2) :
    ¬ IsGenusOneOperator (ofBordism (BordismB.ofDiffeo
      (Diffeomorph.refl (𝓡 1) BordismB.circle.carrier ∞)
      (Manifold.Orientation.preserves_diffeomorph_refl BordismB.circle.orientation))) inc out := by
  rintro ⟨-, -, f, -⟩
  obtain ⟨L, hL⟩ := exists_injective_cylinder
  set W := BordismB.glue BordismB.copants BordismB.pants
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show (∑ c, BordismB.genus W c) ≠ 0 by rw [genus_glue_copants_pants.2]; exact one_ne_zero)
  have hc' : finrank ℤ (BordismB.genusModule W c) / 2 ≠ 0 := hc
  let T : BordismB.genusModule W c →ₗ[ℤ] ℤ :=
    L ∘ₗ (Bruschlinsky.pullbackEquiv f.toHomeomorph).toLinearMap ∘ₗ
      (BordismB.genusModule W c).subtype
  have hT : Injective T :=
    hL.comp ((Bruschlinsky.pullbackEquiv f.toHomeomorph).injective.comp Subtype.val_injective)
  have := LinearMap.finrank_le_finrank_of_injective hT
  rw [finrank_self] at this
  omega

/-! ### The open pairing and copairing -/

/-- The closed unit disc of the plane is the disc. -/
theorem nonempty_diffeomorph_disc :
    Nonempty (Manifold.ClosedBall 2 ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ BordismB.disc.carrier) := by
  obtain ⟨ι, ⟨hinj, hsm, hdet, -⟩, hran, -⟩ :=
    Classical.choose_spec BordismB.exists_isStandardDisc
  change Nonempty (Manifold.ClosedBall 2 ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯
    (Classical.choose BordismB.exists_isStandardDisc).carrier)

  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  have hmem : ∀ x : Manifold.ClosedBall 2, e x.val ∈ range ι := fun x => by
    rw [hran, Metric.mem_closedBall, dist_zero_right, e.norm_map]
    exact x.norm_val_le
  choose f hf using hmem
  have hb : ∀ z, ‖e.symm (ι z)‖ ≤ 1 := fun z => by
    rw [e.symm.norm_map, ← dist_zero_right, ← Metric.mem_closedBall, ← hran]
    exact mem_range_self z
  refine ⟨⟨⟨f, fun z => Manifold.ClosedBall.mk (e.symm (ι z)) (hb z), fun x => ?_, fun z => ?_⟩,
    fun x => ?_, ?_⟩⟩
  · apply Manifold.ClosedBall.ext
    simp [hf]
  · apply hinj
    simp [hf]
  · apply hdet (𝓡∂ 2) f x
    rw [show ι ∘ f = e ∘ Manifold.ClosedBall.val from funext hf]
    exact (e.contDiff.contMDiff.comp Manifold.ClosedBall.contMDiff_val) x
  · exact Manifold.ClosedBall.contMDiff_mk (e.symm.contDiff.contMDiff.comp hsm) hb

/-- The disc with two incoming intervals is an open pairing. -/
theorem isOpenPairing_strip :
    IsOpenPairing (strip () () ![true, true]) (![0, 2] : Fin 2 → Fin 4) := by
  refine ⟨?_, rfl, nonempty_diffeomorph_disc⟩
  have h := isEnumeration_strip_incoming () () (Fin.elim0 : Fin 0 → Option (Unit × Unit))
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, fun j => j.elim0, fun i => by
    have := h3 i
    fin_cases i <;> exact this, fun j => j.elim0, h5, h6⟩

/-- The disc with two outgoing intervals is an open copairing. -/
theorem isOpenCopairing_strip :
    IsOpenCopairing (strip () () ![false, false]) (![0, 2] : Fin 2 → Fin 4) := by
  refine ⟨⟨fun i => i.elim0, (by decide : Function.Injective (![0, 2] : Fin 2 → Fin 4)), fun i => i.elim0, ?_, ?_, ?_⟩, rfl,
    nonempty_diffeomorph_disc⟩
  · intro i
    fin_cases i
    · exact ⟨rfl, hasDirection_strip_zero () () ![false, false],
        isOpenStringBoundary_strip_zero_rev () () (δ := ![false, false]) rfl⟩
    · exact ⟨rfl, hasDirection_strip_two () () ![false, false],
        isOpenStringBoundary_strip_two_rev () () (δ := ![false, false]) rfl⟩
  · intro k s hk
    rcases eq_of_isString_strip hk with ⟨-, h⟩ | ⟨-, h⟩ <;> exact absurd h (by decide)
  · intro k s hk
    rcases eq_of_isString_strip hk with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- An open pairing exists; its two strings are segments that run along the boundary
orientation, from free boundary to free boundary. -/
theorem exists_isOpenPairing :
    ∃ (S : OpenClosedBorderedSurface.{0} Unit) (inc : Fin 2 → Fin S.n),
      IsOpenPairing S inc ∧ ∀ i, IsString S true (some ((), ())) (inc i) :=
  ⟨_, _, isOpenPairing_strip, fun i => isOpenPairing_strip.1.2.2.1 i⟩

/-- An open copairing exists; its two strings are segments that run against the boundary
orientation, from free boundary to free boundary. -/
theorem exists_isOpenCopairing :
    ∃ (S : OpenClosedBorderedSurface.{0} Unit) (out : Fin 2 → Fin S.n),
      IsOpenCopairing S out ∧ ∀ j, IsString S false (some ((), ())) (out j) :=
  ⟨_, _, isOpenCopairing_strip, fun j => isOpenCopairing_strip.1.2.2.2.1 j⟩

/-- The half-strip, with one incoming and one outgoing interval, is no open pairing. -/
theorem not_isOpenPairing_halfStrip (inc : Fin 2 → Fin 4) :
    ¬ IsOpenPairing (strip () () ![true, false]) inc := by
  rintro ⟨⟨hinj, -, hin, -, -, -⟩, -, -⟩
  have key : ∀ i, inc i = 0 := fun i => by
    rcases eq_of_isString_strip (hin i) with ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · exact absurd h (by decide)
  exact absurd (hinj ((key 0).trans (key 1).symm)) (by decide)

/-- The half-strip is no open copairing. -/
theorem not_isOpenCopairing_halfStrip (out : Fin 2 → Fin 4) :
    ¬ IsOpenCopairing (strip () () ![true, false]) out := by
  rintro ⟨⟨-, hinj, -, hout, -, -⟩, -, -⟩
  have key : ∀ i, out i = 2 := fun i => by
    rcases eq_of_isString_strip (hout i) with ⟨-, h⟩ | ⟨h, -⟩
    · exact absurd h (by decide)
    · exact h
  exact absurd (hinj ((key 0).trans (key 1).symm)) (by decide)

/-- An open pairing is no open copairing: it has no outgoing interval. -/
theorem not_isOpenCopairing_of_isOpenPairing {S : OpenClosedBorderedSurface.{0} Unit}
    {inc out : Fin 2 → Fin S.n} (h : IsOpenPairing S inc) : ¬ IsOpenCopairing S out := by
  rintro ⟨⟨-, -, -, ho, -, -⟩, -, -⟩
  obtain ⟨j, -⟩ := h.1.2.2.2.2.2 (out 0) _ (ho 0)
  exact j.elim0

/-- The two intervals of a pairing may be listed in the other order. -/
theorem isOpenPairing_swap {S : OpenClosedBorderedSurface.{0} Unit} {inc : Fin 2 → Fin S.n}
    (h : IsOpenPairing S inc) : IsOpenPairing S (inc ∘ Equiv.swap 0 1) := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, hn, hd⟩ := h
  refine ⟨⟨h1.comp (Equiv.injective _), h2, fun i => h3 _, h4, fun k s hk => ?_, h6⟩, hn, hd⟩
  obtain ⟨i, rfl⟩ := h5 k s hk
  exact ⟨Equiv.swap 0 1 i, by simp⟩

/-- The free boundary of a pairing consists of two arcs: the two other pieces are labelled. -/
theorem label_eq_some_of_not_mem_range {S : OpenClosedBorderedSurface.{0} Unit}
    {inc : Fin 2 → Fin S.n} (h : IsOpenPairing S inc) {k : Fin S.n}
    (hk : k ∉ range inc) (s : Option (Unit × Unit)) : ¬ IsString S true s k :=
  fun hs => hk (h.1.2.2.2.2.1 k s hs)

end OpenClosedBorderedSurface.OperatorsSanity

end
