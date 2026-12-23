/-
Surgery on a link with dots presenting a closed 4-manifold is surgery on a zero-framed unlink.
-/
import Canon.Bridge.Proofs.Kirby.DotUnlink
import Canon.Bridge.Proofs.Kirby.Dotted.EulerCharacteristic
import Canon.Bridge.Proofs.Surgery.Converse
import Canon.Bridge.Proofs.Surgery.Framing
import Canon.Lemmas.Kirby.ClosureSurgery
import Canon.Lemmas.Kirby.TraceUnique
import Canon.Other.Proofs.Lemmas.Knot.KnotFramingNumber
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.KirbyTheorem
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Assembly

/-!
# The boundary of the handlebody of a link with dots

If a link with dots presents a 4-manifold without boundary, the boundary of its handlebody is the
boundary of a hollow ball.  The first is surgery on the whole link and the second is surgery on a
zero-framed trivial link, which gives both orientations of one manifold; so the two links present
one oriented 3-manifold.

## Main results

* `Kirby.IsDottedPresentation.exists_unlink_surgery`
-/

open scoped Manifold ContDiff
open Set Metric Topology

noncomputable section

namespace Kirby

/-- A result of surgery is the boundary of the trace of every tube with the right linking
numbers. -/
theorem IsSurgery.nonempty_homeomorph_surgeredSphere {n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    {o : Manifold.Orientation (𝓡 3) M} (h : IsSurgery L M o) (T : Knot.Tube L.toLink)
    (hT : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) :
    Nonempty (M ≃ₜ Trace.surgeredSphere (attachingMap T)) := by
  obtain ⟨-, T₀, hT₀, e, -⟩ := h
  exact (Trace.nonempty_homeomorph_boundary_of_sphereLinkingNumber_eq T₀ T fun i =>
    (hT₀ i).trans (hT i).symm).map fun e' => e.trans e'

variable {n : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {d : Set (Fin n)} {W : Type} [TopologicalSpace W] [T2Space W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) 1 W]
  {o : Manifold.Orientation (𝓡 4) W}

/-- If a link with dots presents a 4-manifold without boundary, then some zero-framed unlink
presents an oriented 3-manifold that is surgery on the whole link, and the Euler characteristic
of the 4-manifold is `2 - h₁ + h₂ - h₃`, the numbers of components with and without a dot and of
circles of the unlink. -/
theorem IsDottedPresentation.exists_unlink_surgery (h : IsDottedPresentation L d W o) :
    ∃ (U : Canon.SpatialFramedLink) (N : Canon.ClosedOrientedManifold 3),
      U.toLink = Canon.Link.unlink U.numComponents ∧ (∀ i, U.framingNumber i = 0) ∧
      U.IsSurgeryPresentation N.orientation ∧
      IsSurgery L N.carrier (Manifold.Orientation.ofOther N.orientation) ∧
      AlgebraicTopology.eulerCharacteristic W =
        2 - (d.ncard : ℤ) + dᶜ.ncard - U.numComponents := by
  obtain ⟨-, T, c, ε, m, f, hcfg, hf, hdot, hlk, φ, g, η, hφ, -, -, -, -, -, -, hend⟩ := h
  have hci : InjOn c d := fun i hi j hj hij => by
    have hx : T i (0, 0) ∈ T j '' (univ ×ˢ closedBall (0 : ℂ) 1) := by
      rw [(hdot j hj).2, ← hij, ← (hdot i hi).2]
      exact mem_image_of_mem _ ⟨mem_univ _, mem_closedBall_self zero_le_one⟩
    obtain ⟨⟨s, b⟩, -, hb⟩ := hx
    exact ((T.injective hb).1).symm
  obtain ⟨T', hlk', ⟨e₁⟩⟩ := Trace.exists_tube_homeomorph_hollowBoundary hcfg hf hdot hlk
  obtain ⟨F, eF, hL⟩ := L.exists_isotopicB_ofPeriodOne
  obtain ⟨N, -, hLN⟩ := exists_isSurgery_and_isSurgeryPresentation hL
  obtain ⟨e₀⟩ := hLN.nonempty_homeomorph_surgeredSphere T' hlk'
  have : ConnectedSpace N.carrier := hLN.connectedSpace
  rcases hend with ⟨-, hbd, -⟩ | ⟨hbd, S', ε', ψ, hcfg', hψ, hun, hin, hin', hcopy⟩
  · obtain ⟨x⟩ := (inferInstance : Nonempty N.carrier)
    have hx : φ ⟨(e₁ (e₀ x)).1, (e₁ (e₀ x)).2.1⟩ ∈ (𝓡 4).boundary W :=
      hbd.ge (mem_image_of_mem φ (e₁ (e₀ x)).2)
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim
  -- the two boundaries are homeomorphic
  set B : Set (Trace.hollow (fun j => attachingMap T (f j)) (c '' d) ε) :=
    {x | (x : Trace fun j => attachingMap T (f j)) ∈
      Trace.hollowBoundary (fun j => attachingMap T (f j)) (c '' d) ε}
  set B' : Set (hollowBall S' ε') :=
    {p | (p : EuclideanSpace ℝ (Fin 4)) ∈ hollowSphere S' ε'}
  let e₂ : Trace.hollowBoundary (fun j => attachingMap T (f j)) (c '' d) ε ≃ₜ B :=
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2⟩
      invFun := fun x => ⟨x.1.1, x.2⟩
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let e₃ : hollowSphere S' ε' ≃ₜ B' :=
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2⟩
      invFun := fun x => ⟨x.1.1, x.2⟩
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  have hran : range (φ ∘ ((↑) : B → _)) = range (ψ ∘ ((↑) : B' → _)) := by
    rw [range_comp, range_comp, Subtype.range_coe, Subtype.range_coe]
    exact hin.symm.trans hin'
  let e₄ : Trace.hollowBoundary (fun j => attachingMap T (f j)) (c '' d) ε ≃ₜ hollowSphere S' ε' :=
    ((e₂.trans (hφ.isEmbedding.comp IsEmbedding.subtypeVal).toHomeomorph).trans
      (Homeomorph.setCongr hran)).trans
      ((e₃.trans (hψ.isEmbedding.comp IsEmbedding.subtypeVal).toHomeomorph).symm)
  -- the zero-framed unlink of the closing piece
  obtain ⟨k', c', hc'⟩ := hcfg'.1.fin_param
  have hχ : AlgebraicTopology.eulerCharacteristic W =
      2 - (d.ncard : ℤ) + dᶜ.ncard - k' := by
    rw [eulerCharacteristic_of_closing (t := fun j => attachingMap T (f j)) hcfg hcfg'
      (fun i j p q e => by
        obtain ⟨h1, h2⟩ := attachingMap_injective T _ _ p q e
        exact ⟨f.injective h1, h2⟩)
      (fun j p => attachingMap_mem_hollowBall T (fun i hi => (hdot i hi).2)
        (hf.subset (mem_range_self j)) p) hφ hψ hun hin' hbd finrank_euclideanSpace_fin hcopy,
      hci.ncard_image, ← hf, ncard_range_of_injective f.injective, Nat.card_eq_fintype_card,
      Fintype.card_fin, ← hc'.2, ncard_range_of_injective hc'.1, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  obtain ⟨hc'i, rfl⟩ := hc'
  obtain ⟨L₀, T₀, hL₀, hT₀, -⟩ := exists_dotCircles_tube hcfg' hc'i
  set LU : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k' :=
    ⟨L₀, fun _ => 0⟩
  obtain ⟨T₀', hlk₀, ⟨e₅⟩⟩ :=
    exists_homeomorph_hollowSphere (L := LU) hcfg' (fun _ => rfl) T₀ hT₀
  obtain ⟨⟨L', v, hv⟩, rfl : L' = Canon.Link.unlink k', h0⟩ :=
    Canon.SpatialFramedLink.exists_toLink_eq_framingNumber (Canon.Link.unlink k') 0
  set U : Canon.SpatialFramedLink := ⟨Canon.Link.unlink k', v, hv⟩
  have hLU : LU.IsotopicB (Knot.IntFramedLink.ofPeriodOne U (Equiv.refl (Fin k'))).toSphere :=
    Knot.IntFramedLink.isotopicB_of_toLink
      (isotopicB_toSphere_of_dotCircles
        (fun i => lt_of_le_of_lt (le_add_of_nonneg_right hcfg'.2.1.le)
          (hcfg'.2.2.1 _ (mem_range_self i))) hL₀
        (L' := Knot.Link.ofPeriodOne U.toLink (Equiv.refl (Fin k'))) fun i t => by
          ext j
          fin_cases j <;>
            simp [U, Canon.Link.unlink, Canon.Link.unitCircleAt, Knot.xyCircle] <;> field_simp)
      fun i => (h0 i)
  obtain ⟨N₀, hUN₀, hLN₀⟩ := exists_isSurgery_and_isSurgeryPresentation hLU
  obtain ⟨e₆⟩ := hLN₀.nonempty_homeomorph_surgeredSphere T₀' hlk₀
  have : ConnectedSpace N₀.carrier := hLN₀.connectedSpace
  -- it presents both orientations
  let N₀' : Canon.ClosedOrientedManifold 3 := ⟨N₀.carrier, -N₀.orientation⟩
  have hUN₀' : U.IsSurgeryPresentation N₀'.orientation := by
    have hneg := hLN₀.neg_of_dotCircles hL₀ fun _ => rfl
    have hh := hneg.areOrientedHomeomorphic_of_isSurgeryPresentation hUN₀ hLU
    have : ConnectedSpace N₀'.carrier := hLN₀.connectedSpace
    obtain ⟨g, hg⟩ := Canon.AreOrientedHomeomorphic.exists_diffeomorph (M := N₀') (N := N₀) hh.symm
    exact hUN₀.map_diffeomorph g hg
  obtain ⟨Φ⟩ := Canon.nonempty_diffeomorph_of_homeomorph N.orientation N₀.orientation
    (((e₀.trans e₁).trans e₄).trans (e₅.symm.trans e₆.symm))
  let o' := N.orientation.comap Φ.symm (Φ.symm.contMDiff.of_le (by simp))
    fun x => (Φ.symm.mfderivToContinuousLinearEquiv (by simp) x).bijective
  let N₁ : Canon.ClosedOrientedManifold 3 := ⟨N₀.carrier, o'⟩
  have hUN₁ : U.IsSurgeryPresentation N₁.orientation := by
    rcases Manifold.Orientation.eq_or_eq_neg (Manifold.Orientation.ofOther o')
      (Manifold.Orientation.ofOther N₀.orientation) with he | he
    · have he' : o' = N₀.orientation := congrArg Manifold.Orientation.toOther he
      change U.IsSurgeryPresentation o'
      rw [he']
      exact hUN₀
    · have he' : o' = -N₀.orientation := congrArg Manifold.Orientation.toOther he
      change U.IsSurgeryPresentation o'
      rw [he']
      exact hUN₀'
  exact ⟨U, N, rfl, h0, hUN₁.map_diffeomorph Φ.symm
    (N.orientation.isOrientationPreserving_comap Φ.symm (Φ.symm.contMDiff.of_le (by simp))
      fun x => (Φ.symm.mfderivToContinuousLinearEquiv (by simp) x).bijective), hLN, hχ⟩

end Kirby

end
