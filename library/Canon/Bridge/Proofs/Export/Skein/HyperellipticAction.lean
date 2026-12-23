/-
The action of hyperelliptic involutions on the fundamental group of a closed surface.
-/
import Canon.Bridge.Proofs.Surface.BirmanHilden.GenusTwoTop
import Canon.Bridge.Proofs.Surface.HyperellipticCentre
import Canon.Bridge.Proofs.Surface.ToHomeoMod
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.SU2Rep.Character
import Canon.Other.Proofs.Lemmas.QuantumInvariant.AsymptoticFaithfulness.Hyperelliptic

/-!
# Hyperelliptic involutions on fundamental groups

A hyperelliptic involution of a closed surface, smooth or only continuous, is conjugate by a
homeomorphism to a smooth one of a surface of the other part of the library.  So it inverts the abelianised
fundamental group, and in genus two it keeps the conjugacy class of every representation in
`SU(2)` and is not homotopic to the identity.

## Main results

* `Export.exists_conjugate_isLoopInducedBy`: induced endomorphisms along a conjugation.
* `Export.exists_intertwining_other`: the conjugation to a smooth involution.
* `Export.abelianization_eq_inv_of_isHyperellipticHomeomorph`: the action on the abelianisation.
* `Export.exists_conj_of_isHyperellipticHomeomorph`: the action on representations in `SU(2)`.
* `Export.not_homotopic_id_of_isHyperellipticHomeomorph`: it is no identity up to homotopy.
* `Export.exists_isHyperellipticHomeomorph`, `Export.homeoMod_mk_ne_one`: such involutions exist,
  and their classes are not trivial.
-/

open FundamentalGroup
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace Export

section Conjugation

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Equal maps induce the same homomorphism, up to recasting the path of the base points. -/
theorem equivOfPath_map_congr {F G : C(X, Y)} (h : F = G) {x : X} {y : Y}
    (a : FundamentalGroup X x) (p : Path (F x) y) (hx : G x = F x) :
    fundamentalGroupMulEquivOfPath p (FundamentalGroup.map F x a) =
      fundamentalGroupMulEquivOfPath (p.cast hx rfl) (FundamentalGroup.map G x a) := by
  subst h
  rfl

/-- A homeomorphism that intertwines two maps carries an endomorphism induced by the first to
one induced by the second. -/
theorem exists_conjugate_isLoopInducedBy (e : X ≃ₜ Y) {f : C(X, X)} {g : C(Y, Y)}
    (h : ∀ x, g (e x) = e (f x)) {x : X}
    {θ : FundamentalGroup X x →* FundamentalGroup X x} (hθ : Canon.IsLoopInducedBy f θ) :
    ∃ (E : FundamentalGroup X x →* FundamentalGroup Y (e x))
      (θ' : FundamentalGroup Y (e x) →* FundamentalGroup Y (e x)),
      Function.Bijective E ∧ Canon.IsLoopInducedBy g θ' ∧ ∀ a, θ' (E a) = E (θ a) := by
  obtain ⟨p, hp⟩ := hθ
  have hq : g (e x) = (e : C(X, Y)) (f x) := h x
  refine ⟨FundamentalGroup.map (e : C(X, Y)) x, _, map_homeomorph_bijective e x,
    Canon.isLoopInducedBy_of_path g ((p.map (e : C(X, Y)).continuous).cast hq rfl), fun a => ?_⟩
  · rw [hp, Canon.map_equivOfPath, ← Canon.fundamentalGroup_map_comp]
    refine Eq.trans ?_ (equivOfPath_map_congr (F := (e : C(X, Y)).comp f)
      (G := g.comp (e : C(X, Y))) (ContinuousMap.ext fun z => (h z).symm) a _ hq).symm
    rw [Canon.fundamentalGroup_map_comp]
    rfl

end Conjugation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {g : ℕ}

open Canon.QuantumRep in
/-- A hyperelliptic involution of a closed oriented surface is conjugate by a homeomorphism to a
smooth one of a surface of the other part of the library of the same genus. -/
theorem exists_intertwining_other (Sg : Surface.ClosedOriented S g)
    {τ : Surface.homeoGroup Sg.orientation (∅ : Set S)}
    (hτ : Surface.IsHyperellipticHomeomorph Sg.orientation g τ) :
    ∃ (T : Canon.ClosedOrientedManifold 2)
      (φ : Canon.markedDiffeomorphismGroup T.orientation (∅ : Set T.carrier)) (e : S ≃ₜ T.carrier),
      Canon.IsSurfaceOfType g 0 T.carrier ∧ Canon.IsHyperellipticDiffeomorphism g φ ∧
        ∀ x, markedMap φ (e x) = e ((τ : S ≃ₜ S) x) := by
  have := Sg.isOfType.t2Space
  obtain ⟨T, Φ, -, hT⟩ := Sg.exists_model_other
  obtain ⟨-, φ, hφ, -⟩ := Canon.StandardSurface.exists_isHyperellipticInvolution T hT
  let o : Manifold.Orientation (𝓡 2) T.carrier := Manifold.Orientation.ofOther T.orientation
  let T₀ : Surface.ClosedOriented T.carrier g := ⟨o, Sg.isOfType.of_homeomorph Φ.toHomeomorph⟩
  let τT : Surface.homeoGroup o (∅ : Set T.carrier) :=
    ⟨(φ : T.carrier ≃ₜ T.carrier), Surface.diffeoGroup_le_homeoGroup _
      ((Surface.mem_diffeoGroup_iff_other o ∅).2 φ.2)⟩
  have hτT : Surface.IsHyperellipticHomeomorph T₀.orientation g τT :=
    ⟨fun y => congrArg (fun ψ : Canon.markedDiffeomorphismGroup T.orientation
      (∅ : Set T.carrier) => (ψ : T.carrier ≃ₜ T.carrier) y) hφ.2.1, hφ.2.2, T₀.isOfType⟩
  obtain ⟨q, hq, hfib⟩ := Surface.BirmanHilden.exists_isBranchedOver Sg hτ
  obtain ⟨q', hq', hfib'⟩ := Surface.BirmanHilden.exists_isBranchedOver T₀ hτT
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) T.carrier
  obtain ⟨e, he⟩ := Surface.BirmanHilden.exists_homeomorph_intertwining
    (by omega) hq hfib hq' hfib'
  exact ⟨T, φ, e, hT, hφ, fun x => (he x).symm⟩

/-- A hyperelliptic involution, given as a homeomorphism, inverts the abelianised fundamental
group, along every path back to the base point. -/
theorem abelianization_eq_inv_of_isHyperellipticHomeomorph (Sg : Surface.ClosedOriented S g)
    {τ : Surface.homeoGroup Sg.orientation (∅ : Set S)}
    (hτ : Surface.IsHyperellipticHomeomorph Sg.orientation g τ) {x : S}
    {θ : FundamentalGroup S x →* FundamentalGroup S x}
    (hθ : Canon.IsLoopInducedBy ((τ : S ≃ₜ S) : C(S, S)) θ) (a : FundamentalGroup S x) :
    Abelianization.of (θ a) = (Abelianization.of a)⁻¹ := by
  obtain ⟨T, φ, e, -, hφ, he⟩ := exists_intertwining_other Sg hτ
  obtain ⟨E, θ', hE, hθ', hEθ⟩ := exists_conjugate_isLoopInducedBy e he hθ
  have h := Canon.QuantumRep.abelianization_of_apply_eq_inv hφ hθ' (E a)
  rw [hEθ] at h
  have h' := congrArg (Abelianization.map (MulEquiv.ofBijective E hE).symm.toMonoidHom) h
  simp only [map_inv, Abelianization.map_of, MulEquiv.coe_toMonoidHom] at h'
  have hs : ∀ b, (MulEquiv.ofBijective E hE).symm (E b) = b := fun b =>
    (MulEquiv.ofBijective E hE).symm_apply_apply b
  rwa [hs, hs] at h'

/-- A smooth hyperelliptic involution is one among homeomorphisms. -/
theorem isHyperellipticHomeomorph_of_diffeo (Sg : Surface.ClosedOriented S g)
    {τ : Surface.diffeoGroup Sg.orientation (∅ : Set S)}
    (hτ : Surface.IsHyperellipticDiffeo Sg τ) :
    Surface.IsHyperellipticHomeomorph Sg.orientation g
      ⟨(τ : S ≃ₜ S), Surface.diffeoGroup_le_homeoGroup _ τ.2⟩ :=
  ⟨hτ.1, hτ.2, Sg.isOfType⟩

/-- In genus two a hyperelliptic involution sends every representation of the fundamental group
in `SU(2)` to a conjugate of it. -/
theorem exists_conj_of_isHyperellipticHomeomorph (Sg : Surface.ClosedOriented S 2)
    {τ : Surface.homeoGroup Sg.orientation (∅ : Set S)}
    (hτ : Surface.IsHyperellipticHomeomorph Sg.orientation 2 τ) {x : S}
    {θ : FundamentalGroup S x →* FundamentalGroup S x}
    (hθ : Canon.IsLoopInducedBy ((τ : S ≃ₜ S) : C(S, S)) θ)
    (ρ : FundamentalGroup S x →* Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ∃ u, ∀ a, u * ρ a * u⁻¹ = ρ (θ a) := by
  obtain ⟨T, φ, e, hT, hφ, he⟩ := exists_intertwining_other Sg hτ
  have := hT.connectedSpace
  obtain ⟨E, θ', hE, hθ', hEθ⟩ := exists_conjugate_isLoopInducedBy e he hθ
  have hfix := ((Canon.QuantumRep.exists_and_forall_isHyperellipticInvolution_two T hT).2 _
    ⟨φ, hφ, rfl⟩).1 φ rfl _ θ' hθ'
  let incl : Matrix.specialUnitaryGroup (Fin 2) ℂ →* SL(2, ℂ) :=
    { toFun := fun A => ⟨A.1, (Matrix.mem_specialUnitaryGroup_iff.1 A.2).2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  refine SU2Rep.exists_conj_eq_of_forall_re_eq ρ (ρ.comp θ) fun a => ?_
  have h := hfix ((incl.comp ρ).comp (MulEquiv.ofBijective E hE).symm.toMonoidHom) (E a)
  rw [hEθ] at h
  have h' : (ρ (θ a)).1.trace = (ρ a).1.trace := by
    have hs : ∀ b, (MulEquiv.ofBijective E hE).symm (E b) = b := fun b =>
      (MulEquiv.ofBijective E hE).symm_apply_apply b
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hs] at h
    exact h
  rw [SU2Rep.trace_su2, SU2Rep.trace_su2] at h'
  have := Complex.ofReal_injective h'
  show ((ρ a).1 0 0).re = ((ρ (θ a)).1 0 0).re
  linarith

/-- A hyperelliptic involution of a surface of genus at least one is not homotopic to the
identity. -/
theorem not_homotopic_id_of_isHyperellipticHomeomorph (Sg : Surface.ClosedOriented S g)
    (hg : 1 ≤ g) {τ : Surface.homeoGroup Sg.orientation (∅ : Set S)}
    (hτ : Surface.IsHyperellipticHomeomorph Sg.orientation g τ) :
    ¬ ((τ : S ≃ₜ S) : C(S, S)).Homotopic (ContinuousMap.id S) := by
  intro hom
  have := Sg.isOfType.connectedSpace
  obtain ⟨x⟩ : Nonempty S := ConnectedSpace.toNonempty
  obtain ⟨b⟩ := Sg.isOfType.nonempty_addEquiv_abelianization_of_closed x
  have h : ∀ c : Abelianization (FundamentalGroup S x), c = c⁻¹ := fun c => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
    exact abelianization_eq_inv_of_isHyperellipticHomeomorph Sg hτ
      (Canon.isLoopInducedBy_id.of_homotopic hom) a
  obtain ⟨i⟩ : Nonempty (Fin (2 * g)) := ⟨⟨0, by omega⟩⟩
  have h1 := congrArg (fun c => b (Additive.ofMul c) i)
    (h (Additive.toMul (b.symm (Pi.single i 1))))
  simp at h1

/-- Every closed oriented surface has a hyperelliptic involution among its homeomorphisms. -/
theorem exists_isHyperellipticHomeomorph (Sg : Surface.ClosedOriented S g) :
    ∃ τ : Surface.homeoGroup Sg.orientation (∅ : Set S),
      Surface.IsHyperellipticHomeomorph Sg.orientation g τ := by
  have := Sg.isOfType.t2Space
  obtain ⟨T, Φ, hΦ, hT⟩ := Sg.exists_model_other
  obtain ⟨κ, hκ⟩ := Canon.StandardSurface.exists_isHyperellipticInvolution T hT
  obtain ⟨τ, hτ, -⟩ := (Surface.isHyperellipticInvolution_iff_other Sg Φ hΦ
    ((Surface.modEquivOtherOfDiffeomorph Φ hΦ).symm κ)).2 (by
      rw [MulEquiv.apply_symm_apply]; exact hκ)
  exact ⟨_, isHyperellipticHomeomorph_of_diffeo Sg hτ⟩

/-- The mapping class of a hyperelliptic involution is not trivial in genus at least one. -/
theorem homeoMod_mk_ne_one (Sg : Surface.ClosedOriented S g) (hg : 1 ≤ g)
    {τ : Surface.homeoGroup Sg.orientation (∅ : Set S)}
    (hτ : Surface.IsHyperellipticHomeomorph Sg.orientation g τ) :
    (QuotientGroup.mk τ : Surface.HomeoMod Sg.orientation (∅ : Set S)) ≠ 1 := fun h => by
  obtain ⟨F, h0, h1, -⟩ := Homeomorph.isotopicThrough_iff.1
    (Surface.HomeoMod.mk_eq_mk_iff.1 (h.trans (QuotientGroup.mk_one _).symm))
  exact not_homotopic_id_of_isHyperellipticHomeomorph Sg hg hτ
    ⟨{ toContinuousMap := F, map_zero_left := h0, map_one_left := h1 }⟩

end Export

end
