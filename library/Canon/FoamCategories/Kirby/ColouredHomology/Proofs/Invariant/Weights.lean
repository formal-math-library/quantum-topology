/-
The framing weights of the summands of the classes of a 2-handlebody.
-/
import Canon.FoamCategories.Kirby.LasagnaModule.Proofs.Assembly
import Canon.Lemmas.Lasagna.Decomposition.FramingWeight
import Canon.Lemmas.Lasagna.GlTwo.Framing.Cable

/-!
# The summand of a class has one weight

By the two-handle formula the summand of a class is spanned by fillings of one input ball by
cores, whose link is a cable.  The framing number of the cable is the value of the linking form at
the class.  Diffeomorphisms keep the weights, so the linking forms of two links with
diffeomorphic handlebodies agree at all classes with a summand other than zero.

## Main definitions and results

* `FoamCat.KirbyColour.HasCoreEquiv`: the two-handle formula with its value at cores.
* `FoamCat.KirbyColour.classPiece_le_framingPiece`: the weight of a summand.
* `FoamCat.KirbyColour.classPiece_eq_bot_of_ne`: summands at classes of different forms vanish.
-/

open scoped Manifold ContDiff DirectSum Matrix
open Metric AlgebraicTopology

noncomputable section

namespace FoamCat.KirbyColour

open Lasagna

variable {k : Type} [Field k] [CharZero k]

/-- What the two-handle formula says of an algebra, a tube and maps of its handles, with its
value at cores: coordinates and an isomorphism of the sum of the cabled homologies with the module
that takes each onto the summand of its class, bidegree by bidegree, and the class of a cable to
the filling by cores with this class as label. -/
abbrev HasCoreEquiv (A : Theory.{0} k 2) {n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Knot.Tube L)
    {W : Type} [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [IsManifold (𝓡∂ 4) ∞ W] (o : Manifold.Orientation (𝓡∂ 4) W)
    (g : EuclideanSpace ℝ (Fin 4) → W) (η : Fin n → ℂ × ℂ → W) : Prop :=
  ∃ κ : (singularHomologyB ℤ 2).obj (TopCat.of W) ≃ₗ[ℤ] (Fin n → ℤ),
    IsHandleCoordinates o g η T κ ∧
    ∃ Ψ : (⨁ α : Fin n → ℤ, CabledHomology A T α) ≃ₗ[k]
        SkeinModule A o (OrientedFramedLink.empty (𝓡∂ 4) W),
      (∀ α, LinearMap.range (Ψ.toLinearMap.comp
          (DirectSum.lof k (Fin n → ℤ) (fun β => CabledHomology A T β) α)) =
        SkeinModule.classPiece o A (κ.symm α)) ∧
      (∀ α p, (CabledHomology.gradedPiece A T α p).map (Ψ.toLinearMap.comp
          (DirectSum.lof k (Fin n → ℤ) (fun β => CabledHomology A T β) α)) =
        SkeinModule.classPiece o A (κ.symm α) ⊓
          SkeinModule.gradedPiece A o (OrientedFramedLink.empty (𝓡∂ 4) W) p) ∧
      ∀ (r : (Fin n → ℕ) × (Fin n → ℕ)) (α : Fin n → ℤ)
        (hr : ∀ i, (r.1 i : ℤ) - r.2 i = α i) (d : ℤ × ℤ) (v : A.space (cable T r) d)
        (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) (fun _ : Fin 1 => cable T r)),
        IsCoreFilling g η T F →
          Ψ (DirectSum.lof k (Fin n → ℤ) (fun β => CabledHomology A T β) α
              (CabledHomology.mk r hr d v)) =
            SkeinModule.mk ⟨1, fun _ => cable T r, F, fun _ => d, fun _ => v⟩

variable {A : Theory.{0} k 2} {n : ℕ}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {T : Knot.Tube L.toLink} {W : Type} [TopologicalSpace W] [T2Space W]
  [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {o : Manifold.Orientation (𝓡∂ 4) W} {g : EuclideanSpace ℝ (Fin 4) → W}
  {η : Fin n → ℂ × ℂ → W}

omit [CharZero k] in
/-- The two-handle formula without its value at cores. -/
theorem HasCoreEquiv.hasTwoHandleEquiv (h : HasCoreEquiv A T o g η) :
    HasTwoHandleEquiv A T o g η := by
  obtain ⟨κ, hκ, Ψ, h₁, h₂, -⟩ := h
  exact ⟨κ, hκ, Ψ, h₁, h₂⟩

omit [CharZero k] in
/-- **The summand of a class has the weight of the linking form at its coordinates.** -/
theorem classPiece_le_framingPiece (hT : L.IsFramedBy T) (h : HasCoreEquiv A T o g η)
    {κ : (singularHomologyB ℤ 2).obj (TopCat.of W) ≃ₗ[ℤ] (Fin n → ℤ)}
    (hκ : IsHandleCoordinates o g η T κ) (α : Fin n → ℤ) :
    SkeinModule.classPiece o A (κ.symm α) ≤
      SkeinModule.framingPiece A o (α ⬝ᵥ (L.toLink.linkingMatrix L.framing *ᵥ α)) := by
  obtain ⟨κ', hκ', Ψ, hr, -, hcore⟩ := h
  obtain rfl := hκ.unique hκ'
  rw [← hr α]
  rintro _ ⟨y, rfl⟩
  let π : CableSum A T α →ₗ[k] CabledHomology A T α := Submodule.mkQ _
  let Λ : CableSum A T α →ₗ[k] SkeinModule A o (OrientedFramedLink.empty (𝓡∂ 4) W) :=
    (Ψ.toLinearMap.comp
      (DirectSum.lof k (Fin n → ℤ) (fun β => CabledHomology A T β) α)).comp π
  obtain ⟨z, rfl⟩ : ∃ z, π z = y := Submodule.mkQ_surjective _ y
  change Λ z ∈ SkeinModule.framingPiece A o _
  induction z using DirectSum.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | of q v =>
    obtain ⟨⟨r, hr'⟩, d⟩ := q
    obtain ⟨F, hF, -⟩ := hκ.2.1 r
    have hw : LabelledFilling.framingWeight
        (⟨1, fun _ => cable T r, F, fun _ => d, fun _ => v⟩ :
          LabelledFilling A o (OrientedFramedLink.empty (𝓡∂ 4) W)) =
        α ⬝ᵥ (L.toLink.linkingMatrix L.framing *ᵥ α) := by
      show ∑ _ : Fin 1, GlTwo.framingNumber (cable T r) = _
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul,
        GlTwo.framingNumber_cable T hT r, funext hr']
    rw [← hw]
    exact (hcore r α hr' d v F hF).symm ▸ SkeinModule.mk_mem_framingPiece _

omit [CharZero k] in
/-- **Summands at classes where the linking forms differ vanish**: if an isomorphism of modules
keeps weights and carries the summand of one class onto that of another, both vanish unless the
forms agree. -/
theorem classPiece_eq_bot_of_ne (hT : L.IsFramedBy T) (h : HasCoreEquiv A T o g η)
    {κ : (singularHomologyB ℤ 2).obj (TopCat.of W) ≃ₗ[ℤ] (Fin n → ℤ)}
    (hκ : IsHandleCoordinates o g η T κ) {n' : ℕ}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n'}
    {T' : Knot.Tube L'.toLink} {W' : Type} [TopologicalSpace W'] [T2Space W']
    [ChartedSpace (EuclideanHalfSpace 4) W'] [IsManifold (𝓡∂ 4) ∞ W']
    {o' : Manifold.Orientation (𝓡∂ 4) W'} {g' : EuclideanSpace ℝ (Fin 4) → W'}
    {η' : Fin n' → ℂ × ℂ → W'} (hT' : L'.IsFramedBy T') (h' : HasCoreEquiv A T' o' g' η')
    {κ' : (singularHomologyB ℤ 2).obj (TopCat.of W') ≃ₗ[ℤ] (Fin n' → ℤ)}
    (hκ' : IsHandleCoordinates o' g' η' T' κ')
    {Φ : SkeinModule A o (OrientedFramedLink.empty (𝓡∂ 4) W) →ₗ[k]
      SkeinModule A o' (OrientedFramedLink.empty (𝓡∂ 4) W')}
    (hΦ : ∀ F, ∃ G : LabelledFilling A o' (OrientedFramedLink.empty (𝓡∂ 4) W'),
      G.framingWeight = F.framingWeight ∧ Φ (SkeinModule.mk F) = SkeinModule.mk G)
    {α : Fin n → ℤ} {β : Fin n' → ℤ}
    (hmap : (SkeinModule.classPiece o A (κ.symm α)).map Φ =
      SkeinModule.classPiece o' A (κ'.symm β))
    (hne : α ⬝ᵥ (L.toLink.linkingMatrix L.framing *ᵥ α) ≠
      β ⬝ᵥ (L'.toLink.linkingMatrix L'.framing *ᵥ β)) :
    SkeinModule.classPiece o' A (κ'.symm β) = ⊥ := by
  refine disjoint_self.1 (Disjoint.mono ?_ (classPiece_le_framingPiece hT' h' hκ' β)
    (SkeinModule.iSupIndep_framingPiece.pairwiseDisjoint hne))
  rw [← hmap]
  exact (Submodule.map_mono (classPiece_le_framingPiece hT h hκ α)).trans
    (SkeinModule.map_framingPiece hΦ _)

end FoamCat.KirbyColour

end
