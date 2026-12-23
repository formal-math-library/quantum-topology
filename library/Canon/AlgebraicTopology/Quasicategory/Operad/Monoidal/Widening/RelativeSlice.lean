import Canon.AlgebraicTopology.Quasicategory.Operad.Monoidal

noncomputable section

namespace WideningRelativeSlice

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  SSet

/-- The maps `Y → X^S_{p/}` over `g : Y → S` are the maps `L × Y → X` over `S` that
restrict along `ι` to `p` composed with `g × K`. -/
def relativeSliceHomEquiv {K L S X Y : SSet.{0}} (ι : K ⟶ L) (q : X ⟶ S) (p : S ⊗ K ⟶ X)
    (g : Y ⟶ S) :
    {s : Y ⟶ pullback (lift ((pre ι).app X) ((ihom L).map q))
      (lift (curry ((β_ K S).hom ≫ p)) (curry (snd L S))) // s ≫ pullback.snd _ _ = g} ≃
      {h : L ⊗ Y ⟶ X // ι ▷ Y ≫ h = K ◁ g ≫ (β_ K S).hom ≫ p ∧ h ≫ q = snd L Y ≫ g} where
  toFun s := ⟨uncurry (s.1 ≫ pullback.fst _ _), by
    have h := pullback.condition (f := lift ((pre ι).app X) ((ihom L).map q))
      (g := lift (curry ((β_ K S).hom ≫ p)) (curry (snd L S)))
    have hs : s.1 ≫ pullback.snd _ _ = g := s.2
    constructor
    · have h₁ := congrArg (fun t => uncurry (s.1 ≫ t ≫ fst _ _)) h
      simp only [Category.assoc, lift_fst] at h₁
      rw [← Category.assoc s.1, uncurry_pre_app, ← Category.assoc s.1, hs,
        uncurry_natural_left g, uncurry_curry] at h₁
      exact h₁
    · have h₂ := congrArg (fun t => uncurry (s.1 ≫ t ≫ CartesianMonoidalCategory.snd _ _)) h
      simp only [Category.assoc, lift_snd] at h₂
      rw [← Category.assoc s.1, uncurry_natural_right, ← Category.assoc s.1, hs,
        uncurry_natural_left g, uncurry_curry, whiskerLeft_snd] at h₂
      exact h₂⟩
  invFun h := ⟨pullback.lift (curry h.1) g (by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst]
      rw [curry_pre_app, h.2.1, curry_natural_left]
    · simp only [Category.assoc, lift_snd]
      rw [← curry_natural_right, h.2.2, ← whiskerLeft_snd, curry_natural_left]),
    pullback.lift_snd _ _ _⟩
  left_inv s := by
    refine Subtype.ext (pullback.hom_ext ?_ ?_)
    · simp only [pullback.lift_fst, curry_uncurry]
    · simp only [pullback.lift_snd]
      exact s.2.symm
  right_inv h := Subtype.ext (by simp only [pullback.lift_fst, uncurry_curry])

/-- The vertex `0` of `Δ¹`. -/
abbrev vertexZero : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

/-- The vertex `1` of `Δ¹`. -/
abbrev vertexOne : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

/-- The diagram `p : S × K → X`, `S = X = Δ¹`, `K = Δ⁰`, constant at the vertex `0`. -/
abbrev constZero : (Δ[1] : SSet.{0}) ⊗ Δ[0] ⟶ Δ[1] := const vertexZero

/-- The vertices `0` and `1` of `Δ¹` differ. -/
theorem vertexOne_ne_vertexZero : vertexOne ≠ vertexZero := fun h =>
  absurd (stdSimplex.obj₀Equiv.symm.injective h) (by decide)

/-- The construction at the instance: for `S = X = Δ¹`, `q` the identity, `K = Δ⁰` and `p`
constant at `0`, no vertex of `X^S_{p/}` (at the source's `K → K▷`) lies over the vertex `1`
of `S`. -/
theorem relativeUnderSlice_constZero_proj_ne (z : (relativeUnderSlice (𝟙 Δ[1]) constZero) _⦋0⦌) :
    (relativeSlice.proj (rightConeIncl.app Δ[0]) (𝟙 Δ[1]) constZero).app _ z ≠ vertexOne := by
  intro hz
  have hs : SSet.yonedaEquiv.symm z ≫
      relativeSlice.proj (rightConeIncl.app Δ[0]) (𝟙 Δ[1]) constZero = const vertexOne := by
    rw [yonedaEquiv_symm_comp, hz, yonedaEquiv_symm_zero]
  obtain ⟨h, h₁, h₂⟩ := relativeSliceHomEquiv (rightConeIncl.app Δ[0]) (𝟙 Δ[1]) constZero
    (const vertexOne) ⟨SSet.yonedaEquiv.symm z, hs⟩
  rw [Category.comp_id, comp_const] at h₂
  rw [h₂, comp_const, comp_const, comp_const] at h₁
  have h₃ := congrArg (fun f : (Δ[0] : SSet.{0}) ⊗ Δ[0] ⟶ Δ[1] =>
    SSet.yonedaEquiv (lift (𝟙 Δ[0]) (𝟙 Δ[0]) ≫ f)) h₁
  simp only [comp_const, yonedaEquiv_const] at h₃
  exact vertexOne_ne_vertexZero h₃

/-- The dropped hypothesis fails at the instance: `p` constant at `0` does not lie over `S`,
`p ≫ q ≠ fst S K` (at the vertex `(1, ∗)` the two sides are `0` and `1`). -/
theorem constZero_not_over :
    constZero ≫ 𝟙 Δ[1] ≠ fst (Δ[1] : SSet.{0}) Δ[0] := fun h => by
  have h₁ := congrArg (fun f : (Δ[1] : SSet.{0}) ⊗ Δ[0] ⟶ Δ[1] =>
    SSet.yonedaEquiv (lift (const vertexOne) (𝟙 Δ[0]) ≫ f)) h
  simp only [Category.comp_id, comp_const, lift_fst, yonedaEquiv_const] at h₁
  exact vertexOne_ne_vertexZero h₁.symm

/-- The case that the source admits, at the same `S`, `X`, `q`, `K` and cone: for `p` the
projection `S × K → S` (which lies over `S`), a vertex of `X^S_{p/}` lies over the vertex `1`.
So the empty fibre above comes from `p` not lying over `S`. -/
theorem relativeUnderSlice_fst_vertex_over_one :
    ∃ z : (relativeUnderSlice (𝟙 Δ[1]) (fst (Δ[1] : SSet.{0}) Δ[0])) _⦋0⦌,
      (relativeSlice.proj (rightConeIncl.app Δ[0]) (𝟙 Δ[1]) (fst _ _)).app _ z = vertexOne := by
  have key : (Δ[0] : SSet.{0}) ◁ (const (X := Δ[0]) vertexOne) ≫
      (β_ (Δ[0] : SSet.{0}) Δ[1]).hom ≫ fst Δ[1] Δ[0] = const vertexOne := by
    rw [braiding_hom_fst, whiskerLeft_snd, comp_const]
  obtain ⟨s, hs⟩ := (relativeSliceHomEquiv (rightConeIncl.app Δ[0]) (𝟙 Δ[1])
    (fst (Δ[1] : SSet.{0}) Δ[0]) (const vertexOne)).symm
    ⟨const vertexOne, by rw [comp_const]; exact key.symm,
      by rw [Category.comp_id, comp_const]⟩
  refine ⟨SSet.yonedaEquiv s, ?_⟩
  exact (SSet.yonedaEquiv_comp s _).symm.trans
    ((congrArg SSet.yonedaEquiv hs).trans (yonedaEquiv_const _))

end WideningRelativeSlice
