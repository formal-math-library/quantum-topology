import Canon.Bridge.Proofs.FactorizationHomology.Properties.FatSlice
import Canon.Lemmas.CobordismProgram.WeakEquivalenceClasses
import Canon.Lemmas.InfinityCat.LeftAnodyneFactorisation
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Bridge.Proofs.InfinityCat.LeftBaseChange.SmoothFibres
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Canon.Lemmas.TangleGeneral.Fibration.Trivial

/-!
# Maps with contractible over-slices are local for left fibrations

Let `η : T ⟶ U` be a map to a quasicategory whose base changes to the fat slices over the objects
of `U` are weakly contractible. Factor `η` as a left anodyne map followed by a left fibration
`q`. The fibre of `q` over an object is weakly equivalent to the base change of `q` to the slice
over it, hence to that of `η`, so it is contractible and `q` is a trivial fibration. So every left
fibration over a base of `U` is local along `η`: in that base, `U` is the left Kan extension of
`T` when both are left fibrations.

See more: Lurie, *Higher topos theory*, Theorem 4.1.3.1 and Proposition 2.2.4.5.

## Main results

* `SSet.isWeakEquivalence_baseChangeOfSlim`: slices and fat slices have equivalent base changes.
* `SSet.isLocalAlong_of_isContractible_overSlices`: the criterion.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace SSet

open InfinityCat

variable {T U : SSet.{u}} (η : T ⟶ U)

/-- A homotopy over the base of maps between the slices, after base change. -/
def baseChangeHomotopy {R R' : SSet.{u}} {ω : R ⟶ U} {ω' : R' ⟶ U} (H : R ⊗ Δ[1] ⟶ R')
    (h : H ≫ ω' = fst R _ ≫ ω) :
    (baseChange.complex ω η : SSet.{u}) ⊗ Δ[1] ⟶ baseChange.complex ω' η :=
  Subcomplex.lift (lift (fst _ _ ≫ (baseChange.complex ω η).ι ≫ fst T R)
    (((baseChange.complex ω η).ι ≫ snd T R) ▷ Δ[1] ≫ H)) (by
    rintro m _ ⟨⟨x, e⟩, rfl⟩
    exact x.2.trans (ConcreteCategory.congr_hom (NatTrans.congr_app h m)
      ((x.1.2, e) : (R ⊗ Δ[1]).obj m)).symm)

/-- A map over the base between the slices, after base change. -/
def baseChangeMapOver {R R' : SSet.{u}} {ω : R ⟶ U} {ω' : R' ⟶ U} (f : R ⟶ R')
    (h : f ≫ ω' = ω) :
    (baseChange.complex ω η : SSet.{u}) ⟶ baseChange.complex ω' η :=
  Subcomplex.lift ((baseChange.complex ω η).ι ≫ T ◁ f) (by
    rintro m _ ⟨x, rfl⟩
    exact x.2.trans (ConcreteCategory.congr_hom (NatTrans.congr_app h m) x.1.2).symm)

/-- The ends of a base-changed homotopy. -/
theorem ι_baseChangeHomotopy {R R' : SSet.{u}} {ω : R ⟶ U} {ω' : R' ⟶ U} (H : R ⊗ Δ[1] ⟶ R')
    (h : H ≫ ω' = fst R _ ≫ ω) {f₀ f₁ : R ⟶ R'} (h₀ : ι₀ ≫ H = f₀) (h₁ : ι₁ ≫ H = f₁)
    (hf₀ : f₀ ≫ ω' = ω) (hf₁ : f₁ ≫ ω' = ω) :
    ι₀ ≫ baseChangeHomotopy η H h = baseChangeMapOver η f₀ hf₀ ∧
      ι₁ ≫ baseChangeHomotopy η H h = baseChangeMapOver η f₁ hf₁ := by
  subst h₀ h₁
  constructor <;> · ext m x; rfl

/-- Homotopic maps over the base give one class after base change. -/
theorem mk_baseChangeMapOver_eq {R R' : SSet.{u}} {ω : R ⟶ U} {ω' : R' ⟶ U} {f g : R ⟶ R'}
    (hf : f ≫ ω' = ω) (hg : g ≫ ω' = ω)
    (h : altSliceOver.IsHomotopicOver ω' f g) :
    HigherCat.HomotopyClass.mk (baseChangeMapOver η f hf) =
      HigherCat.HomotopyClass.mk (baseChangeMapOver η g hg) := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  rw [hf] at hH
  obtain ⟨e₀, e₁⟩ := ι_baseChangeHomotopy η H hH h₀ h₁ hf hg
  exact HigherCat.HomotopyClass.mk_eq_of_homotopy (RelativeMorphism.Homotopy.mk
    (baseChangeHomotopy η H hH) e₀ e₁ (by ext n ⟨⟨x, hx⟩, _⟩; exact hx.elim))

/-- The base change of the comparison of the slice with the fat slice is a weak equivalence. -/
theorem isWeakEquivalence_baseChangeOfSlim [Quasicategory U] (u : U _⦋0⦌) :
    HigherCat.IsWeakEquivalence
      (baseChangeMapOver η (altSliceOver.ofSlim u) (altSliceOver.ofSlim_forget u)) := by
  obtain ⟨ψ, d, hψ, h₀, h₁, h₂⟩ := altSliceOver.exists_inverse_ofSlim u
  have hd : d ≫ altSliceOver.forget _ = altSliceOver.forget (yonedaEquiv.symm u) := by
    obtain ⟨H, hH₀, hH₁, hH⟩ := h₂
    rw [← hH₁, Category.assoc, hH, ι₁_fst_assoc, Category.id_comp]
  refine HigherCat.isWeakEquivalence_of_homotopyInverse _ (baseChangeMapOver η ψ hψ) ?_ ?_
  · refine (Eq.trans ?_ (mk_baseChangeMapOver_eq η
      (by rw [Category.assoc, hψ, altSliceOver.ofSlim_forget]) (Category.id_comp _) h₀)).trans ?_
    · rfl
    · rfl
  · refine (Eq.trans ?_ (mk_baseChangeMapOver_eq η
      (by rw [Category.assoc, altSliceOver.ofSlim_forget, hψ]) hd h₁)).trans
      ((mk_baseChangeMapOver_eq η (Category.id_comp _) hd h₂).symm.trans ?_)
    · rfl
    · rfl

/-- **Left fibrations are local along a map with weakly contractible over-slices.** -/
theorem isLocalAlong_of_isContractible_overSlices {B : SSet.{u}} {T U : Over B}
    [Quasicategory U.left] (η : T ⟶ U)
    (h : ∀ u : U.left _⦋0⦌, IsContractible (baseChange.complex
      (altSliceOver.forget (yonedaEquiv.symm u : Δ[0] ⟶ U.left)) η.left : SSet.{u}))
    {W : Over B} (hW : leftFibrations W.hom) : IsLocalAlong η W := by
  obtain ⟨Z, i, q, -, hi, hq, hiq⟩ := exists_leftAnodyne_comp_leftFibration η.left
  have hfill : ∀ (t : U.left _⦋0⦌) (n : ℕ) (b : (∂Δ[n] : SSet.{u}) ⟶ Z),
      b ≫ q = SSet.const t → ∃ w : Δ[n] ⟶ Z, ∂Δ[n].ι ≫ w = b ∧ w ≫ q = SSet.const t := by
    intro t n b hb
    let c : (Δ[0] : SSet.{u}) ⟶ U.left := SSet.const t
    -- the slice of `η` is weakly contractible, hence so is the fibre of `q`
    have hT : HigherCat.IsWeakEquivalence (stdSimplex.isTerminalObj₀.from
        (baseChange.complex (overVertex.forget t) η.left : SSet.{u})) := by
      rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from _)
        (baseChangeMapOver η.left (altSliceOver.ofSlim t) (altSliceOver.ofSlim_forget t) ≫
          stdSimplex.isTerminalObj₀.from _)]
      exact (isWeakEquivalence_baseChangeOfSlim η.left t).comp
        (CobordismProgram.isWeakEquivalence_of_sSet (h t))
    have hq' : ∀ {P : SSet.{u}} (φ : P ⟶ Z) (H : P ⊗ Δ[1] ⟶ U.left), ι₀ ≫ H = φ ≫ q →
        ∃ Φ : P ⊗ Δ[1] ⟶ Z, ι₀ ≫ Φ = φ ∧ Φ ≫ q = H := fun {P} φ H hφ => by
      obtain ⟨Φ, h₁, -, h₂⟩ := hq.exists_homotopy_lift (⊥ : P.Subcomplex).ι H
        (fst _ _ ≫ (⊥ : P.Subcomplex).ι ≫ φ) φ
        (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.1.2.elim) hφ.symm
        (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.2.elim)
      exact ⟨Φ, h₂, h₁⟩
    have hbase := isWeakEquivalence_of_leftAnodyne
      (leftAnodyne_baseChange_map (liftsHomotopiesFromOne_overVertex_forget t) hi hiq)
    have hZ : HigherCat.IsWeakEquivalence (stdSimplex.isTerminalObj₀.from
        (baseChange.complex (overVertex.forget t) q : SSet.{u})) := by
      refine hbase.of_comp_left ?_
      rw [stdSimplex.isTerminalObj₀.hom_ext (_ ≫ stdSimplex.isTerminalObj₀.from _)
        (stdSimplex.isTerminalObj₀.from _)]
      exact hT
    have hF : HigherCat.IsWeakEquivalence (pullback.snd q c) := by
      rw [stdSimplex.isTerminalObj₀.hom_ext (pullback.snd q c)
        (toSliceBaseChange q t ≫ stdSimplex.isTerminalObj₀.from _)]
      exact (isWeakEquivalence_toSliceBaseChange hq' t).comp hZ
    have : KanComplex (Δ[0] : SSet.{u}) :=
      (isFibrant_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀).2
        inferInstance
    have hL : leftFibrations (pullback.snd q c) :=
      MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
        (IsPullback.of_hasPullback _ _) hq
    have := hL.fibration_of_kanComplex
    have := TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence hF _
      (MorphismProperty.monomorphisms.infer_property ∂Δ[n].ι)
    have sq : CommSq (pullback.lift b (stdSimplex.isTerminalObj₀.from _)
        (hb.trans (comp_const _ _).symm)) ∂Δ[n].ι (pullback.snd q c)
        (stdSimplex.isTerminalObj₀.from _) := ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    refine ⟨sq.lift ≫ pullback.fst q c, ?_, ?_⟩
    · rw [← Category.assoc, sq.fac_left, pullback.lift_fst]
    · rw [Category.assoc, pullback.condition, ← Category.assoc, comp_const]
  -- so `q` is a trivial fibration and has a section inverse to it over the base
  have hq₁ := hq.rlp_monomorphisms_of_fibres hfill
  obtain ⟨s, H, hs, h₀, h₁, hH⟩ := exists_section_homotopy_over q fun n =>
    hq₁ _ (MorphismProperty.monomorphisms.infer_property _)
  let P : Over B := Over.mk (q ≫ U.hom)
  let i' : T ⟶ P := Over.homMk i (by
    show i ≫ q ≫ U.hom = T.hom
    rw [reassoc_of% hiq, Over.w η])
  let q' : P ⟶ U := Over.homMk q rfl
  let s' : U ⟶ P := Over.homMk s (by
    show s ≫ q ≫ U.hom = U.hom
    rw [reassoc_of% hs])
  have hl : IsLocalAlong q' W := isLocalAlong_of_homotopyInverse hW q' s' H h₀ h₁
    (by show H ≫ q ≫ U.hom = fst _ _ ≫ q ≫ U.hom; rw [reassoc_of% hH])
    (fst _ _) (ι₀_fst _) (by rw [ι₁_fst]; exact hs.symm) rfl
  have hη : η = i' ≫ q' := Over.OverMorphism.ext hiq.symm
  rw [hη]
  exact (isLocalAlong_of_leftAnodyne i' hi hW).comp hl

end SSet

end
