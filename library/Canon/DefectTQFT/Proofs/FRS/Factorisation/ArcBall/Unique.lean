/-
Arc balls over one coordinate map have one vector.
-/
import Canon.DefectTQFT.FRS.TwoPointSheets
import Canon.DefectTQFT.RT.Theory
import Canon.Lemmas.DefectTQFT.Collar.Diffeomorphic
import Canon.Lemmas.DefectTQFT.FRS.ArcBall.CouponWidth
import Canon.Lemmas.DefectTQFT.Manifold.RegionLift
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# Uniqueness of arc balls

Two fillings by arc balls with the same coordinates of the end, colours and coupons differ at most
in the width of the coupons.  A diffeomorphism of space fixed outside the open unit balls makes the
wider coupons as narrow as the others, so the fillings are diffeomorphic and their vectors equal.

## Main results

* `DefectTQFT.ArcBall.image_roundBall`: the ball is kept.
* `DefectTQFT.ArcBall.fillingVector_eq_of_isArcBalls`: one vector.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Set Manifold
open DefectTQFT.FRS
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.ArcBall

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : DecoratedSurface C} {n : ℕ} {coord : S.surface.carrier → Fin n × (ℝ × ℝ × ℝ)}
  {colour : Fin n → Bool → C} {coupon : ∀ i, colour i true ⟶ (colour i false)ᘁ}
  {B B' : DecoratedCobordism DecoratedSurface.empty S}

/-- A diffeomorphism of space fixed outside the unit sphere keeps the unit ball. -/
theorem image_roundBall {Φ : (ℝ × ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ)}
    (h : ∀ p, 1 ≤ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 → Φ p = p) : Φ '' roundBall = roundBall := by
  have hmem : ∀ p, Φ p ∈ roundBall ↔ p ∈ roundBall := fun p => by
    constructor <;> intro hp <;> by_contra hn
    · rw [h p (not_le.1 hn).le] at hp
      exact hn hp
    · have he : Φ p = p := Φ.injective (h _ (not_le.1 hn).le)
      exact hn (he.symm ▸ hp)
  ext p
  exact ⟨fun ⟨q, hq, he⟩ => he ▸ (hmem q).2 hq,
    fun hp => ⟨Φ.symm p, (hmem _).1 (by rwa [Φ.apply_symm_apply]), Φ.apply_symm_apply p⟩⟩

/-- The balls of a filling, side by side over the line. -/
def lineUp {X : Type} (Ψ : X → Fin n × (ℝ × ℝ × ℝ)) (z : X) : ℝ × (ℝ × ℝ × ℝ) :=
  (((Ψ z).1 : ℕ), (Ψ z).2)

/-- The balls side by side are smoothly immersed. -/
theorem contMDiff_lineUp {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] {Ψ : X → Fin n × (ℝ × ℝ × ℝ)}
    (hopen : ∀ i, IsOpen {x | (Ψ x).1 = i})
    (hs : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun x => (Ψ x).2) :
    ContMDiff (𝓡∂ (2 + 1)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) ∞ (lineUp Ψ) := by
  refine ContMDiff.prodMk (fun z => ?_) hs
  refine (contMDiffAt_const (c := (((Ψ z).1 : ℕ) : ℝ))).congr_of_eventuallyEq ?_
  filter_upwards [(hopen (Ψ z).1).mem_nhds rfl] with x hx
  rw [show (Ψ x).1 = (Ψ z).1 from hx]

theorem injective_lineUp {X : Type} {Ψ : X → Fin n × (ℝ × ℝ × ℝ)} (h : Function.Injective Ψ) :
    Function.Injective (lineUp Ψ) := fun _ _ e =>
  h (Prod.ext (Fin.ext (Nat.cast_injective (congrArg Prod.fst e))) (congrArg Prod.snd e :))

/-- **Arc balls with the same coordinates have one vector.** -/
theorem fillingVector_eq_of_isArcBalls {k : Type v} [Field k]
    [Preadditive C] [Linear k C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k}
    (Z : RTTheory k θ d) (hsph : ∀ s, (coord s).2 ∈ roundSphere)
    (h : IsArcBalls coord colour coupon B) (h' : IsArcBalls coord colour coupon B') :
    fillingVector Z.map Z.unit B = fillingVector Z.map Z.unit B' := by
  obtain ⟨hw, Ψ, ho, hinj, hrange, hs, hor, hout, hfig, δ, hδ, hfig2⟩ := h
  obtain ⟨hw', Ψ', ho', hinj', hrange', hs', hor', hout', hfig', δ', hδ', hfig2'⟩ := h'
  obtain ⟨Φ, hΦo, hΦout, hband, hΦaxis⟩ := exists_resizing hδ' hδ
  have hball := image_roundBall hΦout
  let G := (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).prodCongr Φ
  have himm : ∀ {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
      [IsManifold (𝓡∂ (2 + 1)) 1 X] {o : Manifold.Orientation (𝓡∂ (2 + 1)) X}
      {Ω : X → Fin n × (ℝ × ℝ × ℝ)},
      (∀ i, IsOpen {x | (Ω x).1 = i}) →
      ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (fun x => (Ω x).2) →
      o.Preserves (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)
        (fun x => (Ω x).2) →
      ∀ y, Function.Injective
        (mfderiv (𝓡∂ (2 + 1)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (lineUp Ω) y) := by
    intro X _ _ _ o Ω hΩo hΩ hp y v w e
    obtain ⟨A, hA, -⟩ := hp y
    have hd := (contMDiff_lineUp hΩo hΩ).mdifferentiableAt (by simp) (x := y)
    refine A.injective ((hA v).trans (Eq.trans ?_ (hA w).symm))
    have hsnd : ∀ v, mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun x => (Ω x).2) y v =
        (mfderiv (𝓡∂ (2 + 1)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (lineUp Ω) y v :
          ℝ × (ℝ × ℝ × ℝ)).2 := fun v =>
      (congrArg (fun L => L v) ((hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ × ℝ))
        (lineUp Ω y)).comp y hd.hasMFDerivAt).mfderiv :)
    rw [hsnd, hsnd, e]
  obtain ⟨ψ, hψ⟩ := Manifold.exists_diffeomorph_comp_eq (contMDiff_lineUp ho' hs')
    (injective_lineUp hinj') (himm ho' hs' hor') (contMDiff_lineUp ho hs) (injective_lineUp hinj)
    (himm ho hs hor) G (by
      ext ⟨t, p⟩
      constructor
      · rintro ⟨_, ⟨z, rfl⟩, e⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        have hz : (Ψ' z).2 ∈ roundBall := (hrange'.subset (mem_range_self z)).2
        obtain ⟨x, hx⟩ := hrange.superset
          (show ((Ψ' z).1, Φ (Ψ' z).2) ∈ univ ×ˢ roundBall from
            ⟨trivial, hball.subset (mem_image_of_mem _ hz)⟩)
        exact ⟨x, Prod.ext (congrArg (fun i : Fin n => ((i : ℕ) : ℝ)) (congrArg Prod.fst hx :))
          (congrArg Prod.snd hx :)⟩
      · rintro ⟨x, e⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        obtain ⟨q, hq, hqe⟩ := hball.superset (hrange.subset (mem_range_self x)).2
        obtain ⟨z, hz⟩ := hrange'.superset
          (show ((Ψ x).1, q) ∈ univ ×ˢ roundBall from ⟨trivial, hq⟩)
        exact ⟨_, mem_range_self z,
          Prod.ext (congrArg (fun i : Fin n => ((i : ℕ) : ℝ)) (congrArg Prod.fst hz :))
          ((congrArg (fun q : Fin n × (ℝ × ℝ × ℝ) => Φ q.2) hz).trans hqe)⟩)
  have hψ1 : ∀ z, Ψ (ψ z) = ((Ψ' z).1, Φ (Ψ' z).2) := fun z =>
    Prod.ext (Fin.ext (Nat.cast_injective (congrArg Prod.fst (hψ z) :)))
      (congrArg Prod.snd (hψ z) :)
  have hchain : ∀ z (v : TangentSpace (𝓡∂ (2 + 1)) z),
      mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun x => (Ψ x).2) (ψ z)
        (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ z v) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) Φ (Ψ' z).2
        (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun x => (Ψ' x).2) z v) := fun z v => by
    refine (mfderiv_comp_apply z (hs.mdifferentiableAt (by simp))
      (ψ.mdifferentiable (by simp) z) v).symm.trans ?_
    rw [show (fun x => (Ψ x).2) ∘ ψ = Φ ∘ fun x => (Ψ' x).2 from
      funext fun x => congrArg Prod.snd (hψ1 x)]
    exact mfderiv_comp_apply z (Φ.mdifferentiable (by simp) _) (hs'.mdifferentiableAt (by simp)) v
  have hψor : B'.toBordismB.orientation.Preserves B.toBordismB.orientation ψ := fun z => by
    refine (B'.toBordismB.orientation.preservesAt_or_neg B.toBordismB.orientation
      (ψ.mfderivToContinuousLinearEquiv (by simp) z).bijective).resolve_right fun hneg => ?_
    have hp : B'.toBordismB.orientation.PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)
        ((fun x => (Ψ x).2) ∘ ψ) z := by
      rw [show (fun x => (Ψ x).2) ∘ ψ = Φ ∘ fun x => (Ψ' x).2 from
        funext fun x => congrArg Prod.snd (hψ1 x)]
      exact (hΦo _).comp (hor' z) (Φ.mdifferentiable (by simp) _)
        (hs'.mdifferentiableAt (by simp))
    exact hp.not_neg ((Orientation.preservesAt_neg_neg_iff.2 (hor (ψ z))).comp hneg
      (hs.mdifferentiableAt (by simp)) (ψ.mdifferentiable (by simp) z))
  refine (congrArg (fun m => (Z.unit.hom ≫ m).hom (1 : k)) (Z.isGraphTQFT.1.map_congr B' B
    (DefectTQFT.isDiffeomorphic_of_ends ψ hψor (fun x => isEmptyElim x) (fun s => ?_) ?_
      (hw'.trans hw.symm)))).symm
  · refine hinj ?_
    rw [hψ1, hout', hout, hΦout _ (le_of_eq (hsph s).symm)]
  have hdΦ : ∀ p, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) Φ p) := fun p =>
    (Φ.mfderivToContinuousLinearEquiv (by simp) p).injective
  refine Prod.ext ?_ ?_
  · rw [hfig]
    ext ⟨x, τ, ν, X⟩
    constructor
    · rintro ⟨z, hz, e⟩
      rw [hfig'] at hz
      obtain ⟨i, b, r, hr, a, ha, c, hc, e', hp, hX, hτ, hν⟩ := hz
      have hp2 : (Ψ' z.1).2 = (0, 0, side b * r) := congrArg Prod.snd hp
      rw [← e]
      refine ⟨i, b, r, hr, a, ha, c, hc, e', ?_, hX, ?_, ?_⟩
      · rw [hψ1, hp]
        exact Prod.ext rfl ((hΦaxis _ (0, 0)).1)
      · rw [hchain, hτ, hp2]
        exact (hΦaxis _ _).2
      · rw [hchain, hν, hp2]
        exact (hΦaxis _ _).2
    · rintro ⟨i, b, r, hr, a, ha, c, hc, e', hp, hX, hτ, hν⟩
      obtain ⟨z, rfl⟩ := ψ.surjective x
      obtain ⟨τ', rfl⟩ := (ψ.mfderivToContinuousLinearEquiv (by simp) z).surjective τ
      obtain ⟨ν', rfl⟩ := (ψ.mfderivToContinuousLinearEquiv (by simp) z).surjective ν
      replace hp := (hψ1 z).symm.trans hp
      have hp2 : (Ψ' z).2 = (0, 0, side b * r) :=
        Φ.injective ((congrArg Prod.snd hp).trans (hΦaxis _ (0, 0)).1.symm)
      refine ⟨⟨z, τ', ν', X⟩, ?_, rfl⟩
      rw [hfig']
      refine ⟨i, b, r, hr, a, ha, c, hc, e',
        Prod.ext (congrArg (fun q => q.1) hp) hp2, hX, hdΦ _ ?_, hdΦ _ ?_⟩
      · refine ((hchain z τ').symm.trans hτ).trans ?_
        rw [hp2]
        exact ((hΦaxis _ _).2).symm
      · refine ((hchain z ν').symm.trans hν).trans ?_
        rw [hp2]
        exact ((hΦaxis _ _).2).symm
  · rw [hfig2]
    ext ⟨w, f⟩
    constructor
    · rintro ⟨⟨w', f'⟩, hw'', e⟩
      rw [hfig2'] at hw''
      obtain ⟨i, hf, ρ, hρ, hρ'⟩ := hw''
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      refine ⟨i, hf, ρ, fun q => ?_, hρ'⟩
      show Ψ (ψ (w' q)) = _
      rw [hψ1, show Ψ' (w' q) = _ from hρ q]
      exact Prod.ext rfl (hband (ρ q))
    · rintro ⟨i, hf, ρ, hρ, hρ'⟩
      refine ⟨(ψ.symm ∘ w, f), ?_, Prod.ext (funext fun q => ψ.apply_symm_apply _) rfl⟩
      rw [hfig2']
      refine ⟨i, hf, ρ, fun q => ?_, hρ'⟩
      have e : ((Ψ' (ψ.symm (w q))).1, Φ (Ψ' (ψ.symm (w q))).2) =
          (i, (δ * ((ρ q : ℝ × ℝ).1 - 1 / 2), (0 : ℝ),
            (1 / 4) * (1 - 2 * (ρ q : ℝ × ℝ).2))) := by
        rw [← hψ1, ψ.apply_symm_apply]
        exact hρ q
      exact Prod.ext (congrArg Prod.fst e :)
        (Φ.injective ((congrArg Prod.snd e :).trans (hband (ρ q)).symm))

end

end DefectTQFT.ArcBall

end
