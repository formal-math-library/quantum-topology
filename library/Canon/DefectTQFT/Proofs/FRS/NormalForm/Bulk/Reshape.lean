/-
Squares of coupons parametrised anew along their horizontals.
-/
import Canon.DefectTQFT.Proofs.FRS.Realisation.Contents
import Canon.Lemmas.RibbonGraph.InManifold

/-!
# Reshaped squares

The squares of a network may be parametrised anew by changes of parameter which keep the
horizontals and move each of them increasingly onto itself.  The figures stay, so do the vectors.

## Main definitions

* `DefectTQFT.FRS.Network.Reshape N`: new parametrisations of the squares of `N`.
* `DefectTQFT.FRS.Network.Reshape.net`: the network with these squares.

## Main results

* `DefectTQFT.FRS.Network.Reshape.haveEqualVectors`: equal vectors.
-/

open CategoryTheory Set
open RibbonGraphB (unitSquare level)
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Network

section

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {N : Network X}

/-- New squares for the coupons of `N`: each old square is the new one after a change of
parameter along the horizontals which is increasing on each. -/
structure Reshape (N : Network X) where
  /-- The new squares. -/
  square : Fin N.graph.coupons → ℝ × ℝ → X.carrier
  /-- The new first parameter of a point of an old square. -/
  place : Fin N.graph.coupons → ℝ × ℝ → ℝ
  contMDiffOn : ∀ c, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (square c) unitSquare
  contDiff : ∀ c, ContDiff ℝ ∞ (place c)
  positive : ∀ c, ∀ q ∈ unitSquare, IsPositivePair X.orientation (square c q)
    (squareDeriv (square c) q (1, 0)) (squareDeriv (square c) q (0, 1))
  plaque_eq : ∀ c, ∀ q ∈ unitSquare, N.plaque c q = square c (place c q, q.2)
  left : ∀ c, ∀ y ∈ Icc (0 : ℝ) 1, place c (0, y) = 0
  right : ∀ c, ∀ y ∈ Icc (0 : ℝ) 1, place c (1, y) = 1
  mono : ∀ c, ∀ y ∈ Icc (0 : ℝ) 1, StrictMonoOn (fun x => place c (x, y)) (Icc 0 1)

namespace Reshape

variable (R : N.Reshape) (c : Fin N.graph.coupons)

/-- The change of parameter keeps the unit square. -/
theorem mapsTo : MapsTo (fun q => (R.place c q, q.2)) unitSquare unitSquare := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  refine ⟨⟨?_, ?_⟩, hy⟩
  · exact (R.left c y hy).ge.trans ((R.mono c y hy).monotoneOn ⟨le_rfl, zero_le_one⟩ hx hx.1)
  · exact ((R.mono c y hy).monotoneOn hx ⟨zero_le_one, le_rfl⟩ hx.2).trans (R.right c y hy).le

/-- The change of parameter is onto the unit square. -/
theorem surjOn : SurjOn (fun q => (R.place c q, q.2)) unitSquare unitSquare := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  have h : x ∈ Icc (R.place c (0, y)) (R.place c (1, y)) := by rwa [R.left c y hy, R.right c y hy]
  obtain ⟨x', hx', e⟩ := intermediate_value_Icc zero_le_one
    (((R.contDiff c).continuous.comp (by fun_prop : Continuous fun x : ℝ => ((x, y) : ℝ × ℝ))
      ).continuousOn) h
  exact ⟨(x', y), ⟨hx', hy⟩, Prod.ext e rfl⟩

/-- The new squares have the old points. -/
theorem image_square : R.square c '' unitSquare = N.plaque c '' unitSquare := by
  refine Set.ext fun z => ⟨?_, ?_⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨q', hq', rfl⟩ := R.surjOn c hq
    exact ⟨q', hq', R.plaque_eq c q' hq'⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨_, R.mapsTo c hq, (R.plaque_eq c q hq).symm⟩

/-- The derivative of an old square. -/
theorem squareDeriv_eq {q : ℝ × ℝ} (hq : q ∈ unitSquare) (v : ℝ × ℝ) :
    squareDeriv (N.plaque c) q v =
      squareDeriv (R.square c) (R.place c q, q.2) (fderiv ℝ (R.place c) q v, v.2) := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) unitSquare q :=
    (((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) q hq).uniqueMDiffWithinAt
  have hρ : HasFDerivWithinAt (fun q => (R.place c q, q.2))
      ((fderiv ℝ (R.place c) q).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) unitSquare q :=
    (((R.contDiff c).differentiable (by simp) q).hasFDerivAt.prodMk
      hasFDerivAt_snd).hasFDerivWithinAt
  have h1 := mfderivWithin_comp q
    ((R.contMDiffOn c _ (R.mapsTo c hq)).mdifferentiableWithinAt (by simp))
    hρ.hasMFDerivWithinAt.mdifferentiableWithinAt (R.mapsTo c) hu
  rw [hρ.hasMFDerivWithinAt.mfderivWithin hu] at h1
  have h2 := mfderivWithin_congr (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓡∂ 2)
    (f := R.square c ∘ fun q => (R.place c q, q.2)) (f₁ := N.plaque c)
    (fun z hz => R.plaque_eq c z hz) (R.plaque_eq c q hq)
  exact congrArg (fun L => L v) (h2.trans h1)

/-- An end attached to an old square is attached to the new one. -/
theorem isAttachedAt {f : ℝ → X.carrier × ℝ} {ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
    {e top : Bool} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (h : IsAttachedAt f ν (N.plaque c) e top x) :
    IsAttachedAt f ν (R.square c) e top (R.place c (x, level top)) := by
  have hq : ((x, level top) : ℝ × ℝ) ∈ unitSquare :=
    ⟨hx, by cases top <;> simp [level]⟩
  obtain ⟨hp, ⟨a, β, hβ, hv⟩, hν⟩ := h
  refine ⟨hp.trans (Prod.ext (R.plaque_eq c _ hq) rfl),
    ⟨a * fderiv ℝ (R.place c) (x, level top) (1, 0) +
      β * RibbonGraphB.outward top * fderiv ℝ (R.place c) (x, level top) (0, 1), β, hβ, ?_⟩, hν⟩
  rw [hv]
  refine Prod.ext ?_ rfl
  dsimp only
  have key : ∀ L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2), ∀ p1 p2 q1 : ℝ,
      a • L (p1, 0) + q1 • L (p2, 1) = (a * p1 + q1 * p2) • L (1, 0) + q1 • L (0, 1) := by
    intro L p1 p2 q1
    rw [show ((p1, 0) : ℝ × ℝ) = p1 • (1, 0) by simp,
      show ((p2, 1) : ℝ × ℝ) = p2 • (1, 0) + (0, 1) by simp, map_add, map_smul, map_smul]
    module
  rw [R.squareDeriv_eq c hq, R.squareDeriv_eq c hq]
  exact key (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (R.square c) unitSquare
    (R.place c (x, level top), level top)) _ _ _

/-- **The network with the new squares.** -/
def net : Network X where
  graph := N.graph
  colouring := N.colouring
  kind := N.kind
  strand := N.strand
  framing := N.framing
  plaque := R.square
  dir_eq := N.dir_eq
  annular_eq := N.annular_eq
  strand_contMDiffOn := N.strand_contMDiffOn
  framing_continuousOn := N.framing_continuousOn
  framing_independent := N.framing_independent
  plaque_contMDiffOn := R.contMDiffOn
  plaque_interior c q hq := by
    obtain ⟨q', hq', rfl⟩ := R.surjOn c hq
    rw [← R.plaque_eq c q' hq']
    exact N.plaque_interior c q' hq'
  plaque_positive := R.positive
  plaque_injective c c' q hq q' hq' h := by
    obtain ⟨p, hp, rfl⟩ := R.surjOn c hq
    obtain ⟨p', hp', rfl⟩ := R.surjOn c' hq'
    rw [← R.plaque_eq c p hp, ← R.plaque_eq c' p' hp'] at h
    obtain ⟨rfl, rfl⟩ := N.plaque_injective c c' p hp p' hp' h
    exact ⟨rfl, rfl⟩
  strand_injective := N.strand_injective
  strand_plaque r c s hs q hq h := by
    obtain ⟨p, hp, rfl⟩ := R.surjOn c hq
    rw [← R.plaque_eq c p hp] at h
    exact N.strand_plaque r c s hs p hp h
  legs_attached c top := by
    obtain ⟨xs, h1, h2, h3⟩ := N.legs_attached c top
    have hl : level top ∈ Icc (0 : ℝ) 1 := by cases top <;> simp [level]
    have hI : ∀ x ∈ xs, x ∈ Icc (0 : ℝ) 1 := fun x hx => Ioo_subset_Icc_self (h2 x hx)
    refine ⟨xs.map fun x => R.place c (x, level top), ?_, fun y hy => ?_, ?_⟩
    · rw [List.sortedLT_iff_pairwise] at h1 ⊢
      exact List.pairwise_map.2 (h1.imp_of_mem fun ha hb hab =>
        R.mono c _ hl (hI _ ha) (hI _ hb) hab)
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact ⟨(R.left c _ hl).symm.trans_lt
          (R.mono c _ hl ⟨le_rfl, zero_le_one⟩ (hI x hx) (h2 x hx).1),
        (R.mono c _ hl (hI x hx) ⟨zero_le_one, le_rfl⟩ (h2 x hx).2).trans_eq (R.right c _ hl)⟩
    · rw [List.forall₂_map_right_iff]
      rw [List.forall₂_iff_zip] at h3 ⊢
      exact ⟨h3.1, fun {b x} hbx =>
        R.isAttachedAt c (hI x (List.of_mem_zip hbx).2) (h3.2 hbx)⟩

/-- The new squares are the same coupons. -/
theorem isSameCoupon : RibbonGraphB.IsSameCoupon
    (fun q : unitSquare => (R.square c (q : ℝ × ℝ), (0 : ℝ)))
    fun q : unitSquare => (N.plaque c (q : ℝ × ℝ), (0 : ℝ)) := by
  have hinj : Function.Injective ((R.mapsTo c).restrict _ _ _) := by
    intro q q' h
    have h' := congrArg Subtype.val h
    simp only [MapsTo.val_restrict_apply, Prod.mk.injEq] at h'
    refine Subtype.ext (Prod.ext ((R.mono c _ q.2.2).injOn q.2.1 q'.2.1 ?_) h'.2)
    show R.place c _ = R.place c _
    rw [Prod.mk.eta, h'.2, Prod.mk.eta]
    exact h'.1
  have hsurj : Function.Surjective ((R.mapsTo c).restrict _ _ _) :=
    (R.mapsTo c).restrict_surjective_iff.2 (R.surjOn c)
  have : CompactSpace unitSquare :=
    isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  have hcont : Continuous ((R.mapsTo c).restrict _ _ _) :=
    (((R.contDiff c).continuous.prodMk continuous_snd).continuousOn).mapsToRestrict (R.mapsTo c)
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨hinj, hsurj⟩) hcont,
    fun q => Prod.ext (R.plaque_eq c q q.2) rfl, fun q => ⟨Iff.rfl, Iff.rfl⟩, ?_⟩
  intro q q' h _ hle
  have h1 := (R.mono c _ q.2.2).monotoneOn q.2.1 q'.2.1 hle
  show R.place c q ≤ R.place c q'
  rwa [Prod.mk.eta, h, Prod.mk.eta] at h1

/-- The coupons of the new network are those of the old one. -/
theorem couponFigure_net : R.net.couponFigure = N.couponFigure :=
  Set.ext fun _ => exists_congr fun c => and_congr_right fun _ =>
    ⟨fun h => (R.isSameCoupon c).symm.trans h, fun h => (R.isSameCoupon c).trans h⟩

/-- The new network has the same shadow. -/
theorem shadow_net : R.net.shadow = N.shadow :=
  congrArg₂ (· ∪ ·) (iUnion_congr R.image_square) rfl

end Reshape

end

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X} {N : Network X}

/-- **Reshaped squares do not change the vectors.** -/
theorem Reshape.haveEqualVectors (R : N.Reshape) :
    HaveEqualVectors Z.map Z.unit D N R.net := by
  have e : AgreeOn D.height N R.net univ :=
    ⟨rfl, by rw [R.couponFigure_net]⟩
  exact ⟨⟨fun ⟨M, hM⟩ => ⟨M, hM.of_agreeOn_univ e⟩,
    fun ⟨M, hM⟩ => ⟨M, hM.of_agreeOn_univ e.symm⟩⟩,
    fun M M' hM hM' => (hM.of_agreeOn_univ e).fillingVector_eq Z hM'⟩

end DefectTQFT.FRS.Network

end
