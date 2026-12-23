import Canon.AlgebraicTopology.Spectrum.Equivariant.Transfer.TransferMaps

/-!
# The Wirthmüller map of the whole group

For the subgroup `H = G` the restriction of homotopy groups from `G` to `H` is bijective, the
collapse `G ⋉_H Y → Y ∧ S^0` is an isomorphism, and so the Wirthmüller map is one.

## Main results

* `ComplementaryLemmas.TransferMaps.isIso_restriction_top`: the restriction is an isomorphism.
* `ComplementaryLemmas.TransferMaps.isIso_collapse_top`: the collapse is an isomorphism.
* `ComplementaryLemmas.TransferMaps.isIso_wirthmuller_top`: the Wirthmüller map is an isomorphism.
-/

open CategoryTheory OrthogonalGSpectrum
open scoped Manifold ContDiff

universe u

noncomputable section

namespace ComplementaryLemmas.TransferMaps

open CoordinateFree CoordinateFree.GPrespectrum OrthogonalSpectrum.ShiftBuild

variable {G : Type} [Group G] [TopologicalSpace G]

/-- A morphism of orthogonal `G`-spectra is an isomorphism when its levels have continuous
inverses. -/
theorem isIso_of_levels {X Y : OrthogonalGSpectrum.{u} G} (φ : X ⟶ Y)
    (g : ∀ n, Y.obj.V.X n → X.obj.V.X n) (hg : ∀ n, Continuous (g n))
    (h₁ : ∀ n x, g n (φ.hom.hom.f n x) = x) (h₂ : ∀ n y, φ.hom.hom.f n (g n y) = y) : IsIso φ := by
  have hi : ∀ n, Function.Injective (φ.hom.hom.f n) := fun n =>
    Function.LeftInverse.injective (h₁ n)
  let ψ : Y ⟶ X := ObjectProperty.homMk
    ⟨{ f := g
       continuous_f := hg
       f_base n := hi n ((h₂ n _).trans (φ.hom.hom.f_base n).symm)
       f_act n A y := hi n ((h₂ n _).trans (((φ.hom.hom.f_act n A _).trans
         (congrArg (Y.obj.V.act n A) (h₂ n y))).symm))
       f_σ n m k hk y v := hi k ((h₂ k _).trans (((φ.hom.hom.f_σ n m k hk _ v).trans
         (congrArg (Y.obj.V.σ n m k hk · v) (h₂ n y))).symm)) },
     fun k => spectrumHom_ext fun n y => hi n ((h₂ n _).trans
       (((gSpectrumHom_smul φ n k (g n y)).trans (congrArg (k • ·) (h₂ n y))).symm))⟩
  exact ⟨ψ, gSpectrumHom_ext h₁, gSpectrumHom_ext h₂⟩

section Restriction

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝒰 : GUniverse G U}

/-- An indexing space of the subgroup `G` of `G` as one of `G`. -/
def extendIndex (W : (restrictUniverse (⊤ : Subgroup G) 𝒰).indexingSet) : 𝒰.indexingSet :=
  ⟨W.1, W.2.1, fun g => W.2.2 ⟨g, trivial⟩⟩

variable {X : OrthogonalGSpectrum.{0} G} {T : 𝒰.indexingSet} {A : Type} [TopologicalSpace A]
  {B : Set A} {a : G → A → A}

/-- A representative for the subgroup `G` of `G` as one for `G`. -/
def extendRep {W : (restrictUniverse (⊤ : Subgroup G) 𝒰).indexingSet}
    (f : ((underlyingPrespectrum (restrictUniverse ⊤ 𝒰)).functor.obj
      ((restrict ⊤).obj X)).StableRep ⊤ (restrictIndex ⊤ T) B (fun h => a h) W) :
    ((underlyingPrespectrum 𝒰).functor.obj X).StableRep ⊤ T B a (extendIndex W) where
  le := f.le
  toFun := f.toFun
  map_infty := f.map_infty
  map_base := f.map_base
  map_act g _ := f.map_act ⟨g, trivial⟩ trivial

/-- The restriction of stable classes from `G` to the subgroup `G` is bijective. -/
theorem bijective_restrictClass_top : Function.Bijective
    (restrictClass (T := T) (B := B) (a := a) (isRestrictionMap_id (H := ⊤) (𝒰 := 𝒰) X)) := by
  refine Function.bijective_iff_has_inverse.2
    ⟨Quot.map (fun f => ⟨extendIndex f.1, extendRep f.2⟩)
      fun _ _ ⟨h, F, h0, h1, hi, hb, ha⟩ =>
        ⟨h, F, h0, h1, hi, hb, fun t g _ => ha t ⟨g, trivial⟩ trivial⟩, ?_, ?_⟩
  · exact Quot.ind fun _ => rfl
  · exact Quot.ind fun _ => rfl

variable (𝒰 X) in
/-- The restriction of homotopy groups from `G` to the subgroup `G` is an isomorphism. -/
theorem isIso_restriction_top (k : ℤ) : IsIso ((restriction 𝒰 ⊤ k).app X) :=
  (ConcreteCategory.isIso_iff_bijective _).2 bijective_restrictClass_top

end Restriction

section Collapse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  {I : ModelWithCorners ℝ E M} [ChartedSpace M G] [LieGroup I ∞ G] {m : ℕ} [IsEmpty (Fin m)]
  {ρ : (⊤ : Subgroup G) →* Matrix.orthogonalGroup (Fin m) ℝ}
  {T : TangentRepresentation I (CoordinateFreeOrthogonalSpectrum.isometryForm ρ)}
  (S : (⊤ : Subgroup G).Slice T) (Y : OrthogonalGSpectrum.{0} (⊤ : Subgroup G))

theorem collapseLevel_top {n : ℕ} (g : G) (y : Y.obj.V.X n) :
    collapseLevel S Y n (inductionMk g y) =
      SmashProduct.mk _ _ ((⟨g, trivial⟩ : (⊤ : Subgroup G)) • y)
        ((0 : Fin m → ℝ) : OnePoint (Fin m → ℝ)) := by
  have h := collapseLevel_tube S Y (n := n) (l := 0) (by simp) ⟨g, trivial⟩ y
  rw [S.s_zero, one_mul] at h
  exact h.trans (congrArg (fun v : Fin m → ℝ => SmashProduct.mk (Y.obj.V.base n)
    (.infty : OnePoint (Fin m → ℝ)) _ v) (Subsingleton.elim _ _))

/-- The map `Y ∧ S^0 → G ⋉_G Y`, `y ∧ 0 ↦ [1, y]`. -/
def collapseInv (n : ℕ) : SmashLevel Y.obj.V m n → InductionLevel Y n :=
  Quot.lift (fun p => p.2.elim (inductionMk 1 (Y.obj.V.base n)) fun _ => inductionMk 1 p.1) (by
    have h : ∀ p : Y.obj.V.X n × OnePoint (Fin m → ℝ), p.1 = Y.obj.V.base n ∨ p.2 = .infty →
        p.2.elim (inductionMk (Y := Y) 1 (Y.obj.V.base n)) (fun _ => inductionMk 1 p.1) =
          inductionMk 1 (Y.obj.V.base n) := by
      rintro ⟨y, v⟩ (rfl | rfl)
      · induction v using OnePoint.rec <;> rfl
      · rfl
    exact fun p p' e => (h p e.1).trans (h p' e.2).symm)

theorem continuous_collapseInv (n : ℕ) : Continuous (collapseInv (m := m) Y n) := by
  refine (isQuotientMap_smashLevel Y.obj.V m n).continuous_iff.2 ?_
  have : Finite (OnePoint (Fin m → ℝ)) := inferInstanceAs (Finite (Option (Fin m → ℝ)))
  refine continuous_prod_of_discrete_right.2 fun v => ?_
  induction v using OnePoint.rec with
  | infty => exact continuous_const
  | coe v =>
    exact (isQuotientMap_inductionMk n).continuous.comp (continuous_const.prodMk continuous_id)

variable [IsTopologicalGroup G] [CompactSpace G] [CompactSpace (⊤ : Subgroup G)]

/-- The collapse `G ⋉_G Y → Y ∧ S^0` is an isomorphism. -/
theorem isIso_collapse_top (hρ : Continuous ρ) : IsIso ((collapse S hρ).app Y) := by
  refine isIso_of_levels _ (collapseInv Y) (continuous_collapseInv Y)
    (fun n => inductionLevel_ind fun g y => ?_) fun n => Quot.ind fun ⟨y, v⟩ => ?_
  · refine (congrArg (collapseInv Y n) (collapseLevel_top S Y g y)).trans ?_
    exact (inductionMk_mul (Y := Y) 1 ⟨g, trivial⟩ y).symm.trans
      (congrArg (inductionMk · y) (one_mul g))
  · induction v using OnePoint.rec with
    | infty =>
      exact (collapseLevel_top S Y 1 (Y.obj.V.base n)).trans
        (Quot.sound ⟨Or.inl ((Y.obj.ρ _).f_base n), Or.inr rfl⟩)
    | coe v =>
      refine (collapseLevel_top S Y 1 y).trans ?_
      rw [Subsingleton.elim v 0]
      exact congrArg (SmashProduct.mk _ _ · _) (one_smul (⊤ : Subgroup G) y)

end Collapse

/-- **The Wirthmüller map of the subgroup `G` of `G` is an isomorphism.** -/
theorem isIso_wirthmuller_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*}
    [TopologicalSpace M] {I : ModelWithCorners ℝ E M} [ChartedSpace M G] [LieGroup I ∞ G]
    [IsTopologicalGroup G] [CompactSpace G] [CompactSpace (⊤ : Subgroup G)] {U : Type}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝒰 : GUniverse G U}
    (D : TransferData I 𝒰 (⊤ : Subgroup G)) (hD : D.dim = 0) (k : ℤ)
    (Y : OrthogonalGSpectrum.{0} (⊤ : Subgroup G)) : IsIso ((D.wirthmuller k).app Y) := by
  have : IsEmpty (Fin D.dim) := hD ▸ inferInstance
  have := isIso_restriction_top 𝒰 ((induction ⊤).obj Y) k
  have := isIso_collapse_top D.slice Y D.continuous_ρ
  exact inferInstanceAs (IsIso ((restriction 𝒰 ⊤ k).app ((induction ⊤).obj Y) ≫
    (subgroupHomotopyGroup 𝒰 ⊤ k).map ((collapse D.slice D.continuous_ρ).app Y)))

end ComplementaryLemmas.TransferMaps
