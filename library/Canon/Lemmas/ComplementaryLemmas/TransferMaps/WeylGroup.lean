import Canon.Lemmas.ComplementaryLemmas.TransferMaps.CircleData

/-!
# Transfers that vanish

When the subgroup `H` fixes a nonzero vector of the tangent space `L` of `G/H`, the origin of `S^L`
can be moved to infinity along the line of this vector, and the transfer from `H` to `G` is zero.
This is the case when `H` has infinite index in its normaliser.

## Main results

* `ComplementaryLemmas.TransferMaps.map_sphereOrigin_eq_zero`: the inclusion of the origin in the sphere of
  a representation with a nonzero fixed vector is zero on homotopy groups.
* `ComplementaryLemmas.TransferMaps.transfer_eq_zero`: the transfer vanishes.
* `ComplementaryLemmas.TransferMaps.transfer_circleData`: the transfers from the finite subgroups of the
  circle to the circle vanish.
-/

open CategoryTheory OrthogonalGSpectrum unitInterval
open scoped Manifold ContDiff Matrix

universe w u v v'

noncomputable section

namespace ComplementaryLemmas.TransferMaps

open CoordinateFree CoordinateFree.GPrespectrum OrthogonalSpectrum.ShiftBuild

section Constant

variable {G : Type w} [Group G] [TopologicalSpace G] {U : Type u} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] {𝒰 : GUniverse G U} {A : Type v'} [TopologicalSpace A]
  {X Y : GPrespectrum.{w, u, v} 𝒰} {H : Subgroup G} {T : 𝒰.indexingSet} {B : Set A}
  {a : G → A → A}

/-- The constant representative. -/
def constRep {W : 𝒰.indexingSet} (h : T.1 ≤ W.1) : X.StableRep H T B a W where
  le := h
  toFun := .const _ (X.base W)
  map_infty _ := rfl
  map_base _ _ _ := rfl
  map_act g _ _ _ _ _ := (X.act_base W g).symm

theorem cls_constRep_of_le {V W : 𝒰.indexingSet} (h : T.1 ≤ V.1) (h' : V.1 ≤ W.1) :
    (constRep h : X.StableRep H T B a V).cls = (constRep (h.trans h')).cls :=
  Quot.sound ⟨h', .const _ (X.base W), fun _ => rfl,
    fun _ _ _ _ _ => (X.structureMap_base V W h' _).symm, fun _ _ => rfl, fun _ _ _ _ => rfl,
    fun _ g _ _ _ _ _ => (X.act_base W g).symm⟩

theorem cls_constRep {V W : 𝒰.indexingSet} (h : T.1 ≤ V.1) (h' : T.1 ≤ W.1) :
    (constRep h : X.StableRep H T B a V).cls = (constRep h').cls :=
  (cls_constRep_of_le h (W := indexSup V W) le_sup_left).trans
    (cls_constRep_of_le h' le_sup_right).symm

/-- A map of prespectra whose levels can be contracted equivariantly is constant on stable
classes. -/
theorem map_eq_map {φ : X ⟶ Y} (Φ : ∀ W, C(I × X.space W, Y.space W))
    (h₀ : ∀ W x, Φ W (0, x) = φ.toHom.map W x) (h₁ : ∀ W x, Φ W (1, x) = Y.base W)
    (hb : ∀ W t, Φ W (t, X.base W) = Y.base W)
    (ha : ∀ W t, ∀ g ∈ H, ∀ x, Φ W (t, X.act W g x) = Y.act W g (Φ W (t, x)))
    (x y : X.StableClasses H T B a) : StableClasses.map φ x = StableClasses.map φ y := by
  have key {W} (f : X.StableRep H T B a W) : (f.map φ).cls = (constRep f.le).cls :=
    StableRep.Homot.cls_eq ⟨(Φ W).comp ⟨fun x => (x.1, f.toFun x.2), by fun_prop⟩,
      fun x => h₀ W _, fun p y => h₁ W _, fun t y => (congrArg (Φ W ⟨t, ·⟩) (f.map_infty y)).trans
        (hb W t), fun t p y hy => (congrArg (Φ W ⟨t, ·⟩) (f.map_base p y hy)).trans (hb W t),
      fun t g hg p q y hq => (congrArg (Φ W ⟨t, ·⟩) (f.map_act g hg p q y hq)).trans
        (ha W t g hg _)⟩
  induction x using Quot.ind with | mk f => ?_
  induction y using Quot.ind with | mk f' => ?_
  exact (key f.2).trans ((cls_constRep f.2.le f'.2.le).trans (key f'.2).symm)

end Constant

/-- Along the line of a nonzero vector, a path leads from the origin of a sphere to infinity. -/
theorem exists_ray {m : ℕ} {v : Fin m → ℝ} (hv : v ≠ 0) : ∃ γ : C(I, OnePoint (Fin m → ℝ)),
    γ 0 = ((0 : Fin m → ℝ) : OnePoint (Fin m → ℝ)) ∧ γ 1 = .infty ∧
      ∀ t, γ t = .infty ∨ ∃ c : ℝ, γ t = ((c • v : Fin m → ℝ) : OnePoint (Fin m → ℝ)) := by
  have : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, zero_mem⟩)
  obtain ⟨s, hs⟩ := circleQuot_surjective ((0 : ℝ) : OnePoint ℝ)
  let p : Path s 1 := (PathConnectedSpace.joined s 1).somePath
  have hc : Continuous (OnePoint.map fun c : ℝ => c • v) := by
    have h := isClosedEmbedding_smul_left (𝕜 := ℝ) hv
    refine OnePoint.continuous_map h.continuous ?_
    rw [Filter.coclosedCompact_eq_cocompact, Filter.coclosedCompact_eq_cocompact]
    exact h.tendsto_cocompact
  refine ⟨⟨fun t => OnePoint.map (fun c : ℝ => c • v) (circleQuot (p t)),
    hc.comp (circleQuot.continuous.comp p.continuous)⟩, ?_, ?_, fun t => ?_⟩
  · show OnePoint.map (fun c : ℝ => c • v) (circleQuot (p 0)) = _
    rw [p.source, hs, OnePoint.map_some, zero_smul]
  · show OnePoint.map (fun c : ℝ => c • v) (circleQuot (p 1)) = _
    rw [p.target, circleQuot_one, OnePoint.map_infty]
  · show OnePoint.map (fun c : ℝ => c • v) (circleQuot (p t)) = _ ∨
      ∃ c : ℝ, OnePoint.map (fun c : ℝ => c • v) (circleQuot (p t)) = _
    induction circleQuot (p t) using OnePoint.rec with
    | infty => exact Or.inl rfl
    | coe c => exact Or.inr ⟨c, rfl⟩

/-- The inclusion of the origin in the sphere of a representation with a nonzero fixed vector is
zero on homotopy groups. -/
theorem map_sphereOrigin_eq_zero {G : Type} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    {m : ℕ} (ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ) (hρ : Continuous ρ) {v : Fin m → ℝ}
    (hv : v ≠ 0) (hfix : ∀ g, (ρ g).1 *ᵥ v = v) {U : Type} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] {𝒰 : GUniverse G U} (k : ℤ) (T : 𝒰.indexingSet)
    (hT : ∀ g, ∀ t ∈ T.1, 𝒰.act g t = t) (hk : Module.finrank ℝ T.1 = (-k).toNat)
    (Y : OrthogonalGSpectrum.{0} G) :
    (homotopyFunctor k T hT hk).map ((sphereOrigin ρ hρ).app Y) = 0 := by
  obtain ⟨γ, h₀, h₁, hγ⟩ := exists_ray hv
  refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => Eq.trans ?_
    (map_zero ((homotopyFunctor k T hT hk).map ((sphereOrigin ρ hρ).app Y)).hom))
  refine map_eq_map (fun W => ⟨fun x => SmashProduct.mk _ _ x.2 (γ x.1),
    continuous_quot_mk.comp (by fun_prop)⟩) (fun W x => congrArg (SmashProduct.mk _ _ _) h₀)
    (fun W x => Quot.sound ⟨Or.inr h₁, Or.inr rfl⟩)
    (fun W t => Quot.sound ⟨Or.inl rfl, Or.inr rfl⟩)
    (fun W t g _ x => ?_) x _
  have h : γ t = OnePoint.map ((ρ g).1 *ᵥ ·) (γ t) := by
    obtain h | ⟨c, h⟩ := hγ t <;> rw [h]
    · rfl
    · rw [OnePoint.map_some, Matrix.mulVec_smul, hfix]
  exact congrArg (SmashProduct.mk _ _ _) h

/-- **Transfers from subgroups that fix a vector.** If a nonzero vector of the tangent space of
`G/H` is fixed by `H`, the transfer from `H` to `G` is zero. -/
theorem transfer_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*}
    [TopologicalSpace M] {J : ModelWithCorners ℝ E M} {G : Type} [Group G] [TopologicalSpace G]
    [ChartedSpace M G] [LieGroup J ∞ G] [IsTopologicalGroup G] [CompactSpace G] {H : Subgroup G}
    [CompactSpace H] {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {𝒰 : GUniverse G U} (D : TransferData J 𝒰 H) {v : Fin D.dim → ℝ} (hv : v ≠ 0)
    (hfix : ∀ h, (D.ρ h).1 *ᵥ v = v) (k : ℤ) (X : OrthogonalGSpectrum.{0} G)
    [IsIso ((D.wirthmuller k).app ((restrict H).obj X))] : D.transfer k X = 0 := by
  rw [TransferData.transfer, map_sphereOrigin_eq_zero D.ρ D.continuous_ρ hv hfix,
    Limits.zero_comp]

/-- The transfers from the finite subgroups of the circle to the circle vanish. -/
theorem transfer_circleData (s : ℕ+) {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {𝒰 : GUniverse Circle U} (h : 𝒰.IsComplete) (k : ℤ) (X : OrthogonalGSpectrum.{0} Circle)
    [IsIso (((circleData s h).wirthmuller k).app ((restrict (rootsOfUnity s)).obj X))] :
    (circleData s h).transfer k X = 0 :=
  transfer_eq_zero _ (v := fun _ => 1) (fun e => one_ne_zero (congrFun e (0 : Fin 1)))
    (fun _ => Matrix.one_mulVec _) k X

end ComplementaryLemmas.TransferMaps
