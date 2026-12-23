import Canon.Lemmas.DerivedGeometry.ArtinStack.AffineFibreProduct
import Canon.Lemmas.DerivedGeometry.ArtinStack.LevelEquivalences

/-!
# Artin stacks of all levels are well defined

A stack that is Artin of level `n` is Artin of every higher level, and the same affines are smooth
over it at all these levels.  So whether an affine is smooth over an Artin stack may be tested at
any level of the stack.

The reason is that the fibre product of two affines over `Y` is a base change of the diagonal of `Y`
to an affine, that of the coproduct of their algebras, and so has a smaller level than `Y`.

## Main results

* `DerivedGeometry.IsArtinOfLevel.fibreProduct`: fibre products of affines.
* `DerivedGeometry.IsArtinOfLevel.mono`: Artin stacks of higher levels.
* `DerivedGeometry.IsArtinOfLevel.isSmoothOfLevel_iff`: smooth affines at two levels.
* `DerivedGeometry.Prestack.isSmoothOver_iff`: smooth affines over an Artin stack.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
open CategoryTheory.Limits (pullback)

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {Y : Over (animatedAlgebras k)}

/-- **The fibre product of two affines** over a prestack is a base change of the diagonal. -/
theorem exists_isEquivalence_diagonalFibre_fibreProduct (hY : leftFibrations Y.hom)
    (y z : AffineOver Y) : ∃ (p : (fibreProduct Y.hom Y.hom : SSet.{u + 1}) _⦋0⦌)
      (Φ : diagonalFibre Y p ⟶ y.fibreProduct z), InfinityCat.IsEquivalence Φ.left := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory Y.left := quasicategory_of_leftFibrations hY
  have hW := leftFibrations_fibreProduct_self hY
  have : Quasicategory (fibreProduct Y.hom Y.hom : SSet.{u + 1}) :=
    quasicategory_of_leftFibrations hW
  have hy : leftFibrations y.toStack := altSlice.leftFibrations_forget _
  have hz : leftFibrations z.toStack := altSlice.leftFibrations_forget _
  have hyq := MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hy hY
  have hzq := MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hz hY
  -- the pairs of points of the two affines over one algebra form an affine
  obtain ⟨_, hs, es⟩ := exists_slice_vertex (Y.hom.app _ y)
  obtain ⟨_, ht, et⟩ := exists_slice_vertex (Y.hom.app _ z)
  obtain ⟨_, hw⟩ := FurtherNotions.exists_isStronglyInitial_slices (Y.hom.app _ y) (Y.hom.app _ z)
  obtain ⟨r, hr, -⟩ := leftFibrations.exists_isStronglyInitial_pullback
    (altSlice.leftFibrations_forget _) (altSlice.leftFibrations_forget _) hyq hzq hs ht
    (HomInitial.isStronglyInitial_identity y) (HomInitial.isStronglyInitial_identity z)
    ((congrArg (Y.hom.app _) (SSet.yonedaEquiv_const y)).trans es.symm)
    ((congrArg (Y.hom.app _) (SSet.yonedaEquiv_const z)).trans et.symm) hw
  let e := (isPullback_fibreProduct Y.hom Y.hom).isoPullback
  let τ := pullback.map (y.toStack ≫ Y.hom) (z.toStack ≫ Y.hom) Y.hom Y.hom y.toStack z.toStack
    (𝟙 _) (Category.comp_id _) (Category.comp_id _)
  have hτ : leftFibrations τ :=
    MorphismProperty.pullbackMap (P := leftHornInclusions.{u + 1}.rlp) hy hz rfl rfl
  let p : (fibreProduct Y.hom Y.hom : SSet.{u + 1}) _⦋0⦌ := e.inv.app _ (τ.app _ r)
  let σ := altSlice.forget (SSet.const p : Δ[0] ⟶ (fibreProduct Y.hom Y.hom : SSet.{u + 1}))
  have hσ : leftFibrations σ := altSlice.leftFibrations_forget _
  -- which is equivalent to the affine of a pair of points of the prestack
  have hp := HomInitial.isStronglyInitial_identity p
  obtain ⟨g, hg, hgr⟩ := leftFibrations.exists_map_of_isStronglyInitial hτ (σ ≫ e.hom) hp r (by
    have h := congrArg (fun φ => φ.app _ (τ.app _ r)) e.inv_hom_id
    exact h.symm.trans (congrArg (e.hom.app _) (SSet.yonedaEquiv_const p)).symm)
  have := quasicategory_of_leftFibrations (leftFibrations_diagonalObj hY)
  have hge : InfinityCat.IsEquivalence g := leftFibrations.isEquivalence_of_isStronglyInitial
    (MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hσ (MorphismProperty.of_isIso _ _))
    hτ g hg hp (hgr ▸ hr)
  -- the diagonal pulls these back to equivalent prestacks
  have hd : 𝟙 Y.left ≫ pullback.diagonal Y.hom = diagonal Y.hom ≫ e.hom := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, IsPullback.isoPullback_hom_fst, pullback.diagonal_fst]
      rfl
    · rw [Category.assoc, Category.assoc, IsPullback.isoPullback_hom_snd, pullback.diagonal_snd]
      rfl
  let sq := isPullback_fibreProduct (diagonal Y.hom) σ
  have sq' : IsPullback (pullback.fst y.toStack z.toStack ≫ y.toStack) _
    (pullback.diagonal Y.hom) τ := Limits.pullback_map_diagonal_isPullback _ _ _
  let Φ : (pointFibreProduct (diagonal Y.hom) p : SSet.{u + 1}) ⟶ pullback y.toStack z.toStack :=
    sq'.lift (((pointFibreProduct (diagonal Y.hom) p).ι ≫ fst _ _) ≫ 𝟙 _)
      (((pointFibreProduct (diagonal Y.hom) p).ι ≫ snd _ _) ≫ g) ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) hd).trans ((sq.w_assoc e.hom).trans
          ((congrArg (_ ≫ ·) hg).symm.trans (Category.assoc _ _ _).symm))))
  have h₁ : Φ ≫ pullback.fst _ _ ≫ y.toStack =
      ((pointFibreProduct (diagonal Y.hom) p).ι ≫ fst _ _) ≫ 𝟙 _ := sq'.lift_fst _ _ _
  have hΦ : InfinityCat.IsEquivalence Φ := isEquivalence_of_isPullback sq sq' hσ hτ
    (isEquivalence_of_isIso e.hom) (isEquivalence_of_isIso (𝟙 _)) hd hge hg h₁ (sq'.lift_snd _ _ _)
  have := hΦ.2.1
  let e' := (isPullback_fibreProduct y.toStack z.toStack).isoPullback
  refine ⟨p, Over.homMk (Φ ≫ e'.inv) ?_, hΦ.comp (isEquivalence_of_isIso e'.inv)⟩
  have h₂ := congrArg (Φ ≫ · ≫ y.toStack ≫ Y.hom)
    (isPullback_fibreProduct y.toStack z.toStack).isoPullback_inv_fst
  have h₃ := congrArg (· ≫ Y.hom) h₁
  simp only [Category.assoc, Category.id_comp] at h₂ h₃
  exact (Category.assoc _ _ _).trans (h₂.trans h₃)

/-- **The fibre product over an Artin stack of two affines** has a smaller level. -/
theorem IsArtinOfLevel.fibreProduct {n : ℕ} (hY : leftFibrations Y.hom)
    (h : IsArtinOfLevel (n + 1) Y) (y z : AffineOver Y) : IsArtinOfLevel n (y.fibreProduct z) :=
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hY
  let ⟨p, Φ, hΦ⟩ := exists_isEquivalence_diagonalFibre_fibreProduct hY y z
  isArtinOfLevel_of_isEquivalence n (leftFibrations_diagonalFibre hY p)
    (leftFibrations_fibreProduct hY y z) Φ hΦ (h.1 p)

/-- Affine stacks have affine diagonal. -/
theorem IsArtinOfLevel.hasAffineDiagonal (hY : leftFibrations Y.hom) (h : IsArtinOfLevel 0 Y) :
    HasAffineDiagonal Y.hom :=
  hasAffineDiagonal_of_exists_isStronglyInitial hY h

/-- The affines smooth over a stack of level `n` are those smooth of level `n + 1`. -/
theorem IsArtinOfLevel.isSmoothOfLevel_succ_iff (n : ℕ) : ∀ {Y : Over (animatedAlgebras k)},
    leftFibrations Y.hom → IsArtinOfLevel n Y → ∀ {y : AffineOver Y},
      (IsSmoothOfLevel (n + 1) Y y ↔ IsSmoothOfLevel n Y y) := by
  induction n with
  | zero =>
    intro Y hY h y
    have hy := FurtherNotions.isAffineMorphism_forget (X := ⟨Y, hY⟩) (h.hasAffineDiagonal hY) y
    exact (isSmoothOfLevel_iff_of_isAffineMorphism hY hy).trans
      (isSmoothOfLevel_iff_of_isAffineMorphism hY hy).symm
  | succ n ih =>
    intro Y hY h y
    have := animatedAlgebras.quasicategory k
    have := quasicategory_of_leftFibrations hY
    exact forall₂_congr fun z w => imp_congr_left
      (ih (leftFibrations_fibreProduct hY y z) (h.fibreProduct hY y z))

/-- The initial point of an affine stack covers it. -/
theorem isJointlySurjective_of_isStronglyInitial {c : AffineOver Y} (hc : IsStronglyInitial c) :
    IsJointlySurjective (animatedAlgebras.piZero k) Y.hom fun _ : PUnit.{u + 2} => c := by
  intro y p
  obtain ⟨e⟩ := hc.nonempty_edge y
  refine ⟨PUnit.unit, y, SSet.Edge.id y, e, p, ?_⟩
  rw [show pointMap (animatedAlgebras.piZero k) Y.hom (SSet.Edge.id y) = 𝟙 _ by
    rw [pointMap, SSet.Edge.map_id]
    exact nerve.homEquiv_id _]
  rfl

/-- A stack of level `n` has level `n + 1`. -/
theorem IsArtinOfLevel.succ (n : ℕ) : ∀ {Y : Over (animatedAlgebras k)}, leftFibrations Y.hom →
    IsArtinOfLevel n Y → IsArtinOfLevel (n + 1) Y := by
  induction n with
  | zero =>
    intro Y hY h
    obtain ⟨c, hc⟩ := id h
    exact ⟨h.hasAffineDiagonal hY, PUnit, inferInstance, fun _ => c,
      fun _ => (isSmoothOfLevel_of_isStronglyInitial 1 hY hc).1,
      isJointlySurjective_of_isStronglyInitial hc⟩
  | succ n ih =>
    intro Y hY h
    obtain ⟨hd, ι, hι, v, hv, hj⟩ := id h
    exact ⟨fun z => ih (leftFibrations_diagonalFibre hY z) (hd z), ι, hι, v,
      fun i => (isSmoothOfLevel_succ_iff (n + 1) hY h).2 (hv i), hj⟩

/-- **A stack of level `m` has every higher level.** -/
theorem IsArtinOfLevel.mono {m n : ℕ} (hY : leftFibrations Y.hom) (h : IsArtinOfLevel m Y)
    (hmn : m ≤ n) : IsArtinOfLevel n Y :=
  Nat.le_induction h (fun _ _ => succ _ hY) n hmn

/-- **Whether an affine is smooth over an Artin stack** does not depend on the level of the stack
at which this is tested. -/
theorem IsArtinOfLevel.isSmoothOfLevel_iff {m n : ℕ} (hY : leftFibrations Y.hom)
    (hm : IsArtinOfLevel m Y) (hn : IsArtinOfLevel n Y) {y : AffineOver Y} :
    IsSmoothOfLevel m Y y ↔ IsSmoothOfLevel n Y y := by
  wlog hmn : m ≤ n
  · exact (this hY hn hm (le_of_not_ge hmn)).symm
  · induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ n hmn ih =>
      have h := hm.mono hY hmn
      exact (ih h).trans (isSmoothOfLevel_succ_iff n hY h).symm

/-- **Smooth affines over an Artin stack** may be tested at any level of the stack. -/
theorem Prestack.isSmoothOver_iff {Y : Prestack k} (hY : IsDerivedStack Y.obj) {n : ℕ}
    (h : IsArtinOfLevel n Y.obj) {y : AffineOver Y.obj} :
    IsSmoothOver Y y ↔ IsSmoothOfLevel n Y.obj y := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  have hs := h.succ n Y.property
  refine ⟨fun ⟨_, m, hm, hy⟩ => ?_, fun hy => ⟨.inl hY, n, hs.fibreProduct Y.property y,
    (h.isSmoothOfLevel_succ_iff n Y.property).2 hy⟩⟩
  have hF := leftFibrations_fibreProduct Y.property y
  exact (h.isSmoothOfLevel_iff Y.property (hs.mono Y.property (Nat.succ_le_succ
    (Nat.le_add_right n m)))).2 fun z w hw => hy z w
      (((hm z).isSmoothOfLevel_iff (hF z) ((hm z).mono (hF z) (Nat.le_add_left m n))).2 hw)

end DerivedGeometry
