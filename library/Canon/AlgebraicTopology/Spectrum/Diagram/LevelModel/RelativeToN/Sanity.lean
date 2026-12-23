import Canon.AlgebraicTopology.Spectrum.Diagram.LevelModel.Relative.Sanity
import Canon.AlgebraicTopology.Spectrum.Diagram.LevelModel.RelativeToN
import Canon.Models.DiagramSpectra.ConstantMonoid

/-!
# Tests of the level model structure on `D`-spectra relative to `N`

The examples are over `D = N`, with the sphere monoid, where the spectra are prespectra.
-/

noncomputable section

namespace DiagramSpectraSanity

open CategoryTheory MonoidalCategory KTop KTopStar Topology DiagramSpectra
open DiagramSpectraModels

universe w

section General

variable {D : Type w} [Category.{0} D] [∀ d e : D, TopologicalSpace (d ⟶ e)] [MonoidalCategory D]
  {S : DMonoid D} {ι : Discrete ℕ ⥤ D}

/-- A map with the universal property of `F_d i` lifts against `p` when `i` lifts against `p(d)`. -/
theorem hasLiftingProperty_of_isFreeMap {d : D} {A B : TObj.{0}} {i : A ⟶ B} {X Y : Spectra S}
    {f : X ⟶ Y} (hf : IsFreeMap d i f) {M M' : Spectra S} (p : M ⟶ M')
    [HasLiftingProperty i (p.app.app d)] : HasLiftingProperty f p := by
  obtain ⟨eX, eY, hX, hY, hfi⟩ := hf
  refine ⟨fun {t b} sq => ?_⟩
  have sq' : CommSq (eX M t) i (p.app.app d) (eY M' b) :=
    ⟨by rw [← hX, sq.w, hfi]⟩
  refine ⟨⟨⟨(eY M).symm sq'.lift, ?_, ?_⟩⟩⟩
  · apply (eX M).injective
    rw [hfi, Equiv.apply_symm_apply, sq'.fac_left]
  · apply (eY M').injective
    rw [hY, Equiv.apply_symm_apply, sq'.fac_right]

/-- The generating cofibrations are cofibrations. -/
theorem generatingQCofibrations_le :
    generatingQCofibrations (S := S) ι ≤ MatrixGroupSpectrum.qCofibrations ι := by
  rintro X Y f ⟨n, A, B, i, hi, hf⟩ M M' p hp
  have := generatingCofibrations_le_llp _ hi (p.app.app (ι.obj ⟨n⟩)) ⟨hp.1 n, hp.2 n⟩
  exact hasLiftingProperty_of_isFreeMap hf p

/-- The level fibrations lift against the generating acyclic cofibrations. -/
theorem levelFibrations_le_rlp :
    MatrixGroupSpectrum.levelFibrations (S := S) ι ≤ (generatingAcyclicQCofibrations ι).rlp := by
  rintro M M' p hp X Y f ⟨n, A, B, j, hj, hf⟩
  have h := hp n
  rw [← generatingAcyclicCofibrations_rlp] at h
  have := h _ hj
  exact hasLiftingProperty_of_isFreeMap hf p

/-- The generating acyclic cofibrations are cofibrations. -/
theorem generatingAcyclicQCofibrations_le :
    generatingAcyclicQCofibrations (S := S) ι ≤ MatrixGroupSpectrum.qCofibrations ι :=
  fun _ _ f hf _ _ p hp => levelFibrations_le_rlp p hp.2 f hf

/-- When every object is isomorphic to some `n`, testing at the `n` is testing at every object. -/
theorem classes_iff_of_skeleton (hι : ∀ d, ∃ n, Nonempty (ι.obj ⟨n⟩ ≅ d))
    {X Y : Spectra S} (f : X ⟶ Y) :
    (MatrixGroupSpectrum.levelEquivalences ι f ↔ ∀ d, weakHomotopyEquivalences (f.app.app d)) ∧
      (MatrixGroupSpectrum.levelFibrations ι f ↔ ∀ d, serreFibrations (f.app.app d)) := by
  have he : ∀ d, ∃ n, ∃ e : ι.obj ⟨n⟩ ≅ d,
      X.space.map e.inv ≫ f.app.app (ι.obj ⟨n⟩) ≫ Y.space.map e.hom = f.app.app d := fun d => by
    obtain ⟨n, ⟨e⟩⟩ := hι d
    refine ⟨n, e, ?_⟩
    rw [← f.app.naturality, ← Category.assoc, ← Functor.map_comp, e.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
  refine ⟨⟨fun h d => ?_, fun h n => h _⟩, ⟨fun h d => ?_, fun h n => h _⟩⟩ <;>
    obtain ⟨n, e, hn⟩ := he d <;> rw [← hn]
  · exact weakHomotopyEquivalences_comp (weakHomotopyEquivalences_of_iso (X.space.mapIso e.symm))
      (weakHomotopyEquivalences_comp (h n) (weakHomotopyEquivalences_of_iso (Y.space.mapIso e)))
  · exact serreFibrations_comp (serreFibrations_of_iso (X.space.mapIso e.symm))
      (serreFibrations_comp (h n) (serreFibrations_of_iso (Y.space.mapIso e)))

/-- The map from the point to `S` is free on the inclusion `(∂D⁰)₊ → (D⁰)₊` at the unit. -/
theorem isFreeMap_zeroMap_sphere :
    IsFreeMap (𝟙_ D) (addBasepointMap (TopCat.diskBoundaryInclusion.{0} 0).hom)
      (zeroMap (pointSpectrum S) (selfSpectrum S)) :=
  ⟨fromPointEquiv, fun M => (fromUnitEquiv M).trans (twoPointEquiv _).symm,
    fun _ _ _ _ => addBasepoint_hom_ext
      (ContinuousMap.ext fun x => (isEmpty_diskBoundary_zero.false x).elim),
    fun _ _ _ _ => addBasepoint_hom_ext (ContinuousMap.ext fun _ => rfl),
    fun _ _ => addBasepoint_hom_ext
      (ContinuousMap.ext fun x => (isEmpty_diskBoundary_zero.false x).elim)⟩

/-- The map from `S` to the point is free on the map of `S⁰` onto the point at the unit. -/
theorem isFreeMap_zeroMap_point :
    IsFreeMap (𝟙_ D)
      (extendPoint (ContinuousMap.const (TopCat.disk.{0} 0)
        (base (addBasepoint (TopCat.diskBoundary.{0} 0)).obj)))
      (zeroMap (selfSpectrum S) (pointSpectrum S)) :=
  ⟨fun M => (fromUnitEquiv M).trans (twoPointEquiv _).symm, fromPointEquiv,
    fun _ _ _ _ => addBasepoint_hom_ext (ContinuousMap.ext fun _ => rfl),
    fun _ _ _ _ => addBasepoint_hom_ext
      (ContinuousMap.ext fun x => (isEmpty_diskBoundary_zero.false x).elim),
    fun M g => addBasepoint_hom_ext (ContinuousMap.ext fun _ => by
      have hg : g = zeroMap _ _ := (fromPointEquiv M).injective
        (addBasepoint_hom_ext (ContinuousMap.ext fun x =>
          (isEmpty_diskBoundary_zero.false x).elim))
      subst hg
      exact (ap_base (fromPointEquiv M (zeroMap (pointSpectrum S) M)).hom).symm)⟩

end General

section Prespectra

attribute [local instance] homTopology

/-- A level fibration need not be a level equivalence. -/
theorem exists_levelFibration_not_levelEquivalence :
    ∃ (D : Type) (_ : Category.{0} D) (_ : ∀ d e : D, TopologicalSpace (d ⟶ e))
      (_ : MonoidalCategory D) (S : DMonoid D) (ι : Discrete ℕ ⥤ D) (X Y : Spectra S)
      (f : X ⟶ Y), MatrixGroupSpectrum.levelFibrations ι f ∧ ¬ MatrixGroupSpectrum.levelEquivalences ι f :=
  ⟨_, inferInstance, homTopology, inferInstance, sphereMonoid, 𝟭 _, _, _,
    levelZeroMap basepointInclusion.{0}, fun n => match n with
      | 0 => serreFibrations_basepointInclusion
      | _ + 1 => serreFibrations_of_iso (Iso.refl _),
    fun h => not_weakHomotopyEquivalences_basepointInclusion (h 0)⟩

/-- A level equivalence need not be a level fibration. -/
theorem exists_levelEquivalence_not_levelFibration :
    ∃ (D : Type) (_ : Category.{0} D) (_ : ∀ d e : D, TopologicalSpace (d ⟶ e))
      (_ : MonoidalCategory D) (S : DMonoid D) (ι : Discrete ℕ ⥤ D) (X Y : Spectra S)
      (f : X ⟶ Y), MatrixGroupSpectrum.levelEquivalences ι f ∧ ¬ MatrixGroupSpectrum.levelFibrations ι f :=
  ⟨_, inferInstance, homTopology, inferInstance, sphereMonoid, 𝟭 _, _, _,
    levelZeroMap intervalBase.{0}, fun n => match n with
      | 0 => weakHomotopyEquivalences_intervalBase
      | _ + 1 => weakHomotopyEquivalences_of_iso (Iso.refl _),
    fun h => not_serreFibrations_intervalBase (h 0)⟩

/-- A spectrum concentrated in degree zero sees only level zero. -/
theorem levelFibrations_levelZeroMap_iff {A B : TObj.{0}} (p : A ⟶ B) :
    MatrixGroupSpectrum.levelFibrations (𝟭 (Discrete ℕ)) (levelZeroMap p) ↔ serreFibrations p :=
  ⟨fun h => h 0, fun h n => match n with
    | 0 => h
    | _ + 1 => serreFibrations_of_iso (Iso.refl _)⟩

/-- `F₀` of `(∂D⁰)₊ → (D⁰)₊` is the map from the point to the sphere prespectrum, a generating
cofibration and so a cofibration. -/
theorem generatingQCofibrations_zeroMap_sphere :
    generatingQCofibrations (𝟭 (Discrete ℕ))
        (zeroMap (pointSpectrum sphereMonoid) (selfSpectrum sphereMonoid)) ∧
      MatrixGroupSpectrum.qCofibrations (𝟭 (Discrete ℕ))
        (zeroMap (pointSpectrum sphereMonoid) (selfSpectrum sphereMonoid)) :=
  have h : generatingQCofibrations (𝟭 (Discrete ℕ))
      (zeroMap (pointSpectrum sphereMonoid) (selfSpectrum sphereMonoid)) :=
    ⟨0, _, _, _, MorphismProperty.ofHoms.mk 0, isFreeMap_zeroMap_sphere⟩
  ⟨h, generatingQCofibrations_le _ h⟩

/-- The sphere prespectrum does not lift along the inclusion of the base point into `S⁰`. -/
theorem not_hasLiftingProperty_zeroMap_sphere :
    ¬ HasLiftingProperty (zeroMap (pointSpectrum sphereMonoid) (selfSpectrum sphereMonoid))
      (levelZeroMap basepointInclusion.{0}) := by
  intro h
  let one : twoPoint.{0}.obj.right := KTop.toK (Sum.inl PUnit.unit)
  have sq : CommSq (zeroMap (pointSpectrum sphereMonoid) (levelZero point.{0}))
      (zeroMap (pointSpectrum sphereMonoid) (selfSpectrum sphereMonoid))
      (levelZeroMap basepointInclusion.{0}) (fromUnit (levelZero twoPoint.{0}) one) :=
    ⟨(fromPointEquiv _).injective
      (addBasepoint_hom_ext (ContinuousMap.ext fun x =>
        (isEmpty_diskBoundary_zero.false x).elim))⟩
  have e := congrArg (fromUnitEquiv (levelZero twoPoint.{0})) sq.fac_right
  rw [fromUnitEquiv_comp] at e
  have e' : toContinuousMap basepointInclusion.{0} (base point.{0}.obj) = one :=
    (congrArg (toContinuousMap basepointInclusion.{0})
      (@Subsingleton.elim point.{0}.obj.right _ _ (fromUnitEquiv _ sq.lift))).trans
      (e.trans ((fromUnitEquiv (levelZero twoPoint.{0})).apply_symm_apply one))
  exact Sum.inr_ne_inl (congrArg KTop.fromK e')

/-- Some cofibration does not lift against every level fibration. -/
theorem exists_qCofibration_not_lifting :
    ∃ (D : Type) (_ : Category.{0} D) (_ : ∀ d e : D, TopologicalSpace (d ⟶ e))
      (_ : MonoidalCategory D) (S : DMonoid D) (ι : Discrete ℕ ⥤ D) (X Y X' Y' : Spectra S)
      (f : X ⟶ Y) (p : X' ⟶ Y'),
      MatrixGroupSpectrum.qCofibrations ι f ∧ MatrixGroupSpectrum.levelFibrations ι p ∧ ¬ HasLiftingProperty f p :=
  ⟨_, inferInstance, homTopology, inferInstance, sphereMonoid, 𝟭 _, _, _, _, _, _, _,
    generatingQCofibrations_zeroMap_sphere.2,
    (levelFibrations_levelZeroMap_iff _).2 serreFibrations_basepointInclusion,
    not_hasLiftingProperty_zeroMap_sphere⟩

/-- A level fibration lifts against the generating acyclic cofibrations, and need not against the
generating cofibrations. -/
theorem exists_levelFibration_not_rlp_generating :
    ∃ (D : Type) (_ : Category.{0} D) (_ : ∀ d e : D, TopologicalSpace (d ⟶ e))
      (_ : MonoidalCategory D) (S : DMonoid D) (ι : Discrete ℕ ⥤ D) (X Y : Spectra S)
      (p : X ⟶ Y), MatrixGroupSpectrum.levelFibrations ι p ∧ (generatingAcyclicQCofibrations ι).rlp p ∧
        ¬ (generatingQCofibrations ι).rlp p :=
  have hp := (levelFibrations_levelZeroMap_iff _).2 serreFibrations_basepointInclusion.{0}
  ⟨_, inferInstance, homTopology, inferInstance, sphereMonoid, 𝟭 _, _, _, _, hp,
    levelFibrations_le_rlp _ hp, fun h => not_hasLiftingProperty_zeroMap_sphere
      (h _ generatingQCofibrations_zeroMap_sphere.1)⟩

/-- The map from the sphere prespectrum to the point is not a cofibration. -/
theorem not_qCofibrations_zeroMap_point :
    ¬ MatrixGroupSpectrum.qCofibrations (𝟭 (Discrete ℕ))
      (zeroMap (selfSpectrum sphereMonoid) (pointSpectrum sphereMonoid)) := by
  intro h
  have : HasLiftingProperty (zeroMap (selfSpectrum sphereMonoid) (pointSpectrum sphereMonoid))
      (levelZeroMap intervalToPoint.{0}) := h _ ⟨fun n => match n with
      | 0 => weakHomotopyEquivalences_intervalToPoint
      | _ + 1 => weakHomotopyEquivalences_of_iso (Iso.refl _),
    (levelFibrations_levelZeroMap_iff _).2 serreFibrations_intervalToPoint⟩
  have sq : CommSq (fromUnit (levelZero interval.{0}) (ULift.up 1))
      (zeroMap (selfSpectrum sphereMonoid) (pointSpectrum sphereMonoid))
      (levelZeroMap intervalToPoint.{0}) (zeroMap _ _) :=
    ⟨(fromUnitEquiv _).injective (@Subsingleton.elim point.{0}.obj.right _ _ _)⟩
  have e := congrArg (fromUnitEquiv (levelZero interval.{0})) sq.fac_left
  have hl : sq.lift = zeroMap _ _ := (fromPointEquiv _).injective
    (addBasepoint_hom_ext (ContinuousMap.ext fun x => (isEmpty_diskBoundary_zero.false x).elim))
  rw [hl] at e
  exact zero_ne_one (congrArg ULift.down
    (e.trans ((fromUnitEquiv (levelZero interval.{0})).apply_symm_apply (ULift.up 1))))

/-- Not every free map is a generating cofibration. -/
theorem exists_freeMap_not_generating :
    ∃ (D : Type) (_ : Category.{0} D) (_ : ∀ d e : D, TopologicalSpace (d ⟶ e))
      (_ : MonoidalCategory D) (S : DMonoid D) (ι : Discrete ℕ ⥤ D) (X Y : Spectra S)
      (f : X ⟶ Y) (n : ℕ) (A B : TObj.{0}) (i : A ⟶ B),
      IsFreeMap (ι.obj ⟨n⟩) i f ∧ ¬ generatingQCofibrations ι f :=
  ⟨_, inferInstance, homTopology, inferInstance, sphereMonoid, 𝟭 _, _, _, _, 0, _, _, _,
    isFreeMap_zeroMap_point, fun h => not_qCofibrations_zeroMap_point
      (generatingQCofibrations_le _ h)⟩

/-- Every based map gives a free map of constant sequences in degree `0`. -/
theorem isFreeMap_constMap {A B : TObj.{0}} (j : A ⟶ B) :
    IsFreeMap (𝟙_ (Discrete ℕ)) j (constMap j) :=
  ⟨fromConstEquiv A, fromConstEquiv B, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩

/-- A map of constant sequences with target on `K₊`, `K` non-empty, is not free in degree `1`. -/
theorem not_isFreeMap_constMap_one {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (k : K) {A A' B : TObj.{0}} (j : A ⟶ addBasepoint K) (j' : A' ⟶ B) :
    ¬ IsFreeMap (⟨1⟩ : Discrete ℕ) j' (constMap j) := by
  rintro ⟨-, eY, -, -, -⟩
  let one : twoPoint.{0}.obj.right := KTop.toK (Sum.inl PUnit.unit)
  let e := (eY (atZero twoPoint.{0})).symm.trans
    (fromConstEquiv (addBasepoint K) (atZero twoPoint.{0}))
  have hs : ∀ u v : B ⟶ (atZero twoPoint.{0}).space.obj ⟨1⟩, u = v := fun u v =>
    hom_ext_toContinuousMap (ContinuousMap.ext fun _ =>
      @Subsingleton.elim pointObj.obj.right _ _ _)
  have h := congrArg (fun g : addBasepoint K ⟶ twoPoint.{0} => restrictPoint g k)
    (e.symm.injective (hs (e.symm (extendPoint (ContinuousMap.const K one)))
      (e.symm (extendPoint (ContinuousMap.const K (base twoPoint.{0}.obj))))))
  exact Sum.inl_ne_inr (congrArg KTop.fromK h)

/-- Each degree of `N` contributes generators: a generating cofibration and a generating acyclic
cofibration need not be free in the degree of `0`. -/
theorem exists_generating_not_free_zero :
    ∃ (D : Type) (_ : Category.{0} D) (_ : ∀ d e : D, TopologicalSpace (d ⟶ e))
      (_ : MonoidalCategory D) (S : DMonoid D) (ι : Discrete ℕ ⥤ D),
      (∃ (X Y : Spectra S) (f : X ⟶ Y), generatingQCofibrations ι f ∧
        ∀ (A B : TObj.{0}) (i : A ⟶ B), ¬ IsFreeMap (ι.obj ⟨0⟩) i f) ∧
      ∃ (X Y : Spectra S) (f : X ⟶ Y), generatingAcyclicQCofibrations ι f ∧
        ∀ (A B : TObj.{0}) (i : A ⟶ B), ¬ IsFreeMap (ι.obj ⟨0⟩) i f := by
  refine ⟨Discrete ℕ, inferInstance, homTopology, inferInstance, constMonoid,
    Discrete.functor fun n => (⟨1 - n⟩ : Discrete ℕ),
    ⟨_, _, constMap (addBasepointMap (TopCat.diskBoundaryInclusion.{0} 0).hom), ?_, ?_⟩,
    ⟨_, _, constMap (addBasepointMap
      (⟨fun x => (x, 0), by fun_prop⟩ : C(TopCat.disk.{0} 0, TopCat.disk.{0} 0 × unitInterval))),
      ?_, ?_⟩⟩
  · exact ⟨1, _, _, _, MorphismProperty.ofHoms.mk 0, isFreeMap_constMap _⟩
  · exact fun A B i => not_isFreeMap_constMap_one ⟨⟨0, by simp⟩⟩ _ i
  · exact ⟨1, _, _, _, MorphismProperty.ofHoms.mk 0, isFreeMap_constMap _⟩
  · exact fun A B i => not_isFreeMap_constMap_one (⟨⟨0, by simp⟩⟩, 0) _ i

/-- Level zero is tested: a map can be a weak homotopy equivalence at every positive level and
not be a level equivalence. -/
theorem exists_positive_not_levelEquivalence :
    ∃ (D : Type) (_ : Category.{0} D) (_ : ∀ d e : D, TopologicalSpace (d ⟶ e))
      (_ : MonoidalCategory D) (S : DMonoid D) (ι : Discrete ℕ ⥤ D) (X Y : Spectra S)
      (f : X ⟶ Y), (∀ n : ℕ, weakHomotopyEquivalences (f.app.app (ι.obj ⟨n + 1⟩))) ∧
        ¬ MatrixGroupSpectrum.levelEquivalences ι f :=
  ⟨_, inferInstance, homTopology, inferInstance, sphereMonoid, 𝟭 _, _, _,
    levelZeroMap basepointInclusion.{0}, fun _ => weakHomotopyEquivalences_of_iso (Iso.refl _),
    fun h => not_weakHomotopyEquivalences_basepointInclusion (h 0)⟩

end Prespectra

/-- The morphism sets `[X, Y]` of the homotopy category are those of the localization at the weak
equivalences of the structure. -/
theorem levelHom_eq {D : Type w} [Category.{0} D] [∀ d e : D, TopologicalSpace (d ⟶ e)]
    [MonoidalCategory D] {S : DMonoid D} (ι : Discrete ℕ ⥤ D) (X Y : Spectra S) :
    levelHom ι X Y =
      ((MatrixGroupSpectrum.levelEquivalences ι).Q.obj X ⟶
        (MatrixGroupSpectrum.levelEquivalences ι).Q.obj Y) :=
  rfl

end DiagramSpectraSanity

end
