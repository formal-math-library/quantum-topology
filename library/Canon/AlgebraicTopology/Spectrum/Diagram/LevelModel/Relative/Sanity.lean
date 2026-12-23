import Canon.AlgebraicTopology.Spectrum.Diagram.LevelModel.Relative
import Canon.AlgebraicTopology.LoopSpace.Recognition.Sanity
import Canon.Lemmas.Topology.OneObjectBasedSpace
import Canon.Topology.CWComplex.Classical.Relative.Sanity
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Tests of the relative level model structure on `D`-spaces
-/

section

universe u w

open CategoryTheory MonoidalCategory Topology unitInterval

attribute [local instance] KTopStar.instMonoidalT KTopStar.instSymmetricT

namespace KTopStar

variable {K L : Type u} [TopologicalSpace K] [TopologicalSpace L] [CompactSpace K] [T2Space K]
  [CompactSpace L] [T2Space L] {A B : TObj.{u}}

theorem weakHomotopyEquivalences_comp {C : TObj.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (hf : weakHomotopyEquivalences f) (hg : weakHomotopyEquivalences g) :
    weakHomotopyEquivalences (f ≫ g) :=
  WeakHomotopyEquivSanity.comp hg hf

/-- The radial homeomorphism of the disk `Dⁿ` onto the cube `Iⁿ`. -/
noncomputable def diskCube (n : ℕ) : TopCat.disk.{u} n ≃ₜ (I^(Fin n)) :=
  Homeomorph.ulift.trans ((EuclideanSpace.diskCubeHomeomorph n).trans
    { toFun := fun x i => ⟨(x.1 i + 1) / 2, by
        have h := (dist_pi_le_iff zero_le_one).1 x.2 i
        rw [Real.dist_eq, Pi.zero_apply, sub_zero, abs_le] at h
        constructor <;> linarith [h.1, h.2]⟩
      invFun := fun c => ⟨fun i => 2 * (c i : ℝ) - 1, (dist_pi_le_iff zero_le_one).2 fun i => by
        rw [Real.dist_eq, Pi.zero_apply, sub_zero, abs_le]
        constructor <;> linarith [(c i).2.1, (c i).2.2]⟩
      left_inv := fun x => Subtype.ext (funext fun i => by dsimp; ring)
      right_inv := fun c => funext fun i => Subtype.ext (by dsimp; ring)
      continuous_toFun := continuous_pi fun i => Continuous.subtype_mk
        ((((continuous_apply i).comp continuous_subtype_val).add continuous_const).div_const 2) _
      continuous_invFun := by fun_prop })

theorem diskCube_mem_boundary_iff (n : ℕ) (x : TopCat.disk.{u} n) :
    diskCube n x ∈ Cube.boundary (Fin n) ↔
      (x.down : EuclideanSpace ℝ (Fin n)) ∈ Metric.sphere 0 1 := by
  have hb := RelativeSanity.mem_ball_diskCubeHomeomorph_iff n x.down
  set y := EuclideanSpace.diskCubeHomeomorph n x.down with hy
  rw [Metric.mem_ball, Metric.mem_ball, dist_pi_lt_iff one_pos] at hb
  have hx : dist (x.down : EuclideanSpace ℝ (Fin n)) 0 ≤ 1 := x.down.2
  constructor
  · rintro ⟨i, hi⟩
    refine le_antisymm hx (le_of_not_gt fun hlt => ?_)
    have h := hb.2 hlt i
    rw [Real.dist_eq, Pi.zero_apply, sub_zero, abs_lt] at h
    rcases hi with hi | hi <;>
    · have hi' : ((y.1 i + 1) / 2 : ℝ) = _ := congrArg Subtype.val hi
      simp only [Set.Icc.coe_zero, Set.Icc.coe_one] at hi'
      linarith
  · intro hs
    by_contra hc
    have : dist (x.down : EuclideanSpace ℝ (Fin n)) 0 < 1 := hb.1 fun i => by
      have hle := (dist_pi_le_iff zero_le_one).1 y.2 i
      refine lt_of_le_of_ne hle fun he => hc ⟨i, ?_⟩
      rw [Real.dist_eq, Pi.zero_apply, sub_zero] at he
      rcases abs_eq (zero_le_one (α := ℝ)) |>.1 he with he | he
      · exact Or.inr (Subtype.ext (show (y.1 i + 1) / 2 = (1 : ℝ) by rw [he]; norm_num))
      · exact Or.inl (Subtype.ext (show (y.1 i + 1) / 2 = (0 : ℝ) by rw [he]; norm_num))
    exact this.ne hs

/-- The boundary sphere of the disk is the boundary of the cube. -/
noncomputable def diskCubeBoundary (n : ℕ) :
    TopCat.diskBoundary.{u} n ≃ₜ Cube.boundary (Fin n) where
  toFun b := ⟨diskCube.{u} n (TopCat.diskBoundaryInclusion n b),
    (diskCube_mem_boundary_iff n _).2 b.down.2⟩
  invFun c := ⟨⟨(((diskCube.{u} n).symm c.1).down : EuclideanSpace ℝ (Fin n)),
    (diskCube_mem_boundary_iff n _).1 (by rw [Homeomorph.apply_symm_apply]; exact c.2)⟩⟩
  left_inv b := by
    apply ULift.ext
    apply Subtype.ext
    exact congrArg (fun d : TopCat.disk.{u} n => (d.down : EuclideanSpace ℝ (Fin n)))
      ((diskCube.{u} n).symm_apply_apply (TopCat.diskBoundaryInclusion n b))
  right_inv c := Subtype.ext ((diskCube.{u} n).apply_symm_apply c.1)
  continuous_toFun := Continuous.subtype_mk
    ((diskCube.{u} n).continuous.comp (TopCat.diskBoundaryInclusion n).hom.continuous) _
  continuous_invFun := continuous_uliftUp.comp (Continuous.subtype_mk
    (continuous_subtype_val.comp (continuous_uliftDown.comp
      ((diskCube.{u} n).symm.continuous.comp continuous_subtype_val))) _)

/-- Lifting against every `(∂Dⁿ)₊ → (Dⁿ)₊` is filling every square from `∂Iⁿ → Iⁿ`. -/
theorem generatingCofibrations_rlp_iff (p : A ⟶ B) :
    generatingCofibrations.rlp p ↔
      DeltaGeneratedQuillen.HasCubeLifts (toContinuousMap p) := by
  constructor
  · intro hp n f F h
    obtain ⟨G, hG, hGp⟩ := (hasLiftingProperty_addBasepointMap_iff _ p).1
      (hp _ (MorphismProperty.ofHoms.mk n)) (f.comp (diskCubeBoundary.{u} n : C(_, _)))
      (F.comp (diskCube.{u} n : C(_, _))) fun b => h (diskCubeBoundary.{u} n b)
    refine ⟨G.comp ((diskCube.{u} n).symm : C(_, _)), fun b => ?_, ContinuousMap.ext fun c => ?_⟩
    · have := hG ((diskCubeBoundary.{u} n).symm b)
      rw [ContinuousMap.comp_apply] at this
      exact this.trans (congrArg f ((diskCubeBoundary.{u} n).apply_symm_apply b))
    · exact (ContinuousMap.congr_fun hGp ((diskCube.{u} n).symm c)).trans
        (congrArg F ((diskCube.{u} n).apply_symm_apply c))
  · rintro hp _ _ _ ⟨n⟩
    rw [hasLiftingProperty_addBasepointMap_iff]
    intro g H h
    obtain ⟨L, hL, hLp⟩ := hp n (g.comp ((diskCubeBoundary.{u} n).symm : C(_, _)))
      (H.comp ((diskCube.{u} n).symm : C(_, _))) fun b => h ((diskCubeBoundary.{u} n).symm b)
    refine ⟨L.comp (diskCube.{u} n : C(_, _)), fun k => ?_, ContinuousMap.ext fun c => ?_⟩
    · exact (hL (diskCubeBoundary.{u} n k)).trans
        (congrArg g ((diskCubeBoundary.{u} n).symm_apply_apply k))
    · exact (ContinuousMap.congr_fun hLp (diskCube.{u} n c)).trans
        (congrArg H ((diskCube.{u} n).symm_apply_apply c))

/-- Lifting against every `(Dⁿ)₊ → (Dⁿ × I)₊` is being a Serre fibration. -/
theorem generatingAcyclicCofibrations_rlp :
    generatingAcyclicCofibrations.{u}.rlp = serreFibrations := by
  ext A B p
  constructor
  · intro hp n g H h
    obtain ⟨G, hG, hGp⟩ := (hasLiftingProperty_addBasepointMap_iff _ p).1
      (hp _ (MorphismProperty.ofHoms.mk n)) (g.comp (diskCube.{u} n : C(_, _)))
      (H.comp ⟨fun q => (diskCube.{u} n q.1, q.2), by fun_prop⟩) fun k => h (diskCube.{u} n k)
    refine ⟨G.comp ⟨fun q => ((diskCube.{u} n).symm q.1, q.2), by fun_prop⟩, fun c => ?_,
      ContinuousMap.ext fun q => ?_⟩
    · exact (hG ((diskCube.{u} n).symm c)).trans (congrArg g ((diskCube.{u} n).apply_symm_apply c))
    · exact (ContinuousMap.congr_fun hGp ((diskCube.{u} n).symm q.1, q.2)).trans
        (congrArg (fun c => H (c, q.2)) ((diskCube.{u} n).apply_symm_apply q.1))
  · rintro hp _ _ _ ⟨n⟩
    rw [hasLiftingProperty_addBasepointMap_iff]
    intro g H h
    obtain ⟨G, hG, hGp⟩ := hp n (g.comp ((diskCube.{u} n).symm : C(_, _)))
      (H.comp ⟨fun q => ((diskCube.{u} n).symm q.1, q.2), by fun_prop⟩) fun c =>
        h ((diskCube.{u} n).symm c)
    refine ⟨G.comp ⟨fun q => (diskCube.{u} n q.1, q.2), by fun_prop⟩, fun k => ?_,
      ContinuousMap.ext fun q => ?_⟩
    · exact (hG (diskCube.{u} n k)).trans (congrArg g ((diskCube.{u} n).symm_apply_apply k))
    · exact (ContinuousMap.congr_fun hGp (diskCube.{u} n q.1, q.2)).trans
        (congrArg (fun c => H (c, q.2)) ((diskCube.{u} n).symm_apply_apply q.1))

/-- An acyclic Serre fibration fills every square from `∂Iⁿ → Iⁿ`. -/
theorem hasCubeLifts_of_weakHomotopyEquivalences (p : A ⟶ B) (hw : weakHomotopyEquivalences p)
    (hp : serreFibrations p) : DeltaGeneratedQuillen.HasCubeLifts (toContinuousMap p) :=
  DeltaGeneratedQuillen.hasCubeLifts_of_bijective hp hw.1.2 hw.2

/-- The generating cofibrations of `T` lift against its acyclic fibrations. -/
theorem generatingCofibrations_le_llp :
    generatingCofibrations.{u} ≤ (weakHomotopyEquivalences ⊓ serreFibrations).llp :=
  fun _ _ _ hi _ _ p hp =>
    (generatingCofibrations_rlp_iff p).2 (hasCubeLifts_of_weakHomotopyEquivalences p hp.1 hp.2)
      _ hi

end KTopStar

namespace HomotopicalAlgebra

open CategoryTheory.EnrichedDiagram

variable {D : Type w} [EnrichedCategory KTopStar.TObj.{u} D] {C C' : Set D}
  {X Y : EnrichedDiagram KTopStar.TObj.{u} D}

/-- Lifting against the maps `F_c i` is lifting against `i` at every level `c ∈ C`: the right
lifting property against the generating q-cofibrations is filling cubes levelwise. -/
theorem relativeGeneratingQCofibrations_rlp_iff (p : X ⟶ Y) :
    (relativeGeneratingQCofibrations C).rlp p ↔
      ∀ c ∈ C, DeltaGeneratedQuillen.HasCubeLifts
        (KTopStar.toContinuousMap ((evaluation c).map p)) := by
  constructor
  · intro hp c hc
    refine (KTopStar.generatingCofibrations_rlp_iff _).1 fun _ _ i hi => ?_
    rw [← (freeAdjunction c).hasLiftingProperty_iff]
    exact hp _ ⟨c, hc, MorphismProperty.map_mem_strictMap _ _ _ hi⟩
  · rintro hp _ _ f ⟨c, hc, hf⟩
    cases hf with
    | map hi =>
      rw [(freeAdjunction c).hasLiftingProperty_iff]
      exact (KTopStar.generatingCofibrations_rlp_iff _).2 (hp c hc) _ hi

/-- The generating q-cofibrations are q-cofibrations. -/
theorem relativeGeneratingQCofibrations_le :
    relativeGeneratingQCofibrations C ≤ relativeQCofibrations C := by
  intro A B f hf X Y p hp
  exact (relativeGeneratingQCofibrations_rlp_iff p).2
    (fun c hc => KTopStar.hasCubeLifts_of_weakHomotopyEquivalences _ (hp.1 c hc) (hp.2 c hc))
    f hf

/-- The maps with the right lifting property against the generating acyclic q-cofibrations are
exactly the relative level fibrations. -/
theorem relativeGeneratingAcyclicQCofibrations_rlp :
    (relativeGeneratingAcyclicQCofibrations C).rlp = relativeLevelFibrations C := by
  ext X Y p
  constructor
  · intro hp c hc
    rw [← KTopStar.generatingAcyclicCofibrations_rlp]
    intro _ _ j hj
    rw [← (freeAdjunction c).hasLiftingProperty_iff]
    exact hp _ ⟨c, hc, MorphismProperty.map_mem_strictMap _ _ _ hj⟩
  · rintro hp _ _ f ⟨c, hc, hf⟩
    cases hf with
    | map hj =>
      rw [(freeAdjunction c).hasLiftingProperty_iff]
      have := hp c hc
      rw [← KTopStar.generatingAcyclicCofibrations_rlp] at this
      exact this _ hj

/-- The generating acyclic q-cofibrations are q-cofibrations. -/
theorem relativeGeneratingAcyclicQCofibrations_le :
    relativeGeneratingAcyclicQCofibrations C ≤ relativeQCofibrations C := by
  intro A B f hf X Y p hp
  have h := hp.2
  rw [← relativeGeneratingAcyclicQCofibrations_rlp] at h
  exact h f hf

end HomotopicalAlgebra

namespace CategoryTheory.EnrichedDiagram

variable {V : Type*} [Category V] [MonoidalCategory V] {J : Type*} [EnrichedCategory V J]

/-- The map `Y a → Y b` of an arrow `e` of the underlying category. -/
def mapArrow (Y : EnrichedDiagram V J) {a b : J} (e : 𝟙_ V ⟶ (a ⟶[V] b)) : Y.obj a ⟶ Y.obj b :=
  (ρ_ (Y.obj a)).inv ≫ Y.obj a ◁ e ≫ Y.act a b

theorem mapArrow_comp (Y : EnrichedDiagram V J) {a b c : J} (e : 𝟙_ V ⟶ (a ⟶[V] b))
    (e' : 𝟙_ V ⟶ (b ⟶[V] c)) :
    mapArrow Y ((λ_ (𝟙_ V)).inv ≫ (e ⊗ₘ e') ≫ eComp V a b c) = mapArrow Y e ≫ mapArrow Y e' := by
  simp only [mapArrow, whiskerLeft_comp, Category.assoc, Y.act_comp]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
  simp only [← Category.assoc]
  congr 2
  simp only [MonoidalCategory.tensorHom_def, whiskerLeft_comp]
  monoidal

theorem mapArrow_id (Y : EnrichedDiagram V J) (a : J) : mapArrow Y (eId V a) = 𝟙 (Y.obj a) := by
  rw [mapArrow, Y.act_id, Iso.inv_hom_id]

theorem mapArrow_naturality {Y Z : EnrichedDiagram V J} (f : Y ⟶ Z) {a b : J}
    (e : 𝟙_ V ⟶ (a ⟶[V] b)) : mapArrow Y e ≫ Hom.app f b = Hom.app f a ≫ mapArrow Z e := by
  simp only [mapArrow, Category.assoc, f.comm]
  rw [whisker_exchange_assoc, rightUnitor_inv_naturality_assoc]

end CategoryTheory.EnrichedDiagram

namespace HomotopicalAlgebra

open CategoryTheory.EnrichedDiagram KTopStar

variable {D : Type w} [EnrichedCategory KTopStar.TObj.{u} D] {C C' : Set D}
  {X Y : EnrichedDiagram KTopStar.TObj.{u} D}

/-- Two objects of a `T`-category are isomorphic when arrows of the underlying category compose to
the identities. -/
def ArrowIso (a b : D) : Prop :=
  ∃ (e : 𝟙_ TObj.{u} ⟶ (a ⟶[TObj.{u}] b)) (e' : 𝟙_ TObj.{u} ⟶ (b ⟶[TObj.{u}] a)),
    (λ_ _).inv ≫ (e ⊗ₘ e') ≫ eComp TObj.{u} a b a = eId TObj.{u} a ∧
      (λ_ _).inv ≫ (e' ⊗ₘ e) ≫ eComp TObj.{u} b a b = eId TObj.{u} b

theorem exists_iso_conj_of_arrowIso {a b : D} (h : ArrowIso a b) (f : X ⟶ Y) :
    ∃ (eX : X.obj b ≅ X.obj a) (eY : Y.obj a ≅ Y.obj b),
      eX.hom ≫ Hom.app f a ≫ eY.hom = Hom.app f b := by
  obtain ⟨e, e', h₁, h₂⟩ := h
  refine ⟨⟨mapArrow X e', mapArrow X e, ?_, ?_⟩, ⟨mapArrow Y e, mapArrow Y e', ?_, ?_⟩, ?_⟩
  · rw [← mapArrow_comp, h₂, mapArrow_id]
  · rw [← mapArrow_comp, h₁, mapArrow_id]
  · rw [← mapArrow_comp, h₁, mapArrow_id]
  · rw [← mapArrow_comp, h₂, mapArrow_id]
  · change mapArrow X e' ≫ Hom.app f a ≫ mapArrow Y e = _
    rw [← mapArrow_naturality, ← Category.assoc, ← mapArrow_comp, h₂, mapArrow_id,
      Category.id_comp]

/-- When `C` contains an object of every isomorphism class, the relative level equivalences are
the absolute ones. -/
theorem relativeLevelEquivalences_eq_of_skeleton (hC : ∀ d : D, ∃ c ∈ C, ArrowIso.{u} c d) :
    relativeLevelEquivalences C = relativeLevelEquivalences.{u} (Set.univ : Set D) := by
  ext X Y f
  refine ⟨fun hf d _ => ?_, fun hf c _ => hf c trivial⟩
  obtain ⟨c, hc, h⟩ := hC d
  obtain ⟨eX, eY, e⟩ := exists_iso_conj_of_arrowIso h f
  change weakHomotopyEquivalences (Hom.app f d)
  rw [← e]
  exact weakHomotopyEquivalences_comp (weakHomotopyEquivalences_of_iso eX)
    (weakHomotopyEquivalences_comp (hf c hc) (weakHomotopyEquivalences_of_iso eY))

/-- When `C` contains an object of every isomorphism class, the relative level fibrations are
the absolute ones. -/
theorem relativeLevelFibrations_eq_of_skeleton (hC : ∀ d : D, ∃ c ∈ C, ArrowIso.{u} c d) :
    relativeLevelFibrations C = relativeLevelFibrations.{u} (Set.univ : Set D) := by
  ext X Y f
  refine ⟨fun hf d _ => ?_, fun hf c _ => hf c trivial⟩
  obtain ⟨c, hc, h⟩ := hC d
  obtain ⟨eX, eY, e⟩ := exists_iso_conj_of_arrowIso h f
  change serreFibrations (Hom.app f d)
  rw [← e]
  exact serreFibrations_comp (serreFibrations_of_iso eX)
    (serreFibrations_comp (hf c hc) (serreFibrations_of_iso eY))

/-- When `C` contains an object of every isomorphism class, the relative q-cofibrations are the
absolute ones. -/
theorem relativeQCofibrations_eq_of_skeleton (hC : ∀ d : D, ∃ c ∈ C, ArrowIso.{u} c d) :
    relativeQCofibrations C = relativeQCofibrations.{u} (Set.univ : Set D) := by
  rw [relativeQCofibrations, relativeLevelEquivalences_eq_of_skeleton hC,
    relativeLevelFibrations_eq_of_skeleton hC, relativeQCofibrations]

section Restriction

variable {D' : Type w} [EnrichedCategory KTopStar.TObj.{u} D']

/-- Along a `T`-functor `α` from a category `C₀` into `D`, a map is a level equivalence relative to
the image of `α` when its restriction to `C₀` is one at every object. -/
theorem relativeLevelEquivalences_iff_restriction (α : EnrichedFunctor KTopStar.TObj.{u} D' D)
    (f : X ⟶ Y) :
    relativeLevelEquivalences (Set.range α.obj) f ↔
      relativeLevelEquivalences Set.univ ((restriction α).map f) :=
  ⟨fun h c _ => h _ ⟨c, rfl⟩, by rintro h _ ⟨c, rfl⟩; exact h c trivial⟩

/-- Along a `T`-functor `α` from a category `C₀` into `D`, a map is a level fibration relative to
the image of `α` when its restriction to `C₀` is one at every object. -/
theorem relativeLevelFibrations_iff_restriction (α : EnrichedFunctor KTopStar.TObj.{u} D' D)
    (f : X ⟶ Y) :
    relativeLevelFibrations (Set.range α.obj) f ↔
      relativeLevelFibrations Set.univ ((restriction α).map f) :=
  ⟨fun h c _ => h _ ⟨c, rfl⟩, by rintro h _ ⟨c, rfl⟩; exact h c trivial⟩

end Restriction

/-- Over the one-object category the level equivalences are the weak homotopy equivalences. -/
theorem relativeLevelEquivalences_ofMap_iff {A B : TObj.{u}} (p : A ⟶ B) :
    relativeLevelEquivalences Set.univ (ofMap p) ↔ weakHomotopyEquivalences p :=
  ⟨fun h => h .star trivial, fun h _ _ => h⟩

/-- Over the one-object category the level fibrations are the Serre fibrations. -/
theorem relativeLevelFibrations_ofMap_iff {A B : TObj.{u}} (p : A ⟶ B) :
    relativeLevelFibrations Set.univ (ofMap p) ↔ serreFibrations p :=
  ⟨fun h => h .star trivial, fun h _ _ => h⟩

/-- The basepoint of `S⁰` is a level fibration that is not a level equivalence; relative to no
objects it is both. -/
theorem basepointInclusion_classes :
    relativeLevelFibrations Set.univ (ofMap basepointInclusion.{u}) ∧
      ¬ relativeLevelEquivalences Set.univ (ofMap basepointInclusion.{u}) ∧
      relativeLevelEquivalences ∅ (ofMap basepointInclusion.{u}) :=
  ⟨fun _ _ => serreFibrations_basepointInclusion,
    fun h => not_weakHomotopyEquivalences_basepointInclusion (h .star trivial),
    fun _ h => h.elim⟩

/-- The end of the interval is a level equivalence that is not a level fibration; relative to no
objects it is both. -/
theorem intervalBase_classes :
    relativeLevelEquivalences Set.univ (ofMap intervalBase.{u}) ∧
      ¬ relativeLevelFibrations Set.univ (ofMap intervalBase.{u}) ∧
      relativeLevelFibrations ∅ (ofMap intervalBase.{u}) :=
  ⟨fun _ _ => weakHomotopyEquivalences_intervalBase,
    fun h => not_serreFibrations_intervalBase (h .star trivial),
    fun _ h => h.elim⟩

/-- The free map on the basepoint of `S⁰` is a q-cofibration, but not relative to no objects. -/
theorem free_basepointInclusion_classes :
    relativeQCofibrations Set.univ ((free OneObject.star).map basepointInclusion.{u}) ∧
      ¬ relativeQCofibrations ∅ ((free OneObject.star).map basepointInclusion.{u}) := by
  constructor
  · intro A B p hp
    rw [(freeAdjunction OneObject.star).hasLiftingProperty_iff, basepointInclusion,
      hasLiftingProperty_addBasepointMap_iff]
    intro g H _
    have hz : Function.Surjective
        (toContinuousMap (Hom.app p OneObject.star)) := fun y => by
      obtain ⟨L, -, hL⟩ := hasCubeLifts_of_weakHomotopyEquivalences _ (hp.1 .star trivial)
        (hp.2 .star trivial) 0
        ⟨fun b => (b.2.choose).elim0, by fun_prop⟩ (ContinuousMap.const _ y)
        fun b => (b.2.choose).elim0
      exact ⟨L default, ContinuousMap.congr_fun hL default⟩
    obtain ⟨a, ha⟩ := hz (H PUnit.unit)
    exact ⟨ContinuousMap.const _ a, fun k => k.elim, ContinuousMap.ext fun _ => ha⟩
  · intro h
    have : HasLiftingProperty ((free OneObject.star).map basepointInclusion.{u})
        ((free OneObject.star).map basepointInclusion.{u}) :=
      h _ ⟨fun _ hc => hc.elim, fun _ hc => hc.elim⟩
    let sq : CommSq (𝟙 _) ((free OneObject.star).map basepointInclusion.{u})
      ((free OneObject.star).map basepointInclusion.{u}) (𝟙 _) := ⟨by simp⟩
    have : IsIso ((free OneObject.star).map basepointInclusion.{u}) :=
      ⟨⟨sq.lift, sq.fac_left, sq.fac_right⟩⟩
    have : IsIso (basepointInclusion.{u} ▷ 𝟙_ TObj.{u}) := by
      exact inferInstanceAs (IsIso ((evaluation OneObject.star).map
        ((free OneObject.star).map basepointInclusion.{u})))
    have hi : IsIso basepointInclusion.{u} := by
      have e := rightUnitor_naturality basepointInclusion.{u}
      have : basepointInclusion.{u} =
          (ρ_ _).inv ≫ basepointInclusion.{u} ▷ 𝟙_ TObj.{u} ≫ (ρ_ _).hom := by
        rw [e, Iso.inv_hom_id_assoc]
      rw [this]
      infer_instance
    exact not_weakHomotopyEquivalences_basepointInclusion
      (weakHomotopyEquivalences_of_iso (asIso basepointInclusion.{u}))

/-- The map of `S⁰` onto the point is not a q-cofibration: it does not lift against the projection
of the interval based at an end. -/
theorem not_relativeQCofibrations_toPoint :
    ¬ relativeQCofibrations Set.univ (ofMap toPoint.{u}) := by
  intro h
  have : HasLiftingProperty (ofMap toPoint.{u}) (ofMap intervalToPoint.{u}) :=
    h _ ⟨fun _ _ => weakHomotopyEquivalences_intervalToPoint,
      fun _ _ => serreFibrations_intervalToPoint⟩
  let sq : CommSq (ofMap endsInclusion.{u}) (ofMap toPoint.{u}) (ofMap intervalToPoint.{u})
      (𝟙 (ofSpace point.{u})) := ⟨EnrichedDiagram.hom_ext fun _ =>
    hom_ext_toContinuousMap (ContinuousMap.ext fun _ =>
      @Subsingleton.elim (point.{u}).obj.right _ _ _)⟩
  have e := congrArg (fun φ => KTopStar.toContinuousMap (Hom.app φ OneObject.star)) sq.fac_left
  have h1 := ContinuousMap.congr_fun e (KTop.toK (Sum.inl PUnit.unit))
  have h0 := ContinuousMap.congr_fun e (base twoPoint.obj)
  have key : toContinuousMap endsInclusion.{u} (KTop.toK (Sum.inl PUnit.unit)) =
      toContinuousMap endsInclusion.{u} (base twoPoint.obj) :=
    h1.symm.trans ((congrArg (KTopStar.toContinuousMap (Hom.app sq.lift OneObject.star))
      (@Subsingleton.elim (point.{u}).obj.right _ _ _)).trans h0)
  exact zero_ne_one (congrArg ULift.down key).symm

/-- Every generating map is one of the free maps: each disk occurs, the `0`-disk included. -/
theorem free_mem_relativeGenerating (n : ℕ) {c : D} (hc : c ∈ C) :
    relativeGeneratingQCofibrations C
      ((free c).map (addBasepointMap (TopCat.diskBoundaryInclusion.{u} n).hom)) :=
  ⟨c, hc, MorphismProperty.map_mem_strictMap _ _ _ (MorphismProperty.ofHoms.mk n)⟩

end HomotopicalAlgebra

end
