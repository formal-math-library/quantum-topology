import Canon.DerivedGeometry.Atlas
import Canon.DerivedGeometry.AffineMorphism.Sanity
import Canon.DerivedGeometry.ClosedSupport
import Canon.DerivedGeometry.Etale.Sanity
import Canon.DerivedGeometry.SmoothPoints.Sanity
import Canon.InfinityCat.Equivalence.Sanity
import Canon.Lemmas.DerivedGeometry.AffineMorphism.AnyBaseChange
import Canon.Lemmas.DerivedGeometry.AffineMorphism.ClassicalPoints
import Canon.Lemmas.DerivedGeometry.AffineZariskiOpens
import Canon.Lemmas.DerivedGeometry.MapOfAlgebraEdge
import Canon.Lemmas.DerivedGeometry.SmoothPoints.AlgebraPoint
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.AtlasFields
import Canon.Lemmas.FurtherTheory.AffineMorphism.Classical
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.MainEquivalence.AffineMaps.Equivalences
import Canon.Lemmas.FurtherNotions.DerivedSchemes.AffineIntersections
import Canon.Lemmas.FurtherNotions.JointSurjectivity.Affine
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.SliceCharts
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.RingHom.Etale

/-!
# Tests for affine morphisms with a property and for atlases by affines

For affine morphisms with a property `S` of maps of algebras:

* `isAffineMorphismWith_iff_affine_pullback`, `isAffineMorphismWith_iff_forall_affine`: they are
  the maps of prestacks whose fibre products with affine prestacks are affine, with the property
  `S`.
* `exists_isEquivalence_fibreProduct`, `isAffineMorphismWith_iff_fibreProduct`: the strict fibre
  products of the definition are the fibre products of prestacks, whose points carry paths, so that
  these can take their place.
* `isAffineMorphismWith_iff_forall_isStronglyInitial`: it does not matter by which initial points
  the fibre products are read.
* `isAffineMorphismWith_univ_iff`, `isAffineMorphismWith_id`, `isAffineMorphismWith_comp`,
  `isAffineMorphismWith_baseChange`: affine morphisms, identities, composites and base changes.
* `isAffineMorphismWith_spec_iff`, `isAffineMorphismWith_ordinary_iff`: a map of affines is smooth
  exactly when the map of algebras is.  So is the affine line (`isAffineMorphismWith_affineLine`),
  not the origin in it (`not_isAffineMorphismWith_origin`).
* `isAffineMorphismWith_iff_presheaf`: for presheaves of sets this is Mathlib's notion.
* `isAffineMorphismWith_smooth_trivialTorsor`, `not_isAffineMorphismWith_etale_trivialTorsor`: the
  point is smooth over the classifying prestack of the additive group, and not étale.

For jointly surjective families of affines:

* `isJointlySurjective_iff_fibreProduct`: if the maps from the affines to `Y` are affine, joint
  surjectivity says that for every affine over `Y` the fibre products with it cover its spectrum.
* `isJointlySurjective_iff_isField`: a family is jointly surjective exactly when every point over a
  field comes, after a field extension, from one of its members.
* `isJointlySurjective_spec_iff_surjective`, `isJointlySurjective_localisation_iff`: maps `A → C i`
  cover `Spec A` exactly when `⨆ i, Spec (π₀ (C i)) → Spec (π₀ A)` is surjective; localisations do
  so exactly when the elements inverted generate the unit ideal.
* `isJointlySurjective_classicalSpec_iff`: maps `R → S i` of ordinary algebras cover the classical
  affine scheme of `R` exactly when the spectra of the `S i` cover that of `R`.
* `isJointlySurjective_projection`: so the spectrum of `ℚ × ℚ` is covered by its two points.

For atlases:

* `isAffineAtlas_spec_iff`, `isAffineAtlas_classicalSpec_iff`: maps of algebras are an atlas of an
  affine exactly when they have the property `S` and cover it.  So the origin is no smooth atlas of
  the fat point `Spec k[ε]`, although it covers it (`not_isAffineAtlas_fatOrigin`).
* `isAffineAtlas_smooth_iff`: with `S` the smooth maps they are the smooth atlases of Artin stacks.
* `isAffineAtlas_trivialTorsor`: the point is a smooth atlas of the classifying prestack of the
  additive group.
* `exists_isAffineAtlas_doubledLine`: the line with doubled origin, which is not affine, has a
  smooth atlas by two affines.

For nerves of preorders:

* `slicePointEdge_nerve`: in the nerve of a preorder a point of the affine of `y` lies above `y`.
* `IsAffineMorphismWith.isAffine`: affine with base changes in `S` is affine.
* `isAffineAtlas_initial`: over a base with an initial algebra, the terminal prestack has the
  atlas by the affine of that algebra, whose base changes are identities.
* `not_isJointlySurjective_of_isEmpty`: the empty family is no atlas of a prestack with a point
  over an algebra with a prime.
* `not_isAffineAtlas_of_isEmpty`: the empty family is no atlas, although each of its members is
  affine.
* `not_isJointlySurjective_two`: of two incomparable points over a field, one does not cover the
  other.
* `isJointlySurjective_bottom`, `not_isJointlySurjective_top`: along the first projection
  `ℚ × ℚ ⟶ ℚ` the source covers both primes of `ℚ × ℚ` and the target only one of them.
* `isAffineMorphismWith_top`, `not_isAffineMorphismWith_degenerate`: the base change of the upper
  of two comparable points at the lower one is the map between them, not an identity.
* `not_isAffineMorphismWith_empty`: no affine map to a prestack with a point has base changes in
  the empty set of maps.
* `not_isAffineMorphismWith_chainToPoint`, `not_isAffineMorphismWith_upperPoint`,
  `not_isAffineMorphismWith_horn`: the source and the target are to be prestacks, and the base an
  infinity-category.
-/

namespace DerivedGeometry.AtlasSanity

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

universe u

/-- A point of the affine of `y` lies above `y`. -/
theorem slicePointEdge_nerve {P : Type u} [Preorder P] {y : (nerve P) _⦋0⦌}
    (x : (altSlice (const y : (Δ[0] : SSet.{u}) ⟶ nerve P)) _⦋0⦌) :
    nerveEquiv y ≤
      nerveEquiv ((altSlice.forget (const y : (Δ[0] : SSet.{u}) ⟶ nerve P)).app _ x) := by
  have e := slicePointEdge x
  have h := nerve_le_of_edge (𝟙 (nerve P)) e.edge
  rw [e.src_eq, e.tgt_eq] at h
  exact h

/-- Affine with base changes in `S` is affine. -/
theorem IsAffineMorphismWith.isAffine {B X Y : SSet.{u}} {q : Y ⟶ B} {S : Set (B _⦋1⦌)}
    {f : X ⟶ Y} (h : IsAffineMorphismWith q S f) : IsAffineMorphism f :=
  fun y ↦ (h.exists_initial y).imp fun _ hc ↦ hc.1

/-- No affine map to a prestack with a point has base changes in the empty set of maps. -/
theorem not_isAffineMorphismWith_empty {B X Y : SSet.{u}} (q : Y ⟶ B) (f : X ⟶ Y)
    (y : Y _⦋0⦌) : ¬IsAffineMorphismWith q ∅ f :=
  fun h ↦ (h.exists_initial y).elim fun _ hc ↦ hc.2

variable {k : Type u} [CommRing k] {B : SSet.{u + 1}}

/-- A family of affines through which every affine over `Y` factors is jointly surjective. -/
theorem isJointlySurjective_of_nonempty_edge {Y : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k))
    (q : Y ⟶ B) {ι : Type (u + 1)} {v : ι → Y _⦋0⦌} (h : ∀ y, ∃ i, Nonempty (SSet.Edge (v i) y)) :
    IsJointlySurjective π q v := by
  intro y p
  obtain ⟨i, ⟨e⟩⟩ := h y
  have h : pointMap π q (SSet.Edge.id y) = 𝟙 _ := by
    rw [pointMap, SSet.Edge.map_id]
    exact nerve.homEquiv_id _
  exact ⟨i, y, SSet.Edge.id y, e, p, by rw [h]; rfl⟩

/-- Over a base with an initial algebra the terminal prestack has the atlas by the affine of that
algebra; its base changes are the identities of algebras. -/
theorem isAffineAtlas_initial [Quasicategory B] (π : B ⟶ nerve (CommAlgCat.{u} k)) (a : B _⦋0⦌)
    (ha : IsHomInitial B a) (ha' : ∀ y : B _⦋0⦌, Nonempty (SSet.Edge a y)) :
    IsAffineAtlas π (𝟙 B) (fun _ : PUnit.{u + 2} ↦ a) (Set.range (B.σ 0)) := by
  let f := altSlice.forget (const a : (Δ[0] : SSet.{u + 1}) ⟶ B)
  refine ⟨fun _ ↦ ⟨inferInstance, leftHornInclusions.rlp.id_mem B,
    (Category.comp_id f).symm ▸ altSlice.leftFibrations_forget _, fun y ↦ ?_⟩,
      isJointlySurjective_of_nonempty_edge π _ fun y ↦ ⟨⟨⟩, ha' y⟩⟩
  have hf := HomInitial.trivialFibrations_forget ha
  let e := altSlice.coconeVertexOf (p := (const y : (Δ[0] : SSet.{u + 1}) ⟶ B)) (const y) y
    (comp_const _ _) (comp_const _ _)
  have hlift : ∀ (n : ℕ) (s : (∂Δ[n] : SSet.{u + 1}) ⟶ altSlice (const a : Δ[0] ⟶ B))
      (w : Δ[n] ⟶ B), s ≫ f = ∂Δ[n].ι ≫ w →
        ∃ r : Δ[n] ⟶ altSlice (const a : Δ[0] ⟶ B), ∂Δ[n].ι ≫ r = s ∧ r ≫ f = w := by
    intro n s w hw
    have := hf ∂Δ[n].ι (inferInstanceAs (Mono ∂Δ[n].ι))
    exact ⟨(CommSq.mk hw).lift, CommSq.fac_left _, CommSq.fac_right _⟩
  let a₀ := altSlice.coconeVertexOf (p := (const a : (Δ[0] : SSet.{u + 1}) ⟶ B)) (const a) a
    (comp_const _ _) (comp_const _ _)
  obtain ⟨r, -, hr⟩ := hlift 0 (∂Δ[0].ι ≫ const a₀) (const ((altSlice.forget _).app _ e))
    (by ext)
  refine ⟨⟨(yonedaEquiv r, e), ?_⟩, fun n σ hσ ↦ ?_, ⟨y, ?_⟩⟩
  · change f.app _ (yonedaEquiv r) = _
    rw [← SSet.yonedaEquiv_comp, hr]
    exact SSet.yonedaEquiv_const _
  · let P := pointFibreProduct f y
    obtain ⟨τ, hτ⟩ := HomInitial.isStronglyInitial_identity y n (σ ≫ P.ι ≫ snd _ _)
      (congrArg (fun c : (P : SSet.{u + 1}) _⦋0⦌ ↦ c.1.2) hσ)
    obtain ⟨ρ, hρ, hρ'⟩ := hlift (n + 1) (σ ≫ P.ι ≫ fst _ _) (τ ≫ altSlice.forget _) (by
      rw [← Category.assoc ∂Δ[n + 1].ι, hτ]
      ext d x
      exact (σ.app d x).2)
    refine ⟨yonedaEquiv.symm ⟨(yonedaEquiv ρ, yonedaEquiv τ), ?_⟩, ?_⟩
    · change f.app _ (yonedaEquiv ρ) = (altSlice.forget _).app _ (yonedaEquiv τ)
      rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, hρ']
    · ext d b
      refine Subtype.ext (Prod.ext ?_ ?_)
      · exact (congrFun (congrArg (fun φ : Δ[n + 1] ⟶ _ ↦ (φ.app d : _ → _))
          (yonedaEquiv.symm_apply_apply ρ)) (b.1 : Δ[n + 1].obj d)).trans
            (congrFun (congrArg (fun φ : (∂Δ[n + 1] : SSet.{u + 1}) ⟶ _ ↦ (φ.app d : _ → _)) hρ) b)
      · exact (congrFun (congrArg (fun φ : Δ[n + 1] ⟶ _ ↦ (φ.app d : _ → _))
          (yonedaEquiv.symm_apply_apply τ)) (b.1 : Δ[n + 1].obj d)).trans
            (congrFun (congrArg (fun φ : (∂Δ[n + 1] : SSet.{u + 1}) ⟶ _ ↦ (φ.app d : _ → _)) hτ) b)
  · change B.σ 0 y = yonedaEquiv (lift (lift (const _) (const _)) (𝟙 _) ≫ (fst _ _ ▷ Δ[1]) ≫
      const y)
    rw [comp_const, comp_const]
    exact congrArg (fun φ ↦ B.map φ y) (congrArg Quiver.Hom.op (Subsingleton.elim _ _))

/-- The empty family is no atlas of a prestack with a point over an algebra with a prime. -/
theorem not_isJointlySurjective_of_isEmpty {Y : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k))
    (q : Y ⟶ B) {ι : Type (u + 1)} [IsEmpty ι] (v : ι → Y _⦋0⦌) (y : Y _⦋0⦌)
    (p : PrimeSpectrum (pointRing π q y)) : ¬IsJointlySurjective π q v :=
  fun h ↦ (h y p).elim fun i _ ↦ isEmptyElim i

/-- The empty family is no atlas of a prestack with a point over an algebra with a prime,
although each of its members is affine with base changes in any set of maps. -/
theorem not_isAffineAtlas_of_isEmpty {Y : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k))
    (q : Y ⟶ B) {ι : Type (u + 1)} [IsEmpty ι] (v : ι → Y _⦋0⦌) (S : Set (B _⦋1⦌)) (y : Y _⦋0⦌)
    (p : PrimeSpectrum (pointRing π q y)) : ¬IsAffineAtlas π q v S :=
  fun h ↦ not_isJointlySurjective_of_isEmpty π q v y p h.2

/-- The type of two incomparable points. -/
def TwoPoints : Type 1 :=
  ULift.{1} Bool

/-- Two points, comparable only to themselves. -/
local instance : Preorder TwoPoints where
  le a b := a = b
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans

/-- Both points lie over the rational numbers. -/
noncomputable def overRat : nerve TwoPoints ⟶ nerve (CommAlgCat.{0} ℚ) :=
  { app := fun _ ↦ ↾fun _ ↦ (Functor.const _).obj (CommAlgCat.of ℚ ℚ)
    naturality := fun _ _ _ ↦ rfl }

/-- Of two incomparable points over a field, one does not cover the other. -/
theorem not_isJointlySurjective_two :
    ¬IsJointlySurjective overRat (𝟙 (nerve TwoPoints))
      (fun _ : PUnit.{2} ↦ (nerveEquiv.symm (⟨false⟩ : TwoPoints) : (nerve TwoPoints) _⦋0⦌)) := by
  intro h
  let y : (nerve TwoPoints) _⦋0⦌ := nerveEquiv.symm (⟨true⟩ : TwoPoints)
  let p : PrimeSpectrum ℚ := ⟨⊥, Ideal.isPrime_bot⟩
  obtain ⟨i, z, e, e', -⟩ := h y p
  have h₁ := nerve_le_of_edge (𝟙 (nerve TwoPoints)) e.edge
  have h₂ := nerve_le_of_edge (𝟙 (nerve TwoPoints)) e'.edge
  rw [e.src_eq, e.tgt_eq] at h₁
  rw [e'.src_eq, e'.tgt_eq] at h₂
  exact Bool.false_ne_true (congrArg ULift.down ((show (⟨false⟩ : TwoPoints) = _ from h₂).trans
    (show (⟨true⟩ : TwoPoints) = _ from h₁).symm))

/-- Two comparable points. -/
abbrev Chain : Type 1 :=
  ULift.{1} (Fin 2)

/-- A point of the chain. -/
noncomputable abbrev chainPoint (i : Fin 2) : (nerve Chain) _⦋0⦌ :=
  nerveEquiv.symm (⟨i⟩ : Chain)

/-- The first projection `ℚ × ℚ ⟶ ℚ`, as algebras over the chain. -/
noncomputable def firstProjection : Chain ⥤ CommAlgCat.{0} ℚ :=
  (show Monotone (fun a : Chain ↦ a.down) from fun _ _ h ↦ h).functor ⋙
    ComposableArrows.mk₁ (X₀ := CommAlgCat.of ℚ (ℚ × ℚ)) (X₁ := CommAlgCat.of ℚ ℚ)
      (CommAlgCat.ofHom (AlgHom.fst ℚ ℚ ℚ))

/-- The chain lies over algebras through the first projection. -/
noncomputable def overProjection : nerve Chain ⟶ nerve (CommAlgCat.{0} ℚ) :=
  { app := fun _ ↦ ↾fun x ↦ x ⋙ firstProjection
    naturality := fun _ _ _ ↦ rfl }

/-- The lower point covers the chain. -/
theorem isJointlySurjective_bottom :
    IsJointlySurjective overProjection (𝟙 (nerve Chain)) (fun _ : PUnit.{2} ↦ chainPoint 0) :=
  isJointlySurjective_of_nonempty_edge _ _ fun y ↦
    ⟨⟨⟩, ⟨nerve.homEquiv.symm (homOfLE (Fin.zero_le (nerveEquiv y).down))⟩⟩

/-- The upper point misses the prime of `ℚ × ℚ` that the first projection does not see. -/
theorem not_isJointlySurjective_top :
    ¬IsJointlySurjective overProjection (𝟙 (nerve Chain)) (fun _ : PUnit.{2} ↦ chainPoint 1) := by
  intro h
  let q : PrimeSpectrum (ℚ × ℚ) :=
    PrimeSpectrum.comap (RingHom.snd ℚ ℚ) ⟨⊥, Ideal.isPrime_bot⟩
  obtain ⟨i, z, e, e', p, hp⟩ := h (chainPoint 0) q
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective z
  obtain rfl : a = ⟨1⟩ := by
    have h₁ := nerve_le_of_edge (𝟙 (nerve Chain)) e'.edge
    rw [e'.src_eq, e'.tgt_eq] at h₁
    exact ULift.ext _ _ (le_antisymm (Fin.le_last _) h₁)
  have he : (pointMap overProjection (𝟙 (nerve Chain)) e).hom.toRingHom ((1 : ℚ), (0 : ℚ)) =
      (1 : ℚ) := by
    obtain ⟨g, rfl⟩ := nerve.homEquiv.symm.surjective e
    rfl
  have hm : ((1 : ℚ), (0 : ℚ)) ∈ q.asIdeal := rfl
  rw [← hp] at hm
  have hm' : (pointMap overProjection (𝟙 (nerve Chain)) e).hom.toRingHom ((1 : ℚ), (0 : ℚ)) ∈
      p.asIdeal := hm
  rw [he] at hm'
  exact p.2.ne_top (Ideal.eq_top_of_isUnit_mem _ hm' isUnit_one)

/-- The inclusion of the upper point. -/
noncomputable def upperPoint : nerve PUnit.{2} ⟶ nerve Chain :=
  nerveMap ((Functor.const _).obj (⟨1⟩ : Chain))

/-- The upper point is a prestack over the chain. -/
theorem leftFibrations_upperPoint : leftFibrations upperPoint :=
  leftFibrations_nerveMap_of_existsUnique _
    (fun a b f => by
      have h : (⟨1⟩ : Chain) ≤ b := leOfHom f
      obtain rfl : b = ⟨1⟩ := ULift.ext _ _ (le_antisymm (Fin.le_last _) h)
      exact ⟨a, 𝟙 a, Subsingleton.elim f _ ▸ IsHomLift.map _ (𝟙 a)⟩)
    fun _ _ _ _ _ => ⟨𝟙 _, ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      fun _ _ => Subsingleton.elim _ _⟩

/-- The upper point is affine, and its base changes end at it. -/
theorem isAffineMorphismWith_top :
    IsAffineMorphismWith (𝟙 (nerve Chain)) {e | (nerve Chain).δ 0 e = chainPoint 1} upperPoint := by
  refine ⟨inferInstance, leftHornInclusions.rlp.id_mem _,
    (Category.comp_id upperPoint).symm ▸ leftFibrations_upperPoint, fun y => ?_⟩
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨c, hc⟩ := (AffineMorphismSanity.isAffineMorphism_nerve_iff upperPoint).2
    (fun b ↦ ⟨PUnit.unit, Fin.le_last b.down, fun _ _ ↦ le_rfl⟩) (nerveEquiv.symm a)
  refine ⟨c, hc, ?_⟩
  exact (AffineMorphismSanity.edge_target upperPoint _ c).trans
    (nerveEquiv.injective rfl)

/-- The base change at the lower point is not an identity. -/
theorem not_isAffineMorphismWith_degenerate :
    ¬IsAffineMorphismWith (𝟙 (nerve Chain)) (Set.range ((nerve Chain).σ 0)) upperPoint := by
  intro h
  obtain ⟨c, -, w, hw⟩ := h.exists_initial (chainPoint 0)
  have h₁ := AffineMorphismSanity.edge_source upperPoint _ c
  have h₀ := AffineMorphismSanity.edge_target upperPoint _ c
  change (nerve Chain).σ 0 w = pointFibreProduct.edge c at hw
  rw [← hw] at h₀ h₁
  have h₀' : (nerve Chain).δ 0 ((nerve Chain).σ 0 w) = w :=
    ConcreteCategory.congr_hom ((nerve Chain).δ_comp_σ_self (n := 0) (i := 0)) w
  have h₁' : (nerve Chain).δ 1 ((nerve Chain).σ 0 w) = w :=
    ConcreteCategory.congr_hom ((nerve Chain).δ_comp_σ_succ (n := 0) (i := 0)) w
  exact absurd (congrArg (fun v : (nerve Chain) _⦋0⦌ ↦ (nerveEquiv v).down)
      ((h₁.symm.trans h₁').trans (h₀'.symm.trans h₀)))
    (show ¬(0 : Fin 2) = 1 by decide)

/-- The chain over the point. -/
noncomputable def chainToPoint : nerve Chain ⟶ nerve PUnit.{2} :=
  nerveMap ((Functor.const Chain).obj PUnit.unit)

/-- The chain is no prestack over the point, as its arrow is not invertible. -/
theorem not_leftFibrations_chainToPoint : ¬leftFibrations chainToPoint := by
  intro h
  have hP : ∀ n, Subsingleton ((nerve PUnit.{2}).obj n) := fun n ↦
    ⟨fun a b ↦ CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _⟩
  let e : SSet.Edge (chainPoint 0) (chainPoint 1) := nerve.homEquiv.symm (homOfLE (Fin.zero_le 1))
  obtain ⟨g, -, -⟩ := h.exists_left_inverse_over e
    (g := SSet.Edge.mk (chainToPoint.app _ e.edge) ((hP _).elim _ _) ((hP _).elim _ _))
    (SSet.Edge.CompStruct.mk ((nerve PUnit.{2}).σ 0 (chainToPoint.app _ e.edge))
      ((hP _).elim _ _) ((hP _).elim _ _) ((hP _).elim _ _))
  have hg := nerve_le_of_edge (𝟙 (nerve Chain)) g.edge
  rw [g.src_eq, g.tgt_eq] at hg
  exact absurd (show (1 : Fin 2) ≤ 0 from hg) (by decide)

/-- Non-example: the fibre products of the chain with affines over the point have initial points,
but the chain is no prestack over the point. -/
theorem not_isAffineMorphismWith_chainToPoint : IsAffineMorphism chainToPoint ∧
    ¬IsAffineMorphismWith (𝟙 (nerve PUnit.{2})) Set.univ chainToPoint :=
  ⟨(AffineMorphismSanity.isAffineMorphism_nerve_iff chainToPoint).2 fun _ ↦
      ⟨⟨0⟩, le_rfl, fun b _ ↦ Fin.zero_le b.down⟩,
    fun h ↦ not_leftFibrations_chainToPoint h.leftFibrations_source⟩

/-- Non-example: over the point, the upper point of the chain is affine in the chain, which is no
prestack. -/
theorem not_isAffineMorphismWith_upperPoint :
    ¬IsAffineMorphismWith chainToPoint Set.univ upperPoint :=
  fun h ↦ not_leftFibrations_chainToPoint h.leftFibrations_target

/-- Non-example: nothing is affine over the inner horn, which is no infinity-category. -/
theorem not_isAffineMorphismWith_horn {X Y : SSet.{u}} (q : Y ⟶ (Λ[2, 1] : SSet.{u})) (f : X ⟶ Y) :
    ¬IsAffineMorphismWith q Set.univ f :=
  fun h ↦ EquivalenceSanity.not_quasicategory_horn_two_one h.quasicategory

/-! ### Affine morphisms with a property -/

section Property

open Limits

/-- For a map of prestacks only the condition on the fibre products remains. -/
theorem isAffineMorphismWith_points_iff {X Y : Prestack k} {S : Set ((animatedAlgebras k) _⦋1⦌)}
    {f : X ⟶ Y} : IsAffineMorphismWith Y.proj S (Prestack.Hom.points f) ↔
      ∀ y : Y.points _⦋0⦌,
        ∃ c : (pointFibreProduct (Prestack.Hom.points f) y : SSet.{u + 1}) _⦋0⦌,
          IsStronglyInitial c ∧ Y.proj.app _ (pointFibreProduct.edge c) ∈ S :=
  ⟨fun h => h.exists_initial, fun h => ⟨animatedAlgebras.quasicategory k, Y.property,
    (Prestack.Hom.points_proj f).symm ▸ X.property, h⟩⟩

/-- **The strict fibre product is that of prestacks.**  Constant paths identify the fibre product of
`X` with the affine of a point `y` of `Y` with their fibre product as prestacks, whose points are
the pairs of points with a path between their images. -/
theorem exists_isEquivalence_fibreProduct {X Y : Prestack k} (f : X ⟶ Y) (y : Y.points _⦋0⦌) :
    ∃ c : (pointFibreProduct (Prestack.Hom.points f) y : SSet.{u + 1}) ⟶
        (Prestack.fibreProduct (Prestack.pointSlice.toBase Y y) f).points,
      InfinityCat.IsEquivalence c ∧
        c ≫ Prestack.Hom.points (Prestack.fibreProduct.fst _ _) =
          (pointFibreProduct (Prestack.Hom.points f) y).ι ≫ snd _ _ ∧
        c ≫ Prestack.Hom.points (Prestack.fibreProduct.snd _ _) =
          (pointFibreProduct (Prestack.Hom.points f) y).ι ≫ fst _ _ := by
  have := animatedAlgebras.quasicategory k
  let F := (Prestack.pointSlice.toBase Y y).hom
  have hF : leftFibrations F.left := Prestack.pointSlice.leftFibrations_points Y y
  obtain ⟨r, -, ⟨Φ, hΦ₀, hΦ₁, hΦ⟩, ⟨Ψ, hΨ₀, hΨ₁, hΨ⟩⟩ :=
    pathFibreProduct.exists_strictification F f.hom hF
  have hS : leftFibrations (pathFibreProduct.strict F f.hom).hom := by
    have h : leftFibrations (pullback.snd F.left f.hom.left ≫ X.obj.hom) :=
      MorphismProperty.comp_mem leftHornInclusions.rlp _ _ (MorphismProperty.of_isPullback
        (P := leftHornInclusions.rlp) (IsPullback.of_hasPullback F.left f.hom.left) hF) X.property
    rwa [← Over.w f.hom, ← pullback.condition_assoc, Over.w F] at h
  have hP : leftFibrations (pathFibreProduct F f.hom).hom :=
    (Prestack.fibreProduct (Prestack.pointSlice.toBase Y y) f).property
  have := quasicategory_of_leftFibrations hS
  have := quasicategory_of_leftFibrations hP
  have he : InfinityCat.IsEquivalence (pathFibreProduct.ofStrict F f.hom).left :=
    ⟨inferInstance, inferInstance, r.left,
      hS.areNaturallyEquivalent_of_homotopy Φ hΦ hΦ₀ hΦ₁,
      (hP.areNaturallyEquivalent_of_homotopy Ψ hΨ hΨ₀ hΨ₁).symm⟩
  have sq := (isPullback_fibreProduct (Prestack.Hom.points f) F.left).flip
  have := quasicategory_of_leftFibrations X.property
  have : SSet.Quasicategory (fibreProduct (Prestack.Hom.points f) F.left : SSet.{u + 1}) :=
    quasicategory_of_leftFibrations
      (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq hF)
  have hl := pathFibreProduct.lift_projections (f := F) (g := f.hom)
    (T := pathFibreProduct.strict F f.hom) (Over.homMk (pullback.fst F.left f.hom.left) rfl)
    (Over.homMk (pullback.snd F.left f.hom.left) (by
      change _ ≫ X.obj.hom = pullback.fst F.left f.hom.left ≫ _
      rw [← Over.w F, ← Over.w f.hom, pullback.condition_assoc]))
    (Over.OverMorphism.ext pullback.condition)
  refine ⟨sq.isoPullback.hom ≫ (pathFibreProduct.ofStrict F f.hom).left,
    (isEquivalence_of_isIso sq.isoPullback.hom).comp he, ?_, ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hl.1).trans sq.isoPullback_hom_fst)
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hl.2.1).trans sq.isoPullback_hom_snd)

/-- Without a condition on the base changes the notion is that of an affine morphism. -/
theorem isAffineMorphismWith_univ_iff {B X Y : SSet.{u}} [Quasicategory B] {q : Y ⟶ B} {f : X ⟶ Y}
    (hq : leftFibrations q) (hf : leftFibrations (f ≫ q)) :
    IsAffineMorphismWith q Set.univ f ↔ IsAffineMorphism f :=
  ⟨IsAffineMorphismWith.isAffine, fun h =>
    ⟨inferInstance, hq, hf, fun y => (h y).imp fun _ hc => ⟨hc, Set.mem_univ _⟩⟩⟩

/-- The base changes of an identity are identities of algebras. -/
theorem isAffineMorphismWith_id {B Y : SSet.{u}} [Quasicategory B] {q : Y ⟶ B}
    (hq : leftFibrations q) : IsAffineMorphismWith q (Set.range (B.σ 0)) (𝟙 Y) := by
  have := quasicategory_of_leftFibrations hq
  refine ⟨inferInstance, hq, hq, fun y => ?_⟩
  let p := (pointFibreProduct (𝟙 Y) y).ι ≫ snd _ _
  have hp : ∀ n, IsIso (p.app n) := fun n => (isIso_iff_bijective _).2
    ⟨fun a b h => Subtype.ext (Prod.ext (a.2.trans ((congrArg _ h).trans b.2.symm)) h),
      fun s => ⟨⟨((altSlice.forget _).app n s, s), rfl⟩, rfl⟩⟩
  have := NatIso.isIso_of_isIso_app p
  let e := altSlice.coconeVertexOf (p := (const y : (Δ[0] : SSet.{u}) ⟶ Y)) (const y) y
    (comp_const _ _) (comp_const _ _)
  have he : (slicePointEdge e).edge = Y.σ 0 y := by
    change yonedaEquiv (lift (lift (const _) (const _)) (𝟙 _) ≫ (fst _ _ ▷ Δ[1]) ≫ const y) = _
    rw [comp_const, comp_const]
    exact congrArg (fun φ => Y.map φ y) (congrArg Quiver.Hom.op (Subsingleton.elim _ _))
  exact ⟨⟨((altSlice.forget _).app _ e, e), rfl⟩,
    (isStronglyInitial_app_iff_of_isIso p _).1 (HomInitial.isStronglyInitial_identity y),
    q.app _ y, ((congrArg (q.app _) he).trans (NatTrans.naturality_apply q _ y)).symm⟩

section Closed

variable {S : Set ((animatedAlgebras k) _⦋1⦌)}
  (hcomp : ∀ t : (animatedAlgebras k) _⦋2⦌, (animatedAlgebras k).δ 2 t ∈ S →
    (animatedAlgebras k).δ 0 t ∈ S → (animatedAlgebras k).δ 1 t ∈ S)
  (hinv : ∀ {a b : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge a b), IsInvertibleEdge e → e.edge ∈ S)

include hcomp hinv

/-- A left fibration over a prestack is affine with the property `S` exactly when its pullback to
every affine prestack `T` over the target is affine and the map from the algebra of `T` to that of
the pullback has the property `S`. -/
theorem isAffineMorphismWith_iff_affine_pullback {Y : Prestack k} {X : SSet.{u + 1}}
    (f : X ⟶ Y.points) (hf : leftFibrations f) : IsAffineMorphismWith Y.proj S f ↔
      ∀ (T : Prestack k) (t : T.points _⦋0⦌), IsStronglyInitial t → ∀ g : T ⟶ Y,
        ∃ (v : (pullback (Prestack.Hom.points g) f : SSet.{u + 1}) _⦋0⦌)
          (e : Edge t ((pullback.fst (Prestack.Hom.points g) f).app _ v)),
          IsStronglyInitial v ∧ T.proj.app _ e.edge ∈ S := by
  have := animatedAlgebras.quasicategory k
  have hX : leftFibrations (f ≫ Y.proj) :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hf Y.property
  have := quasicategory_of_leftFibrations hX
  have := quasicategory_of_leftFibrations Y.property
  constructor
  · intro h T t ht g
    have := quasicategory_of_leftFibrations T.property
    have h' := h.baseChange hcomp hinv Y.property T.property (Prestack.Hom.points_proj g) hf
      (IsPullback.of_hasPullback (Prestack.Hom.points g) f).flip
    have hfst : leftFibrations (pullback.fst (Prestack.Hom.points g) f) :=
      MorphismProperty.pullback_fst (P := leftHornInclusions.{u + 1}.rlp) _ _ hf
    have := quasicategory_of_leftFibrations hfst
    obtain ⟨v, e, hv, he⟩ := h'.exists_edge_pullback hcomp hinv T.property
      (MorphismProperty.id_mem leftHornInclusions.{u + 1}.rlp T.points) ht
    let p := pullback.snd (𝟙 T.points) (pullback.fst (Prestack.Hom.points g) f)
    refine ⟨p.app _ v, e.ofEq rfl ?_, (isStronglyInitial_app_iff_of_isIso p v).2 hv, he⟩
    exact congrArg (fun φ => φ.app (op ⦋0⦌) v) (pullback.condition (f := 𝟙 T.points)
      (g := pullback.fst (Prestack.Hom.points g) f))
  · intro h
    refine isAffineMorphismWith_of_forall hcomp hinv Y.property hX fun y => ?_
    have hl := altSlice.leftFibrations_forget (SSet.const y : Δ[0] ⟶ Y.points)
    let T : Prestack k := ⟨Over.mk (altSlice.forget (SSet.const y : Δ[0] ⟶ Y.points) ≫ Y.proj),
      MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hl Y.property⟩
    obtain ⟨s, hs, hsy⟩ := exists_slice_vertex y
    obtain ⟨v, e, hv, he⟩ := h T s hs (ObjectProperty.homMk (Over.homMk (altSlice.forget _) rfl))
    exact ⟨_, _, s, v, e, hl, hs, hsy, hv, he⟩

/-- **The definition by affine prestacks.**  A map of prestacks, presented by a left fibration, is
affine with the property `S` exactly when its fibre product with every affine prestack `T` over the
target is affine and the map from the algebra of `T` to its algebra has the property `S`. -/
theorem isAffineMorphismWith_iff_forall_affine {X Y : Prestack k} (f : X ⟶ Y)
    (hf : leftFibrations (Prestack.Hom.points f)) :
    IsAffineMorphismWith Y.proj S (Prestack.Hom.points f) ↔
      ∀ (T : Prestack k) (t : T.points _⦋0⦌), IsStronglyInitial t → ∀ g : T ⟶ Y,
        ∃ (v : (pullback (Prestack.Hom.points g) (Prestack.Hom.points f) : SSet.{u + 1}) _⦋0⦌)
          (e : Edge t ((pullback.fst (Prestack.Hom.points g) (Prestack.Hom.points f)).app _ v)),
          IsStronglyInitial v ∧ T.proj.app _ e.edge ∈ S :=
  isAffineMorphismWith_iff_affine_pullback hcomp hinv (Prestack.Hom.points f) hf

/-- The maps carried by two equivalent points of an affine over `Y` have the same properties. -/
theorem mem_slicePointEdge_of_isInvertibleEdge {Y : Prestack k} {y : Y.points _⦋0⦌}
    {s s' : (altSlice (SSet.const y : Δ[0] ⟶ Y.points)) _⦋0⦌} (μ : SSet.Edge s s')
    (hμ : IsInvertibleEdge μ) (h : Y.proj.app _ (slicePointEdge s).edge ∈ S) :
    Y.proj.app _ (slicePointEdge s').edge ∈ S := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  obtain ⟨D, ⟨c₁⟩, ⟨c₂⟩⟩ := exists_compStruct_slicePointEdge μ
  have hD : Y.proj.app _ D.edge ∈ S := by
    have h := hcomp (c₁.map Y.proj).simplex (by rw [(c₁.map Y.proj).d₂]; exact h)
      (by rw [(c₁.map Y.proj).d₀]
          exact hinv _ ((hμ.map (altSlice.forget _)).map Y.proj))
    rwa [(c₁.map Y.proj).d₁] at h
  refine mem_of_homMk_eq Y.proj hcomp hinv (e := D) (e' := slicePointEdge s') ?_ hD
  have hid := Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj Y.points) y
  exact (((Category.id_comp _).symm.trans (congrArg (fun a => a ≫ _) hid.symm)).trans
    (Truncated.HomotopyCategory.homMk_comp_homMk c₂.toTruncated)).symm

/-- **The definition by fibre products of prestacks.**  A map of prestacks is affine with the
property `S` exactly when its fibre product with the affine of every point `y` has an initial point,
and the map from the algebra of `y` to that of this point has the property `S`. -/
theorem isAffineMorphismWith_iff_fibreProduct {X Y : Prestack k} (f : X ⟶ Y) :
    IsAffineMorphismWith Y.proj S (Prestack.Hom.points f) ↔ ∀ y : Y.points _⦋0⦌,
      ∃ c : (Prestack.fibreProduct (Prestack.pointSlice.toBase Y y) f).points _⦋0⦌,
        IsStronglyInitial c ∧ Y.proj.app _ (slicePointEdge
          ((Prestack.Hom.points (Prestack.fibreProduct.fst _ _)).app _ c)).edge ∈ S := by
  have := animatedAlgebras.quasicategory k
  refine isAffineMorphismWith_points_iff.trans (forall_congr' fun y => ?_)
  obtain ⟨e, he, h₁, -⟩ := exists_isEquivalence_fibreProduct f y
  have h₁ (c : (pointFibreProduct (Prestack.Hom.points f) y : SSet.{u + 1}) _⦋0⦌) :
      (Prestack.Hom.points (Prestack.fibreProduct.fst _ _)).app _ (e.app _ c) = c.1.2 :=
    congrArg (fun φ => φ.app _ c) h₁
  constructor
  · rintro ⟨c, hc, hS⟩
    exact ⟨e.app _ c, he.isStronglyInitial_app hc, (h₁ c).symm ▸ hS⟩
  · rintro ⟨c', hc', hS⟩
    obtain ⟨c, hc⟩ := (exists_isStronglyInitial_iff_of_isEquivalence he).2 ⟨c', hc'⟩
    have := he.2.1
    obtain ⟨μ⟩ := hc'.nonempty_edge (e.app _ c)
    have hμ := hc'.isInvertibleEdge (he.isStronglyInitial_app hc) μ
    refine ⟨c, hc, ?_⟩
    have h := mem_slicePointEdge_of_isInvertibleEdge hcomp hinv
      (μ.map (Prestack.Hom.points (Prestack.fibreProduct.fst _ _))) (hμ.map _) hS
    rwa [h₁] at h

/-- The property does not depend on the initial points chosen: it holds for one of them exactly when
it holds for all. -/
theorem isAffineMorphismWith_iff_forall_isStronglyInitial {X Y : Prestack k} (f : X ⟶ Y) :
    IsAffineMorphismWith Y.proj S (Prestack.Hom.points f) ↔
      IsAffineMorphism (Prestack.Hom.points f) ∧
        ∀ (y : Y.points _⦋0⦌)
          (c : (pointFibreProduct (Prestack.Hom.points f) y : SSet.{u + 1}) _⦋0⦌),
          IsStronglyInitial c → Y.proj.app _ (pointFibreProduct.edge c) ∈ S := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  refine isAffineMorphismWith_points_iff.trans
    ⟨fun h => ⟨fun y => (h y).imp fun _ hc => hc.1, fun y c hc => ?_⟩,
      fun h y => (h.1 y).imp fun c hc => ⟨hc, h.2 y c hc⟩⟩
  obtain ⟨c₀, hc₀, h₀⟩ := h y
  obtain ⟨μ⟩ := hc₀.nonempty_edge c
  have hμ := hc₀.isInvertibleEdge hc μ
  let p := (pointFibreProduct (Prestack.Hom.points f) y).ι ≫ snd _ _
  exact mem_slicePointEdge_of_isInvertibleEdge hcomp hinv (μ.map p) (hμ.map p) h₀

/-- Affine morphisms with a property that composites keep compose. -/
theorem isAffineMorphismWith_comp {X Y Z : Prestack k} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : IsAffineMorphismWith Y.proj S (Prestack.Hom.points f))
    (hg : IsAffineMorphismWith Z.proj S (Prestack.Hom.points g)) :
    IsAffineMorphismWith Z.proj S (Prestack.Hom.points (f ≫ g)) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations X.property
  exact hf.comp hcomp hinv Z.property Y.property (Prestack.Hom.points_proj g) hg

/-- Affine morphisms with a property are stable under base change along every map of prestacks. -/
theorem isAffineMorphismWith_baseChange {X Y Z : Prestack k} (f : X ⟶ Y)
    (hf : leftFibrations (Prestack.Hom.points f)) (g : Z ⟶ Y)
    (h : IsAffineMorphismWith Y.proj S (Prestack.Hom.points f)) :
    IsAffineMorphismWith Z.proj S
      (pullback.fst (Prestack.Hom.points g) (Prestack.Hom.points f)) :=
  have := animatedAlgebras.quasicategory k
  h.baseChange hcomp hinv Y.property Z.property (Prestack.Hom.points_proj g) hf
    (IsPullback.of_hasPullback _ _).flip

end Closed

section Smooth

variable [Algebra ℚ k]

/-- **Maps of affine prestacks.**  The map `Spec C ⟶ Spec A` of a map `A → C` of animated algebras
is smooth exactly when the map of algebras is. -/
theorem isAffineMorphismWith_spec_iff {A C : (animatedAlgebras k) _⦋0⦌}
    {e : SSet.Edge A C} {f : Prestack.Spec C ⟶ Prestack.Spec A}
    (hf : Prestack.IsMapOfAlgebraEdge e f) :
    IsAffineMorphismWith (Prestack.Spec A).proj {g | animatedAlgebras.IsSmooth g}
        (Prestack.Hom.points f) ↔ animatedAlgebras.IsSmooth e.edge := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations (Prestack.Spec A).property
  have := quasicategory_of_leftFibrations (Prestack.Spec C).property
  have hA : leftFibrations (Prestack.Spec A).proj := (Prestack.Spec A).property
  have hc : (Prestack.Hom.points f).app _ (Prestack.Spec.identityPoint C) = slicePointOfEdge e := hf
  constructor
  · intro h
    let i := pullback.snd (𝟙 (Prestack.Spec A).points) (Prestack.Hom.points f)
    have hi : (pullback.fst (𝟙 (Prestack.Spec A).points) (Prestack.Hom.points f)) =
        i ≫ Prestack.Hom.points f := (Category.comp_id _).symm.trans pullback.condition
    let v := (inv i).app _ (Prestack.Spec.identityPoint C)
    have hv : (pullback.fst (𝟙 (Prestack.Spec A).points) (Prestack.Hom.points f)).app _ v =
        slicePointOfEdge e := by
      rw [hi, ← hc]
      exact congrArg (fun φ => φ.app _ (Prestack.Spec.identityPoint C))
        (IsIso.inv_hom_id_assoc i (Prestack.Hom.points f))
    have := h.mem Prestack.isSmooth_δ_one animatedAlgebras.isSmooth_of_isInvertibleEdge hA
      (MorphismProperty.id_mem leftHornInclusions.{u + 1}.rlp _)
      (HomInitial.isStronglyInitial_identity A)
      ((isStronglyInitial_app_iff_of_isIso (inv i) _).2 (HomInitial.isStronglyInitial_identity C))
      ((sliceEdgeOfEdge e).ofEq rfl hv.symm)
    exact (forget_sliceEdgeOfEdge e) ▸ this
  · intro h
    have hs := (Prestack.IsSmoothPoint.of_isSmooth_edge
      (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k)
      (Prestack.Spec.isSmoothPoint_identityPoint A) (sliceEdgeOfEdge e)
      ((show (Prestack.Spec A).proj.app _ (sliceEdgeOfEdge e).edge = e.edge from
        forget_sliceEdgeOfEdge e).symm ▸ h))
    have hl := altSlice.leftFibrations_forget
      (SSet.const (slicePointOfEdge e) : Δ[0] ⟶ (Prestack.Spec A).points)
    have hi := HomInitial.isStronglyInitial_identity (slicePointOfEdge e)
    obtain ⟨g, hg, hgc⟩ := leftFibrations.exists_map_of_isStronglyInitial hl
      (Prestack.Hom.points f) (HomInitial.isStronglyInitial_identity C)
      (sliceIdentity (slicePointOfEdge e)) ((SSet.yonedaEquiv_const _).trans hc.symm)
    have hge := leftFibrations.isEquivalence_of_isStronglyInitial (Prestack.Spec C).property
      (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hl hA) g
      (by rw [reassoc_of% hg, Prestack.Hom.points_proj]) (HomInitial.isStronglyInitial_identity C)
      (hgc.symm ▸ hi)
    rw [← hg]
    exact IsAffineMorphismWith.comp_isEquivalence Prestack.isSmooth_δ_one
      animatedAlgebras.isSmooth_of_isInvertibleEdge hA hge
      (by rw [hg, Prestack.Hom.points_proj]; exact (Prestack.Spec C).property) hs

/-- For ordinary algebras smoothness is that of commutative algebra. -/
theorem isAffineMorphismWith_ordinary_iff {R R' : CommAlgCat.{u} k} {φ : R ⟶ R'}
    {f : Prestack.Spec _ ⟶ Prestack.Spec _}
    (hf : Prestack.IsMapOfAlgebraEdge (discreteEdge φ) f) :
    IsAffineMorphismWith (Prestack.Spec _).proj {g | animatedAlgebras.IsSmooth g}
        (Prestack.Hom.points f) ↔ φ.hom.toRingHom.Smooth :=
  (isAffineMorphismWith_spec_iff hf).trans (EtaleSanity.isSmooth_discreteEdge φ)

/-- Example: the affine line is smooth over the point. -/
theorem isAffineMorphismWith_affineLine :
    ∃ f, Prestack.IsMapOfAlgebraEdge (discreteEdge (EtaleSanity.adjoinVariable (k := k))) f ∧
      IsAffineMorphismWith (Prestack.Spec _).proj {g | animatedAlgebras.IsSmooth g}
        (Prestack.Hom.points f) :=
  (Prestack.exists_isMapOfAlgebraEdge _).imp fun _ hf =>
    ⟨hf, (isAffineMorphismWith_spec_iff hf).2 EtaleSanity.isSmooth_adjoinVariable⟩

/-- Non-example: the inclusion of the origin in the affine line is affine and not smooth. -/
theorem not_isAffineMorphismWith_origin [Nontrivial k] :
    ∃ f, Prestack.IsMapOfAlgebraEdge (discreteEdge (EtaleSanity.evalZero (k := k))) f ∧
      IsAffineMorphism (Prestack.Hom.points f) ∧
      ¬IsAffineMorphismWith (Prestack.Spec _).proj {g | animatedAlgebras.IsSmooth g}
        (Prestack.Hom.points f) := by
  refine (Prestack.exists_isMapOfAlgebraEdge _).imp fun f hf => ⟨hf, ?_, fun h =>
    EtaleSanity.not_isSmooth_evalZero (k := k) ((isAffineMorphismWith_spec_iff hf).1 h)⟩
  exact AffineMorphismSanity.isAffineMorphism_of_affine FurtherNotions.hasPushouts_animatedAlgebras f
    ⟨_, HomInitial.isStronglyInitial_identity _⟩ ⟨_, HomInitial.isStronglyInitial_identity _⟩

end Smooth

/-- **The notion of Mathlib.**  For presheaves of sets a morphism is affine with base changes in `P`
exactly when it is representable and has the property `P` relatively to the representable ones. -/
theorem isAffineMorphismWith_iff_presheaf {C : Type (u + 1)} [Category.{u} C]
    (P : MorphismProperty C) [P.RespectsIso] {F G : Cᵒᵖ ⥤ Type u} (α : F ⟶ G) :
    IsAffineMorphismWith (nerveMap (CategoryOfElements.π G))
        {e | P (show ComposableArrows Cᵒᵖ 1 from e).hom.unop}
        (nerveMap (CategoryOfElements.map α)) ↔ P.presheaf α :=
  isAffineMorphismWith_presheaf_iff α P

section Torsor

open FurtherTheory.AffineMorphism

variable (k)

/-- The classifying prestack of the additive group is a prestack. -/
theorem leftFibrations_classifying : leftFibrations (nerveMap (AddClassifying.forget k)) :=
  leftFibrations_nerveMap_of_existsUnique _
    (fun a S f => ⟨⟨S⟩, (f, 0), IsHomLift.map (AddClassifying.forget k) (show a ⟶ ⟨S⟩ from (f, 0))⟩)
    fun {_ b} φ c g (w : b.alg ⟶ c.alg) h => ⟨(w, g.2 - w.hom φ.2),
      ⟨rfl, Prod.ext h (add_sub_cancel _ _)⟩,
      fun χ hχ => Prod.ext hχ.1 (by rw [← hχ.2, ← hχ.1]; exact (add_sub_cancel_left _ _).symm)⟩

/-- The trivial torsor of the additive group, as a map from the point to its classifying
prestack. -/
def trivialTorsor : CommAlgCat.{u} k ⥤ AddClassifying k where
  obj A := ⟨A⟩
  map f := (f, 0)
  map_comp f g := Prod.ext rfl ((congrArg (· + 0) (map_zero g.hom)).trans (add_zero 0)).symm

/-- The polynomials over `A`, with the variable as an automorphism of the trivial torsor. -/
noncomputable def variableArrow (A : CommAlgCat.{u} k) :
    (⟨A⟩ : AddClassifying k) ⟶ (trivialTorsor k).obj (CommAlgCat.of k (Polynomial A)) :=
  (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (Polynomial A)), (Polynomial.X : Polynomial A))

/-- It is the universal automorphism. -/
theorem bijective_variableArrow (A w : CommAlgCat.{u} k) :
    Function.Bijective fun g : CommAlgCat.of k (Polynomial A) ⟶ w =>
      variableArrow k A ≫ (trivialTorsor k).map g := by
  constructor
  · intro g g' h
    have h₀ := congrArg Prod.fst h
    have h₁ : g.hom Polynomial.X + 0 = g'.hom Polynomial.X + 0 := congrArg Prod.snd h
    rw [add_zero, add_zero] at h₁
    exact CommAlgCat.hom_ext (AlgHom.coe_ringHom_injective (Polynomial.ringHom_ext
      (fun a => congrArg (fun z : A ⟶ w => z.hom a) h₀) h₁))
  · rintro ⟨ψ, p⟩
    let χ : CommAlgCat.of k (Polynomial A) ⟶ w := CommAlgCat.ofHom
      { Polynomial.eval₂RingHom ψ.hom.toRingHom p with
        commutes' := fun r => (Polynomial.eval₂_C _ _).trans (ψ.hom.commutes r) }
    exact ⟨χ, Prod.ext (CommAlgCat.hom_ext (AlgHom.ext fun a => Polynomial.eval₂_C _ _))
      ((add_zero _).trans (Polynomial.eval₂_X _ _))⟩

/-- **The point over the classifying prestack of the additive group** has a property exactly when
the affine lines have it. -/
theorem isAffineMorphismWith_trivialTorsor_iff
    {P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    (hP : RingHom.RespectsIso P) :
    IsAffineMorphismWith (nerveMap (AddClassifying.forget k))
        {e | P (show ComposableArrows (CommAlgCat.{u} k) 1 from e).hom.hom.toRingHom}
        (nerveMap (trivialTorsor k)) ↔
      ∀ A : CommAlgCat.{u} k, P (algebraMap A (Polynomial A)) := by
  let W : MorphismProperty (CommAlgCat.{u} k) :=
    (RingHom.toMorphismProperty P).inverseImage (forget₂ (CommAlgCat.{u} k) CommRingCat)
  have := RingHom.toMorphismProperty_respectsIso_iff.1 hP
  refine (isAffineMorphismWith_nerveMap_iff (R := trivialTorsor k) _ W
    (leftFibrations_classifying k) (leftHornInclusions.rlp.id_mem _)).trans
    ⟨fun h A => ?_, fun h x => ⟨_, variableArrow k x.alg, h x.alg, bijective_variableArrow k x.alg⟩⟩
  obtain ⟨z, η, hη, hz⟩ := h ⟨A⟩
  exact map_mem_of_bijective (AddClassifying.forget k) W hz (bijective_variableArrow k A) hη

/-- Example: the point is smooth over the classifying prestack of the additive group, which is not
affine. -/
theorem isAffineMorphismWith_smooth_trivialTorsor :
    IsAffineMorphismWith (nerveMap (AddClassifying.forget k))
      {e | (show ComposableArrows (CommAlgCat.{u} k) 1 from e).hom.hom.toRingHom.Smooth}
      (nerveMap (trivialTorsor k)) :=
  (isAffineMorphismWith_trivialTorsor_iff k RingHom.Smooth.respectsIso).2 fun A =>
    RingHom.smooth_algebraMap.2 {}

/-- Non-example: it is not étale over it. -/
theorem not_isAffineMorphismWith_etale_trivialTorsor [Nontrivial k] :
    ¬IsAffineMorphismWith (nerveMap (AddClassifying.forget k))
      {e | (show ComposableArrows (CommAlgCat.{u} k) 1 from e).hom.hom.toRingHom.Etale}
      (nerveMap (trivialTorsor k)) := fun h => by
  have he := (isAffineMorphismWith_trivialTorsor_iff k RingHom.Etale.respectsIso).1 h
    (CommAlgCat.of k k)
  have hu := RingHom.formallyUnramified_algebraMap.1
    (RingHom.Etale.iff_flat_and_formallyUnramified.1 he).2.1
  have := hu.subsingleton_kaehlerDifferential
  exact not_subsingleton (Polynomial k)
    (KaehlerDifferential.polynomialEquiv k).symm.injective.subsingleton

end Torsor

end Property

/-! ### Prestacks over animated algebras -/

section FibreProduct

variable {Y : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k)) (q : Y ⟶ B)

/-- Edges with the same simplex see the same primes. -/
theorem range_comap_pointMap_congr {x y y' : Y _⦋0⦌} {e : SSet.Edge x y} {e' : SSet.Edge x y'}
    (h : e.edge = e'.edge) : Set.range (PrimeSpectrum.comap (pointMap π q e).hom.toRingHom) =
      Set.range (PrimeSpectrum.comap (pointMap π q e').hom.toRingHom) := by
  obtain rfl : y = y' := e.tgt_eq.symm.trans ((congrArg (Y.δ 0) h).trans e'.tgt_eq)
  rw [SSet.Edge.ext h]

/-- **Surjective maps of prestacks.**  If the map from each affine `v i` to `Y` is affine, the
family is jointly surjective exactly when for every affine `y` over `Y` the spectra of its fibre
products with the `v i` cover that of `y`. -/
theorem isJointlySurjective_iff_fibreProduct {ι : Type (u + 1)} {v : ι → Y _⦋0⦌}
    (c : ∀ i y,
      (pointFibreProduct (altSlice.forget (const (v i) : Δ[0] ⟶ Y)) y : SSet.{u + 1}) _⦋0⦌)
    (hc : ∀ i y, IsStronglyInitial (c i y)) :
    IsJointlySurjective π q v ↔ ∀ y, ⋃ i, Set.range (PrimeSpectrum.comap
      (pointMap π q (slicePointEdge (c i y).1.2)).hom.toRingHom) = Set.univ := by
  refine ⟨fun h y => Set.eq_univ_of_forall fun r => ?_, fun h y r => ?_⟩
  · obtain ⟨i, z, e, g, hr⟩ := h y r
    obtain ⟨s⟩ := (hc i y).nonempty_edge ⟨(slicePointOfEdge g, slicePointOfEdge e), rfl⟩
    obtain ⟨r', rfl⟩ := range_comap_pointMap_congr π q (e := e)
      (e' := slicePointEdge (slicePointOfEdge e)) (SSet.yonedaEquiv_symm_app_id e.edge).symm ▸ hr
    exact Set.mem_iUnion.2 ⟨i, _, FurtherNotions.comap_comap_hom (homEquiv_map_slicePointEdge (q ≫ π)
      (s.map ((pointFibreProduct _ y).ι ≫ snd _ _))) r'⟩
  · obtain ⟨i, r, rfl⟩ := Set.mem_iUnion.1 (h y ▸ Set.mem_univ r)
    exact ⟨i, _, slicePointEdge (c i y).1.2,
      (slicePointEdge (c i y).1.1).ofEq rfl (c i y).2, r, rfl⟩

end FibreProduct

section Prestack

variable {ι : Type (u + 1)}

/-- **Surjectivity on points over fields.**  A family of affines over a prestack `Z` is jointly
surjective exactly when every point of `Z` over a field comes, after a field extension, from one of
them. -/
theorem isJointlySurjective_iff_isField {Z : Prestack k} {w : ι → Z.points _⦋0⦌} :
    IsJointlySurjective (animatedAlgebras.piZero k) Z.proj w ↔
      ∀ y : DiscretePoint Z.proj, IsField y.R → ∃ z : DiscretePoint Z.proj, IsField z.R ∧
        Nonempty (SSet.Edge y.pt z.pt) ∧ ∃ i, Nonempty (SSet.Edge (w i) z.pt) := by
  have := animatedAlgebras.quasicategory k
  have : SSet.Quasicategory Z.points := quasicategory_of_leftFibrations Z.property
  refine ⟨fun h y hy => ?_, isJointlySurjective_of_fields Z.property⟩
  let := hy.toField
  obtain ⟨i, x, e, g, r, -⟩ :=
    h y.pt (PrimeSpectrum.comap y.ringIso.hom.hom.toRingHom (⊥ : PrimeSpectrum y.R))
  obtain ⟨z, f, hz, -⟩ := exists_field_point Z.property x r
  exact ⟨z, hz, ⟨(exists_compStruct e f).choose⟩, i, ⟨(exists_compStruct g f).choose⟩⟩

variable {A : (animatedAlgebras k) _⦋0⦌} {C : ι → (animatedAlgebras k) _⦋0⦌}
  (e : ∀ i, SSet.Edge A (C i))

/-- **Coverings of an affine.**  Maps `A → C i` of animated algebras are a jointly surjective family
of points of `Spec A` exactly when the map `⨆ i, Spec (π₀ (C i)) → Spec (π₀ A)` of classical affine
schemes is surjective. -/
theorem isJointlySurjective_spec_iff_surjective :
    IsJointlySurjective (animatedAlgebras.piZero k) (Prestack.Spec A).proj
        (fun i => Prestack.Spec.edgePoint (e i)) ↔
      Function.Surjective fun x : (i : ι) ×
          PrimeSpectrum (pointRing (animatedAlgebras.piZero k) (𝟙 _) (C i)) =>
        PrimeSpectrum.comap
          (pointMap (animatedAlgebras.piZero k) (𝟙 _) (e x.1)).hom.toRingHom x.2 := by
  rw [FurtherNotions.isJointlySurjective_edgePoint_iff, ← Set.range_eq_univ,
    Set.range_sigma_eq_iUnion_range]

/-- The image of the spectrum of a localisation is a basic open. -/
theorem range_comap_of_isLocalisationAt {A C : (animatedAlgebras k) _⦋0⦌} {e : SSet.Edge A C}
    {r : pointRing (animatedAlgebras.piZero k) (𝟙 _) A}
    (he : IsLocalisationAt (animatedAlgebras.piZero k) e r) :
    Set.range (PrimeSpectrum.comap
        (pointMap (animatedAlgebras.piZero k) (𝟙 _) e).hom.toRingHom) =
      PrimeSpectrum.basicOpen r := by
  refine ((range_comap_subset_basicOpen_iff _ r).2 he.isUnit).antisymm fun p hp => ?_
  obtain ⟨K, φ, hK, hφ⟩ := exists_map_field p
  let := hK.toField
  obtain ⟨f, hf, -⟩ := he.existsUnique K φ (isUnit_iff_ne_zero.2 fun h => hp (hφ ▸ h))
  exact ⟨PrimeSpectrum.comap f.hom.toRingHom ⊥,
    (FurtherNotions.comap_comap_hom hf _).trans (PrimeSpectrum.ext hφ)⟩

/-- **Basic opens.**  The localisations of an animated algebra `A` at elements `r i` of `π₀ A` cover
`Spec A` exactly when the `r i` generate the unit ideal. -/
theorem isJointlySurjective_localisation_iff
    {r : ι → pointRing (animatedAlgebras.piZero k) (𝟙 _) A}
    (he : ∀ i, IsLocalisationAt (animatedAlgebras.piZero k) (e i) (r i)) :
    IsJointlySurjective (animatedAlgebras.piZero k) (Prestack.Spec A).proj
        (fun i => Prestack.Spec.edgePoint (e i)) ↔ Ideal.span (Set.range r) = ⊤ := by
  rw [FurtherNotions.isJointlySurjective_edgePoint_iff, ← PrimeSpectrum.iSup_basicOpen_eq_top_iff,
    Set.iUnion_congr fun i => range_comap_of_isLocalisationAt (he i),
    ← TopologicalSpace.Opens.coe_iSup, ← TopologicalSpace.Opens.coe_top, SetLike.coe_set_eq]

/-- **Smooth atlases of an affine.**  Over the rationals, maps `A → C i` of animated algebras are an
atlas of `Spec A` with smooth base changes exactly when they are smooth and cover `Spec A`. -/
theorem isAffineAtlas_spec_iff [Algebra ℚ k] :
    IsAffineAtlas (animatedAlgebras.piZero k) (Prestack.Spec A).proj
        (fun i => Prestack.Spec.edgePoint (e i)) {f | animatedAlgebras.IsSmooth f} ↔
      (∀ i, animatedAlgebras.IsSmooth (e i).edge) ∧
        IsJointlySurjective (animatedAlgebras.piZero k) (Prestack.Spec A).proj
          (fun i => Prestack.Spec.edgePoint (e i)) := by
  refine and_congr_left' (forall_congr' fun i => ?_)
  have h : (Prestack.Spec A).proj.app _ (sliceEdgeOfEdge (e i)).edge = (e i).edge :=
    forget_sliceEdgeOfEdge (e i)
  exact ⟨fun hi => h ▸ Prestack.IsSmoothPoint.isSmooth_of_isStronglyInitial hi
      (HomInitial.isStronglyInitial_identity A) (sliceEdgeOfEdge (e i)),
    fun hi => Prestack.IsSmoothPoint.of_isSmooth_edge
      (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k)
      (Prestack.Spec.isSmoothPoint_identityPoint A) (sliceEdgeOfEdge (e i)) (h.symm ▸ hi)⟩

end Prestack

/-! ### Classical affine schemes -/

/-- The classical affine scheme of an algebra `R`, whose points are the algebras under `R`. -/
def classicalSpec (R : CommAlgCat.{u} k) : nerve (Under R) ⟶ nerve (CommAlgCat.{u} k) :=
  nerveMap (Under.forget R)

/-- The point of the classical affine scheme of `R` given by a map of algebras. -/
def classicalPoint {R S : CommAlgCat.{u} k} (f : R ⟶ S) : (nerve (Under R)) _⦋0⦌ :=
  nerveEquiv.symm (Under.mk f)

/-- **Coverings of a classical affine scheme.**  Maps `f i : R → S i` of algebras are a jointly
surjective family of points of the classical affine scheme of `R` exactly when the spectra of the
`S i` cover that of `R`. -/
theorem isJointlySurjective_classicalSpec_iff {R : CommAlgCat.{u} k} {ι : Type (u + 1)}
    {S : ι → CommAlgCat.{u} k} (f : ∀ i, R ⟶ S i) :
    IsJointlySurjective (𝟙 _) (classicalSpec R) (fun i => classicalPoint (f i)) ↔
      ⋃ i, Set.range (PrimeSpectrum.comap (f i).hom.toRingHom) = Set.univ := by
  have m {x y : Under R} (g : x ⟶ y) :
      pointMap (𝟙 _) (classicalSpec R) (nerve.edgeMk g) = g.right :=
    nerve.homEquiv_edgeMk_map_nerveMap g (Under.forget R)
  refine ⟨fun h => Set.eq_univ_of_forall fun p => ?_, fun h y r => ?_⟩
  · obtain ⟨i, z, e, g, q, hq⟩ := h (classicalPoint (𝟙 R)) p
    obtain ⟨z, rfl⟩ := (nerveEquiv (C := Under R)).symm.surjective z
    obtain ⟨e, rfl⟩ := nerve.edgeMk_surjective e
    obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective g
    have hz : f i ≫ g.right = e.right :=
      (Under.w g).trans ((Under.w e).symm.trans (Category.id_comp _))
    exact Set.mem_iUnion.2 ⟨i, _, (FurtherNotions.comap_comap_hom (hz.trans (m e).symm) q).trans hq⟩
  · obtain ⟨y, rfl⟩ := (nerveEquiv (C := Under R)).symm.surjective y
    obtain ⟨i, P, hP⟩ :=
      Set.mem_iUnion.1 (h ▸ Set.mem_univ (PrimeSpectrum.comap y.hom.hom.toRingHom r))
    obtain ⟨C, a, b, hab, hr⟩ := FurtherNotions.exists_common_prime y.hom (f i) r P hP.symm
    exact ⟨i, nerveEquiv.symm (Under.mk (y.hom ≫ a)), nerve.edgeMk (Under.homMk a rfl),
      nerve.edgeMk (Under.homMk b hab.symm),
      (m (Under.homMk a rfl : y ⟶ Under.mk (y.hom ≫ a))).symm ▸ hr⟩

/-- The algebra `ℚ × ℚ`. -/
abbrev ratProd : CommAlgCat.{0} ℚ :=
  CommAlgCat.of ℚ (ℚ × ℚ)

/-- The two projections of `ℚ × ℚ`. -/
def projection (i : ULift.{1} Bool) : ratProd ⟶ CommAlgCat.of ℚ ℚ :=
  CommAlgCat.ofHom (if i.down then AlgHom.fst ℚ ℚ ℚ else AlgHom.snd ℚ ℚ ℚ)

/-- Example: the spectrum of `ℚ × ℚ` is covered by its two points. -/
theorem isJointlySurjective_projection :
    IsJointlySurjective (𝟙 _) (classicalSpec ratProd)
      (fun i => classicalPoint (projection i)) := by
  refine (isJointlySurjective_classicalSpec_iff projection).2 (Set.eq_univ_of_forall fun p => ?_)
  have h : ((1 : ℚ), (0 : ℚ)) * (0, 1) ∈ p.asIdeal := by
    rw [Prod.mk_mul_mk, mul_zero, zero_mul]
    exact p.asIdeal.zero_mem
  have key (i : ULift.{1} Bool) (x : ℚ × ℚ) (hx : x ∈ p.asIdeal)
      (hi : ∀ y : ℚ × ℚ, (projection i).hom y = 0 → y = y * x) :
      p ∈ Set.range (PrimeSpectrum.comap (projection i).hom.toRingHom) := by
    rw [range_comap_of_surjective]
    · intro y hy
      exact hi y hy ▸ p.asIdeal.mul_mem_left y hx
    · rcases i with ⟨_ | _⟩
      exacts [fun x => ⟨(0, x), rfl⟩, fun x => ⟨(x, 0), rfl⟩]
  rcases p.2.mem_or_mem h with h | h
  · exact Set.mem_iUnion.2 ⟨⟨false⟩, key _ _ h fun y hy => Prod.ext (mul_one _).symm
      ((show y.2 = 0 from hy).trans (mul_zero _).symm)⟩
  · exact Set.mem_iUnion.2 ⟨⟨true⟩, key _ _ h fun y hy => Prod.ext
      ((show y.1 = 0 from hy).trans (mul_zero _).symm) (mul_one _).symm⟩

/-! ### Atlases -/

section Atlas

open Limits FurtherTheory.AffineMorphism

/-- **Atlases of a classical affine scheme.**  Maps `f i : R → S i` of algebras are an atlas of the
classical affine scheme of `R`, with a property `P` stable under composition and base change,
exactly when they have the property `P` and the spectra of the `S i` cover that of `R`. -/
theorem isAffineAtlas_classicalSpec_iff (P : MorphismProperty (CommAlgCat.{u} k))
    [P.IsMultiplicative] [P.IsStableUnderCobaseChange] {R : CommAlgCat.{u} k} {ι : Type (u + 1)}
    {S : ι → CommAlgCat.{u} k} (f : ∀ i, R ⟶ S i) :
    IsAffineAtlas (𝟙 _) (classicalSpec R) (fun i => classicalPoint (f i))
        {e | P (show ComposableArrows (CommAlgCat.{u} k) 1 from e).hom} ↔
      (∀ i, P (f i)) ∧ ⋃ i, Set.range (PrimeSpectrum.comap (f i).hom.toRingHom) = Set.univ := by
  refine and_congr (forall_congr' fun i => (isAffineMorphismWith_point_nerve_iff P
    (leftFibrations_nerveMap_under R) (Under.mk (f i))).trans ⟨fun h => ?_, fun h y => ?_⟩)
    (isJointlySurjective_classicalSpec_iff f)
  · obtain ⟨c, ⟨hc⟩, h⟩ := h (Under.mk (𝟙 R))
    have sq := IsPushout.of_isColimit (IsColimit.pushoutCoconeEquivBinaryCofanInverse hc)
    have := sq.isIso_inl_of_isIso
    exact (P.cancel_right_of_respectsIso (f i) _).1
      ((congrArg (P ·) (sq.w.trans (Category.id_comp _))).mpr h)
  · have := hasPushouts_commAlgCat (k := k)
    let g : R ⟶ y.right := y.hom
    exact ⟨_, ⟨IsColimit.pushoutCoconeEquivBinaryCofanFunctor (pushoutIsPushout (f i) g)⟩,
      P.pushout_inr (f i) g h⟩

variable (k)

/-- The smooth maps of algebras contain the identities and are stable under composition. -/
instance : (SatakeTheory.Transforms.smoothMaps k).IsMultiplicative where
  id_mem A := RingHom.Smooth.id A

/-- The origin of the fat point `Spec k[ε]`. -/
def fatOrigin : CommAlgCat.of k (DualNumber k) ⟶ CommAlgCat.of k k :=
  CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k k)

/-- It is not smooth, as the quotient map from `k[ε]` to `k` has no section over `k[ε]`. -/
theorem not_smooth_fatOrigin [Nontrivial k] : ¬(fatOrigin k).hom.toRingHom.Smooth := by
  intro (h : (TrivSqZeroExt.fstHom k k k).toRingHom.Smooth)
  algebraize [(TrivSqZeroExt.fstHom k k k).toRingHom]
  let s := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id (DualNumber k) k)
    (Algebra.ofId (DualNumber k) k) (fun a => ⟨TrivSqZeroExt.inl a, rfl⟩)
    ⟨2, TrivSqZeroExt.kerIdeal_sq k k⟩
  have h : s 0 = DualNumber.eps := s.commutes DualNumber.eps
  exact zero_ne_one (congrArg TrivSqZeroExt.snd ((map_zero s).symm.trans h))

/-- Non-example: the origin covers the fat point, and is no smooth atlas of it. -/
theorem not_isAffineAtlas_fatOrigin [Nontrivial k] :
    IsJointlySurjective (𝟙 _) (classicalSpec (CommAlgCat.of k (DualNumber k)))
        (fun _ : PUnit.{u + 2} => classicalPoint (fatOrigin k)) ∧
      ¬IsAffineAtlas (𝟙 _) (classicalSpec (CommAlgCat.of k (DualNumber k)))
        (fun _ : PUnit.{u + 2} => classicalPoint (fatOrigin k))
        {e | (show ComposableArrows (CommAlgCat.{u} k) 1 from e).hom.hom.toRingHom.Smooth} := by
  refine ⟨(isJointlySurjective_classicalSpec_iff fun _ => fatOrigin k).2
    (Set.eq_univ_of_forall fun p => Set.mem_iUnion.2 ⟨⟨⟩, ?_⟩), fun h => not_smooth_fatOrigin k
      (((isAffineAtlas_classicalSpec_iff (SatakeTheory.Transforms.smoothMaps k) _).1 h).1 ⟨⟩)⟩
  rw [range_comap_of_surjective _ _ fun a => ⟨TrivSqZeroExt.inl a, rfl⟩]
  exact p.2.le_of_pow_le ((TrivSqZeroExt.kerIdeal_sq k k).trans_le bot_le)

/-- The classifying prestack of the additive group is a prestack in groupoids. -/
theorem leftFibrations_addClassifying : leftFibrations (nerveMap (AddClassifying.forget k)) := by
  refine leftFibrations_nerveMap_of_existsUnique _ (fun a B f => ?_)
    fun {a b} φ c g (w : b.alg ⟶ c.alg) (h : φ.1 ≫ w = g.1) => ?_
  · let φ : a ⟶ ⟨B⟩ := (f, 0)
    exact ⟨_, φ, IsHomLift.map (AddClassifying.forget k) φ⟩
  · refine ⟨(w, g.2 - w.hom φ.2), ⟨rfl, Prod.ext h (add_sub_cancel _ _)⟩, fun χ hχ => ?_⟩
    have h₁ : χ.1 = w := hχ.1
    have h₂ : χ.1.hom φ.2 + χ.2 = g.2 := congrArg Prod.snd hχ.2
    exact Prod.ext h₁ (eq_sub_of_add_eq' (h₁ ▸ h₂))

/-- **Example: an atlas of a stack.**  The trivial torsor over `k` is a smooth atlas of the
classifying prestack of the additive group. -/
theorem isAffineAtlas_trivialTorsor :
    IsAffineAtlas (𝟙 _) (nerveMap (AddClassifying.forget k))
      (fun _ : PUnit.{u + 2} => nerveEquiv.symm ((trivialTorsor k).obj (CommAlgCat.of k k)))
      {e | (show ComposableArrows (CommAlgCat.{u} k) 1 from e).hom.hom.toRingHom.Smooth} := by
  refine ⟨fun _ => (isAffineMorphismWith_point_nerve_iff (SatakeTheory.Transforms.smoothMaps k)
    (leftFibrations_addClassifying k) _).2 fun y => ?_,
    isJointlySurjective_of_nonempty_edge _ _ fun y => ?_⟩
  · let j : (trivialTorsor k).obj (CommAlgCat.of k k) ⟶ ⟨CommAlgCat.of k (Polynomial y.alg)⟩ :=
      (trivialTorsor k).map (CommAlgCat.ofHom (Algebra.ofId k _))
    have hj {T : AddClassifying k} (g : CommAlgCat.of k (Polynomial y.alg) ⟶ T.alg) (r : T.alg)
        (s : (trivialTorsor k).obj (CommAlgCat.of k k) ⟶ T) :
        j ≫ (show _ ⟶ T from (g, r)) = s ↔ r = s.2 := by
      have h : g.hom 0 + r = r := (congrArg (· + r) (map_zero g.hom)).trans (zero_add r)
      exact ⟨fun hs => h.symm.trans (congrArg Prod.snd hs), fun hr =>
        Prod.ext (CommAlgCat.hom_ext (Algebra.ext_id _ _ _)) (h.trans hr)⟩
    have key {T : AddClassifying k} (s : (trivialTorsor k).obj (CommAlgCat.of k k) ⟶ T)
        (t : y ⟶ T) : ∃! g : (⟨CommAlgCat.of k (Polynomial y.alg)⟩ : AddClassifying k) ⟶ T,
          j ≫ g = s ∧ variableArrow k y.alg ≫ g = t := by
      obtain ⟨g, hg, hu⟩ := (bijective_variableArrow k y.alg T.alg).existsUnique (t.1, t.2 - s.2)
      have h₁ : (variableArrow k y.alg).1 ≫ g = t.1 := congrArg Prod.fst hg
      have h₂ : g.hom Polynomial.X + 0 = t.2 - s.2 := congrArg Prod.snd hg
      refine ⟨(g, s.2), ⟨(hj g s.2 s).2 rfl, Prod.ext h₁ ?_⟩, ?_⟩
      · exact (congrArg (· + s.2) ((add_zero _).symm.trans h₂)).trans (sub_add_cancel _ _)
      · rintro ⟨g', r⟩ ⟨h, h'⟩
        obtain rfl := (hj g' r s).1 h
        have h₃ : (variableArrow k y.alg).1 ≫ g' = t.1 := congrArg Prod.fst h'
        exact Prod.ext (hu g' (Prod.ext h₃
          ((add_zero _).trans (eq_sub_of_add_eq (congrArg Prod.snd h'))))) rfl
    refine ⟨BinaryCofan.mk j (variableArrow k y.alg), ⟨BinaryCofan.isColimitMk
      (fun s => (key s.inl s.inr).choose) (fun s => (key s.inl s.inr).choose_spec.1.1)
      (fun s => (key s.inl s.inr).choose_spec.1.2)
      fun s m h₁ h₂ => (key s.inl s.inr).choose_spec.2 m ⟨h₁, h₂⟩⟩, ?_⟩
    exact show (algebraMap y.alg (Polynomial y.alg)).Smooth from RingHom.smooth_algebraMap.2 {}
  · obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
    exact ⟨⟨⟩, ⟨nerve.edgeMk ((trivialTorsor k).map (CommAlgCat.ofHom (Algebra.ofId k y.alg)))⟩⟩

variable {k}

/-- With `S` the smooth maps of animated algebras these are the smooth atlases of Artin stacks. -/
theorem isAffineAtlas_smooth_iff {Y : Prestack k} {ι : Type (u + 1)} {v : ι → Y.points _⦋0⦌} :
    IsAffineAtlas (animatedAlgebras.piZero k) Y.proj v {e | animatedAlgebras.IsSmooth e} ↔
      Prestack.IsSmoothAtlas Y v :=
  Iff.rfl

/-- **Example: an atlas of a scheme that is not affine.**  Two copies of `Spec k` glued where `x` is
invertible, for `k = K[x]` the line with doubled origin, have a smooth atlas by two affines. -/
theorem exists_isAffineAtlas_doubledLine [IsDomain k] [Algebra ℚ k] {x : k} (hx : x ≠ 0)
    (hu : ¬IsUnit x) :
    (¬∃ v : (FurtherNotions.doubledPrestack (PrimeSpectrum.basicOpen x)).points _⦋0⦌,
      IsStronglyInitial v) ∧
    ∃ y : ULift.{u + 1} (Fin 2) →
        (FurtherNotions.doubledPrestack (PrimeSpectrum.basicOpen x)).points _⦋0⦌,
      IsAffineAtlas (animatedAlgebras.piZero k)
        (FurtherNotions.doubledPrestack (PrimeSpectrum.basicOpen x)).proj y
        {e | animatedAlgebras.IsSmooth e} := by
  obtain ⟨h, y, hy, hs⟩ := SmoothPointsSanity.exists_isSmoothPoint_doubledLine hx hu
  refine ⟨h, fun i => y i.down, fun i => hy i.down,
    isJointlySurjective_iff_isField.2 fun z hz => ⟨z, hz, ⟨SSet.Edge.id _⟩, ?_⟩⟩
  obtain ⟨i, hi⟩ := hs z.pt
    (MulEquiv.isField hz (CommAlgCat.algEquivOfIso z.ringIso).toMulEquiv)
  exact ⟨⟨i⟩, hi⟩

end Atlas

end DerivedGeometry.AtlasSanity
