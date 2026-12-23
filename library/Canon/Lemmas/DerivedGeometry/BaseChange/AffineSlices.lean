import Canon.DerivedGeometry.AffineMorphism
import Canon.DerivedGeometry.DeRham
import Canon.Lemmas.DerivedGeometry.AffineProduct.DGCoproduct
import Canon.Lemmas.DerivedGeometry.QCohModel
import Canon.Lemmas.InfinityCat.CoCartesianBaseEquivalence
import Canon.Lemmas.InfinityCat.CoherentVertices
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.AffineTriples

/-!
# Affine slices of prestacks with affine diagonal

Let `q : Y ⟶ S` be a left fibration with affine diagonal over a quasicategory with binary
coproducts.  The fibre product of the slices of `Y` under `y` and `b` is the base change along
the diagonal of their fibre product over `S`, which is corepresented by the pushforwards of `y`
and `b` to the coproduct of their images, so the slice under `y` is affine over `Y`.  Animated
algebras have such coproducts when dg algebras model them, so this applies to points and to dg
points of prestacks with affine diagonal.

## Main results

* `DerivedGeometry.isAffineMorphism_forget_of_hasAffineDiagonal`: the general statement.
* `DerivedGeometry.exists_isStronglyInitial_slices_animatedAlgebras`: coproducts of animated
  algebras as fibre products of slices.
* `DerivedGeometry.Prestack.isAffineMorphism_forget_points`,
  `DerivedGeometry.Prestack.isAffineMorphism_forget_dgPoints`: the two readings for prestacks.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

noncomputable section

namespace SSet.leftFibrations

open InfinityCat

variable {S T A X : SSet.{u}}

/-- The base change along any map of a map over the base that matches strongly initial vertices
of left fibrations is an equivalence. -/
theorem isEquivalence_pullback_map [Quasicategory T] {p : A ⟶ S} {q : X ⟶ S}
    (hp : leftFibrations p) (hq : leftFibrations q) (f : A ⟶ X) (hf : f ≫ q = p) {a : A _⦋0⦌}
    (ha : IsStronglyInitial a) (hfa : IsStronglyInitial (f.app _ a)) (h : T ⟶ S) :
    InfinityCat.IsEquivalence (pullback.lift (pullback.fst p h ≫ f) (pullback.snd p h)
      (by rw [Category.assoc, hf, pullback.condition]) : pullback p h ⟶ pullback q h) := by
  obtain ⟨g, hg, hgx⟩ := exists_map_of_isStronglyInitial hp q hfa a
    (ConcreteCategory.congr_hom (NatTrans.congr_app hf (op ⦋0⦌)) a).symm
  obtain ⟨H, b, c, d⟩ := exists_homotopy_of_isStronglyInitial hp ha (𝟙 _) (f ≫ g)
    (by rw [Category.id_comp, Category.assoc, hg, hf]) hgx.symm
  obtain ⟨K, k, l, m⟩ := exists_homotopy_of_isStronglyInitial hq hfa (g ≫ f) (𝟙 _)
    (by rw [Category.id_comp, Category.assoc, hf, hg]) (congrArg (f.app _) hgx)
  rw [Category.id_comp] at d
  rw [Category.assoc, hf, hg] at m
  let F : pullback p h ⟶ pullback q h := pullback.lift (pullback.fst p h ≫ f) (pullback.snd p h)
    (by rw [Category.assoc, hf, pullback.condition])
  let G : pullback q h ⟶ pullback p h := pullback.lift (pullback.fst q h ≫ g) (pullback.snd q h)
    (by rw [Category.assoc, hg, pullback.condition])
  let H' : pullback p h ⊗ Δ[1] ⟶ pullback p h :=
    pullback.lift (pullback.fst p h ▷ Δ[1] ≫ H) (fst _ _ ≫ pullback.snd p h) (by
      rw [Category.assoc, d, whiskerRight_fst_assoc, Category.assoc, pullback.condition])
  let K' : pullback q h ⊗ Δ[1] ⟶ pullback q h :=
    pullback.lift (pullback.fst q h ▷ Δ[1] ≫ K) (fst _ _ ≫ pullback.snd q h) (by
      rw [Category.assoc, m, whiskerRight_fst_assoc, Category.assoc, pullback.condition])
  have hp' : leftFibrations (pullback.snd p h) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (IsPullback.of_hasPullback p h) hp
  have hq' : leftFibrations (pullback.snd q h) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (IsPullback.of_hasPullback q h) hq
  have := hp'.innerFibration
  have := hq'.innerFibration
  refine ⟨quasicategory_of_innerFibration (pullback.snd p h),
    quasicategory_of_innerFibration (pullback.snd q h), G,
    areNaturallyEquivalent_of_homotopy hp' H' (p := pullback.snd p h) ?_ ?_ ?_,
    areNaturallyEquivalent_of_homotopy hq' K' (p := pullback.snd q h) ?_ ?_ ?_⟩
  · exact pullback.lift_snd _ _ _
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, ι₀_comp_assoc, b, Category.comp_id,
        Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, ι₀_fst_assoc, Category.id_comp]
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, ι₁_comp_assoc, c, Category.assoc,
        pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc]
    · rw [Category.assoc, pullback.lift_snd, ι₁_fst_assoc, Category.assoc, pullback.lift_snd,
        pullback.lift_snd]
  · exact pullback.lift_snd _ _ _
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, ι₀_comp_assoc, k, Category.assoc,
        pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc]
    · rw [Category.assoc, pullback.lift_snd, ι₀_fst_assoc, Category.assoc, pullback.lift_snd,
        pullback.lift_snd]
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, ι₁_comp_assoc, l, Category.comp_id,
        Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, ι₁_fst_assoc, Category.id_comp]

/-- Base changes of left fibrations corepresented over the same vertex are corepresented
together. -/
theorem exists_isStronglyInitial_baseChange [Quasicategory T] {p : A ⟶ S} {q : X ⟶ S}
    (hp : leftFibrations p) (hq : leftFibrations q) {a : A _⦋0⦌} {x : X _⦋0⦌}
    (ha : IsStronglyInitial a) (hx : IsStronglyInitial x) (e : q.app _ x = p.app _ a) (h : T ⟶ S)
    {w : (pullback p h) _⦋0⦌} (hw : IsStronglyInitial w) :
    ∃ z : (pullback q h) _⦋0⦌, IsStronglyInitial z := by
  obtain ⟨f, hf, hfa⟩ := exists_map_of_isStronglyInitial hq p ha x e
  exact ⟨_, (isEquivalence_pullback_map hp hq f hf ha (hfa.symm ▸ hx) h).isStronglyInitial_app hw⟩

/-- The base change along an equivalence of a left fibration with a strongly initial vertex has
one. -/
theorem exists_isStronglyInitial_pullback_equivalence {p : A ⟶ S} (hp : leftFibrations p)
    {t : T ⟶ S} (ht : InfinityCat.IsEquivalence t) {a : A _⦋0⦌} (ha : IsStronglyInitial a) :
    ∃ l : (pullback p t) _⦋0⦌, IsStronglyInitial l := by
  obtain ⟨-, _, G, -, hG⟩ := id ht
  obtain ⟨-, j, -, hj⟩ := (leftFibrations.isCoCartesianFibration hp)
    |>.exists_isEquivalence_lift_of_isPullback (IsPullback.of_hasPullback p t) ht hG.symm
  exact ⟨_, hj.isStronglyInitial_app ha⟩

/-- A fibre product of left fibrations has a strongly initial vertex exactly when the fibre
product of their base changes along an equivalence has one. -/
theorem exists_isStronglyInitial_pullback_baseChange_iff {B : SSet.{u}} {p : A ⟶ S} {q : B ⟶ S}
    (hp : leftFibrations p) (hq : leftFibrations q) {t : T ⟶ S}
    (ht : InfinityCat.IsEquivalence t) :
    (∃ z : (pullback (pullback.snd p t) (pullback.snd q t)) _⦋0⦌, IsStronglyInitial z) ↔
      ∃ w : (pullback p q) _⦋0⦌, IsStronglyInitial w := by
  let p' := pullback.snd p t
  let q' := pullback.snd q t
  let m : pullback p' q' ⟶ pullback p q :=
    pullback.lift (pullback.fst p' q' ≫ pullback.fst p t) (pullback.snd p' q' ≫ pullback.fst q t)
      (by rw [Category.assoc, Category.assoc, pullback.condition, pullback.condition,
        pullback.condition_assoc])
  have sq : IsPullback m (pullback.fst p' q' ≫ p') (pullback.fst p q ≫ p) t := by
    refine IsPullback.mk' ?_ (fun Z φ φ' h₁ h₂ => ?_) fun Z a b hab => ?_
    · rw [pullback.lift_fst_assoc, Category.assoc, Category.assoc, pullback.condition]
    · have e₁ := congrArg (· ≫ pullback.fst p q) h₁
      have e₂ := congrArg (· ≫ pullback.snd p q) h₁
      simp only [m, Category.assoc, pullback.lift_fst, pullback.lift_snd] at e₁ e₂
      refine pullback.hom_ext (pullback.hom_ext ?_ ?_) (pullback.hom_ext ?_ ?_)
      · simpa only [Category.assoc] using e₁
      · simpa only [Category.assoc] using h₂
      · simpa only [Category.assoc] using e₂
      · simpa only [Category.assoc, p', q', pullback.condition] using h₂
    · have ha : (a ≫ pullback.fst p q) ≫ p = b ≫ t := by rw [Category.assoc, hab]
      have hb : (a ≫ pullback.snd p q) ≫ q = b ≫ t := by
        rw [Category.assoc, ← pullback.condition, hab]
      refine ⟨pullback.lift (pullback.lift _ b ha) (pullback.lift _ b hb)
        (by simp only [p', q', pullback.lift_snd]), pullback.hom_ext ?_ ?_, ?_⟩
      · simp only [m, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      · simp only [m, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
          pullback.lift_fst]
      · simp only [p', pullback.lift_fst_assoc, pullback.lift_snd]
  have hπ : leftFibrations (pullback.fst p q ≫ p) := fst_comp_pullback hp hq
  obtain ⟨-, _, G, -, hG⟩ := id ht
  obtain ⟨hm, j, -, hj⟩ := (leftFibrations.isCoCartesianFibration hπ)
    |>.exists_isEquivalence_lift_of_isPullback sq ht hG.symm
  exact ⟨fun ⟨z, hz⟩ => ⟨_, hm.isStronglyInitial_app hz⟩,
    fun ⟨w, hw⟩ => ⟨_, hj.isStronglyInitial_app hw⟩⟩

end SSet.leftFibrations

namespace DerivedGeometry

open InfinityCat

/-- A left fibration with affine diagonal over a quasicategory with binary coproducts has affine
slices. -/
theorem isAffineMorphism_forget_of_hasAffineDiagonal {Y S : SSet.{u}} [SSet.Quasicategory S]
    {q : Y ⟶ S} (hq : SSet.leftFibrations q) (hdiag : HasAffineDiagonal q)
    (hS : ∀ s a : S _⦋0⦌, ∃ w : (pullback (altSlice.forget (SSet.const s : Δ[0] ⟶ S))
      (altSlice.forget (SSet.const a : Δ[0] ⟶ S))) _⦋0⦌, IsStronglyInitial w)
    (y : Y _⦋0⦌) :
    IsAffineMorphism (altSlice.forget (SSet.const y : Δ[0] ⟶ Y)) := by
  intro b
  have := hq.innerFibration
  have : SSet.Quasicategory Y := SSet.quasicategory_of_innerFibration q
  let σy := altSlice.forget (SSet.const y : Δ[0] ⟶ Y)
  let σb := altSlice.forget (SSet.const b : Δ[0] ⟶ Y)
  have hy : SSet.leftFibrations σy := altSlice.leftFibrations_forget _
  have hb : SSet.leftFibrations σb := altSlice.leftFibrations_forget _
  obtain ⟨iy, hiy, eiy⟩ := exists_isStronglyInitial_slice y
  obtain ⟨ib, hib, eib⟩ := exists_isStronglyInitial_slice b
  obtain ⟨is, his, eis⟩ := exists_isStronglyInitial_slice (q.app _ y)
  obtain ⟨ia, hia, eia⟩ := exists_isStronglyInitial_slice (q.app _ b)
  -- the two affines over the base are corepresented by the coproduct
  obtain ⟨w, hw⟩ := hS (q.app _ y) (q.app _ b)
  obtain ⟨r, hr, -⟩ := SSet.leftFibrations.exists_isStronglyInitial_pullback
    (altSlice.leftFibrations_forget _) (altSlice.leftFibrations_forget _)
    (MorphismProperty.comp_mem SSet.leftHornInclusions.rlp σy q hy hq)
    (MorphismProperty.comp_mem SSet.leftHornInclusions.rlp σb q hb hq) his hia hiy hib
    ((congrArg (q.app _) eiy).trans eis.symm) ((congrArg (q.app _) eib).trans eia.symm) hw
  -- their fibre product is a left fibration over the pairs of points
  let sqW := isPullback_fibreProduct q q
  have hW : SSet.leftFibrations ((fibreProduct q q).ι ≫ fst Y Y) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) sqW.flip hq
  have := hW.innerFibration
  have : SSet.Quasicategory (fibreProduct q q : SSet.{u}) :=
    SSet.quasicategory_of_innerFibration ((fibreProduct q q).ι ≫ fst Y Y)
  let φ : pullback (σy ≫ q) (σb ≫ q) ⟶ (fibreProduct q q : SSet.{u}) :=
    sqW.lift (pullback.fst _ _ ≫ σy) (pullback.snd _ _ ≫ σb)
      (by simpa only [Category.assoc] using pullback.condition)
  have hφ : SSet.leftFibrations φ := by
    intro A B i hi
    refine ⟨fun {s t} sq => ?_⟩
    have e₁ := congrArg (· ≫ (fibreProduct q q).ι ≫ fst Y Y) sq.w
    have e₂ := congrArg (· ≫ (fibreProduct q q).ι ≫ snd Y Y) sq.w
    simp only [φ, Category.assoc, IsPullback.lift_fst, IsPullback.lift_snd] at e₁ e₂
    have := hy i hi
    have := hb i hi
    have sq₁ : CommSq (s ≫ pullback.fst _ _) i σy (t ≫ (fibreProduct q q).ι ≫ fst Y Y) :=
      ⟨by rw [Category.assoc, e₁]⟩
    have sq₂ : CommSq (s ≫ pullback.snd _ _) i σb (t ≫ (fibreProduct q q).ι ≫ snd Y Y) :=
      ⟨by rw [Category.assoc, e₂]⟩
    refine ⟨⟨⟨pullback.lift sq₁.lift sq₂.lift ?_, pullback.hom_ext ?_ ?_, sqW.hom_ext ?_ ?_⟩⟩⟩
    · rw [reassoc_of% sq₁.fac_right, reassoc_of% sq₂.fac_right]
      simpa only [Category.assoc] using congrArg (t ≫ ·) sqW.w
    · rw [Category.assoc, pullback.lift_fst, sq₁.fac_left]
    · rw [Category.assoc, pullback.lift_snd, sq₂.fac_left]
    · simp only [φ, Category.assoc, IsPullback.lift_fst, pullback.lift_fst_assoc]
      exact sq₁.fac_right
    · simp only [φ, Category.assoc, IsPullback.lift_snd, pullback.lift_snd_assoc]
      exact sq₂.fac_right
  -- the diagonal pulls it back to a corepresented prestack
  let δ := diagonal q
  obtain ⟨iv, hiv, eiv⟩ := exists_isStronglyInitial_slice (φ.app _ r)
  obtain ⟨c, hc⟩ := (exists_isStronglyInitial_pointFibreProduct_iff δ _).1 (hdiag (φ.app _ r))
  obtain ⟨z, hz⟩ := SSet.leftFibrations.exists_isStronglyInitial_baseChange
    (altSlice.leftFibrations_forget _) hφ hiv hr eiv.symm δ
    ((isStronglyInitial_app_iff_of_isIso (pullbackSymmetry δ _).hom c).2 hc)
  have d₁ : δ ≫ (fibreProduct q q).ι ≫ fst Y Y = 𝟙 Y := rfl
  have d₂ : δ ≫ (fibreProduct q q).ι ≫ snd Y Y = 𝟙 Y := rfl
  have key₁ : pullback.fst φ δ ≫ pullback.fst _ _ ≫ σy = pullback.snd φ δ := by
    have := congrArg (· ≫ (fibreProduct q q).ι ≫ fst Y Y) (pullback.condition (f := φ) (g := δ))
    simpa only [φ, Category.assoc, IsPullback.lift_fst, d₁, Category.comp_id] using this
  have key₂ : pullback.fst φ δ ≫ pullback.snd _ _ ≫ σb = pullback.snd φ δ := by
    have := congrArg (· ≫ (fibreProduct q q).ι ≫ snd Y Y) (pullback.condition (f := φ) (g := δ))
    simpa only [φ, Category.assoc, IsPullback.lift_snd, d₂, Category.comp_id] using this
  let back : pullback σy σb ⟶ pullback φ δ :=
    pullback.lift (pullback.lift (pullback.fst σy σb) (pullback.snd σy σb)
      (by rw [pullback.condition_assoc])) (pullback.fst σy σb ≫ σy) (sqW.hom_ext
        (by simp only [φ, Category.assoc, IsPullback.lift_fst, pullback.lift_fst_assoc, d₁,
          Category.comp_id])
        (by simp only [φ, Category.assoc, IsPullback.lift_snd, pullback.lift_snd_assoc, d₂,
          Category.comp_id, pullback.condition]))
  let forth : pullback φ δ ⟶ pullback σy σb :=
    pullback.lift (pullback.fst φ δ ≫ pullback.fst _ _) (pullback.fst φ δ ≫ pullback.snd _ _)
      (by rw [Category.assoc, Category.assoc, key₁, key₂])
  have : IsIso forth := by
    refine ⟨back, pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_, pullback.hom_ext ?_ ?_⟩
    · simp only [forth, back, Category.assoc, pullback.lift_fst, Category.id_comp]
    · simp only [forth, back, Category.assoc, pullback.lift_fst, pullback.lift_snd,
        Category.id_comp]
    · simp only [forth, back, Category.assoc, pullback.lift_snd, pullback.lift_fst_assoc,
        Category.id_comp, key₁]
    · simp only [forth, back, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        Category.id_comp]
    · simp only [forth, back, Category.assoc, pullback.lift_snd, pullback.lift_fst_assoc,
        Category.id_comp]
  exact (exists_isStronglyInitial_pointFibreProduct_iff σy b).2
    ⟨_, (isStronglyInitial_app_iff_of_isIso forth z).2 hz⟩

variable {k : Type u} [CommRing k]

/-- **Coproducts of animated algebras**: when semifree algebras model animated algebras, the
fibre product of two slices of animated algebras has a strongly initial vertex. -/
theorem exists_isStronglyInitial_slices_animatedAlgebras [Algebra ℚ k]
    (hT : InfinityCat.IsEquivalence (toAnimated k)) (s a : (animatedAlgebras k) _⦋0⦌) :
    ∃ w : (pullback (altSlice.forget (SSet.const s : Δ[0] ⟶ animatedAlgebras k))
      (altSlice.forget (SSet.const a : Δ[0] ⟶ animatedAlgebras k))) _⦋0⦌,
        IsStronglyInitial w := by
  have := animatedAlgebras.quasicategory k
  have : SSet.Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have hs : SSet.leftFibrations (altSlice.forget (SSet.const s : Δ[0] ⟶ animatedAlgebras k)) :=
    altSlice.leftFibrations_forget _
  have ha : SSet.leftFibrations (altSlice.forget (SSet.const a : Δ[0] ⟶ animatedAlgebras k)) :=
    altSlice.leftFibrations_forget _
  obtain ⟨is, his, -⟩ := exists_isStronglyInitial_slice s
  obtain ⟨ia, hia, -⟩ := exists_isStronglyInitial_slice a
  obtain ⟨ls, hls⟩ := SSet.leftFibrations.exists_isStronglyInitial_pullback_equivalence hs hT his
  obtain ⟨la, hla⟩ := SSet.leftFibrations.exists_isStronglyInitial_pullback_equivalence ha hT hia
  let R : (semifreeAlgebras k).Obj :=
    ((pullback.snd (altSlice.forget _) (toAnimated k)).app _ ls).obj ⟨⟨0⟩⟩
  let Q : (semifreeAlgebras k).Obj :=
    ((pullback.snd (altSlice.forget _) (toAnimated k)).app _ la).obj ⟨⟨0⟩⟩
  obtain ⟨w, hw, -⟩ := exists_isStronglyInitial_slices R Q
  obtain ⟨iR, hiR, eR⟩ := exists_isStronglyInitial_slice (algebraVertex R)
  obtain ⟨iQ, hiQ, eQ⟩ := exists_isStronglyInitial_slice (algebraVertex Q)
  obtain ⟨z, hz, -⟩ := SSet.leftFibrations.exists_isStronglyInitial_pullback
    (altSlice.leftFibrations_forget _) (altSlice.leftFibrations_forget _)
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (IsPullback.of_hasPullback _ (toAnimated k)) hs)
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (IsPullback.of_hasPullback _ (toAnimated k)) ha) hiR hiQ hls hla
    ((CoherentNerve.eq_vertexOf_obj _).trans eR.symm)
    ((CoherentNerve.eq_vertexOf_obj _).trans eQ.symm) hw
  exact (SSet.leftFibrations.exists_isStronglyInitial_pullback_baseChange_iff hs ha hT).1 ⟨z, hz⟩

namespace Prestack

variable [Algebra ℚ k] (hT : InfinityCat.IsEquivalence (toAnimated k)) {Y : Prestack k}
  (hdiag : HasAffineDiagonal Y.proj)
include hT hdiag

/-- A prestack with affine diagonal has affine slices of points. -/
theorem isAffineMorphism_forget_points (y : Y.points _⦋0⦌) :
    IsAffineMorphism (altSlice.forget (SSet.const y : Δ[0] ⟶ Y.points)) :=
  have := animatedAlgebras.quasicategory k
  isAffineMorphism_forget_of_hasAffineDiagonal Y.2 hdiag
    (exists_isStronglyInitial_slices_animatedAlgebras hT) y

/-- A prestack with affine diagonal has affine slices of dg points. -/
theorem isAffineMorphism_forget_dgPoints (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    IsAffineMorphism
      (altSlice.forget (SSet.const y : Δ[0] ⟶ (dgPoints Y : SSet.{u + 1}))) := by
  intro b
  have := animatedAlgebras.quasicategory k
  have : SSet.Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have := (Y.2 : SSet.leftFibrations Y.proj).innerFibration
  have : SSet.Quasicategory Y.points := SSet.quasicategory_of_innerFibration Y.proj
  have hY' : SSet.leftFibrations (dgPoints.algebra Y) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) (isPullback_dgPoints Y) Y.2
  have := hY'.innerFibration
  have : SSet.Quasicategory (dgPoints Y : SSet.{u + 1}) :=
    SSet.quasicategory_of_innerFibration (dgPoints.algebra Y)
  let t : (dgPoints Y : SSet.{u + 1}) ⟶ Y.points := (dgPoints Y).ι ≫ fst _ _
  have ht : InfinityCat.IsEquivalence t := isEquivalence_dgPoints_fst hT Y
  -- the base change of a slice of points is corepresented by the dg point
  have key : ∀ x : (dgPoints Y : SSet.{u + 1}) _⦋0⦌,
      ∃ l : (Limits.pullback (altSlice.forget (SSet.const (t.app _ x) : Δ[0] ⟶ Y.points)) t) _⦋0⦌,
        IsStronglyInitial l ∧ (Limits.pullback.snd _ t).app _ l = x := fun x => by
    obtain ⟨i, hi, ei⟩ := exists_isStronglyInitial_slice (t.app _ x)
    obtain ⟨-, -, G, -, hG⟩ := id ht
    have hl : (SSet.const i : Δ[0] ⟶ altSlice (SSet.const (t.app _ x) : Δ[0] ⟶ Y.points)) ≫
        altSlice.forget _ = SSet.const x ≫ t := by
      rw [SSet.const_comp, SSet.const_comp, ei]
    refine ⟨SSet.yonedaEquiv (Limits.pullback.lift _ _ hl), ?_, ?_⟩
    · refine ((SSet.leftFibrations.isCoCartesianFibration (altSlice.leftFibrations_forget
        (SSet.const (t.app _ x) : Δ[0] ⟶ Y.points))).exists_isEquivalence_lift_of_isPullback
          (IsPullback.of_hasPullback _ t) ht hG.symm).1.isStronglyInitial_of_app ?_
      rwa [← SSet.yonedaEquiv_comp, Limits.pullback.lift_fst, SSet.yonedaEquiv_const]
    · rw [← SSet.yonedaEquiv_comp, Limits.pullback.lift_snd, SSet.yonedaEquiv_const]
  obtain ⟨c, hc⟩ := (exists_isStronglyInitial_pointFibreProduct_iff _ _).1
    (isAffineMorphism_forget_points hT hdiag (t.app _ y) (t.app _ b))
  obtain ⟨z, hz⟩ := (SSet.leftFibrations.exists_isStronglyInitial_pullback_baseChange_iff
    (altSlice.leftFibrations_forget _) (altSlice.leftFibrations_forget _) ht).2 ⟨c, hc⟩
  obtain ⟨ly, hly, ey⟩ := key y
  obtain ⟨lb, hlb, eb⟩ := key b
  obtain ⟨iy, hiy, eiy⟩ := exists_isStronglyInitial_slice y
  obtain ⟨ib, hib, eib⟩ := exists_isStronglyInitial_slice b
  obtain ⟨w, hw, -⟩ := SSet.leftFibrations.exists_isStronglyInitial_pullback
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (IsPullback.of_hasPullback _ t) (altSlice.leftFibrations_forget _))
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (IsPullback.of_hasPullback _ t) (altSlice.leftFibrations_forget _))
    (altSlice.leftFibrations_forget _) (altSlice.leftFibrations_forget _) hly hlb hiy hib
    (eiy.trans ey.symm) (eib.trans eb.symm) hz
  exact (exists_isStronglyInitial_pointFibreProduct_iff _ _).2 ⟨w, hw⟩

end Prestack

end DerivedGeometry
