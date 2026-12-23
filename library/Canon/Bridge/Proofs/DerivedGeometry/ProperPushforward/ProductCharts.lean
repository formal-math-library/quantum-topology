import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.FibreProductCover
import Canon.Lemmas.DerivedGeometry.Cells.SemifreeFactorization
import Canon.Lemmas.DerivedGeometry.FlatDescent.CopowerHomology
import Canon.Lemmas.DerivedGeometry.IndCoherent.ClassicalSmooth
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.CoverPoints
import Canon.Lemmas.DerivedGeometry.ProperPushforward.DiagonalPoints
import Canon.Lemmas.DerivedGeometry.ProperPushforward.DiscreteSmoothPushout
import Canon.Lemmas.InfinityCat.CorepresentedFibreProduct

/-!
# Charts of the square of a classical smooth scheme

Let `X` lie over a point.  Two affine opens of `X` give an affine open of the self fibre product,
whose algebra is the coproduct of their algebras.  Over a field of characteristic zero the
coproduct of algebras with homology in degree zero only and smooth `H₀` has the same two
properties, so finitely many such charts of `X` give ones covering its square.

See more: Gaitsgory–Rozenblyum I.2, 3.

## Main results

* `DerivedGeometry.Prestack.exists_affineChart_pairs`: the chart of two charts.
* `DerivedGeometry.Prestack.exists_discrete_smooth_charts_fibreProduct`: the cover.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat CoherentNerve

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- Homology in degree zero only and smooth `H₀` pass back along maps bijective on homology. -/
theorem CommDGAlgCat.discrete_smooth_of_isHomologyBijective {A B : CommDGAlgCat.{u} k} {q : A ⟶ B}
    (hq : IsHomologyBijective q) (hB : ∀ n : ℤ, n ≠ 0 → (DGModule.self B.obj).HomologyVanishes n)
    [Algebra.Smooth k B.zeroHomology] :
    (∀ n : ℤ, n ≠ 0 → (DGModule.self A.obj).HomologyVanishes n) ∧
      Algebra.Smooth k A.zeroHomology := by
  refine ⟨fun n hn x hx => ?_, ?_⟩
  · have h := CommDGAlgCat.bijective_homologyModuleMap_of_isHomologyBijective hq n
    refine (CommDGAlgCat.toHomologyModule_eq_zero_iff
      (⟨x, hx⟩ : CommDGAlgCat.homogeneousCycles A n)).1 (h.1 ?_)
    rw [CommDGAlgCat.homologyModuleMap_toHomologyModule, map_zero,
      CommDGAlgCat.toHomologyModule_eq_zero_iff]
    exact hB n hn ⟨q.hom.map_mem hx.1,
      (q.hom.map_d x).symm.trans ((congrArg q.hom.toAlgHom hx.2).trans (map_zero _))⟩
  · have hb : Function.Bijective (CommDGAlgCat.zeroHomologyMap q) := by
      have h := CommDGAlgCat.bijective_homologyZeroMap_of_isHomologyBijective hq
      refine ⟨fun a b e => (CommDGAlgCat.zeroClassEquiv A).injective (h.1 ?_), fun y => ?_⟩
      · rw [← CommDGAlgCat.zeroClassEquiv_zeroHomologyMap, ← CommDGAlgCat.zeroClassEquiv_zeroHomologyMap, e]
      · obtain ⟨x, hx⟩ := h.2 (CommDGAlgCat.zeroClassEquiv B y)
        obtain ⟨a, rfl⟩ := (CommDGAlgCat.zeroClassEquiv A).surjective x
        exact ⟨a, (CommDGAlgCat.zeroClassEquiv B).injective
          ((CommDGAlgCat.zeroClassEquiv_zeroHomologyMap q a).trans hx)⟩
    exact Algebra.Smooth.of_equiv (AlgEquiv.ofBijective _ hb).symm

/-- A cobase change of cell extensions of the ground ring is a coproduct. -/
theorem bijective_sComp_semifreePushout (E F : CellExtension (groundSemifree k).1)
    (Z : (semifreeAlgebras k).Obj) (d : SimplexCategoryᵒᵖ) :
    let : Algebra ℚ k := DivisionRing.toRatAlgebra
    Function.Bijective fun x :
        (SimplicialCategory.sHom (CellExtension.semifreePushout E F) Z).obj d =>
      (sComp (constSimplex (homOfMap (X := E.semifreeTotal)
          (Y := CellExtension.semifreePushout E F) (F.push E.incl).incl) d) x,
        sComp (constSimplex (homOfMap (X := F.semifreeTotal)
          (Y := CellExtension.semifreePushout E F) (F.pushHom E.incl)) d) x) := by
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  have := uniqueMapsOfScalars (R := groundAlgebra k) (hR' := (groundSemifree k).2) Z
    Function.bijective_id d
  refine ⟨fun x x' h => ?_, fun s => ?_⟩
  · exact (CellExtension.existsUnique_sHom_semifreePushout E F Z d _ _ (Subsingleton.elim _ _)).unique
      ⟨rfl, rfl⟩ ⟨congrArg Prod.fst h.symm, congrArg Prod.snd h.symm⟩
  · obtain ⟨x, ⟨h₁, h₂⟩, -⟩ := CellExtension.existsUnique_sHom_semifreePushout E F Z d s.1 s.2
      (Subsingleton.elim _ _)
    exact ⟨x, Prod.ext h₁ h₂⟩

namespace Prestack

variable {X Y : Prestack k}

set_option maxHeartbeats 1000000 in
/-- **The chart of the self fibre product at two charts.** -/
theorem exists_affineChart_pairs (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hY : InfinityCat.IsEquivalence Y.proj) (f : X ⟶ Y) (y₁ y₂ : AffineChart X)
    (h₁ : (∀ n : ℤ, n ≠ 0 → (DGModule.self y₁.algebra.1.obj).HomologyVanishes n) ∧
      Algebra.Smooth k y₁.algebra.1.zeroHomology)
    (h₂ : (∀ n : ℤ, n ≠ 0 → (DGModule.self y₂.algebra.1.obj).HomologyVanishes n) ∧
      Algebra.Smooth k y₂.algebra.1.zeroHomology) :
    ∃ c : AffineChart (fibreProduct f f),
      ((∀ n : ℤ, n ≠ 0 → (DGModule.self c.algebra.1.obj).HomologyVanishes n) ∧
        Algebra.Smooth k c.algebra.1.zeroHomology) ∧
      ∀ z, Nonempty (Edge y₁.1.1.1 ((fibreProduct.fst f f).hom.left.app _ z)) →
        Nonempty (Edge y₂.1.1.1 ((fibreProduct.snd f f).hom.left.app _ z)) →
          Nonempty (Edge c.1.1.1 z) := by
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  have := animatedAlgebras.quasicategory k
  have : Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  -- an affine open with a strongly initial dg point over a cell extension of the ground field
  have key : ∀ y : AffineChart X,
      (∀ n : ℤ, n ≠ 0 → (DGModule.self y.algebra.1.obj).HomologyVanishes n) ∧
        Algebra.Smooth k y.algebra.1.zeroHomology →
      ∃ (P : Set (X.points _⦋0⦌)) (hP : IsZariskiOpen (animatedAlgebras.piZero k) X.proj P)
        (hup : ∀ a b, SSet.Edge a b → a ∈ P → b ∈ P) (E : CellExtension (groundSemifree k).1)
        (o : (dgPoints (subprestack X hup) : SSet.{u + 1}) _⦋0⦌),
        y.1.1.1 ∈ P ∧ IsStronglyInitial o ∧
        (dgPointsMap (subprestackMap X hup) ≫ dgPoints.algebra X).app _ o =
          algebraVertex E.semifreeTotal ∧
        (∀ n : ℤ, n ≠ 0 → (DGModule.self E.total.obj).HomologyVanishes n) ∧
          Algebra.Smooth k E.total.zeroHomology := by
    rintro ⟨y, hy⟩ ⟨hd, hs⟩
    obtain ⟨P, hP, hmem, hinit⟩ := id hy
    have hup : ∀ a b, SSet.Edge a b → a ∈ P → b ∈ P :=
      fun _ _ e h => hP.mem_of_edge e h
    let U := subprestack X hup
    let j := subprestackMap X hup
    have hl : (SSet.const ⟨y.1.1, hmem⟩ : Δ[0] ⟶ U.points) ≫ Hom.points j =
        SSet.const y ≫ (dgPoints X).ι ≫ fst _ _ := by
      exact (SSet.const_comp _ _).trans (SSet.const_comp _ _).symm
    let o := SSet.yonedaEquiv ((isPullback_dgPointsMap j).lift _ _ hl)
    have hoy : (dgPointsMap j).app _ o = y := by
      rw [← SSet.yonedaEquiv_comp, IsPullback.lift_snd, SSet.yonedaEquiv_const]
    have ho : IsStronglyInitial o := by
      refine (isEquivalence_dgPoints_fst hT U).isStronglyInitial_of_app ?_
      rw [← SSet.yonedaEquiv_comp, IsPullback.lift_fst]
      exact (congrArg IsStronglyInitial (SSet.yonedaEquiv_const _)).mpr hinit
    let R : {R : CommDGAlgCat.{u} k // IsSemifree R} := algebraOf ((dgPoints.algebra X).app _ y)
    have hR : (dgPointsMap j ≫ dgPoints.algebra X).app _ o = algebraVertex R :=
      (congrArg ((dgPoints.algebra X).app _) hoy).trans (CoherentNerve.eq_vertexOf_obj _)
    obtain ⟨E, q, -, -, hq, hinv⟩ := CellExtension.exists_semifree_factorization
      (B := groundSemifree k) (C := R) (groundMap _ _ Function.bijective_id)
    have := hs
    obtain ⟨I⟩ := hinv.nonempty_invStruct
    have hqU : leftFibrations (dgPointsMap j ≫ dgPoints.algebra X) :=
      MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _
        (leftFibrations_dgPointsMap_subprestackMap X hup) (leftFibrations_dgPointsAlgebra X)
    obtain ⟨o', -, ho', ho'v, -⟩ := SSet.leftFibrations.exists_isStronglyInitial_of_invertible hqU
      ho hR (v := algebraVertex E.semifreeTotal) I.inv ⟨I.invStructInv⟩
    exact ⟨P, hP, hup, E, o', (vertex_mem_fullSubcomplex_iff _).1 hmem, ho', ho'v,
      CommDGAlgCat.discrete_smooth_of_isHomologyBijective hq hd⟩
  obtain ⟨P₁, hP₁, hup₁, E, o₁, hy₁, ho₁, hE, hEd, hEs⟩ := key y₁ h₁
  obtain ⟨P₂, hP₂, hup₂, F, o₂, hy₂, ho₂, hF, hFd, hFs⟩ := key y₂ h₂
  let U₁ := subprestack X hup₁
  let U₂ := subprestack X hup₂
  let j₁ := dgPointsMap (subprestackMap X hup₁)
  let j₂ := dgPointsMap (subprestackMap X hup₂)
  have hj₁ : leftFibrations j₁ := leftFibrations_dgPointsMap_subprestackMap X _
  have hj₂ : leftFibrations j₂ := leftFibrations_dgPointsMap_subprestackMap X _
  have : Mono j₁ := mono_dgPointsMap_subprestackMap X _
  have : Mono j₂ := mono_dgPointsMap_subprestackMap X _
  let q₁ := j₁ ≫ dgPoints.algebra X
  let q₂ := j₂ ≫ dgPoints.algebra X
  have hq₁ : leftFibrations q₁ :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hj₁ (leftFibrations_dgPointsAlgebra X)
  have hq₂ : leftFibrations q₂ :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hj₂ (leftFibrations_dgPointsAlgebra X)
  -- the coproduct, moved to pairs of points of the opens
  obtain ⟨w, hw, hw₁, -⟩ := CoherentNerve.exists_isStronglyInitial_binaryCoproduct_edges
    (homOfMap (X := E.semifreeTotal) (Y := CellExtension.semifreePushout E F) (F.push E.incl).incl)
    (homOfMap (X := F.semifreeTotal) (Y := CellExtension.semifreePushout E F) (F.pushHom E.incl))
    (bijective_sComp_semifreePushout E F)
  let σ₁ := altSlice.forget (SSet.const (algebraVertex E.semifreeTotal) : Δ[0] ⟶ DGAlgebra k)
  let σ₂ := altSlice.forget (SSet.const (algebraVertex F.semifreeTotal) : Δ[0] ⟶ DGAlgebra k)
  have hσ₁ : leftFibrations σ₁ := altSlice.leftFibrations_forget _
  have hσ₂ : leftFibrations σ₂ := altSlice.leftFibrations_forget _
  have hid₁ := HomInitial.isStronglyInitial_identity (algebraVertex E.semifreeTotal)
  have hid₂ := HomInitial.isStronglyInitial_identity (algebraVertex F.semifreeTotal)
  obtain ⟨g₁, hg₁, hg₁o⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial hq₁ σ₁ hid₁ o₁
    (hE.trans (SSet.yonedaEquiv_const _).symm)
  obtain ⟨g₂, hg₂, hg₂o⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial hq₂ σ₂ hid₂ o₂
    (hF.trans (SSet.yonedaEquiv_const _).symm)
  have hge₁ := SSet.leftFibrations.isEquivalence_of_isStronglyInitial hσ₁ hq₁ g₁ hg₁ hid₁
    (hg₁o ▸ ho₁)
  have hge₂ := SSet.leftFibrations.isEquivalence_of_isStronglyInitial hσ₂ hq₂ g₂ hg₂ hid₂
    (hg₂o ▸ ho₂)
  let G := Limits.pullback.map σ₁ σ₂ q₁ q₂ g₁ g₂ (𝟙 _) (by simp [hg₁]) (by simp [hg₂])
  have hG : InfinityCat.IsEquivalence G := isEquivalence_pullback_map hq₁ hσ₂ hg₁ hge₁ hg₂ hge₂
  -- the open of the fibre product
  let PT := (fibreProduct.fst f f).hom.left.app _ ⁻¹' P₁ ∩
    (fibreProduct.snd f f).hom.left.app _ ⁻¹' P₂
  have hPT : IsZariskiOpen (animatedAlgebras.piZero k) (fibreProduct f f).proj PT :=
    (isZariskiOpen_preimage_map _ hP₁).inter (isZariskiOpen_preimage_map _ hP₂)
  have hupT : ∀ a b, SSet.Edge a b → a ∈ PT → b ∈ PT :=
    fun _ _ e h => hPT.mem_of_edge e h
  let Z := subprestack (fibreProduct f f) hupT
  let μ₁ : Z ⟶ U₁ := ObjectProperty.homMk (Over.homMk
    (InfinityCat.fullMap (P := PT) (Q := P₁) (fibreProduct.fst f f).hom.left fun _ h => h.1)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ X.proj) (fullMap_ι (P := PT) (Q := P₁)
      (fibreProduct.fst f f).hom.left fun _ h => h.1)).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Over.w (fibreProduct.fst f f).hom))))))
  let μ₂ : Z ⟶ U₂ := ObjectProperty.homMk (Over.homMk
    (InfinityCat.fullMap (P := PT) (Q := P₂) (fibreProduct.snd f f).hom.left fun _ h => h.2)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ X.proj) (fullMap_ι (P := PT) (Q := P₂)
      (fibreProduct.snd f f).hom.left fun _ h => h.2)).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Over.w (fibreProduct.snd f f).hom))))))
  let jT := dgPointsMap (subprestackMap (fibreProduct f f) hupT)
  have hμ₁ : dgPointsMap μ₁ ≫ j₁ = jT ≫ dgPointsMap (fibreProduct.fst f f) :=
    (dgPointsMap_comp _ _).symm.trans ((congrArg dgPointsMap (ObjectProperty.hom_ext _
      (Over.OverMorphism.ext rfl))).trans (dgPointsMap_comp _ _))
  have hμ₂ : dgPointsMap μ₂ ≫ j₂ = jT ≫ dgPointsMap (fibreProduct.snd f f) :=
    (dgPointsMap_comp _ _).symm.trans ((congrArg dgPointsMap (ObjectProperty.hom_ext _
      (Over.OverMorphism.ext rfl))).trans (dgPointsMap_comp _ _))
  let Φ : (dgPoints Z : SSet.{u + 1}) ⟶ Limits.pullback q₁ q₂ :=
    Limits.pullback.lift (dgPointsMap μ₁) (dgPointsMap μ₂) (by
      simp only [q₁, q₂, reassoc_of% hμ₁, reassoc_of% hμ₂, dgPointsMap_algebra])
  let jj := Limits.pullback.map q₁ q₂ (dgPoints.algebra X) (dgPoints.algebra X) j₁ j₂ (𝟙 _)
    (by simp [q₁]) (by simp [q₂])
  have hjj₁ : jj ≫ Limits.pullback.fst _ _ = Limits.pullback.fst q₁ q₂ ≫ j₁ :=
    Limits.pullback.lift_fst _ _ _
  have hjj₂ : jj ≫ Limits.pullback.snd _ _ = Limits.pullback.snd q₁ q₂ ≫ j₂ :=
    Limits.pullback.lift_snd _ _ _
  have : Mono jj := ⟨fun a b h => by
    refine Limits.pullback.hom_ext ((cancel_mono j₁).1 ?_) ((cancel_mono j₂).1 ?_)
    · simpa [hjj₁] using congrArg (· ≫ Limits.pullback.fst _ _) h
    · simpa [hjj₂] using congrArg (· ≫ Limits.pullback.snd _ _) h⟩
  have : Mono jT := mono_dgPointsMap_subprestackMap _ hupT
  have hΦj : Φ ≫ jj = jT ≫ dgPairs f := by
    refine Limits.pullback.hom_ext ?_ ?_
    · rw [Category.assoc, hjj₁, Limits.pullback.lift_fst_assoc, hμ₁, Category.assoc, dgPairs,
        Limits.pullback.lift_fst]
    · rw [Category.assoc, hjj₂, Limits.pullback.lift_snd_assoc, hμ₂, Category.assoc, dgPairs,
        Limits.pullback.lift_snd]
  have hsq : IsPullback Φ jT jj (dgPairs f) := by
    refine IsPullback.mk' hΦj (fun C a b _ h => (cancel_mono jT).1 h) fun C a b w => ?_
    have w₁ := congrArg (· ≫ Limits.pullback.fst _ _) w
    have w₂ := congrArg (· ≫ Limits.pullback.snd _ _) w
    simp only [Category.assoc, hjj₁, hjj₂, dgPairs, Limits.pullback.lift_fst,
      Limits.pullback.lift_snd] at w₁ w₂
    let tT := (dgPoints (fibreProduct f f)).ι ≫ fst _ _
    have hb : ∀ c : C _⦋0⦌, (b ≫ tT).app _ c ∈ PT := fun c => by
      refine ⟨?_, ?_⟩
      · have e := congrArg (fun φ : C ⟶ (dgPoints X : SSet.{u + 1}) => (φ.app _ c).1.1) w₁
        refine Eq.mp (congrArg (· ∈ P₁) (e.trans ?_)) ?_
        · rfl
        · exact (vertex_mem_fullSubcomplex_iff _).1
            (((dgPoints U₁).ι ≫ fst _ _).app _ ((a ≫ Limits.pullback.fst q₁ q₂).app _ c)).2
      · have e := congrArg (fun φ : C ⟶ (dgPoints X : SSet.{u + 1}) => (φ.app _ c).1.1) w₂
        refine Eq.mp (congrArg (· ∈ P₂) (e.trans ?_)) ?_
        · rfl
        · exact (vertex_mem_fullSubcomplex_iff _).1
            (((dgPoints U₂).ι ≫ fst _ _).app _ ((a ≫ Limits.pullback.snd q₁ q₂).app _ c)).2
    refine ⟨(isPullback_dgPointsMap (subprestackMap (fibreProduct f f) hupT)).lift
      (Subcomplex.lift (b ≫ tT) (range_le_fullSubcomplex _ hb)) b (Subcomplex.lift_ι _ _),
      (cancel_mono jj).1 ?_, IsPullback.lift_snd _ _ _ _⟩
    rw [w, Category.assoc, hΦj, ← Category.assoc]
    exact congrArg (· ≫ dgPairs f) (IsPullback.lift_snd _ _ _ _)
  have hΦ : SSet.trivialFibrations Φ :=
    trivialFibrations_of_isPullback hsq.flip (trivialFibrations_dgPairs hY f)
  obtain ⟨z₀, hz₀⟩ := exists_app_eq_of_trivialFibrations hΦ (G.app _ w)
  have hz₀i : IsStronglyInitial z₀ :=
    (isStronglyInitial_app_iff_of_trivialFibration hΦ z₀).1 (hz₀ ▸ hG.isStronglyInitial_app hw)
  have halg : (dgPoints.algebra (fibreProduct f f)).app _ (jT.app _ z₀) =
      algebraVertex (CellExtension.semifreePushout E F) := by
    have e : jT ≫ dgPoints.algebra (fibreProduct f f) = Φ ≫ Limits.pullback.fst q₁ q₂ ≫ q₁ := by
      simp only [Φ, q₁, Limits.pullback.lift_fst_assoc, reassoc_of% hμ₁, dgPointsMap_algebra]
    refine (congrArg (fun φ : (dgPoints Z : SSet.{u + 1}) ⟶ DGAlgebra k => φ.app _ z₀) e).trans ?_
    refine (congrArg ((Limits.pullback.fst q₁ q₂ ≫ q₁).app _) hz₀).trans ?_
    refine (congrArg (fun φ : Limits.pullback σ₁ σ₂ ⟶ DGAlgebra k => φ.app _ w)
      (show G ≫ Limits.pullback.fst q₁ q₂ ≫ q₁ = Limits.pullback.fst σ₁ σ₂ ≫ σ₁ by
        rw [Limits.pullback.lift_fst_assoc]
        exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hg₁))).trans ?_
    exact (congrArg (σ₁.app _) hw₁).trans (forget_app_edgeVertex _)
  have hmemT : ((((dgPoints Z).ι ≫ fst _ _).app _ z₀)).1 ∈ PT :=
    (vertex_mem_fullSubcomplex_iff _).1 (((dgPoints Z).ι ≫ fst _ _).app _ z₀).2
  have hinit := (isEquivalence_dgPoints_fst hT Z).isStronglyInitial_app hz₀i
  refine ⟨⟨jT.app _ z₀, PT, hPT, (vertex_mem_fullSubcomplex_iff _).2 hmemT, hinit⟩, ?_,
    fun z e₁ e₂ => ?_⟩
  · rw [AffineChart.algebra, halg]
    have := hEs
    have := hFs
    exact CellExtension.homologyVanishes_and_smooth_push E F hEd hFd
  · obtain ⟨e₁⟩ := e₁
    obtain ⟨e₂⟩ := e₂
    obtain ⟨e⟩ := hinit.nonempty_edge ⟨z, (vertex_mem_fullSubcomplex_iff _).2
      ⟨hup₁ _ _ e₁ hy₁, hup₂ _ _ e₂ hy₂⟩⟩
    exact ⟨e.map (InfinityCat.fullSubcomplex (fibreProduct f f).points PT).ι⟩

/-- **Charts of the square of a classical smooth scheme over a point.** -/
theorem exists_discrete_smooth_charts_fibreProduct (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hY : InfinityCat.IsEquivalence Y.proj) (f : X ⟶ Y) (hX : IsSchemeAlmostFiniteType X)
    (h : IsClassical X ∧ ∃ (X₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
      (e : (classicalPoints X.obj).left ⟶ schemePointsNerve X₀),
        IsUnderlyingScheme X.obj X₀ e ∧ AlgebraicGeometry.Smooth X₀.hom) :
    ∃ (ι : Type) (_ : Finite ι) (c : ι → AffineChart (fibreProduct f f)),
      (∀ i, (∀ n : ℤ, n ≠ 0 → (DGModule.self (c i).algebra.1.obj).HomologyVanishes n) ∧
        Algebra.Smooth k (c i).algebra.1.zeroHomology) ∧
      ∀ x, IsField (pointRing (animatedAlgebras.piZero k) (fibreProduct f f).proj x) →
        ∃ i, Nonempty (Edge (c i).1.1.1 x) := by
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  obtain ⟨n, y, hy, hcov⟩ := exists_dgPoints_cover hT hX.1.2
  have hch := (isClassical_and_exists_smooth_iff hT hX).1 h
  choose c hc hedge using fun i : Fin n × Fin n => exists_affineChart_pairs hT hY f
    ⟨y i.1, hy i.1⟩ ⟨y i.2, hy i.2⟩ (hch _) (hch _)
  refine ⟨Fin n × Fin n, inferInstance, c, hc, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := hcov _ (isField_pointRing_map (fibreProduct.fst f f) x hx)
  obtain ⟨j, hj⟩ := hcov _ (isField_pointRing_map (fibreProduct.snd f f) x hx)
  exact ⟨⟨i, j⟩, hedge ⟨i, j⟩ x hi hj⟩

end Prestack

end DerivedGeometry
