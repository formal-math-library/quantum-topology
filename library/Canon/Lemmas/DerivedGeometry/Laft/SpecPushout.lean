import Canon.Lemmas.DerivedGeometry.BaseChange.DiscreteFibreProduct
import Canon.Lemmas.DerivedGeometry.BaseChange.InitialPaths
import Canon.Lemmas.DerivedGeometry.FlatDescent.CopowerBaseChange
import Canon.Lemmas.DerivedGeometry.Laft.FibreProduct
import Canon.Lemmas.DerivedGeometry.Postnikov.Comparison
import Canon.Lemmas.FurtherNotions.DerivedAlgebras.LaftInvariance
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence
import Mathlib.RingTheory.RingHom.Bijective

/-!
# Spectra of pushouts of semifree algebras

Let `E` and `F` be cell extensions of a semifree algebra `R`.  The spectrum of their pushout is the
fibre product of the spectra of `E` and `F` over that of `R`.  So it is locally almost of finite
type when these three are.

## Main results

* `DerivedGeometry.Prestack.exists_isStronglyInitial_semifreePushout`: the fibre product.
* `DerivedGeometry.Prestack.isLocallyAlmostOfFiniteType_spec_semifreePushout`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits CoherentNerve InfinityCat CommDGAlgCat
open DerivedGeometry.CellExtension

noncomputable section

/-- **Cobase change along a map bijective on homology**: the map of extended algebras is bijective
on homology. -/
theorem DerivedGeometry.CellExtension.isHomologyBijective_pushHom {k : Type u} [CommRing k]
    [Algebra ℚ k] {B B' : CommDGAlgCat.{u} k} (E : CellExtension B)
    (hB : ∀ m : ℤ, m < 0 → ∀ a ∈ B.obj.deg m, a = 0) {φ : B ⟶ B'} (hφ : IsHomologyBijective φ) :
    IsHomologyBijective (E.pushHom φ) := by
  have h := isFlatMap_of_isHomologyBijective hφ
  refine isHomologyBijective_of_isFlatMap_comp (f := 𝟙 _)
    (isFlatMap_of_isHomologyBijective (isHomologyBijective_id _))
    ((Category.id_comp (E.pushHom φ)).symm ▸ E.isFlatMap_pushHom hB h) ?_
  exact E.homologyZeroMap_pushHom_of_stableUnderBaseChange hB
    RingHom.Bijective.isStableUnderBaseChange RingHom.Bijective.respectsIso h
    (bijective_homologyZeroMap_of_isHomologyBijective hφ)

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- A prestack corepresented over the end of an invertible edge from `A` has the finiteness of
`Spec A`. -/
theorem isLocallyAlmostOfFiniteType_spec_of_isStronglyInitial {Y : Prestack k}
    (hY : Y.IsLocallyAlmostOfFiniteType) {y : Y.points _⦋0⦌} (hy : IsStronglyInitial y)
    {A : (animatedAlgebras k) _⦋0⦌} (hyA : Y.proj.app _ y = A) :
    (Spec A).IsLocallyAlmostOfFiniteType := by
  have := animatedAlgebras.quasicategory k
  have hA : IsStronglyInitial (Spec.identityPoint A) := HomInitial.isStronglyInitial_identity A
  obtain ⟨f, hf, hfy⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial Y.property
    (Spec A).proj hA y (hyA.trans (Spec.proj_identityPoint A).symm)
  exact FurtherNotions.DerivedAlgebras.isLocallyAlmostOfFiniteType_of_isEquivalence
    (ObjectProperty.homMk (Over.homMk f hf))
    (SSet.leftFibrations.isEquivalence_of_isStronglyInitial (Spec A).property Y.property f hf hA
      (hfy.symm ▸ hy)) hY

/-- Local finiteness of the spectrum passes along invertible edges. -/
theorem isLocallyAlmostOfFiniteType_spec_of_invStruct {A B : (animatedAlgebras k) _⦋0⦌}
    {e : SSet.Edge A B} (I : e.InvStruct) (hA : (Spec A).IsLocallyAlmostOfFiniteType) :
    (Spec B).IsLocallyAlmostOfFiniteType := by
  have := animatedAlgebras.quasicategory k
  have h : IsStronglyInitial (Spec.identityPoint A) := HomInitial.isStronglyInitial_identity A
  obtain ⟨b, -, hb, hbB, -⟩ := SSet.leftFibrations.exists_isStronglyInitial_of_invertible
    (Spec A).property h (Spec.proj_identityPoint A) e ⟨I⟩
  exact isLocallyAlmostOfFiniteType_spec_of_isStronglyInitial hA hb hbB

variable [Algebra ℚ k]

/-- **The spectrum of a pushout of cell extensions is a fibre product of spectra.** -/
theorem exists_isStronglyInitial_semifreePushout {R : (semifreeAlgebras k).Obj}
    (E F : CellExtension R.1) {V A B : Prestack k} {x : V.points _⦋0⦌} (hx : IsStronglyInitial x)
    (hxR : V.proj.app _ x = (toAnimated k).app _ (vertexOf R)) {a : A.points _⦋0⦌}
    (ha : IsStronglyInitial a)
    (haE : A.proj.app _ a = (toAnimated k).app _ (vertexOf (semifreeTotal E)))
    {b : B.points _⦋0⦌} (hb : IsStronglyInitial b)
    (hbF : B.proj.app _ b = (toAnimated k).app _ (vertexOf (semifreeTotal F))) :
    ∃ (f : A ⟶ V) (g : B ⟶ V) (z : (fibreProduct (pathReplacement.proj g) f).points _⦋0⦌),
      IsStronglyInitial z ∧ (fibreProduct (pathReplacement.proj g) f).proj.app _ z =
        (toAnimated k).app _ (vertexOf (semifreePushout E F)) := by
  have := animatedAlgebras.quasicategory k
  have hDG : Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k) := hDG
  -- the maps of spectra, with edges from the initial point
  have key : ∀ (W : Prestack k) {w : W.points _⦋0⦌} (_ : IsStronglyInitial w)
      (G : CellExtension R.1)
      (_ : W.proj.app _ w = (toAnimated k).app _ (vertexOf (semifreeTotal G))),
      ∃ (f : W ⟶ V) (α : SSet.Edge x ((Hom.points (pathReplacement.proj f)).app _
        ((Hom.points (pathReplacement.incl f)).app _ w))), V.proj.app _ α.edge =
          (resolvedEdge (R := R) (R' := semifreeTotal G) G.incl).edge := by
    intro W w hw G hwG
    let ι := resolvedEdge (R := R) (R' := semifreeTotal G) G.incl
    obtain ⟨γ, hγx, hγ⟩ := SSet.leftFibrations.exists_lift_edge V.property x ι.edge
      (ι.src_eq.trans hxR.symm)
    obtain ⟨f, hf, hfw⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial V.property W.proj hw
      (V.points.δ 0 γ) ((δ_naturality_apply V.proj 0 γ).trans
        ((congrArg _ hγ).trans (ι.tgt_eq.trans hwG.symm)))
    let f' : W ⟶ V := ObjectProperty.homMk (Over.homMk f hf)
    refine ⟨f', (SSet.Edge.mk γ hγx rfl).ofEq rfl (hfw.symm.trans ?_), hγ⟩
    exact (congrArg (fun φ : W ⟶ V => (Hom.points φ).app (op ⦋0⦌) w)
      (pathReplacement.incl_proj f')).symm
  obtain ⟨f, α, hα⟩ := key A ha E haE
  obtain ⟨g, β, hβ⟩ := key B hb F hbF
  obtain ⟨w, hw, hwa, -⟩ := exists_isStronglyInitial_pullback_restrictSlice E F
  obtain ⟨z, -, hz, hzT, -⟩ := SSet.leftFibrations.exists_isStronglyInitial_pullback_of_arrows
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) V.property hx hxR
    (pathReplacement.leftFibrations_points f) (pathReplacement.leftFibrations_points g)
    (leftFibrations_restrictSlice_incl E) (leftFibrations_restrictSlice_incl F)
    (pathReplacement.isStronglyInitial_incl f ha) (pathReplacement.isStronglyInitial_incl g hb)
    (HomInitial.isStronglyInitial_identity _) (HomInitial.isStronglyInitial_identity _)
    (morphismEdge (homOfMap (X := R) (Y := semifreeTotal E) E.incl))
    (morphismEdge (homOfMap (X := R) (Y := semifreeTotal F) F.incl))
    (restrictSlice_identity _) (restrictSlice_identity _) α hα β hβ hw
  have sq := isPullback_points_toPathReplacement (pathReplacement.proj g) f
  refine ⟨f, g, sq.isoPullback.inv.app _ z, (isStronglyInitial_app_iff_of_isIso _ z).2 hz, ?_⟩
  refine Eq.trans ?_ (hzT.trans (congrArg ((toAnimated k).app _) ?_))
  · have h : sq.isoPullback.inv ≫ (fibreProduct (pathReplacement.proj g) f).proj =
        pullback.fst _ _ ≫ Hom.points (pathReplacement.proj f) ≫ V.proj := by
      rw [Hom.points_proj, ← sq.isoPullback_inv_fst, Category.assoc, Hom.points_proj]
    exact congrArg (fun φ => φ.app (op ⦋0⦌) z) h
  · refine (congrArg ((restrictSlice _ ≫ altSlice.forget _).app (op ⦋0⦌)) hwa).trans ?_
    rw [restrictSlice_forget]
    exact yonedaEquiv_const _

/-- Spectra of semifree algebras related by a map bijective on homology are locally almost of
finite type together. -/
theorem isLocallyAlmostOfFiniteType_spec_iff {R S : (semifreeAlgebras k).Obj} {φ : R.1 ⟶ S.1}
    (hφ : IsHomologyBijective φ) :
    (Spec ((toAnimated k).app _ (vertexOf R))).IsLocallyAlmostOfFiniteType ↔
      (Spec ((toAnimated k).app _ (vertexOf S))).IsLocallyAlmostOfFiniteType := by
  have := animatedAlgebras.quasicategory k
  have hκ : InfinityCat.IsInvertibleEdge (resolvedEdge φ) :=
    isInvertibleEdge_of_edge_eq rfl (hφ.isInvertibleEdge.map (toAnimated k))
  obtain ⟨I⟩ := hκ.nonempty_invStruct
  exact ⟨isLocallyAlmostOfFiniteType_spec_of_invStruct I,
    isLocallyAlmostOfFiniteType_spec_of_invStruct ⟨_, I.invHomId, I.homInvId⟩⟩

/-- **Spectra of pushouts of cell extensions** are locally almost of finite type when those of the
three algebras are. -/
theorem isLocallyAlmostOfFiniteType_spec_semifreePushout {R : (semifreeAlgebras k).Obj}
    (E F : CellExtension R.1)
    (hR : (Spec ((toAnimated k).app _ (vertexOf R))).IsLocallyAlmostOfFiniteType)
    (hE : (Spec ((toAnimated k).app _
      (vertexOf (semifreeTotal E)))).IsLocallyAlmostOfFiniteType)
    (hF : (Spec ((toAnimated k).app _
      (vertexOf (semifreeTotal F)))).IsLocallyAlmostOfFiniteType) :
    (Spec ((toAnimated k).app _
      (vertexOf (semifreePushout E F)))).IsLocallyAlmostOfFiniteType := by
  have h : ∀ A : (animatedAlgebras k) _⦋0⦌, IsStronglyInitial (Spec.identityPoint A) := fun A =>
    HomInitial.isStronglyInitial_identity A
  obtain ⟨f, g, z, hz, hzP⟩ := exists_isStronglyInitial_semifreePushout E F (h _)
    (Spec.proj_identityPoint _) (h _) (Spec.proj_identityPoint _) (h _) (Spec.proj_identityPoint _)
  exact isLocallyAlmostOfFiniteType_spec_of_isStronglyInitial
    (isLocallyAlmostOfFiniteType_fibreProduct _ _
      (isLocallyAlmostOfFiniteType_fibreProduct _ _ hR hF hR) hE hR) hz hzP

/-- **Spectra of pushouts along a cell extension** are locally almost of finite type when those of
the three algebras are. -/
theorem isLocallyAlmostOfFiniteType_spec_of_isPushout {R S D : (semifreeAlgebras k).Obj}
    (F : CellExtension R.1) {g : R.1 ⟶ S.1} {i : F.total ⟶ D.1} {j : S.1 ⟶ D.1}
    (sq : IsPushout F.incl g i j)
    (hR : (Spec ((toAnimated k).app _ (vertexOf R))).IsLocallyAlmostOfFiniteType)
    (hS : (Spec ((toAnimated k).app _ (vertexOf S))).IsLocallyAlmostOfFiniteType)
    (hF : (Spec ((toAnimated k).app _
      (vertexOf (semifreeTotal F)))).IsLocallyAlmostOfFiniteType) :
    (Spec ((toAnimated k).app _ (vertexOf D))).IsLocallyAlmostOfFiniteType := by
  obtain ⟨E, q, rfl, -, hq, -⟩ := exists_semifree_factorization (B := R) (C := S) g
  let F' := F.push E.incl
  let e := ((F.isPushout_pushHom E.incl).paste_vert (F'.isPushout_pushHom q)).isoIsPushout _ _ sq
  refine (isLocallyAlmostOfFiniteType_spec_iff (R := semifreePushout E F) (S := D)
    (φ := F'.pushHom q ≫ e.hom) ((F'.isHomologyBijective_pushHom
      (eq_zero_of_isSemifree_of_neg (semifreeTotal E).2) hq).trans
        (isHomologyBijective_of_inverse e.hom_inv_id e.inv_hom_id))).1
    (isLocallyAlmostOfFiniteType_spec_semifreePushout E F hR
      ((isLocallyAlmostOfFiniteType_spec_iff (R := semifreeTotal E) (S := S) hq).2 hS) hF)

end DerivedGeometry.Prestack

end
