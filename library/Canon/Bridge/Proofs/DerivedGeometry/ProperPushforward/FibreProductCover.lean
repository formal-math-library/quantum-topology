import Canon.Bridge.Proofs.DerivedGeometry.FibreProductArtin
import Canon.DerivedGeometry.QuasiCompactScheme
import Canon.Lemmas.DerivedGeometry.AffineMorphism.PathFibreProductOpens
import Canon.Lemmas.DerivedGeometry.ProperPushforward.AffineCoverRefinement

/-!
# Affine covers of fibre products of schemes almost of finite type

Over a Noetherian ring let `f : X ⟶ V` and `g : U ⟶ V` be maps of prestacks almost of finite
type with finite affine open covers.  Affine opens of `X` and `U` that map into one affine open of
`V` give an affine open of the fibre product, corepresented by a pushout, and finitely many of
these cover it.  So the fibre product of quasi-compact derived schemes almost of finite type is a
quasi-compact derived scheme.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.2, 3.

## Main results

* `DerivedGeometry.Prestack.exists_affineCover_fibreProduct`: the cover.
* `DerivedGeometry.Prestack.isQuasiCompactScheme_fibreProduct`: quasi-compact derived schemes.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat Limits

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {X U V : Prestack k} (f : X ⟶ V) (g : U ⟶ V)

/-- The points of the fibre product with projections in two affine opens over one affine open of
the target form an affine open. -/
theorem isAffineSubprestack_fibreProduct {P : Set (X.points _⦋0⦌)} {Q : Set (U.points _⦋0⦌)}
    {R : Set (V.points _⦋0⦌)} (hP : IsZariskiOpen (animatedAlgebras.piZero k) X.proj P)
    (hQ : IsZariskiOpen (animatedAlgebras.piZero k) U.proj Q)
    (hR : IsZariskiOpen (animatedAlgebras.piZero k) V.proj R)
    (hPR : P ⊆ f.hom.left.app _ ⁻¹' R) (hQR : Q ⊆ g.hom.left.app _ ⁻¹' R)
    (hPa : IsAffineSubprestack P) (hQa : IsAffineSubprestack Q) (hRa : IsAffineSubprestack R) :
    IsAffineSubprestack ((fibreProduct.fst f g).hom.left.app _ ⁻¹' P ∩
      (fibreProduct.snd f g).hom.left.app _ ⁻¹' Q) :=
  have := animatedAlgebras.quasicategory k
  exists_isStronglyInitial_pathsIn (animatedAlgebras.hasPushouts k)
    (animatedAlgebras.exists_isStronglyInitial k) f.hom g.hom X.property U.property V.property
    (fun _ _ e => hP.mem_of_edge e) (fun _ _ e => hQ.mem_of_edge e)
    (fun _ _ e => hR.mem_of_edge e) hPR hQR hPa hQa hRa

/-- Zariski opens pull back along maps of prestacks. -/
theorem isZariskiOpen_preimage_map {W Z : Prestack k} (h : W ⟶ Z) {P : Set (Z.points _⦋0⦌)}
    (hP : IsZariskiOpen (animatedAlgebras.piZero k) Z.proj P) :
    IsZariskiOpen (animatedAlgebras.piZero k) W.proj (h.hom.left.app _ ⁻¹' P) := by
  have H : IsZariskiOpen (animatedAlgebras.piZero k) (h.hom.left ≫ Z.proj)
      (h.hom.left.app _ ⁻¹' P) := fun z => by
    obtain ⟨O, hO⟩ := hP (h.hom.left.app _ z)
    exact ⟨O, fun y e => hO _ (e.map h.hom.left)⟩
  rwa [Over.w h.hom] at H

/-- A map of prestacks keeps the rings of points. -/
theorem isField_pointRing_map {W Z : Prestack k} (p : W ⟶ Z) (z : W.points _⦋0⦌)
    (hz : IsField (pointRing (animatedAlgebras.piZero k) W.proj z)) :
    IsField (pointRing (animatedAlgebras.piZero k) Z.proj (p.hom.left.app _ z)) := by
  unfold pointRing at hz ⊢
  rw [← NatTrans.comp_app_apply, Over.w_assoc p.hom]
  exact hz

/-- The projections of a point of the fibre product lie in an open of the target together. -/
theorem snd_mem_of_fst_mem {R : Set (V.points _⦋0⦌)}
    (hR : IsZariskiOpen (animatedAlgebras.piZero k) V.proj R)
    (z : (fibreProduct f g).points _⦋0⦌)
    (hz : f.hom.left.app _ ((fibreProduct.fst f g).hom.left.app _ z) ∈ R) :
    g.hom.left.app _ ((fibreProduct.snd f g).hom.left.app _ z) ∈ R := by
  let h := (Limits.pullback.snd (imagesOfPair f.hom g.hom) (SSet.VerticalPath.ends V.obj.hom)).app _ z
  have hsq : (SSet.VerticalPath.ends V.obj.hom).app _ h = (imagesOfPair f.hom g.hom).app _
      ((Limits.pullback.fst (imagesOfPair f.hom g.hom) (SSet.VerticalPath.ends V.obj.hom)).app _ z) :=
    congrArg (fun m : Limits.pullback (imagesOfPair f.hom g.hom) (SSet.VerticalPath.ends V.obj.hom) ⟶
      Limits.pullback V.obj.hom V.obj.hom => m.app _ z) Limits.pullback.condition.symm
  have hs : (SSet.VerticalPath.source V.obj.hom).app _ h =
      f.hom.left.app _ ((fibreProduct.fst f g).hom.left.app _ z) := by
    refine (congrArg (fun m : SSet.VerticalPath V.obj.hom ⟶ V.obj.left => m.app _ h)
      (SSet.VerticalPath.ends_fst V.obj.hom)).symm.trans ?_
    exact (congrArg ((Limits.pullback.fst V.obj.hom V.obj.hom).app _) hsq).trans
      (congrArg (fun m : Limits.pullback X.obj.hom U.obj.hom ⟶ V.obj.left => m.app _ _)
        (Limits.pullback.lift_fst _ _ _))
  have ht : (SSet.VerticalPath.target V.obj.hom).app _ h =
      g.hom.left.app _ ((fibreProduct.snd f g).hom.left.app _ z) := by
    refine (congrArg (fun m : SSet.VerticalPath V.obj.hom ⟶ V.obj.left => m.app _ h)
      (SSet.VerticalPath.ends_snd V.obj.hom)).symm.trans ?_
    exact (congrArg ((Limits.pullback.snd V.obj.hom V.obj.hom).app _) hsq).trans
      (congrArg (fun m : Limits.pullback X.obj.hom U.obj.hom ⟶ V.obj.left => m.app _ _)
        (Limits.pullback.lift_snd _ _ _))
  exact hR.mem_of_edge (SSet.Edge.mk _
    ((δ_one_component (SSet.VerticalPath.ev V.obj.hom) h).trans hs)
    ((δ_zero_component (SSet.VerticalPath.ev V.obj.hom) h).trans ht)) hz

variable [IsNoetherianRing k] [Algebra ℚ k]
  (hT : InfinityCat.IsEquivalence (toAnimated k))
  (hX : ∀ y, IsAffineOpenPoint X y → animatedAlgebras.IsAlmostFiniteType (X.proj.app _ y))
  (hU : ∀ y, IsAffineOpenPoint U y → animatedAlgebras.IsAlmostFiniteType (U.proj.app _ y))
  (cX : HasFiniteAffineOpenCover (animatedAlgebras.piZero k) X.proj)
  (cU : HasFiniteAffineOpenCover (animatedAlgebras.piZero k) U.proj)
  (cV : HasFiniteAffineOpenCover (animatedAlgebras.piZero k) V.proj)

include hT hX hU cX cU cV

/-- **A finite affine cover of the fibre product** by pairs of affine opens over affine opens of
the target. -/
theorem exists_affineCover_fibreProduct :
    ∃ (κ : Type) (_ : Finite κ) (P : κ → Set (X.points _⦋0⦌)) (Q : κ → Set (U.points _⦋0⦌))
      (R : κ → Set (V.points _⦋0⦌)),
      (∀ i, (IsZariskiOpen (animatedAlgebras.piZero k) X.proj (P i) ∧
          IsAffineSubprestack (P i) ∧ P i ⊆ f.hom.left.app _ ⁻¹' R i) ∧
        (IsZariskiOpen (animatedAlgebras.piZero k) U.proj (Q i) ∧
          IsAffineSubprestack (Q i) ∧ Q i ⊆ g.hom.left.app _ ⁻¹' R i) ∧
        IsZariskiOpen (animatedAlgebras.piZero k) V.proj (R i) ∧ IsAffineSubprestack (R i)) ∧
      ∀ z, IsField (pointRing (animatedAlgebras.piZero k) (fibreProduct f g).proj z) →
        ∃ i, (fibreProduct.fst f g).hom.left.app _ z ∈ P i ∧
          (fibreProduct.snd f g).hom.left.app _ z ∈ Q i := by
  obtain ⟨n, R, hR, hmem⟩ := cV
  choose κ hκ P hP hPc using fun l =>
    exists_affineCover_of_isZariskiOpen hT hX cX (isZariskiOpen_preimage_map f (hR l).1)
  choose μ hμ Q hQ hQc using fun l =>
    exists_affineCover_of_isZariskiOpen hT hU cU (isZariskiOpen_preimage_map g (hR l).1)
  refine ⟨Σ l : Fin n, κ l × μ l, inferInstance, fun s => P s.1 s.2.1, fun s => Q s.1 s.2.2,
    fun s => R s.1, fun s => ⟨hP s.1 s.2.1, hQ s.1 s.2.2, hR s.1⟩, fun z hz => ?_⟩
  obtain ⟨l, hl⟩ := hmem (f.hom.left.app _ ((fibreProduct.fst f g).hom.left.app _ z))
    (isField_pointRing_map (fibreProduct.fst f g ≫ f) z hz)
  obtain ⟨i, hi⟩ := hPc l _ hl (isField_pointRing_map (fibreProduct.fst f g) z hz)
  obtain ⟨j, hj⟩ := hQc l _ (snd_mem_of_fst_mem f g (hR l).1 z hl)
    (isField_pointRing_map (fibreProduct.snd f g) z hz)
  exact ⟨⟨l, i, j⟩, hi, hj⟩

/-- The fibre product has a finite affine open cover. -/
theorem hasFiniteAffineOpenCover_fibreProduct :
    HasFiniteAffineOpenCover (animatedAlgebras.piZero k) (fibreProduct f g).proj := by
  obtain ⟨κ, hκ, P, Q, R, h, hcov⟩ := exists_affineCover_fibreProduct f g hT hX hU cX cU cV
  obtain ⟨m, ⟨ε⟩⟩ := Finite.exists_equiv_fin κ
  refine ⟨m, fun i => (fibreProduct.fst f g).hom.left.app _ ⁻¹' P (ε.symm i) ∩
    (fibreProduct.snd f g).hom.left.app _ ⁻¹' Q (ε.symm i), fun i => ⟨?_, ?_⟩, fun z hz => ?_⟩
  · exact (isZariskiOpen_preimage_map (fibreProduct.fst f g) (h (ε.symm i)).1.1).inter
      (isZariskiOpen_preimage_map (fibreProduct.snd f g) (h (ε.symm i)).2.1.1)
  · obtain ⟨⟨hPo, hPa, hPR⟩, ⟨hQo, hQa, hQR⟩, hRo, hRa⟩ := h (ε.symm i)
    exact isAffineSubprestack_fibreProduct f g hPo hQo hRo hPR hQR hPa hQa hRa
  · obtain ⟨i, hi, hj⟩ := hcov z hz
    exact ⟨ε i, by simpa using hi, by simpa using hj⟩

omit cX cU cV in
/-- **Fibre products of quasi-compact derived schemes almost of finite type** are quasi-compact
derived schemes. -/
theorem isQuasiCompactScheme_fibreProduct (qX : IsQuasiCompactScheme X)
    (qU : IsQuasiCompactScheme U) (qV : IsQuasiCompactScheme V) :
    IsQuasiCompactScheme (fibreProduct f g) :=
  ⟨isDerivedStack_fibreProduct f g qX.1 qU.1 qV.1,
    hasFiniteAffineOpenCover_fibreProduct f g hT hX hU qX.2 qU.2 qV.2⟩

end DerivedGeometry.Prestack
