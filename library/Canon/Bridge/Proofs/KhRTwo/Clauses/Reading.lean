/-
Khovanov homology on the mirrored links of a lasagna algebra of `gl₂` foam homology.
-/
import Canon.Bridge.Proofs.KhRTwo.Clauses.FoamReading
import Canon.Bridge.Proofs.KhRTwo.Naturality
import Canon.Lasagna.KhovanovTheory.Proofs.Clause.Frobenius
import Canon.Lasagna.KhovanovTheory.Proofs.Recolour.Shells
import Canon.Lasagna.SphereProduct.Proofs.CapCup.MovedEnds
import Canon.Lemmas.FloerLinks.Core.PictureAlgebra
import Canon.Lemmas.FloerLinks.Picture.Existence
import Canon.Lemmas.FoamCategories.Lasagna.ShellOrientation
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.DrawnClasses

/-!
# The reading of foam homology by Khovanov homology

A lasagna algebra of the homology of `gl₂` foams has Khovanov homology on the mirror images of drawn
records, and a cobordism in a shell acts by the maps of movies, up to a sign.

## Main definitions

* `KhRTwo.drawnMirror`: a drawn link on the mirror image of a record.
* `KhRTwo.mirrorMirrorEquiv`: the Khovanov homology of the record of its mirror image.

## Main results

* `KhRTwo.exists_isFunctorial`: the reading.
* `KhRTwo.exists_isFrobeniusReading`: the homology of the unknot.
-/

noncomputable section

open BarNatan CategoryTheory FoamCat GlFoam Lasagna Lasagna.GlTwo
open scoped Manifold TensorProduct DirectSum
open FloerLinks.Ball FurtherProofs.LasagnaAlgebra

namespace KhRTwo

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable (Z : DrawnRecord)

/-- **A drawn link on the mirror image** of a record. -/
def drawnMirror : DrawnLink :=
  let h := FloerLinks.Picture.exists_drawnLink_of_isProjectionOf Z.frame.isProjectionOf.mirror
  ⟨h.choose, h.choose_spec.choose_spec.1, h.choose_spec.choose_spec.2.1, _, Z.link.mirror,
    h.choose_spec.choose, h.choose_spec.choose_spec.2.2⟩

/-- The product of the link of a record, ending at the record of the twice mirrored link. -/
def twiceMirrored : Knot.LinkCobordism Z.link (mirrorRecord (drawnMirror Z)).link :=
  castSource (mirror_mirror Z.link).symm (Knot.LinkCobordism.cylinder _)

/-- It sweeps out an isotopy. -/
theorem exists_isTrackOf_twiceMirrored :
    ∃ (A B : Knot.Link (𝓡 3) R3 Z.frame.n) (φ : A.Isotopy B), (twiceMirrored Z).IsTrackOf φ := by
  have key : ∀ (L M : Knot.Link (𝓡 3) R3 Z.frame.n) (h : L = M),
      ∃ (A B : Knot.Link (𝓡 3) R3 Z.frame.n) (φ : A.Isotopy B),
        (castSource h (Knot.LinkCobordism.cylinder M)).IsTrackOf φ := by
    rintro L _ rfl
    exact ⟨_, _, _, isTrackOf_cylinder L⟩
  exact key _ _ _

variable {Z} {Z' : DrawnRecord} (so : StateOrders) (k : Type) [Field k]

instance (h : ℤ) :
    IsIso (DrawnRecord.khMap so Z (mirrorRecord (drawnMirror Z)) (twiceMirrored Z) h) :=
  let ⟨_, _, _, hφ⟩ := exists_isTrackOf_twiceMirrored Z
  DrawnRecord.isIso_khMap so (isotopicB_stack_reverse hφ) (isotopicB_reverse_stack hφ) h

variable (Z) in
/-- The Khovanov homology of the twice mirrored record is that of the record. -/
def mirrorMirrorEquiv (h : ℤ) :
    k ⊗[ℤ] khTotal so (mirrorRecord (drawnMirror Z)).diagram h ≃ₗ[k]
      k ⊗[ℤ] khTotal so Z.diagram h :=
  ((asIso (DrawnRecord.khMap so Z (mirrorRecord (drawnMirror Z)) (twiceMirrored Z)
    h)).toLinearEquiv.baseChange ℤ k _ _).symm

/-- It keeps the quantum degree. -/
theorem map_mirrorMirrorEquiv (h j : ℤ) :
    ((khPart so (mirrorRecord (drawnMirror Z)).diagram h j).baseChange k).map
        (mirrorMirrorEquiv Z so k h).toLinearMap = (khPart so Z.diagram h j).baseChange k := by
  obtain ⟨_, _, _, hφ⟩ := exists_isTrackOf_twiceMirrored Z
  have hχ := eulerCharacteristic_track hφ
  have key : (khPart so Z.diagram h j).map
      (DrawnRecord.khMap so Z (mirrorRecord (drawnMirror Z)) (twiceMirrored Z) h).hom =
        khPart so (mirrorRecord (drawnMirror Z)).diagram h j := by
    refine le_antisymm ?_ fun x hx => ?_
    · simpa only [hχ, add_zero] using DrawnRecord.map_khMap_khPart_le so (twiceMirrored Z) h j
    · obtain ⟨ε, hε⟩ := DrawnRecord.exists_sign_khMap_comp so (isotopicB_reverse_stack hφ)
      have hx' := DrawnRecord.map_khMap_khPart_le so (twiceMirrored Z).reverse h j
        (Submodule.mem_map_of_mem hx)
      rw [eulerCharacteristic_reverse, hχ, add_zero] at hx'
      exact ⟨_, zsmul_mem hx' (ε : ℤ), (map_zsmul (DrawnRecord.khMap so Z _ (twiceMirrored Z) h).hom
        _ _).trans (congrArg (fun f => f.hom x) (hε h))⟩
  rw [← key, ← DrawnRecord.map_baseChange_baseChange]
  exact (Submodule.map_comp _ _ _).symm.trans ((congrArg (Submodule.map · _)
    (LinearMap.ext (mirrorMirrorEquiv Z so k h).apply_symm_apply)).trans (Submodule.map_id _))

/-- Signs pass through the extension of scalars. -/
theorem baseChange_units_smul {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module ℤ M]
    [Module ℤ N] (ε : ℤˣ) (f : M →ₗ[ℤ] N) (y : k ⊗[ℤ] M) :
    ((ε : ℤ) • f).baseChange k y = (ε : ℤ) • f.baseChange k y := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [LinearMap.baseChange_neg]

/-- It turns the map of the mirror image of a cobordism with the points of a mirror image into the
map of a movie, up to a sign. -/
theorem exists_sign_mirrorMirrorEquiv {S S' : Knot.LinkCobordism Z.link Z'.link}
    {T : Knot.LinkCobordism (drawnMirror Z).link (drawnMirror Z').link}
    (hT : T.carrier = (mirrorCobordism S).carrier) {m : Movie Z.diagram Z'.diagram}
    {J : List (Σ Z : Σ P : _root_.Diagram.PD, P.Orientation, Knot.Frame Z)}
    (hm : m.toKnot.Represents Z.frame J Z'.frame S') (hS : S'.IsotopicB S) :
    ∃ ε : ℤˣ, ∀ (h : ℤ) (y : k ⊗[ℤ] khTotal so (mirrorRecord (drawnMirror Z)).diagram h),
      mirrorMirrorEquiv Z' so k h ((DrawnRecord.khMap so (mirrorRecord (drawnMirror Z))
          (mirrorRecord (drawnMirror Z')) (mirrorCobordism T) h).hom.baseChange k y) =
        (ε : ℤ) •
          (m.homologyMap khFunctor so h).hom.baseChange k (mirrorMirrorEquiv Z so k h y) := by
  let T' : Knot.LinkCobordism (mirrorRecord (drawnMirror Z)).link
      (mirrorRecord (drawnMirror Z')).link := mirrorCobordism (L := (drawnMirror Z).link)
    (M := (drawnMirror Z').link) (mirrorCobordism S)
  obtain ⟨δ, hδ⟩ := DrawnRecord.exists_khMap_eq_smul (so := so)
    (X := mirrorRecord (drawnMirror Z)) (Y := mirrorRecord (drawnMirror Z')) (mirrorCobordism T) T'
    (congrArg (heightMirror ⁻¹' ·) hT)
  obtain ⟨η, hη⟩ := DrawnRecord.exists_sign_khMap so (X := Z) (Y := Z') hm hS
  have hU : ((twiceMirrored Z).stack T').IsotopicB (S.stack (twiceMirrored Z')) := by
    refine isotopicB_castSource (mirror_mirror Z.link).symm (mirror_mirror Z'.link).symm T' S
      (Set.ext fun p => ?_) fun p _ => ?_
    · exact (congrArg (· ∈ S.carrier) (heightMirror_heightMirror p)).to_iff.symm
    · show S.coframe p = mirrorForms (mirrorForms (S.coframe (heightMirror (heightMirror p))))
      rw [heightMirror_heightMirror]
      refine Prod.ext (ContinuousLinearMap.ext fun v => ?_)
        (ContinuousLinearMap.ext fun v => ?_) <;> simp [mirrorForms]
  obtain ⟨α, hα⟩ := DrawnRecord.exists_sign_khMap_of_stack so hU
  obtain ⟨β, hβ⟩ := DrawnRecord.exists_sign_khMap_of_stack so (.refl (S.stack (twiceMirrored Z')))
  refine ⟨δ * α * β * η, fun h y => (LinearEquiv.symm_apply_eq _).2 ?_⟩
  have e : DrawnRecord.khMap so Z (mirrorRecord (drawnMirror Z)) (twiceMirrored Z) h ≫
      DrawnRecord.khMap so (mirrorRecord (drawnMirror Z)) (mirrorRecord (drawnMirror Z'))
        (mirrorCobordism T) h = ((δ * α * β * η : ℤˣ) : ℤ) • (m.homologyMap khFunctor so h ≫
          DrawnRecord.khMap so Z' (mirrorRecord (drawnMirror Z')) (twiceMirrored Z') h) := by
    have e' := congrArg ((α : ℤ) • ·) ((hα h).symm.trans (hβ h))
    simp only [hη, Preadditive.zsmul_comp, smul_smul, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, one_smul, ← mul_assoc] at e'
    rw [hδ, Preadditive.comp_zsmul, e', smul_smul, ← Units.val_mul, ← mul_assoc, ← mul_assoc]
  obtain ⟨x, rfl⟩ := (mirrorMirrorEquiv Z so k h).symm.surjective y
  rw [LinearEquiv.apply_symm_apply]
  refine Eq.trans ?_ ((congrArg (fun f => f.hom.baseChange k x) e).trans ?_)
  · exact (LinearMap.congr_fun (LinearMap.baseChange_comp (A := k) _ _) x).symm
  · refine (baseChange_units_smul k _ _ x).trans ?_
    refine Eq.trans ?_ (map_zsmul (mirrorMirrorEquiv Z' so k h).symm _ _).symm
    exact congrArg _ (LinearMap.congr_fun (LinearMap.baseChange_comp (A := k) _ _) x)

/-- The writhe of the mirror image is that of the framing. -/
theorem neg_framedDegree_drawnMirror {K : SphereLink} (hK : IsVerticalMirror K Z.link)
    (p : ℤ × ℤ) : -(framedDegree 2 (drawnMirror Z) p).2 =
      -p.2 - ((Z.diagram.numNegative : ℤ) - Z.diagram.numPositive) := by
  rw [← framingNumber_eq_of_isVerticalMirror Z.frame hK,
    framingNumber_eq_sum_crossingSign (drawnMirror Z) hK, framedDegree]
  push_cast
  ring

variable {k} [CharZero k] {A : Theory.{0} k 2}
  (e : ∀ (X : DrawnLink) (K : SphereLink), IsVerticalLink K X.link → ∀ p,
    A.space K p ≃ₗ[k] KhR.part 2 k X.diagram (framedDegree 2 X p))

/-- **The reading** of foam homology by Khovanov homology on the mirror images of records. -/
def integralReading : A.IntegralReading so := fun D F hF K hK p =>
  let Z : DrawnRecord := ⟨D, F, hF⟩
  (e (drawnMirror Z) K hK p).trans
    ((reading so k (drawnMirror Z) (framedDegree 2 (drawnMirror Z) p)).trans
      ((mirrorMirrorEquiv Z so k p.1).ofSubmodules _ _ (by
        refine (map_mirrorMirrorEquiv (Z := Z) so k p.1 _).trans ?_
        rw [neg_framedDegree_drawnMirror (Z := Z) hK]
        rfl)))

variable {e}

/-- **Cobordisms in shells act by the maps of movies**, up to a sign. -/
theorem isFunctorial_integralReading
    (he : ∀ (X Y : DrawnLink) (K K' : SphereLink) (hK : IsVerticalLink K X.link)
      (hK' : IsVerticalLink K' Y.link) (S : Knot.LinkCobordism X.link Y.link)
      (f : KhR 2 k X.diagram →ₗ[k] KhR 2 k Y.diagram) (E : Lasagna.Diagram (fun _ : Unit => K) K'),
      IsOrientedShellOver E S → IsMovieMap 2 k X Y S f → ∀ p (x : A.space K p),
        (e Y K' hK' _ (A.evaluate E (fun _ => p) fun _ => x)).1 = f (e X K hK p x).1) :
    (integralReading so e).IsFunctorial := by
  intro D D' F F' hF hF' K K' hK hK' S S' m J E _ hm hS hE
  let Z : DrawnRecord := ⟨D, F, hF⟩
  let Z' : DrawnRecord := ⟨D', F', hF'⟩
  obtain ⟨T, hT, hET⟩ := exists_isOrientedShellOver (L := (drawnMirror Z).link)
    (L' := (drawnMirror Z').link) hK hK' (isShellOf_iff_isShellOver.1 hE)
  obtain ⟨d, G, n, hG, hag⟩ := hasAgreeingMap (X := drawnMirror Z) (Y := drawnMirror Z') T
  obtain ⟨ε, hε⟩ := exists_sign_reading so k hag
  obtain ⟨δ, hδ⟩ := exists_sign_mirrorMirrorEquiv so k hT hm hS
  refine ⟨((n * ε * δ : ℤˣ) : ℤ), ?_, fun p x => ?_⟩
  · rcases Int.units_eq_one_or (n * ε * δ) with h | h <;> simp [h]
  let a := e (drawnMirror Z) K hK p x
  have h₁ := he (drawnMirror Z) (drawnMirror Z') K K' hK hK' T _ E hET (hG k) p x
  have h₂ := congrArg (DirectSum.lmap fun h => (mirrorMirrorEquiv Z' so k h).toLinearMap)
    (hε (framedDegree 2 (drawnMirror Z) p) _ (n • a) (e (drawnMirror Z') K' hK' _
      (A.evaluate E (fun _ => p) fun _ => x))
      (h₁.trans (map_zsmul (G.homologyMap k) (n : ℤ) _).symm))
  have h₃ : mirrorMirrorEquiv Z so k p.1 (reading so k (drawnMirror Z)
      (framedDegree 2 (drawnMirror Z) p) (n • a)).1 =
        (n : ℤ) • (integralReading so e D F hF K hK p x).1 :=
    (congrArg (fun z => mirrorMirrorEquiv Z so k p.1 z.1) (map_zsmul (reading so k (drawnMirror Z)
      (framedDegree 2 (drawnMirror Z) p)) (n : ℤ) a)).trans
        (map_zsmul (mirrorMirrorEquiv Z so k p.1) (n : ℤ) _)
  rw [DirectSum.lmap_lof, map_zsmul, DirectSum.lmap_lof] at h₂
  refine h₂.trans ((congrArg (fun z => (ε : ℤ) • DirectSum.lof k ℤ _ p.1 z) (hδ p.1 _)).trans ?_)
  rw [h₃, map_zsmul, map_zsmul, map_zsmul, smul_smul, smul_smul, Int.cast_smul_eq_zsmul]
  congr 1
  push_cast
  ring

variable (hA : IsFoamKhRAlgebra A)
include hA

/-- **Foam homology is read by Khovanov homology**, and cobordisms in shells act by the maps of
movies, up to signs. -/
theorem exists_isFunctorial : ∃ e : A.KhovanovReading so, e.IsFunctorial :=
  let ⟨e, _, _, he⟩ := hA
  Theory.exists_isFunctorial_iff.2
    ⟨integralReading so e, isFunctorial_integralReading so he⟩

/-- **The foam homology of the unknot** is the Frobenius algebra of dual numbers. -/
theorem exists_isFrobeniusReading {U : SphereLink} (hU : IsVerticalMirror U Knot.unknot) :
    ∃ v : KhovanovB.frobeniusAlgebra k ≃ₗ[k] ⨁ p : ℤ × ℤ, A.space U p,
      Theory.IsFrobeniusReading v :=
  let so : StateOrders := fun _ => LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _)
  let ⟨_, he⟩ := Theory.exists_isFunctorial_iff.1 (exists_isFunctorial so hA)
  FurtherNotions.FrobeniusReading.exists_isFrobeniusReading he hU

end KhRTwo

end
