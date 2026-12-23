import Canon.Lemmas.ComplementaryLemmas.LinearSmash.Along
import Canon.Lemmas.ComplementaryLemmas.LinearSmash.TestedFree
import Canon.Lemmas.FoundationalLemmas.SAlgebra.SpherePoints
import Canon.Lemmas.FoundationalLemmas.SAlgebra.SphereUnital
import Canon.Lemmas.FoundationalLemmas.SphereLSpectrum.Twisted

/-!
# The sphere `𝕃`-spectrum on points

The sphere is tested by compact Hausdorff spaces. Its maps to an `𝕃`-spectrum are the points of the
level `0` that the isometries fix.

## Main results

* `ComplementaryLemmas.LinearSmash.isTested_suspension`: the sphere is tested.
* `ComplementaryLemmas.LinearSmash.existsUnique_sphere_hom`: the maps out of the sphere.
-/

universe u

open CategoryTheory CoordinateFree OnePoint
open CoordinateFree.IndexingSet (mapIsometry)

noncomputable section

namespace ComplementaryLemmas.LinearSmash

open FoundationalLemmas.SphereLSpectrum FunctionSpectrum

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The suspension spectrum of the zero sphere is tested by compact Hausdorff spaces. -/
theorem isTested_suspension (E : SuspensionSpectrum.{u, 0, u} (IndexingSet.univ : IndexingSet U)
    (∞ : OnePoint (EuclideanSpace ℝ (Fin 0)))) : ComplementaryLemmas.IsTested E.spectrum.obj := by
  let g : SuspensionHom (∞ : OnePoint (EuclideanSpace ℝ (Fin 0))) (tested E.spectrum).obj :=
    { map := fun V =>
        have : FiniteDimensional ℝ V.1 := V.2
        ⟨fun p => ⟨E.unit.map V p⟩, continuous_testedLevel (E.unit.map V).continuous⟩
      map_infty := fun V x => TestedLevel.ext (E.unit.map_infty V x)
      map_base := fun V v => TestedLevel.ext (E.unit.map_base V v)
      map_structureMap := fun V W h v a x => TestedLevel.ext (E.unit.map_structureMap V W h v a x) }
  obtain ⟨s, hs, -⟩ := E.universal (tested E.spectrum) g
  let r : tested E.spectrum ⟶ E.spectrum := ObjectProperty.homMk (fromTested _)
  have h : s ≫ r = 𝟙 _ := (E.universal _ E.unit).unique
    (fun V => ContinuousMap.ext fun x => congrArg TestedLevel.val
      (congrArg (fun f : C(_, _) => f x) (hs V))) fun V => rfl
  exact isTested_of_retract s.hom r.hom (congrArg (fun f => f.hom) h) (isTested_tested _)

variable (U) in
/-- The suspension spectrum of the zero sphere. -/
abbrev zeroSphere : SuspensionSpectrum.{u, 0, u} (IndexingSet.univ : IndexingSet U)
    (∞ : OnePoint (EuclideanSpace ℝ (Fin 0))) :=
  suspensionSphereZero _

/-- Maps out of the sphere that agree on `1` are equal. -/
theorem zeroSphere_hom_ext {Y : Spectrum.{u, u} (IndexingSet.univ : IndexingSet U)}
    {f f' : (zeroSphere U).spectrum ⟶ Y}
    (h : f.hom.map _ (origin (zeroSphere U)) = f'.hom.map _ (origin (zeroSphere U))) : f = f' := by
  refine suspension_hom_ext _ fun V v x => ?_
  induction x using OnePoint.rec with
  | infty =>
    have h₀ (f : (zeroSphere U).spectrum ⟶ Y) :=
      (congrArg (f.hom.map V) ((zeroSphere U).unit.map_base V v)).trans (f.hom.map_base V)
    exact (h₀ f).trans (h₀ f').symm
  | coe x =>
    rw [coe_eq_one x, unit_eq_structureMap]
    have h₁ (f : (zeroSphere U).spectrum ⟶ Y) := f.hom.map_structureMap IndexingSet.zeroLevel V
      bot_le (origin (zeroSphere U), OnePoint.some (levelHomeomorph V.1 v))
    exact (h₁ f).trans ((congrArg
      (fun y => Y.obj.structureMap _ V bot_le (y, OnePoint.some _)) h).trans (h₁ f').symm)

variable (𝕃 : LinearIsometriesMonad.{u, u} U)

/-- The sphere as an `𝕃`-spectrum. -/
def sphere : LSpectrum 𝕃 :=
  algebraOfTwisted 𝕃 (sphereTwisted (zeroSphere U)) (sphereTwisted_unit (zeroSphere U))

/-- The point `1` of the sphere. -/
def spherePoint : (pointSystem (sphere 𝕃)).Point := ⟨zeroLevel, origin (zeroSphere U)⟩

/-- The isometries fix the point `1` of the sphere. -/
theorem act_spherePoint (k : U →ₗᵢ[ℝ] U) :
    (pointSystem (sphere 𝕃)).act k (spherePoint 𝕃) = spherePoint 𝕃 :=
  Sigma.ext (mapIsometry_zeroLevel k) (act_origin 𝕃 (sphereTwisted (zeroSphere U))
    (sphereTwisted_unit (zeroSphere U)) ⟨k⟩)

variable {𝕃} {P : LSpectrum 𝕃}

/-- The maps out of the sphere are the points of the level `0` that the isometries fix. -/
theorem existsUnique_sphere_hom {p : (pointSystem P).Point}
    (hp : (pointSystem P).level p = zeroLevel) (hk : ∀ k, (pointSystem P).act k p = p) :
    ∃! φ : sphere 𝕃 ⟶ P, mapPoint φ (spherePoint 𝕃) = p := by
  obtain ⟨V, y⟩ := p
  obtain rfl : V = zeroLevel := hp
  obtain ⟨f, hf, -⟩ := (zeroSphere U).universal P.A (translateHom y)
  have hy : f.hom.map _ (origin (zeroSphere U)) = y :=
    (congrArg (fun g : C(_, _) => g (OnePoint.some 0, OnePoint.some 0))
      (hf IndexingSet.zeroLevel)).trans (P.A.obj.structureMap_self _ y)
  refine ⟨⟨f, monad_hom_ext 𝕃 fun g V x => ?_⟩, congrArg (Sigma.mk _) hy, fun φ hφ => ?_⟩
  · let L : (zeroSphere U).spectrum ⟶ (Spectrum.pullback g.toLinearIsometry).obj P.A :=
      ObjectProperty.homMk ((𝕃.ι _).hom g) ≫ (Spectrum.pullback g.toLinearIsometry).map
        (𝕃.toMonad.map f ≫ P.a)
    let R : (zeroSphere U).spectrum ⟶ (Spectrum.pullback g.toLinearIsometry).obj P.A :=
      ObjectProperty.homMk ((𝕃.ι _).hom g) ≫ (Spectrum.pullback g.toLinearIsometry).map
        ((sphere 𝕃).a ≫ f)
    suffices L = R from congrArg (fun F => F.hom.map V x) this
    refine zeroSphere_hom_ext (eq_of_heq ?_)
    have hL : L.hom.map _ (origin (zeroSphere U)) = LSpectrum.act P g IndexingSet.zeroLevel y :=
      (congrArg (P.a.hom.map _) (𝕃.map_ι f g IndexingSet.zeroLevel _)).trans
        (congrArg (LSpectrum.act P g IndexingSet.zeroLevel) hy)
    refine (heq_of_eq hL).trans ((Sigma.ext_iff.1 (hk g.toLinearIsometry)).2.trans ?_)
    exact (heq_of_eq hy.symm).trans (hom_map_heq f (mapIsometry_zeroLevel g.toLinearIsometry).symm
      (act_origin 𝕃 (sphereTwisted (zeroSphere U)) (sphereTwisted_unit (zeroSphere U)) g).symm)
  · exact Monad.Algebra.Hom.ext (zeroSphere_hom_ext ((eq_of_heq (Sigma.ext_iff.1 hφ).2).trans
      hy.symm))

/-- Semilinear functions on the sphere with the same value at `1` are equal. -/
theorem eq_of_isSemilinear [Nontrivial U] {e : (PiLp 2 fun _ : Fin 2 => U) ≃ₗᵢ[ℝ] U}
    {f g : (pointSystem (sphere 𝕃)).Point → (pointSystem P).Point}
    (hf : IsSemilinear e zeroLevel f) (hg : IsSemilinear e zeroLevel g)
    (h : f (spherePoint 𝕃) = g (spherePoint 𝕃)) : f = g := by
  have key {f : (pointSystem (sphere 𝕃)).Point → (pointSystem P).Point}
      (hf : IsSemilinear e zeroLevel f) := exists_hom_pullback (Y := P.A) (i := inr e) (f := f)
    (isTested_suspension (zeroSphere U)) (fun x => (hf.level x).trans (mapIsometry_inr e _).symm)
    (fun W a x => (hf.push W a x).trans (by rw [mapIsometry_inr]; rfl))
    fun V K _ _ _ x => hf.isFamily ⟨V, x, fun _ => rfl⟩
  obtain ⟨φ, hφ⟩ := key hf
  obtain ⟨ψ, hψ⟩ := key hg
  let φ' : (zeroSphere U).spectrum ⟶ (Spectrum.pullback (inr e)).obj P.A := ObjectProperty.homMk φ
  let ψ' : (zeroSphere U).spectrum ⟶ (Spectrum.pullback (inr e)).obj P.A := ObjectProperty.homMk ψ
  have e₁ : φ' = ψ' := zeroSphere_hom_ext
    (eq_of_heq (Sigma.ext_iff.1 ((hφ _ _).symm.trans (h.trans (hψ _ _)))).2)
  exact funext fun x => (hφ x.1 x.2).trans ((congrArg (fun χ : (zeroSphere U).spectrum ⟶
    (Spectrum.pullback (inr e)).obj P.A => Sigma.mk (mapIsometry (inr e) x.1)
      (χ.hom.map x.1 x.2)) e₁).trans
      (hψ x.1 x.2).symm)

variable (𝕃) in
/-- The sphere has more than its base point. -/
theorem nontrivial_sphere : Nontrivial ((sphere 𝕃).A.obj.space zeroLevel) :=
  ⟨_, _, FoundationalLemmas.SAlgebra.unit_ne_base (zeroSphere U) zeroLevel 0⟩

end ComplementaryLemmas.LinearSmash
