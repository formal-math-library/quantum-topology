import Canon.AlgebraicTopology.Spectrum.EInfinityRing.OperadOverL
import Canon.Lemmas.ComplementaryLemmas.OperadOverL.ZeroUniverse
import Canon.Lemmas.FoundationalLemmas.RelativeSmash.LSpectrumCoequalizers

/-!
# `𝕃`-spectra over the zero inner product space

The zero inner product space has one linear isometry. So every based space is an `𝕃`-spectrum over
it, for every linear isometries monad `𝕃`.

## Main definitions

* `ComplementaryLemmas.ZeroUniverse.lSpectrum`: the `𝕃`-spectrum of a based space.
* `ComplementaryLemmas.SmashFamily.zero`: the zero map.
-/

universe u v w

open CategoryTheory CoordinateFree OnePoint
open CoordinateFree.IndexingSet (mapIsometry)

noncomputable section

namespace ComplementaryLemmas

/-- The zero map `T ⋉ (X₁ ∧ ⋯ ∧ Xₙ) → Y`. -/
def SmashFamily.zero {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {T : Type w}
    [TopologicalSpace T] {n : ℕ} (ξ : C(T, LinearIsometrySpace (PiLp 2 fun _ : Fin n => U) U))
    (X : Fin n → Prespectrum.{u, v} (IndexingSet.univ : IndexingSet U))
    (Y : Prespectrum.{u, v} (IndexingSet.univ : IndexingSet U)) : SmashFamily ξ X Y where
  map _ _ W _ _ := Y.base W
  map_base _ _ _ _ _ _ _ := rfl
  map_structureMap _ _ _ _ W W' _ _ h _ _ b _ := (Y.structureMap_base W W' h b).symm
  continuous_map P _ _ _ t V W hW x := continuous_const.congr fun q => by
    induction q using OnePoint.rec with
    | infty => rfl
    | coe p => exact (Y.structureMap_base _ W (hW p.1.1) _).symm

end ComplementaryLemmas

namespace ComplementaryLemmas.ZeroUniverse

attribute [local instance] subsingleton_zero subsingleton_univ

variable (Z : Type) [TopologicalSpace Z] (z : Z)

instance : Subsingleton (LinearIsometrySpace Zero Zero) :=
  ⟨fun ⟨_⟩ ⟨_⟩ => congrArg LinearIsometrySpace.mk
    (LinearIsometry.ext fun _ => Subsingleton.elim _ _)⟩

/-- The isometry acts on a based space by the identity. -/
def twisted : TwistedHom (ContinuousMap.id (LinearIsometrySpace Zero Zero)) (ofBased Z z).obj
    (ofBased Z z).obj where
  hom t :=
    { map := fun _ => ContinuousMap.id Z
      map_base := fun _ => rfl
      map_structureMap := fun V W h p => by
        obtain ⟨x, a⟩ := p
        induction a using OnePoint.rec <;> rfl }
  continuous_thom K hK V W hW := by
    have h (S : Type) [TopologicalSpace S] [T1Space S] [Finite S] {f : OnePoint S × Z → Z}
        (hf : ∀ q, Continuous fun x => f (q, x)) : Continuous f :=
      have := discreteTopology_onePoint S
      continuous_prod_of_discrete_left.2 hf
    refine h _ fun q => ?_
    induction q using OnePoint.rec with
    | infty => exact continuous_const
    | coe q => exact continuous_id

variable (𝕃 : LinearIsometriesMonad.{0, 0} Zero)

/-- The structure map `𝕃Z → Z`. -/
def structureHom : 𝕃.toMonad.obj (ofBased Z z) ⟶ ofBased Z z :=
  (𝕃.universal _ _ (twisted Z z)).choose

theorem structureHom_ι (t) (V) (x : Z) :
    (structureHom Z z 𝕃).hom.map (mapIsometry t.toLinearIsometry V)
      (((𝕃.ι (ofBased Z z)).hom t).map V x) = x :=
  DFunLike.congr_fun ((𝕃.universal _ _ (twisted Z z)).choose_spec.1 t V) x

variable {Z z} in
/-- Maps to a based space have equal values at equal points. -/
theorem map_eq_of_heq {Y : Spectrum.{0, 0} (IndexingSet.univ : IndexingSet Zero)}
    (f : Y ⟶ ofBased Z z) {V W : (IndexingSet.univ : IndexingSet Zero)} {y : Y.obj.space V}
    {y' : Y.obj.space W} (h : y ≍ y') : (f.hom.map V y : Z) = f.hom.map W y' := by
  obtain rfl : V = W := Subsingleton.elim V W
  rw [eq_of_heq h]

open FoundationalLemmas.RelativeSmash (ext_ι)

/-- The `𝕃`-spectrum of a based space over the zero inner product space. -/
def lSpectrum : LSpectrum 𝕃 where
  A := ofBased Z z
  a := structureHom Z z 𝕃
  unit := hom_ext fun V x => (map_eq_of_heq (structureHom Z z 𝕃) (𝕃.η_eq (ofBased Z z) V x)).trans
    (structureHom_ι Z z 𝕃 ⟨LinearIsometry.id⟩ V x)
  assoc := by
    refine ext_ι fun g V y => ?_
    let L : 𝕃.toMonad.obj (ofBased Z z) ⟶
        (Spectrum.pullback g.toLinearIsometry).obj (ofBased Z z) :=
      ObjectProperty.homMk ((𝕃.ι _).hom g) ≫ (Spectrum.pullback g.toLinearIsometry).map
        (𝕃.toMonad.μ.app _ ≫ structureHom Z z 𝕃)
    let R : 𝕃.toMonad.obj (ofBased Z z) ⟶
        (Spectrum.pullback g.toLinearIsometry).obj (ofBased Z z) :=
      ObjectProperty.homMk ((𝕃.ι _).hom g) ≫ (Spectrum.pullback g.toLinearIsometry).map
        (𝕃.toMonad.map (structureHom Z z 𝕃) ≫ structureHom Z z 𝕃)
    suffices L = R from congrArg (fun F => F.hom.map V y) this
    refine ext_ι fun h W x => ?_
    refine ((map_eq_of_heq (structureHom Z z 𝕃) (𝕃.μ_eq (ofBased Z z) g h W x)).trans
      (structureHom_ι Z z 𝕃 ⟨_⟩ W x)).trans ?_
    exact ((congrArg ((structureHom Z z 𝕃).hom.map _) (𝕃.map_ι (structureHom Z z 𝕃) g _ _)).trans
      ((structureHom_ι Z z 𝕃 g _ _).trans (structureHom_ι Z z 𝕃 h W x))).symm

end ComplementaryLemmas.ZeroUniverse
