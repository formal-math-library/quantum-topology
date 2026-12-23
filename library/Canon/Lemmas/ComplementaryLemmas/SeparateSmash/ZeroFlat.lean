import Canon.AlgebraicTopology.Spectrum.SModule.Bousfield
import Canon.Lemmas.ComplementaryLemmas.LocalObjects
import Canon.Lemmas.ComplementaryLemmas.SeparateSmash.ZeroModule

/-!
# Localization at the zero module

In the model of separate continuity, smashing with the module with one point makes every map a weak
equivalence, so the localization at this module sends every module to zero. If `0 ≠ 1` in the monoid
`A`, then the module `A` is not zero in the derived category.
-/

open CategoryTheory CategoryTheory.Limits CoordinateFree LSmashStructure.SAlgebra

noncomputable section

namespace ComplementaryLemmas.SeparateSmash

variable (A : Type) [MonoidWithZero A] [TopologicalSpace A] [DiscreteTopology A]

/-- The terminal map to the module with one point. -/
def toZeroMod : 𝟭 (alg A).Mod ⟶ (Functor.const _).obj (zeroMod A) where
  app _ := modHom (N := zeroMod A) (fun _ => PUnit.unit) continuous_const rfl fun _ _ => rfl
  naturality _ _ _ := mod_hom_ext fun _ => rfl

/-- Every map becomes a weak equivalence after smashing with the module with one point. -/
theorem isWeakEquivalence_relSmashMap_zeroRightMod {M N : (alg A).Mod} (f : M ⟶ N) :
    Spectrum.IsWeakEquivalence (relSmashMap (zeroRightMod A) f).f := by
  intro V k x
  have := subsingleton_homotopyGroup (relSmash (zeroRightMod A) M) V (Fin k) x
  have := subsingleton_homotopyGroup (relSmash (zeroRightMod A) N) V (Fin k)
    ((relSmashMap (zeroRightMod A) f).f.hom.map V x)
  exact ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨Quotient.mk'' GenLoop.const,
    Subsingleton.elim _ _⟩⟩

/-- The right module with one point is flat. -/
def zeroFlat : FlatRightMod (alg A) where
  toRightMod := zeroRightMod A
  isWeakEquivalence_relSmashMap f _ := isWeakEquivalence_relSmashMap_zeroRightMod A f

variable {A}

/-- Every map is an equivalence for the module with one point. -/
theorem eEquivalences_zeroFlat {M N : (alg A).Mod} (f : M ⟶ N) : eEquivalences (zeroFlat A) f :=
  isWeakEquivalence_relSmashMap_zeroRightMod A f

/-- The localization at the module with one point is `M → 0`, for every module `M`. -/
theorem isELocalization_toZeroMod (M : (alg A).Mod) :
    IsELocalization (zeroFlat A) ((toZeroMod A).app M) := by
  have h : Mod.weakEquivalences (alg A) ((toZeroMod A).app (zeroMod A)) := by
    rw [(mod_hom_ext fun _ => rfl : (toZeroMod A).app (zeroMod A) = 𝟙 _)]
    exact SpectrumEquivalence.isWeakEquivalence_id _
  refine ⟨eEquivalences_zeroFlat _, fun X Y f hf => ?_⟩
  exact isLocal_of_idempotent (toZeroMod A) (Mod.weakEquivalences (alg A))
    (fun _ _ _ _ => SpectrumEquivalence.isWeakEquivalence_id _)
    (fun _ => h) M f (MorphismProperty.monotone_map _
      (fun _ _ _ _ => SpectrumEquivalence.isWeakEquivalence_id _) _ hf)

/-- If `0 ≠ 1` in `A`, then the module `A` is not isomorphic to zero in the derived category. -/
theorem isEmpty_iso_zeroMod (h : (0 : A) ≠ 1) :
    IsEmpty ((Mod.weakEquivalences (alg A)).Q.obj (separateSmash.selfRModule (alg A)) ≅
      (Mod.weakEquivalences (alg A)).Q.obj (zeroMod A)) := by
  refine ⟨fun i => ?_⟩
  let e := Localization.fac (Cantor.pi0 A) (Cantor.pi0_isInvertedBy A)
    (Mod.weakEquivalences (alg A)).Q
  let j : (Cantor.pi0 A).obj (separateSmash.selfRModule (alg A)) ≅ (Cantor.pi0 A).obj (zeroMod A) :=
    (e.app _).symm ≪≫ (Localization.lift (Cantor.pi0 A) _ _).mapIso i ≪≫ e.app _
  have hj : Function.Injective j.hom := ((isIso_iff_bijective j.hom).1 inferInstance).1
  have hz (a b : (Cantor.pi0 A).obj (zeroMod A)) : a = b :=
    ZerothHomotopy.rec (fun _ => ZerothHomotopy.rec (fun _ => rfl) b) a
  have h₂ : (ZerothHomotopy.mk 0 : ZerothHomotopy A) = ZerothHomotopy.mk 1 := hj (hz _ _)
  obtain ⟨γ⟩ : Joined (0 : A) 1 := Quotient.exact (s := pathSetoid A) h₂
  exact h ((isPreconnected_range γ.continuous).subsingleton ⟨0, γ.source⟩ ⟨1, γ.target⟩)

end ComplementaryLemmas.SeparateSmash
