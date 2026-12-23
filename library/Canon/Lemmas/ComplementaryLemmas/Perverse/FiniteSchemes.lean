import Canon.AlgebraicGeometry.Perverse.SixFunctor.SchemeCategory
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.CategoryTheory.FintypeCat

/-!
# Finite sets as schemes

A finite set `I` is the scheme `Spec (I → k)` over a field `k`. For algebraically closed `k` this
makes the category of finite sets a category of schemes of finite type over `k`.
-/

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

namespace ComplementaryLemmas.Perverse

section Functions

variable {k I J : Type*} [Field k] [Finite J]

/-- An algebra map from the functions on a finite set to `k` is the evaluation at a point. -/
theorem exists_eq_apply (φ : (J → k) →ₐ[k] k) : ∃ j, ∀ f, φ f = f j := by
  classical
  cases nonempty_fintype J
  obtain ⟨j, hj⟩ : ∃ j, φ (Pi.single j 1) ≠ 0 := by
    by_contra! h
    have h1 : φ 1 = 0 := by
      rw [← Finset.univ_sum_single (1 : J → k), map_sum]
      exact Finset.sum_eq_zero fun j _ => h j
    exact one_ne_zero ((map_one φ).symm.trans h1)
  refine ⟨j, fun f => mul_right_cancel₀ hj ?_⟩
  rw [← map_mul, ← smul_eq_mul (f j), ← map_smul]
  congr 1
  ext i
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

/-- The algebra maps `k^J → k^I` are the compositions with the maps `I → J`. -/
theorem exists_eq_comp (φ : (J → k) →ₐ[k] (I → k)) : ∃ g : I → J, ∀ f i, φ f i = f (g i) := by
  choose g hg using fun i => exists_eq_apply ((Pi.evalAlgHom k (fun _ : I => k) i).comp φ)
  exact ⟨g, fun f i => hg i f⟩

end Functions

section Schemes

variable (k : Type) [Field k]

/-- The algebra of functions with values in `k` on a finite set. -/
def finiteFunctions : FintypeCat.{0} ⥤ (CommAlgCat.{0} (CommRingCat.of k))ᵒᵖ where
  obj I := op (.of _ (I → k))
  map {I J} g := Quiver.Hom.op (CommAlgCat.ofHom
    { toFun := fun f i => f (g i)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl })

instance : (finiteFunctions k).Full where
  map_surjective {I J} φ := by
    obtain ⟨g, hg⟩ := exists_eq_comp (k := k) φ.unop.hom
    refine ⟨FintypeCat.homMk g, Quiver.Hom.unop_inj ?_⟩
    ext f
    exact funext fun i => (hg f i).symm

instance : (finiteFunctions k).Faithful where
  map_injective {I J} g h hgh := by
    classical
    ext i
    by_contra hi
    have h1 (f : J → k) : f (g i) = f (h i) :=
      congrFun (DFunLike.congr_fun (congrArg (fun φ => φ.unop.hom) hgh) f) i
    exact one_ne_zero ((Pi.single_eq_same (g i) (1 : k)).symm.trans
      ((h1 _).trans (Pi.single_eq_of_ne (Ne.symm hi) _)))

/-- The scheme `Spec (I → k)` is finite over `k`. -/
theorem isFinite_finiteScheme (I : FintypeCat.{0}) :
    IsFinite ((finiteFunctions k ⋙ algSpec (.of k)).obj I).hom := by
  change IsFinite (Spec.map (CommRingCat.ofHom (algebraMap k (I → k))))
  rw [IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.2 (Module.Finite.pi (R := k) (M := fun _ : I => k))

/-- The category of finite sets as the category of the finite schemes `Spec (I → k)`. -/
def finiteSets [IsAlgClosed k] : SchemeCategory FintypeCat.{0} where
  k := k
  scheme := finiteFunctions k ⋙ algSpec (.of k)
  full := have := algSpec.instFull (R := .of k); .comp _ _
  faithful := have := algSpec.instFaithful (R := .of k); .comp _ _
  locallyOfFiniteType I := have := isFinite_finiteScheme k I; inferInstance
  quasiCompact I := have := isFinite_finiteScheme k I; inferInstance
  point := .of PUnit
  isIso_point := by
    have : IsIso (CommRingCat.ofHom (algebraMap k (PUnit → k))) :=
      (ConcreteCategory.isIso_iff_bijective _).2
        ⟨(algebraMap k (PUnit → k)).injective, fun f => ⟨f .unit, rfl⟩⟩
    exact inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom (algebraMap k (PUnit → k)))))

variable [IsAlgClosed k] {k} {I : FintypeCat.{0}}

instance : DiscreteTopology ((finiteSets k).scheme.obj I).left :=
  inferInstanceAs (DiscreteTopology (PrimeSpectrum (I → k)))

/-- Each point of the scheme `Spec (I → k)` comes from exactly one element of `I`. -/
theorem existsUnique_mem_range (p : ((finiteSets k).scheme.obj I).left) :
    ∃! x : (finiteSets k).point ⟶ I, p ∈ Set.range ((finiteSets k).scheme.map x).left := by
  have h (x : (finiteSets k).point ⟶ I) (q : PrimeSpectrum k) : ((finiteSets k).scheme.map x).left
      (PrimeSpectrum.sigmaToPi (fun _ : PUnit => k) ⟨.unit, q⟩) =
        PrimeSpectrum.sigmaToPi (fun _ : I => k) ⟨x PUnit.unit, q⟩ := rfl
  obtain ⟨⟨i, q⟩, rfl⟩ := (PrimeSpectrum.sigmaToPi_bijective fun _ : I => k).2 p
  refine ⟨FintypeCat.homMk fun _ => i, ⟨_, h _ q⟩, ?_⟩
  rintro x ⟨r, hr⟩
  obtain ⟨⟨⟨⟩, r⟩, rfl⟩ := (PrimeSpectrum.sigmaToPi_bijective fun _ : PUnit => k).2 r
  ext ⟨⟩
  exact congrArg Sigma.fst (PrimeSpectrum.sigmaToPi_injective _ ((h x r).symm.trans hr))

end Schemes

end ComplementaryLemmas.Perverse
