import Canon.Lemmas.ComplementaryLemmas.DerivedSections.TotalCategory
import Canon.Lemmas.CategoryTheory.Enriched.OfChainDGCategory

/-!
# Differential graded categories as families of complexes

A differential graded category is usually given by a complex of morphisms for every two objects,
with compositions of homogeneous morphisms that obey the Leibniz rule.  A `ChainDGCategory` is a
linear category with a grading and a differential on its modules of morphisms.  The two notions
agree: cutting the modules of morphisms into their graded pieces is an equivalence.

* `CategoryTheory.ChainDGCategory.exists_enrichedDGFunctor`: every family of complexes arises.
* `CategoryTheory.ChainDGCategory.existsUnique_map_of_homDeg`: the functors are the same.
-/

universe w v u v' u'

namespace CategoryTheory.ChainDGCategory

open ComplementaryLemmas

variable {k : Type w} [CommRing k]

/-- **Every differential graded category given by complexes is a `ChainDGCategory`.** Let complexes
`Hom (X, Y)` with bilinear compositions of homogeneous morphisms, units and the Leibniz rule be
given. There is a linear category with a grading and a differential whose graded pieces are these
complexes, with the same objects, compositions and units.  Conversely the graded pieces of a
`ChainDGCategory` are such a family, `ChainDGCategory.Enriched`. -/
theorem exists_enrichedDGFunctor (D : Type u) [EnrichedDGCategory.{v} k D] :
    ∃ (C : Type u) (_ : Category.{v} C) (_ : Preadditive C) (_ : Linear k C)
      (_ : ChainDGCategory k C) (F : EnrichedDGFunctor k D (Enriched C)),
      Function.Bijective F.obj ∧ ∀ X Y, IsIso (F.map X Y) := by
  have h (X Y : D) (n : ℤ) : IsIso (ModuleCat.ofHom (TotalDG.toHomDeg (k := k) X Y n)) :=
    (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun f g h => DirectSum.of_injective n
      (congrArg Subtype.val h), fun ⟨_, f, hf⟩ => ⟨f, Subtype.ext hf⟩⟩
  refine ⟨TotalDG k D, inferInstance, inferInstance, inferInstance, inferInstance,
    { obj := fun X => (⟨X⟩ : TotalDG k D)
      map := fun X Y =>
        { f := fun n => ModuleCat.ofHom (TotalDG.toHomDeg X Y n)
          comm' := fun n m h => ModuleCat.hom_ext (LinearMap.ext fun f => Subtype.ext ?_) }
      map_id := fun X => rfl
      map_comp := fun p q n h g f => Subtype.ext (TotalDG.comp_lof h f g).symm },
    ⟨fun X Y h => congrArg TotalDG.of h, fun X => ⟨X.of, rfl⟩⟩,
    fun X Y => @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ (h X Y)⟩
  exact (homDif_apply h _).trans (TotalDG.dif_lof h f)

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [ChainDGCategory k C]
  {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [Linear k C'] [ChainDGCategory k C']

/-- **The functors are the same.** A functor between the families of complexes of two
`ChainDGCategory`s, given on homogeneous morphisms, extends in exactly one way to linear maps on
all morphisms, and these preserve identities, composition and the differential. -/
theorem existsUnique_map_of_homDeg (o : C → C')
    (φ : ∀ X Y n, homDeg X Y n →ₗ[k] homDeg (o X) (o Y) n)
    (hd : ∀ X Y n (f : homDeg X Y n), d (o X) (o Y) (φ X Y n f) = φ X Y (n - 1) ⟨_, d_mem f.2⟩)
    (h1 : ∀ X, (φ X X 0 ⟨_, id_mem X⟩ : o X ⟶ o X) = 𝟙 (o X))
    (hc : ∀ X Y Z p q (f : homDeg X Y p) (g : homDeg Y Z q),
      (φ X Z (p + q) ⟨_, comp_mem f.2 g.2⟩ : o X ⟶ o Z) = (φ X Y p f : o X ⟶ o Y) ≫ φ Y Z q g) :
    ∃! m : ∀ X Y, (X ⟶ Y) →ₗ[k] (o X ⟶ o Y),
      (∀ X Y n (f : homDeg X Y n), m X Y f = φ X Y n f) ∧ (∀ X, m X X (𝟙 X) = 𝟙 (o X)) ∧
        (∀ X Y Z (f : X ⟶ Y) (g : Y ⟶ Z), m X Z (f ≫ g) = m X Y f ≫ m Y Z g) ∧
          ∀ X Y (f : X ⟶ Y), m X Y (d X Y f) = d (o X) (o Y) (m X Y f) := by
  have key {X Y : C} {p : (X ⟶ Y) → Prop} (h0 : p 0) (ha : ∀ f g, p f → p g → p (f + g))
      (h : ∀ n (f : homDeg X Y n), p f) (f) : p f :=
    DirectSum.Decomposition.inductionOn (homDeg X Y) h0 (fun {n} f => h n f) ha f
  let m (X Y : C) : (X ⟶ Y) →ₗ[k] (o X ⟶ o Y) :=
    DirectSum.toModule k ℤ _ (fun n => (homDeg (o X) (o Y) n).subtype ∘ₗ φ X Y n) ∘ₗ
      (DirectSum.decomposeLinearEquiv (homDeg X Y)).toLinearMap
  have hm (X Y n) (f : homDeg X Y n) : m X Y f = φ X Y n f := by
    simp only [m, LinearMap.comp_apply, LinearEquiv.coe_coe, DirectSum.decomposeLinearEquiv_apply,
      DirectSum.decompose_coe]
    exact DirectSum.toModule_lof (M := fun n => homDeg X Y n) k n f
  refine ⟨m, ⟨hm, fun X => (hm X X 0 ⟨_, id_mem X⟩).trans (h1 X), fun X Y Z f g => ?_,
    fun X Y f => ?_⟩, fun m' h => funext fun X => funext fun Y => LinearMap.ext fun f => ?_⟩
  · refine key (p := fun f => m X Z (f ≫ g) = m X Y f ≫ m Y Z g) ?_ (fun f f' hf hf' => ?_)
      (fun p f => ?_) f
    · simp only [Limits.zero_comp, map_zero]
    · simp only [Preadditive.add_comp, map_add, hf, hf']
    · refine key (p := fun g => m X Z (f ≫ g) = m X Y f ≫ m Y Z g) ?_ (fun g g' hg hg' => ?_)
        (fun q g => ?_) g
      · simp only [Limits.comp_zero, map_zero]
      · simp only [Preadditive.comp_add, map_add, hg, hg']
      · rw [hm, hm, ← hc]
        exact hm X Z (p + q) ⟨_, comp_mem f.2 g.2⟩
  · refine key (p := fun f => m X Y (d X Y f) = d (o X) (o Y) (m X Y f)) ?_ (fun f f' hf hf' => ?_)
      (fun n f => ?_) f
    · simp only [map_zero]
    · simp only [map_add, hf, hf']
    · rw [hm, hd]
      exact hm X Y (n - 1) ⟨_, d_mem f.2⟩
  · exact key (p := fun f => m' X Y f = m X Y f) (by simp only [map_zero])
      (fun f f' hf hf' => by simp only [map_add, hf, hf'])
      (fun n f => (h.1 X Y n f).trans (hm X Y n f).symm) f

end CategoryTheory.ChainDGCategory
