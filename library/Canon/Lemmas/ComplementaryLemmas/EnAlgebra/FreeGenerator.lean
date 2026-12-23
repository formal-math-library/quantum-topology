import Canon.Lemmas.LanglandsStatement.Whittaker.DerivedPresentation

/-!
# Functors that keep the free module keep homology

In the derived category of modules over a commutative ring `k`, the maps out of `k` in degree zero
are the elements of homology in degree zero.  So an equivalence of the derived category with itself
that keeps this object, linear or not, keeps the objects whose homology in degree zero vanishes or
is finitely generated, and the maps that are surjective on it.

## Main definitions and results

* `ComplementaryLemmas.FreeComplex.IsGenerator S e`: maps out of `S` are the elements of homology.
* `ComplementaryLemmas.FreeComplex.subsingleton_of_equivalences`,
  `ComplementaryLemmas.FreeComplex.finite_of_equivalences`,
  `ComplementaryLemmas.FreeComplex.surjective_of_equivalences`: two equivalences with the derived category
  that take one object to `k`.
-/

universe w u

open CategoryTheory Limits DerivedCategory

noncomputable section

namespace ComplementaryLemmas.FreeComplex

variable {k : Type u} [CommRing k] [HasDerivedCategory.{w} (ModuleCat.{u} k)]

/-- Homology in degree zero. -/
abbrev H : DerivedCategory (ModuleCat.{u} k) ⥤ ModuleCat.{u} k := homologyFunctor _ 0

/-- An element `e` of `H⁰ S` is a *generator* if maps out of `S` are the elements of `H⁰`, by the
image of `e`, and every element of `H⁰ S` is a multiple of `e`. -/
structure IsGenerator (S : DerivedCategory (ModuleCat.{u} k)) (e : H.obj S) : Prop where
  existsUnique {X : DerivedCategory (ModuleCat.{u} k)} (x : H.obj X) : ∃! a : S ⟶ X, H.map a e = x
  exists_smul (y : H.obj S) : ∃ c : k, c • e = y

/-- An object isomorphic to the ring in degree zero has a generator. -/
theorem exists_isGenerator {S : DerivedCategory (ModuleCat.{u} k)}
    (i : (singleFunctor (ModuleCat.{u} k) 0).obj (ModuleCat.of k k) ≅ S) :
    ∃ e, IsGenerator S e := by
  let j := singleHomologyIso (ModuleCat.of k k)
  have hj (X : DerivedCategory (ModuleCat.{u} k))
      (a : (singleFunctor (ModuleCat.{u} k) 0).obj (ModuleCat.of k k) ⟶ X) (x : H.obj X) :
      j.inv ≫ H.map a = ModuleCat.ofHom (LinearMap.toSpanSingleton k _ x) ↔
        H.map a (j.inv (1 : k)) = x :=
    ⟨fun h => (ConcreteCategory.congr_hom h (1 : k)).trans (one_smul k x), fun h =>
      ModuleCat.hom_ext (LinearMap.ext_ring (h.trans (one_smul k x).symm))⟩
  refine ⟨H.map i.hom (j.inv (1 : k)), fun {X} x => ?_, fun y => ⟨j.hom (H.map i.inv y), ?_⟩⟩
  · obtain ⟨a, ha, hu⟩ := existsUnique_map_homologyFunctor (P := ModuleCat.of k k) (Y := X)
      (ModuleCat.ofHom (LinearMap.toSpanSingleton k _ x))
    refine ⟨i.inv ≫ a, ?_, fun b hb => ?_⟩
    · refine Eq.trans ?_ ((hj X a x).1 ha)
      rw [← ConcreteCategory.comp_apply, ← H.map_comp, i.hom_inv_id_assoc]
    · rw [← hu (i.hom ≫ b) ((hj X _ x).2 (by rw [H.map_comp, ConcreteCategory.comp_apply, hb])),
        i.inv_hom_id_assoc]
  · have h : (j.hom (H.map i.inv y) : k) • j.inv (1 : k) = H.map i.inv y := by
      rw [← map_smul]
      refine (congrArg j.inv (mul_one _)).trans ?_
      exact ConcreteCategory.congr_hom j.hom_inv_id _
    rw [← map_smul, h]
    exact ConcreteCategory.congr_hom ((H.mapIso i).inv_hom_id) y

variable {S X Y : DerivedCategory (ModuleCat.{u} k)} {e : H.obj S}
  {G : DerivedCategory (ModuleCat.{u} k) ⥤ DerivedCategory (ModuleCat.{u} k)} [G.Full]
  {e' : H.obj (G.obj S)}

/-- Elements of the homology of an image are images of the generator. -/
theorem IsGenerator.exists_map_eq (he' : IsGenerator (G.obj S) e') (y : H.obj (G.obj X)) :
    ∃ a : S ⟶ X, H.map (G.map a) e' = y := by
  obtain ⟨b, hb, -⟩ := he'.existsUnique y
  obtain ⟨a, rfl⟩ := G.map_surjective b
  exact ⟨a, hb⟩

/-- A full functor that keeps a generator keeps the maps that are surjective on homology. -/
theorem IsGenerator.surjective_map (he : IsGenerator S e) (he' : IsGenerator (G.obj S) e')
    {f : X ⟶ Y} (hf : Function.Surjective (H.map f)) : Function.Surjective (H.map (G.map f)) := by
  intro y
  obtain ⟨b, rfl⟩ := he'.exists_map_eq y
  obtain ⟨x, hx⟩ := hf (H.map b e)
  obtain ⟨a, rfl, -⟩ := he.existsUnique x
  have h : a ≫ f = b := (he.existsUnique (H.map b e)).unique
    (by rw [H.map_comp, ConcreteCategory.comp_apply, hx]) rfl
  exact ⟨H.map (G.map a) e', by rw [← ConcreteCategory.comp_apply, ← H.map_comp, ← G.map_comp, h]⟩

/-- A full functor that keeps a generator keeps the objects without homology. -/
theorem IsGenerator.subsingleton_map (he : IsGenerator S e) (he' : IsGenerator (G.obj S) e')
    [Subsingleton (H.obj X)] : Subsingleton (H.obj (G.obj X)) := by
  refine ⟨fun y y' => ?_⟩
  obtain ⟨a, rfl⟩ := he'.exists_map_eq y
  obtain ⟨a', rfl⟩ := he'.exists_map_eq y'
  rw [(he.existsUnique (H.map a' e)).unique (Subsingleton.elim (H.map a e) _) rfl]

/-- A full additive functor that keeps a generator keeps finitely generated homology. -/
theorem IsGenerator.finite_map [G.Additive] (he : IsGenerator S e)
    (he' : IsGenerator (G.obj S) e') [hX : Module.Finite k (H.obj X)] :
    Module.Finite k (H.obj (G.obj X)) := by
  have hsum {Z W : DerivedCategory (ModuleCat.{u} k)} {n : ℕ} (f : Fin n → (Z ⟶ W)) (z : H.obj Z) :
      H.map (∑ j, f j) z = ∑ j, H.map (f j) z := by
    rw [Functor.map_sum]
    exact (LinearMap.congr_fun (ModuleCat.hom_sum _ _) z).trans (LinearMap.sum_apply _ _ _)
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := k) (M := H.obj X)
  choose a ha using fun j => (he.existsUnique (v j)).exists
  refine ⟨Submodule.fg_def.2 ⟨Set.range fun j => H.map (G.map (a j)) e', Set.finite_range _,
    top_le_iff.1 fun y _ => ?_⟩⟩
  obtain ⟨b, rfl⟩ := he'.exists_map_eq y
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1
    (hv ▸ Submodule.mem_top : H.map b e ∈ Submodule.span k (Set.range v))
  choose s hs using fun j => (he.existsUnique (c j • e)).exists
  have h : ∑ j, s j ≫ a j = b := (he.existsUnique (H.map b e)).unique (by
    rw [hsum, ← hc]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [H.map_comp, ConcreteCategory.comp_apply, hs, map_smul, ha]) rfl
  rw [← h, Functor.map_sum, hsum]
  refine Submodule.sum_mem _ fun j _ => ?_
  obtain ⟨d, hd⟩ := he'.exists_smul (H.map (G.map (s j)) e')
  rw [G.map_comp, H.map_comp, ConcreteCategory.comp_apply, ← hd, map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

section Equivalences

variable {C : Type*} [Category C] {F F' : C ⥤ DerivedCategory (ModuleCat.{u} k)}
  [F.IsEquivalence] [F'.IsEquivalence] {c : C}
  (i : (singleFunctor (ModuleCat.{u} k) 0).obj (ModuleCat.of k k) ≅ F.obj c)
  (i' : (singleFunctor (ModuleCat.{u} k) 0).obj (ModuleCat.of k k) ≅ F'.obj c)

include i i'

/-- Two equivalences with the derived category that take one object to the ring differ by a functor
that keeps a generator. -/
theorem exists_functor :
    ∃ (G : DerivedCategory (ModuleCat.{u} k) ⥤ DerivedCategory (ModuleCat.{u} k))
      (S : DerivedCategory (ModuleCat.{u} k)) (e : H.obj S) (e' : H.obj (G.obj S)),
      G.IsEquivalence ∧ Nonempty (F ⋙ G ≅ F') ∧ IsGenerator S e ∧ IsGenerator (G.obj S) e' := by
  let θ : F ⋙ F.inv ⋙ F' ≅ F' := Functor.isoWhiskerRight F.asEquivalence.unitIso.symm F'
  obtain ⟨e, he⟩ := exists_isGenerator i
  obtain ⟨e', he'⟩ := exists_isGenerator (i' ≪≫ (θ.app c).symm)
  exact ⟨F.inv ⋙ F', F.obj c, e, e', inferInstance, ⟨θ⟩, he, he'⟩

/-- They have the same objects without homology in degree zero. -/
theorem subsingleton_of_equivalences {M : C} [Subsingleton (H.obj (F.obj M))] :
    Subsingleton (H.obj (F'.obj M)) := by
  obtain ⟨G, S, e, e', _, ⟨θ⟩, he, he'⟩ := exists_functor i i'
  have : Subsingleton (H.obj ((F ⋙ G).obj M)) := he.subsingleton_map he'
  exact (H.mapIso (θ.app M)).toLinearEquiv.symm.injective.subsingleton

/-- They have the same objects with finitely generated homology in degree zero. -/
theorem finite_of_equivalences {M : C} [Module.Finite k (H.obj (F.obj M))] :
    Module.Finite k (H.obj (F'.obj M)) := by
  obtain ⟨G, S, e, e', _, ⟨θ⟩, he, he'⟩ := exists_functor i i'
  have : PreservesBinaryBiproducts G := preservesBinaryBiproducts_of_preservesBinaryProducts G
  have : G.Additive := Functor.additive_of_preservesBinaryBiproducts G
  have : Module.Finite k (H.obj ((F ⋙ G).obj M)) := he.finite_map he'
  exact Module.Finite.equiv (H.mapIso (θ.app M)).toLinearEquiv

/-- They have the same maps that are surjective on homology in degree zero. -/
theorem surjective_of_equivalences {M N : C} {f : M ⟶ N}
    (hf : Function.Surjective (H.map (F.map f))) : Function.Surjective (H.map (F'.map f)) := by
  obtain ⟨G, S, e, e', _, ⟨θ⟩, he, he'⟩ := exists_functor i i'
  exact (ModuleCat.epi_iff_surjective _).1 (((MorphismProperty.epimorphisms _).arrow_mk_iso_iff
    (Arrow.isoMk (H.mapIso (θ.app M)) (H.mapIso (θ.app N)) ((H.map_comp _ _).symm.trans
      ((congrArg H.map (θ.hom.naturality f).symm).trans (H.map_comp _ _))))).1
    ((ModuleCat.epi_iff_surjective _).2 (he.surjective_map he' hf)))

end Equivalences

end ComplementaryLemmas.FreeComplex

end
