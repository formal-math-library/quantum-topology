import Canon.AlgebraicTopology.Quasicategory.Operad.Cartesian
import Canon.Lemmas.ComplementaryLemmas.CategoricalEquivalence
import Canon.Lemmas.ComplementaryLemmas.PartialFamilies.Union
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.NerveProduct
import Canon.Lemmas.ComplementaryLemmas.UnderlyingCategory
import Canon.Lemmas.Checks.InfinityCat.SymmetricMonoidalOperad
import Canon.Lemmas.InfinityCat.CoherentNerveDiscrete
import Canon.Lemmas.InfinityCat.CoreKanComplex

/-!
# A lax Cartesian structure on a tensor product that is not the product

Let the tensor product of two finite sets consist of the nonempty partial families of their
elements, for relations as morphisms.  The disjoint union, which is the product of sets for
relations, is a lax Cartesian structure on this symmetric monoidal ∞-category, and is an equivalence
on the underlying ∞-category.  It is not a Cartesian structure, as the tensor product is bigger than
the disjoint union.  So a lax Cartesian structure is Cartesian only if it also carries the
coCartesian edges over active maps to equivalences.

See more: Lurie, *Higher algebra*, Definition 2.4.1.1.

## Main results

* `ComplementaryLemmas.PartialFamilies.Family.isLaxCartesianStructure_union`: the lax Cartesian structure.
* `ComplementaryLemmas.PartialFamilies.Family.isCategoricalEquivalence_underlyingι_comp`: it is an
  equivalence on the underlying ∞-category.
* `ComplementaryLemmas.PartialFamilies.exists_isLaxCartesianStructure_not_isEquivalenceEdge`: it carries a
  coCartesian edge over the active map from `⟨2⟩` to `⟨1⟩` to no equivalence.
-/

universe v u

open CategoryTheory SSet Simplicial Opposite Limits InfinityCat

namespace ComplementaryLemmas.PartialFamilies

section Product

variable {D : Type (max u v)} [Category.{v} D] {ι : Type}

/-- Arrows that exhibit a product give a product cone in the nerve. -/
theorem isProductCone_edgeFan_edgeMk {x : D} {y : ι → D} {f : ∀ i, x ⟶ y i}
    (hf : ∀ z, Function.Bijective fun (g : z ⟶ x) i => g ≫ f i) :
    IsProductCone (edgeFan fun i => nerve.edgeMk (f i)) := by
  obtain ⟨hc⟩ := (nonempty_isLimit_iff_bijective (Fan.mk x f)).2 hf
  have h := (isProductCone_iff_bijective _).1 (isProductCone_nerve hc)
  exact (isProductCone_iff_bijective (edgeFan fun i => nerve.edgeMk (f i))).2 h

/-- Edges of the nerve whose arrows exhibit a product form a product cone. -/
theorem isProductCone_edgeFan_nerve {x : (nerve D) _⦋0⦌} {a : ι → (nerve D) _⦋0⦌}
    {e : ∀ i, Edge x (a i)}
    (he : ∀ z, Function.Bijective fun (g : z ⟶ nerveEquiv x) i => g ≫ nerve.homEquiv (e i)) :
    IsProductCone (edgeFan e) := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ : ∃ y : ι → D, (fun i => nerveEquiv.symm (y i)) = a :=
    ⟨fun i => nerveEquiv (a i), funext fun i => Equiv.symm_apply_apply _ _⟩
  choose f hf using fun i => nerve.edgeMk_surjective (e i)
  obtain rfl : (fun i => nerve.edgeMk (f i)) = e := funext hf
  simp only [nerve.homEquiv_edgeMk] at he
  exact isProductCone_edgeFan_edgeMk he

end Product

namespace Family

/-- A coCartesian morphism over `ρ^i` is the morphism to a member. -/
theorem exists_iso_of_isCoCartesianEdge {n : ℕ} {X : Fin n → FinRel} {Y : Family}
    {f : (fam n).obj X ⟶ Y} {i : Fin n} (hf : IsCoCartesianEdge proj (ComposableArrows.mk₁ f))
    (h : proj.app (op ⦋1⦌) (ComposableArrows.mk₁ f) = (NFin.rho n i).edge) :
    ∃ u : Y ≅ one.obj (X i), f ≫ u.hom = evalHom i X := by
  obtain ⟨m, Y⟩ := Y
  replace h : ComposableArrows.mk₁ (index.map f) = ComposableArrows.mk₁ (FinPtd.rho.{0} n i) :=
    (nerveMap_app_mk₁ index f).symm.trans h
  obtain rfl : m = 1 := congrArg (fun s : ComposableArrows FinPtd.{0} 1 => (s.obj 1).down) h
  replace h := mk₁_injective h
  have hf := (isCoCartesianEdge_nerveMap_mk₁_iff index f).1 hf
  have he := existsUnique_of_isPushforward (isPushforward_evalHom i X)
  obtain ⟨a, ⟨ha, ha'⟩, -⟩ := hf (evalHom i X) (𝟙 _) ((Category.comp_id _).trans h)
  obtain ⟨b, ⟨hb, hb'⟩, -⟩ := he f (𝟙 _) ((Category.comp_id _).trans h.symm)
  refine ⟨⟨a, b, ?_, ?_⟩, ha'⟩
  · exact (hf f (𝟙 _) (Category.comp_id _)).unique ⟨by rw [index.map_comp, ha, hb]; rfl, by
      rw [reassoc_of% ha', hb']⟩ ⟨index.map_id _, Category.comp_id _⟩
  · exact (he (evalHom i X) (𝟙 _) (Category.comp_id _)).unique ⟨by
      rw [index.map_comp, ha, hb]; rfl, by rw [reassoc_of% hb', ha']⟩
        ⟨index.map_id _, Category.comp_id _⟩

/-- The map from the finite families to the nerve of pointed finite sets. -/
noncomputable def overFin : nerve Family ⟶ finPointedNerve.{0} :=
  proj ≫ nfinIso.hom

/-- The finite families of finite sets are a symmetric monoidal ∞-category. -/
theorem isSymmetricMonoidalInfinityCategory_overFin :
    IsSymmetricMonoidalInfinityCategory overFin :=
  Checks.SymmetricMonoidalOperad.isSymmetricMonoidal_iff.1 isSymmetricMonoidal_proj

/-- The disjoint union is a lax Cartesian structure. -/
theorem isLaxCartesianStructure_union : IsLaxCartesianStructure overFin (nerveMap union) := by
  refine ⟨isSymmetricMonoidalInfinityCategory_overFin.2, inferInstance, fun n x c e hx he => ?_⟩
  obtain ⟨⟨m, X⟩, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨Y, rfl⟩ : ∃ Y : Fin n → Family, (fun i => nerveEquiv.symm (Y i)) = c :=
    ⟨fun i => nerveEquiv (c i), funext fun i => Equiv.symm_apply_apply _ _⟩
  choose f hf using fun i => nerve.edgeMk_surjective (e i)
  obtain rfl : (fun i => nerve.edgeMk (f i)) = e := funext hf
  obtain rfl : m = n := congrArg (fun s : finPointedNerve.{0} _⦋0⦌ => s.down.obj 0) hx
  have hu := fun i => exists_iso_of_isCoCartesianEdge (X := X) (f := f i) (i := i)
    (isCoCartesianEdge_of_iso (Iso.refl _) nfinIso (Category.id_comp _) (he i).2)
    ((inv_hom_app nfinIso _).symm.trans ((congrArg (nfinIso.inv.app _) (he i).1).trans
      (nfinIso_inv_finStarEdge_proj m i)))
  choose u hu using hu
  have key : ∀ Z, Function.Bijective fun (g : Z ⟶ union.obj ⟨m, X⟩) i => g ≫ union.map (f i) :=
    fun Z => by
      refine ((Equiv.piCongrRight fun i => (union.mapIso (u i)).homToEquiv
        (Z := Z)).bijective.of_comp_iff' _).1 ?_
      refine (congrArg Function.Bijective (funext fun g => funext fun i => ?_)).mpr
        (bijective_comp_union_map_evalHom X Z)
      exact (Category.assoc _ _ _).trans
        (congrArg (g ≫ ·) ((union.map_comp _ _).symm.trans (congrArg union.map (hu i))))
  refine isProductCone_edgeFan_nerve (e := fun i => (nerve.edgeMk (f i)).map (nerveMap union))
    fun Z => (iff_of_eq (congrArg Function.Bijective ?_)).mpr (key Z)
  funext g i
  exact congrArg (g ≫ ·) (nerve.homEquiv_edgeMk_map_nerveMap (f i) union)

/-- On the underlying ∞-category the disjoint union is an equivalence. -/
theorem isCategoricalEquivalence_underlyingι_comp :
    IsCategoricalEquivalence (underlyingι overFin ≫ nerveMap union) := by
  let k : nerve FinRel ≅ underlyingCategory overFin := underlyingIso ≪≫ underlyingCategoryIso proj
  have hk : k.hom ≫ underlyingι overFin = nerveMap one := by
    refine (Category.assoc _ _ _).trans ((congrArg (underlyingIso.hom ≫ ·)
      (pullback.lift_fst _ _ _)).trans underlyingIso_hom_ι)
  have e : underlyingι overFin ≫ nerveMap union = k.inv ≫ nerveMap (one ⋙ union) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, hk]
    rfl
  have : Quasicategory (underlyingCategory overFin) := quasicategory_of_iso k
  rw [isCategoricalEquivalence_iff_isEquivalence, e]
  exact (isEquivalence_of_isIso k.inv).comp
    (CoherentNerve.isEquivalence_nerveMap (one ⋙ union).asEquivalence)

end Family

open Family

/-- The pointed map that folds `⟨2⟩` onto `⟨1⟩` is active. -/
theorem isActive_fold : FinPointed.IsActive (FinPtd.toFinPointed.map (FinPtd.fold.{0} 2)) := by
  rintro (_ | i) h
  · rfl
  · exact absurd h (Option.some_ne_none (0 : Fin 1))

/-- **A lax Cartesian structure need not be Cartesian**, even if it is an equivalence on the
underlying ∞-category: there is a symmetric monoidal ∞-category with a lax Cartesian structure that
is an equivalence on the underlying ∞-category, but whose tensor product of two objects is not their
product. -/
theorem exists_isLaxCartesianStructure_not_isEquivalenceEdge :
    ∃ (O C : SSet.{0}) (p : O ⟶ finPointedNerve.{0}) (π : O ⟶ C),
      IsLaxCartesianStructure p π ∧ IsSymmetricMonoidalInfinityCategory p ∧
        IsCategoricalEquivalence (underlyingι p ≫ π) ∧
          ∃ (α : FinPointed.of 2 ⟶ FinPointed.of 1) (e : O _⦋1⦌),
            FinPointed.IsActive α ∧ p.app _ e = finStarEdge α ∧ IsCocartesianEdge p e ∧
              ¬ IsEquivalenceEdge (π.app _ e) := by
  refine ⟨_, _, overFin, nerveMap union, isLaxCartesianStructure_union,
    isSymmetricMonoidalInfinityCategory_overFin, isCategoricalEquivalence_underlyingι_comp, _,
    ComposableArrows.mk₁ (toPush (X := ⟨2, fun _ => 1⟩) (FinPtd.fold.{0} 2)), isActive_fold,
    ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl rfl),
    isCocartesianEdge_of_iso (Iso.refl _) nfinIso (Category.id_comp _)
      (isCoCartesianEdge_of_isPushforward (isPushforward_toPush _)), fun h => ?_⟩
  have h' := isIso_of_isInvertibleEdge_edgeMk _ (isInvertibleEdge_of_edge_eq (f := Edge.mk' _)
    (f' := nerve.edgeMk (union.map (toPush (X := ⟨2, fun _ => 1⟩) (FinPtd.fold.{0} 2))))
      (nerveMap_app_mk₁ _ _) ((CoreKan.isInvertibleEdge_iff_isIso _).2 h))
  exact not_isIso_union_map (isPushforward_toPush _) (i := (0 : Fin 2)) (j := (1 : Fin 2))
    (by decide) rfl rfl (0 : Fin 1) (0 : Fin 1) h'

/-- **A lax Cartesian structure on a symmetric monoidal ∞-category that is not a weak Cartesian
structure.** -/
theorem exists_isLaxCartesianStructure_not_isWeakCartesianStructure :
    ∃ (O C : SSet.{0}) (p : O ⟶ finPointedNerve.{0}) (π : O ⟶ C),
      IsLaxCartesianStructure p π ∧ IsSymmetricMonoidalInfinityCategory p ∧
        IsCategoricalEquivalence (underlyingι p ≫ π) ∧ ¬ IsWeakCartesianStructure p π := by
  obtain ⟨O, C, p, π, h, h', h'', α, e, hα, he, he', hπ⟩ :=
    exists_isLaxCartesianStructure_not_isEquivalenceEdge
  exact ⟨O, C, p, π, h, h', h'', fun H => hπ (H.2.2 2 α hα e he he')⟩

end ComplementaryLemmas.PartialFamilies
