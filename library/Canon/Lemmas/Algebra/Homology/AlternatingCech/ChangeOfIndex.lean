import Canon.Lemmas.Algebra.Homology.AlternatingCech.QuasiIso
import Canon.Lemmas.Algebra.Homology.AlternatingCech.Swap

/-!
# Changing the index set of an alternating Čech complex

Let `f` be a map from `κ` to `ι` and let `G` be a system of complexes on the finite subsets of `ι`,
such as the sections over the intersections of a cover.  If for each non-empty `s` the members
`f k` cover the intersection at `s`, that is if the augmentation of the system
`t ↦ G (s ∪ f t)` is a quasi-isomorphism, then the Čech complexes of `G` and of `t ↦ G (f t)` are
quasi-isomorphic, compatibly with the augmentations: both map to the iterated complex of
`(s, t) ↦ G (s ∪ f t)`.

## Main results

* `CategoryTheory.AlternatingCech.quasiIso_toIterated`: the map from the complex of `G`.
* `CategoryTheory.AlternatingCech.quasiIso_ofPullback`: the map from the complex on `κ`.
* `CategoryTheory.AlternatingCech.augmentation_toIterated`: the augmentations agree.
* `CategoryTheory.AlternatingCech.exists_homology_pullback_iso`: the isomorphism on cohomology.
-/

universe w w' v u

open CategoryTheory Limits

noncomputable section

namespace CategoryTheory.AlternatingCech

variable {ι : Type w} [LinearOrder ι] {κ : Type w'} [LinearOrder κ] {A : Type u} [Category.{v} A]
  [Abelian A] (f : κ → ι) (G : Finset ι ⥤ CochainComplex A ℤ)

section Swap

variable [Fintype ι] [Fintype κ] (K : Finset ι ⥤ Finset κ ⥤ CochainComplex A ℤ)

/-- The outer augmentation of the iterated complex, in degree `n`. -/
def outerAugHom (n : ℤ) : obj (K.obj ∅) (nonemptyFamily κ) n ⟶
    obj (K ⋙ totalFunctor (A := A) (isUpperFamily_nonemptyFamily κ)) (nonemptyFamily ι) n :=
  augHom (K ⋙ cech κ A) n

/-- The augmentation of the iterated complex, in degree `n`. -/
def doubleAugHom (n : ℤ) : ((K.obj ∅).obj ∅).X n ⟶
    obj (K ⋙ totalFunctor (A := A) (isUpperFamily_nonemptyFamily κ)) (nonemptyFamily ι) n :=
  augHom (K.obj ∅) n ≫ outerAugHom K n

lemma doubleAugHom_pairProj (n : ℤ) (s : Finset ι) (t : Finset κ) (q : ℤ)
    (hq : q + (s.card : ℤ) + t.card = n + 2) :
    doubleAugHom K n ≫
        pairProj (U := nonemptyFamily ι) K (isUpperFamily_nonemptyFamily κ) n s t q =
      if h : s.card = 1 ∧ t.card = 1 then
        (((K.obj ∅).obj ∅).XIsoOfEq (show n = q by omega)).hom ≫
          (FinsetComplex.trans (K.obj ∅) (Finset.empty_subset t)).f q ≫
            ((FinsetComplex.trans K (Finset.empty_subset s)).app t).f q
      else 0 := by
  have h₁ : outerAugHom K n ≫ outerProj (U := nonemptyFamily ι) K
      (isUpperFamily_nonemptyFamily κ) n s (q + t.card - 1) =
        augComp (K ⋙ cech κ A) n s (q + t.card - 1) := augHom_proj _ n s _
  rw [doubleAugHom, pairProj, Category.assoc, ← Category.assoc (outerAugHom K n), h₁]
  by_cases hs₁ : s.card = 1
  · obtain rfl : n = q + t.card - 1 := by omega
    rw [augComp_of_card_one _ hs₁]
    change augHom (K.obj ∅) (q + t.card - 1) ≫
      mapObj (nonemptyFamily κ) (FinsetComplex.trans K (Finset.empty_subset s)) (q + t.card - 1) ≫
        proj (K.obj s) (nonemptyFamily κ) (q + t.card - 1) t q = _
    rw [mapObj_proj, ← Category.assoc, augHom_proj]
    by_cases ht₁ : t.card = 1
    · rw [dif_pos ⟨hs₁, ht₁⟩, augComp, dif_pos ⟨ht₁, by omega⟩, Category.assoc]
    · rw [dif_neg fun h ↦ ht₁ h.2, augComp_eq_zero _ fun h ↦ ht₁ h.1, zero_comp]
  · rw [augComp_eq_zero _ fun h ↦ hs₁ h.1, dif_neg fun h ↦ hs₁ h.1]
    erw [zero_comp, comp_zero]

/-- **The exchange respects the augmentations.** -/
lemma augmentation_swapIso :
    augmentation (K.obj ∅) ≫ augmentation (K ⋙ cech κ A) ≫
        (swapIso K (isUpperFamily_nonemptyFamily ι) (isUpperFamily_nonemptyFamily κ)).hom =
      augmentation (K.flip.obj ∅) ≫ augmentation (K.flip ⋙ cech ι A) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  change doubleAugHom K n ≫ swapHom K
    (isUpperFamily_nonemptyFamily ι) (isUpperFamily_nonemptyFamily κ) n = doubleAugHom K.flip n
  refine hom_ext₂ K.flip (isUpperFamily_nonemptyFamily ι) fun t _ s _ q hq ↦ ?_
  rw [Category.assoc, swapHom_pairProj, Preadditive.comp_zsmul,
    doubleAugHom_pairProj K n s t q (by omega),
    doubleAugHom_pairProj K.flip n t s q hq]
  by_cases h : s.card = 1 ∧ t.card = 1
  · rw [dif_pos h, dif_pos h.symm, show swapSign s t = 1 by simp [swapSign, h.1], one_smul]
    refine congrArg (_ ≫ ·) ?_
    exact ((HomologicalComplex.comp_f _ _ q).symm.trans
      (congrArg (fun g : (K.obj ∅).obj ∅ ⟶ (K.obj s).obj t ↦ g.f q)
        (((FinsetComplex.trans K (Finset.empty_subset s)).naturality
          (homOfLE (Finset.empty_subset t)))))).trans (HomologicalComplex.comp_f _ _ q)
  · rw [dif_neg h, dif_neg fun h' ↦ h h'.symm, smul_zero]

end Swap

/-- The system of `G` at the images of the subsets of `κ`. -/
abbrev pullbackSystem : Finset κ ⥤ CochainComplex A ℤ :=
  (show Monotone (fun t : Finset κ ↦ t.image f) from
    fun _ _ h ↦ Finset.image_subset_image h).functor ⋙ G

/-- The system of `G` at the unions of a subset of `ι` and the image of one of `κ`. -/
def unionSystem : Finset ι ⥤ Finset κ ⥤ CochainComplex A ℤ where
  obj s :=
    (show Monotone (fun t : Finset κ ↦ s ∪ t.image f) from fun _ _ h ↦
      Finset.union_subset_union subset_rfl (Finset.image_subset_image h)).functor ⋙ G
  map {s s'} h :=
    { app := fun t ↦
        FinsetComplex.trans G (Finset.union_subset_union (leOfHom h) (subset_refl (t.image f)))
      naturality := fun t t' h' ↦
        (FinsetComplex.trans_comp G _ _).trans (FinsetComplex.trans_comp G _ _).symm }
  map_id s := by
    ext t : 2
    exact G.map_id _
  map_comp {s s' s''} h h' := by
    ext t : 2
    exact (FinsetComplex.trans_comp G _ _).symm

variable [Fintype ι] [Fintype κ]

/-- The value at `s` in the system of the unions at the empty set. -/
def toUnionEmpty (s : Finset ι) : G.obj s ⟶ ((unionSystem f G).obj s).obj ∅ :=
  FinsetComplex.trans G Finset.subset_union_left

/-- The value at the image of `t` in the system of the unions at the empty set. -/
def imageToUnionEmpty (t : Finset κ) :
    (pullbackSystem f G).obj t ⟶ ((unionSystem f G).flip.obj t).obj ∅ :=
  FinsetComplex.trans G Finset.subset_union_right

/-- From the value at `s` to the Čech complex of `t ↦ G (s ∪ f t)`. -/
def toUnion : G ⟶ unionSystem f G ⋙ cech κ A where
  app s := toUnionEmpty f G s ≫ augmentation ((unionSystem f G).obj s)
  naturality s s' h :=
    calc G.map h ≫ toUnionEmpty f G s' ≫ augmentation ((unionSystem f G).obj s')
        = toUnionEmpty f G s ≫ ((unionSystem f G).map h).app ∅ ≫
            augmentation ((unionSystem f G).obj s') := by
          rw [← Category.assoc, ← Category.assoc]
          exact congrArg (· ≫ augmentation _)
            ((FinsetComplex.trans_comp G _ _).trans (FinsetComplex.trans_comp G _ _).symm)
      _ = _ := by
          rw [← augmentation_naturality]
          exact (Category.assoc _ _ _).symm

/-- From the value at the image of `t` to the Čech complex of `s ↦ G (s ∪ f t)`. -/
def ofImage : pullbackSystem f G ⟶ (unionSystem f G).flip ⋙ cech ι A where
  app t := imageToUnionEmpty f G t ≫ augmentation ((unionSystem f G).flip.obj t)
  naturality t t' h :=
    calc (pullbackSystem f G).map h ≫ imageToUnionEmpty f G t' ≫
          augmentation ((unionSystem f G).flip.obj t')
        = imageToUnionEmpty f G t ≫ ((unionSystem f G).flip.map h).app ∅ ≫
            augmentation ((unionSystem f G).flip.obj t') := by
          rw [← Category.assoc, ← Category.assoc]
          exact congrArg (· ≫ augmentation _)
            ((FinsetComplex.trans_comp G _ _).trans (FinsetComplex.trans_comp G _ _).symm)
      _ = _ := by
          rw [← augmentation_naturality]
          exact (Category.assoc _ _ _).symm

/-- The Čech complex of `G` maps to the iterated one. -/
abbrev toIterated : (cech ι A).obj G ⟶ (cech ι A).obj (unionSystem f G ⋙ cech κ A) :=
  (cech ι A).map (toUnion f G)

/-- The Čech complex at the images maps to the iterated one. -/
abbrev ofPullback :
    (cech κ A).obj (pullbackSystem f G) ⟶ (cech ι A).obj (unionSystem f G ⋙ cech κ A) :=
  (cech κ A).map (ofImage f G) ≫
    (swapIso (unionSystem f G) (isUpperFamily_nonemptyFamily ι)
      (isUpperFamily_nonemptyFamily κ)).inv

omit [Fintype ι] [Fintype κ] [LinearOrder κ] [LinearOrder ι] in
private lemma isIso_trans {s t : Finset ι} (h : s ⊆ t) (h' : t ⊆ s) :
    IsIso (FinsetComplex.trans G h) :=
  have : IsIso (homOfLE h : s ⟶ t) := ⟨homOfLE h', rfl, rfl⟩
  Functor.map_isIso G _

/-- **The complex of `G` computes the iterated one** if the members `f k` cover every
intersection. -/
theorem quasiIso_toIterated
    (h : ∀ s : Finset ι, s.Nonempty → QuasiIso (augmentation ((unionSystem f G).obj s))) :
    QuasiIso (toIterated f G) := by
  refine quasiIso_mapTotal (isUpperFamily_nonemptyFamily ι) _ fun s hs ↦ ?_
  have := h s (mem_nonemptyFamily.1 hs)
  have : IsIso (toUnionEmpty f G s) := isIso_trans G _ (by simp)
  change QuasiIso (toUnionEmpty f G s ≫ augmentation ((unionSystem f G).obj s))
  infer_instance

/-- **The complex on `κ` computes the iterated one**, as a member of the cover at `t` contains the
intersection at `f t`. -/
theorem quasiIso_ofPullback : QuasiIso (ofPullback f G) := by
  have : QuasiIso ((cech κ A).map (ofImage f G)) := by
    refine quasiIso_mapTotal (isUpperFamily_nonemptyFamily κ) _ fun t ht ↦ ?_
    obtain ⟨k, hk⟩ := mem_nonemptyFamily.1 ht
    have hk' : f k ∈ t.image f := Finset.mem_image_of_mem f hk
    have : QuasiIso (augmentation ((unionSystem f G).flip.obj t)) :=
      quasiIso_augmentation _ (f k) fun s _ ↦ by
        have : IsIso (FinsetComplex.trans ((unionSystem f G).flip.obj t)
            (Finset.subset_insert (f k) s)) :=
          isIso_trans G (s := s ∪ t.image f) _ (Finset.union_subset
            (Finset.insert_subset (Finset.mem_union_right _ hk') Finset.subset_union_left)
            Finset.subset_union_right)
        infer_instance
    have : IsIso (imageToUnionEmpty f G t) := isIso_trans G _ (by simp)
    change QuasiIso (imageToUnionEmpty f G t ≫ augmentation ((unionSystem f G).flip.obj t))
    infer_instance
  infer_instance

/-- **The augmentations agree in the iterated complex.** -/
theorem augmentation_toIterated :
    augmentation G ≫ toIterated f G =
      FinsetComplex.trans G (Finset.empty_subset _) ≫ augmentation (pullbackSystem f G) ≫
        ofPullback f G := by
  rw [← Category.assoc (augmentation (pullbackSystem f G)), augmentation_naturality,
    augmentation_naturality]
  change (toUnionEmpty f G ∅ ≫ augmentation ((unionSystem f G).obj ∅)) ≫ _ =
    _ ≫ ((imageToUnionEmpty f G ∅ ≫ augmentation ((unionSystem f G).flip.obj ∅)) ≫ _) ≫ _
  simp only [Category.assoc]
  rw [← reassoc_of% augmentation_swapIso (unionSystem f G), Iso.hom_inv_id,
    Category.comp_id, ← Category.assoc (FinsetComplex.trans G _)]
  exact congrArg (· ≫ _) (FinsetComplex.trans_comp G _ _).symm

/-- **Change of index.** The cohomology of the two complexes is the same, compatibly with the
augmentations. -/
theorem exists_homology_pullback_iso
    (h : ∀ s : Finset ι, s.Nonempty → QuasiIso (augmentation ((unionSystem f G).obj s))) (n : ℤ) :
    ∃ e : ((cech ι A).obj G).homology n ≅ ((cech κ A).obj (pullbackSystem f G)).homology n,
      HomologicalComplex.homologyMap (augmentation G) n ≫ e.hom =
        HomologicalComplex.homologyMap
          (FinsetComplex.trans G (Finset.empty_subset _) ≫ augmentation (pullbackSystem f G))
          n := by
  have := quasiIso_toIterated f G h
  have := quasiIso_ofPullback f G
  refine ⟨isoOfQuasiIsoAt (toIterated f G) n ≪≫ (isoOfQuasiIsoAt (ofPullback f G) n).symm, ?_⟩
  rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, Iso.comp_inv_eq, isoOfQuasiIsoAt_hom,
    isoOfQuasiIsoAt_hom, ← HomologicalComplex.homologyMap_comp,
    ← HomologicalComplex.homologyMap_comp, augmentation_toIterated, Category.assoc]

end CategoryTheory.AlternatingCech
