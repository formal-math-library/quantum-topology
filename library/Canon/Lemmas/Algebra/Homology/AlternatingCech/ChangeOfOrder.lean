/-
Alternating Čech complexes along a bijection of the index sets.
-/
import Canon.Lemmas.Algebra.Homology.AlternatingCech.ChangeOfIndex
import Canon.Lemmas.Algebra.Homology.AlternatingCech.Complexes
import Canon.Lemmas.Algebra.Homology.DerivedCategory.Descend

/-!
# Alternating Čech complexes and the order of the index set

For a bijection `e` of finite linearly ordered index sets, which need not respect the orders, the
Čech complexes of a system `G` and of `t ↦ G (e t)` are joined by quasi-isomorphisms natural in
`G`.  So the functors that they induce on derived categories are isomorphic; with `e` the identity
this is the independence of the order.

## Main results

* `CategoryTheory.AlternatingCech.descendEquivIso`
-/

universe w w' v v' u u'

open CategoryTheory Limits

noncomputable section

namespace CategoryTheory.AlternatingCech

variable {ι : Type w} {κ : Type w'} [o : LinearOrder ι] [o' : LinearOrder κ] [Fintype ι]
  [Fintype κ] {A : Type u} [Category.{v} A] [Abelian A] (e : κ ≃ ι)

/-- The systems of unions, as a functor of the system. -/
def unionFunctor (f : κ → ι) :
    (Finset ι ⥤ CochainComplex A ℤ) ⥤ Finset ι ⥤ Finset κ ⥤ CochainComplex A ℤ where
  obj G := unionSystem f G
  map α :=
    { app := fun s =>
        { app := fun t => α.app (s ∪ t.image f), naturality := fun _ _ _ => α.naturality _ }
      naturality := fun _ _ _ => by ext t : 2; exact α.naturality _ }

/-- The iterated complex, as a functor of the system. -/
abbrev iteratedFunctor (f : κ → ι) :
    (Finset ι ⥤ CochainComplex A ℤ) ⥤ CochainComplex A ℤ :=
  unionFunctor f ⋙ (Functor.whiskeringRight _ _ _).obj (cech κ A) ⋙ cech ι A

/-- The systems at the images, as a functor of the system. -/
abbrev pullbackFunctor (f : κ → ι) :
    (Finset ι ⥤ CochainComplex A ℤ) ⥤ Finset κ ⥤ CochainComplex A ℤ :=
  (Functor.whiskeringLeft _ _ _).obj
    (show Monotone (fun t : Finset κ ↦ t.image f) from
      fun _ _ h ↦ Finset.image_subset_image h).functor

/-- The maps to the iterated complexes are natural. -/
def toIteratedNatTrans (f : κ → ι) : cech ι A ⟶ iteratedFunctor f where
  app G := toIterated f G
  naturality G G' α := by
    refine ((cech ι A).map_comp _ _).symm.trans
      ((congrArg (cech ι A).map ?_).trans ((cech ι A).map_comp _ _))
    ext s : 2
    change α.app s ≫ toUnionEmpty f G' s ≫ augmentation ((unionSystem f G').obj s) =
      (toUnionEmpty f G s ≫ augmentation ((unionSystem f G).obj s)) ≫
        (cech κ A).map (((unionFunctor f).map α).app s)
    refine Eq.trans ?_ ((congrArg (toUnionEmpty f G s ≫ ·) (augmentation_naturality
      (((unionFunctor f).map α).app s))).symm.trans (Category.assoc _ _ _).symm)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (α.naturality _).symm).trans (Category.assoc _ _ _))

/-- The maps from the complexes at the images are natural. -/
def ofPullbackNatTrans (f : κ → ι) : pullbackFunctor f ⋙ cech κ A ⟶ iteratedFunctor f where
  app G := ofPullback f G
  naturality G G' α := by
    have h := swapIso_naturality (isUpperFamily_nonemptyFamily ι) (isUpperFamily_nonemptyFamily κ)
      ((unionFunctor f).map α)
    rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv] at h
    refine Eq.trans ?_ ((congrArg ((cech κ A).map (ofImage f G) ≫ ·) h).symm.trans
      (Category.assoc _ _ _).symm)
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine congrArg (· ≫ _) ?_
    refine ((cech κ A).map_comp _ _).symm.trans
      ((congrArg (cech κ A).map ?_).trans ((cech κ A).map_comp _ _))
    ext t : 2
    change α.app (t.image f) ≫ imageToUnionEmpty f G' t ≫
        augmentation ((unionSystem f G').flip.obj t) =
      (imageToUnionEmpty f G t ≫ augmentation ((unionSystem f G).flip.obj t)) ≫
        (cech ι A).map (((flipFunctor _ _ _).map ((unionFunctor f).map α)).app t)
    refine Eq.trans ?_ ((congrArg (imageToUnionEmpty f G t ≫ ·) (augmentation_naturality
      (((flipFunctor _ _ _).map ((unionFunctor f).map α)).app t))).symm.trans
      (Category.assoc _ _ _).symm)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (α.naturality _).symm).trans (Category.assoc _ _ _))

omit [Fintype ι] in
/-- A bijection covers every intersection. -/
theorem quasiIso_augmentation_unionSystem (G : Finset ι ⥤ CochainComplex A ℤ) (s : Finset ι)
    (hs : s.Nonempty) : QuasiIso (augmentation ((unionSystem e G).obj s)) := by
  obtain ⟨i, hi⟩ := hs
  refine quasiIso_augmentation _ (e.symm i) fun t _ ↦ ?_
  have h : IsIso (homOfLE (Finset.union_subset_union (subset_refl s)
      (Finset.image_subset_image (Finset.subset_insert (e.symm i) t))) :
        s ∪ t.image e ⟶ s ∪ (insert (e.symm i) t).image e) :=
    ⟨homOfLE (Finset.union_subset Finset.subset_union_left (by
      rw [Finset.image_insert, Equiv.apply_symm_apply]
      exact Finset.insert_subset (Finset.mem_union_left _ hi) Finset.subset_union_right)),
      rfl, rfl⟩
  exact inferInstanceAs (QuasiIso (G.map (homOfLE (Finset.union_subset_union (subset_refl s)
    (Finset.image_subset_image (Finset.subset_insert (e.symm i) t))))))

variable {E : Type u'} [Category.{v'} E] [Abelian E] [HasDerivedCategory E] [HasDerivedCategory A]
  (S : CochainComplex E ℤ ⥤ Finset ι ⥤ CochainComplex A ℤ)
  [CochainComplex.MapsQuasiIsos (S ⋙ cech ι A)]
  [CochainComplex.MapsQuasiIsos (S ⋙ pullbackFunctor e ⋙ cech κ A)]

/-- **Independence of the order**: along a bijection of the index sets the Čech functors induce
isomorphic functors of derived categories. -/
def descendEquivIso : CochainComplex.descend (S ⋙ cech ι A) ≅
    CochainComplex.descend (S ⋙ pullbackFunctor e ⋙ cech κ A) :=
  have hto : ∀ K, QuasiIso ((Functor.whiskerLeft S (toIteratedNatTrans e)).app K) :=
    fun K ↦ quasiIso_toIterated e _ (quasiIso_augmentation_unionSystem e _)
  have hof : ∀ K, QuasiIso ((Functor.whiskerLeft S (ofPullbackNatTrans e)).app K) :=
    fun K ↦ quasiIso_ofPullback e _
  have : CochainComplex.MapsQuasiIsos (S ⋙ iteratedFunctor e) :=
    ⟨fun {K L} f _ ↦ by
      have := CochainComplex.MapsQuasiIsos.quasiIso_map (F := S ⋙ cech ι A) f
      have := hto K
      have := hto L
      have h := (Functor.whiskerLeft S (toIteratedNatTrans e)).naturality f
      have : QuasiIso ((Functor.whiskerLeft S (toIteratedNatTrans e)).app K ≫
          (S ⋙ iteratedFunctor e).map f) := h ▸ inferInstance
      exact quasiIso_of_comp_left ((Functor.whiskerLeft S (toIteratedNatTrans e)).app K) _⟩
  CochainComplex.descendIsoOfQuasiIso (Functor.whiskerLeft S (toIteratedNatTrans e)) hto ≪≫
    (CochainComplex.descendIsoOfQuasiIso (Functor.whiskerLeft S (ofPullbackNatTrans e)) hof).symm

end CategoryTheory.AlternatingCech

end
