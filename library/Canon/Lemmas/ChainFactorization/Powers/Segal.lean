import Canon.Lemmas.ChainFactorization.Powers.Basic
import Canon.Lemmas.InfinityCat.CoCartesianSectionsRestriction
import Canon.Lemmas.InfinityCat.Segal.FamilySegal
import Canon.Lemmas.InfinityCat.SpanDiagram.PositionStar

/-!
# Powers of symmetric monoidal infinity-categories are symmetric monoidal

A functor of pointed finite sets preserves partitions if it sends the `ρ^i` to an inert partition.
For a symmetric monoidal `q` coCartesian sections over the images of the stars of the `ρ^i` then
extend from the leaves at every vertex of the parameters, and hence along all of them: the power
of `q` along a family of such functors satisfies the Segal condition (Lurie, *Higher algebra*,
2.2.5.3 and 2.1.3.4).  Smash products with a fixed set on either side and the identity preserve
partitions.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.isSymmetricMonoidal_of_isStablyExtendable`
* `FieldTheoryResults.DefectTriple.PreservesPartitions`, `IsPartitionFamily`
* `FieldTheoryResults.DefectTriple.isSymmetricMonoidal_powers`
* `FieldTheoryResults.DefectTriple.isPartitionFamily_smashProj`, `isPartitionFamily_braiding_smashProj`,
  `isPartitionFamily_snd`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat ChainFactorization
open CategoryTheory.Prod

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- A coCartesian fibration over pointed finite sets in which coCartesian sections over the stars
of the `ρ^i` extend from the leaves is symmetric monoidal. -/
theorem isSymmetricMonoidal_of_isStablyExtendable {X : SSet.{u}} {p : X ⟶ NFin.{u}}
    (hp : IsCoCartesianFibration p)
    (h : ∀ n, IsStablyExtendable p (Star.points Star.leaf) Set.univ (Star.rhoMap.{u} n)) :
    IsSymmetricMonoidal p := by
  refine ⟨hp, fun n => ?_⟩
  let w := Star.rhoMap.{u} n
  have hl := Star.trivialFibrations_evalLeaves_of_isStablyExtendable hp.1 (h n)
  have hc := Star.trivialFibrations_evalVertex_centre (w := w) hp
  have := hp.1
  let s := trivialFibrationSection hc
  have hs : s ≫ Star.evalVertex p w (Star.centre n) = 𝟙 _ := trivialFibrationSection_comp hc
  let F₀ (i : Fin n) := s ≫ Star.evalVertex p w (Star.leaf i)
  have hF₀ : ∀ i, IsAssociatedFunctor p ((Star.rayEdge i).map w) (F₀ i) := fun i => by
    refine ⟨Star.alongRay (Star.family s) i,
      ⟨?_, Star.isCoCartesianEdge_component_family s i⟩, ?_, ?_⟩
    · rw [Category.assoc, Star.family_comp, lift_fst_assoc, Category.assoc]
      congr 1
    · rw [Star.ι₀_alongRay, ← Star.comp_evalVertex_ι, reassoc_of% hs]
    · rw [Star.ι₁_alongRay, ← Star.comp_evalVertex_ι, Category.assoc]
  have hE₀ : IsEquivalence (Pi.lift F₀) := by
    have e : s ≫ Star.evalLeaves p w = Pi.lift F₀ :=
      Pi.hom_ext _ _ fun i => by rw [Star.evalLeaves, Category.assoc, Pi.lift_π, Pi.lift_π]
    exact e ▸ isEquivalence_spanMap hc hl
  clear_value F₀
  revert F₀
  suffices H : ∀ {v : NFin.{u} _⦋0⦌} {c : Fin n → NFin.{u} _⦋0⦌} (e : ∀ i, Edge v (c i))
      (F₀ : ∀ i, (fibre p v : SSet.{u}) ⟶ fibre p (c i)),
      v = NFin.pt n → (∀ i, c i = NFin.pt 1) → (∀ i, (e i).edge = (NFin.rho n i).edge) →
      (∀ i, IsAssociatedFunctor p (e i) (F₀ i)) → IsEquivalence (Pi.lift F₀) →
      ∃ F : Fin n → ((fibre p (NFin.pt n) : SSet.{u}) ⟶ fibre p (NFin.pt 1)),
        (∀ i, IsAssociatedFunctor p (NFin.rho n i) (F i)) ∧ IsEquivalence (Pi.lift F) by
    intro F₀ hF₀ hE₀
    exact H _ F₀ (Star.rhoMap_centre n) Star.rhoMap_leaf Star.rhoMap_rayEdge hF₀ hE₀
  intro v c e F₀ hv hc' he h₁ h₂
  subst hv
  obtain rfl : c = fun _ => NFin.pt 1 := funext hc'
  obtain rfl : e = NFin.rho n := funext fun i => Edge.ext (he i)
  exact ⟨F₀, h₁, h₂⟩

variable {O V : SSet.{u}} {q : V ⟶ NFin.{u}} {β : O ⊗ NFin.{u} ⟶ NFin.{u}}

/-- A functor of pointed finite sets that sends the `ρ^i` to an inert partition. -/
def PreservesPartitions (Φ : FinPtd.{u} ⥤ FinPtd.{u}) : Prop :=
  ∀ n, (∀ i, FinPtd.IsInert (Φ.map (FinPtd.rho.{u} n i))) ∧
    ∀ z : Fin (Φ.obj (FinPtd.of n)).card, ∃! i, Φ.map (FinPtd.rho.{u} n i) z ≠ none

/-- A family of endofunctors of pointed finite sets which at every parameter preserves
partitions. -/
def IsPartitionFamily (β : O ⊗ NFin.{u} ⟶ NFin.{u}) : Prop :=
  ∀ o : O _⦋0⦌, ∃ Φ : FinPtd.{u} ⥤ FinPtd.{u}, PreservesPartitions Φ ∧
    lift (SSet.const o) (𝟙 NFin.{u}) ≫ β = nerveMap Φ

/-- The stars of the `ρ^i` sent by `β`. -/
def powerStar (β : O ⊗ NFin.{u} ⟶ NFin.{u}) (n : ℕ) : Star.{u} n ⊗ O ⟶ NFin.{u} :=
  lift (snd _ _) (fst _ _ ≫ Star.rhoMap n) ≫ β

/-- Coordinatewise, coCartesian sections over the image of a star extend from the leaves. -/
theorem isStablyExtendable_star_map (hq : IsSymmetricMonoidal q) {Φ : FinPtd.{u} ⥤ FinPtd.{u}}
    (hΦ : PreservesPartitions Φ) (n : ℕ) :
    IsStablyExtendable q (Star.points Star.leaf) Set.univ (Star.rhoMap.{u} n ≫ nerveMap Φ) := by
  obtain ⟨F, hF, hE⟩ := hq.exists_partition
    (k := fun _ : Fin n => (Φ.obj (FinPtd.of.{u} 1)).card)
    (α := fun i => Φ.map (FinPtd.rho.{u} n i)) (hΦ n).1 (hΦ n).2
    (fun i => (Star.rayEdge i).map (Star.rhoMap.{u} n ≫ nerveMap Φ))
    (ComposableArrows.ext₀ rfl) (fun i => ComposableArrows.ext₀ rfl) fun i => by
      refine ComposableArrows.ext₁ rfl rfl ?_
      refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      change Φ.map ((WidePushoutShape.wideSpan (FinPtd.of.{u} n) (fun _ => FinPtd.of 1)
        (fun j : ULift.{u} (Fin n) => FinPtd.rho.{u} n j.down)).map
          ((Star.rayEdge i).edge : ComposableArrows _ 1).hom) = _
      rw [Subsingleton.elim ((Star.rayEdge i).edge : ComposableArrows _ 1).hom
        (WidePushoutShape.Hom.init (⟨i⟩ : ULift.{u} (Fin n)))]
      rfl
  exact Star.isStablyExtendable_leaves hq.isCoCartesianFibration F hF hE

/-- At every vertex coCartesian sections over the images of the stars extend from the leaves. -/
theorem isStablyExtendable_powerStar (hq : IsSymmetricMonoidal q) (hβ : IsPartitionFamily β)
    (n : ℕ) (o : O _⦋0⦌) :
    IsStablyExtendable q (Star.points Star.leaf) Set.univ
      (lift (𝟙 _) (SSet.const o) ≫ powerStar β n) := by
  obtain ⟨Φ, hΦ, ho⟩ := hβ o
  have h : lift (𝟙 _) (SSet.const o) ≫ powerStar β n = Star.rhoMap n ≫ nerveMap Φ := by
    have e : Star.rhoMap n ≫ lift (SSet.const o) (𝟙 NFin.{u}) ≫ β =
        lift (SSet.const o) (Star.rhoMap n) ≫ β := by
      rw [comp_lift_assoc, comp_const, Category.comp_id]
    refine Eq.trans ?_ (congrArg (Star.rhoMap n ≫ ·) ho)
    rw [powerStar, comp_lift_assoc, lift_snd, lift_fst_assoc, Category.id_comp]
    exact e.symm
  exact h ▸ isStablyExtendable_star_map hq hΦ n

/-- Coordinates read on the parameters. -/
def swapParameters (O L T : SSet.{u}) : L ⊗ (O ⊗ T) ⟶ O ⊗ (L ⊗ T) :=
  lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))

/-- CoCartesian sections of the power over the stars of the `ρ^i` extend from the leaves. -/
theorem isStablyExtendable_powers [Quasicategory O] (hq : IsSymmetricMonoidal q)
    (hβ : IsPartitionFamily β) (n : ℕ) :
    IsStablyExtendable (powers.proj q β) (Star.points Star.leaf) Set.univ (Star.rhoMap.{u} n) := by
  have hc := hq.isCoCartesianFibration
  have := hc.1
  have hr := rlp_coCartesianSectionsRestrict (K := Star.points (Star.leaf.{u} (n := n)))
    (g := powerStar β n) hc fun o => isStablyExtendable_powerStar hq hβ n o
  intro T T' f hf hfM
  let K := Star.points (Star.leaf.{u} (n := n))
  let g := powerStar β n
  have hlift : ∀ {A : SSet.{u}} (k : A ⟶ (K.unionProd T' : SSet.{u})),
      (O ◁ k ≫ O ◁ f ≫ powers.eval q β) ≫ q =
        O ◁ (k ≫ (K.unionProd T').ι ≫ fst _ _) ≫ O ◁ Star.rhoMap n ≫ β := fun k => by
    rw [Category.assoc, Category.assoc, powers.eval_comp,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      Category.assoc, hf, ← MonoidalCategory.whiskerLeft_comp_assoc]
    simp only [Category.assoc]
    rfl
  -- the part over `T'` as sections over the whole star
  let a₀ : Star.{u} n ⊗ (O ⊗ (T' : SSet.{u})) ⟶ V :=
    swapParameters O _ _ ≫ O ◁ Subcomplex.unionProd.ι₁ K T' ≫ O ◁ f ≫ powers.eval q β
  obtain ⟨a, ha, hac⟩ := exists_hom_coCartesianFamilies (g := g) a₀ (fst O (T' : SSet.{u}))
    (by
      rw [Category.assoc, hlift (Subcomplex.unionProd.ι₁ K T'),
        Subcomplex.unionProd.ι₁_ι_assoc]
      ext d x
      rfl)
    (fun e ⟨o, t⟩ => by
      have h := (isCoCartesianEdge_powers_iff hc _).1
        (hfM ((Subcomplex.unionProd.ι₁ K T').app _ (e, (T' : SSet.{u}).σ 0 t))
          (Or.inl ⟨Set.mem_univ _, t.1, rfl⟩)) o
      exact h)
  -- the values at the leaves
  let b₀ : (K : SSet.{u}) ⊗ (O ⊗ T) ⟶ V :=
    swapParameters O _ _ ≫ O ◁ Subcomplex.unionProd.ι₂ K T' ≫ O ◁ f ≫ powers.eval q β
  obtain ⟨b, hb, hbc⟩ := exists_hom_coCartesianFamilies (g := K.ι ▷ O ≫ g) b₀ (fst O T)
    (by
      rw [Category.assoc, hlift (Subcomplex.unionProd.ι₂ K T'),
        Subcomplex.unionProd.ι₂_ι_assoc]
      ext d x
      rfl)
    (fun e ⟨o, t⟩ => by
      have h := (isCoCartesianEdge_powers_iff hc _).1
        (hfM ((Subcomplex.unionProd.ι₂ K T').app _ (e, T.σ 0 t))
          (Or.inl ⟨Set.mem_univ _, t, rfl⟩)) o
      exact h)
  have w : a ≫ coCartesianSectionsRestrict q g K.ι = (O ◁ T'.ι) ≫ b := by
    refine coCartesianFamilies_hom_ext ?_ ?_
    · rw [uncurry_comp_coCartesianSectionsRestrict, ha, Category.assoc,
        MonoidalClosed.uncurry_natural_left, hb]
      ext d ⟨k, o, t⟩
      rfl
    · exact ((Category.assoc _ _ _).trans ((congrArg (a ≫ ·)
          (coCartesianSectionsRestrict_proj q g K.ι)).trans hac)).trans
        ((whiskerLeft_fst O T'.ι).symm.trans ((congrArg ((O ◁ T'.ι) ≫ ·) hbc).symm.trans
          (Category.assoc _ _ _).symm))
  have sq : CommSq a (O ◁ T'.ι) (coCartesianSectionsRestrict q g K.ι) b := ⟨w⟩
  have : Mono (O ◁ T'.ι) := (NatTrans.mono_iff_mono_app _).2 fun Δ =>
    (mono_iff_injective _).2 fun x y h => Prod.ext (congrArg Prod.fst h :)
      (Subtype.ext (congrArg Prod.snd h :))
  have := hr (O ◁ T'.ι) (MorphismProperty.monomorphisms.infer_property _)
  obtain ⟨G, hG, hG₁, hG₂, hGe⟩ : ∃ G : Star.{u} n ⊗ (O ⊗ T) ⟶ V,
      G ≫ q = Star.{u} n ◁ fst O T ≫ g ∧ Star.{u} n ◁ (O ◁ T'.ι) ≫ G = a₀ ∧
        K.ι ▷ (O ⊗ T) ≫ G = b₀ ∧
          ∀ e z, IsCoCartesianEdge q (G.app _ (e, (O ⊗ T).σ 0 z)) := by
    refine ⟨MonoidalClosed.uncurry (sq.lift ≫ (coCartesianSections q g).ι ≫ fst _ _), ?_, ?_, ?_,
      fun e z => ?_⟩
    · rw [uncurry_coCartesianFamilies_comp]
      congr 2
      have e : sq.lift ≫ coCartesianSectionsProj q g = fst O T := by
        rw [← coCartesianSectionsRestrict_proj q g K.ι, ← Category.assoc, sq.fac_right]
        exact hbc
      exact e
    · rw [← MonoidalClosed.uncurry_natural_left, ← Category.assoc, sq.fac_left, ha]
    · rw [← uncurry_comp_coCartesianSectionsRestrict, sq.fac_right, hb]
    · rw [MonoidalClosed.uncurry_natural_left]
      change IsCoCartesianEdge q ((familiesMap q g).app _ (e, sq.lift.app _ ((O ⊗ T).σ 0 z)))
      rw [σ_naturality_apply]
      exact isCoCartesianEdge_familiesMap e _
  obtain ⟨F, hFp, hFv⟩ := exists_powers_hom q β (fst _ _ ≫ Star.rhoMap n)
    (swapParameters (Star.{u} n) O T ≫ G) (by rw [Category.assoc, hG]; ext d x; rfl)
  have key : O ◁ ((K.unionProd T').ι ≫ F) ≫ powers.eval q β = O ◁ f ≫ powers.eval q β := by
    rw [MonoidalCategory.whiskerLeft_comp_assoc, hFv]
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨o, ⟨⟨s, t⟩, hst⟩⟩ => ?_
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hst with ht | hs
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app hG₁ d)
        ((s, (o, ⟨t, ht⟩)) : (Star.{u} n ⊗ (O ⊗ (T' : SSet.{u}))).obj d)
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app hG₂ d)
        ((⟨s, hs⟩, (o, t)) : ((K : SSet.{u}) ⊗ (O ⊗ T)).obj d)
  refine ⟨F, powers_hom_ext
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hFp).trans hf.symm)) key, hFp, ?_⟩
  · rintro ⟨e, t⟩ (⟨-, y, hy⟩ | h)
    · refine isCoCartesianEdge_powers hc fun o => ?_
      obtain rfl : t = T.σ 0 y := hy
      refine (congrArg (IsCoCartesianEdge q) (ConcreteCategory.congr_hom
        (NatTrans.congr_app hFv _) ((O.σ 0 o, (e, T.σ 0 y)) :
          (O ⊗ (Star.{u} n ⊗ T)) _⦋1⦌))).mpr ?_
      exact hGe e (o, y)
    · exact absurd h.1 (Set.notMem_empty _)

/-- **The power of a symmetric monoidal infinity-category is symmetric monoidal.** -/
theorem isSymmetricMonoidal_powers [Quasicategory O] (hq : IsSymmetricMonoidal q)
    (hβ : IsPartitionFamily β) : IsSymmetricMonoidal (powers.proj q β) :=
  isSymmetricMonoidal_of_isStablyExtendable
    (isCoCartesianFibration_powers hq.isCoCartesianFibration) (isStablyExtendable_powers hq hβ)

/-- The projection `ρ^i` smashed with a set on the left, at a point. -/
theorem sectR_map_rho_apply (A : FinPtd.{u}) (n : ℕ) (i j : Fin n) (x : Fin A.card) :
    (Prod.sectR A FinPtd.{u} ⋙ FinPtd.smash.{u}).map (FinPtd.rho.{u} n i)
        (finProdFinEquiv (x, j) : Fin (A.card * n)) =
      if j = i then some (finProdFinEquiv (x, (0 : Fin 1)) : Fin (A.card * 1)) else none := by
  change (some (finProdFinEquiv.symm (finProdFinEquiv (x, j))).1).bind (fun x' =>
    (FinPtd.rho.{u} n i (finProdFinEquiv.symm (finProdFinEquiv (x, j))).2).map fun y =>
      finProdFinEquiv (x', y)) = _
  rw [Equiv.symm_apply_apply, Option.bind_some]
  by_cases h : j = i <;> simp [FinPtd.rho, h]

/-- A smash product with a pointed finite set on the left preserves partitions. -/
theorem preservesPartitions_sectR (A : FinPtd.{u}) :
    PreservesPartitions (Prod.sectR A FinPtd.{u} ⋙ FinPtd.smash.{u}) := fun n => by
  refine ⟨fun i (z : Fin (A.card * 1)) => ?_, fun (z : Fin (A.card * n)) => ?_⟩
  · obtain ⟨⟨x, y⟩, rfl⟩ := finProdFinEquiv.surjective z
    obtain rfl : y = 0 := Subsingleton.elim _ _
    refine ⟨(finProdFinEquiv (x, i) : Fin (A.card * n)),
      (sectR_map_rho_apply A n i i x).trans (if_pos rfl), ?_⟩
    intro (w : Fin (A.card * n)) hw
    obtain ⟨⟨x', j⟩, rfl⟩ := finProdFinEquiv.surjective w
    rw [sectR_map_rho_apply] at hw
    by_cases hj : j = i
    · rw [if_pos hj] at hw
      rw [(Prod.mk.inj (finProdFinEquiv.injective (Option.some.inj hw))).1, hj]
    · rw [if_neg hj] at hw
      exact absurd hw nofun
  · obtain ⟨⟨x, j⟩, rfl⟩ := finProdFinEquiv.surjective z
    refine ⟨j, fun h => ?_, fun i hi => ?_⟩
    · rw [sectR_map_rho_apply, if_pos rfl] at h
      exact Option.some_ne_none _ h
    · by_contra hne
      exact hi ((sectR_map_rho_apply A n i j x).trans (if_neg (Ne.symm hne)))

/-- The projection `ρ^i` smashed with a set on the right, at a point. -/
theorem sectL_map_rho_apply (A : FinPtd.{u}) (n : ℕ) (i j : Fin n) (x : Fin A.card) :
    (Prod.sectL FinPtd.{u} A ⋙ FinPtd.smash.{u}).map (FinPtd.rho.{u} n i)
        (finProdFinEquiv (j, x) : Fin (n * A.card)) =
      if j = i then some (finProdFinEquiv ((0 : Fin 1), x) : Fin (1 * A.card)) else none := by
  change (FinPtd.rho.{u} n i (finProdFinEquiv.symm (finProdFinEquiv (j, x))).1).bind (fun y =>
    (some (finProdFinEquiv.symm (finProdFinEquiv (j, x))).2).map fun x' =>
      finProdFinEquiv (y, x')) = _
  rw [Equiv.symm_apply_apply]
  by_cases h : j = i <;> simp [FinPtd.rho, h]

/-- A smash product with a pointed finite set on the right preserves partitions. -/
theorem preservesPartitions_sectL (A : FinPtd.{u}) :
    PreservesPartitions (Prod.sectL FinPtd.{u} A ⋙ FinPtd.smash.{u}) := fun n => by
  refine ⟨fun i (z : Fin (1 * A.card)) => ?_, fun (z : Fin (n * A.card)) => ?_⟩
  · obtain ⟨⟨y, x⟩, rfl⟩ := finProdFinEquiv.surjective z
    obtain rfl : y = 0 := Subsingleton.elim _ _
    refine ⟨(finProdFinEquiv (i, x) : Fin (n * A.card)),
      (sectL_map_rho_apply A n i i x).trans (if_pos rfl), ?_⟩
    intro (w : Fin (n * A.card)) hw
    obtain ⟨⟨j, x'⟩, rfl⟩ := finProdFinEquiv.surjective w
    rw [sectL_map_rho_apply] at hw
    by_cases hj : j = i
    · rw [if_pos hj] at hw
      rw [(Prod.mk.inj (finProdFinEquiv.injective (Option.some.inj hw))).2, hj]
    · rw [if_neg hj] at hw
      exact absurd hw nofun
  · obtain ⟨⟨j, x⟩, rfl⟩ := finProdFinEquiv.surjective z
    refine ⟨j, fun h => ?_, fun i hi => ?_⟩
    · rw [sectL_map_rho_apply, if_pos rfl] at h
      exact Option.some_ne_none _ h
    · by_contra hne
      exact hi ((sectL_map_rho_apply A n i j x).trans (if_neg (Ne.symm hne)))

/-- The identity preserves partitions. -/
theorem preservesPartitions_id : PreservesPartitions (𝟭 FinPtd.{u}) := fun n => by
  have h : ∀ i j : Fin n, FinPtd.rho.{u} n i j ≠ none ↔ j = i := fun i j => by
    by_cases hj : j = i <;> simp [FinPtd.rho, hj]
  refine ⟨fun i (z : Fin 1) => ⟨i, ?_, fun (j : Fin n) hj => (h i j).1 ?_⟩,
    fun (z : Fin n) => ⟨z, (h z z).2 rfl, fun i hi => ((h i z).1 hi).symm⟩⟩
  · exact (if_pos rfl).trans (congrArg some (Subsingleton.elim _ _))
  · exact fun e => Option.some_ne_none z (Eq.trans (Eq.symm hj) e)

/-- A constant on the simplices of nerves. -/
theorem app_const_eq (o : O _⦋0⦌) (r : O ⟶ NFin.{u}) {d : SimplexCategoryᵒᵖ}
    (x : (NFin.{u}).obj d) :
    r.app d ((SSet.const o : NFin.{u} ⟶ O).app d x) =
      (Functor.const (Fin (d.unop.len + 1))).obj
        ((r.app _ o : ComposableArrows FinPtd.{u} 0).obj 0) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (const_comp o r) d) x).trans
    (CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq
      ((r.app _ o : ComposableArrows FinPtd.{u} 0).map_id _))

/-- Smash products with the values of a map, on the left. -/
theorem isPartitionFamily_smashProj (r : O ⟶ NFin.{u}) :
    IsPartitionFamily (smashProj r (𝟙 NFin.{u})) := fun o => by
  refine ⟨_, preservesPartitions_sectR ((r.app _ o : ComposableArrows FinPtd.{u} 0).obj 0), ?_⟩
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  exact congrArg (fun c => Functor.prod' c (x : ComposableArrows FinPtd.{u} _) ⋙ FinPtd.smash.{u})
    (app_const_eq o r x)

/-- Smash products with the values of a map, on the right. -/
theorem isPartitionFamily_braiding_smashProj (r : O ⟶ NFin.{u}) :
    IsPartitionFamily ((β_ O NFin.{u}).hom ≫ smashProj (𝟙 NFin.{u}) r) := fun o => by
  refine ⟨_, preservesPartitions_sectL ((r.app _ o : ComposableArrows FinPtd.{u} 0).obj 0), ?_⟩
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  exact congrArg (fun c => Functor.prod' (x : ComposableArrows FinPtd.{u} _) c ⋙ FinPtd.smash.{u})
    (app_const_eq o r x)

/-- The second projection. -/
theorem isPartitionFamily_snd : IsPartitionFamily (snd O NFin.{u}) := fun _ =>
  ⟨_, preservesPartitions_id, (lift_snd _ _).trans rfl⟩

end FieldTheoryResults.DefectTriple
