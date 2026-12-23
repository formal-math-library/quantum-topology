import Canon.AlgebraicTopology.FactorizationHomology.Ran


noncomputable section

universe u v w

namespace RanConstructible

open CategoryTheory MonoidalCategory TopologicalSpace

variable {M : Type u} [TopologicalSpace M] {C : Type v} [Category.{w} C] [MonoidalCategory C]
  [SymmetricCategory C]

theorem isIso_map_basicSet_of_le {A : LocallyConstantFactorizationAlgebra M C}
    (F : Ran.CosheafOfAlgebra A) (S : Ran M) {D D' : M → Opens M} (h : ∀ x, D' x ≤ D x)
    (hS : ∀ s ∈ S.1, s ∈ D s) (hD : ∀ s ∈ S.1, (D s).IsOpenDisk)
    (hdisj : S.1.PairwiseDisjoint D) (ho : IsOpen (Ran.basicSet D S))
    (hS' : ∀ s ∈ S.1, s ∈ D' s) (hD' : ∀ s ∈ S.1, (D' s).IsOpenDisk)
    (hdisj' : S.1.PairwiseDisjoint D') (ho' : IsOpen (Ran.basicSet D' S))
    (hle : (⟨Ran.basicSet D' S, ho'⟩ : Opens (Ran M)) ≤ ⟨Ran.basicSet D S, ho⟩) :
    IsIso (F.toFunctor.map (homOfLE hle)) := by
  have key : ∀ l : List M, (∀ x ∈ l, x ∈ S.1) →
      IsIso (Ran.listTensorMap (fun x => A.toFunctor.map (homOfLE (h x))) l) := by
    intro l hl
    induction l with
    | nil => exact inferInstanceAs (IsIso (𝟙 _))
    | cons x l ih =>
      have hx : x ∈ S.1 := hl x List.mem_cons_self
      have := A.locallyConstant (h x) (hD' x hx) (hD x hx)
      have := ih fun z hz => hl z (List.mem_cons_of_mem x hz)
      exact inferInstanceAs (IsIso (_ ⊗ₘ _))
  have : IsIso (Ran.pointTensorMap (fun x => A.toFunctor.map (homOfLE (h x))) S) :=
    key _ fun x hx => (Set.Finite.mem_toFinset _).1 (Finset.mem_toList.1 hx)
  have e := F.basicIso_naturality S h hS hD hdisj ho hS' hD' hdisj' ho'
  have : IsIso (F.toFunctor.map (homOfLE hle) ≫ (F.basicIso S D hS hD hdisj ho).hom) := by
    rw [e]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (F.basicIso S D hS hD hdisj ho).hom

theorem isIso_map_basicSet_of_le_lurie {A : LocallyConstantFactorizationAlgebra M C}
    (F : Ran.LurieCosheafOfAlgebra A) (S : Ran M) {D D' : M → Opens M} (h : ∀ x, D' x ≤ D x)
    (hS : ∀ s ∈ S.1, s ∈ D s) (hD : ∀ s ∈ S.1, (D s).IsOpenDisk)
    (hdisj : S.1.PairwiseDisjoint D) (ho : @IsOpen (Ran.Lurie M) _ (Ran.basicSet D S))
    (hS' : ∀ s ∈ S.1, s ∈ D' s) (hD' : ∀ s ∈ S.1, (D' s).IsOpenDisk)
    (hdisj' : S.1.PairwiseDisjoint D') (ho' : @IsOpen (Ran.Lurie M) _ (Ran.basicSet D' S))
    (hle : (⟨Ran.basicSet D' S, ho'⟩ : Opens (Ran.Lurie M)) ≤ ⟨Ran.basicSet D S, ho⟩) :
    IsIso (F.toFunctor.map (homOfLE hle)) := by
  have key : ∀ l : List M, (∀ x ∈ l, x ∈ S.1) →
      IsIso (Ran.listTensorMap (fun x => A.toFunctor.map (homOfLE (h x))) l) := by
    intro l hl
    induction l with
    | nil => exact inferInstanceAs (IsIso (𝟙 _))
    | cons x l ih =>
      have hx : x ∈ S.1 := hl x List.mem_cons_self
      have := A.locallyConstant (h x) (hD' x hx) (hD x hx)
      have := ih fun z hz => hl z (List.mem_cons_of_mem x hz)
      exact inferInstanceAs (IsIso (_ ⊗ₘ _))
  have : IsIso (Ran.pointTensorMap (fun x => A.toFunctor.map (homOfLE (h x))) S) :=
    key _ fun x hx => (Set.Finite.mem_toFinset _).1 (Finset.mem_toList.1 hx)
  have e := F.basicIso_naturality S h hS hD hdisj ho hS' hD' hdisj' ho'
  have : IsIso (F.toFunctor.map (homOfLE hle) ≫ (F.basicIso S D hS hD hdisj ho).hom) := by
    rw [e]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (F.basicIso S D hS hD hdisj ho).hom

theorem isIso_map_basicSet_of_stratum {A : LocallyConstantFactorizationAlgebra M C}
    (F : Ran.CosheafOfAlgebra A) (S T : Ran M) {D D' : M → Opens M} (π : M → M)
    (hπ : ∀ t ∈ T.1, π t ∈ S.1) (hinj : Set.InjOn π T.1) (hsurj : ∀ s ∈ S.1, ∃ t ∈ T.1, π t = s)
    (hDD' : ∀ t ∈ T.1, D' t ≤ D (π t))
    (hD : ∀ s ∈ S.1, (D s).IsOpenDisk) (hdisj : S.1.PairwiseDisjoint D)
    (ho : IsOpen (Ran.basicSet D S)) (hT : ∀ t ∈ T.1, t ∈ D' t)
    (hD' : ∀ t ∈ T.1, (D' t).IsOpenDisk) (hdisj' : T.1.PairwiseDisjoint D')
    (ho' : IsOpen (Ran.basicSet D' T))
    (hle : (⟨Ran.basicSet D' T, ho'⟩ : Opens (Ran M)) ≤ ⟨Ran.basicSet D S, ho⟩) :
    IsIso (F.toFunctor.map (homOfLE hle)) := by
  set E : M → Opens M := fun x => D (π x) ⊔ D' x with hEdef
  have hE : ∀ t ∈ T.1, E t = D (π t) := fun t ht => sup_eq_left.2 (hDD' t ht)
  have hset : Ran.basicSet E T = Ran.basicSet D S := by
    ext U
    simp only [Ran.basicSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1.trans (Set.iUnion₂_subset fun t ht => ?_), fun s hs => ?_⟩
      · rw [hE t ht]
        exact Set.subset_biUnion_of_mem (u := fun s => (D s : Set M)) (hπ t ht)
      · obtain ⟨t, ht, rfl⟩ := hsurj s hs
        have := h2 t ht
        rwa [hE t ht] at this
    · rintro ⟨h1, h2⟩
      refine ⟨h1.trans (Set.iUnion₂_subset fun s hs => ?_), fun t ht => ?_⟩
      · obtain ⟨t, ht, rfl⟩ := hsurj s hs
        rw [← hE t ht]
        exact Set.subset_biUnion_of_mem (u := fun t => (E t : Set M)) ht
      · rw [hE t ht]
        exact h2 (π t) (hπ t ht)
  have hoE : IsOpen (Ran.basicSet E T) := hset ▸ ho
  have hTE : ∀ t ∈ T.1, t ∈ E t := fun t ht => by
    rw [hE t ht]
    exact hDD' t ht (hT t ht)
  have hDE : ∀ t ∈ T.1, (E t).IsOpenDisk := fun t ht => by
    rw [hE t ht]
    exact hD (π t) (hπ t ht)
  have hdisjE : T.1.PairwiseDisjoint E := fun t ht t' ht' hne => by
    change Disjoint (E t) (E t')
    rw [hE t ht, hE t' ht']
    exact hdisj (hπ t ht) (hπ t' ht') fun h => hne (hinj ht ht' h)
  have h1 : (⟨Ran.basicSet D' T, ho'⟩ : Opens (Ran M)) ≤ ⟨Ran.basicSet E T, hoE⟩ :=
    fun _ hU => ⟨hU.1.trans (Set.biUnion_mono le_rfl fun t _ => (le_sup_right : D' t ≤ E t)),
      fun t ht => (hU.2 t ht).mono (Set.inter_subset_inter_right _ (le_sup_right : D' t ≤ E t))⟩
  have h2 : (⟨Ran.basicSet E T, hoE⟩ : Opens (Ran M)) ≤ ⟨Ran.basicSet D S, ho⟩ := hset.subset
  have h3 : (⟨Ran.basicSet D S, ho⟩ : Opens (Ran M)) ≤ ⟨Ran.basicSet E T, hoE⟩ :=
    hset.symm.subset
  have : IsIso (F.toFunctor.map (homOfLE h1)) :=
    isIso_map_basicSet_of_le F T (fun _ => le_sup_right) hTE hDE hdisjE hoE hT hD' hdisj' ho' h1
  have : IsIso (homOfLE h2) := ⟨homOfLE h3, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have e : homOfLE hle = homOfLE h1 ≫ homOfLE h2 := Subsingleton.elim _ _
  rw [e, Functor.map_comp]
  infer_instance

theorem isIso_map_basicSet_of_stratum_lurie {A : LocallyConstantFactorizationAlgebra M C}
    (F : Ran.LurieCosheafOfAlgebra A) (S T : Ran M) {D D' : M → Opens M} (π : M → M)
    (hπ : ∀ t ∈ T.1, π t ∈ S.1) (hinj : Set.InjOn π T.1) (hsurj : ∀ s ∈ S.1, ∃ t ∈ T.1, π t = s)
    (hDD' : ∀ t ∈ T.1, D' t ≤ D (π t))
    (hD : ∀ s ∈ S.1, (D s).IsOpenDisk) (hdisj : S.1.PairwiseDisjoint D)
    (ho : @IsOpen (Ran.Lurie M) _ (Ran.basicSet D S)) (hT : ∀ t ∈ T.1, t ∈ D' t)
    (hD' : ∀ t ∈ T.1, (D' t).IsOpenDisk) (hdisj' : T.1.PairwiseDisjoint D')
    (ho' : @IsOpen (Ran.Lurie M) _ (Ran.basicSet D' T))
    (hle : (⟨Ran.basicSet D' T, ho'⟩ : Opens (Ran.Lurie M)) ≤ ⟨Ran.basicSet D S, ho⟩) :
    IsIso (F.toFunctor.map (homOfLE hle)) := by
  set E : M → Opens M := fun x => D (π x) ⊔ D' x with hEdef
  have hE : ∀ t ∈ T.1, E t = D (π t) := fun t ht => sup_eq_left.2 (hDD' t ht)
  have hset : Ran.basicSet E T = Ran.basicSet D S := by
    ext U
    simp only [Ran.basicSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1.trans (Set.iUnion₂_subset fun t ht => ?_), fun s hs => ?_⟩
      · rw [hE t ht]
        exact Set.subset_biUnion_of_mem (u := fun s => (D s : Set M)) (hπ t ht)
      · obtain ⟨t, ht, rfl⟩ := hsurj s hs
        have := h2 t ht
        rwa [hE t ht] at this
    · rintro ⟨h1, h2⟩
      refine ⟨h1.trans (Set.iUnion₂_subset fun s hs => ?_), fun t ht => ?_⟩
      · obtain ⟨t, ht, rfl⟩ := hsurj s hs
        rw [← hE t ht]
        exact Set.subset_biUnion_of_mem (u := fun t => (E t : Set M)) ht
      · rw [hE t ht]
        exact h2 (π t) (hπ t ht)
  have hoE : @IsOpen (Ran.Lurie M) _ (Ran.basicSet E T) := hset ▸ ho
  have hTE : ∀ t ∈ T.1, t ∈ E t := fun t ht => by
    rw [hE t ht]
    exact hDD' t ht (hT t ht)
  have hDE : ∀ t ∈ T.1, (E t).IsOpenDisk := fun t ht => by
    rw [hE t ht]
    exact hD (π t) (hπ t ht)
  have hdisjE : T.1.PairwiseDisjoint E := fun t ht t' ht' hne => by
    change Disjoint (E t) (E t')
    rw [hE t ht, hE t' ht']
    exact hdisj (hπ t ht) (hπ t' ht') fun h => hne (hinj ht ht' h)
  have h1 : (⟨Ran.basicSet D' T, ho'⟩ : Opens (Ran.Lurie M)) ≤ ⟨Ran.basicSet E T, hoE⟩ :=
    fun _ hU => ⟨hU.1.trans (Set.biUnion_mono le_rfl fun t _ => (le_sup_right : D' t ≤ E t)),
      fun t ht => (hU.2 t ht).mono (Set.inter_subset_inter_right _ (le_sup_right : D' t ≤ E t))⟩
  have h2 : (⟨Ran.basicSet E T, hoE⟩ : Opens (Ran.Lurie M)) ≤ ⟨Ran.basicSet D S, ho⟩ :=
    hset.subset
  have h3 : (⟨Ran.basicSet D S, ho⟩ : Opens (Ran.Lurie M)) ≤ ⟨Ran.basicSet E T, hoE⟩ :=
    hset.symm.subset
  have : IsIso (F.toFunctor.map (homOfLE h1)) :=
    isIso_map_basicSet_of_le_lurie F T (fun _ => le_sup_right) hTE hDE hdisjE hoE hT hD' hdisj'
      ho' h1
  have : IsIso (homOfLE h2) := ⟨homOfLE h3, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have e : homOfLE hle = homOfLE h1 ≫ homOfLE h2 := Subsingleton.elim _ _
  rw [e, Functor.map_comp]
  infer_instance

end RanConstructible
