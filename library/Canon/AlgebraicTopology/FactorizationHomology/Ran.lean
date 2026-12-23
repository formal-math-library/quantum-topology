import Canon.AlgebraicTopology.FactorizationHomology.DiskAlgebra
import Canon.AlgebraicTopology.TQFT.FactorizationHomology.Skein
import Mathlib.CategoryTheory.Quotient
import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
import Mathlib.CategoryTheory.Sites.Sheaf
import Mathlib.Topology.MetricSpace.HausdorffDistance


noncomputable section

open CategoryTheory Limits MonoidalCategory Manifold TopologicalSpace
open scoped ContDiff

universe u v w

namespace SmoothMfld

variable (n : ℕ)

def standardPrecoverage : Precoverage (SmoothMfld n) where
  coverings M := {R | ∀ x : M.carrier, ∃ (N : SmoothMfld n) (g : N ⟶ M), R g ∧ x ∈ Set.range ⇑g}

def standardTopology : GrothendieckTopology (SmoothMfld n) :=
  (standardPrecoverage n).toGrothendieck

def weissPrecoverage : Precoverage (SmoothMfld n) where
  coverings M := {R | ∀ s : Finset M.carrier,
    ∃ (N : SmoothMfld n) (g : N ⟶ M), R g ∧ (s : Set M.carrier) ⊆ Set.range ⇑g}

def weissTopology : GrothendieckTopology (SmoothMfld n) :=
  (weissPrecoverage n).toGrothendieck

variable (A : Type u) [Category.{v} A]

abbrev Shv := Sheaf (standardTopology n) A

abbrev WeissShv := Sheaf (weissTopology n) A

variable {n} in
def Isotopic : HomRel (SmoothMfld n) := fun M N f g =>
  ∃ H : M.carrier × ℝ → N.carrier,
    ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ H ∧
    (∀ t, ∃ h : M ⟶ N, ⇑h = fun x => H (x, t)) ∧ (∀ x, H (x, 0) = f x) ∧ ∀ x, H (x, 1) = g x

abbrev IsotopyCategory : Type 1 := CategoryTheory.Quotient (Isotopic (n := n))

def isotopySheaf (J : GrothendieckTopology (SmoothMfld n)) :
    ObjectProperty ((IsotopyCategory n)ᵒᵖ ⥤ A) := fun F =>
  Presheaf.IsSheaf J ((CategoryTheory.Quotient.functor Isotopic).op ⋙ F)

abbrev TopShv := (isotopySheaf n A (standardTopology n)).FullSubcategory

abbrev TopWeissShv := (isotopySheaf n A (weissTopology n)).FullSubcategory

variable {n} {C : Type u} [Category.{v} C]

def IsWeissCosheaf (F : SmoothMfld n ⥤ C) : Prop :=
  ∀ ⦃M : SmoothMfld n⦄ (S : Sieve M), S ∈ weissTopology n M →
    Nonempty (IsColimit (F.mapCocone S.arrows.cocone))

variable (n C) in
abbrev WeissCosheaf := ObjectProperty.FullSubcategory fun F : IsotopyCategory n ⥤ C =>
  IsWeissCosheaf (CategoryTheory.Quotient.functor Isotopic ⋙ F)

end SmoothMfld

abbrev TopologicalSpace.Precosheaf (X : Type u) [TopologicalSpace X] (S : Type v)
    [Category.{w} S] := Opens X ⥤ S

def Ran (M : Type u) : Type u := {S : Set M // S.Finite ∧ S.Nonempty}

namespace Ran

variable {M : Type u}

def ofTuple {k : ℕ} (f : Fin (k + 1) → M) : Ran M :=
  ⟨Set.range f, Set.finite_range f, Set.range_nonempty f⟩

instance [TopologicalSpace M] : TopologicalSpace (Ran M) :=
  ⨆ k : ℕ, TopologicalSpace.coinduced (ofTuple (k := k)) inferInstance

def containing (S : Set M) : Set (Ran M) := {T | S ⊆ T.1}

def card (T : Ran M) : ℕ := T.1.ncard

def hausdorffMetric [PseudoMetricSpace M] (S T : Ran M) : ℝ :=
  sSup ((Metric.infDist · T.1) '' S.1) + sSup ((Metric.infDist · S.1) '' T.1)

variable {C : Type v} [Category.{w} C] [MonoidalCategory C]

def pointTensor (A : M → C) (S : Ran M) : C :=
  (S.2.1.toFinset.toList.map A).foldr (· ⊗ ·) (𝟙_ C)

def listTensorMap {A B : M → C} (f : ∀ x, A x ⟶ B x) :
    (l : List M) → (l.map A).foldr (· ⊗ ·) (𝟙_ C) ⟶ (l.map B).foldr (· ⊗ ·) (𝟙_ C)
  | [] => 𝟙 _
  | x :: l => f x ⊗ₘ listTensorMap f l

def pointTensorMap {A B : M → C} (f : ∀ x, A x ⟶ B x) (S : Ran M) :
    pointTensor A S ⟶ pointTensor B S :=
  listTensorMap f S.2.1.toFinset.toList

def basicSet [TopologicalSpace M] (D : M → Opens M) (S : Ran M) : Set (Ran M) :=
  {T | T.1 ⊆ ⋃ s ∈ S.1, (D s : Set M) ∧ ∀ s ∈ S.1, (T.1 ∩ D s).Nonempty}

def listSup [TopologicalSpace M] (D : M → Opens M) : List M → Opens M
  | [] => ⊥
  | x :: l => D x ⊔ listSup D l

variable [SymmetricCategory C]

def listMul [TopologicalSpace M] (A : LocallyConstantFactorizationAlgebra M C)
    (D : M → Opens M) : (l : List M) → l.Pairwise (fun x y => Disjoint (D x) (D y)) →
    ((l.map fun x => A.toFunctor.obj (D x)).foldr (· ⊗ ·) (𝟙_ C) ⟶ A.toFunctor.obj (listSup D l))
  | [], _ => A.unit
  | x :: l, h => (A.toFunctor.obj (D x) ◁ listMul A D l h.of_cons) ≫
      A.mul (D x) (listSup D l) (by
      have hx := (List.pairwise_cons.1 h).1
      clear h
      induction l with
      | nil => exact disjoint_bot_right
      | cons y l ih =>
        exact (hx y List.mem_cons_self).sup_right (ih fun z hz => hx z (List.mem_cons_of_mem y hz)))

def pointMul [TopologicalSpace M] (A : LocallyConstantFactorizationAlgebra M C)
    (D : M → Opens M) (S : Ran M) (hdisj : S.1.PairwiseDisjoint D) :
    pointTensor (fun s => A.toFunctor.obj (D s)) S ⟶ A.toFunctor.obj (⨆ s ∈ S.1, D s) :=
  listMul A D S.2.1.toFinset.toList ((Finset.nodup_toList _).pairwise_of_forall_ne
      fun a ha b hb hab => hdisj ((Set.Finite.mem_toFinset _).1 (Finset.mem_toList.1 ha))
        ((Set.Finite.mem_toFinset _).1 (Finset.mem_toList.1 hb)) hab) ≫
    A.toFunctor.map (homOfLE (by
      have hl : ∀ x ∈ S.2.1.toFinset.toList, x ∈ S.1 :=
        fun x hx => (Set.Finite.mem_toFinset _).1 (Finset.mem_toList.1 hx)
      generalize S.2.1.toFinset.toList = l at hl ⊢
      induction l with
      | nil => exact bot_le
      | cons y l ih =>
        exact sup_le (le_iSup₂ (f := fun s (_ : s ∈ S.1) => D s) y (hl y List.mem_cons_self))
          (ih fun z hz => hl z (List.mem_cons_of_mem y hz))))

structure CosheafOfAlgebra [TopologicalSpace M] (A : LocallyConstantFactorizationAlgebra M C) where
  toFunctor : Opens (Ran M) ⥤ C
  isCosheaf (U : Opens (Ran M)) {ι : Type u} (V : ι → Opens (Ran M)) (hV : ∀ i, V i ≤ U) :
    iSup V = U → Nonempty (IsColimit (toFunctor.mapCocone (U.weissCocone V hV)))
  basicIso (S : Ran M) (D : M → Opens M) (hS : ∀ s ∈ S.1, s ∈ D s)
    (hD : ∀ s ∈ S.1, (D s).IsOpenDisk) (hdisj : S.1.PairwiseDisjoint D)
    (ho : IsOpen (basicSet D S)) :
    toFunctor.obj ⟨basicSet D S, ho⟩ ≅ pointTensor (fun s => A.toFunctor.obj (D s)) S
  basicIso_naturality (S : Ran M) {D D' : M → Opens M} (h : ∀ x, D' x ≤ D x)
    (hS : ∀ s ∈ S.1, s ∈ D s) (hD : ∀ s ∈ S.1, (D s).IsOpenDisk)
    (hdisj : S.1.PairwiseDisjoint D) (ho : IsOpen (basicSet D S))
    (hS' : ∀ s ∈ S.1, s ∈ D' s) (hD' : ∀ s ∈ S.1, (D' s).IsOpenDisk)
    (hdisj' : S.1.PairwiseDisjoint D') (ho' : IsOpen (basicSet D' S)) :
    toFunctor.map (homOfLE fun _ hT => ⟨hT.1.trans (Set.biUnion_mono le_rfl fun s _ => h s),
      fun s hs => (hT.2 s hs).mono (Set.inter_subset_inter_right _ (h s))⟩ :
        (⟨basicSet D' S, ho'⟩ : Opens (Ran M)) ⟶ ⟨basicSet D S, ho⟩) ≫
        (basicIso S D hS hD hdisj ho).hom =
      (basicIso S D' hS' hD' hdisj' ho').hom ≫
        pointTensorMap (fun x => A.toFunctor.map (homOfLE (h x))) S
  basicIso_gluing (S T : Ran M) (D D' : M → Opens M) (π : M → M) (hπ : ∀ t ∈ T.1, π t ∈ S.1)
    (hDD' : ∀ t ∈ T.1, D' t ≤ D (π t)) (hS : ∀ s ∈ S.1, s ∈ D s)
    (hD : ∀ s ∈ S.1, (D s).IsOpenDisk) (hdisj : S.1.PairwiseDisjoint D)
    (ho : IsOpen (basicSet D S)) (hT : ∀ t ∈ T.1, t ∈ D' t)
    (hD' : ∀ t ∈ T.1, (D' t).IsOpenDisk) (hdisj' : T.1.PairwiseDisjoint D')
    (ho' : IsOpen (basicSet D' T))
    (hle : (⟨basicSet D' T, ho'⟩ : Opens (Ran M)) ≤ ⟨basicSet D S, ho⟩) :
    toFunctor.map (homOfLE hle) ≫ (basicIso S D hS hD hdisj ho).hom ≫ pointMul A D S hdisj =
      (basicIso T D' hT hD' hdisj' ho').hom ≫ pointMul A D' T hdisj' ≫
        A.toFunctor.map (homOfLE (iSup₂_le fun t ht => (hDD' t ht).trans
          (le_iSup₂ (f := fun s (_ : s ∈ S.1) => D s) (π t) (hπ t ht))))

variable (M) in
@[instance_reducible]
def lurieTopology [TopologicalSpace M] : TopologicalSpace (Ran M) :=
  TopologicalSpace.generateFrom {U | ∃ (D : M → Opens M) (S : Ran M),
    (∀ s ∈ S.1, s ∈ D s) ∧ S.1.PairwiseDisjoint D ∧ U = basicSet D S}

variable (M) in
def Lurie : Type u := Ran M

instance instTopologicalSpaceLurie [TopologicalSpace M] : TopologicalSpace (Lurie M) :=
  lurieTopology M

def lurieOpensFunctor [TopologicalSpace M] : Opens (Lurie M) ⥤ Opens (Ran M) :=
  have hle : (inferInstance : TopologicalSpace (Ran M)) ≤ lurieTopology M :=
    le_generateFrom fun _ ⟨D, S, _, _, hU⟩ => by
      subst hU
      refine isOpen_iSup_iff.2 fun k => isOpen_coinduced.2 ?_
      have h₁ : IsOpen (⋂ i : Fin (k + 1), (fun f : Fin (k + 1) → M => f i) ⁻¹'
          ⋃ s ∈ S.1, (D s : Set M)) :=
        isOpen_iInter_of_finite fun i =>
          (isOpen_biUnion fun s _ => (D s).2).preimage (continuous_apply i)
      have h₂ : IsOpen (⋂ s ∈ S.1, ⋃ i : Fin (k + 1),
          (fun f : Fin (k + 1) → M => f i) ⁻¹' (D s : Set M)) :=
        S.2.1.isOpen_biInter fun s _ =>
          isOpen_iUnion fun i => (D s).2.preimage (continuous_apply i)
      convert h₁.inter h₂ using 1
      ext f
      change (Set.range f ⊆ _ ∧ ∀ s ∈ S.1, (Set.range f ∩ D s).Nonempty) ↔ _
      simp only [Set.range_subset_iff, Set.inter_nonempty, Set.exists_range_iff,
        Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion, Set.mem_preimage]
  Monotone.functor (f := fun U => (⟨U.1, TopologicalSpace.le_def.1 hle _ U.2⟩ : Opens (Ran M)))
    fun _ _ h => h

def lurieWeissIndexFunctor [TopologicalSpace M] {ι : Type u}
    (V : ι → Opens (Lurie M)) :
    {W : Opens (Lurie M) // ∃ i, W ≤ V i} ⥤
      {W : Opens (Ran M) // ∃ i, W ≤ lurieOpensFunctor.obj (V i)} :=
  Monotone.functor (f := fun W => ⟨lurieOpensFunctor.obj W.1,
      W.2.imp fun _ h => lurieOpensFunctor.monotone h⟩)
    fun _ _ h => h

structure LurieCosheafOfAlgebra [TopologicalSpace M]
    (A : LocallyConstantFactorizationAlgebra M C) where
  toFunctor : Opens (Lurie M) ⥤ C
  isCosheaf (U : Opens (Lurie M)) {ι : Type u}
    (V : ι → Opens (Lurie M)) (hV : ∀ i, V i ≤ U) :
    iSup V = U → Nonempty (IsColimit (toFunctor.mapCocone (U.weissCocone V hV)))
  basicIso (S : Ran M) (D : M → Opens M) (hS : ∀ s ∈ S.1, s ∈ D s)
    (hD : ∀ s ∈ S.1, (D s).IsOpenDisk) (hdisj : S.1.PairwiseDisjoint D)
    (ho : @IsOpen (Lurie M) _ (basicSet D S)) :
    toFunctor.obj ⟨basicSet D S, ho⟩ ≅ pointTensor (fun s => A.toFunctor.obj (D s)) S
  basicIso_naturality (S : Ran M) {D D' : M → Opens M} (h : ∀ x, D' x ≤ D x)
    (hS : ∀ s ∈ S.1, s ∈ D s) (hD : ∀ s ∈ S.1, (D s).IsOpenDisk)
    (hdisj : S.1.PairwiseDisjoint D) (ho : @IsOpen (Lurie M) _ (basicSet D S))
    (hS' : ∀ s ∈ S.1, s ∈ D' s) (hD' : ∀ s ∈ S.1, (D' s).IsOpenDisk)
    (hdisj' : S.1.PairwiseDisjoint D') (ho' : @IsOpen (Lurie M) _ (basicSet D' S)) :
    toFunctor.map (homOfLE fun _ hT => ⟨hT.1.trans (Set.biUnion_mono le_rfl fun s _ => h s),
      fun s hs => (hT.2 s hs).mono (Set.inter_subset_inter_right _ (h s))⟩ :
        (⟨basicSet D' S, ho'⟩ : Opens (Lurie M)) ⟶ ⟨basicSet D S, ho⟩) ≫
        (basicIso S D hS hD hdisj ho).hom =
      (basicIso S D' hS' hD' hdisj' ho').hom ≫
        pointTensorMap (fun x => A.toFunctor.map (homOfLE (h x))) S
  basicIso_gluing (S T : Ran M) (D D' : M → Opens M) (π : M → M) (hπ : ∀ t ∈ T.1, π t ∈ S.1)
    (hDD' : ∀ t ∈ T.1, D' t ≤ D (π t)) (hS : ∀ s ∈ S.1, s ∈ D s)
    (hD : ∀ s ∈ S.1, (D s).IsOpenDisk) (hdisj : S.1.PairwiseDisjoint D)
    (ho : @IsOpen (Lurie M) _ (basicSet D S)) (hT : ∀ t ∈ T.1, t ∈ D' t)
    (hD' : ∀ t ∈ T.1, (D' t).IsOpenDisk) (hdisj' : T.1.PairwiseDisjoint D')
    (ho' : @IsOpen (Lurie M) _ (basicSet D' T))
    (hle : (⟨basicSet D' T, ho'⟩ : Opens (Lurie M)) ≤ ⟨basicSet D S, ho⟩) :
    toFunctor.map (homOfLE hle) ≫ (basicIso S D hS hD hdisj ho).hom ≫ pointMul A D S hdisj =
      (basicIso T D' hT hD' hdisj' ho').hom ≫ pointMul A D' T hdisj' ≫
        A.toFunctor.map (homOfLE (iSup₂_le fun t ht => (hDD' t ht).trans
          (le_iSup₂ (f := fun s (_ : s ∈ S.1) => D s) (π t) (hπ t ht))))

def CosheafOfAlgebra.toLurie [TopologicalSpace M] {A : LocallyConstantFactorizationAlgebra M C}
    (F : CosheafOfAlgebra A) : LurieCosheafOfAlgebra A where
  toFunctor := lurieOpensFunctor ⋙ F.toFunctor
  isCosheaf U ι V hV hU := by
    have hsup : iSup (fun i => lurieOpensFunctor.obj (V i)) = lurieOpensFunctor.obj U := by
      apply Opens.ext
      rw [Opens.coe_iSup]
      have h := congrArg SetLike.coe hU
      rw [Opens.coe_iSup] at h
      exact h
    obtain ⟨h⟩ := F.isCosheaf (lurieOpensFunctor.obj U) (fun i => lurieOpensFunctor.obj (V i))
      (fun i => lurieOpensFunctor.monotone (hV i)) hsup
    have hfin : Functor.Final (lurieWeissIndexFunctor V) := ⟨fun d => by
      obtain ⟨i, hi⟩ := d.2
      let Y₀ : {W : Opens (Lurie M) // ∃ i, W ≤ V i} := ⟨V i, i, le_rfl⟩
      have : Nonempty (StructuredArrow d (lurieWeissIndexFunctor V)) :=
        ⟨StructuredArrow.mk (Y := Y₀)
          (homOfLE (show d ≤ (lurieWeissIndexFunctor V).obj Y₀ from hi))⟩
      refine zigzag_isConnected fun a b => ?_
      obtain ⟨j, hj⟩ := a.right.2
      let Y : {W : Opens (Lurie M) // ∃ i, W ≤ V i} :=
        ⟨a.right.1 ⊓ b.right.1, j, inf_le_left.trans hj⟩
      have hY : d.1 ≤ lurieOpensFunctor.obj (a.right.1 ⊓ b.right.1) := fun p hp =>
        (Opens.mem_inf (s := a.right.1) (t := b.right.1)).2
          ⟨leOfHom a.hom hp, leOfHom b.hom hp⟩
      let c : StructuredArrow d (lurieWeissIndexFunctor V) :=
        StructuredArrow.mk (Y := Y) (homOfLE (show d ≤ (lurieWeissIndexFunctor V).obj Y from hY))
      exact (Zigzag.of_inv (StructuredArrow.homMk (f := c) (f' := a)
        (homOfLE (show a.right.1 ⊓ b.right.1 ≤ a.right.1 from inf_le_left))
        (Subsingleton.elim _ _))).trans
        (Zigzag.of_hom (StructuredArrow.homMk (f := c) (f' := b)
          (homOfLE (show a.right.1 ⊓ b.right.1 ≤ b.right.1 from inf_le_right))
          (Subsingleton.elim _ _)))⟩
    exact ⟨(Functor.Final.isColimitWhiskerEquiv (lurieWeissIndexFunctor V) _).symm h⟩
  basicIso S D hS hD hdisj ho := F.basicIso S D hS hD hdisj (lurieOpensFunctor.obj ⟨_, ho⟩).2
  basicIso_naturality S D D' h hS hD hdisj ho hS' hD' hdisj' ho' :=
    F.basicIso_naturality S h hS hD hdisj _ hS' hD' hdisj' _
  basicIso_gluing S T D D' π hπ hDD' hS hD hdisj ho hT hD' hdisj' ho' hle :=
    F.basicIso_gluing S T D D' π hπ hDD' hS hD hdisj _ hT hD' hdisj' _
      (lurieOpensFunctor.monotone hle)

end Ran
