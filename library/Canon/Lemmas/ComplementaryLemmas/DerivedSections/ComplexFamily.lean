import Canon.CategoryTheory.Presentable.DGCategory.TStructure
import Canon.Lemmas.ComplementaryLemmas.DerivedSections.TotalCategory
import Canon.Lemmas.CategoryTheory.Enriched.CochainComplexDG

/-!
# The differential graded categories of complexes of a family of abelian categories

Beilinson and Drinfeld attach to a family of abelian categories `M_n` with exact transition functors
`α·` the family of the differential graded categories of complexes `C(M_n)`. The transitions act on
morphisms of all degrees, they respect composition, and the comparisons `(αβ)· ≅ α· β·` and
`id· ≅ id` are natural for morphisms of all degrees. On closed morphisms of degree zero this is the
family of the categories of complexes, and the homotopies of morphisms of sections are the morphisms
of degree one that are compatible with the structure morphisms.

See more: Beilinson and Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, 7.4.5 and 7.4.11.

## Main definitions and results

* `ComplementaryLemmas.DerivedSections.toTotal`, `ComplementaryLemmas.DerivedSections.toCycles`: complexes as
  objects of the total category and of the category of its closed morphisms of degree zero. The
  second functor is an equivalence.
* `ComplementaryLemmas.DerivedSections.pushTotal`: the transitions on morphisms of all degrees.
* `ComplementaryLemmas.DerivedSections.pushTotal_trans_map`,
  `ComplementaryLemmas.DerivedSections.pushTotal_refl_map`: the comparisons are natural in all degrees.
* `ComplementaryLemmas.DerivedSections.complexFamily`: the family on closed morphisms of degree zero.
* `ComplementaryLemmas.DerivedSections.exists_homotopy_iff`: homotopies of morphisms of sections.
-/

universe v u

open CategoryTheory CochainComplex.HomComplex

noncomputable section

namespace ComplementaryLemmas.DerivedSections

variable {A : Type u} [Category.{v} A] [Preadditive A] {B : Type u} [Category.{v} B]
  [Preadditive B]

/-- An additive functor, on cochain complexes, as a differential graded functor. -/
def complexesDG (Φ : A ⥤ B) [Φ.Additive] :
    EnrichedDGFunctor ℤ (CochainComplex A ℤ) (CochainComplex B ℤ) where
  obj K := (Φ.mapHomologicalComplex _).obj K
  map K L :=
    { f := fun p => ModuleCat.ofHom (AddMonoidHom.toIntLinearMap
        { toFun := fun z : Cochain K L (-p) => z.map Φ
          map_zero' := Cochain.map_zero _ _ _ _
          map_add' := fun z z' => Cochain.map_add z z' Φ })
      comm' := fun p q _ => ModuleCat.hom_ext (LinearMap.ext fun z => δ_map (-p) (-q) z Φ) }
  map_id K := (Cochain.map_ofHom _ _ (𝟙 K) Φ).trans
    (congrArg Cochain.ofHom (CategoryTheory.Functor.map_id _ _))
  map_comp {K L M} p q n h g f := Cochain.map_comp _ (show Cochain K L (-q) from f)
    (show Cochain L M (-p) from g) (by omega) Φ

/-- A cochain of degree `-p` as a morphism of degree `p` of the total category. -/
def ofCochain {K L : CochainComplex A ℤ} (p : ℤ) (z : Cochain K L (-p)) :
    (⟨K⟩ : TotalDG ℤ (CochainComplex A ℤ)) ⟶ ⟨L⟩ :=
  TotalDG.lof ℤ K L p z

/-- Cochains compose in the total category as they do in Mathlib's complex of morphisms. -/
theorem ofCochain_comp {K L M : CochainComplex A ℤ} {p q n : ℤ} (z : Cochain K L (-q))
    (w : Cochain L M (-p)) (h : p + q = n) :
    ofCochain q z ≫ ofCochain p w = ofCochain n (z.comp w (by omega)) :=
  TotalDG.comp_lof h _ _

/-- A morphism of cochain complexes as a morphism of degree zero of the total category. -/
def toTotal (A : Type u) [Category.{v} A] [Preadditive A] :
    CochainComplex A ℤ ⥤ TotalDG ℤ (CochainComplex A ℤ) where
  obj K := ⟨K⟩
  map φ := ofCochain 0 (Cochain.ofHom φ)
  map_id _ := rfl
  map_comp φ ψ := (congrArg (ofCochain 0) (Cochain.ofHom_comp φ ψ)).trans
    (ofCochain_comp (p := 0) (q := 0) (Cochain.ofHom φ) (Cochain.ofHom ψ) (zero_add 0)).symm

/-- The morphisms of complexes are closed of degree zero. -/
theorem closedDegZero_toTotal_map {K L : CochainComplex A ℤ} (φ : K ⟶ L) :
    ChainDGCategory.closedDegZero _ ((toTotal A).map φ) := by
  refine ⟨TotalDG.lof_mem _ _ _, ?_⟩
  refine (TotalDG.dif_lof (neg_add_cancel 1) _).trans ?_
  exact (congrArg (TotalDG.lof ℤ K L (-1)) (δ_ofHom φ)).trans (map_zero _)

/-- A natural transformation of additive functors, taken termwise, is natural for cochains of all
degrees. -/
theorem cochain_map_comp_ofHom {Φ Ψ : A ⥤ B} [Φ.Additive] [Ψ.Additive] (τ : Φ ⟶ Ψ)
    {K L : CochainComplex A ℤ} {n : ℤ} (z : Cochain K L n)
    {φ : (Φ.mapHomologicalComplex _).obj K ⟶ (Ψ.mapHomologicalComplex _).obj K}
    {ψ : (Φ.mapHomologicalComplex _).obj L ⟶ (Ψ.mapHomologicalComplex _).obj L}
    (hφ : ∀ i, φ.f i = τ.app (K.X i)) (hψ : ∀ i, ψ.f i = τ.app (L.X i)) :
    (z.map Φ).comp (Cochain.ofHom ψ) (add_zero n) =
      (Cochain.ofHom φ).comp (z.map Ψ) (zero_add n) := by
  refine Cochain.ext _ _ fun i j hij => ?_
  rw [Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v, Cochain.ofHom_v, Cochain.ofHom_v,
    hφ, hψ]
  exact τ.naturality (z.v i j hij)

/-- Cochain complexes as the closed morphisms of degree zero of the total category. -/
def toCycles (A : Type u) [Category.{v} A] [Preadditive A] :
    CochainComplex A ℤ ⥤ ChainDGCategory.ZeroCycleCategory (TotalDG ℤ (CochainComplex A ℤ)) where
  obj K := ⟨⟨K⟩⟩
  map φ := ⟨(toTotal A).map φ, closedDegZero_toTotal_map φ⟩
  map_id K := WideSubcategory.hom_ext _ ((toTotal A).map_id K)
  map_comp φ ψ := WideSubcategory.hom_ext _ ((toTotal A).map_comp φ ψ)

variable {fiber : ℕ → Type u} [∀ n, Category.{v} (fiber n)] [∀ n, Abelian (fiber n)]
  (M : AbelianDeltaFamily fiber)

/-- The transition functor `α·` of the differential graded categories of complexes, on morphisms
of all degrees. -/
def pushTotal {n m : ℕ} (α : Fin (n + 1) ↪o Fin (m + 1)) :
    TotalDG ℤ (CochainComplex (fiber n) ℤ) ⥤ TotalDG ℤ (CochainComplex (fiber m) ℤ) :=
  TotalDG.functor (complexesDG (M.push α))

instance {n m : ℕ} (α : Fin (n + 1) ↪o Fin (m + 1)) : (pushTotal M α).Additive :=
  inferInstanceAs (TotalDG.functor _).Additive

/-- The comparison of `(αβ)·` with `α· β·` on complexes is taken termwise. -/
theorem complexes_pushComp_f {l n m : ℕ} (β : Fin (l + 1) ↪o Fin (n + 1))
    (α : Fin (n + 1) ↪o Fin (m + 1)) (K : CochainComplex (fiber l) ℤ) (i : ℤ) :
    ((M.complexes.pushComp β α).hom.app K).f i = (M.pushComp β α).hom.app (K.X i) :=
  Category.comp_id _

/-- The comparison of `(αβ)·` with `α· β·` is natural for morphisms of all degrees. -/
theorem pushTotal_trans_map {l n m : ℕ} (β : Fin (l + 1) ↪o Fin (n + 1))
    (α : Fin (n + 1) ↪o Fin (m + 1)) {X Y : TotalDG ℤ (CochainComplex (fiber l) ℤ)} (f : X ⟶ Y) :
    (pushTotal M (β.trans α)).map f ≫
        (toTotal _).map ((M.complexes.pushComp β α).hom.app Y.of) =
      (toTotal _).map ((M.complexes.pushComp β α).hom.app X.of) ≫
        (pushTotal M α).map ((pushTotal M β).map f) := by
  refine (TotalDG.map_comp_lof (F := complexesDG (M.push (β.trans α)))
    (G := (complexesDG (M.push β)).comp (complexesDG (M.push α)))
    (fun K => (Cochain.ofHom ((M.complexes.pushComp β α).hom.app K) : Cochain _ _ 0)) ?_ f).trans
    (congrArg (fun g => (toTotal _).map ((M.complexes.pushComp β α).hom.app X.of) ≫ g)
      (TotalDG.functor_comp_map (complexesDG (M.push β)) (complexesDG (M.push α)) f))
  exact fun {K L} p z => cochain_map_comp_ofHom (M.pushComp β α).hom
    (show Cochain K L (-p) from z) (complexes_pushComp_f M β α K) (complexes_pushComp_f M β α L)

/-- The comparison of `id·` with `id` on complexes is taken termwise. -/
theorem complexes_pushId_f {n : ℕ} (K : CochainComplex (fiber n) ℤ) (i : ℤ) :
    ((M.complexes.pushId n).hom.app K).f i = (M.pushId n).hom.app (K.X i) :=
  Category.comp_id _

/-- The comparison of `id·` with `id` is natural for morphisms of all degrees. -/
theorem pushTotal_refl_map {n : ℕ} {X Y : TotalDG ℤ (CochainComplex (fiber n) ℤ)} (f : X ⟶ Y) :
    (pushTotal M (RelEmbedding.refl (· ≤ ·))).map f ≫
        (toTotal _).map ((M.complexes.pushId n).hom.app Y.of) =
      (toTotal _).map ((M.complexes.pushId n).hom.app X.of) ≫ f := by
  refine (TotalDG.map_comp_lof (F := complexesDG (M.push (RelEmbedding.refl (· ≤ ·))))
    (G := EnrichedDGFunctor.id _)
    (fun K => (Cochain.ofHom ((M.complexes.pushId n).hom.app K) : Cochain _ _ 0)) ?_ f).trans
    (congrArg (fun g => (toTotal _).map ((M.complexes.pushId n).hom.app X.of) ≫ g)
      (TotalDG.functor_id_map f))
  exact fun {K L} p z => cochain_map_comp_ofHom (M.pushId n).hom
    (show Cochain K L (-p) from z) (complexes_pushId_f M K) (complexes_pushId_f M L)

/-- The family of the differential graded categories of complexes, recorded on closed morphisms of
degree zero. -/
def complexFamily : CofiberedOverDelta fun n =>
    ChainDGCategory.ZeroCycleCategory (TotalDG ℤ (CochainComplex (fiber n) ℤ)) where
  push α :=
    { obj K := ⟨(pushTotal M α).obj K.obj⟩
      map f := ⟨(pushTotal M α).map f.hom, TotalDG.functor_map_mem _ f.property.1,
        (TotalDG.functor_map_d _ f.hom).symm.trans
          ((congrArg (pushTotal M α).map f.property.2).trans (Functor.map_zero _ _ _))⟩
      map_id K := WideSubcategory.hom_ext _ ((pushTotal M α).map_id K.obj)
      map_comp f g := WideSubcategory.hom_ext _ ((pushTotal M α).map_comp f.hom g.hom) }
  pushComp β α := NatIso.ofComponents
    (fun K => (toCycles _).mapIso ((M.complexes.pushComp β α).app K.obj.of))
    (fun f => WideSubcategory.hom_ext _ (pushTotal_trans_map M β α f.hom))
  pushId n := NatIso.ofComponents
    (fun K => (toCycles _).mapIso ((M.complexes.pushId n).app K.obj.of))
    (fun f => WideSubcategory.hom_ext _ (pushTotal_refl_map M f.hom))

/-- On morphisms of complexes the transition functor `α·` is that of the family of complexes. -/
theorem pushTotal_map_toTotal {n m : ℕ} (α : Fin (n + 1) ↪o Fin (m + 1))
    {K L : CochainComplex (fiber n) ℤ} (φ : K ⟶ L) :
    (pushTotal M α).map ((toTotal _).map φ) = (toTotal _).map ((M.complexes.push α).map φ) :=
  (TotalDG.mapMor_lof (complexesDG (M.push α)) K L _).trans
    (congrArg (ofCochain 0) (Cochain.map_ofHom K L φ (M.push α)))

/-- A section of the family of the categories of complexes as a section of the family of their
closed morphisms of degree zero. -/
def sectionFunctor : M.complexes.Section ⥤ (complexFamily M).Section where
  obj s :=
    { obj n := (toCycles _).obj (s.obj n)
      str α := (toCycles _).map (s.str α)
      str_trans β α := WideSubcategory.hom_ext _
        ((congrArg (toTotal _).map (s.str_trans β α)).trans
          (((toTotal _).map_comp _ _).trans (congrArg (fun g => (toTotal _).map _ ≫ g)
            (((toTotal _).map_comp _ _).trans (congrArg (fun g => g ≫ (toTotal _).map (s.str α))
              (pushTotal_map_toTotal M α (s.str β)).symm)))))
      str_refl n := WideSubcategory.hom_ext _ (congrArg (toTotal _).map (s.str_refl n)) }
  map {_ t} f := ⟨fun n => (toCycles _).map (f.app n), fun α => WideSubcategory.hom_ext _
    ((congrArg (fun g => g ≫ (toTotal _).map (t.str α)) (pushTotal_map_toTotal M α _)).trans
      (((toTotal _).map_comp _ _).symm.trans
        ((congrArg (toTotal _).map (f.comm α)).trans ((toTotal _).map_comp _ _))))⟩
  map_id _ := CofiberedOverDelta.Section.Hom.ext (funext fun _ => (toCycles _).map_id _)
  map_comp _ _ := CofiberedOverDelta.Section.Hom.ext (funext fun _ => (toCycles _).map_comp _ _)

/-- Morphisms of one degree are determined by their images in the total category. -/
theorem ofCochain_injective {K L : CochainComplex A ℤ} (p : ℤ) :
    Function.Injective (ofCochain p : Cochain K L (-p) → _) :=
  DirectSum.of_injective (β := fun n =>
    ((EnrichedDGCategory.hom (k := ℤ) K L).X n : Type v)) p

instance : (toCycles A).Faithful where
  map_injective {_ _} _ _ h := Cochain.ofHom_injective
    (ofCochain_injective 0 (congrArg (fun g => g.hom) h))

/-- The closed morphisms of degree zero of the total category are the morphisms of complexes. -/
instance : (toCycles A).Full where
  map_surjective {K L} f := by
    obtain ⟨z, hz⟩ : ∃ z : Cochain K L 0, ofCochain 0 z = f.hom := f.property.1
    have h₁ : TotalDG.dif K L (TotalDG.lof ℤ K L 0 z) = 0 :=
      (congrArg (TotalDG.dif K L) hz).trans f.property.2
    have h₂ : TotalDG.dif K L (TotalDG.lof ℤ K L 0 z) =
        TotalDG.lof ℤ K L (-1) (δ 0 1 z : Cochain K L 1) :=
      TotalDG.dif_lof (neg_add_cancel 1) _
    have h₃ : δ 0 1 z = 0 := DirectSum.of_injective (β := fun n =>
      ((EnrichedDGCategory.hom (k := ℤ) K L).X n : Type v)) (-1)
        ((h₂.symm.trans h₁).trans (map_zero _).symm)
    refine ⟨Cocycle.homOf (Cocycle.mk z 1 (zero_add 1) h₃), WideSubcategory.hom_ext _ ?_⟩
    exact (congrArg (ofCochain 0) (Cocycle.cochain_ofHom_homOf_eq_coe _)).trans hz

instance : (toCycles A).EssSurj where
  mem_essImage X := ⟨X.obj.of, ⟨Iso.refl X⟩⟩

instance : (toCycles A).IsEquivalence where

instance : (sectionFunctor M).Faithful where
  map_injective h := CofiberedOverDelta.Section.Hom.ext (funext fun n =>
    (toCycles _).map_injective (congrArg (fun φ => CofiberedOverDelta.Section.Hom.app φ n) h))

instance : (sectionFunctor M).Full where
  map_surjective {s t} φ := by
    have h : ∀ n, ∃ f : s.obj n ⟶ t.obj n, (toCycles _).map f = φ.app n :=
      fun n => (toCycles _).map_surjective (φ.app n)
    choose f hf using h
    refine ⟨⟨f, fun {n m} α => (toCycles _).map_injective ?_⟩,
      CofiberedOverDelta.Section.Hom.ext (funext hf)⟩
    have h₁ : (toCycles _).map ((M.complexes.push α).map (f n)) =
        ((complexFamily M).push α).map (φ.app n) :=
      (WideSubcategory.hom_ext _ (pushTotal_map_toTotal M α (f n)).symm).trans
        (congrArg ((complexFamily M).push α).map (hf n))
    exact ((toCycles _).map_comp _ _).trans
      ((congrArg (fun g => g ≫ (toCycles _).map (t.str α)) h₁).trans ((φ.comm α).trans
        ((congrArg (fun g => (toCycles _).map (s.str α) ≫ g) (hf m).symm).trans
          ((toCycles _).map_comp _ _).symm)))

/-- The difference of two morphisms of complexes is the differential of a morphism of degree one
exactly when the corresponding cochain is a homotopy. -/
theorem toTotal_map_sub_eq_d_iff {K L : CochainComplex A ℤ} (φ ψ : K ⟶ L) (z : Cochain K L (-1)) :
    (toTotal A).map φ - (toTotal A).map ψ = ChainDGCategory.d _ _ (ofCochain 1 z) ↔
      Cochain.ofHom φ = δ (-1) 0 z + Cochain.ofHom ψ := by
  have h₁ : ChainDGCategory.d _ _ (ofCochain 1 z) = ofCochain 0 (δ (-1) 0 z) :=
    TotalDG.dif_lof (zero_add 1) _
  have h₂ : (toTotal A).map φ - (toTotal A).map ψ =
      ofCochain 0 (Cochain.ofHom φ - Cochain.ofHom ψ) :=
    (map_sub (TotalDG.lof ℤ K L 0) _ _).symm
  exact (Eq.congr h₂ h₁).trans ((ofCochain_injective 0).eq_iff.trans sub_eq_iff_eq_add)

/-- A family of cochains is compatible with structure morphisms `σ` and `τ` in the total category
exactly when it is so termwise. -/
theorem pushTotal_map_comp_eq_iff {n m : ℕ} (α : Fin (n + 1) ↪o Fin (m + 1))
    {K L : CochainComplex (fiber n) ℤ} {K' L' : CochainComplex (fiber m) ℤ}
    (σ : (M.complexes.push α).obj K ⟶ K') (τ : (M.complexes.push α).obj L ⟶ L') {p : ℤ}
    (z : Cochain K L (-p)) (w : Cochain K' L' (-p)) :
    (pushTotal M α).map (ofCochain p z) ≫ (toTotal _).map τ =
        (toTotal _).map σ ≫ ofCochain p w ↔
      ∀ (i j : ℤ) (h : i + -p = j),
        (M.push α).map (z.v i j h) ≫ τ.f j = σ.f i ≫ w.v i j h := by
  have h₁ : (pushTotal M α).map (ofCochain p z) ≫ (toTotal _).map τ =
      ofCochain p ((z.map (M.push α)).comp (Cochain.ofHom τ) (add_zero (-p))) :=
    (congrArg (fun g => g ≫ (toTotal _).map τ)
      (TotalDG.mapMor_lof (complexesDG (M.push α)) K L _)).trans
      (TotalDG.comp_lof (zero_add p) _ _)
  have h₂ : (toTotal _).map σ ≫ ofCochain p w =
      ofCochain p ((Cochain.ofHom σ).comp w (zero_add (-p))) :=
    TotalDG.comp_lof (add_zero p) _ _
  have h₃ : ∀ (i j : ℤ) (h : i + -p = j),
      ((z.map (M.push α)).comp (Cochain.ofHom τ) (add_zero (-p))).v i j h =
        (M.push α).map (z.v i j h) ≫ τ.f j := fun i j h =>
    (Cochain.comp_zero_cochain_v _ _ _ _ _).trans
      (congrArg (fun f => (M.push α).map (z.v i j h) ≫ f) (Cochain.ofHom_v τ j))
  have h₄ : ∀ (i j : ℤ) (h : i + -p = j),
      ((Cochain.ofHom σ).comp w (zero_add (-p))).v i j h = σ.f i ≫ w.v i j h := fun i j h =>
    (Cochain.zero_cochain_comp_v _ _ _ _ _).trans
      (congrArg (fun f => f ≫ w.v i j h) (Cochain.ofHom_v σ i))
  refine (Eq.congr h₁ h₂).trans ((ofCochain_injective p).eq_iff.trans ⟨fun h i j hij => ?_,
    fun h => Cochain.ext _ _ fun i j hij => (h₃ i j hij).trans ((h i j hij).trans
      (h₄ i j hij).symm)⟩)
  exact (h₃ i j hij).symm.trans ((Cochain.congr_v h i j hij).trans (h₄ i j hij))

/-- Homotopies compatible with the structure morphisms of sections are the same as morphisms of
degree one of the total categories that are compatible with the structure morphisms. -/
theorem exists_homotopy_iff {s t : M.complexes.Section} (f g : s ⟶ t) :
    (∃ H : ∀ n, Homotopy (f.app n) (g.app n), ∀ {n m : ℕ} (α : Fin (n + 1) ↪o Fin (m + 1))
        (i j : ℤ), (M.push α).map ((H n).hom i j) ≫ (t.str α).f j =
          (s.str α).f i ≫ (H m).hom i j) ↔
      ∃ h : ∀ n, (toTotal _).obj (s.obj n) ⟶ (toTotal _).obj (t.obj n),
        (∀ n, h n ∈ ChainDGCategory.homDeg _ _ 1) ∧
        (∀ n, (toTotal _).map (f.app n) - (toTotal _).map (g.app n) =
          ChainDGCategory.d _ _ (h n)) ∧
        ∀ {n m : ℕ} (α : Fin (n + 1) ↪o Fin (m + 1)),
          (pushTotal M α).map (h n) ≫ (toTotal _).map (t.str α) =
            (toTotal _).map (s.str α) ≫ h m := by
  constructor
  · rintro ⟨H, hH⟩
    exact ⟨fun n => ofCochain 1 (Cochain.ofHomotopy (H n)), fun n => TotalDG.lof_mem _ _ _,
      fun n => (toTotal_map_sub_eq_d_iff _ _ _).2 (Cochain.equivHomotopy _ _ (H n)).2,
      fun {n m} α => (pushTotal_map_comp_eq_iff M α _ _ _ _).2 fun i j _ => hH α i j⟩
  · rintro ⟨h, h1, hd, hc⟩
    obtain ⟨z, hz⟩ :
        ∃ z : ∀ n, Cochain (s.obj n) (t.obj n) (-1), (fun n => ofCochain 1 (z n)) = h :=
      ⟨fun n => (h1 n).choose, funext fun n => (h1 n).choose_spec⟩
    subst hz
    refine ⟨fun n => (Cochain.equivHomotopy _ _).symm
      ⟨z n, (toTotal_map_sub_eq_d_iff _ _ _).1 (hd n)⟩, fun {n m} α i j => ?_⟩
    show (M.push α).map (if hij : i + -1 = j then (z n).v i j hij else 0) ≫ (t.str α).f j =
      (s.str α).f i ≫ if hij : i + -1 = j then (z m).v i j hij else 0
    split_ifs with hij
    · exact (pushTotal_map_comp_eq_iff M α _ _ _ _).1 (hc α) i j hij
    · exact (congrArg (fun g => g ≫ (t.str α).f j) ((M.push α).map_zero _ _)).trans
        (Limits.zero_comp.trans Limits.comp_zero.symm)

end ComplementaryLemmas.DerivedSections
