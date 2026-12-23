import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.FibrantEnds.ChainCells
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.FibrantEnds.GluedFamilies
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.FibrantEnds.PartLifts
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.AlgebraEnds

/-!
# Cells of algebras in the directions of the shapes

In the directions of the shapes, cells of algebras in the rows of a bicategory extend from horns to
simplices with given source and target.

## Main results

* `ComparisonTheorems.TCPresentation.hasCellLiftsAt_shape`
-/

universe w v u

open CategoryTheory Simplicial MonoidalCategory Opposite InfinityCat HigherCat HigherCat.Bridge
open CartesianMonoidalCategory (fst snd lift)
open Supplements.AlgFamilies SSet.modelCategoryQuillen
open Canon (MultiSimplex MultiSimplicialSpace)
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

noncomputable section

namespace ComparisonTheorems.TCPresentation

section Shapes

variable {n m : ℕ} {K : MultiSimplex (n + 1 + m)} (i : Fin n) (ε : Fin 2)

variable (K) in
/-- The shape of the algebras at a multi-index. -/
abbrev shapeOf : Fin n → SimplexCategory := (initFunctor n).obj ((takeFunctor (n + 1) m).obj K)

/-- The endomorphism in the direction of a shape, as an endomorphism of the shapes. -/
theorem initFunctor_map_toEnd_castSucc : (initFunctor n).map ((takeFunctor (n + 1) m).map
    (toEnd K (Fin.castAdd m i.castSucc) ε)) = toEnd (shapeOf K) i ε := by
  funext j
  refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
  rw [Fin.castAdd_inj, Fin.castSucc_inj]

/-- The restriction to an end of a shape does not change the chains. -/
theorem levelDomainMap_toEnd_shape :
    levelDomainMap.{u} (1 : ℕ) (toEnd K (Fin.castAdd m i.castSucc) ε) =
      algDomainMap (1 : ℕ) (toEnd (shapeOf K) i ε) ▷ _ := by
  have e : SSet.stdSimplex.{u}.map ((takeFunctor (n + 1) m).map
      (toEnd K (Fin.castAdd m i.castSucc) ε) (Fin.last n)) = 𝟙 _ :=
    (congrArg SSet.stdSimplex.{u}.map (toEnd_of_ne (fun h => by
      have := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_castSucc, Fin.val_last] at this
      omega) ε)).trans (SSet.stdSimplex.{u}.map_id _)
  rw [levelDomainMap, e, initFunctor_map_toEnd_castSucc]
  exact MonoidalCategory.tensorHom_id _ _

end Shapes

section Values

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)}
  {ι : Y ⟶ rowsAmbient 𝒱 n} {K : MultiSimplex (n + 1 + m)} {L : SSet.{u}}

/-- The values of a family of algebras at the vertices are constant in the direction of the row. -/
theorem lift_comp_algHom_comp (h : KeepsAlgebras π n (1 : ℕ)) (hι : IsAlgRowsEmbedding π ι)
    (G : L ⟶ (Y.obj (1 : ℕ)).obj (op K))
    (b : (stdSimplex.{u}.obj ((takeFunctor (n + 1) m).obj K (Fin.last n))) _⦋0⦌) (x : L _⦋0⦌) :
    (lift (inclAt (algDomain (1 : ℕ) (shapeOf K)) b) (SSet.const x) ≫ algHom ι G) ≫
      𝒱.map (fromZero ((dropFunctor (n + 1) m).obj K)).op ≫ 𝒱.map (toZero _).op =
        lift (inclAt (algDomain (1 : ℕ) (shapeOf K)) b) (SSet.const x) ≫ algHom ι G := by
  obtain ⟨F, hF⟩ := exists_familyMap_eq_algHom hι G
  let S := rowSections π (1 : ℕ) (shapeOf K) ((dropFunctor (n + 1) m).obj K)
  let s := (MonoidalClosed.uncurry (F ≫ (core _).ι)).app (op ⦋0⦌) (b, x)
  have hs : (homVertexEquiv _ _).symm s.1 =
      lift (inclAt (algDomain (1 : ℕ) (shapeOf K)) b) (SSet.const x) ≫ algHom ι G := by
    refine (homVertexEquiv_symm_app_eq_lift_comp_uncurry
      (MonoidalClosed.uncurry (F ≫ (core _).ι) ≫ S.ι) (b, x)).trans ?_
    rw [← hF, familyMap, totalMap, ← Category.assoc F, MonoidalClosed.uncurry_natural_right,
      ← Category.assoc]
    exact congrArg (· ≫ _) (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  obtain ⟨c, hc⟩ := exists_map_toZero_eq h ((vertex_mem_fullSubcomplex_iff _).1 s.2.2)
  rw [← hs, ← hc, homVertexEquiv_symm_ihom_map, Category.assoc,
    reassoc_of% (map_toZero_fromZero 𝒱 ((dropFunctor (n + 1) m).obj K))]

end Values

section Parts

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {k : SegalGamma} {I : Fin n → SimplexCategory}

/-- The part of the domain of algebras at an end of a shape. -/
abbrev shapeEnd (k : SegalGamma) (I : Fin n → SimplexCategory) (i : Fin n) (ε : Fin 2) :
    (algDomain.{u} k I).Subcomplex :=
  Subcomplex.range (algDomainMap k (toEnd I i ε))

/-- The part of the domain of algebras at the ends of the earlier shapes. -/
abbrev shapeEndsBefore (k : SegalGamma) (I : Fin n → SimplexCategory) (t : Fin n) :
    (algDomain.{u} k I).Subcomplex :=
  ⨆ p : {i // i < t} × Fin 2, shapeEnd k I p.1.1 p.2

/-- The simplices at the ends of the earlier shapes are those at an end of one of them. -/
theorem mem_shapeEndsBefore {t : Fin n} {d : SimplexCategoryᵒᵖ} {a : (algDomain.{u} k I).obj d} :
    a ∈ (shapeEndsBefore k I t).obj d ↔ ∃ i < t, ∃ ε, a ∈ (shapeEnd k I i ε).obj d :=
  ((Set.ext_iff.1 (Subfunctor.iSup_obj _ _) a).trans Set.mem_iUnion).trans
    ⟨fun ⟨p, hp⟩ => ⟨p.1.1, p.1.2, p.2, hp⟩, fun ⟨i, hi, ε, h⟩ => ⟨(⟨i, hi⟩, ε), h⟩⟩

/-- The two ends of an interval give disjoint parts of the domain of algebras. -/
theorem eq_of_mem_shapeEnd {t : Fin n} (hI : I t = ⦋1⦌) {ε ε' : Fin 2} {d : SimplexCategoryᵒᵖ}
    {a : (algDomain.{u} k I).obj d} (h : a ∈ (shapeEnd k I t ε).obj d)
    (h' : a ∈ (shapeEnd k I t ε').obj d) : ε = ε' := by
  obtain ⟨x, rfl⟩ := h
  obtain ⟨y, hy⟩ := h'
  by_contra hne
  have hz : (Fin.last _ : Fin ((I t).len + 1)) ≠ 0 := by
    rw [hI]
    decide
  have e (ε : Fin 2) (x) : toEnd I t ε t x = if ε = 0 then Fin.last _ else 0 :=
    congrArg (fun φ : I t ⟶ I t => φ x) (if_pos rfl)
  refine Checks.MoritaMapping.overMap_app_ne (i := t) (fun x y hxy => hne ?_) d x.2 y.2
    (congrArg Prod.snd hy.symm)
  rw [e, e] at hxy
  fin_cases ε <;> fin_cases ε'
  · rfl
  · exact absurd hxy hz
  · exact absurd hxy.symm hz
  · rfl

/-- The restriction to an end of a shape has the chains over this end as image. -/
theorem mem_range_levelDomainMap_toEnd {K : MultiSimplex (n + 1 + m)} {i : Fin n} {ε : Fin 2}
    {d : SimplexCategoryᵒᵖ} {z : (levelDomain.{u} n m (1 : ℕ) K).obj d} :
    z ∈ (Subcomplex.range (levelDomainMap.{u} (1 : ℕ)
      (toEnd K (Fin.castAdd m i.castSucc) ε))).obj d ↔
        z.1 ∈ (shapeEnd (1 : ℕ) (shapeOf K) i ε).obj d := by
  rw [levelDomainMap_toEnd_shape]
  exact ⟨fun ⟨y, hy⟩ => ⟨y.1, congrArg Prod.fst hy⟩, fun ⟨y, hy⟩ => ⟨(y, z.2), Prod.ext hy rfl⟩⟩

/-- Restriction to a part of a family of chains of algebras, as a map of three variables. -/
theorem familyMap_restrictPart (h : KeepsAlgebras π n k) (A : (algDomain.{u} k I).Subcomplex)
    (l : Fin m → SimplexCategory) {Q L : SSet.{u}}
    (F : L ⟶ (core ((ihom Q).obj (rowSections π k I l : SSet.{u})) : SSet.{u})) :
    familyMap (F ≫ coreMap ((ihom Q).map (restrictPart h A l))) = (A.ι ▷ Q) ▷ L ≫ familyMap F := by
  rw [familyMap, Category.assoc, reassoc_of% (coreMap_ι ((ihom Q).map (restrictPart h A l))),
    ← Functor.map_comp, restrictPart_ι, Functor.map_comp, totalMap, ← Category.assoc (core _).ι,
    ← Category.assoc F, MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_pre_app]
  rfl

end Parts

section PartFamilies

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)}
  {ι : Y ⟶ rowsAmbient 𝒱 n} {K : MultiSimplex (n + 1 + m)} {L : SSet.{u}}

/-- A map of three variables with values those of families of algebras is a family of chains of
sections over a part. -/
theorem exists_familyMap_eq_of_part (h : KeepsAlgebras π n (1 : ℕ))
    (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l)) (hι : IsAlgRowsEmbedding π ι)
    {A : (algDomain.{u} (1 : ℕ) (shapeOf K)).Subcomplex}
    {f : ((A : SSet.{u}) ⊗ stdSimplex.{u}.obj ((takeFunctor (n + 1) m).obj K (Fin.last n))) ⊗ L ⟶
      𝒱.obj (op ((dropFunctor (n + 1) m).obj K))}
    (hf : ∀ {d} (a : (A : SSet.{u}).obj d), ∃ G : L ⟶ (Y.obj (1 : ℕ)).obj (op K),
      ∀ b l, f.app d ((a, b), l) = (algHom ι G).app d ((a.1, b), l)) :
    ∃ F : L ⟶ (core ((ihom (stdSimplex.{u}.obj ((takeFunctor (n + 1) m).obj K (Fin.last n)))).obj
      (partSections π A ((dropFunctor (n + 1) m).obj K) : SSet.{u})) : SSet.{u}),
        familyMap F = f := by
  let q : 𝒱.obj (op ((dropFunctor (n + 1) m).obj K)) ⟶ NFin.{u} := π.app _
  have : InnerFibration q := (hπ _).1.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have := quasicategory_of_innerFibration q
  refine exists_familyMap_eq (q := q) (v := A.ι ≫ algBase (1 : ℕ) (shapeOf K))
    (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_) (fun b x => ?_) fun z e => ?_
  · obtain ⟨⟨a, b⟩, l⟩ := z
    obtain ⟨G, hG⟩ := hf a
    exact (congrArg (q.app d) (hG b l)).trans
      (congrArg (fun φ => φ.app d ((a.1, b), l)) (algHom_comp_proj hι G))
  · let φ := lift (inclAt (A : SSet.{u}) b) (SSet.const x) ≫ f
    refine ⟨homVertexEquiv _ _ (φ ≫ 𝒱.map (fromZero _).op), ?_⟩
    refine (Equiv.symm_apply_eq _).1 ?_
    rw [homVertexEquiv_symm_ihom_map, Equiv.symm_apply_apply, Category.assoc]
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun a => ?_
    obtain ⟨G, hG⟩ := hf a
    have e : φ.app d a = (lift (inclAt _ b) (SSet.const x) ≫ algHom ι G).app d a.1 := hG _ _
    exact (congrArg ((𝒱.map (fromZero _).op ≫ 𝒱.map (toZero _).op).app d) e).trans
      ((congrArg (fun φ => φ.app d a.1) (lift_comp_algHom_comp h hι G b x)).trans e.symm)
  · obtain ⟨a, b⟩ := z
    obtain ⟨G, hG⟩ := hf ((A : SSet.{u}).σ 0 a)
    refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_
      (isEquivalenceEdge_algHom hι hπ G (a.1, b) e)
    exact (hG _ e).symm

end PartFamilies

section Rows

variable {B : Type u} [Bicategory.{w, v} B] {n : ℕ}
  {π : rows B ⟶ (Functor.const _).obj NFin.{max u v w}}
  {Y : SegalGamma ⥤ NUpleSimplicialSpace.{max u v w} (n + 1 + 1)} {ι : Y ⟶ rowsAmbient (rows B) n}
  (h : KeepsAlgebras π n (1 : ℕ)) (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
  (hι : IsAlgRowsEmbedding π ι)

include h hπ hι

/-- A family of algebras over a horn extends to the simplex with given restriction to a part. -/
theorem exists_extension_of_part {K : MultiSimplex (n + 1 + 1)} {N : ℕ} {j : Fin (N + 2)}
    {g : (Λ[N + 1, j] : SSet.{max u v w}) ⟶ (Y.obj (1 : ℕ)).obj (op K)}
    {A : (algDomain.{max u v w} (1 : ℕ) (shapeOf K)).Subcomplex}
    {f : ((A : SSet) ⊗ stdSimplex.obj ((takeFunctor (n + 1) 1).obj K (Fin.last n))) ⊗
      (Δ[N + 1] : SSet.{max u v w}) ⟶ (rows B).obj (op ((dropFunctor (n + 1) 1).obj K))}
    (hf : ∀ {d} (a : (A : SSet).obj d), ∃ G : (Δ[N + 1] : SSet.{max u v w}) ⟶
      (Y.obj (1 : ℕ)).obj (op K), ∀ b l, f.app d ((a, b), l) = (algHom ι G).app d ((a.1, b), l))
    (hg : _ ◁ Λ[N + 1, j].ι ≫ f = (A.ι ▷ _) ▷ _ ≫ algHom ι g) :
    ∃ G : (Δ[N + 1] : SSet.{max u v w}) ⟶ (Y.obj (1 : ℕ)).obj (op K), Λ[N + 1, j].ι ≫ G = g ∧
      (A.ι ▷ _) ▷ _ ≫ algHom ι G = f := by
  obtain ⟨T, hT⟩ := exists_familyMap_eq_of_part h hπ hι hf
  obtain ⟨F, hF⟩ := exists_familyMap_eq_algHom hι g
  let l := (dropFunctor (n + 1) 1).obj K
  let q : (rows B).obj (op l) ⟶ NFin.{max u v w} := π.app _
  have : InnerFibration q := (hπ _).1.1
  have : Quasicategory (rowSections π (1 : ℕ) (shapeOf K) l : SSet) :=
    SectionKan.quasicategory_fullSections _ _ _
  have : Quasicategory (partSections π A l : SSet) :=
    SectionKan.quasicategory_fullSections _ _ _
  have : InnerFibration (restrictPart h A l) :=
    FieldTheoryResults.DefectTriple.innerFibration_restrict _ _ _
  have := fibration_coreMap_ihom_map (restrictPart h A l) (liftsEquivalences_restrictPart h A l hπ)
    (stdSimplex.obj ((takeFunctor (n + 1) 1).obj K (Fin.last n)))
  have sq : CommSq F Λ[N + 1, j].ι (coreMap ((ihom _).map (restrictPart h A l))) T := ⟨
    familyMap_injective (by rw [familyMap_restrictPart, familyMap_comp, hT, hF, hg])⟩
  obtain ⟨G, hG⟩ := exists_algHom_eq_familyMap hι sq.lift
  refine ⟨G, algHom_injective hι ?_, ?_⟩
  · rw [algHom_comp, hG, ← familyMap_comp, sq.fac_left, hF]
  · rw [hG, ← familyMap_restrictPart h, sq.fac_right, hT]

/-- In the direction of a shape, cells of algebras in the rows of a bicategory extend from horns to
simplices with given source and target. -/
theorem hasCellLiftsAt_shape {K : MultiSimplex (n + 1 + 1)} {t : Fin n}
    (hK : K (Fin.castAdd 1 t.castSucc) = ⦋1⦌) :
    HasCellLiftsAt (Y.obj (1 : ℕ)) K (Fin.castAdd 1 t.castSucc) := by
  intro N j g S hS hg hgc hSc
  obtain ⟨l₀⟩ := nonempty_horn.{max u v w} j
  have hd (i : Fin n) (ε : Fin 2) :
      IsIso ((dropFunctor (n + 1) 1).map (toEnd K (Fin.castAdd 1 i.castSucc) ε)) := by
    rw [dropFunctor_map_toEnd]
    infer_instance
  have hc {L : SSet.{max u v w}} {x : L ⟶ (Y.obj (1 : ℕ)).obj (op K)} (p : L _⦋0⦌)
      (hx : ∀ i < Fin.castAdd 1 t.castSucc, ∀ ε,
        IsConstantMap (x ≫ (Y.obj (1 : ℕ)).map (toEnd K i ε).op)) {d a} (b)
      (ha : a ∈ (shapeEndsBefore (1 : ℕ) (shapeOf K) t).obj d) (l l') :
      (algHom ι x).app d ((a, b), l) = (algHom ι x).app d ((a, b), l') := by
    obtain ⟨i, hi, ε, ha⟩ := mem_shapeEndsBefore.1 ha
    exact algHom_app_eq_of_comp_map (hd i ε) ((hx _ hi ε).eq_const p)
      (mem_range_levelDomainMap_toEnd.2 ha) l l'
  have hgS (ε : Fin 2) {d a} (b) (ha : a ∈ (shapeEnd (1 : ℕ) (shapeOf K) t ε).obj d)
      (l : (Λ[N + 1, j] : SSet).obj d) :
      (algHom ι g).app d ((a, b), l) = (algHom ι (S ε)).app d ((a, b), l.1) := by
    obtain ⟨z, hz⟩ := mem_range_levelDomainMap_toEnd.2 (show (a, b).1 ∈ _ from ha)
    have e := comp_algHom_eq_of_comp_map_eq (ι := ι) (hd t ε) (x := g) (y := Λ[N + 1, j].ι ≫ S ε)
      (by rw [Category.assoc, hS, hg])
    rw [algHom_comp] at e
    rw [← hz]
    exact congrArg (fun φ => φ.app d (z, l)) e
  have hI : shapeOf K t = ⦋1⦌ := hK
  obtain ⟨f, hfS, hfg⟩ := exists_glue_sides (g := algHom ι g) (S := fun ε => algHom ι (S ε))
    (C := shapeEndsBefore (1 : ℕ) (shapeOf K) t) (R := shapeEnd (1 : ℕ) (shapeOf K) t)
    (eq_of_mem_shapeEnd hI) (fun b ha => hc l₀ hgc b ha)
    (fun ε _ _ b ha => hc (Λ[N + 1, j].ι.app _ l₀) (fun i hi => hSc i hi ε) b ha) hgS
  obtain ⟨G, hGg, hGf⟩ := exists_extension_of_part h hπ hι (g := g) (f := f)
    (fun {d} a => by
      rcases mem_withSides.1 a.2 with ha | ⟨ε, ha⟩
      · refine ⟨SSet.const l₀ ≫ g, fun b l => ?_⟩
        rw [algHom_comp]
        exact hfg d _ b l _ a.2 ha
      · exact ⟨S ε, fun b l => hfS ε d _ b l a.2 ha⟩)
    (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => by
      obtain ⟨⟨a, b⟩, l⟩ := z
      rcases mem_withSides.1 a.2 with ha | ⟨ε, ha⟩
      · exact hfg d _ b l.1 l a.2 ha
      · exact (hfS ε d _ b l.1 a.2 ha).trans (hgS ε b ha l).symm)
  have hGS {ε d a} (ha : a ∈ (shapeEnd (1 : ℕ) (shapeOf K) t ε).obj d) (b l) :
      (algHom ι G).app d ((a, b), l) = (algHom ι (S ε)).app d ((a, b), l) :=
    have h := mem_withSides.2 (Or.inr ⟨ε, ha⟩)
    (congrArg (fun φ => φ.app d ((⟨a, h⟩, b), l)) hGf).trans (hfS ε d a b l h ha)
  have hGC {d a} (ha : a ∈ (shapeEndsBefore (1 : ℕ) (shapeOf K) t).obj d) (b l l') :
      (algHom ι G).app d ((a, b), l) = (algHom ι g).app d ((a, b), l') :=
    have h := mem_withSides.2 (Or.inl ha)
    (congrArg (fun φ => φ.app d ((⟨a, h⟩, b), l)) hGf).trans (hfg d a b l l' h ha)
  refine ⟨G, hGg, fun ε => ?_, fun i hi ε => ?_⟩
  · refine (comp_map_eq_of_comp_algHom_eq hι (y := S ε) ?_).trans (hS ε)
    exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z =>
      hGS (mem_range_levelDomainMap_toEnd (z := (levelDomainMap _ _).app d z.1).1 ⟨z.1, rfl⟩) _ _
  · obtain ⟨i, hit, rfl⟩ : ∃ i' < t, Fin.castAdd 1 i'.castSucc = i :=
      ⟨⟨i, (Fin.lt_def.1 hi).trans t.2⟩, hi, rfl⟩
    rw [comp_map_eq_const hι (fun d z hz l l' => by
      have ha := mem_shapeEndsBefore.2 ⟨i, hit, ε, mem_range_levelDomainMap_toEnd.1 hz⟩
      let l₁ := (SSet.const l₀ : (Δ[N + 1] : SSet) ⟶ _).app d l
      exact (hGC ha z.2 l l₁).trans (hGC ha z.2 l' l₁).symm) Λ[N + 1, j].ι l₀
        (hGg.symm ▸ (hgc _ hi ε).eq_const l₀)]
    exact isConstantMap_const _

end Rows

end ComparisonTheorems.TCPresentation
