import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.LeadingFamily
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.LeadingBase

/-!
# Families of levels on the pairs of bases

When the leading block has lengths at most one and relative tensor products are good, a section
over the base of the levels at the block joined with other indices is a family of levels exactly
when the section of algebras of the shape of the block that it gives is.

## Main results

* `HigherCat.Bridge.isFamily_leadingFamilyBlocks_iff`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory
open CartesianMonoidalCategory (fst snd lift)
open Canon (MultiSimplex NerveSection IsStablyCompositeLevel)
open Canon.MultiSimplex (joinLeadingOp)
open Canon.NerveSection (pairMap)
open Canon.SymmetricMonoidalQuasicategory (leadingShape)

namespace HigherCat.Bridge

/-- A bijective pairing stays bijective beside a third factor. -/
theorem bijective_lift_pairing {K P X D : SSet.{0}} {u : K ⊗ X ⟶ D} {k : SimplexCategoryᵒᵖ}
    (hu : Function.Bijective (u.app k)) :
    Function.Bijective
      ((lift (lift (fst _ _ ≫ fst K P) (snd _ X) ≫ u) (fst _ _ ≫ snd K P)).app k) :=
  ⟨fun _ _ e => Prod.ext
      (Prod.ext (congrArg Prod.fst (hu.1 (congrArg Prod.fst e :) :) :) (congrArg Prod.snd e :))
      (congrArg Prod.snd (hu.1 (congrArg Prod.fst e :) :) :),
    fun z => ⟨(((hu.2 z.1).choose.1, z.2), (hu.2 z.1).choose.2),
      Prod.ext (hu.2 z.1).choose_spec rfl⟩⟩

/-- A map out of a product commutes with the maps of simplices, component by component. -/
theorem app_map_pair {A B C : SSet.{0}} (F : A ⊗ B ⟶ C) {j k : SimplexCategoryᵒᵖ} (c : A.obj j)
    (x : B.obj j) (d : j ⟶ k) :
    F.app k ((A.map d c, B.map d x) : (A ⊗ B).obj k) =
      C.map d (F.app j ((c, x) : (A ⊗ B).obj j)) :=
  NatTrans.naturality_apply F d ((c, x) : (A ⊗ B).obj j)

section

variable {I : Type} [SmallCategory I] {F : I ⥤ SSet.{u}} {X Y : SSet.{0}} {p : Y ⟶ nerve I}
  {J : X ⟶ Y}

/-- Restriction of sections along a bijection is injective. -/
theorem pullback_injective_of_bijective (hJ : ∀ k, Function.Bijective (J.app k)) :
    Function.Injective (fun T : NerveSection p F => T.pullback J) :=
  fun _ _ h => NerveSection.ext (funext fun k => funext fun y => by
    obtain ⟨z, rfl⟩ := (hJ k).2 y
    exact congrArg (fun R : NerveSection (J ≫ p) F => R.app z) h)

/-- Restriction of sections along a bijection is surjective. -/
theorem exists_pullback_eq_of_bijective (hJ : ∀ k, Function.Bijective (J.app k))
    (U : NerveSection (J ≫ p) F) : ∃ T : NerveSection p F, T.pullback J = U := by
  obtain ⟨s, hs⟩ := NerveSection.exists_of_cover (p := p) (fun _ : Unit => J) (Q := ⊤)
    (fun _ _ _ => trivial) (fun {k} y _ => ⟨(), (hJ k).2 y⟩) (fun _ => U)
    (fun _ _ k y y' e => by
      obtain rfl := (hJ k).1 e
      rfl)
  exact ⟨s.pullback (SSet.Subcomplex.lift (𝟙 _) (by simp)),
    NerveSection.ext (funext fun k => funext fun x => hs () x)⟩

end

variable {r m : ℕ} (a : MultiSimplex r) (v : MultiSimplex (m + 1))

/-- The pairs of bases with parameters. -/
noncomputable def leadingParamMap (P : SSet.{0}) :
    ((levelBase m).obj v ⊗ P) ⊗ nerve (Over a)ᵒᵖ ⟶
      (levelBase (r + m)).obj ((leadingIndex a m).obj v) ⊗ P :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ leadingBaseMap a v) (fst _ _ ≫ snd _ _)

/-- The values of the pairs of bases with parameters. -/
theorem leadingParamMap_app (P : SSet.{0}) {k : SimplexCategoryᵒᵖ}
    (z : (((levelBase m).obj v ⊗ P) ⊗ nerve (Over a)ᵒᵖ).obj k) :
    (leadingParamMap a v P).app k z =
      ((leadingBaseMap a v).app k ((z.1.1, z.2) :
        ((levelBase m).obj v ⊗ nerve (Over a)ᵒᵖ).obj k), z.1.2) :=
  rfl

/-- The pairs of bases with parameters cover bijectively. -/
theorem bijective_leadingParamMap (P : SSet.{0}) (k : SimplexCategoryᵒᵖ) :
    Function.Bijective ((leadingParamMap a v P).app k) :=
  bijective_lift_pairing (bijective_leadingBaseMap a v k)

variable {a v} {P : SSet.{0}} (S : Canon.SymmetricMonoidalQuasicategory.{u})
  {j : Canon.SegalGamma}

/-- A family of levels of the stage of a block, on the pairs of bases. -/
noncomputable abbrev leadingFamilyBlocks
    (T : NerveSection (fst ((levelBase (r + m)).obj ((leadingIndex a m).obj v)) P ≫
      baseProjection ((leadingIndex a m).obj v)) ((S.gridDiagram (r + m)).obj j)) :
    NerveSection (pairMap (fst ((levelBase m).obj v) P ≫ baseProjection v) (leadingShape a) ≫
      nerveMap (joinLeadingOp m r)) ((S.gridDiagram (r + m)).obj j) :=
  T.pullback (leadingParamMap a v P)

theorem leadingFamilyBlocks_injective :
    Function.Injective (leadingFamilyBlocks (a := a) (v := v) (P := P) S (j := j)) :=
  pullback_injective_of_bijective (bijective_leadingParamMap a v P)

/-- Every section on the pairs of bases is a family of levels of the stage of the block. -/
theorem exists_leadingFamilyBlocks_eq
    (U : NerveSection (pairMap (fst ((levelBase m).obj v) P ≫ baseProjection v) (leadingShape a) ≫
      nerveMap (joinLeadingOp m r)) ((S.gridDiagram (r + m)).obj j)) :
    ∃ T, leadingFamilyBlocks (a := a) (v := v) S T = U :=
  exists_pullback_eq_of_bijective (F := (S.gridDiagram (r + m)).obj j)
    (p := fst _ P ≫ baseProjection ((leadingIndex a m).obj v)) (bijective_leadingParamMap a v P) U

variable {T : NerveSection (fst ((levelBase (r + m)).obj ((leadingIndex a m).obj v)) P ≫
    baseProjection ((leadingIndex a m).obj v)) ((S.gridDiagram (r + m)).obj j)}
  (i : (SSet.stdSimplex.{0}.obj (v (Fin.last m))) _⦋0⦌) (b : P _⦋0⦌)

variable (T) in
/-- A family of levels of the stage of a block at a vertex, over the maps into the joined first
indices. -/
noncomputable def leadingAtVertex :
    NerveSection (nerveMap (Over.forget ((MultiSimplex.joinIndex r m).obj
      (a, (MultiSimplex.firstIndices m).obj v))).op) ((S.gridDiagram (r + m)).obj j) :=
  (NerveSection.atParam (p := nerveMap (Over.forget _).op) (T.atParam b)
    ((SSet.stdSimplex.map ((eqToHom (leadingIndex_last a m)).app v)).app _ i)).pullback
      (nerveMap (Over.map ((eqToHom (leadingIndex_firstIndices a m)).app v)).op)

/-- At a vertex the pairs of bases give the pairs of chains. -/
theorem leadingBlocks_leadingAtVertex :
    S.leadingBlocks (leadingAtVertex S T i b) = (leadingFamilyBlocks S T).pullback
      ((lift (𝟙 _) (SSet.const i) ≫ lift (𝟙 _) (SSet.const b)) ▷ _) :=
  NerveSection.ext (funext fun k => funext fun x => by
    refine eq_of_heq (NerveSection.app_congr_heq T (Prod.ext (Prod.ext rfl ?_) rfl))
    exact (NatTrans.naturality_apply (SSet.stdSimplex.map ((eqToHom (leadingIndex_last a m)).app v))
      (SimplexCategory.const k.unop ⦋0⦌ 0).op i).symm)

/-- Moved to the joined first indices, stably composite algebras stay so, and conversely. -/
theorem isStablyComposite_leadingAtVertex_iff :
    (leadingAtVertex S T i b).IsStablyComposite ↔
      NerveSection.IsStablyComposite (NerveSection.atParam
        (p := nerveMap (Over.forget _).op) (T.atParam b)
          ((SSet.stdSimplex.map ((eqToHom (leadingIndex_last a m)).app v)).app _ i)) :=
  NerveSection.isStablyComposite_pullback_eqToHom_iff _
    (eqToHom_app (leadingIndex_firstIndices a m) v) _

variable {i b}

/-- A family of levels of the stage of a block inverts the inert edges of the block. -/
theorem invertsLeading_leadingFamilyBlocks
    (hT : NerveSection.IsFamily IsStablyCompositeLevel T) :
    S.InvertsLeading (leadingFamilyBlocks S T) := by
  rintro ⟨⟨z, i⟩, b⟩ e he
  have h := Canon.SymmetricMonoidalQuasicategory.invertsLeading_leadingBlocks
    ((isStablyComposite_leadingAtVertex_iff S (T := T) i b).2 (hT.1 b _)).1 z e he
  rw [leadingBlocks_leadingAtVertex] at h
  exact h

/-- The values on the pairs of bases are those at their images. -/
theorem isEquivalenceEdge_leadingFamilyBlocks_iff
    (z : (((levelBase m).obj v ⊗ P) ⊗ nerve (Over a)ᵒᵖ) _⦋1⦌) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((leadingFamilyBlocks S T).app (m := op ⦋1⦌) z)) ↔
      SSet.IsEquivalenceEdge_o
        (SSet.Edge.mk' (T.app (m := op ⦋1⦌) ((leadingParamMap a v P).app _ z))) :=
  Iff.rfl

variable {s : NerveSection (fst ((levelBase m).obj v) P ≫ baseProjection v)
  (((S.shapeAlgebras (leadingShape a)).gridDiagram m).obj j)}
  (hs : S.leadingJoin s = leadingFamilyBlocks S T) (ha : ∀ i, (a i).len ≤ 1) (hm : 1 ≤ m)
  (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn 1))

include hs ha hm hgood

/-- Beside a block of lengths at most one the levels of the stage of the block at a parameter are
those of algebras of its shape. -/
theorem isStablyCompositeLevel_leadingFamilyBlocks_iff (b : P _⦋0⦌) :
    IsStablyCompositeLevel (T.atParam b) ↔ IsStablyCompositeLevel (s.atParam b) := by
  have hiff : ∀ (i : (SSet.stdSimplex.{0}.obj (v (Fin.last m))) _⦋0⦌),
      (leadingAtVertex S T i b).IsStablyComposite ↔ NerveSection.IsStablyComposite
        (NerveSection.atParam (p := nerveMap (Over.forget _).op) (s.atParam b) i) := fun i =>
    S.isStablyComposite_leadingJoin_iff (s := NerveSection.atParam
        (p := nerveMap (Over.forget ((MultiSimplex.firstIndices m).obj v)).op) (s.atParam b) i)
      ((congrArg (fun R => NerveSection.pullback R
        ((lift (𝟙 _) (SSet.const i) ≫ lift (𝟙 _) (SSet.const b)) ▷ _)) hs).trans
          (leadingBlocks_leadingAtVertex S i b).symm) ha hm hgood
  refine ⟨fun h i => (hiff i).1 ((isStablyComposite_leadingAtVertex_iff S i b).2 (h _)),
    fun h i' => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, (SSet.stdSimplex.map
      ((eqToHom (leadingIndex_last a m)).app v)).app _ i = i' :=
    ((isIso_iff_bijective _).1 ((NatTrans.isIso_iff_isIso_app _).1
      ((SSet.stdSimplex.{0}.mapIso
        ((eqToIso (leadingIndex_last a m)).app v)).isIso_hom) _)).2 i'
  exact (isStablyComposite_leadingAtVertex_iff S i b).1 ((hiff i).2 (h i))

omit ha hm hgood

/-- An edge at a vertex of the base is an equivalence beside every vertex of the block. -/
theorem isEquivalenceEdge_of_leadingFamilyBlocks
    (hT : NerveSection.IsFamily IsStablyCompositeLevel T) (b : P _⦋1⦌)
    (c : ((levelBase m).obj v) _⦋0⦌) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (m := op ⦋1⦌)
      ((((levelBase m).obj v).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op c, b) :
        ((levelBase m).obj v ⊗ P) _⦋1⦌))) := by
  refine S.isEquivalenceEdge_of_leadingJoin s _ fun x => ?_
  rw [hs]
  let d := (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
  let z : (((levelBase m).obj v ⊗ P) ⊗ nerve (Over a)ᵒᵖ) _⦋1⦌ :=
    ((((levelBase m).obj v).map d c, b), (nerve (Over a)ᵒᵖ).map d x)
  have h₁ : ((leadingParamMap a v P).app _ z).1 =
      ((levelBase (r + m)).obj ((leadingIndex a m).obj v)).map d
        ((leadingBaseMap a v).app _ (c, x)) :=
    (congrArg Prod.fst (leadingParamMap_app a v P z)).trans
      (app_map_pair (leadingBaseMap a v) c x d)
  exact (isEquivalenceEdge_leadingFamilyBlocks_iff S z).2 (hT.2 _ ⟨_, h₁⟩)

/-- An edge at a vertex of the base of the stage is an equivalence. -/
theorem isEquivalenceEdge_of_leadingJoin_family
    (h : NerveSection.IsFamily IsStablyCompositeLevel s)
    (c : ((levelBase m).obj v) _⦋0⦌) (x : (nerve (Over a)ᵒᵖ) _⦋0⦌) (b : P _⦋1⦌) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (T.app (m := op ⦋1⦌)
      ((((levelBase (r + m)).obj ((leadingIndex a m).obj v)).map
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op ((leadingBaseMap a v).app (op ⦋0⦌) (c, x)), b) :
          ((levelBase (r + m)).obj ((leadingIndex a m).obj v) ⊗ P) _⦋1⦌))) := by
  let d := (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
  have hx : (nerve (Over a)ᵒᵖ).map d x ∈
      Canon.SymmetricMonoidalQuasicategory.inertEdges (leadingShape a) :=
    MultiSimplex.inert_map_of_fin_one (Over.forget a).op x (i := 0) (i' := 0) (𝟙 _)
  have hj := S.isEquivalenceEdge_leadingJoin s
    (h.2 ((((levelBase m).obj v).map d c, b) : ((levelBase m).obj v ⊗ P) _⦋1⦌) ⟨c, rfl⟩) hx
  rw [hs] at hj
  replace hj := (isEquivalenceEdge_leadingFamilyBlocks_iff S _).1 hj
  have key : ∀ z z', z = z' →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (T.app (m := op ⦋1⦌) z)) →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (T.app (m := op ⦋1⦌) z')) := by
    rintro z _ rfl h
    exact h
  refine key _ _ ?_ hj
  refine (leadingParamMap_app a v P _).trans (Prod.ext ?_ ?_)
  · exact app_map_pair (leadingBaseMap a v) c x d
  · rfl

include ha hm hgood

/-- Beside a block of lengths at most one the families of levels of the stage of the block are
the families of levels of algebras of its shape. -/
theorem isFamily_leadingFamilyBlocks_iff :
    NerveSection.IsFamily IsStablyCompositeLevel T ↔
      NerveSection.IsFamily IsStablyCompositeLevel s := by
  refine ⟨fun hT => ⟨fun b => ?_, fun e ⟨c, hc⟩ => ?_⟩, fun h => ⟨fun b => ?_, ?_⟩⟩
  · exact (isStablyCompositeLevel_leadingFamilyBlocks_iff S hs ha hm hgood b).1 (hT.1 b)
  · obtain ⟨y, b⟩ := e
    obtain rfl : y = _ := hc
    exact isEquivalenceEdge_of_leadingFamilyBlocks S hs hT b c
  · exact (isStablyCompositeLevel_leadingFamilyBlocks_iff S hs ha hm hgood b).2 (h.1 b)
  · rintro ⟨y, b⟩ ⟨c', hc⟩
    obtain ⟨⟨c, x⟩, rfl⟩ := (bijective_leadingBaseMap a v (op ⦋0⦌)).2 c'
    obtain rfl : y = _ := hc
    exact isEquivalenceEdge_of_leadingJoin_family S hs h c x b

end HigherCat.Bridge
