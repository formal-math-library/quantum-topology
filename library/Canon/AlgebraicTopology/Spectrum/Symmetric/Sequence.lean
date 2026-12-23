import Canon.AlgebraicTopology.HomotopyColimit.Basic
import Canon.AlgebraicTopology.SimplicialSet.Pointed
import Canon.CategoryTheory.FintypeCat.Bimonoidal
import Canon.CategoryTheory.Functor.FreeDiagram
import Canon.CategoryTheory.Localization.Enriched.DiagramCategory
import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.FintypeCat
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.WithTerminal.Cone
import Mathlib.SetTheory.Cardinal.NatCard

universe u v w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace PointedSSet

/-- The map `X ⨿ Y → X × Y`, `x ↦ (x, ∗)`, `y ↦ (∗, y)`, whose image is the wedge
`X ∨ Y`. Its source is the unpointed coproduct `X ⨿ Y`, in which the two basepoints stay apart,
so it is not a monomorphism and not the arrow `X ∨ Y → X × Y`: that arrow is
`wedgeι`, and this map is `toWedge` followed by `wedgeι`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §3.8.8.
See more: Hovey–Shipley–Smith, Symmetric spectra, arXiv:math/9801077, §1.1 (auxiliary; the standard
notion is `wedgeι`).
Catalogue: ht-def-smash-product-2. -/
noncomputable def wedgeInclusion (X Y : PointedSSet.{u}) :
    X.right ⨿ Y.right ⟶ X.right ⊗ Y.right :=
  coprod.desc (lift (𝟙 _) (toUnit _ ≫ Y.hom)) (lift (toUnit _ ≫ X.hom) (𝟙 _))

/-- The smash product `X ∧ Y = (X × Y)/(X ∨ Y)`: the pushout of `X × Y ← X ⨿ Y → ∗`,
pointed at the collapsed wedge; functorial in both variables.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §3.8.8.
See more: Hovey–Shipley–Smith, Symmetric spectra, arXiv:math/9801077, §1.1.
Catalogue: ht-def-smash-product-2. -/
noncomputable def smash : PointedSSet.{u} × PointedSSet.{u} ⥤ PointedSSet.{u} where
  obj X := Under.mk (pushout.inr (wedgeInclusion X.1 X.2) (toUnit _))
  map f := Under.homMk (pushout.map _ _ _ _ (f.1.right ⊗ₘ f.2.right) (𝟙 _)
      (coprod.map f.1.right f.2.right)
      (by apply coprod.hom_ext <;> apply CartesianMonoidalCategory.hom_ext <;>
            simp only [wedgeInclusion, coprod.desc_comp, lift_map, Category.id_comp,
              Category.assoc, Under.w, coprod.inl_desc, coprod.inr_desc, lift_fst, lift_snd,
              coprod.map_desc, comp_lift, Category.comp_id, comp_toUnit_assoc])
      (toUnit_unique _ _)) ((pushout.inr_desc _ _ _).trans (Category.id_comp _))
  map_id _ := by
    apply Under.UnderMorphism.ext
    apply pushout.hom_ext <;> simp only [Under.mk_right, pushout.map, prod_id_fst,
      Under.id_right, prod_id_snd, tensorHom_id, id_whiskerRight, Category.id_comp,
      pushout.desc_inl_inr, Under.homMk_right, Category.comp_id]
  map_comp _ _ := by
    apply Under.UnderMorphism.ext
    apply pushout.hom_ext <;> simp only [Under.mk_right, pushout.map, prod_comp,
      Under.comp_right, Category.id_comp, Under.homMk_right, pushout.inl_desc,
      pushout.inl_desc_assoc, pushout.inr_desc, pushout.inr_desc_assoc, Category.assoc,
      tensorHom_comp_tensorHom_assoc]

/-- The symmetry `X ∧ Y → Y ∧ X`, `x ∧ y ↦ y ∧ x`, natural in `(X, Y)`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §3.8.8.
See more: Hovey–Shipley–Smith, Symmetric spectra, arXiv:math/9801077, §1.1.
Catalogue: ht-def-smash-product-2. -/
noncomputable def smashSwap : smash.{u} ⟶ CategoryTheory.Prod.swap _ _ ⋙ smash.{u} where
  app X := Under.homMk (pushout.map _ _ _ _ (β_ _ _).hom (𝟙 _)
      (coprod.desc coprod.inr coprod.inl)
      (by apply coprod.hom_ext <;> apply CartesianMonoidalCategory.hom_ext <;>
        simp only [Prod.swap_obj, wedgeInclusion, coprod.desc_comp, lift_braiding_hom,
          coprod.inl_desc, coprod.inr_desc, lift_fst, lift_snd]) (toUnit_unique _ _))
      ((pushout.inr_desc _ _ _).trans (Category.id_comp _))
  naturality _ _ _ := by
    apply Under.UnderMorphism.ext
    apply pushout.hom_ext <;> simp only [smash, prod_Hom, pushout.map, Functor.comp_obj,
      Prod.swap_obj, Under.mk_right, Category.id_comp, Under.comp_right, Under.homMk_right,
      pushout.inl_desc_assoc, Category.assoc, pushout.inl_desc, pushout.inr_desc_assoc,
      pushout.inr_desc, BraidedCategory.braiding_naturality_assoc, Functor.comp_map,
      Prod.swap_map]

/-- The wedge `X ∨ Y`: a simplicial subset of `X × Y`, described as a union of two pieces and
taken here as the range of `wedgeInclusion X Y`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §3.8.8.
See more: Hovey–Shipley–Smith, Symmetric spectra, arXiv:math/9801077, §1.1.
Catalogue: ht-def-smash-product-2. -/
noncomputable def wedge (X Y : PointedSSet.{u}) : SSet.{u} :=
  SSet.Subcomplex.range (wedgeInclusion X Y)

/-- The inclusion `X ∨ Y → X × Y` of the wedge, the top arrow of (3.8.8.2).
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §3.8.8.
See more: Hovey–Shipley–Smith, Symmetric spectra, arXiv:math/9801077, §1.1.
Catalogue: ht-def-smash-product-2. -/
noncomputable def wedgeι (X Y : PointedSSet.{u}) : wedge X Y ⟶ X.right ⊗ Y.right :=
  (SSet.Subcomplex.range (wedgeInclusion X Y)).ι

/-- The map `X ⨿ Y → X ∨ Y` through which `wedgeInclusion` factors, identifying the two
basepoints.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §3.8.8.
See more: Hovey–Shipley–Smith, Symmetric spectra, arXiv:math/9801077, §1.1 (auxiliary; the standard
notion is `wedgeι`).
Catalogue: ht-def-smash-product-2. -/
noncomputable def toWedge (X Y : PointedSSet.{u}) : X.right ⨿ Y.right ⟶ wedge X Y :=
  SSet.Subcomplex.toRange (wedgeInclusion X Y)

/-- The inclusion of the wedge is a monomorphism.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §3.8.8.
See more: Hovey–Shipley–Smith, Symmetric spectra, arXiv:math/9801077, §1.1.
Catalogue: ht-def-smash-product-2. -/
instance mono_wedgeι (X Y : PointedSSet.{u}) : Mono (wedgeι X Y) :=
  inferInstanceAs (Mono (SSet.Subcomplex.range (wedgeInclusion X Y)).ι)

/-- `X ⨿ Y → X ∨ Y` is an epimorphism.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §3.8.8.
See more: Hovey–Shipley–Smith, Symmetric spectra, arXiv:math/9801077, §1.1 (auxiliary; the standard
notion is `wedgeι`).
Catalogue: ht-def-smash-product-2. -/
instance epi_toWedge (X Y : PointedSSet.{u}) : Epi (toWedge X Y) :=
  inferInstanceAs (Epi (SSet.Subcomplex.toRange (wedgeInclusion X Y)))

end PointedSSet

/-- A symmetric sequence in `C`: a functor `Σ ⥤ C`, i.e. objects `X₀, X₁, …` with a left
action of `Σₙ` on `Xₙ`; maps are families of equivariant maps (`Σ(m, n) = ∅` for `m ≠ n`).
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 2.1.1.
Catalogue: ht-def-symmetric-sequence. -/
abbrev SymmetricSequence (C : Type u) [Category.{v} C] : Type (max u v) :=
  PermutationCategory ⥤ C

namespace CategoryTheory.PermutationCategory

/-- The comparison functor `Σ → core(FintypeCat)`, `n ↦ {0, …, n - 1}`, a bijection going to
the induced isomorphism of finite sets; `Σ` is a skeleton of the groupoid of finite sets and
bijections.
See more: Hovey–Shipley–Smith, Symmetric spectra, Remark 2.1.5.
Catalogue: ht-con-tensor-product-and-twist-isomorphism-via-functors-on-finite. -/
def toCoreFintypeCat : PermutationCategory ⥤ Core FintypeCat.{0} where
  obj n := ⟨FintypeCat.of (Fin n.len)⟩
  map e := ⟨FintypeCat.equivEquivIso e⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The retraction `core(FintypeCat) → Σ`, `A ↦ |A|`, a bijection `A ≃ B` going to
`Fin |A| ≃ A ≃ B ≃ Fin |B|` through the chosen enumerations `Finite.equivFin`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Remark 2.1.5.
Catalogue: ht-con-tensor-product-and-twist-isomorphism-via-functors-on-finite. -/
noncomputable def ofCoreFintypeCat : Core FintypeCat.{0} ⥤ PermutationCategory where
  obj A := ⟨Nat.card A.of⟩
  map {A B} f := ((Finite.equivFin A.of).symm.trans
    ((FintypeCat.equivEquivIso.symm f.iso).trans (Finite.equivFin B.of)) :
      Fin (Nat.card A.of) ≃ Fin (Nat.card B.of))
  map_id _ := Equiv.ext fun _ => by
    simp only [coreCategory_id_iso, Equiv.trans_apply, FintypeCat.equivEquivIso_symm_apply_apply,
      Iso.refl_hom, id_apply, Equiv.apply_symm_apply]
    rfl
  map_comp _ _ := Equiv.ext fun _ => by
    change _ = Equiv.trans _ _ _
    simp only [coreCategory_comp_iso, Equiv.trans_apply,
      FintypeCat.equivEquivIso_symm_apply_apply, Iso.trans_hom, comp_apply,
      Equiv.symm_apply_apply]

end CategoryTheory.PermutationCategory

namespace SymmetricSequence

variable (C : Type u) [Category.{v} C]

/-- The evaluation functor `Evₙ : C^Σ → C`, `X ↦ Xₙ`, forgetting the `Σₙ`-action.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 2.1.7 (evaluation functor Ev_n).
Catalogue: ht-def-evaluation-functor. -/
abbrev eval (n : ℕ) : SymmetricSequence C ⥤ C := (evaluation PermutationCategory C).obj ⟨n⟩

/-- The extension of a symmetric sequence to the groupoid of finite sets and bijections,
`X ↦ (A ↦ X_{|A|})`, restriction along `ofCoreFintypeCat`; its restriction along
`toCoreFintypeCat` is `X` again.
See more: Hovey–Shipley–Smith, Symmetric spectra, Remark 2.1.5.
Catalogue: ht-con-tensor-product-and-twist-isomorphism-via-functors-on-finite. -/
noncomputable def extendToFinite : SymmetricSequence C ⥤ (Core FintypeCat.{0} ⥤ C) :=
  (Functor.whiskeringLeft _ _ C).obj PermutationCategory.ofCoreFintypeCat

/-- The free functor `G_n : C → C^Σ`, left adjoint to `Evₙ`: `(G_n K)_m = ∐_{Σ(n,m)} K`, so
`(G_n K)_n = (Σₙ)₊ ∧ K` and `(G_n K)_m` is initial (in `S∗` the point) for `m ≠ n`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 2.1.7 (free functor G_n); amplified
in the paragraph following it.
Catalogue: ht-def-free-representable-symmetric-sequence-functor. -/
noncomputable abbrev free [∀ a b : PermutationCategory, HasCoproductsOfShape (a ⟶ b) C]
    (n : ℕ) : C ⥤ SymmetricSequence C :=
  evaluationLeftAdjoint C ⟨n⟩

/-- Level `W`-equivalences: `f : X → Y` with every `fₙ` in `W`. HSS's level equivalences are
the case `C = S∗`, `W` = the maps whose underlying maps of simplicial sets are weak equivalences
(`levelWeakEquivalences`).
See more: Hovey–Shipley–Smith, Symmetric spectra, §2.1, unnumbered, p. 13, prose (immediately
after Proposition 2.1.8).
Catalogue: ht-def-level-equivalence-2. -/
def levelEquivalences (W : MorphismProperty C) : MorphismProperty (SymmetricSequence C) :=
  W.functorCategory PermutationCategory

/-- HSS's level equivalences: the maps `f` of symmetric sequences of pointed simplicial sets
such that every `fₙ` is a weak equivalence of underlying simplicial sets.
See more: Hovey–Shipley–Smith, Symmetric spectra, §2.1, unnumbered, p. 13, prose (immediately
after Proposition 2.1.8).
Catalogue: ht-def-level-equivalence-2. -/
def levelWeakEquivalences : MorphismProperty (SymmetricSequence PointedSSet.{u}) :=
  levelEquivalences PointedSSet.{u} fun _ _ f => SSet.IsWeakEquivalence f.right

/-- The smash product `X ∧ K` with a pointed simplicial set: `(X ∧ K)ₙ = Xₙ ∧ K` with
`Σₙ` acting on `Xₙ` and trivially on `K`; functorial in `K` and `X`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 2.1.7 (smash product X ∧ K).
Catalogue: ht-def-smash-product-of-a-symmetric-sequence-with-a-pointed-simplic. -/
noncomputable def smashRight :
    PointedSSet.{u} ⥤ SymmetricSequence PointedSSet.{u} ⥤ SymmetricSequence PointedSSet.{u} :=
  (Functor.curry.obj PointedSSet.smash).flip ⋙ Functor.whiskeringRight _ _ _

/-- The external smash product `(p, q) ↦ Xₚ ∧ Y_q`, a functor `Σ × Σ → S∗`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 2.1.3.
Catalogue: ht-def-day-convolution-tensor-product-of-symmetric-sequences. -/
noncomputable def externalSmash :
    SymmetricSequence PointedSSet.{u} × SymmetricSequence PointedSSet.{u} ⥤
      (PermutationCategory × PermutationCategory ⥤ PointedSSet.{u}) :=
  prodFunctor ⋙ (Functor.whiskeringRight _ _ _).obj PointedSSet.smash

/-- The tensor product `X ⊗ Y`: the Day convolution, the pointwise left Kan extension of
`(p, q) ↦ Xₚ ∧ Y_q` along `⊗ : Σ × Σ → Σ`, so
`(X ⊗ Y)ₙ = ⋁_{p+q=n} (Σₙ)₊ ∧_{Σₚ×Σ_q} Xₚ ∧ Y_q`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 2.1.3.
See more: Hovey–Shipley–Smith, Symmetric spectra, Remark 2.1.5.
Catalogue: ht-def-day-convolution-tensor-product-of-symmetric-sequences. -/
noncomputable def dayConvolution :
    SymmetricSequence PointedSSet.{u} × SymmetricSequence PointedSSet.{u} ⥤
      SymmetricSequence PointedSSet.{u} :=
  externalSmash ⋙ (tensor PermutationCategory).lan

/-- The twist `τ : X ⊗ Y → Y ⊗ X`, induced on the summand `Xₚ ∧ Y_q` by
`x ∧ y ↦ y ∧ x` into `(Y ⊗ X)_{q+p}` followed by the shuffle
`ρ_{q,p} = β_{q,p} : q + p → p + q` (`finAddFlip`).
See more: Hovey–Shipley–Smith, Symmetric spectra, §2.1, unnumbered (following Proposition 2.1.4).
See more: Hovey–Shipley–Smith, Symmetric spectra, Remark 2.1.5.
Catalogue: ht-def-twist-isomorphism-symmetry-natural-transformation-of-a-monoi. -/
noncomputable def twist (X Y : SymmetricSequence PointedSSet.{u}) :
    dayConvolution.obj (X, Y) ⟶ dayConvolution.obj (Y, X) :=
  Functor.descOfIsLeftKanExtension _ ((tensor _).lanUnit.app (externalSmash.obj (X, Y))) _
    (Functor.whiskerLeft (X.prod Y) PointedSSet.smashSwap ≫
      Functor.whiskerLeft (CategoryTheory.Prod.swap _ _)
        ((tensor _).lanUnit.app (externalSmash.obj (Y, X))) ≫
      Functor.whiskerRight (NatTrans.mk (fun p => (β_ p.2 p.1).hom)
          (fun _ _ f => BraidedCategory.braiding_naturality f.2 f.1) :
        CategoryTheory.Prod.swap _ _ ⋙ tensor PermutationCategory ⟶ tensor PermutationCategory)
        (dayConvolution.obj (Y, X)))

/-- The constant map `X → ∗ → Y` of symmetric sequences of pointed simplicial sets.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 2.1.7 (mapping space Map_{S∗^Σ}).
Catalogue: ht-def-mapping-space-simplicial-enrichment. -/
def constHom (X Y : SymmetricSequence PointedSSet.{u}) : X ⟶ Y where
  app n := Under.homMk (toUnit _ ≫ (Y.obj n).hom)
    (by simp only [comp_toUnit_assoc, toUnit_unit, Category.id_comp])
  naturality _ _ f := Under.UnderMorphism.ext (by
    simp only [Under.comp_right, Under.homMk_right, comp_toUnit_assoc, Category.assoc, Under.w])

/-- `Map(X, Y)`, contravariant in `X`: the `k`-simplices are the maps `X ∧ Δ[k]₊ → Y`,
based at the constant maps; `K₊` is Canon's `disjointBasepoint SSet`
(ht-con-disjoint-basepoint-functor).
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 2.1.7 (mapping space Map_{S∗^Σ}).
Catalogue: ht-def-mapping-space-simplicial-enrichment. -/
noncomputable def mappingSpace (Y : SymmetricSequence PointedSSet.{u}) :
    (SymmetricSequence PointedSSet.{u})ᵒᵖ ⥤ PointedSSet.{u} :=
  have key {A B : SymmetricSequence PointedSSet.{u}} (h : A ⟶ B) :
      h ≫ constHom B Y = constHom A Y :=
    NatTrans.ext (funext fun _ => Under.UnderMorphism.ext (by
      simp only [constHom, NatTrans.comp_app, Under.comp_right, Under.homMk_right,
        comp_toUnit_assoc]))
  Under.lift ((SSet.stdSimplex ⋙ disjointBasepoint SSet.{u} ⋙ smashRight).flip.op ⋙
      Functor.opHom _ _ ⋙ (Functor.whiskeringRight _ _ _).obj (yoneda.obj Y))
    { app := fun _ => { app := fun _ => ↾fun _ => constHom _ _,
                        naturality := fun _ _ _ => by
                          ext
                          simp only [Functor.comp_obj, Functor.op_obj, Functor.opHom_obj,
                            Functor.whiskeringRight_obj_obj, Functor.flip_obj_obj,
                            yoneda_obj_obj, Functor.const_obj_obj, Monoidal.tensorUnit_obj,
                            Monoidal.tensorUnit_map, Category.id_comp, TypeCat.hom_ofHom,
                            TypeCat.Fun.toFun_apply, TypeCat.Fun.coe_mk, Functor.comp_map,
                            Functor.op_map, Functor.flip_obj_map, yoneda_obj_map,
                            Quiver.Hom.unop_op, comp_apply, key] },
      naturality := fun _ _ _ => by
        ext
        simp only [Functor.comp_obj, Functor.op_obj, Functor.opHom_obj,
          Functor.whiskeringRight_obj_obj, Functor.flip_obj_obj, yoneda_obj_obj,
          Functor.const_obj_obj, Monoidal.tensorUnit_obj, Functor.const_obj_map,
          Category.id_comp, TypeCat.hom_ofHom, TypeCat.Fun.toFun_apply, TypeCat.Fun.coe_mk,
          Functor.comp_map, Functor.op_map, Functor.whiskeringRight_obj_map, NatTrans.comp_app,
          Functor.whiskerRight_app, Functor.opHom_map_app, Quiver.Hom.unop_op,
          Functor.flip_map_app, yoneda_obj_map, comp_apply, key] }

/-- The representable symmetric sequences `Σ[n]₊ = Σ(n, −)₊`, contravariant in `n`; `K₊`
is Canon's `disjointBasepoint SSet` (ht-con-disjoint-basepoint-functor).
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 2.1.7 (free functor G_n); amplified
in the paragraph following it.
Catalogue: ht-def-free-representable-symmetric-sequence-functor. -/
noncomputable def representable :
    PermutationCategoryᵒᵖ ⥤ SymmetricSequence PointedSSet.{u} :=
  coyoneda ⋙ (Functor.whiskeringRight _ _ _).obj (uliftFunctor.{u} ⋙
    (Functor.const SimplexCategoryᵒᵖ : Type u ⥤ SSet.{u}) ⋙ disjointBasepoint SSet.{u})

/-- The internal hom `Hom^Σ(X, Y)`, with `Hom^Σ(X, Y)ₙ = Map(X ⊗ Σ[n]₊, Y)`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 2.1.10.
Catalogue: ht-def-internal-hom-of-symmetric-sequences. -/
noncomputable def internalHom (X Y : SymmetricSequence PointedSSet.{u}) :
    SymmetricSequence PointedSSet.{u} :=
  (representable ⋙ (Functor.curry.obj dayConvolution).obj X).rightOp ⋙ mappingSpace Y

end SymmetricSequence
