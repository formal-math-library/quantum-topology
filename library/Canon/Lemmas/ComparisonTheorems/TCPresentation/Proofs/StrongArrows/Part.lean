/-
The strong part of the Γ-object of composite algebras in rows is equivalent to it.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.FibrantEnds.Starts
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Rows.UpleSegal
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.StrongArrows.Values
import Canon.Lemmas.ComparisonTheorems.TCPresentation.RexOp.SymmetricMonoidal
import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.PartCriterion
import Canon.TensorCat.TC.Presentation.MoritaTC

/-!
# The strong part of the composite algebras in rows

Let `Y` be the `Γ`-object of composite algebras in the rows of a symmetric monoidal
`(∞, 1 + m)`-category.  An isomorphism between two chains of maps of algebras has as its value at a
vertex an isomorphism of algebras in a row.  It is up to homotopy one of the row at `(0, …, 0)`, so
that the strong part of `Y`, in which all these values are, is equivalent to `Y`.

## Main results

* `ComparisonTheorems.TCPresentation.strongPart.mem_level_iff_mem_valuesPart`: the strong part in terms of
  chains of algebras.
* `ComparisonTheorems.TCPresentation.strongPart.isWeakEquivalence_inclusion`: its inclusion is a weak
  equivalence.
* `ComparisonTheorems.TCPresentation.strongPart.isWeakEquivalence_inclusion_rex`: the case of the finitely
  cocomplete linear categories.
-/

universe w u

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherCat.Bridge
open InfinityCat hiding sliceFunctor
open SSet (Subcomplex Quasicategory)

namespace ComparisonTheorems.TCPresentation

/-- Restriction to a vertex gives constant maps. -/
theorem pre_const {P Q : SSet.{u}} (w : Q _⦋0⦌) (X : SSet.{u}) :
    (MonoidalClosed.pre (SSet.const w : P ⟶ Q)).app X = evalAt w X ≫ constMaps P X := by
  refine MonoidalClosed.uncurry_injective ?_
  have h : MonoidalClosed.uncurry (evalAt w X ≫ constMaps P X) =
      CartesianMonoidalCategory.snd _ _ ≫ evalAt w X := by
    rw [MonoidalClosed.uncurry_natural_left, constMaps, MonoidalClosed.uncurry_curry,
      CartesianMonoidalCategory.whiskerLeft_snd]
  rw [h, ← Category.id_comp ((MonoidalClosed.pre (SSet.const w : P ⟶ Q)).app X),
    MonoidalClosed.uncurry_pre_app, evalAt, ← Category.assoc]
  exact congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))

/-- The map of simplices that is constant at a vertex. -/
theorem map_const_comp {J J' : SimplexCategory} (v : ⦋0⦌ ⟶ J) :
    SSet.stdSimplex.{u}.map (SimplexCategory.const J' ⦋0⦌ 0 ≫ v) =
      SSet.const (SSet.stdSimplex.objEquiv.symm v) := by
  refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine SSet.stdSimplex.objEquiv.injective ?_
  exact congrArg (· ≫ v) (SimplexCategory.isTerminalZero.hom_ext
    (SSet.stdSimplex.objEquiv x ≫ SimplexCategory.const J' ⦋0⦌ 0) _)

variable {m n : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)}
  {ι : Y ⟶ rowsAmbient 𝒱 n}

/-- The simplices of a level are those of the core of the chains of algebras. -/
theorem exists_iso_core (h : IsAlgRowsEmbedding π ι)
    (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l)) (k : SegalGamma)
    (K : Fin (n + 1 + m) → SimplexCategory) :
    ∃ φ : (Y.obj k).obj (op K) ≅
        (SSet.core ((ihom (SSet.stdSimplex.{u}.obj ((takeFunctor (n + 1) m).obj K (Fin.last n)))).obj
          (rowAlg π n k ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K))
            ((dropFunctor (n + 1) m).obj K) : SSet.{u})) : SSet.{u}),
      φ.hom ≫ (SSet.core _).ι ≫ (ihom _).map (rowAlgIncl π k _ _) = (ι.app k).app (op K) := by
  have := quasicategory_rowAlg (n := n) hπ k ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K))
    ((dropFunctor (n + 1) m).obj K)
  obtain ⟨φ, hφ⟩ := @InfinityCat.exists_iso_comp_eq_of_range_eq _ _ _ ((ι.app k).app (op K))
    (chainsIncl k π ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K))
      ((dropFunctor (n + 1) m).obj K) ((takeFunctor (n + 1) m).obj K (Fin.last n)))
    (h k K).1 (mono_chainsIncl k π _ _ _) ((h k K).2.trans (Subcomplex.range_comp _ _).symm)
  refine ⟨φ ≪≫ Subcomplex.eqToIso (InfinityCat.core_eq_core _), Eq.trans ?_ hφ⟩
  simp only [Iso.trans_hom, Subcomplex.eqToIso_hom, Category.assoc, Subcomplex.homOfLE_ι_assoc]
  exact congrArg (φ.hom ≫ ·) ((congrArg (Subcomplex.ι _ ≫ ·) ((ihom _).map_comp _ _)).trans
    (Category.assoc _ _ _).symm)

/-- With no change of shape and length the maps on all chains are those of the rows. -/
theorem tripleMap_id_mid_id (𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) (k : SegalGamma)
    (I : Fin n → SimplexCategory) {l l' : Fin m → SimplexCategory} (w : l ⟶ l')
    (J : SimplexCategory) :
    tripleMap 𝒱 k (𝟙 I) w (𝟙 J) = (ihom (SSet.stdSimplex.{u}.obj J)).map (shapeMap 𝒱 k (𝟙 I) w) := by
  refine (congrArg (_ ≫ ·) ((congrArg
    (fun F : SSet.stdSimplex.{u}.obj J ⟶ SSet.stdSimplex.{u}.obj J => (MonoidalClosed.pre F).app _)
    (show _ = 𝟙 _ from SSet.stdSimplex.{u}.map_id J)).trans ?_)).trans (Category.comp_id _)
  rw [MonoidalClosed.pre_id]
  rfl

/-- Restriction of all chains to a vertex. -/
theorem tripleMap_vertex (𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) (k : SegalGamma)
    {I : Fin n → SimplexCategory} {l : Fin m → SimplexCategory} {J : SimplexCategory}
    (v : ⦋0⦌ ⟶ J) {a : I ⟶ I} {b : l ⟶ l} {c : J ⟶ J} (ha : a = 𝟙 _) (hb : b = 𝟙 _)
    (hc : c = SimplexCategory.const _ ⦋0⦌ 0 ≫ v) :
    tripleMap 𝒱 k a b c = evalAt (SSet.stdSimplex.objEquiv.symm v) _ ≫ constMaps _ _ := by
  subst ha hb hc
  rw [tripleMap_id_id, map_const_comp, pre_const]

section

variable {k : SegalGamma} {K : Fin (n + 1 + m) → SimplexCategory}

/-- The restriction to a vertex of the chain of algebras of a simplex. -/
theorem map_vertexEnd_comp (v : ⦋0⦌ ⟶ K (Fin.castAdd m (Fin.last n))) {S A : SSet.{u}}
    {i : A ⟶ (ihom (NDelta.over.{u} ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K)))).obj
      (rowBase 𝒱 n k ((dropFunctor (n + 1) m).obj K))}
    (φ : S ⟶ (ihom (SSet.stdSimplex.{u}.obj ((takeFunctor (n + 1) m).obj K (Fin.last n)))).obj A)
    (e : S ⟶ (Y.obj k).obj (op K)) (he : φ ≫ (ihom _).map i = e ≫ (ι.app k).app (op K)) :
    e ≫ (Y.obj k).map (vertexEnd K v).op ≫ (ι.app k).app (op K) =
      φ ≫ evalAt (SSet.stdSimplex.objEquiv.symm v) A ≫ i ≫ constMaps _ _ := by
  have h : ((rowsAmbient 𝒱 n).obj k).map (vertexEnd K v).op =
      evalAt (SSet.stdSimplex.objEquiv.symm v) _ ≫ constMaps _ _ :=
    (rowsAmbient_map_eq_tripleMap 𝒱 k _).trans (tripleMap_vertex 𝒱 k v (init_take_vertexEnd v)
      (drop_vertexEnd v) (take_vertexEnd_last v))
  refine (congrArg (e ≫ ·) ((ι.app k).naturality _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg₂ (· ≫ ·) he.symm h).trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg (φ ≫ ·) ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (evalAt_naturality _ i)).trans ?_)
  exact Category.assoc _ _ _

/-- The restriction along the constant endomorphism, among all chains. -/
theorem map_constantEnd_comp :
    (Y.obj k).map (constantEnd K).op ≫ (ι.app k).app (op K) = (ι.app k).app (op K) ≫
      (ihom (SSet.stdSimplex.{u}.obj ((takeFunctor (n + 1) m).obj K (Fin.last n)))).map
        ((ihom (NDelta.over.{u} ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K)))).map
          ((ihom (gammaUnder.{u}.obj (op k))).map (𝒱.map
            (toZero ((dropFunctor (n + 1) m).obj K) ≫ zeroVertex _).op) ▷ NDelta.{u} n)) := by
  have key : ∀ {I : Fin n → SimplexCategory} {l : Fin m → SimplexCategory} {J : SimplexCategory}
      (a : I ⟶ I) (b w : l ⟶ l) (c : J ⟶ J), a = 𝟙 _ → b = w → c = 𝟙 _ → tripleMap 𝒱 k a b c =
        (ihom (SSet.stdSimplex.{u}.obj J)).map ((ihom (NDelta.over.{u} I)).map
          ((ihom (gammaUnder.{u}.obj (op k))).map (𝒱.map w.op) ▷ NDelta.{u} n)) := by
    rintro I l J _ _ w _ rfl rfl rfl
    exact (tripleMap_id_mid_id 𝒱 k I _ J).trans (congrArg _ (shapeMap_id_left I _))
  refine ((ι.app k).naturality _).trans (congrArg (_ ≫ ·) ?_)
  refine (rowsAmbient_map_eq_tripleMap 𝒱 k _).trans (key _ _ _ _ ?_ drop_constantEnd ?_)
  · exact (congrArg _ take_constantEnd).trans ((initFunctor n).map_id _)
  · exact congrFun take_constantEnd _

end

section

variable (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
  (hdeg : ∀ (l : Fin m → SimplexCategory) (e : (𝒱.obj (op (zeroIndex m))) _⦋1⦌),
    IsCoCartesianEdge (π.app (op (zeroIndex m))) e →
      IsCoCartesianEdge (π.app (op l)) ((𝒱.map (toZero l).op).app _ e))
  {k : SegalGamma} {K : Fin (n + 1 + m) → SimplexCategory}

/-- Constant maps are natural. -/
theorem constMaps_naturality (P : SSet.{u}) {A X : SSet.{u}} (f : A ⟶ X) :
    constMaps P A ≫ (ihom P).map f = f ≫ constMaps P X := by
  rw [constMaps, constMaps, ← MonoidalClosed.curry_natural_right,
    ← MonoidalClosed.curry_natural_left, CartesianMonoidalCategory.whiskerLeft_snd]

/-- The constant maps inject. -/
theorem constMaps_app_injective {P X : SSet.{u}} (v : P _⦋0⦌) (Δ : SimplexCategoryᵒᵖ) :
    Function.Injective ((constMaps P X).app Δ) := fun a b h =>
  (evalAt_app_constMaps v X a).symm.trans ((congrArg _ h).trans (evalAt_app_constMaps v X b))

/-- The strong part consists of the simplices whose chains of algebras have values in the row at
`(0, …, 0)`. -/
theorem strongPart.mem_level_iff_mem_valuesPart (h : IsAlgRowsEmbedding π ι)
    (φ : (Y.obj k).obj (op K) ⟶
        (SSet.core ((ihom (SSet.stdSimplex.{u}.obj ((takeFunctor (n + 1) m).obj K (Fin.last n)))).obj
          (rowAlg π n k ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K))
            ((dropFunctor (n + 1) m).obj K) : SSet.{u})) : SSet.{u}))
    (hφ : φ ≫ (SSet.core _).ι ≫ (ihom _).map (rowAlgIncl π k _ _) = (ι.app k).app (op K))
    {Δ : SimplexCategoryᵒᵖ} (y : ((Y.obj k).obj (op K)).obj Δ) :
    y ∈ (strongPart.level Y k (op K)).obj Δ ↔
      φ.app Δ y ∈ (valuesPart (rowAlgShift k _ hπ hdeg (toZero ((dropFunctor (n + 1) m).obj K)))
        (SSet.stdSimplex.{u}.obj ((takeFunctor (n + 1) m).obj K (Fin.last n)))).obj Δ := by
  let l := (dropFunctor (n + 1) m).obj K
  let I := (initFunctor n).obj ((takeFunctor (n + 1) m).obj K)
  refine strongPart.mem_level_iff.trans (Iff.trans ?_ mem_valuesPart.symm)
  refine SSet.stdSimplex.objEquiv.symm.forall_congr fun {v} => mem_constantPart_iff.trans ?_
  let D := rowAlgShift k I hπ hdeg (toZero l)
  let R := rowAlgShift k I hπ hdeg (zeroVertex l)
  have hRD : R ≫ D = rowAlgShift k I hπ hdeg (toZero l ≫ zeroVertex l) :=
    rowAlgShift_comp k I hπ hdeg _ _
  have hDR : D ≫ R = 𝟙 _ := (rowAlgShift_comp k I hπ hdeg _ _).trans
    ((congrArg _ (hom_zeroIndex_ext _ _)).trans (rowAlgShift_id k I hπ hdeg _))
  let x := ((Y.obj k).map (vertexEnd K v).op).app Δ y
  let a := (evalAt (SSet.stdSimplex.objEquiv.symm v) _).app Δ (φ.app Δ y).1
  have e₁ : ((ι.app k).app (op K)).app Δ x = (constMaps _ _).app Δ ((rowAlgIncl π k I l).app Δ a) :=
    congrArg (fun α => α.app Δ y) (map_vertexEnd_comp v (φ ≫ (SSet.core _).ι) (𝟙 _)
      ((Category.assoc _ _ _).trans (hφ.trans (Category.id_comp _).symm)))
  have e₂ : ((ι.app k).app (op K)).app Δ (((Y.obj k).map (constantEnd K).op).app Δ x) =
      (constMaps _ _).app Δ ((rowAlgIncl π k I l).app Δ (D.app Δ (R.app Δ a))) := by
    let T := (ihom (NDelta.over.{u} I)).map ((ihom (gammaUnder.{u}.obj (op k))).map
      (𝒱.map (toZero l ≫ zeroVertex l).op) ▷ NDelta.{u} n)
    let P := SSet.stdSimplex.{u}.obj ((takeFunctor (n + 1) m).obj K (Fin.last n))
    let b := (rowAlgIncl π k I l).app Δ a
    have e₃ : ((ihom P).map T).app Δ ((constMaps P _).app Δ b) = (constMaps P _).app Δ (T.app Δ b) :=
      congrArg (fun α => α.app Δ b) (constMaps_naturality P T)
    have e₅ : (R ≫ D) ≫ rowAlgIncl π k I l = rowAlgIncl π k I l ≫ T :=
      (congrArg (· ≫ _) hRD).trans (rowAlgShift_incl k I hπ hdeg _)
    have e₄ : T.app Δ b = (rowAlgIncl π k I l).app Δ (D.app Δ (R.app Δ a)) :=
      congrArg (fun α => α.app Δ a) e₅.symm
    exact (congrArg (fun α => α.app Δ x) (map_constantEnd_comp (ι := ι))).trans
      ((congrArg (fun b => ((ihom P).map T).app Δ b) e₁).trans
        (e₃.trans (congrArg ((constMaps P _).app Δ) e₄)))
  have hm := (h k K).1
  have hinj : Function.Injective (((ι.app k).app (op K)).app Δ) :=
    (mono_iff_injective _).1 (((NatTrans.mono_iff_mono_app _).1 hm) Δ)
  have : Mono (rowAlgIncl π k I l) := mono_comp _ _
  have hinj' : Function.Injective ((rowAlgIncl π k I l).app Δ) :=
    (mono_iff_injective _).1 inferInstance
  constructor
  · intro hx
    refine ⟨(SSet.coreMap R).app Δ ((SSet.coreMap
      (evalAt (SSet.stdSimplex.objEquiv.symm v) _)).app Δ (φ.app Δ y)), ?_⟩
    refine hinj' (constMaps_app_injective (SSet.stdSimplex.objEquiv.symm v) Δ ?_)
    exact e₂.symm.trans ((congrArg _ hx).trans e₁)
  · rintro ⟨a₀, ha₀⟩
    refine hinj (e₂.trans (Eq.trans ?_ e₁.symm))
    refine congrArg (fun b => (constMaps _ _).app Δ ((rowAlgIncl π k I l).app Δ b)) ?_
    refine (congrArg (fun b => D.app Δ (R.app Δ b)) ha₀.symm).trans (Eq.trans ?_ ha₀)
    exact congrArg (D.app Δ) (congrArg (fun α => α.app Δ a₀.1) hDR)

include hπ hdeg in
/-- The inclusion of the strong part is a weak homotopy equivalence at every level if the rows have
only the objects of the row at `(0, …, 0)` and the degeneracies out of this row are homotopy
monomorphisms. -/
theorem strongPart.isWeakEquivalence_inclusion (himg : ∀ l, IsIso ((imageRowIncl 𝒱).app l))
    (hmono : ∀ (l : Fin m → SimplexCategory) (K : SSet.{u}),
      IsHomotopyPullback (𝟙 _) (𝟙 _) (InfinityCat.coreMap ((ihom K).map (𝒱.map (toZero l).op)))
        (InfinityCat.coreMap ((ihom K).map (𝒱.map (toZero l).op))))
    (h : IsAlgRowsEmbedding π ι) (k : SegalGamma) (K : (Fin (n + 1 + m) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((strongPart.inclusion Y).app k).app K) := by
  obtain ⟨K⟩ := K
  obtain ⟨φ, hφ⟩ := exists_iso_core h hπ k K
  let I := (initFunctor n).obj ((takeFunctor (n + 1) m).obj K)
  let l := (dropFunctor (n + 1) m).obj K
  let J := SSet.stdSimplex.{u}.obj ((takeFunctor (n + 1) m).obj K (Fin.last n))
  have := fun l => quasicategory_rowAlg (n := n) hπ k I l
  have hid : ∀ c : NFin.{u} _⦋0⦌, SSet.fibreOverMap ((imageRow 𝒱).map (𝟙 (zeroIndex m)).op)
      (imageRow_map_proj π (𝟙 _)) c = 𝟙 _ := fun c => (cancel_mono (SSet.Subcomplex.ι _)).1 (by
    rw [SSet.fibreOverMap_ι, op_id, CategoryTheory.Functor.map_id, Category.comp_id,
      Category.id_comp])
  have h₁ := fun (l : Fin m → SimplexCategory) (c : NFin.{u} _⦋0⦌) (j : ℕ) =>
    isHomotopyPullback_imageRow_fibre hπ hdeg himg (w₁ := 𝟙 _) (w₂ := 𝟙 _) (v₁ := toZero l)
      (v₂ := toZero l) rfl (SSet.stdSimplex.{u}.obj ⦋j⦌) (by
        rw [op_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, coreMap_id]
        exact hmono l _) c
  have h₂ := isHomotopyPullback_coreMap_rowAlgShift k I hπ hdeg
    (fun l c j => by have h := h₁ l c j; rwa [hid] at h) (w₁ := 𝟙 _) (w₂ := 𝟙 _) (v₁ := toZero l)
      (v₂ := toZero l) rfl (h₁ l) (vertexPart J : SSet.{u})
  rw [rowAlgShift_id, CategoryTheory.Functor.map_id, SSet.coreMap_id] at h₂
  have hDR : rowAlgShift k I hπ hdeg (toZero l) ≫ rowAlgShift k I hπ hdeg (zeroVertex l) = 𝟙 _ :=
    (rowAlgShift_comp k I hπ hdeg _ _).trans
      ((congrArg _ (hom_zeroIndex_ext _ _)).trans (rowAlgShift_id k I hπ hdeg _))
  have hw := isWeakEquivalence_valuesPart_ι (J := J) hDR
    (fun a => exists_eq_rowAlgShift_toZero k I hπ hdeg a) h₂
  let V := valuesPart (rowAlgShift k I hπ hdeg (toZero l)) J
  let S := strongPart.level Y k (op K)
  have hS : ∀ {Δ : SimplexCategoryᵒᵖ} (y : ((Y.obj k).obj (op K)).obj Δ),
      y ∈ S.obj Δ ↔ φ.hom.app Δ y ∈ V.obj Δ := fun y =>
    strongPart.mem_level_iff_mem_valuesPart hπ hdeg h φ.hom hφ y
  have h₃ : Subcomplex.range (S.ι ≫ φ.hom) ≤ V := by
    rintro Δ _ ⟨y, rfl⟩
    exact (hS y.1).1 y.2
  have h₄ : Subcomplex.range (V.ι ≫ φ.inv) ≤ S := by
    rintro Δ _ ⟨x, rfl⟩
    exact (hS _).2 (Set.mem_of_eq_of_mem (congrArg (fun α => α.app Δ x.1) φ.inv_hom_id) x.2)
  have : IsIso (Subcomplex.lift _ h₃) := ⟨Subcomplex.lift _ h₄, (cancel_mono S.ι).1 (by
      rw [Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, Category.assoc,
        φ.hom_inv_id, Category.comp_id, Category.id_comp]), (cancel_mono V.ι).1 (by
      rw [Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, Category.assoc,
        φ.inv_hom_id, Category.comp_id, Category.id_comp])⟩
  have e : S.ι = Subcomplex.lift _ h₃ ≫ V.ι ≫ φ.inv := by
    rw [Subcomplex.lift_ι_assoc, Category.assoc, φ.hom_inv_id, Category.comp_id]
  show IsWeakEquivalence S.ι
  rw [e]
  exact (isWeakEquivalence_of_isIso _).comp (hw.comp (isWeakEquivalence_of_isIso _))

end

/-- The inclusion of the strong part of the composite algebras in finitely cocomplete linear
categories is a weak homotopy equivalence at every level. -/
theorem strongPart.isWeakEquivalence_inclusion_rex {R : Type w} [CommRing R]
    {Y : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
    {ι : Y ⟶ rowsAmbient (rows (RexOp.{w} R)) 1} (h : IsAlgRowsEmbedding (rexProj R) ι)
    (k : SegalGamma) (K : (Fin (1 + 1 + 1) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((strongPart.inclusion Y).app k).app K) :=
  strongPart.isWeakEquivalence_inclusion (RexOp.isSymmetricMonoidal_rowsProj R)
    (fun _ e he => RexOp.isCoCartesianEdge_rows_map _ e he) (isIso_imageRowIncl_app _)
    (fun l K => isHomotopyPullback_diag_coreMap_const _ (l 0).len K) h k K

end ComparisonTheorems.TCPresentation
