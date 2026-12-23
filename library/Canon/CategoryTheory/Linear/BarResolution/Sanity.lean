import Canon.CategoryTheory.Linear.BarResolution
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed

universe v u u₁ u₂ u₃

open CategoryTheory Limits MonoidalCategory Simplicial Opposite

namespace AlgebraicTopology.Sanity

open HomologicalComplex₂

/-- The normalized Moore complex of a constant simplicial object vanishes in degrees `n + 1`
(every face is the identity, so the kernel of `d₁` is zero). -/
theorem isZero_normalizedMooreComplex_const_X_succ {D : Type u} [Category.{v} D] [Abelian D]
    (K : D) (n : ℕ) :
    IsZero (((normalizedMooreComplex D).obj ((SimplicialObject.const D).obj K)).X (n + 1)) := by
  let X := (SimplicialObject.const D).obj K
  have hle : NormalizedMooreComplex.objX X (n + 1) ≤
      kernelSubobject (X.δ (0 : Fin (n + 1)).succ) := by
    rw [NormalizedMooreComplex.objX_add_one]
    exact Finset.inf_le (Finset.mem_univ _)
  have hZ : IsZero (NormalizedMooreComplex.objX X (n + 1) : D) := by
    refine IsZero.of_mono_eq_zero (NormalizedMooreComplex.objX X (n + 1)).arrow ?_
    calc (NormalizedMooreComplex.objX X (n + 1)).arrow
        = Subobject.ofLE _ _ hle ≫ (kernelSubobject (X.δ (0 : Fin (n + 1)).succ)).arrow ≫
            X.δ (0 : Fin (n + 1)).succ := by
          rw [Subobject.ofLE_arrow_assoc]
          exact (Category.comp_id _).symm
      _ = 0 := by rw [kernelSubobject_arrow_comp, comp_zero]
  exact hZ

variable {C : Type u} [Category.{v} C] [Abelian C] {ι : Type*} {c : ComplexShape ι}
  [TotalComplexShape (ComplexShape.down ℕ) c c] [DecidableEq ι]
  [∀ K : HomologicalComplex₂ C (ComplexShape.down ℕ) c, K.HasTotal c]

/-- `|const K|` is reached from the `(0, q)` cells alone: two maps out of `|const K|_n` agreeing
on every cell `(0, q)` are equal (the cells `(p + 1, q)` vanish). -/
theorem normalizedChains_const_hom_ext (K : HomologicalComplex C c) {n : ι}
    {Y : C} {g h : ((normalizedChains C c).obj ((SimplicialObject.const _).obj K)).X n ⟶ Y}
    (hgh : ∀ (q : ι) (hq : ComplexShape.π (.down ℕ) c c (0, q) = n),
      ιTotal ((normalizedMooreComplex _).obj ((SimplicialObject.const _).obj K)) c 0 q n hq ≫ g =
        ιTotal ((normalizedMooreComplex _).obj ((SimplicialObject.const _).obj K)) c 0 q n hq ≫
          h) :
    g = h := by
  refine total.hom_ext _ fun p q hpq => ?_
  cases p with
  | zero => exact hgh q hpq
  | succ p =>
    have hz : IsZero ((((normalizedMooreComplex _).obj
        ((SimplicialObject.const _).obj K)).X (p + 1)).X q) :=
      (HomologicalComplex.eval C c q).map_isZero (isZero_normalizedMooreComplex_const_X_succ K p)
    exact hz.eq_of_src _ _

end AlgebraicTopology.Sanity

namespace CategoryTheory.EnrichedLeftModule.Sanity

section Bar

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {S : Type u₁} [EnrichedCategory V S] {A : Type u₂} [EnrichedCategory V A]
  (f : EnrichedFunctor V S A)
  [∀ (N : EnrichedLeftModule V S) (b : A),
    HasMulticoequalizer ((f.homBimodule.rightAt b).coendIndex N)]
  [∀ (N : EnrichedLeftModule V S) (Z : V) (b : A),
    PreservesColimit ((f.homBimodule.rightAt b).coendIndex N).multispan (tensorRight Z)]
  (M : EnrichedLeftModule V A)

/-- On the leg `M(f s) ⊗ A(f s, b)` of the coend `(A ⊗_S M)(b)`, `barCounit` is the action of
`M`. -/
theorem coendTensorπ_barCounit (b : A) (s : S) :
    Multicoequalizer.π ((f.homBimodule.rightAt b).coendIndex ((restrictScalars f).obj M)) s ≫
      (barCounit f M).app b = M.act (f.obj s) b :=
  Multicoequalizer.π_desc _ _ _ _ _

/-- `d₀ : Gᵏ⁺¹ M ⟶ Gᵏ M` is the counit at the outermost copy of `A` (it multiplies the first two
factors; for `k = 0` it is the action on `M`). -/
theorem barFace_zero (k : ℕ) : barFace f M k 0 = barCounit f (barObj f M k) := by
  cases k <;> rfl

/-- In any bar construction, the face `d₀ : Bar^Δ{1} ⟶ Bar^Δ{0}` is, under the identifications
with `G² M` and `G M`, the product of the first two factors. -/
theorem BarConstruction.iso_inv_δ_zero_iso_hom (B : BarConstruction f M) :
    (B.iso 1).inv ≫ B.toAugmented.left.δ 0 ≫ (B.iso 0).hom = barCounit f (barObj f M 1) := by
  rw [B.δ_eq]
  simp only [Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact barFace_zero f M 1

/-- The last face `d₁ : Bar^Δ{1} ⟶ Bar^Δ{0}` is the action on `M`, under `f_* f^*`: the other end
of the face convention. -/
theorem BarConstruction.iso_inv_δ_last_iso_hom (B : BarConstruction f M) :
    (B.iso 1).inv ≫ B.toAugmented.left.δ 1 ≫ (B.iso 0).hom =
      (extendScalars f).map ((restrictScalars f).map (barCounit f M)) := by
  rw [B.δ_eq]
  simp only [Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

/-- The degeneracy `s₀ : Bar^Δ{0} ⟶ Bar^Δ{1}` is `f_*` of the unit at `f^* M`: it inserts the
unit `S → A` after the outermost copy of `A`. -/
theorem BarConstruction.iso_inv_σ_zero_iso_hom (B : BarConstruction f M) :
    (B.iso 0).inv ≫ B.toAugmented.left.σ 0 ≫ (B.iso 1).hom =
      (extendScalars f).map (barUnit f ((restrictScalars f).obj M)) := by
  rw [B.σ_eq]
  simp only [Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

/-- `d₀ s₀ = 𝟙` and `d₁ s₀ = 𝟙` on `Bar^Δ{0}`: under `B.σ_eq` and `B.δ_eq` these are the left
triangle identity of `extendScalarsAdj` at `f^* M` and `f_*` of the right one at `M` (unit against
counit). -/
theorem BarConstruction.σ_zero_δ_eq_id (B : BarConstruction f M) :
    B.toAugmented.left.σ (0 : Fin 1) ≫ B.toAugmented.left.δ (0 : Fin 2) = 𝟙 _ ∧
      B.toAugmented.left.σ (0 : Fin 1) ≫ B.toAugmented.left.δ (1 : Fin 2) = 𝟙 _ := by
  have hL : barDegeneracy f M 0 0 ≫ barFace f M 1 0 = 𝟙 _ :=
    (extendScalarsAdj f).left_triangle_components ((restrictScalars f).obj M)
  have hR : barDegeneracy f M 0 0 ≫ barFace f M 1 1 = 𝟙 _ := by
    show (extendScalars f).map (barUnit f ((restrictScalars f).obj M)) ≫
      (extendScalars f).map ((restrictScalars f).map (barCounit f M)) = 𝟙 _
    rw [← Functor.map_comp]
    erw [(extendScalarsAdj f).right_triangle_components M]
    exact (extendScalars f).map_id _
  constructor
  · rw [B.σ_eq, B.δ_eq]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    erw [reassoc_of% hL]
    exact Iso.hom_inv_id _
  · rw [B.σ_eq, B.δ_eq]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    erw [reassoc_of% hR]
    exact Iso.hom_inv_id _

end Bar

section CoYoneda

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] {A : Type u₂} [EnrichedCategory V A]

/-- The action cowedge `M X ⊗ A(X, b) ⟶ M b` on the coend `M ⊗_A A(−, b)`. -/
noncomputable def actCofork (M : EnrichedLeftModule V A) (b : A) :
    Multicofork (((EnrichedFunctor.id V A).homBimodule.rightAt b).coendIndex M) :=
  Multicofork.ofπ _ (M.obj b) (fun X => M.act X b) (fun p => by
    show M.obj p.1 ◁ (𝟙 _ ▷ _ ≫ eComp V p.1 p.2 b) ≫ M.act p.1 b =
      ((α_ _ _ _).inv ≫ M.act p.1 p.2 ▷ _) ≫ M.act p.2 b
    rw [id_whiskerRight, Category.id_comp, Category.assoc, M.act_comp])

/-- Right-regular co-Yoneda: the action cowedge exhibits `M b` as the coend `M ⊗_A A(−, b)`. -/
theorem actCofork_isColimit (M : EnrichedLeftModule V A) (b : A) :
    Nonempty (IsColimit (actCofork M b)) :=
  ⟨Multicofork.IsColimit.mk _ (fun E => (ρ_ (M.obj b)).inv ≫ M.obj b ◁ eId V b ≫ E.π b)
    (fun E X => by
      suffices H : ∀ (g : M.obj b ⊗ (b ⟶[V] b) ⟶ E.pt) (k : M.obj X ⊗ (X ⟶[V] b) ⟶ E.pt),
          M.obj X ◁ (𝟙 _ ▷ _ ≫ eComp V X b b) ≫ k =
            ((α_ _ _ _).inv ≫ M.act X b ▷ (b ⟶[V] b)) ≫ g →
          M.act X b ≫ (ρ_ (M.obj b)).inv ≫ M.obj b ◁ eId V b ≫ g = k from
        H (E.π b) (E.π X) (E.condition (X, b))
      intro g k hk
      rw [id_whiskerRight, Category.id_comp] at hk
      have e : (ρ_ (M.obj X ⊗ (X ⟶[V] b))).inv ≫ (M.obj X ⊗ (X ⟶[V] b)) ◁ eId V b ≫
          (α_ _ _ _).hom ≫ M.obj X ◁ eComp V X b b = 𝟙 _ := by
        calc _ = M.obj X ◁ ((ρ_ (X ⟶[V] b)).inv ≫ (X ⟶[V] b) ◁ eId V b ≫ eComp V X b b) := by
              monoidal
          _ = 𝟙 _ := by rw [e_comp_id, whiskerLeft_id]
      rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
      calc _ = ((ρ_ (M.obj X ⊗ (X ⟶[V] b))).inv ≫ (M.obj X ⊗ (X ⟶[V] b)) ◁ eId V b ≫
            (α_ _ _ _).hom) ≫ ((α_ _ _ _).inv ≫ M.act X b ▷ (b ⟶[V] b)) ≫ g := by
            simp only [Category.assoc, Iso.hom_inv_id_assoc]
        _ = ((ρ_ (M.obj X ⊗ (X ⟶[V] b))).inv ≫ (M.obj X ⊗ (X ⟶[V] b)) ◁ eId V b ≫
            (α_ _ _ _).hom) ≫ M.obj X ◁ eComp V X b b ≫ k := by rw [hk]
        _ = k := by
            simp only [Category.assoc]
            rw [reassoc_of% e])
    (fun E (m : M.obj b ⟶ E.pt) (hm : ∀ X : A, M.act X b ≫ m = E.π X) => by
      show m = (ρ_ (M.obj b)).inv ≫ M.obj b ◁ eId V b ≫ E.π b
      rw [← hm b, reassoc_of% (M.act_id b)])⟩

/-- The right-regular co-Yoneda isomorphism `M ⊗_A A(−, b) ≅ M b`. -/
noncomputable def rightCoYonedaIso (M : EnrichedLeftModule V A) (b : A)
    [HasMulticoequalizer (((EnrichedFunctor.id V A).homBimodule.rightAt b).coendIndex M)] :
    (EnrichedFunctor.id V A).homBimodule.coendTensor M b ≅ M.obj b :=
  (colimit.isColimit _).coconePointUniqueUpToIso (actCofork_isColimit M b).some

end CoYoneda

section Edge

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] {A : Type u₂} [EnrichedCategory V A]
  [∀ (N : EnrichedLeftModule V A) (b : A),
    HasMulticoequalizer (((EnrichedFunctor.id V A).homBimodule.rightAt b).coendIndex N)]
  [∀ (N : EnrichedLeftModule V A) (Z : V) (b : A),
    PreservesColimit (((EnrichedFunctor.id V A).homBimodule.rightAt b).coendIndex N).multispan
      (tensorRight Z)]

/-- At the edge `S = A`, `f = 𝟭`, the counit `A ⊗_A M ⟶ M` of `extendScalarsAdj` is invertible at
every object (right-regular co-Yoneda): the general `f` reaches this case, where no tensor over a
smaller base is left. -/
theorem isIso_barCounit_id_app (M : EnrichedLeftModule V A) (b : A) :
    IsIso ((barCounit (EnrichedFunctor.id V A) M).app b) := by
  have e : (barCounit (EnrichedFunctor.id V A) M).app b =
      ((colimit.isColimit _).coconePointUniqueUpToIso (actCofork_isColimit
        ((restrictScalars (EnrichedFunctor.id V A)).obj M) b).some).hom := by
    refine Multicoequalizer.hom_ext _ _ _ fun s => ?_
    erw [Multicoequalizer.π_desc, IsColimit.comp_coconePointUniqueUpToIso_hom]
    show M.act s b = M.obj s ◁ 𝟙 _ ≫ M.act s b
    rw [whiskerLeft_id, Category.id_comp]
  rw [e]
  exact Iso.isIso_hom _

end Edge

section Helpers

/-- A complex whose objects are all zero is zero. -/
lemma isZero_of_isZero_X {D : Type u} [Category.{v} D] [Preadditive D] {K : ChainComplex D ℤ}
    (h : ∀ n, IsZero (K.X n)) : IsZero K :=
  (IsZero.iff_id_eq_zero _).2 (HomologicalComplex.hom_ext _ _ fun n => (h n).eq_of_src _ _)

end Helpers

section Derived

open AlgebraicTopology AlgebraicTopology.DoldKan HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
  [(curriedTensor C).Additive] [∀ X : C, ((curriedTensor C).obj X).Additive]
  [∀ X₁ X₂ : GradedObject ℤ C, GradedObject.HasTensor X₁ X₂]
  [∀ X₁ : C, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
  [∀ X₂ : C, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]
  [∀ X₁ X₂ X₃ X₄ : GradedObject ℤ C, GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ X₁ X₂ X₃ : GradedObject ℤ C, GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ X₁ X₂ X₃ : GradedObject ℤ C, GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ K : HomologicalComplex₂ C (.down ℕ) (.down ℤ), K.HasTotal (.down ℤ)]
  {S : Type u₁} [EnrichedCategory (ChainComplex C ℤ) S] {A : Type u₂}
  [EnrichedCategory (ChainComplex C ℤ) A] {f : EnrichedFunctor (ChainComplex C ℤ) S A}
  [∀ (N : EnrichedLeftModule (ChainComplex C ℤ) S) (b : A),
    HasMulticoequalizer ((f.homBimodule.rightAt b).coendIndex N)]
  [∀ (N : EnrichedLeftModule (ChainComplex C ℤ) S) (Z : ChainComplex C ℤ) (b : A),
    PreservesColimit ((f.homBimodule.rightAt b).coendIndex N).multispan (tensorRight Z)]
  {hf : Function.Surjective f.obj}
  {B : ∀ N : EnrichedLeftModule (ChainComplex C ℤ) A, BarConstruction f N}
  {A' : Type u₃} [EnrichedCategory (ChainComplex C ℤ) A']

/-- The augmentation of a bar resolution is the unique natural transformation `Bar_A ⟶ 𝟭` that is
the action on the column `0` and zero on the columns `n + 1`. -/
theorem BarResolution.augmentation_unique (R : BarResolution hf B) (α : R.toFunctor ⟶ 𝟭 _)
    (h₀ : ∀ (N : EnrichedLeftModule (ChainComplex C ℤ) A) (a : A) (q : ℤ),
      ιTotal ((normalizedMooreComplex _).obj ((B N).toAugmented.left ⋙ eval a)) (.down ℤ) 0 q q
        (zero_add q) ≫ (R.objIso N a).inv.f q ≫ ((α.app N).app a).f q =
      ((inclusionOfMooreComplexMap ((B N).toAugmented.left ⋙ eval a)).f 0 ≫
        ((B N).iso 0).hom.app a ≫ (barCounit f N).app a).f q)
    (h₁ : ∀ (N : EnrichedLeftModule (ChainComplex C ℤ) A) (a : A) (n : ℕ) (q q' : ℤ)
      (h : ComplexShape.π (.down ℕ) (.down ℤ) (.down ℤ) (n + 1, q) = q'),
      ιTotal ((normalizedMooreComplex _).obj ((B N).toAugmented.left ⋙ eval a)) (.down ℤ)
        (n + 1) q q' h ≫ (R.objIso N a).inv.f q' ≫ ((α.app N).app a).f q' = 0) :
    α = R.augmentation := by
  ext N : 2
  refine EnrichedLeftModule.Hom.ext (funext fun a => ?_)
  rw [← cancel_epi (R.objIso N a).inv]
  refine HomologicalComplex.hom_ext _ _ fun q' => ?_
  simp only [HomologicalComplex.comp_f]
  refine total.hom_ext _ ?_
  intro p q hpq
  rcases p with _ | n
  · have hq : q' = q := by rw [← hpq]; exact zero_add q
    subst hq
    exact (h₀ N a q').trans (R.augmentation_zero N a q').symm
  · exact (h₁ N a n q q' hpq).trans (R.augmentation_succ N a n q q' hpq).symm

/-- On the column `Bar^Δ{0}`, the augmentation of `Bar_A N` is the augmentation `Bar^Δ{0} ⟶ N` of
the simplicial bar construction. -/
theorem BarResolution.augmentation_zero_eq_hom (R : BarResolution hf B)
    (N : EnrichedLeftModule (ChainComplex C ℤ) A) (a : A) (q : ℤ) :
    ιTotal ((normalizedMooreComplex _).obj ((B N).toAugmented.left ⋙ eval a)) (.down ℤ) 0 q q
        (zero_add q) ≫ (R.objIso N a).inv.f q ≫ ((R.augmentation.app N).app a).f q =
      ((inclusionOfMooreComplexMap ((B N).toAugmented.left ⋙ eval a)).f 0 ≫
        ((B N).toAugmented.hom.app (op ⦋0⦌) ≫ (B N).isoRight.hom).app a).f q := by
  have h : (B N).toAugmented.hom.app (op ⦋0⦌) ≫ (B N).isoRight.hom =
      ((B N).iso 0).hom ≫ barCounit f N := by
    rw [(B N).hom_eq]
    erw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  rw [R.augmentation_zero, h]
  rfl

omit [∀ X₁ X₂ X₃ X₄ : GradedObject ℤ C, GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ K : HomologicalComplex₂ C (.down ℕ) (.down ℤ), K.HasTotal (.down ℤ)] in
/-- `K ⊗ Z` is zero when `K` is. -/
lemma isZero_tensor_of_isZero_left {K : ChainComplex C ℤ} (hK : IsZero K) (Z : ChainComplex C ℤ) :
    IsZero (K ⊗ Z) := by
  refine isZero_of_isZero_X fun n => (IsZero.iff_id_eq_zero _).2 ?_
  refine HomologicalComplex.mapBifunctor.hom_ext fun i j h => ?_
  refine IsZero.eq_of_src ?_ _ _
  have hX : 𝟙 (K.X i) = 0 := ((HomologicalComplex.eval C _ i).map_isZero hK).eq_of_src _ _
  have hT : 𝟙 (((curriedTensor C).obj (K.X i)).obj (Z.X j)) = 0 :=
    calc _ = ((curriedTensor C).map (𝟙 (K.X i))).app (Z.X j) := by
          rw [CategoryTheory.Functor.map_id]; rfl
      _ = 0 := by rw [hX, Functor.map_zero, NatTrans.app_zero]
  exact (IsZero.iff_id_eq_zero _).2 hT

omit [∀ K : HomologicalComplex₂ C (.down ℕ) (.down ℤ), K.HasTotal (.down ℤ)] in
/-- Extension of scalars of a module with zero values has zero values. -/
lemma isZero_extendScalars_obj (M : EnrichedLeftModule (ChainComplex C ℤ) S)
    (hM : ∀ s, IsZero (M.obj s)) (b : A) : IsZero (((extendScalars f).obj M).obj b) :=
  (IsZero.iff_id_eq_zero _).2 (Multicoequalizer.hom_ext _ _ _ fun s =>
    (isZero_tensor_of_isZero_left (hM s) _).eq_of_src _ _)

omit [∀ K : HomologicalComplex₂ C (.down ℕ) (.down ℤ), K.HasTotal (.down ℤ)] in
/-- Every level `Gᵏ N` of the bar construction of a module with zero values has zero
values. -/
lemma isZero_barObj_obj (N : EnrichedLeftModule (ChainComplex C ℤ) A)
    (hN : ∀ b, IsZero (N.obj b)) (k : ℕ) (b : A) : IsZero ((barObj f N k).obj b) := by
  induction k generalizing b with
  | zero => exact hN b
  | succ k ih =>
    exact isZero_extendScalars_obj (f := f) _ (fun s => ih (f.obj s)) b

/-- The bar resolution of the zero module is zero: if `N b = 0` for every `b`, then
`Bar_A N (a) = 0`. -/
theorem BarResolution.isZero_obj_of_isZero (R : BarResolution hf B)
    (N : EnrichedLeftModule (ChainComplex C ℤ) A) (hN : ∀ b, IsZero (N.obj b)) (a : A) :
    IsZero ((R.toFunctor.obj N).obj a) := by
  refine IsZero.of_iso ?_ (R.objIso N a)
  have hlev : ∀ p : ℕ, IsZero (((B N).toAugmented.left ⋙ eval a).obj (op ⦋p⦌)) := fun p =>
    (isZero_barObj_obj N hN (p + 1) a).of_iso ((eval a).mapIso ((B N).iso p))
  refine isZero_of_isZero_X fun n => (IsZero.iff_id_eq_zero _).2 ?_
  refine total.hom_ext _ fun p q _ => IsZero.eq_of_src ?_ _ _
  have hp : IsZero (((normalizedMooreComplex _).obj ((B N).toAugmented.left ⋙ eval a)).X p) :=
    @IsZero.of_mono_eq_zero _ _ _ _ _ (NormalizedMooreComplex.objX _ p).arrow
      (Subobject.arrow_mono _) ((hlev p).eq_of_tgt _ _)
  exact (HomologicalComplex.eval C _ q).map_isZero hp

/-- `(P ⊗^L_A N)(a')` is the coend of `P(a', −)` against the bar resolution, not against `N`. -/
theorem derivedTensor_obj (R : BarResolution hf B) (P : EnrichedBimodule (ChainComplex C ℤ) A' A)
    [∀ (N : EnrichedLeftModule (ChainComplex C ℤ) A) a,
      HasMulticoequalizer ((P.rightAt a).coendIndex N)]
    [∀ (N : EnrichedLeftModule (ChainComplex C ℤ) A) (Z : ChainComplex C ℤ) a,
      PreservesColimit ((P.rightAt a).coendIndex N).multispan (tensorRight Z)]
    (N : EnrichedLeftModule (ChainComplex C ℤ) A) (a' : A') :
    ((derivedTensor R P).obj N).obj a' = P.coendTensor (R.toFunctor.obj N) a' :=
  rfl

/-- The legs of `(P ⊗^L_A N)(a')` are `Bar_A N (a) ⊗ P(a', a)`, and the comparison map
`P ⊗^L_A N ⟶ P ⊗_A N` induced by the augmentation is the augmentation on each leg. -/
theorem derivedTensor_comparison_leg (R : BarResolution hf B)
    (P : EnrichedBimodule (ChainComplex C ℤ) A' A)
    [∀ (N : EnrichedLeftModule (ChainComplex C ℤ) A) a,
      HasMulticoequalizer ((P.rightAt a).coendIndex N)]
    [∀ (N : EnrichedLeftModule (ChainComplex C ℤ) A) (Z : ChainComplex C ℤ) a,
      PreservesColimit ((P.rightAt a).coendIndex N).multispan (tensorRight Z)]
    (N : EnrichedLeftModule (ChainComplex C ℤ) A) (a' : A') (a : A) :
    (P.coendTensorπ (R.toFunctor.obj N) a' a : _ ⟶ ((derivedTensor R P).obj N).obj a') ≫
        (P.rightAt a').coendTensorWhiskerLeft (R.augmentation.app N) =
      (R.augmentation.app N).app a ▷ _ ≫ P.coendTensorπ N a' a :=
  Multicoequalizer.π_desc _ _ _ _ _

/-- Co-Yoneda at the unit bimodule: `(A ⊗^L_A N)(a) ≅ Bar_A N (a)`, the bar resolution and not `N`
(right-regular co-Yoneda `M ⊗_A A(−, a) ≅ M a` at `M = Bar_A N`). -/
theorem derivedTensor_id_coYoneda (R : BarResolution hf B)
    [∀ (N : EnrichedLeftModule (ChainComplex C ℤ) A) a, HasMulticoequalizer
      (((EnrichedFunctor.id (ChainComplex C ℤ) A).homBimodule.rightAt a).coendIndex N)]
    [∀ (N : EnrichedLeftModule (ChainComplex C ℤ) A) (Z : ChainComplex C ℤ) a, PreservesColimit
      (((EnrichedFunctor.id (ChainComplex C ℤ) A).homBimodule.rightAt a).coendIndex N).multispan
      (tensorRight Z)]
    (N : EnrichedLeftModule (ChainComplex C ℤ) A) (a : A) :
    Nonempty
      (((derivedTensor R (EnrichedFunctor.id (ChainComplex C ℤ) A).homBimodule).obj N).obj a ≅
        (R.toFunctor.obj N).obj a) :=
  ⟨rightCoYonedaIso (R.toFunctor.obj N) a⟩

/-- Over an empty `A`, the derived tensor product is zero (an empty coend). -/
theorem isZero_derivedTensor_of_isEmpty [IsEmpty A] (R : BarResolution hf B)
    (P : EnrichedBimodule (ChainComplex C ℤ) A' A)
    [∀ (N : EnrichedLeftModule (ChainComplex C ℤ) A) a,
      HasMulticoequalizer ((P.rightAt a).coendIndex N)]
    [∀ (N : EnrichedLeftModule (ChainComplex C ℤ) A) (Z : ChainComplex C ℤ) a,
      PreservesColimit ((P.rightAt a).coendIndex N).multispan (tensorRight Z)]
    (N : EnrichedLeftModule (ChainComplex C ℤ) A) (a' : A') :
    IsZero (((derivedTensor R P).obj N).obj a') :=
  (IsZero.iff_id_eq_zero _).2 (Multicoequalizer.hom_ext _ _ _ fun a => isEmptyElim a)

/-- `Lφ_* N` is extension of scalars `φ_*` applied to the bar resolution of `N`, not to `N`. -/
theorem leftDerivedExtendScalars_obj (R : BarResolution hf B)
    (φ : EnrichedFunctor (ChainComplex C ℤ) A A')
    [∀ (N : EnrichedLeftModule (ChainComplex C ℤ) A) a,
      HasMulticoequalizer ((φ.homBimodule.rightAt a).coendIndex N)]
    [∀ (N : EnrichedLeftModule (ChainComplex C ℤ) A) (Z : ChainComplex C ℤ) a, PreservesColimit
      ((φ.homBimodule.rightAt a).coendIndex N).multispan (tensorRight Z)]
    (N : EnrichedLeftModule (ChainComplex C ℤ) A) :
    (leftDerivedExtendScalars R φ).obj N = (extendScalars φ).obj (R.toFunctor.obj N) :=
  rfl

/-- Co-Yoneda along the identity: `(L𝟭_* N)(a) ≅ Bar_A N (a)`, the bar resolution and not `N`. -/
theorem leftDerivedExtendScalars_id_coYoneda (R : BarResolution hf B)
    [∀ (N : EnrichedLeftModule (ChainComplex C ℤ) A) a, HasMulticoequalizer
      (((EnrichedFunctor.id (ChainComplex C ℤ) A).homBimodule.rightAt a).coendIndex N)]
    [∀ (N : EnrichedLeftModule (ChainComplex C ℤ) A) (Z : ChainComplex C ℤ) a, PreservesColimit
      (((EnrichedFunctor.id (ChainComplex C ℤ) A).homBimodule.rightAt a).coendIndex N).multispan
      (tensorRight Z)]
    (N : EnrichedLeftModule (ChainComplex C ℤ) A) (a : A) :
    Nonempty (((leftDerivedExtendScalars R (EnrichedFunctor.id (ChainComplex C ℤ) A)).obj N).obj a ≅
      (R.toFunctor.obj N).obj a) :=
  ⟨rightCoYonedaIso (R.toFunctor.obj N) a⟩

/-- Over an empty `A`, the derived pushforward is zero (an empty coend). -/
theorem isZero_leftDerivedExtendScalars_of_isEmpty [IsEmpty A] (R : BarResolution hf B)
    (φ : EnrichedFunctor (ChainComplex C ℤ) A A')
    [∀ (N : EnrichedLeftModule (ChainComplex C ℤ) A) a,
      HasMulticoequalizer ((φ.homBimodule.rightAt a).coendIndex N)]
    [∀ (N : EnrichedLeftModule (ChainComplex C ℤ) A) (Z : ChainComplex C ℤ) a, PreservesColimit
      ((φ.homBimodule.rightAt a).coendIndex N).multispan (tensorRight Z)]
    (N : EnrichedLeftModule (ChainComplex C ℤ) A) (a' : A') :
    IsZero (((leftDerivedExtendScalars R φ).obj N).obj a') :=
  (IsZero.iff_id_eq_zero _).2 (Multicoequalizer.hom_ext _ _ _ fun a => isEmptyElim a)

end Derived

section Degenerate

/-- The carrier `Vect_ℚ`. -/
abbrev VectQ : Type 1 := ModuleCat.{0} ℚ

/-- `X ⊗ −` preserves colimits in `Vect_ℚ` (it is left adjoint to the internal Hom). -/
instance vectQ_tensorLeft_preservesColimits (X : VectQ) :
    PreservesColimitsOfSize.{0, 0} ((curriedTensor VectQ).obj X) :=
  (ihom.adjunction X).leftAdjoint_preservesColimits

/-- `− ⊗ X` preserves colimits in `Vect_ℚ` (the braiding identifies it with `X ⊗ −`). -/
instance vectQ_tensorRight_preservesColimits (X : VectQ) :
    PreservesColimitsOfSize.{0, 0} ((curriedTensor VectQ).flip.obj X) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)

/-- The coproducts defining the tensor product of `ℤ`-graded objects of `Vect_ℚ` exist. -/
instance vectQ_hasTensor (X₁ X₂ : GradedObject ℤ VectQ) : GradedObject.HasTensor X₁ X₂ :=
  fun _ => inferInstance

/-- The four-fold coproduct-preservation hypothesis for `ℤ`-graded objects of `Vect_ℚ`. -/
instance vectQ_hasTensor₄ObjExt (X₁ X₂ X₃ X₄ : GradedObject ℤ VectQ) :
    GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄ :=
  fun _ _ => inferInstance

/-- `− ⊗ X₃ i₃` commutes with the coproducts of `X₁ ⊗ X₂` in `Vect_ℚ`. -/
instance vectQ_hasGoodTensor₁₂Tensor (X₁ X₂ X₃ : GradedObject ℤ VectQ) :
    GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃ :=
  fun _ _ => inferInstance

/-- `X₁ i₁ ⊗ −` commutes with the coproducts of `X₂ ⊗ X₃` in `Vect_ℚ`. -/
instance vectQ_hasGoodTensorTensor₂₃ (X₁ X₂ X₃ : GradedObject ℤ VectQ) :
    GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃ :=
  fun _ _ => inferInstance

/-- Every `(ℕ, ℤ)`-bicomplex of `Vect_ℚ` has a total complex. -/
instance vectQ_hasTotal (K : HomologicalComplex₂ VectQ (.down ℕ) (.down ℤ)) :
    K.HasTotal (.down ℤ) :=
  fun _ => inferInstance

/-- `Vect_ℚ` satisfies the hypotheses of the module, so `Comp_K` is monoidal. -/
noncomputable example : MonoidalCategory (ChainComplex VectQ ℤ) := inferInstance

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]

/-- The empty `V`-category. -/
instance emptyEnrichedCategory : EnrichedCategory V PEmpty.{u₁ + 1} where
  Hom a := a.elim
  id a := a.elim
  comp a := a.elim
  id_comp a := a.elim
  comp_id a := a.elim
  assoc a := a.elim

/-- The coends `(A ⊗_S N)(b)` over an empty target `A` exist (there is no `b`). -/
instance emptyHasMulticoequalizer {S : Type u₂} [EnrichedCategory V S]
    (f : EnrichedFunctor V S PEmpty.{u₁ + 1}) (N : EnrichedLeftModule V S) (b : PEmpty.{u₁ + 1}) :
    HasMulticoequalizer ((f.homBimodule.rightAt b).coendIndex N) :=
  b.elim

/-- `− ⊗ Z` preserves the coends over an empty target `A` (there is no `b`). -/
instance emptyPreservesColimit {S : Type u₂} [EnrichedCategory V S]
    (f : EnrichedFunctor V S PEmpty.{u₁ + 1}) (N : EnrichedLeftModule V S) (Z : V)
    (b : PEmpty.{u₁ + 1}) :
    PreservesColimit ((f.homBimodule.rightAt b).coendIndex N).multispan (tensorRight Z) :=
  b.elim

/-- The unique morphism between two modules over the empty `V`-category. -/
def emptyModuleHom (M N : EnrichedLeftModule V PEmpty.{u₁ + 1}) : M ⟶ N where
  app a := a.elim
  comm a := a.elim

/-- Modules over the empty `V`-category have at most one morphism between them. -/
instance emptyModuleHom_subsingleton (M N : EnrichedLeftModule V PEmpty.{u₁ + 1}) :
    Subsingleton (M ⟶ N) :=
  ⟨fun _ _ => EnrichedLeftModule.Hom.ext (funext fun a => a.elim)⟩

/-- Any two modules over the empty `V`-category are (uniquely) isomorphic. -/
def emptyModuleIso (M N : EnrichedLeftModule V PEmpty.{u₁ + 1}) : M ≅ N where
  hom := emptyModuleHom M N
  inv := emptyModuleHom N M
  hom_inv_id := Subsingleton.elim _ _
  inv_hom_id := Subsingleton.elim _ _

/-- The constant augmented simplicial module at `N`, with the unique maps as
identifications `Bar^Δ{n} ≅ Gⁿ⁺¹ N`: a bar construction of `N` relative to the identity of the
empty `V`-category (every identity between module maps holds, there being no objects). -/
noncomputable def emptyBarConstruction (N : EnrichedLeftModule V PEmpty.{u₁ + 1}) :
    BarConstruction (EnrichedFunctor.id V PEmpty.{u₁ + 1}) N :=
  Comonad.BarResolution.mk
    (Comma.mk ((SimplicialObject.const _).obj N) N (𝟙 _))
    (fun _ => emptyModuleIso _ _) (Iso.refl N)
    (fun _ _ => Subsingleton.elim _ _) (fun _ _ => Subsingleton.elim _ _)
    (Subsingleton.elim _ _)

/-- The degenerate witness: over `C = Vect_ℚ` and the empty `Comp_K`-category `A = S = PEmpty`
(`f` its identity, surjective on the empty object set), the identity functor with the identity
augmentation is a bar resolution — every cellwise field quantifies over an object `a : A` and is
vacuous. It shows the fields of `BarResolution` are jointly satisfiable and clears nothing else.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, proof of
Theorem 4.3.2, p. 24, unnumbered.
Catalogue: qt-con-bar-resolution. -/
noncomputable def emptyBarResolution :
    BarResolution (C := VectQ) (f := EnrichedFunctor.id (ChainComplex VectQ ℤ) PEmpty.{1})
      (fun b => b.elim) emptyBarConstruction where
  toFunctor := 𝟭 _
  objIso _ a := a.elim
  map_eq _ a := a.elim
  act_eq _ a := a.elim
  augmentation := 𝟙 _
  augmentation_zero _ a := a.elim
  augmentation_succ _ a := a.elim

end Degenerate

end CategoryTheory.EnrichedLeftModule.Sanity

