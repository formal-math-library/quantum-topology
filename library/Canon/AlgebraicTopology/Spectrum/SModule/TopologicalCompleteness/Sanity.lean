import Canon.AlgebraicTopology.Spectrum.SModule.TopologicalCompleteness
import Mathlib.Topology.Category.CompHaus.Basic
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homotopy.Basic

open CategoryTheory Limits MonoidalCategory Opposite Enriched Simplicial

/-!
# Tests for realizations and homotopies in categories enriched over spaces

* Compactly generated spaces are tensored over themselves. There the internal realization of the
  simplicial set `Δ[n]` is the topological simplex, and that of the empty simplicial space is empty.
* A homotopy out of the tensor with the unit interval is an ordinary homotopy.
* Tensors, cotensors and weighted limits agree with their descriptions by isomorphisms.
-/

namespace CategoryTheory.Enriched.TopologicalCompletenessSanity

/-- A map of spaces into a set carrying the indiscrete topology. -/
def toIndiscrete {X : TopCat.{0}} {Y : Type} (f : X → Y) : X ⟶ TopCat.trivial.obj Y :=
  @TopCat.ofHom X Y _ ⊤ (@ContinuousMap.mk X Y _ ⊤ f continuous_top)

/-- `Type` enriched over `TopCat` by the indiscrete topology on sets of functions. -/
instance indiscreteEnrichment : EnrichedOrdinaryCategory TopCat.{0} Type where
  Hom X Y := TopCat.trivial.obj (X ⟶ Y)
  id X := toIndiscrete fun _ => 𝟙 X
  comp X Y Z := toIndiscrete fun p => (p.1 : X ⟶ Y) ≫ (p.2 : Y ⟶ Z)
  id_comp X Y := by ext; rfl
  comp_id X Y := by ext; rfl
  assoc W X Y Z := by ext; rfl
  homEquiv :=
    { toFun f := toIndiscrete fun _ => f
      invFun φ := φ PUnit.unit
      left_inv _ := rfl
      right_inv _ := by ext; rfl }
  homEquiv_id _ := rfl
  homEquiv_comp _ _ := by ext; rfl

/-- The unit `k ↦ (x ↦ (k, x))` of the tensor `K ⊙ E = K × E`. -/
def prodUnit (K : TopCat.{0}) (E : Type) : K ⟶ (E ⟶[TopCat.{0}] (K × E)) :=
  toIndiscrete fun k => TypeCat.ofHom fun x => (k, x)

/-- `K × E` is the tensor of `K` and `E` in indiscretely enriched `Type`. -/
lemma isTensor_prod (K : TopCat.{0}) (E : Type) : IsTensor K E (K × E) (prodUnit K E) := by
  intro A x μ
  refine ⟨toIndiscrete fun a => TypeCat.ofHom fun p => (show E ⟶ x from μ (p.1, a)) p.2, ?_, ?_⟩
  · apply TopCat.hom_ext; apply ContinuousMap.ext; intro q
    rfl
  · intro g hg
    apply TopCat.hom_ext; apply ContinuousMap.ext; intro a
    refine ConcreteCategory.hom_ext (C := Type) _ _ fun p => ?_
    exact congrArg (fun φ : K ⊗ A ⟶ (E ⟶[TopCat.{0}] x) => (show E ⟶ x from φ (p.1, a)) p.2) hg

section Realization

open KTop CartesianMonoidalCategory

/-- The point `(x, k)` of a product. -/
def pair {E K : KTop.{0}} (x : E) (k : K) : (E ⊗ K : KTop.{0}) := ofP x k

/-- The unit `k ↦ (x ↦ (x, k))` of the product as a tensor. -/
def pairUnit (K E : KTop.{0}) : K ⟶ (ihom E).obj (E ⊗ K) :=
  MonoidalClosed.curry (𝟙 (E ⊗ K))

lemma pairUnit_apply (K E : KTop.{0}) (k : K) (x : E) : fnI (ap (pairUnit K E) k) x = pair x k :=
  curry_apply _ k x

lemma tensor_key {K E A Y : KTop.{0}} (g : A ⟶ (ihom (E ⊗ K)).obj Y) (w : (K ⊗ A : KTop.{0}))
    (x : E) : fnI (ap ((pairUnit K E ⊗ₘ g) ≫ MonoidalClosed.comp E (E ⊗ K) Y) w) x =
      fnI (ap g (ap (snd K A) w)) (pair x (ap (fst K A) w)) :=
  (KTop.comp_apply E (E ⊗ K) Y _ x).trans (congrArg (fnI (ap g (ap (snd K A) w)))
    (pairUnit_apply K E _ x))

/-- In compactly generated spaces the product is the tensor. -/
lemma isTensor_pair (K E : KTop.{0}) : IsTensor K E (E ⊗ K : KTop.{0}) (pairUnit K E) := by
  intro A Y μ
  let θ : ((E ⊗ K) ⊗ A : KTop.{0}) ⟶ Y :=
    lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _)) ≫ MonoidalClosed.uncurry μ
  refine ⟨MonoidalClosed.curry θ, hom_ext' fun w => ihomI_ext fun x => ?_, fun g hg =>
    hom_ext' fun a => ihomI_ext fun z => ?_⟩
  · refine (tensor_key _ w x).trans ((curry_apply θ _ _).trans ?_)
    simp only [θ, MonoidalClosed.uncurry_eq]
    rfl
  · refine Eq.trans ?_ (curry_apply θ _ _).symm
    have := congrArg (fun φ : K ⊗ A ⟶ (ihom E).obj Y =>
      fnI (ap φ (pair (ap (snd E K) z) a)) (ap (fst E K) z)) hg
    refine Eq.trans ((tensor_key g _ _).symm.trans this) ?_
    simp only [θ, MonoidalClosed.uncurry_eq]
    rfl

/-- Compactly generated spaces are tensored over themselves. -/
lemma exists_isTensor (K E : KTop.{0}) :
    ∃ (t : KTop.{0}) (e : K ⟶ (ihom E).obj t), IsTensor K E t e :=
  ⟨_, _, isTensor_pair K E⟩

/-- The chosen tensor `K ⊙ E`. -/
noncomputable abbrev Tensor (K E : KTop.{0}) : KTop.{0} := copowerObj KTop.{0} exists_isTensor K E

/-- The point `(s, x)` of the chosen tensor `K ⊙ E`. -/
noncomputable def point {K E : KTop.{0}} (s : K) (x : E) : Tensor K E :=
  fnI (ap (copowerUnit KTop.{0} exists_isTensor K E) s) x

lemma whiskerLeft_apply {E Y Y' : KTop.{0}} (φ : Y ⟶ Y') (v : (ihom E).obj Y) (x : E) :
    fnI (ap (eHomWhiskerLeft KTop.{0} E φ) v) x = ap φ (fnI v x) := by
  rw [MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerLeft]
  rfl

lemma whiskerRight_apply {E E' Y : KTop.{0}} (g : E ⟶ E') (v : (ihom E').obj Y) (x : E) :
    fnI (ap (eHomWhiskerRight KTop.{0} g Y) v) x = fnI v (ap g x) := by
  rw [MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerRight]
  rfl

lemma copowerDesc_point {K E Y : KTop.{0}} (μ : K ⟶ (ihom E).obj Y) (s : K) (x : E) :
    ap (copowerDesc KTop.{0} exists_isTensor μ) (point s x) = fnI (ap μ s) x :=
  (whiskerLeft_apply _ _ x).symm.trans (congrArg (fun φ : K ⟶ (ihom E).obj Y => fnI (ap φ s) x)
    (copowerUnit_comp_eHomWhiskerLeft_copowerDesc KTop.{0} exists_isTensor μ))

lemma copower_ext {K E Y : KTop.{0}} {φ ψ : Tensor K E ⟶ Y}
    (h : ∀ (s : K) (x : E), ap φ (point s x) = ap ψ (point s x)) : φ = ψ :=
  copower_hom_ext KTop.{0} exists_isTensor (hom_ext' fun s => ihomI_ext fun x =>
    (whiskerLeft_apply φ _ x).trans ((h s x).trans (whiskerLeft_apply ψ _ x).symm))

lemma copowerMap_point {K K' E E' : KTop.{0}} (a : K ⟶ K') (g : E ⟶ E') (s : K) (x : E) :
    ap (copowerMap KTop.{0} exists_isTensor a g) (point s x) = point (ap a s) (ap g x) :=
  (copowerDesc_point _ s x).trans (whiskerRight_apply g _ x)

/-- A set as a discrete space. -/
abbrev discrete : Type ⥤ KTop.{0} := TopCat.discrete ⋙ TopCat.toGeneratedByTopCat

/-- The simplicial set `Δ[n]` as a simplicial space. -/
abbrev simplex (n : ℕ) : SimplicialObject KTop.{0} := yoneda.obj ⦋n⦌ ⋙ discrete

/-- The topological simplices. -/
noncomputable abbrev simp (q : SimplexCategory) : KTop.{0} :=
  SimplicialObject.topologicalSimplices.obj q

/-- The simplex `σ` of `Δ[n]` as a point. -/
abbrev cell {n : ℕ} {j : SimplexCategoryᵒᵖ} (σ : j.unop ⟶ ⦋n⦌) : (simplex n).obj j :=
  toK (T := TopCat.discrete.obj (j.unop ⟶ ⦋n⦌)) σ

/-- The map `Δ^q → Δ^n` of a simplex `σ`, as a point of the space of maps. -/
noncomputable def name {n : ℕ} {q : SimplexCategory} (σ : q ⟶ ⦋n⦌) :
    (ihom (simp q)).obj (simp ⦋n⦌) :=
  toM ⟨ap (SimplicialObject.topologicalSimplices.map σ),
    (SimplicialObject.topologicalSimplices.map σ).hom.hom.continuous.continuousGeneratedBy⟩

/-- The map `(s, σ) ↦ σ_*(s)`. -/
noncomputable def push (n : ℕ) (j : SimplexCategoryᵒᵖ) :
    simp j.unop ⟶ (ihom ((simplex n).obj j)).obj (simp ⦋n⦌) :=
  MonoidalClosed.curry (lift (snd _ _) (fst _ _) ≫ MonoidalClosed.uncurry
    (KTop.mk (A := (simplex n).obj j) (B := (ihom (simp j.unop)).obj (simp ⦋n⦌))
      (fun σ => name (fromK (T := TopCat.discrete.obj (j.unop ⟶ ⦋n⦌)) σ))
      (continuous_comp_fromK (T := TopCat.discrete.obj (j.unop ⟶ ⦋n⦌)) name
        continuous_of_discreteTopology.continuousGeneratedBy)))

lemma push_apply {n : ℕ} {j : SimplexCategoryᵒᵖ} (s : simp j.unop) (σ : j.unop ⟶ ⦋n⦌) :
    fnI (ap (push n j) s) (cell σ) = ap (SimplicialObject.topologicalSimplices.map σ) s := by
  refine (curry_apply _ _ _).trans ?_
  rw [MonoidalClosed.uncurry_eq]
  rfl

/-- The diagram whose coend is the internal realization of `Δ[n]`. -/
noncomputable abbrev diagram (n : ℕ) :=
  functorTensorProductDiagram (copowerBifunctor KTop.{0} exists_isTensor)
    (unopUnop SimplexCategory ⋙ SimplicialObject.topologicalSimplices) (simplex n)

/-- In the coend the points `(σ_*(s), id)` and `(s, σ)` are glued. -/
lemma glue {n : ℕ} {j : SimplexCategoryᵒᵖ} (s : simp j.unop) (σ : j.unop ⟶ ⦋n⦌) :
    ap (coend.ι (diagram n) (op ⦋n⦌))
        (point (ap (SimplicialObject.topologicalSimplices.map σ) s) (cell (𝟙 ⦋n⦌))) =
      ap (coend.ι (diagram n) j) (point s (cell σ)) := by
  have h := congrArg (fun φ : Tensor (simp j.unop) ((simplex n).obj (op ⦋n⦌)) ⟶ _ =>
    ap φ (point s (cell (𝟙 ⦋n⦌)))) (coend.condition (diagram n) σ.op)
  refine Eq.trans (congrArg (ap (coend.ι (diagram n) (op ⦋n⦌))) (copowerMap_point
    (SimplicialObject.topologicalSimplices.map σ) (𝟙 ((simplex n).obj (op ⦋n⦌))) s
      (cell (𝟙 ⦋n⦌))).symm) (h.trans (congrArg (ap (coend.ι (diagram n) j)) ((copowerMap_point
        (𝟙 (simp j.unop)) ((simplex n).map σ.op) s (cell (𝟙 ⦋n⦌))).trans ?_)))
  exact congrArg (fun τ : j.unop ⟶ ⦋n⦌ => point s (cell τ)) (Category.comp_id σ)

/-- The internal realization of a simplicial space. -/
noncomputable abbrev realization (X : SimplicialObject KTop.{0}) : KTop.{0} :=
  SimplicialObject.internalRealization exists_isTensor X

/-- The internal realization of `Δ[n]` is the topological simplex. -/
theorem nonempty_internalRealization_iso (n : ℕ) :
    Nonempty (realization (simplex n) ≅ simp ⦋n⦌) := by
  have hf ⦃i j : SimplexCategoryᵒᵖ⦄ (g : i ⟶ j) : ((diagram n).map g.op).app i ≫
      copowerDesc KTop.{0} exists_isTensor (push n i) = ((diagram n).obj (op j)).map g ≫
        copowerDesc KTop.{0} exists_isTensor (push n j) := by
    refine copower_ext fun s σ => ?_
    let τ : i.unop ⟶ ⦋n⦌ := fromK (T := TopCat.discrete.obj (i.unop ⟶ ⦋n⦌)) σ
    have h₁ := copowerMap_point (SimplicialObject.topologicalSimplices.map g.unop)
      (𝟙 ((simplex n).obj i)) s (cell τ)
    have h₂ := copowerMap_point (𝟙 (simp j.unop)) ((simplex n).map g) s (cell τ)
    refine (congrArg (ap (copowerDesc KTop.{0} exists_isTensor (push n i))) h₁).trans
      (((copowerDesc_point (push n i) _ (cell τ)).trans (push_apply _ τ)).trans ?_)
    refine Eq.trans ?_ (((copowerDesc_point (push n j) s (cell (g.unop ≫ τ))).trans
      (push_apply s (g.unop ≫ τ))).symm.trans
        (congrArg (ap (copowerDesc KTop.{0} exists_isTensor (push n j))) h₂).symm)
    exact (congrArg (fun φ => ap φ s)
      (SimplicialObject.topologicalSimplices.map_comp g.unop τ)).symm
  let inv : simp ⦋n⦌ ⟶ coend (diagram n) :=
    lift (KTop.mk (fun _ => cell (𝟙 ⦋n⦌)) continuous_const)
      (copowerUnit KTop.{0} exists_isTensor (simp ⦋n⦌) ((simplex n).obj (op ⦋n⦌))) ≫
        (ihom.ev _).app _ ≫ coend.ι (diagram n) (op ⦋n⦌)
  have hinv (s : simp ⦋n⦌) : ap inv s =
      ap (coend.ι (diagram n) (op ⦋n⦌)) (point s (cell (𝟙 ⦋n⦌))) := rfl
  have hdesc {j : SimplexCategoryᵒᵖ} (s : simp j.unop) (σ : j.unop ⟶ ⦋n⦌) :
      ap (coend.desc _ hf) (ap (coend.ι (diagram n) j) (point s (cell σ))) =
        ap (SimplicialObject.topologicalSimplices.map σ) s :=
    (congrArg (fun φ => ap φ (point s (cell σ))) (coend.ι_desc _ hf j)).trans
      ((copowerDesc_point (push n j) s (cell σ)).trans (push_apply s σ))
  refine ⟨⟨coend.desc _ hf, inv, coend.hom_ext fun j => copower_ext fun s σ => ?_,
    hom_ext' fun s => ?_⟩⟩
  · let τ : j.unop ⟶ ⦋n⦌ := fromK (T := TopCat.discrete.obj (j.unop ⟶ ⦋n⦌)) σ
    exact (congrArg (ap inv) (hdesc s τ)).trans ((hinv _).trans (glue s τ))
  · exact (hdesc s (𝟙 ⦋n⦌)).trans
      (congrArg (fun φ => ap φ s) (SimplicialObject.topologicalSimplices.map_id ⦋n⦌))

/-- The internal realization of the empty simplicial space is empty. -/
theorem isEmpty_internalRealization :
    IsEmpty (realization ((Functor.const SimplexCategoryᵒᵖ).obj (discrete.obj PEmpty))) := by
  let D := functorTensorProductDiagram (copowerBifunctor KTop.{0} exists_isTensor)
    (unopUnop SimplexCategory ⋙ SimplicialObject.topologicalSimplices)
      ((Functor.const SimplexCategoryᵒᵖ).obj (discrete.obj PEmpty))
  let f (j : SimplexCategoryᵒᵖ) : (D.obj (op j)).obj j ⟶ discrete.obj PEmpty :=
    copowerDesc KTop.{0} exists_isTensor (v := simp j.unop) (m := discrete.obj PEmpty)
      (MonoidalClosed.curry (fst _ _))
  exact ⟨fun x => (fromK (ap (coend.desc (F := D) f fun _ _ _ => copower_ext fun _ x =>
    (fromK (T := TopCat.discrete.obj PEmpty) x).elim) x)).elim⟩

end Realization

/-- A homotopy `h : I × A → B` from `f` to `g` restricts to `f` at `0 ∈ I` and to `g` at
`1 ∈ I`. -/
theorem tensorHomotopy_hom_zero_one {A B : Type} {f g : A ⟶ B}
    (H : TensorHomotopy (isTensor_prod TopCat.I.{0} A) f g) (a : A) :
    H.hom (ULift.up 0, a) = f a ∧ H.hom (ULift.up 1, a) = g a :=
  ⟨ConcreteCategory.congr_hom (C := Type) (X := A) (Y := B)
      (ConcreteCategory.congr_hom H.hom_zero PUnit.unit) a,
    ConcreteCategory.congr_hom (C := Type) (X := A) (Y := B)
      (ConcreteCategory.congr_hom H.hom_one PUnit.unit) a⟩

/-- In indiscretely enriched `Type` the constant maps `True` and `False : ∗ → Prop` are
homotopic: `h(s, ∗) = (s = 0)`. The two ends are independent conditions. -/
theorem nonempty_tensorHomotopy_true_false :
    Nonempty (TensorHomotopy (isTensor_prod TopCat.I.{0} PUnit.{1})
      (TypeCat.ofHom fun _ => True : PUnit.{1} ⟶ Prop) (TypeCat.ofHom fun _ => False)) := by
  refine ⟨⟨TypeCat.ofHom fun p => p.1 = ULift.up 0, ?_, ?_⟩⟩
  · apply TopCat.hom_ext; apply ContinuousMap.ext; intro u
    refine ConcreteCategory.hom_ext (C := Type) _ _ fun x => ?_
    exact eq_self _
  · apply TopCat.hom_ext; apply ContinuousMap.ext; intro u
    refine ConcreteCategory.hom_ext (C := Type) _ _ fun x => ?_
    refine eq_false fun h => ?_
    have h₁ : (ULift.up 1 : ULift unitInterval) = ULift.up 0 := h
    have h' := congrArg (fun v : ULift unitInterval => (v.down : ℝ)) h₁
    simp at h'

/-- The unit interval `TopCat.I` is compact. -/
instance compactSpace_I : CompactSpace TopCat.I.{0} :=
  inferInstanceAs (CompactSpace (ULift unitInterval))

/-- The unit interval `TopCat.I` is Hausdorff. -/
instance t2Space_I : T2Space TopCat.I.{0} :=
  inferInstanceAs (T2Space (ULift unitInterval))

/-- Compact Hausdorff spaces enriched over spaces by the compact-open topology
(composition is continuous since the middle space is locally compact). -/
instance compactOpenEnrichment : EnrichedOrdinaryCategory TopCat.{0} CompHaus.{0} where
  Hom X Y := TopCat.of C(X, Y)
  id X := TopCat.ofHom (ContinuousMap.const _ (ContinuousMap.id X))
  comp X Y Z := TopCat.ofHom ⟨fun p => p.2.comp p.1, ContinuousMap.continuous_comp'⟩
  id_comp X Y := by ext; rfl
  comp_id X Y := by ext; rfl
  assoc W X Y Z := by ext; rfl
  homEquiv :=
    { toFun f := TopCat.ofHom (ContinuousMap.const _ (ConcreteCategory.hom f))
      invFun φ := ConcreteCategory.ofHom (φ PUnit.unit)
      left_inv _ := rfl
      right_inv _ := by ext; rfl }
  homEquiv_id _ := rfl
  homEquiv_comp _ _ := by ext; rfl

/-- The cylinder `I × A` of a compact Hausdorff space. -/
abbrev cyl (A : CompHaus.{0}) : CompHaus.{0} := CompHaus.of (TopCat.I.{0} × A)

/-- The unit `s ↦ (a ↦ (s, a))` of the tensor `I ⊙ A = I × A`. -/
def cylUnit (A : CompHaus.{0}) : TopCat.I.{0} ⟶ (A ⟶[TopCat.{0}] cyl A) :=
  TopCat.ofHom (ContinuousMap.id (TopCat.I.{0} × A)).curry

/-- `I × A` is the tensor of the unit interval with `A` (exponential law for the
compact-open topology). -/
lemma isTensor_cyl (A : CompHaus.{0}) : IsTensor TopCat.I.{0} A (cyl A) (cylUnit A) := by
  intro A' x μ
  let m : C(TopCat.I.{0} × A', C(A, x)) := μ.hom
  let F : C(A' × (TopCat.I.{0} × A), x) :=
    ⟨fun p => m (p.2.1, p.1) p.2.2,
      continuous_eval.comp ((m.continuous.comp
        (continuous_snd.fst.prodMk continuous_fst)).prodMk continuous_snd.snd)⟩
  refine ⟨TopCat.ofHom F.curry, ?_, ?_⟩
  · ext; rfl
  · intro g hg
    apply TopCat.hom_ext; apply ContinuousMap.ext; intro a'
    refine ContinuousMap.ext fun p => ?_
    exact congrArg (fun φ : TopCat.I.{0} ⊗ A' ⟶ (A ⟶[TopCat.{0}] x) =>
      (show C(A, x) from φ (p.1, a')) p.2) hg

/-- In compact Hausdorff spaces, enriched by the compact-open topology and tensored by `I × A`,
there is a homotopy `I ⊙ A → B` from `f` to `g` iff `f` and `g` are homotopic as continuous maps
(EKMM Remark VII.2.12 with `ℰ` a category of spaces). -/
theorem nonempty_tensorHomotopy_iff_homotopic {A B : CompHaus.{0}} (f g : A ⟶ B) :
    Nonempty (TensorHomotopy (isTensor_cyl A) f g) ↔
      (ConcreteCategory.hom f).Homotopic (ConcreteCategory.hom g) := by
  constructor
  · rintro ⟨H⟩
    refine ⟨⟨⟨fun p => H.hom (ULift.up p.1, p.2), by fun_prop⟩, fun a => ?_, fun a => ?_⟩⟩
    · exact congrArg (fun φ : C(A, B) => φ a) (ConcreteCategory.congr_hom H.hom_zero PUnit.unit)
    · exact congrArg (fun φ : C(A, B) => φ a) (ConcreteCategory.congr_hom H.hom_one PUnit.unit)
  · rintro ⟨H⟩
    refine ⟨⟨CompHausLike.ofHom _ ⟨fun p => H (p.1.down, p.2), by fun_prop⟩, ?_, ?_⟩⟩
    · apply TopCat.hom_ext; apply ContinuousMap.ext; intro u
      exact ContinuousMap.ext fun a => H.apply_zero a
    · apply TopCat.hom_ext; apply ContinuousMap.ext; intro u
      exact ContinuousMap.ext fun a => H.apply_one a

/-- The unit interval as a compact Hausdorff space. -/
abbrev unitIntervalCompHaus : CompHaus.{0} := CompHaus.of unitInterval

/-- The constant map at `0` of the unit interval. -/
def constZeroUnitInterval : unitIntervalCompHaus ⟶ unitIntervalCompHaus :=
  CompHausLike.ofHom _ (ContinuousMap.const _ 0)

/-- The straight-line contraction `h(s, a) = (1 - s) a` of the unit interval, a homotopy in
compact Hausdorff spaces (enriched and tensored over spaces by the compact-open topology, with
`I ⊙ A = I × A`) from the identity to the constant map at `0`; the two ends are different maps
of a non-trivial space, so the homotopy is not constant. -/
def tensorHomotopy_prepWitness :
    TensorHomotopy (isTensor_cyl unitIntervalCompHaus) (𝟙 unitIntervalCompHaus)
      constZeroUnitInterval where
  hom := CompHausLike.ofHom _ ⟨fun p => unitInterval.symm p.1.down * p.2, by fun_prop⟩
  hom_zero := by
    apply TopCat.hom_ext; apply ContinuousMap.ext; intro u
    refine ContinuousMap.ext fun a => ?_
    change unitInterval.symm 0 * a = a
    rw [unitInterval.symm_zero, one_mul]
  hom_one := by
    apply TopCat.hom_ext; apply ContinuousMap.ext; intro u
    refine ContinuousMap.ext fun a => ?_
    change unitInterval.symm 1 * a = 0
    rw [unitInterval.symm_one, zero_mul]

universe u w u₁ v₁

section Agreement

attribute [local instance] MonoidalClosed.enrichedCategorySelf

/-- For closed `V`, the comparison maps `tensorComparison V e n :
M(t, n) ⟶ [v, M(m, n)]` are all invertible (`(t, e)` is an `EnrichedTensor`) exactly when EKMM's
natural isomorphism `ℰ(v ⊙ m, n) ≅ 𝒰(v, ℰ(m, n))` holds on `A`-points: every
`v ⊗ A → M(m, n)` is `(e ⊗ g) ≫ ∘` for a unique `g : A → M(t, n)`. -/
theorem tensorComparison_agreement {V : Type u} [Category.{w} V] [MonoidalCategory V]
    [MonoidalClosed V] {M : Type u₁} [EnrichedCategory V M] {v : V} {m t : M}
    (e : v ⟶ (m ⟶[V] t)) :
    (∀ n : M, IsIso (tensorComparison V e n)) ↔
      ∀ (A : V) (n : M) (μ : v ⊗ A ⟶ (m ⟶[V] n)),
        ∃! g : A ⟶ (t ⟶[V] n), (e ⊗ₘ g) ≫ eComp V m t n = μ :=
  (isTensor_iff_isIso_tensorComparison e).symm

/-- Agreement with EKMM's form of a tensored category: for closed `V`, the chosen tensor
`v ⊙ m` of the functor `⊗_ℰ = copowerBifunctor V ht` carries the natural isomorphism
`ℰ(v ⊙ m, n) ≅ [v, ℰ(m, n)]` of Definition VII.2.2: its `tensorComparison` is invertible. -/
theorem isIso_tensorComparison_copowerBifunctor {V : Type u} [Category.{w} V]
    [MonoidalCategory V] [MonoidalClosed V] {K : Type u₁} [Category.{v₁} K]
    [EnrichedOrdinaryCategory V K]
    (ht : ∀ (v : V) (m : K), ∃ (t : K) (e : v ⟶ (m ⟶[V] t)), IsTensor v m t e)
    (v : V) (m n : K) :
    IsIso (tensorComparison V
      (copowerUnit V ht v m : v ⟶ (m ⟶[V] ((copowerBifunctor V ht).obj v).obj m)) n) :=
  (isTensor_iff_isIso_tensorComparison _).1 (isTensor_copowerUnit V ht v m) n

/-- For symmetric closed `V`, the comparison maps
`cotensorComparison V e m : M(m, p) ⟶ [v, M(m, n)]` are all invertible (`(p, e)` is an
`EnrichedCotensor`) exactly when EKMM's natural isomorphism `𝒰(v, ℰ(m, n)) ≅ ℰ(m, F(v, n))`
holds on `A`-points: every `A ⊗ v → M(x, n)` is `(g ⊗ e) ≫ ∘` for a unique `g : A → M(x, p)`. -/
theorem cotensorComparison_agreement {V : Type u} [Category.{w} V] [MonoidalCategory V]
    [MonoidalClosed V] [SymmetricCategory V] {M : Type u₁} [EnrichedCategory V M]
    {v : V} {n p : M} (e : v ⟶ (p ⟶[V] n)) :
    (∀ m : M, IsIso (cotensorComparison V e m)) ↔
      ∀ (A : V) (x : M) (μ : A ⊗ v ⟶ (x ⟶[V] n)),
        ∃! g : A ⟶ (x ⟶[V] p), (g ⊗ₘ e) ≫ eComp V x p n = μ :=
  (isCotensor_iff_isIso_cotensorComparison e).symm

/-- `M` is topologically complete (`HasWeightedLimits`) iff every
indexed (weighted) limit over a small `V`-category has a limiting weighted cone, and
topologically cocomplete (`HasWeightedColimits`) iff every indexed colimit has a colimiting
weighted cocone: EKMM Definition VII.2.5 with Kelly's indexed (co)limits. -/
theorem hasWeightedLimits_agreement (V : Type u) [Category.{w} V] [MonoidalCategory V]
    [MonoidalClosed V] [BraidedCategory V] (M : Type u₁) [EnrichedCategory V M] :
    (HasWeightedLimits V M ↔ ∀ (D : Type w) [EnrichedCategory V D]
        (W : EnrichedFunctor V D V) (F : EnrichedFunctor V D M),
          ∃ c : WeightedCone W F, c.IsLimit) ∧
      (HasWeightedColimits V M ↔ ∀ (D : Type w) [EnrichedCategory V D]
        (W : EnrichedFunctor V Dᵒᵖ V) (F : EnrichedFunctor V D M),
          ∃ c : WeightedCocone W F, c.IsColimit) := by
  refine ⟨⟨fun h => ?_, fun h => ⟨?_⟩⟩, ⟨fun h => ?_, fun h => ⟨?_⟩⟩⟩
  · intro D _ W F
    exact (h.hasWeightedLimit D W F).exists_isLimit
  · intro D _ W F
    exact ⟨h D W F⟩
  · intro D _ W F
    exact (h.hasWeightedColimit D W F).exists_isColimit
  · intro D _ W F
    exact ⟨h D W F⟩

end Agreement

end CategoryTheory.Enriched.TopologicalCompletenessSanity
