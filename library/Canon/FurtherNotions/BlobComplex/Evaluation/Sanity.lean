import Canon.Lemmas.FurtherNotions.BlobComplex.SingleHomeomorphisms
import Canon.Lemmas.StatementNotions.PLBlobAction.Balls
import Canon.Lemmas.StatementNotions.PLBlobCategory.BallCategory
import Canon.Lemmas.StatementNotions.PLCollar.Balls
import Canon.FurtherNotions.BlobComplex.Evaluation

/-!
# Tests for families of homeomorphisms of the interval acting by evaluation

* The homeomorphisms of the cylinder `Y × [0, 1]` that fix its boundary are products there.  They
  are all such homeomorphisms exactly if `Y` has no boundary.  A homeomorphism that is a product on
  the boundary keeps the fields with given ends and a product on the side.
* An evaluation map restricts to an action of the homeomorphisms that fix the boundary.  If `Y` has
  no boundary, then the evaluation maps are exactly these actions.  For every `Y` there is one if
  there is such an action, and if homeomorphisms of the interval act by maps homotopic to the
  identity.
* A family of homeomorphisms of the interval has exactly one product with `Y`.  On these products
  all evaluation maps agree up to homotopy.
* If the families act by evaluation, then a single homeomorphism `f` acts as `Y × f`.  So they do
  not act by evaluation if all single homeomorphisms act as the identity, or if they act by zero.
* On the cylinder over a ball there is an action by evaluation, for all fields and all local
  relations.  An action in which single homeomorphisms act as their products with `Y` is homotopic
  to one by evaluation.
-/

noncomputable section

namespace FurtherNotions.BlobComplex.EvaluationSanity

open CategoryTheory Function MonoidalCategory Simplicial
open PLBlob LocalRelations StatementNotions.ChainPairing

universe w

variable {n : ℕ} {Y : Manifold n}

/-! ### Homeomorphisms of the cylinder -/

/-- The homeomorphisms that fix the boundary of the cylinder are products there. -/
theorem homeoSimplices_le :
    homeoSimplices (Y.cylinder .unit) (Y.cylinder .unit) 1 ≤ cylinderHomeos Y :=
  BlobComplex.homeoSimplices_le

/-- They are all homeomorphisms that are products on the boundary if and only if `Y` has no
boundary. -/
theorem homeoSimplices_eq_iff :
    homeoSimplices (Y.cylinder .unit) (Y.cylinder .unit) 1 = cylinderHomeos Y ↔ IsEmpty Y.bdry := by
  refine ⟨fun h => ⟨fun y => ?_⟩, fun _ => homeoSimplices_eq⟩
  obtain ⟨f, hf⟩ := OneBall.exists_map_half
  obtain ⟨φ, hφ⟩ := exists_embedding zero_lt_one le_rfl le_rfl f (T := ∅) nofun
  obtain ⟨τ, hτ⟩ := exists_isProductFamily (Y := Y) (σ := φ) fun t x =>
    (EquivLike.surjective f.1 x).imp fun z hz => (Subtype.ext (hφ t z)).trans hz
  let s : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  let q : Y.cylinder .unit := Y.cylinderSide .unit ⟨Fin.cons s.1 y.1, s.2, y.2⟩
  obtain ⟨x, hx⟩ : q ∈ Set.range (Manifold.incl _) :=
    Y.mem_range_cylinder_incl.2 (.inr (.inr ⟨_, rfl⟩))
  have h1 : cylinderHomeos.eval τ default q = q := hx ▸ (h.ge _ τ.2).2 default x
  have h2 := ((hτ default).2 q).2.symm.trans (congrArg (Y.cylinderHeight .unit) h1)
  have h3 : (1 / 3 : ℝ) = 1 / 2 :=
    (hf s rfl).symm.trans ((hφ default s).symm.trans (congrArg Subtype.val h2))
  norm_num at h3

variable {S : SystemOfFields (n + 1)}

/-- A homeomorphism that is a product on the boundary **keeps the boundary condition**: it carries
fields with given ends, and a product field on the side, to such fields. -/
theorem map_boundary_mem {Φ : (Y.cylinder .unit).Homeo (Y.cylinder .unit)}
    {τ : (cylinderHomeos Y : SSet) _⦋0⦌} (hτ : ∀ t, cylinderHomeos.eval τ t = Φ) {x y : S.Field Y}
    {d : S.Field Y.bdry} {c} (hc : c ∈ S.boundaryConditions .unit (Y.cylinderStart .unit)
      (Y.cylinderEnd .unit) (Y.cylinderSide .unit) x y d) :
    S.map Φ.boundary c ∈ S.boundaryConditions .unit (Y.cylinderStart .unit) (Y.cylinderEnd .unit)
      (Y.cylinderSide .unit) x y d := by
  obtain ⟨f, hf⟩ := cylinderHomeos.exists_eval_incl τ default
  have h : Φ.boundary = (Y.cylinderHomeo f).boundary := PLHomeo.ext fun x =>
    Manifold.incl_injective _ ((congrFun (hτ default) _).symm.trans (hf x))
  exact h ▸ Y.map_mem_boundaryConditions f hc

/-! ### Evaluation maps -/

section

variable {K : Type w} [CommRing K] {U : LocalRelations S K}
  {C : Set (S.Field (Y.cylinder .unit).boundary)}

/-- The restriction of an action to the homeomorphisms that fix the boundary. -/
def restrict (e : cylinderHomeoChains K Y ⊗ U.blobComplex C ⟶ U.blobComplex C) :
    homeoChains K (Y.cylinder .unit) (Y.cylinder .unit) 1 ⊗ U.blobComplex C ⟶ U.blobComplex C :=
  SSet.chainComplexMap (SSet.uliftFunctor.{w}.map (SSet.Subcomplex.homOfLE homeoSimplices_le))
    (ModuleCat.of K K) ▷ _ ≫ e

variable {e e' : cylinderHomeoChains K Y ⊗ U.blobComplex C ⟶ U.blobComplex C}

/-- An evaluation map restricts to an action of the homeomorphisms that fix the boundary. -/
theorem extendsHomeoAction_restrict (he : IsEvaluationMap (Y := Y) U e) :
    ExtendsHomeoAction (X := Y.cylinder .unit) U (restrict e) := he.extendsHomeoAction

/-- If `Y` has no boundary, then the evaluation maps are exactly these actions. -/
theorem isEvaluationMap_iff [IsEmpty Y.bdry] :
    IsEvaluationMap (Y := Y) U e ↔ ExtendsHomeoAction (X := Y.cylinder .unit) U (restrict e) := by
  refine ⟨extendsHomeoAction_restrict, fun h f τ hτ => ?_⟩
  obtain ⟨g, hg⟩ := cylinderHomeos.exists_eval_incl τ default
  have hf x : f (Manifold.incl _ x) = Manifold.incl _ x :=
    (congrFun (hτ default) _).symm.trans ((hg x).trans (cylinderHomeo_incl g x))
  let σ : (homeoSimplices (Y.cylinder .unit) (Y.cylinder .unit) 1 : SSet) _⦋0⦌ := homeoSimplices.mk
    (fun _ => f) f.isPL.isPLFamily (fun _ => EquivLike.bijective f) fun _ => hf
  obtain rfl : (⟨σ.1, homeoSimplices_le _ σ.2⟩ : (cylinderHomeos Y : SSet) _⦋0⦌) = τ :=
    cylinderHomeos.ext (funext fun t => (hτ t).symm)
  exact congrArg (fun g => (λ_ _).inv ≫ g) (unitHom_chainComplexMap (SSet.uliftFunctor.{w}.map
    (SSet.Subcomplex.homOfLE (homeoSimplices_le (Y := Y)))) e ⟨σ⟩) ▸ h f hf

/-- If homeomorphisms of the interval act by maps homotopic to the identity, then there is an
**evaluation map** exactly if the homeomorphisms that fix the boundary act. -/
theorem exists_isEvaluationMap_iff (h : ∀ f : OneBall.unit ⟶ OneBall.unit, ∃ hf, Nonempty (Homotopy
    (U.push (.homeo (Y.cylinderHomeo f)) hf : U.blobComplex C ⟶ U.blobComplex C) (𝟙 _))) :
    (∃ e, IsEvaluationMap (Y := Y) U (C := C) e) ↔
      ∃ e, ExtendsHomeoAction (X := Y.cylinder .unit) U (C := C) e :=
  ⟨fun ⟨_, he⟩ => ⟨_, he.extendsHomeoAction⟩, fun hU => exists_isEvaluationMap hU h⟩

/-- On the products of `Y` with families of homeomorphisms of the interval all evaluation maps
**agree up to homotopy**. -/
theorem nonempty_homotopy (he : IsEvaluationMap (Y := Y) U e)
    (he' : IsEvaluationMap (Y := Y) U e') :
    Nonempty (Homotopy (SSet.chainComplexMap (homeosToProducts Y) (ModuleCat.of K K) ▷ _ ≫ e)
      (SSet.chainComplexMap (homeosToProducts Y) (ModuleCat.of K K) ▷ _ ≫ e')) :=
  he.nonempty_homotopy he'

/-! ### Actions by evaluation -/

/-- A family of homeomorphisms of the interval has **exactly one product** with `Y`. -/
theorem existsUnique_isProductFamily {m : ℕ} {σ : (embeddings ∅) _⦋m⦌}
    (hσ : ∀ t, Surjective (σ.1 t)) :
    ∃! τ : (cylinderHomeos Y : SSet) _⦋m⦌, IsProductFamily σ τ :=
  (exists_isProductFamily hσ).imp fun _ h => ⟨h, fun _ h' => h'.unique h⟩

/-- A single homeomorphism `f` of the interval acts as `Y × f`: it carries the blobs, the field and
the labels of a diagram along. -/
theorem isPushMap {a : (embeddingChains K ∅).X ⊗ U.blobComplex C ⟶ U.blobComplex C}
    (ha : ActsByEvaluation U a) {f : OneBall.unit ⟶ .unit} {φ : (embeddings ∅) _⦋0⦌}
    (hφ : ∀ t x, φ.1 t x = f.1 x) :
    IsPushMap (.homeo (Y.cylinderHomeo f)) ((λ_ _).inv ≫ vertexChain K φ ▷ _ ≫ a) :=
  ha.isPushMap hφ

/-- **Non-example**: the families do not act by evaluation if they act by zero. -/
theorem not_actsByEvaluation_zero [Nontrivial K] {x : S.Field (Y.cylinder .unit)}
    (hx : S.bd x ∈ C) :
    ¬ActsByEvaluation U
      (0 : (embeddingChains K ∅).X ⊗ U.blobComplex C ⟶ U.blobComplex C) := fun h => by
  have e : ⇑(Y.cylinderHomeo (𝟙 .unit)) = id := funext (Y.cylinderHomeo_id _)
  have h1 := (h.isPushMap (f := 𝟙 _) (φ := 1) fun _ _ => rfl).ofField_comp hx
    (e ▸ S.restricts_id x : S.Restricts (Y.cylinderHomeo (𝟙 .unit)) x x)
  exact ofField_eq_zero_iff.not.2 (not_not.2 hx) (h1.symm.trans (by simp))

end

/-- **Non-example**: over `Y = [0, 1]`, if all functions to a set with two elements are fields, the
families do not act by evaluation if every single homeomorphism acts as the identity. -/
theorem not_actsByEvaluation_interval {K : Type w} [CommRing K] [Nontrivial K]
    {U : LocalRelations (functions 2 Bool) K}
    {C : Set ((functions 2 Bool).Field (interval.cylinder .unit).boundary)}
    (hC : ⟨fun _ => false, one_le_two⟩ ∈ C)
    {a : (embeddingChains K ∅).X ⊗ U.blobComplex C ⟶ U.blobComplex C}
    (ha : ∀ φ, vertexChain K φ ▷ _ ≫ a = (λ_ _).hom) : ¬ActsByEvaluation U a := by
  refine not_actsByEvaluation_of_vertexChain_eq (y := interval.mk (1 / 2) (by norm_num)) ?_ hC ha
  refine (interval.mem_range_incl_iff _).not.2 ?_
  norm_num

/-- **Example**: on the cylinder over a ball there is an action by evaluation, for all fields and
all local relations. -/
theorem exists_actsByEvaluation {K : Type w} [Field K] (U : LocalRelations S K) (hY : Y.IsBall)
    {d : S.Field Y.bdry} (x y : {x : S.Field Y // S.Restricts Y.bdryIncl x d}) :
    ∃ a : (embeddingChains K ∅).X ⊗ (U.cylinderComplex d x y).obj .unit ⟶
      (U.cylinderComplex d x y).obj .unit, ActsByEvaluation U a :=
  let ⟨A⟩ := hY.nonempty_blobCategory U d
  ⟨_, A.actsByEvaluation_families x y⟩

/-- **Example**: on the cylinder over a ball, an action of the families in which single
homeomorphisms act as their products with `Y` can be replaced by a homotopic one by evaluation. -/
theorem exists_actsByEvaluation_of_isBall {K : Type w} [Field K] {U : LocalRelations S K}
    {C : Set (S.Field (Y.cylinder .unit).boundary)} (hY : Y.IsBall)
    {a : (embeddingChains K ∅).X ⊗ U.blobComplex C ⟶ U.blobComplex C}
    (ha : vertexChain K 1 ▷ U.blobComplex C ≫ a = (λ_ _).hom)
    (h : ∀ (f : OneBall.unit ⟶ OneBall.unit) (φ : (embeddings ∅) _⦋0⦌), (∀ t x, φ.1 t x = f.1 x) →
      ∃ hf, vertexChain K φ ▷ _ ≫ a = (λ_ _).hom ≫ U.push (.homeo (Y.cylinderHomeo f)) hf) :
    ∃ a', Nonempty (Homotopy a' a) ∧ ActsByEvaluation U a' := by
  obtain ⟨a', h1, -, h2⟩ := BlobComplex.exists_actsByEvaluation
    ((U.exists_isCoherentAction_of_isBall (hY.cylinder .unit) C).imp fun _ h => h.2) ha h
  exact ⟨a', h1, h2⟩

end FurtherNotions.BlobComplex.EvaluationSanity

end
