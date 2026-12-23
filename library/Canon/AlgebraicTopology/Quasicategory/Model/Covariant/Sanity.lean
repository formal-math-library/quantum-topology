import Canon.AlgebraicTopology.Quasicategory.Model.Covariant
import Canon.AlgebraicTopology.SimplicialCategory.DwyerKan.Sanity
import Canon.Lemmas.ComplementaryLemmas.SegalPrecategory.GroupOfTwoCells
import Canon.Lemmas.ComplementaryLemmas.SegalPrecategory.Level
import Canon.Lemmas.ComplementaryLemmas.SegalPrecategory.OrderedMonoid
import Mathlib.AlgebraicTopology.ModelCategory.Instances
import Mathlib.AlgebraicTopology.ModelCategory.Opposite
import Mathlib.AlgebraicTopology.ModelCategory.Transport
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.SingleObj

universe u v

open CategoryTheory Limits Opposite Simplicial MonoidalCategory HomotopicalAlgebra SSet
open CategoryTheory.SimplicialObject

namespace SSet.CovariantSanity

/-- Characterisation: the created classes on `M_{K/}` are a model structure (transport of the
opposite of Mathlib's structure on `Mᵒᵖ_{/K}` along `M_{K/} ≌ (Mᵒᵖ_{/K})ᵒᵖ`).
Catalogue: ht-con-canonical-model-structure-on-simplicial-sets-under-k. -/
theorem exists_modelCategory_under {M : Type u} [Category.{v} M] [ModelCategory M] (K : M) :
    ∃ h : ModelCategory (Under K),
      h.categoryWithCofibrations = (inferInstance : CategoryWithCofibrations (Under K)) ∧
      h.categoryWithFibrations = (inferInstance : CategoryWithFibrations (Under K)) ∧
      h.categoryWithWeakEquivalences = (inferInstance : CategoryWithWeakEquivalences (Under K)) :=
  ⟨ModelCategory.transport
    ((opOpEquivalence (Under K)).symm.trans (Over.opEquivOpUnder K).op.symm) rfl rfl rfl,
    rfl, rfl, rfl⟩

/-- Agreement: the map from the initial object `(K, 𝟙)` to `X` in `M_{K/}` is a cofibration iff
the structure map `K ⟶ X` is a cofibration of `M`.
Catalogue: ht-con-canonical-model-structure-on-simplicial-sets-under-k. -/
theorem cofibration_homMk_iff {M : Type u} [Category.{v} M] [CategoryWithCofibrations M] {K : M}
    (X : Under K) :
    Cofibration (Under.homMk X.hom : Under.mk (𝟙 K) ⟶ X) ↔ Cofibration X.hom := by
  simp only [cofibration_iff]
  rfl

/-- The initial object `(∂Δ¹, 𝟙)` of `sSet_{*,*}`. -/
def initialObj : TwoPointed.{u} :=
  Under.mk (T := Joyal.{u}) (X := (∂Δ[1] : SSet.{u})) (Y := (∂Δ[1] : SSet.{u})) (𝟙 _)

/-- The structure map `(∂Δ¹, 𝟙) ⟶ Δ¹` in `sSet_{*,*}`. -/
def intervalInclusion : initialObj.{u} ⟶ TwoPointed.interval.{u} :=
  Under.homMk (U := initialObj.{u}) (V := TwoPointed.interval.{u}) (∂Δ[1]).ι
    (Category.id_comp _)

/-- Degenerate case: `Δ¹ ∈ sSet_{*,*}` is cofibrant (`∂Δ¹ ↪ Δ¹` is a monomorphism).
Catalogue: ht-def-simplicial-sets-with-two-distinguished-vertices-with-the-joy. -/
theorem cofibration_interval : Cofibration intervalInclusion.{u} :=
  ⟨(inferInstance : Mono (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι)⟩

/-- The collapse `Δ¹ ⟶ Δ⁰` in `sSet_{*,*}`, the two vertices identified. -/
noncomputable def collapse : TwoPointed.interval.{u} ⟶
    (Under.mk (T := Joyal.{u}) (X := (∂Δ[1] : SSet.{u})) (Y := Δ[0])
      ((∂Δ[1]).ι ≫ stdSimplex.isTerminalObj₀.from Δ[1]) : TwoPointed.{u}) :=
  Under.homMk (U := TwoPointed.interval.{u}) (stdSimplex.isTerminalObj₀.from Δ[1]) rfl

/-- Non-instance: the collapse `Δ¹ ⟶ Δ⁰` is not a cofibration of `sSet_{*,*}`.
Catalogue: ht-def-simplicial-sets-with-two-distinguished-vertices-with-the-joy. -/
theorem not_cofibration_collapse : ¬ Cofibration collapse.{u} := by
  rintro ⟨h⟩
  have hm : Mono (stdSimplex.isTerminalObj₀.{u}.from Δ[1]) := h
  have h1 := hm.right_cancellation (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)))
    (SSet.stdSimplex.map (SimplexCategory.δ 1)) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have h2 := congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ ↦ f.toOrderHom 0)
    (SSet.stdSimplex.map_injective h1)
  exact absurd h2 (by decide)

/-- Non-instance: the map `∅ ⟶ Δ⁰` is not a Joyal weak equivalence (in the rigidifications
`C[∅] = ∅` and `C[Δ⁰]`, `π₀` of the induced simplicial functor is not essentially surjective).
Catalogue: ht-def-simplicial-sets-with-two-distinguished-vertices-with-the-joy. -/
theorem not_weakEquivalence_empty :
    ¬ (HomotopicalAlgebra.weakEquivalences Joyal.{0})
      (X := ((Functor.const _).obj PEmpty : SSet.{0})) (Y := (Δ[0] : SSet.{0}))
      (stdSimplex.isTerminalObj₀.from _) :=
  DwyerKanSanity.not_isWeakCategoricalEquivalence_empty _

/-- Degenerate case: identities of `sSet_{*,*}` are weak equivalences (their underlying maps are
identities, categorical equivalences).
Catalogue: ht-def-simplicial-sets-with-two-distinguished-vertices-with-the-joy. -/
theorem weakEquivalence_id_twoPointed (X : TwoPointed.{u}) : WeakEquivalence (𝟙 X) := by
  rw [weakEquivalence_iff]
  exact DwyerKanSanity.isWeakCategoricalEquivalence_id (X := (X.right : SSet.{u}))

/-- Degenerate case: every isomorphism of `sSet_{*,*}` is a fibration (its underlying map is an
isomorphism, which lifts against every trivial cofibration of `SSet.Joyal`).
Catalogue: ht-def-simplicial-sets-with-two-distinguished-vertices-with-the-joy. -/
theorem fibration_of_isIso_twoPointed {X Y : TwoPointed.{u}} (f : X ⟶ Y) [IsIso f] :
    Fibration f := by
  have : IsIso f.right := ⟨(inv f).right, congrArg Under.Hom.right (IsIso.hom_inv_id f),
    congrArg Under.Hom.right (IsIso.inv_hom_id f)⟩
  rw [fibration_iff]
  exact MorphismProperty.rlp_of_isIso _ (C := Joyal.{u}) f.right

/-- The vertex `0 ∈ ∂Δ¹` is sent to `x` by the classifying map of `(x, y)`.
Catalogue: ht-con-pair-object-c-x-y-of-an-category-at-two-objects. -/
theorem boundaryOneLift_vertex_zero {C : SSet.{u}} (x y : C _⦋0⦌) :
    yonedaEquiv (boundary.ι 1 ≫ boundaryOneLift x y) = x := by
  change C.map (SimplexCategory.isTerminalZero.from ⦋0⦌).op (![x, y] _) = x
  rw [show (SimplexCategory.isTerminalZero.from ⦋0⦌).op = 𝟙 (op ⦋0⦌) from
    Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _), C.map_id]
  rfl

/-- The vertex `1 ∈ ∂Δ¹` is sent to `y` by the classifying map of `(x, y)`.
Catalogue: ht-con-pair-object-c-x-y-of-an-category-at-two-objects. -/
theorem boundaryOneLift_vertex_one {C : SSet.{u}} (x y : C _⦋0⦌) :
    yonedaEquiv (boundary.ι 0 ≫ boundaryOneLift x y) = y := by
  change C.map (SimplexCategory.isTerminalZero.from ⦋0⦌).op (![x, y] _) = y
  rw [show (SimplexCategory.isTerminalZero.from ⦋0⦌).op = 𝟙 (op ⦋0⦌) from
    Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _), C.map_id]
  rfl

/-- No `l : Δ[n] ⟶ Λ[n, i]` is a section of the horn inclusion. -/
lemma hornι_not_section (n : ℕ) (i : Fin (n + 1)) (l : Δ[n] ⟶ (Λ[n, i] : SSet.{u})) :
    l ≫ Λ[n, i].ι ≠ 𝟙 _ := by
  intro h
  have hy : (l ≫ Λ[n, i].ι).app _
      ((stdSimplex.objEquiv.{u} (m := op ⦋n⦌)).symm (𝟙 ⦋n⦌)) ∈ Λ[n, i].obj (op ⦋n⦌) :=
    (l.app _ _).2
  rw [h] at hy
  exact objEquiv_symm_notMem_horn_of_isIso i (𝟙 ⦋n⦌) hy

/-- Degenerate case: the identity `C ⟶ C` is a left fibrant object over `C`.
Catalogue: ht-def-left-fibrant-object-over-c-and-fibrewise-equivalence. -/
theorem leftFibrantOver_id (C : SSet.{u}) : leftFibrantOver C (Over.mk (𝟙 C)) :=
  fun _ _ _ ↦ show HasLiftingProperty _ (𝟙 C) from inferInstance

/-- Non-instance: the vertex `{0} = Λ[1, 0] ⟶ Δ[1]` is not left fibrant (it is right fibrant).
Catalogue: ht-def-left-fibrant-object-over-c-and-fibrewise-equivalence. -/
theorem not_leftFibrantOver_hornι : ¬ leftFibrantOver Δ[1] (Over.mk (horn.{u} 1 0).ι) := by
  intro h
  have sq : CommSq (𝟙 _) (horn.{u} 1 0).ι (horn.{u} 1 0).ι (𝟙 _) := ⟨by simp⟩
  obtain ⟨⟨l⟩⟩ := (h 0 0 (by decide)).sq_hasLift sq
  exact hornι_not_section 1 0 l.l l.fac_right

/-- Degenerate case: the identity of an object over `C` is a fibrewise equivalence.
Catalogue: ht-def-left-fibrant-object-over-c-and-fibrewise-equivalence. -/
theorem isFibrewiseEquivalence_id {C : SSet.{u}} (F : Over C) :
    IsFibrewiseEquivalence (𝟙 F) := by
  intro c K _
  simp only [Over.id_left, pullback.map_id]
  exact ⟨fun g ↦ ⟨g, by simpa using Relation.EqvGen.refl g⟩,
    fun h h' hh ↦ by simpa using hh⟩

/-- The empty simplicial set. -/
abbrev emptySSet : SSet.{u} := (Functor.const _).obj PEmpty

/-- The empty simplicial set is a Kan complex (it receives no horn). -/
instance kanComplex_emptySSet : KanComplex emptySSet.{u} := by
  rw [KanComplex.iff]
  intro n i f _
  by_cases h : i = 0
  · exact PEmpty.elim (yonedaEquiv (f 1 (by rw [h]; exact Fin.zero_lt_one.ne')))
  · exact PEmpty.elim (yonedaEquiv (f 0 (Ne.symm h)))

/-- The empty object `∅ ⟶ Δ⁰` of `sSet_{/Δ⁰}`. -/
def emptyOver : Over (Δ[0] : SSet.{u}) :=
  Over.mk (stdSimplex.isTerminalObj₀.from emptySSet.{u})

/-- The map from the empty object to the terminal object `𝟙 : Δ⁰ ⟶ Δ⁰` over `Δ⁰`. -/
def emptyOverTo : emptyOver.{u} ⟶ Over.mk (𝟙 (Δ[0] : SSet.{u})) :=
  Over.homMk (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- Non-instance: over `Δ⁰`, the map `∅ ⟶ Δ⁰` is not a fibrewise equivalence: its fibre
`∅ ⟶ Δ⁰` is not a weak equivalence (tested against the Kan complex `∅`).
Catalogue: ht-def-left-fibrant-object-over-c-and-fibrewise-equivalence. -/
theorem not_isFibrewiseEquivalence_emptyOverTo : ¬ IsFibrewiseEquivalence emptyOverTo.{u} := by
  intro h
  obtain ⟨h1, -⟩ := h (stdSimplex.obj₀Equiv.symm 0) emptySSet.{u}
  obtain ⟨k, -⟩ := h1 (pullback.fst _ _)
  let v : (Δ[0] : SSet.{u}) ⟶ fiber (𝟙 (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0) :=
    pullback.lift (𝟙 _) (𝟙 _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact ((v ≫ k).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).elim

/-- An identity is a coCartesian fibration. -/
lemma isCocartesianFibration_id (C : SSet.{u}) : IsCocartesianFibration (𝟙 C) :=
  ⟨fun _ _ _ _ ↦ inferInstance, fun _ g h ↦ ⟨g, h, rfl, fun _ _ τ _ sq ↦
    ⟨⟨{ l := τ, fac_left := by simpa using sq.w.symm, fac_right := by simp }⟩⟩⟩⟩

/-- The identity `T`-functor of a `T`-`∞`-category is a coCartesian and a left
`T`-fibration.
Catalogue: ht-def-cocartesian-t-fibration-and-left-t-fibration. -/
theorem id_isCocartesianTFibration_and_isLeftTFibration {T C : SSet.{u}} (pC : C ⟶ T.op)
    (_hC : IsCocartesianFibration pC) :
    IsCocartesianTFibration pC pC (𝟙 C) ∧ IsLeftTFibration pC pC (𝟙 C) :=
  ⟨⟨⟨Category.id_comp _, fun _ he ↦ he⟩, isCocartesianFibration_id C⟩,
    ⟨Category.id_comp _, fun _ he ↦ he⟩, fun _ _ _ ↦ inferInstance⟩

/-- Non-instance: over `𝟙 : Tᵒᵖ ⟶ Tᵒᵖ`, the only `T`-functor (so the only `T`-fibration) is
the identity: a `T`-functor lies over `Tᵒᵖ`.
Catalogue: ht-def-cocartesian-t-fibration-and-left-t-fibration. -/
theorem eq_id_of_isLeftTFibration {T : SSet.{u}} (F : T.op ⟶ T.op)
    (h : IsLeftTFibration (𝟙 T.op) (𝟙 T.op) F) : F = 𝟙 _ := by
  simpa using h.1.1

/-- `Λ[1, 0] ⟶ Δ[1]` is the inclusion of the vertex `0`. -/
lemma horn_one_zero_ι_eq_const :
    (horn.{u} 1 0).ι = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  ext m ⟨x, hx⟩
  induction m using Opposite.rec with | op m => ?_
  induction m using SimplexCategory.rec with | _ d => ?_
  rw [mem_horn_iff_notMem_range] at hx
  obtain ⟨j, hj, hjx⟩ := hx
  obtain rfl : j = 1 := by fin_cases j <;> simp_all
  ext k
  have : x k ≠ 1 := fun h => hjx ⟨k, h⟩
  have : x k = 0 := by omega
  exact congrArg Fin.val (this.trans rfl)

/-- For an identity every edge is coCartesian. -/
lemma isCocartesianEdge_id {X : SSet.{u}} (e : X _⦋1⦌) : IsCocartesianEdge (𝟙 X) e := by
  intro n σ τ _ sq
  exact ⟨⟨{ l := τ, fac_left := by simpa using sq.w.symm, fac_right := by simp }⟩⟩

/-- An edge in the image of the constant map `Δ⁰ ⟶ X` at `y` has both ends `y`. -/
lemma δ_eq_of_const_app {X : SSet.{u}} {y : X _⦋0⦌} {z : (Δ[0] : SSet.{u}) _⦋1⦌}
    {g : X _⦋1⦌} (h : (SSet.const y).app _ z = g) (i : Fin 2) : X.δ i g = y := by
  subst h
  change X.map (SimplexCategory.δ i).op (X.map _ y) = y
  rw [← Functor.map_comp_apply, ← op_comp,
    show SimplexCategory.δ i ≫ _ = 𝟙 ⦋0⦌ from SimplexCategory.isTerminalZero.hom_ext _ _,
    op_id, Functor.map_id_apply]

/-- The source vertex `Δ⁰ ⟶ X` of an edge `g` with distinct ends is not a coCartesian
fibration (`g` has no lift to `Δ⁰`). -/
lemma not_isCocartesianFibration_const {X : SSet.{u}} (g : X _⦋1⦌) (hg : X.δ 0 g ≠ X.δ 1 g) :
    ¬ IsCocartesianFibration (SSet.const (X := Δ[0]) (X.δ 1 g)) := by
  rintro ⟨-, h⟩
  obtain ⟨f, -, hf, -⟩ := h (stdSimplex.obj₀Equiv.symm 0) g (by
    change _ = X.map _ _
    rw [show (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) from
      Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _),
      Functor.map_id_apply])
  exact hg ((δ_eq_of_const_app hf 0).trans (δ_eq_of_const_app hf 1).symm)

/-- The source vertex `Δ⁰ ⟶ X` of an edge `g` with distinct ends is not a left fibration
(the `Λ[1, 0]` horn at that vertex over `g` has no filler). -/
lemma not_isLeftFibration_const {X : SSet.{u}} (g : X _⦋1⦌) (hg : X.δ 0 g ≠ X.δ 1 g) :
    ¬ IsLeftFibration (SSet.const (X := Δ[0]) (X.δ 1 g)) := by
  intro h
  have sq : CommSq (stdSimplex.isTerminalObj₀.from _) (horn.{u} 1 0).ι
      (SSet.const (X := Δ[0]) (X.δ 1 g)) (yonedaEquiv.symm g) := ⟨by
    rw [horn_one_zero_ι_eq_const, SSet.const_comp, SSet.comp_const]
    congr 1
    rw [show stdSimplex.obj₀Equiv.symm 0 = stdSimplex.objEquiv.symm (SimplexCategory.δ 1) from
      stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (by decide)))]
    rfl⟩
  obtain ⟨⟨l⟩⟩ := (h 0 0 (by decide)).sq_hasLift sq
  have hf : (SSet.const (X.δ 1 g)).app _ (l.l.app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) = g := by
    refine (congrArg (fun φ : Δ[1] ⟶ X ↦ φ.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
      l.fac_right).trans ?_
    dsimp only
    rw [SSet.yonedaEquiv_symm_app, Equiv.apply_symm_apply, op_id, Functor.map_id_apply]
  exact hg ((δ_eq_of_const_app hf 0).trans (δ_eq_of_const_app hf 1).symm)

/-- The non-degenerate edge of `Δ[1]ᵒᵖ` (the edge `0 → 1` of `Δ[1]`, reversed). -/
def opEdge : (Δ[1] : SSet.{u}).op _⦋1⦌ := opObjEquiv.symm (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))

/-- The source vertex of the non-degenerate edge of `Δ[1]ᵒᵖ`, as a map `Δ⁰ ⟶ Δ[1]ᵒᵖ`. -/
def opEdgeSource : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}).op :=
  SSet.const ((Δ[1] : SSet.{u}).op.δ 1 opEdge)

/-- The non-degenerate edge of `Δ[1]ᵒᵖ` has distinct ends. -/
lemma opEdge_δ_ne : (Δ[1] : SSet.{u}).op.δ 0 opEdge ≠ (Δ[1] : SSet.{u}).op.δ 1 opEdge := by
  intro h
  simp only [op_δ, opEdge, Equiv.apply_symm_apply] at h
  have h2 := congrArg (fun v : Δ[1] _⦋0⦌ ↦ v 0) (opObjEquiv.symm.injective h)
  simp only [stdSimplex.δ_objEquiv_symm_apply, Category.comp_id] at h2
  exact absurd h2 (by decide)

/-- Non-instance: with `T = Δ[1]`, `pD = 𝟙 : Tᵒᵖ ⟶ Tᵒᵖ` and `F = pC : Δ⁰ ⟶ Tᵒᵖ` the source
vertex of the non-degenerate edge of `Tᵒᵖ`, `F` is a `T`-functor but neither a left nor a
coCartesian `T`-fibration (that edge has no lift to `Δ⁰`).
Catalogue: ht-def-cocartesian-t-fibration-and-left-t-fibration. -/
theorem isTFunctor_and_not_isLeftTFibration_and_not_isCocartesianTFibration :
    IsTFunctor opEdgeSource.{u} (𝟙 _) opEdgeSource ∧
      ¬ IsLeftTFibration opEdgeSource.{u} (𝟙 _) opEdgeSource ∧
      ¬ IsCocartesianTFibration opEdgeSource.{u} (𝟙 _) opEdgeSource :=
  ⟨⟨Category.comp_id _, fun _ _ ↦ isCocartesianEdge_id _⟩,
    fun h ↦ not_isLeftFibration_const _ opEdge_δ_ne h.2,
    fun h ↦ not_isCocartesianFibration_const _ opEdge_δ_ne h.2⟩

/-- Characterisation: a cogroupoid object makes the square of `[2] = {0, 1} ∪ {1, 2}` a pushout.
Catalogue: ht-def-cogroupoid-object. -/
theorem IsCogroupoidObject.isPushoutSquare_two {C : SSet.{u}}
    {X : nerve (AsSmall.{u} SimplexCategory) ⟶ C} (hX : IsCogroupoidObject X)
    (τ₁ : Edge.CompStruct (nerve.edgeMk (AsSmall.up.map (SimplexCategory.δ 1 : ⦋0⦌ ⟶ ⦋1⦌)))
      (nerve.edgeMk (AsSmall.up.map (SimplexCategory.δ 0 : ⦋1⦌ ⟶ ⦋2⦌)))
      (nerve.edgeMk (AsSmall.up.map
        (SimplexCategory.δ 0 ≫ SimplexCategory.δ 2 : ⦋0⦌ ⟶ ⦋2⦌))))
    (τ₂ : Edge.CompStruct (nerve.edgeMk (AsSmall.up.map (SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌)))
      (nerve.edgeMk (AsSmall.up.map (SimplexCategory.δ 2 : ⦋1⦌ ⟶ ⦋2⦌)))
      (nerve.edgeMk (AsSmall.up.map
        (SimplexCategory.δ 0 ≫ SimplexCategory.δ 2 : ⦋0⦌ ⟶ ⦋2⦌)))) :
    IsPushoutSquare (τ₁.map X) (τ₂.map X) :=
  hX _ _ _ _ _ inferInstance inferInstance
    (by ext k; simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]; revert k; decide)
    (by ext k; simp only [Set.mem_inter_iff, Set.mem_range]; revert k; decide) τ₁ τ₂

/-- Characterisation: the degenerate partition `[1] = [1] ∪ {1}` gives a pushout square.
Catalogue: ht-def-cogroupoid-object. -/
theorem IsCogroupoidObject.isPushoutSquare_one {C : SSet.{u}}
    {X : nerve (AsSmall.{u} SimplexCategory) ⟶ C} (hX : IsCogroupoidObject X)
    (τ₁ : Edge.CompStruct (nerve.edgeMk (AsSmall.up.map (𝟙 ⦋0⦌)))
      (nerve.edgeMk (AsSmall.up.map (SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌)))
      (nerve.edgeMk (AsSmall.up.map (SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌))))
    (τ₂ : Edge.CompStruct (nerve.edgeMk (AsSmall.up.map (SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌)))
      (nerve.edgeMk (AsSmall.up.map (𝟙 ⦋1⦌)))
      (nerve.edgeMk (AsSmall.up.map (SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌)))) :
    IsPushoutSquare (τ₁.map X) (τ₂.map X) :=
  hX _ _ _ _ _ inferInstance inferInstance
    (by ext k; simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]; revert k; decide)
    (by ext k; simp only [Set.mem_inter_iff, Set.mem_range]; revert k; decide) τ₁ τ₂

/-- `Y` is subterminal: any two maps into `Y` agree. -/
def Subterminal (Y : SSet.{u}) : Prop := ∀ ⦃Z : SSet.{u}⦄ (a b : Z ⟶ Y), a = b

/-- `Δ⁰` is subterminal. -/
theorem subterminal_stdSimplexZero : Subterminal (Δ[0] : SSet.{u}) :=
  fun _ a b ↦ stdSimplex.isTerminalObj₀.hom_ext a b

/-- An internal hom into a subterminal object is subterminal. -/
theorem Subterminal.ihom {A Y : SSet.{u}} (hY : Subterminal Y) :
    Subterminal ((ihom A).obj Y) :=
  fun _ _ _ ↦ MonoidalClosed.uncurry_injective (hY _ _)

/-- A product of subterminal objects is subterminal. -/
theorem Subterminal.tensor {A B : SSet.{u}} (hA : Subterminal A) (hB : Subterminal B) :
    Subterminal (A ⊗ B) :=
  fun _ _ _ ↦ CartesianMonoidalCategory.hom_ext _ _ (hA _ _) (hB _ _)

/-- A pullback of subterminal objects is subterminal. -/
theorem Subterminal.pullback {A B C : SSet.{u}} {f : A ⟶ C} {g : B ⟶ C} (hA : Subterminal A)
    (hB : Subterminal B) : Subterminal (pullback f g) :=
  fun _ _ _ ↦ pullback.hom_ext (hA _ _) (hB _ _)

/-- The constant vertex of `Fun(A, Y)` at a point of `Y`. -/
def ptIhom {A Y : SSet.{u}} (p : Δ[0] ⟶ Y) : Δ[0] ⟶ (ihom A).obj Y :=
  MonoidalClosed.curry (stdSimplex.isTerminalObj₀.from _ ≫ p)

/-- The map from a pointed subterminal object to the point is a trivial fibration. -/
theorem Subterminal.trivialFibrations {Y : SSet.{u}} (hY : Subterminal Y) (p : Δ[0] ⟶ Y) :
    SSet.trivialFibrations (CartesianMonoidalCategory.toUnit Y) := by
  intro A B i _
  exact ⟨fun {_ _} _ ↦ ⟨⟨⟨stdSimplex.isTerminalObj₀.from B ≫ p, hY _ _,
    CartesianMonoidalCategory.toUnit_unique _ _⟩⟩⟩⟩

/-- A vertex of a pointed subterminal object is initial. -/
theorem Subterminal.isHomInitial {Y : SSet.{u}} (hY : Subterminal Y) (p : Δ[0] ⟶ Y)
    (v : Y _⦋0⦌) : IsHomInitial Y v := by
  intro w
  have hs : Subterminal (homSpace Y v w) := by
    unfold homSpace
    exact hY.ihom.pullback subterminal_stdSimplexZero
  have pt : Δ[0] ⟶ homSpace Y v w := by
    unfold homSpace
    exact pullback.lift (ptIhom p) (𝟙 _) (hY.tensor hY _ _)
  exact hs.trivialFibrations pt

/-- Two simplices of a subterminal object agree. -/
theorem Subterminal.simplex_eq {X : SSet.{u}} (hX : Subterminal X) {n : ℕ} (a b : X _⦋n⦌) :
    a = b :=
  yonedaEquiv.symm.injective (hX _ _)

/-- In a pointed subterminal simplicial set every square is a pushout square. -/
theorem isPushoutSquare_of_subterminal {Y : SSet.{u}} (hY : Subterminal Y) (p : Δ[0] ⟶ Y)
    {x'' x y'' y : Y _⦋0⦌} {f'' : Edge x'' y''} {g : Edge y'' y} {g'' : Edge x'' x}
    {f : Edge x y} {h : Edge x'' y} (τ₁ : Edge.CompStruct f'' g h)
    (τ₂ : Edge.CompStruct g'' f h) : IsPushoutSquare τ₁ τ₂ := by
  have hs : Subterminal (coconeSpace (hornSpan g'' f'')) :=
    hY.ihom.ihom.pullback hY
  have pt : Δ[0] ⟶ coconeSpace (hornSpan g'' f'') := pullback.lift (ptIhom (ptIhom p)) p
    (hY.ihom.ihom.tensor hY.ihom.ihom _ _)
  exact ⟨yonedaEquiv pt, hY.simplex_eq _ _, hY.simplex_eq _ _,
    hY.simplex_eq _ _, hY.simplex_eq _ _, hs.isHomInitial pt _⟩

/-- Inhabitant: every cosimplicial object of the terminal ∞-category `Δ⁰` is a cogroupoid
object (every square of `Δ⁰` is a pushout square).
Catalogue: ht-def-cogroupoid-object. -/
theorem isCogroupoidObject_stdSimplexZero
    (X : nerve (AsSmall.{u} SimplexCategory) ⟶ (Δ[0] : SSet.{u})) : IsCogroupoidObject X :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦
    isPushoutSquare_of_subterminal subterminal_stdSimplexZero (𝟙 _) _ _

/-- Characterisation: every structure map `Ŷ_n ⟶ Ŷ_m` of a simplicial resolution is a weak
equivalence (two-out-of-three against the coaugmentation).
Catalogue: ht-def-cosimplicial-resolution. -/
theorem SimplicialResolution.weakEquivalence_map {M : Type u} [Category.{v} M] [ModelCategory M]
    {Y : M} (R : SimplicialResolution Y) {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) :
    WeakEquivalence (R.obj.map θ) := by
  have h : R.ι.app n ≫ R.obj.map θ = R.ι.app m := by
    rw [← R.ι.naturality θ]
    exact Category.id_comp _
  have := R.weakEquivalence_ι n
  have := R.weakEquivalence_ι m
  exact weakEquivalence_of_precomp_of_fac h

/-- Characterisation: `Ŷ₀` of a simplicial resolution is fibrant (the matching object
`M₀Ŷ = {∂Δ[0], Ŷ}` is terminal, so the matching map in degree `0` is `Ŷ₀ ⟶ *`).
Catalogue: ht-def-cosimplicial-resolution. -/
theorem SimplicialResolution.fibration_terminal_from_zero {M : Type u} [Category.{v} M]
    [ModelCategory M] {Y : M} (R : SimplicialResolution Y) :
    Fibration (terminal.from (R.obj.obj (op ⦋0⦌))) := by
  have hE {j : SimplexCategoryᵒᵖ} (x : (∂Δ[0] : SSet.{0}).obj j) : False := by
    simpa [boundary_zero] using x.2
  let t : IsTerminal (SimplicialObject.matchingObject 0 R.obj) :=
    IsTerminal.ofUniqueHom
      (fun _ ↦ ((∂Δ[0] : SSet.{0}).isLimitWeightedLimCone R.obj).lift
        (fun _ x ↦ (hE x).elim) (fun _ _ x _ ↦ (hE x).elim))
      (fun _ _ ↦ Functor.weightedLimObjObj.hom_ext fun x ↦ (hE x).elim)
  have := R.fibration_matchingMap 0
  have e : terminal.from (R.obj.obj (op ⦋0⦌)) =
      SimplicialObject.matchingMap 0 R.obj ≫ (t.uniqueUpToIso terminalIsTerminal).hom :=
    terminal.hom_ext _ _
  rw [e]
  infer_instance

/-- Agreement: a cosimplicial resolution of a cofibrant `X` that is an isomorphism in degree `0`
is a cosimplicial frame on `X`.
Catalogue: ht-def-cosimplicial-resolution. -/
theorem CosimplicialResolution.isCosimplicialFrame {M : Type u} [Category.{v} M] [ModelCategory M]
    [HasColimitsOfSize.{0, 0} M] {X : M} (R : CosimplicialResolution X)
    (h0 : IsIso (R.π.app ⦋0⦌)) : IsCosimplicialFrame R.π :=
  ⟨R.weakEquivalence_π, h0, fun _ n ↦ (R.cofibration_latchingMap n).mem⟩

/-- Degenerate case: Segal `0`-categories are the Kan complexes.
Catalogue: ht-con-segal-n-category. -/
theorem isSegalNCategory_zero_iff (X : SSet.{0}) : IsSegalNCategory 0 X ↔ KanComplex X :=
  Iff.rfl

/-- Degenerate case: the Kan complex `(⊤_ sSet)^{Δ⁰}` is a Segal `0`-category.
Catalogue: ht-con-segal-n-category. -/
theorem isSegalNCategory_zero_ihom : IsSegalNCategory 0 ((ihom Δ[0]).obj (⊤_ SSet.{0})) :=
  (inferInstance : KanComplex ((ihom Δ[0]).obj (⊤_ SSet.{0})))

/-- Non-instance: the constant bisimplicial set on `Δ¹` is not a Segal precategory, hence not an
object of level `1` (`X_0 = Δ¹` is not discrete).
Catalogue: ht-con-segal-n-category. -/
theorem not_segalPrecategories_const :
    ¬ ComplementaryLemmas.segalPrecategories (segalNModel 0)
      ((SimplicialObject.const SSet.{0}).obj Δ[1]) := by
  rintro ⟨S, ⟨e⟩⟩
  let σ : Δ[1] _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 _)
  have h (i : Fin 2) : e.hom.app _ (Δ[1].δ i σ) = e.hom.app _ σ :=
    NatTrans.naturality_apply e.hom (SimplexCategory.δ i).op σ
  have key (z : Δ[1] _⦋0⦌) : e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) z) = z := by
    change (e.hom ≫ e.inv).app (op ⦋0⦌) z = z
    rw [e.hom_inv_id]
    rfl
  have h01 : Δ[1].δ 0 σ = Δ[1].δ 1 σ := by
    rw [← key (Δ[1].δ 0 σ), ← key (Δ[1].δ 1 σ), (h 0).trans (h 1).symm]
  have h2 := congrArg (fun v : Δ[1] _⦋0⦌ ↦ v 0) h01
  simp only [σ, stdSimplex.δ_objEquiv_symm_apply, Category.comp_id] at h2
  exact absurd h2 (by decide)

/-- Inhabitant: Simpson's level of Segal `1`-categories (Riehl–Verity, p. 549): the Segal
precategories of spaces, the discrete objects the constant simplicial objects on discrete simplicial
sets. -/
noncomputable def segalCategoryModelData : SegalModelData := segalNModel 1

/-- Non-degeneracy: the discrete object of the level on a set `S` is the constant bisimplicial
set on the discrete simplicial set `S`. -/
theorem segalCategoryModelData_disc (S : Type) :
    (ComplementaryLemmas.segalPrecategories (segalNModel 0)).ι.obj (segalCategoryModelData.disc.obj S) =
      (SimplicialObject.const _).obj ((SimplicialObject.const Type).obj S) := rfl

/-- The discrete object on `∅ ⟶ *` at level `1`, the map from the initial to the
terminal bisimplicial set. -/
def discEmptyToUnit : (segalNModel 1).disc.obj PEmpty ⟶ (segalNModel 1).disc.obj PUnit :=
  (segalNModel 1).disc.map (TypeCat.ofHom fun e ↦ e.elim)

/-- Non-instance: at level `1` the map from the initial to the terminal bisimplicial set is not a
trivial fibration (`mono.rlp`): lifting it against itself would give a simplex of `∅`.
Catalogue: ht-con-segal-n-category. -/
theorem not_trivFib_discEmptyToUnit : ¬ (segalNModel 1).trivFib discEmptyToUnit := by
  intro h
  let ι := (ComplementaryLemmas.segalPrecategories (segalNModel 0)).ι
  let d : ι.obj ((segalNModel 1).disc.obj PEmpty) ⟶ ι.obj ((segalNModel 1).disc.obj PUnit) :=
    ι.map discEmptyToUnit
  have hm : Mono d := by
    have (m k : SimplexCategoryᵒᵖ) : Mono (NatTrans.app (C := SimplexCategoryᵒᵖ) (D := Type)
        (d.app m) k) := (mono_iff_injective _).2 fun e ↦ PEmpty.elim e
    have (m : SimplexCategoryᵒᵖ) : Mono (d.app m) :=
      NatTrans.mono_of_mono_app (C := SimplexCategoryᵒᵖ) (D := Type) _
    exact NatTrans.mono_of_mono_app _
  have sq : CommSq (𝟙 _) discEmptyToUnit discEmptyToUnit (𝟙 _) := ⟨rfl⟩
  obtain ⟨⟨l⟩⟩ := (h discEmptyToUnit (ι.mono_of_mono_map hm)).sq_hasLift sq
  exact PEmpty.elim (NatTrans.app (C := SimplexCategoryᵒᵖ) (D := Type) ((ι.map l.l).app (op ⦋0⦌))
    (op ⦋0⦌) PUnit.unit)

section SegalBool

/-- A map from `Δ[m]` into a constant simplicial set takes the value `yonedaEquiv σ` on
every simplex. -/
theorem app_const_eq {S : Type} {m : ℕ} (σ : Δ[m] ⟶ (Functor.const SimplexCategoryᵒᵖ).obj S)
    {k : SimplexCategoryᵒᵖ} (y : Δ[m].obj k) : σ.app k y = yonedaEquiv σ := by
  conv_lhs => rw [← yonedaEquiv.symm_apply_apply σ]
  rfl

/-- Two maps from `Δ[m]` into a constant simplicial set agreeing at one simplex agree. -/
theorem hom_ext_const {S : Type} {m : ℕ} {σ τ : Δ[m] ⟶ (Functor.const SimplexCategoryᵒᵖ).obj S}
    {k : SimplexCategoryᵒᵖ} (y : Δ[m].obj k) (h : σ.app k y = τ.app k y) : σ = τ :=
  yonedaEquiv.injective (by rw [← app_const_eq σ y, ← app_const_eq τ y, h])

/-- A constant (discrete) simplicial set is a Kan complex. -/
instance kanComplex_const (S : Type) : KanComplex ((Functor.const SimplexCategoryᵒᵖ).obj S) := by
  rw [KanComplex.iff]
  intro n i f hf
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (n + 2), j₀ ≠ i := ⟨i.succAbove 0, Fin.succAbove_ne _ _⟩
  let s : S := yonedaEquiv (f j₀ hj₀)
  refine ⟨yonedaEquiv.symm s, fun j hj ↦ ?_⟩
  apply yonedaEquiv.injective
  rw [yonedaEquiv_comp, app_const_eq, Equiv.apply_symm_apply]
  cases n with
  | zero =>
    have : j = j₀ := by omega
    subst this; rfl
  | succ n =>
    rcases lt_trichotomy j₀ j with h | h | h
    · have := congrArg yonedaEquiv (hf j₀ j hj₀ hj h)
      rw [yonedaEquiv_comp, yonedaEquiv_comp, app_const_eq, app_const_eq] at this
      exact this
    · subst h; rfl
    · have := congrArg yonedaEquiv (hf j j₀ hj hj₀ h)
      rw [yonedaEquiv_comp, yonedaEquiv_comp, app_const_eq, app_const_eq] at this
      exact this.symm

/-- A map from a horn into a constant simplicial set is constant. -/
theorem exists_horn_const {S : Type} {n : ℕ} {i : Fin (n + 2)}
    (φ : (Λ[n + 1, i] : SSet.{0}) ⟶ (Functor.const SimplexCategoryᵒᵖ).obj S) :
    ∃ s : S, ∀ k (y : (Λ[n + 1, i] : SSet.{0}).obj k), φ.app k y = s := by
  obtain ⟨ψ, hψ⟩ := KanComplex.hornFilling φ
  subst hψ
  exact ⟨yonedaEquiv ψ, fun k y ↦ app_const_eq ψ _⟩

/-- The constant bisimplicial set on the discrete simplicial set `S`. -/
abbrev cc (S : Type) : SimplicialObject SSet.{0} :=
  (SimplicialObject.const _).obj ((SimplicialObject.const Type).obj S)

variable {S : Type}

/-- The projections of a weighted limit of `cc S`, as a map into a constant simplicial
set (they are compatible since `cc S` is constant). -/
noncomputable def piMap (W : SSet.{0}) [HasWeightedLimit W (cc S)] :
    W ⟶ (Functor.const SimplexCategoryᵒᵖ).obj
      (W.weightedLimObjObj (cc S) ⟶ (SimplicialObject.const Type).obj S) where
  app _ := TypeCat.ofHom fun x ↦ W.weightedLimObjObjπ (cc S) x
  naturality _ _ g := by
    ext x
    exact ((W.weightedLimObjObj_w (cc S) x g).symm.trans (Category.comp_id _))

/-- Maps from `Δ[m]` into a weighted limit of `cc S` agreeing at one simplex agree. -/
theorem hom_ext_weightedLim {W : SSet.{0}} [HasWeightedLimit W (cc S)] {m : ℕ}
    {σ τ : Δ[m] ⟶ W.weightedLimObjObj (cc S)} {k : SimplexCategoryᵒᵖ} (y : Δ[m].obj k)
    (h : σ.app k y = τ.app k y) : σ = τ :=
  Functor.weightedLimObjObj.hom_ext fun x ↦ hom_ext_const y (by
    change (W.weightedLimObjObjπ (cc S) x).app k (σ.app k y) = _
    rw [h]
    rfl)

/-- A map out of a weighted limit of `cc S` into a simplicial set whose simplices are
determined by one vertex is a Kan fibration. -/
theorem rlp_J_weightedLim {W B : SSet.{0}} [HasWeightedLimit W (cc S)]
    (f : W.weightedLimObjObj (cc S) ⟶ B)
    (hB : ∀ {m : ℕ} (σ τ : Δ[m] ⟶ B) (k : SimplexCategoryᵒᵖ) (y : Δ[m].obj k),
      σ.app k y = τ.app k y → σ = τ) :
    SSet.modelCategoryQuillen.J.rlp f := by
  intro _ _ i hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨k⟩⟩ := hi
  refine ⟨fun {t b} sq ↦ ?_⟩
  have hc : ∀ {j : SimplexCategoryᵒᵖ} (x : W.obj j), ∃ s : S, ∀ k' y,
      (t ≫ W.weightedLimObjObjπ (cc S) x).app k' y = s := fun x ↦ exists_horn_const (S := S) _
  let y₀ := horn.face k (k.succAbove 0) (Fin.succAbove_ne _ _)
  let σ : Δ[n + 1] ⟶ W.weightedLimObjObj (cc S) :=
    (W.isLimitWeightedLimCone (cc S)).lift (fun _ x ↦ SSet.const (hc x).choose) (by
      intro _ _ x g
      refine (Category.comp_id _).trans ?_
      congr 1
      rw [← (hc x).choose_spec _ y₀, ← (hc (W.map g x)).choose_spec _ y₀]
      exact congrArg (fun p ↦ (t ≫ p).app _ y₀)
        ((Category.comp_id _).symm.trans (W.weightedLimObjObj_w (cc S) x g)))
  have hσ : ∀ {j : SimplexCategoryᵒᵖ} (x : W.obj j),
      σ ≫ W.weightedLimObjObjπ (cc S) x = SSet.const (hc x).choose :=
    fun x ↦ Functor.isLimitWeightedLimCone_fac _ _ _ _ x
  have hl : Λ[n + 1, k].ι ≫ σ = t := Functor.weightedLimObjObj.hom_ext fun x ↦ by
    rw [Category.assoc, hσ]
    ext _ y
    exact ((hc x).choose_spec _ y).symm
  refine ⟨⟨{ l := σ, fac_left := hl, fac_right := ?_ }⟩⟩
  refine hB _ _ _ (Λ[n + 1, k].ι.app _ y₀) ?_
  change f.app _ ((Λ[n + 1, k].ι ≫ σ).app _ y₀) = (Λ[n + 1, k].ι ≫ b).app _ y₀
  rw [hl, ← sq.w]
  rfl

/-- For a horn `Λ[n + 1, i]`, the map `{Δ[n + 1], cc S} ⟶ {Λ[n + 1, i], cc S}` of
weighted limits is an isomorphism (both weights are connected). -/
theorem isIso_weightedLimFlipObjMap_horn {n : ℕ} {i : Fin (n + 2)} :
    IsIso (Functor.weightedLimFlipObjMap Λ[n + 1, i].ι (cc S)) := by
  obtain ⟨s, hs⟩ := exists_horn_const (piMap (S := S) (Λ[n + 1, i] : SSet.{0}))
  let g : (Λ[n + 1, i] : SSet.{0}).weightedLimObjObj (cc S) ⟶
      (Δ[n + 1] : SSet.{0}).weightedLimObjObj (cc S) :=
    ((Δ[n + 1] : SSet.{0}).isLimitWeightedLimCone (cc S)).lift (fun _ _ ↦ s)
      (fun _ _ _ _ ↦ Category.comp_id _)
  have hg : ∀ {j : SimplexCategoryᵒᵖ} (x : (Δ[n + 1] : SSet.{0}).obj j),
      g ≫ (Δ[n + 1] : SSet.{0}).weightedLimObjObjπ (cc S) x = s :=
    fun x ↦ Functor.isLimitWeightedLimCone_fac _ _ _ _ x
  have hΔ : ∀ {j j' : SimplexCategoryᵒᵖ} (x : (Δ[n + 1] : SSet.{0}).obj j)
      (x' : (Δ[n + 1] : SSet.{0}).obj j'),
      (Δ[n + 1] : SSet.{0}).weightedLimObjObjπ (cc S) x =
        (Δ[n + 1] : SSet.{0}).weightedLimObjObjπ (cc S) x' := fun x x' ↦
    (app_const_eq (piMap (S := S) Δ[n + 1]) x).trans
      (app_const_eq (piMap (S := S) Δ[n + 1]) x').symm
  let y₀ := horn.face i (i.succAbove 0) (Fin.succAbove_ne _ _)
  refine ⟨⟨g, Functor.weightedLimObjObj.hom_ext fun x ↦ ?_,
    Functor.weightedLimObjObj.hom_ext fun y ↦ ?_⟩⟩
  · rw [Category.assoc, hg, Category.id_comp, ← hs _ y₀]
    exact (Functor.weightedLimObjObjMap_π _ _ y₀).trans (hΔ _ _)
  · rw [Category.assoc, Functor.weightedLimObjObjMap_π, hg, Category.id_comp]
    exact (hs _ y).symm

/-- Inhabitant: the constant bisimplicial set on the discrete simplicial set `Bool` (the discrete
Segal category on two objects) is a Segal `1`-category: its matching maps are Kan fibrations
and its Segal maps isomorphisms.
Catalogue: ht-con-segal-n-category. -/
theorem isSegalNCategory_one_bool : IsSegalNCategory 1 ((segalNModel 1).disc.obj Bool) := by
  refine ⟨⟨⟨Bool, ⟨Iso.refl _⟩⟩, ?_, ?_⟩, fun _ ↦ kanComplex_const Bool⟩
  · rintro _ _ _ ⟨m⟩
    exact ⟨(inferInstance : HasWeightedLimit _ (cc Bool)),
      (inferInstance : HasWeightedLimit _ (cc Bool)), rlp_J_weightedLim (S := Bool) _
      fun _ _ _ y h ↦ hom_ext_weightedLim y h⟩
  · rintro _ _ _ ⟨i, -, -⟩
    have := isIso_weightedLimFlipObjMap_horn (S := Bool) (i := i)
    exact ⟨(inferInstance : HasWeightedLimit _ (cc Bool)),
      (inferInstance : HasWeightedLimit _ (cc Bool)),
      MorphismProperty.rlp_of_isIso _ (Functor.weightedLimFlipObjMap Λ[_, i].ι (cc Bool))⟩

end SegalBool

/-- Inhabitant: the Segal category with one object whose arrows are the integers, composed by
addition, is a Segal `1`-category.
Catalogue: ht-con-segal-n-category. -/
theorem isSegalNCategory_one_integers :
    IsSegalNCategory 1 (ComplementaryLemmas.SegalPrecategory.levelwiseDiscrete.obj
      (nerve (SingleObj (Multiplicative ℤ)))) :=
  (ComplementaryLemmas.SegalPrecategory.isSegalNCategory_levelwiseDiscrete_iff _).2 fun _ _ h0 hn ↦
    SSet.DiscreteBisimplicial.bijective_innerHorn_comp_nerve _ h0 hn

/-- Characterisation: it is fibrant among the Segal precategories.
Catalogue: ht-con-segal-n-category. -/
theorem fib_one_integers {Y : (segalNModel 1).obj} (hY : IsTerminal Y)
    (f : ComplementaryLemmas.SegalPrecategory.levelwiseDiscrete.obj
      (nerve (SingleObj (Multiplicative ℤ))) ⟶ Y) :
    (segalNModel 1).fib f :=
  ComplementaryLemmas.SegalPrecategory.fib_of_isTerminal _ hY f

/-- Characterisation: the functor from the category with two isomorphic objects to the category with
one morphism is a trivial fibration of Segal precategories, though it is not injective on objects.
Catalogue: ht-con-segal-n-category. -/
theorem trivFib_one_codiscrete :
    (segalNModel 1).trivFib (X := ComplementaryLemmas.SegalPrecategory.levelwiseDiscrete.obj
        (nerve (Codiscrete Bool)))
      (ComplementaryLemmas.SegalPrecategory.levelwiseDiscrete.map
        (nerveMap (Functor.star (Codiscrete Bool)))) := by
  have : (Functor.star (Codiscrete Bool)).Full := ⟨fun _ ↦ ⟨⟨⟩, rfl⟩⟩
  have : (Functor.star (Codiscrete Bool)).Faithful := ⟨fun _ ↦ rfl⟩
  exact ComplementaryLemmas.SegalPrecategory.trivFib_levelwiseDiscrete _ fun _ ↦ ⟨⟨true⟩, rfl⟩

/-- Non-instance: two composable edges without a composite, that is the horn `Λ[2, 1]`, are not a
Segal `1`-category.
Catalogue: ht-con-segal-n-category. -/
theorem not_isSegalNCategory_one_horn :
    ¬ IsSegalNCategory 1 (ComplementaryLemmas.SegalPrecategory.levelwiseDiscrete.obj Λ[2, 1]) := by
  intro h
  obtain ⟨l, hl⟩ := ((ComplementaryLemmas.SegalPrecategory.isSegalNCategory_levelwiseDiscrete_iff _).1 h
    0 1 (by decide) (by decide)).2 (𝟙 _)
  have hv (v : (Δ[2] : SSet.{0}) _⦋0⦌) : (l ≫ Λ[2, 1].ι).app _ v = v := by
    have hv : v ∈ Λ[2, 1].obj _ := by rw [horn_obj_zero]; trivial
    exact congrArg (fun f : (Λ[2, 1] : SSet.{0}) ⟶ Λ[2, 1] ↦ (f ≫ Λ[2, 1].ι).app (op ⦋0⦌) ⟨v, hv⟩)
      hl
  refine hornι_not_section 2 1 l (SSet.yonedaEquiv.injective ?_)
  ext k
  exact congrArg (fun v : (Δ[2] : SSet.{0}) _⦋0⦌ ↦ (v 0 : ℕ))
    ((NatTrans.naturality_apply (l ≫ Λ[2, 1].ι) (SimplexCategory.const ⦋0⦌ ⦋2⦌ k).op
      (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))).symm.trans (hv _))

section TwoCategories

open ComplementaryLemmas.SegalPrecategory

/-- Inhabitant: the natural numbers are the 1-morphisms of a Segal 2-category with one object, with
addition as composition. It has a 2-morphism from `a` to `b` exactly when `a ≤ b`, so that its
2-morphisms need not be invertible.
Catalogue: ht-con-segal-n-category. -/
theorem isSegalNCategory_two_nat :
    IsSegalNCategory 2 (twoPrecategory (𝟙 (cocycles ℕ))) ∧
      (∀ a : ℕ, ∃ x : ActionCat ((𝟙 (cocycles ℕ) : cocycles ℕ ⟶ cocycles ℕ).app (op ⦋1⦌)).hom,
        x.val.1 (𝟙 ⦋1⦌) = a) ∧
      ∀ x y : ActionCat ((𝟙 (cocycles ℕ) : cocycles ℕ ⟶ cocycles ℕ).app (op ⦋1⦌)).hom,
        Nonempty (x ⟶ y) ↔ x.val.1 (𝟙 ⦋1⦌) ≤ y.val.1 (𝟙 ⦋1⦌) :=
  ⟨isSegalNCategory_nat, exists_value_eq, fun x y ↦ (nonempty_hom_iff x y).trans
    ⟨fun ⟨_, h⟩ ↦ Nat.le.intro h, fun h ↦ Nat.le.dest h⟩⟩

/-- Inhabitant: the integers are the 2-morphisms of a Segal 2-category with one object, between any
two of its 1-morphisms.
Catalogue: ht-con-segal-n-category. -/
theorem isSegalNCategory_two_integers :
    IsSegalNCategory 2 (twoPrecategory (coboundaryMap ℤ)) ∧
      ∀ x y : ActionCat ((coboundaryMap ℤ).app (op ⦋1⦌)).hom,
        Function.Bijective fun f : x ⟶ y ↦ (ActionCat.elt f).1 (𝟙 ⦋1⦌) :=
  ⟨isSegalNCategory_group ℤ, bijective_elt⟩

end TwoCategories

/-- Characterisation (Rezk's formula): `Ŵ_{m,k} = Hom(Δ[m] × 𝕀[k], W_{•,k})`.
Catalogue: ht-def-rezk-completion. -/
theorem rezkCompletion_obj_obj (W : SimplicialObject SSet.{0}) (m k : ℕ) :
    ((rezkCompletion W).obj (op ⦋m⦌)).obj (op ⦋k⦌) =
      (Δ[m] ⊗ rezkCodiscreteSimplex.obj ⦋k⦌ ⟶ W.flip.obj (op ⦋k⦌)) := rfl

/-- Degenerate case: the completion of the empty simplicial space is empty.
Catalogue: ht-def-rezk-completion. -/
theorem isEmpty_rezkCompletion (W : SimplicialObject SSet.{0})
    (hW : ∀ m k, IsEmpty ((W.obj m).obj k)) (m k : ℕ) :
    IsEmpty (((rezkCompletion W).obj (op ⦋m⦌)).obj (op ⦋k⦌)) :=
  ⟨fun f ↦ (hW (op ⦋0⦌) (op ⦋k⦌)).false
    (f.app (op ⦋0⦌) (stdSimplex.const m 0 _, ComposableArrows.mk₀ ⟨0⟩))⟩

end SSet.CovariantSanity
