import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations
import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations.Witnesses.VectorSpaces
import Canon.AlgebraicTopology.Quasicategory.ExactFunctor
import Canon.AlgebraicTopology.HomotopyColimit.Cofinality.Sanity
import Canon.Lemmas.Quasicategory.ChainColimit
import Canon.Lemmas.SSet.HomSpaceNerve
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
import Mathlib.Data.Countable.Small
import Canon.CategoryTheory.InfinityTwo.Basic
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
import Mathlib.CategoryTheory.Functor.FunctorHom
import Canon.InfinityCat.CardinalFiltered.Sanity
import Canon.InfinityCat.PresentableCategory
import Canon.Lemmas.InfinityCat.CardinalFilteredCocone
import Mathlib.CategoryTheory.Presentable.IsCardinalFiltered
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Ordinal.Univ
import Canon.Lemmas.InfinityCat.ParallelArrows
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.SingleObj
import Canon.Lemmas.SSet.CommaNerve
import Canon.Lemmas.Quasicategory.NerveLimit
import Canon.Lemmas.SSet.NerveColimitExists
import Canon.Lemmas.SSet.HomSpaceNerveSmall
import Canon.Lemmas.SSet.MapsToColimitNerve
import Canon.Lemmas.SSet.ContractibleCompact
import Canon.Lemmas.SSet.CommaNerveCat
import Canon.Lemmas.SSet.FilteredTypeColimit
import Canon.Lemmas.SSet.HomSpaceNerveCatSmall
import Canon.Lemmas.SSet.NerveSmall
import Canon.Lemmas.SSet.ColimitCoconeNerveCat
import Canon.Lemmas.InfinityCat.NerveTypeColimit
import Mathlib.Order.CompactlyGenerated.Basic
import Canon.Lemmas.InfinityCat.RightAdjointLimits
import Canon.Lemmas.SatakeTheory.IndCompletion.CardinalNerve

section

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

namespace SSet

namespace FoundationsSanity

/-- The empty simplicial set. -/
abbrev emptySSet : SSet.{u} := ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})

instance (n : SimplexCategoryᵒᵖ) : IsEmpty (emptySSet.{u}.obj n) := ⟨fun x => by simpa using x.2⟩

/-- The vertex `i` of `Δ[1]`. -/
abbrev v (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

/-- A simplicial set with no vertices is a Kan complex: a horn has a vertex. -/
theorem kanComplex_of_isEmpty {K : SSet.{u}} (h : IsEmpty (K _⦋0⦌)) : KanComplex K :=
  KanComplex.iff.2 fun n i f _ => isEmptyElim
    ((f (i.succAbove 0) (Fin.succAbove_ne i 0)).app _ (stdSimplex.const n 0 (Opposite.op ⦋0⦌)))

/-- A contractible simplicial set has a vertex: otherwise it is a Kan complex receiving a map from
itself but none from `Δ[0]`. -/
theorem nonempty_of_isContractible {X : SSet.{u}} (h : IsContractible X) :
    Nonempty (X _⦋0⦌) := by
  by_contra hX
  rw [not_nonempty_iff] at hX
  have := kanComplex_of_isEmpty hX
  obtain ⟨k, -⟩ := (h X).1 (𝟙 X)
  exact hX.elim (k.app _ (stdSimplex.obj₀Equiv.symm 0))

/-- `Δ[0]` has one simplex in each degree. -/
instance (n : SimplexCategoryᵒᵖ) : Subsingleton ((Δ[0] : SSet.{u}).obj n) :=
  ⟨fun _ _ => stdSimplex.objEquiv.injective (by ext : 3; exact Subsingleton.elim (α := Fin 1) _ _)⟩

/-- `Δ[0]` is a quasi-category. -/
instance : (Δ[0] : SSet.{u}).Quasicategory where
  hornFilling' _ _ _ _ _ :=
    ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩

/-- A pullback of terminal simplicial sets is terminal. -/
noncomputable def isTerminalPullback {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    (hX : IsTerminal X) (hY : IsTerminal Y) (hZ : IsTerminal Z) : IsTerminal (pullback f g) :=
  IsTerminal.ofUniqueHom (fun T => pullback.lift (hX.from T) (hY.from T) (hZ.hom_ext _ _))
    (fun _ _ => pullback.hom_ext (hX.hom_ext _ _) (hY.hom_ext _ _))

/-- A product of terminal simplicial sets is terminal. -/
noncomputable def isTerminalTensor {X Y : SSet.{u}} (hX : IsTerminal X) (hY : IsTerminal Y) :
    IsTerminal (X ⊗ Y) :=
  IsTerminal.ofUniqueHom (fun T => lift (hX.from T) (hY.from T))
    (fun _ _ => CartesianMonoidalCategory.hom_ext _ _ (hX.hom_ext _ _) (hY.hom_ext _ _))

/-- An exponential of a terminal simplicial set is terminal. -/
noncomputable def isTerminalIhom (A : SSet.{u}) {X : SSet.{u}} (hX : IsTerminal X) :
    IsTerminal ((ihom A).obj X) :=
  IsTerminal.ofUniqueHom (fun _ => curry (hX.from _))
    (fun _ _ => uncurry_injective (hX.hom_ext _ _))

/-- The terminal objects `Δ[0]^A` (`= sHom A Δ[0]`) and `Δ[0]^A × Δ[0]^B`. -/
noncomputable def isTerminalIhomZero (A : SSet.{u}) : IsTerminal ((ihom A).obj Δ[0]) :=
  isTerminalIhom A stdSimplex.isTerminalObj₀

/-- A map between terminal simplicial sets is an isomorphism. -/
theorem isIso_of_isTerminal {X Y : SSet.{u}} (hX : IsTerminal X) (hY : IsTerminal Y)
    (f : X ⟶ Y) : IsIso f :=
  ⟨⟨hX.from _, hX.hom_ext _ _, hY.hom_ext _ _⟩⟩

/-- The homotopy between equal maps. -/
noncomputable def homotopyOfEq {X Y : SSet.{u}} {a b : X ⟶ Y} (e : a = b) : Homotopy a b :=
  RelativeMorphism.Homotopy.ofEq (congrArg RelativeMorphism.botEquiv.symm e)

/-- Precomposing a homotopy with a map. -/
noncomputable def homotopyPrecomp {W X K : SSet.{u}} (s : W ⟶ X) {a b : X ⟶ K}
    (H : Homotopy a b) : Homotopy (s ≫ a) (s ≫ b) :=
  RelativeMorphism.Homotopy.precomp H (RelativeMorphism.botEquiv.symm s)
    (Subcomplex.isInitialBot.hom_ext _ _)

/-- Postcomposing a homotopy with a map. -/
noncomputable def homotopyPostcomp {X Y K : SSet.{u}} {a b : X ⟶ Y} (H : Homotopy a b)
    (g : Y ⟶ K) : Homotopy (a ≫ g) (b ≫ g) :=
  RelativeMorphism.Homotopy.postcomp H (RelativeMorphism.botEquiv.symm g)
    (Subcomplex.isInitialBot.hom_ext _ _)

/-- Transport of a homotopy along equalities of its ends. -/
def homotopyCongr {X Y : SSet.{u}} {a a' b b' : X ⟶ Y} (ha : a = a') (hb : b = b')
    (H : Homotopy a b) : Homotopy a' b' :=
  ha ▸ hb ▸ H

/-- Precomposition preserves the equivalence relation generated by homotopy. -/
theorem eqvGen_precomp {W X K : SSet.{u}} (s : W ⟶ X) {a b : X ⟶ K}
    (h : Relation.EqvGen (fun a b : X ⟶ K ↦ Nonempty (Homotopy a b)) a b) :
    Relation.EqvGen (fun a b : W ⟶ K ↦ Nonempty (Homotopy a b)) (s ≫ a) (s ≫ b) := by
  induction h with
  | rel a b hab => exact .rel _ _ (hab.map (homotopyPrecomp s))
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- A map with a retraction `r` (`f ≫ r = 𝟙`) and a homotopy `r ≫ f ≃ 𝟙` (a deformation
retraction) is a weak equivalence. -/
theorem isWeakEquivalence_of_retraction {P C : SSet.{u}} (f : P ⟶ C) (r : C ⟶ P)
    (hr : f ≫ r = 𝟙 P) (H : Homotopy (r ≫ f) (𝟙 C)) : IsWeakEquivalence f := by
  intro K _
  refine ⟨fun g => ⟨r ≫ g, ?_⟩, fun h h' hh => ?_⟩
  · rw [← Category.assoc, hr, Category.id_comp]
    exact .refl _
  · have e : ∀ k : C ⟶ K, Relation.EqvGen (fun a b : C ⟶ K ↦ Nonempty (Homotopy a b))
        (r ≫ f ≫ k) k := fun k => .rel _ _ ⟨homotopyCongr (Category.assoc _ _ _)
          (Category.id_comp _) (homotopyPostcomp H k)⟩
    exact .trans _ _ _ (.symm _ _ (e h)) (.trans _ _ _ (eqvGen_precomp r hh) (e h'))

/-- A terminal simplicial set is contractible. -/
theorem isContractible_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) : IsContractible X :=
  isWeakEquivalence_of_retraction _ (hX.from _) (hX.hom_ext _ _)
    (homotopyOfEq (stdSimplex.isTerminalObj₀.hom_ext _ _))

/-- `min : Δ¹ × Δ¹ ⟶ Δ¹`, the nerve of `min : [1] × [1] ⟶ [1]`. -/
noncomputable def minMap : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] where
  app _ := ↾fun z => stdSimplex.objMk
    ((stdSimplex.objEquiv z.1).toOrderHom ⊓ (stdSimplex.objEquiv z.2).toOrderHom)

/-- `min(s, 0) = 0`. -/
theorem ι₀_minMap : ι₀ ≫ minMap.{u} = const (v 0) := by
  ext n x
  obtain ⟨n⟩ := n
  induction n using SimplexCategory.rec with | _ n => ?_
  ext i
  exact inf_of_le_right (Fin.zero_le _)

/-- `min(s, 1) = s`. -/
theorem ι₁_minMap : ι₁ ≫ minMap.{u} = 𝟙 _ := by
  ext n x
  obtain ⟨n⟩ := n
  induction n using SimplexCategory.rec with | _ n => ?_
  ext i
  exact inf_of_le_left (Fin.le_last _)

/-- A vertex of `homSpace X a b` gives an edge `a → b` of `X`: evaluate along `Δ¹`. -/
theorem exists_edge_of_homSpace {X : SSet.{u}} {a b : X _⦋0⦌} (h : (homSpace X a b) _⦋0⦌) :
    ∃ e : X _⦋1⦌, X.δ 1 e = a ∧ X.δ 0 e = b := by
  unfold homSpace at h
  let x := yonedaEquiv.symm h
  have hm : const (yonedaEquiv (x ≫ pullback.fst _ _)) = x ≫ pullback.fst _ _ := by
    rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hE (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
      const v ≫ lift (𝟙 Δ[1]) (const (yonedaEquiv (x ≫ pullback.fst _ _))) =
        x ≫ pullback.fst _ _ ≫ lift (const v) (𝟙 _) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst, Category.comp_id, comp_const]
    · simp only [Category.assoc, lift_snd, Category.comp_id, comp_const]
      exact hm
  have hw := x ≫= pullback.condition
  have h0 := hw =≫ fst _ _
  have h1 := hw =≫ snd _ _
  simp only [Category.assoc, lift_fst, lift_snd, comp_const] at h0 h1
  refine ⟨yonedaEquiv (lift (𝟙 Δ[1]) (const (yonedaEquiv (x ≫ pullback.fst _ _))) ≫
    (ihom.ev Δ[1]).app X), ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, reassoc_of% (hE _), h0,
      yonedaEquiv_const]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, reassoc_of% (hE _), h1,
      yonedaEquiv_const]

/-- `Δ[1]` has no edge from `1` to `0`. -/
theorem not_edge_one_zero (e : (Δ[1] : SSet.{u}) _⦋1⦌)
    (h1 : (Δ[1] : SSet.{u}).δ 1 e = v 1) (h0 : (Δ[1] : SSet.{u}).δ 0 e = v 0) : False := by
  have a : e 0 = 1 := congrArg stdSimplex.obj₀Equiv h1
  have b : e 1 = 0 := congrArg stdSimplex.obj₀Equiv h0
  have h := stdSimplex.monotone_apply e (show (0 : Fin 2) ≤ 1 by decide)
  simp only [a, b] at h
  exact absurd h (by decide)

/-- Non-instance: the empty ∞-category is not cocomplete (the empty diagram has no colimit, as
a cocone has an apex). -/
theorem not_isCocomplete_empty : ¬ IsCocomplete.{w} emptySSet.{u} := fun h => by
  obtain ⟨c, -⟩ := h emptySSet (fun _ => inferInstance) (𝟙 _)
  exact isEmptyElim (coconeApex c)

/-- A cocomplete ∞-category has all finite colimits (finite diagrams are small). -/
theorem IsCocomplete.hasFiniteColimits {X : SSet.{u}} (h : IsCocomplete.{w} X) :
    HasFiniteColimits X :=
  fun K _ p => h K (fun _ => inferInstance) p

/-- Every cocone quasi-category under a diagram in `Δ[0]` is terminal. -/
noncomputable def isTerminalCoconeSpace {K : SSet.{u}} (p : K ⟶ Δ[0]) :
    IsTerminal (coconeSpace p) :=
  isTerminalPullback _ _ (isTerminalIhom K (isTerminalIhomZero Δ[1])) stdSimplex.isTerminalObj₀
    (isTerminalTensor (isTerminalIhom K (isTerminalIhomZero Δ[0]))
      (isTerminalIhom K (isTerminalIhomZero Δ[0])))

/-- Mapping spaces of a terminal simplicial set are terminal. -/
noncomputable def isTerminalHomSpace {Q : SSet.{u}} (hQ : IsTerminal Q) (a b : Q _⦋0⦌) :
    IsTerminal (homSpace Q a b) :=
  isTerminalPullback _ _ (isTerminalIhom Δ[1] hQ) stdSimplex.isTerminalObj₀
    (isTerminalTensor hQ hQ)

/-- Every cocone under a diagram in `Δ[0]` is a colimit cocone. -/
theorem isColimitCocone_stdSimplex_zero {K : SSet.{u}} {p : K ⟶ Δ[0]}
    (c : (coconeSpace p) _⦋0⦌) : IsColimitCocone c := fun w => by
  have := isIso_of_isTerminal (isTerminalHomSpace (isTerminalCoconeSpace p) c w)
    CartesianMonoidalCategory.isTerminalTensorUnit (toUnit _)
  exact MorphismProperty.rlp_of_isIso _ _

/-- The cocone under a diagram in `Δ[0]`. -/
noncomputable def coconeStdSimplexZero {K : SSet.{u}} (p : K ⟶ Δ[0]) : (coconeSpace p) _⦋0⦌ :=
  yonedaEquiv ((isTerminalCoconeSpace p).from Δ[0])

/-- Instance: the point `Δ[0]` is cocomplete. -/
theorem isCocomplete_stdSimplex_zero : IsCocomplete.{w} (Δ[0] : SSet.{u}) :=
  fun _ _ p => ⟨coconeStdSimplexZero p, isColimitCocone_stdSimplex_zero _⟩

/-- Non-instance: the empty ∞-category is not presentable. -/
theorem not_isPresentable_empty : ¬ IsPresentable.{w} emptySSet.{u} :=
  fun h => not_isCocomplete_empty h.2.1

/-- A functor preserving small colimits is right exact. -/
theorem PreservesSmallColimits.isRightExact {X Y : SSet.{u}} {F : X ⟶ Y}
    (h : PreservesSmallColimits.{w} F) : IsRightExact F :=
  fun K _ p c hc => h K (fun _ => inferInstance) p c hc

/-- The morphisms of `PrL` are right exact. -/
theorem PrL.isRightExact_of_mem {X Y : ObjectProperty.FullSubcategory
    fun X : SSet.{u} => IsPresentable.{w} X} {f : X ⟶ Y} (hf : PrL.morphisms.{w} f) :
    IsRightExact f.hom :=
  PreservesSmallColimits.isRightExact hf

/-- Non-instance: the inclusion of the empty simplicial set into the point is not a weak
equivalence (the empty Kan complex receives a map from `∅` but none from `Δ[0]`). -/
theorem not_isWeakEquivalence_empty :
    ¬ IsWeakEquivalence (Subcomplex.ι _ : emptySSet.{u} ⟶ Δ[0]) := fun h => by
  have := kanComplex_of_isEmpty (K := emptySSet.{u}) inferInstance
  obtain ⟨k, -⟩ := (h emptySSet).1 (𝟙 _)
  exact isEmptyElim (k.app _ (stdSimplex.obj₀Equiv.symm 0))

/-- Non-instance: for `κ > 0` the empty ∞-category is not `κ`-filtered (the empty diagram, with
no nondegenerate simplices, has no cocone). -/
theorem not_isCardinalFiltered_empty (κ : Cardinal.{w}) (hκ : 0 < κ) :
    ¬ IsCardinalFiltered.{w} κ emptySSet.{u} := by
  rintro ⟨-, h⟩
  obtain ⟨c⟩ := h emptySSet (𝟙 emptySSet) (by
    have : IsEmpty ((n : ℕ) × ↑(emptySSet.{u}.nonDegenerate n)) :=
      ⟨fun ⟨_, x⟩ => isEmptyElim x.1⟩
    simpa [Cardinal.mk_eq_zero] using hκ)
  exact isEmptyElim (coconeApex c)

/-- Instance: the point `Δ[0]` is `κ`-filtered for every `κ` (every diagram in `Δ[0]` has its
cocone). -/
theorem isCardinalFiltered_stdSimplex_zero (κ : Cardinal.{w}) :
    IsCardinalFiltered.{w} κ (Δ[0] : SSet.{u}) :=
  ⟨inferInstance, fun _ p _ => ⟨coconeStdSimplexZero p⟩⟩

/-- The deformation `(a, (s, k), t) ↦ (a, (min(s, t), k))` of `Δ⁰ × (Δ¹ × K)`. -/
noncomputable def fibreDeformationMap (K : SSet.{u}) :
    ((Δ[0] : SSet.{u}) ⊗ (Δ[1] ⊗ K)) ⊗ Δ[1] ⟶ Δ[0] ⊗ (Δ[1] ⊗ K) :=
  lift (fst _ Δ[1] ≫ fst Δ[0] (Δ[1] ⊗ K))
    (lift (lift (fst _ Δ[1] ≫ snd Δ[0] (Δ[1] ⊗ K) ≫ fst Δ[1] K) (snd _ Δ[1]) ≫ minMap)
      (fst _ Δ[1] ≫ snd Δ[0] (Δ[1] ⊗ K) ≫ snd Δ[1] K))

/-- At `t = 0` the deformation retracts onto `Δ⁰ × ({0} × K)`. -/
theorem ι₀_fibreDeformationMap (K : SSet.{u}) :
    ι₀ ≫ fibreDeformationMap K =
      (Δ[0] ◁ snd Δ[1] K) ≫ (Δ[0] ◁ lift (const (v 0)) (𝟙 K)) := by
  have e : ι₀ ≫ lift (fst _ Δ[1] ≫ snd Δ[0] (Δ[1] ⊗ K) ≫ fst Δ[1] K) (snd _ Δ[1]) =
      (snd Δ[0] (Δ[1] ⊗ K) ≫ fst Δ[1] K) ≫ (ι₀ : (Δ[1] : SSet.{u}) ⟶ _) :=
    CartesianMonoidalCategory.hom_ext _ _ rfl rfl
  refine CartesianMonoidalCategory.hom_ext _ _ rfl
    (CartesianMonoidalCategory.hom_ext _ _ ?_ rfl)
  simp only [fibreDeformationMap, Category.assoc, lift_snd, lift_fst, reassoc_of% e, ι₀_minMap,
    comp_const]
  rfl

/-- At `t = 1` the deformation is the identity. -/
theorem ι₁_fibreDeformationMap (K : SSet.{u}) :
    ι₁ ≫ fibreDeformationMap K = 𝟙 _ := by
  have e : ι₁ ≫ lift (fst _ Δ[1] ≫ snd Δ[0] (Δ[1] ⊗ K) ≫ fst Δ[1] K) (snd _ Δ[1]) =
      (snd Δ[0] (Δ[1] ⊗ K) ≫ fst Δ[1] K) ≫ (ι₁ : (Δ[1] : SSet.{u}) ⟶ _) :=
    CartesianMonoidalCategory.hom_ext _ _ rfl rfl
  refine CartesianMonoidalCategory.hom_ext _ _ rfl
    (CartesianMonoidalCategory.hom_ext _ _ ?_ rfl)
  simp only [fibreDeformationMap, Category.assoc, lift_snd, lift_fst, reassoc_of% e, ι₁_minMap,
    Category.comp_id]
  rfl

/-- The deformation as a homotopy from the retraction onto `Δ⁰ × ({0} × K)` to the identity. -/
noncomputable def fibreDeformation (K : SSet.{u}) :
    Homotopy ((Δ[0] ◁ snd Δ[1] K) ≫ (Δ[0] ◁ lift (const (v 0)) (𝟙 K)))
      (𝟙 ((Δ[0] : SSet.{u}) ⊗ (Δ[1] ⊗ K))) :=
  RelativeMorphism.Homotopy.mk (fibreDeformationMap K) (ι₀_fibreDeformationMap K)
    (ι₁_fibreDeformationMap K) (by
      ext k ⟨⟨x, hx⟩, _⟩ <;> exact False.elim hx)

/-- Over `Δ[0]`, the inclusion of the fibre over `{0} × K` into the comma `x ↓ q` is a weak
equivalence: the comma is `Δ⁰ × (Δ¹ × K)` and the fibre a deformation retract of it. -/
theorem isWeakEquivalence_fibre_stdSimplex_zero {K : SSet.{u}} (x : (Δ[0] : SSet.{u}) _⦋0⦌)
    (q : Δ[1] ⊗ K ⟶ Δ[0]) :
    IsWeakEquivalence (pullback.fst (comma.toProd (const (X := Δ[0]) x) q)
      (Δ[0] ◁ lift (const (v 0)) (𝟙 K))) := by
  set T := comma.toProd (const (X := Δ[0]) x) q
  set j : (Δ[0] : SSet.{u}) ⊗ K ⟶ Δ[0] ⊗ (Δ[1] ⊗ K) := Δ[0] ◁ lift (const (v 0)) (𝟙 K)
  have : IsIso (lift ((Δ[0] : SSet.{u}).evVertex 0) ((Δ[0] : SSet.{u}).evVertex 1)) :=
    isIso_of_isTerminal (isTerminalIhomZero Δ[1])
      (isTerminalTensor (isTerminalIhomZero Δ[0]) (isTerminalIhomZero Δ[0])) _
  have : IsIso T := by dsimp only [T, comma.toProd, comma]; infer_instance
  have hc : inv (pullback.snd T j) ≫ pullback.fst T j = j ≫ inv T := by
    rw [IsIso.eq_comp_inv, Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]
  refine isWeakEquivalence_of_retraction _ (T ≫ (Δ[0] ◁ snd Δ[1] K) ≫ inv (pullback.snd T j))
    ?_ (homotopyCongr ?_ ?_ (homotopyPostcomp (homotopyPrecomp T (fibreDeformation K)) (inv T)))
  · rw [reassoc_of% pullback.condition]
    dsimp only [j]
    rw [← whiskerLeft_comp_assoc, lift_snd, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      IsIso.hom_inv_id]
  · simp only [Category.assoc, hc]
    rfl
  · simp only [Category.comp_id, IsIso.hom_inv_id]

/-- Instance: the vertex of `Δ[0]` is `κ`-compact for every `κ`. -/
theorem isCardinalCompact_stdSimplex_zero (κ : Cardinal.{w}) (x : (Δ[0] : SSet.{u}) _⦋0⦌) :
    IsCardinalCompact.{w} κ x :=
  fun _ _ _ c _ _ => isWeakEquivalence_fibre_stdSimplex_zero x (coconeHomotopy c)

/-- Instance: the point `Δ[0]` is presentable (`κ = ℵ₀`, `S` its one vertex). -/
theorem isPresentable_stdSimplex_zero : IsPresentable.{w} (Δ[0] : SSet.{u}) := by
  refine ⟨inferInstance, isCocomplete_stdSimplex_zero, fun a b => ?_, Cardinal.aleph0,
    Set.univ, Cardinal.isRegular_aleph0, Countable.toSmall _,
    fun s _ => isCardinalCompact_stdSimplex_zero _ s, fun x => ?_⟩
  · let f := (isTerminalHomSpace stdSimplex.isTerminalObj₀ a b).from Δ[0]
    have := isIso_of_isTerminal stdSimplex.isTerminalObj₀
      (isTerminalHomSpace stdSimplex.isTerminalObj₀ a b) f
    exact ⟨Δ[0], fun _ => Countable.toSmall _, f, isWeakEquivalence_of_retraction f (inv f)
      (IsIso.hom_inv_id f) (homotopyOfEq (IsIso.inv_hom_id f))⟩
  · exact ⟨Δ[0], fun _ => Countable.toSmall _, 𝟙 _, coconeStdSimplexZero _, fun _ => trivial,
      isColimitCocone_stdSimplex_zero _, Subsingleton.elim _ _⟩

/-- `Yon_C(c₀, c₁) ≃ Map_C(c₀, c₁)`: the fibre of the Yoneda bifibration over
`(c₀, c₁)` is the mapping space `homSpace C c₀ c₁`. -/
theorem yonedaFibre_eq_homSpace (C : SSet.{u}) (c₀ c₁ : C _⦋0⦌) :
    pullback (yonedaBifibration C) (lift (const (X := Δ[0]) c₀) (const c₁)) = homSpace C c₀ c₁ :=
  rfl

/-- Test in `Δ[1]`: `Map(1, 0)` is empty. -/
theorem isEmpty_yonedaFibre_one_zero :
    IsEmpty ((pullback (yonedaBifibration (Δ[1] : SSet.{u}))
      (lift (const (X := Δ[0]) (v 1)) (const (v 0)))) _⦋0⦌) :=
  ⟨fun x => by
    obtain ⟨e, h1, h0⟩ := exists_edge_of_homSpace (X := Δ[1]) x
    exact not_edge_one_zero e h1 h0⟩

/-- Evaluating the transpose of `g : Δ¹ × Y ⟶ X` at a vertex `t` of `Δ¹`. -/
theorem curry_ev {X Y : SSet.{u}} (g : Δ[1] ⊗ Y ⟶ X) (t : (Δ[1] : SSet.{u}) _⦋0⦌) :
    curry g ≫ lift (const t) (𝟙 _) ≫ (ihom.ev Δ[1]).app X = lift (const t) (𝟙 Y) ≫ g := by
  have hl : curry g ≫ lift (const t) (𝟙 _) = lift (const t) (𝟙 Y) ≫ (Δ[1] ◁ curry g) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [comp_const]
  rw [← Category.assoc, hl, Category.assoc, ← uncurry_eq, uncurry_curry]

/-- Test in `Δ[1]`: `Map(0, 1)` is nonempty. -/
theorem nonempty_yonedaFibre_zero_one :
    Nonempty ((pullback (yonedaBifibration (Δ[1] : SSet.{u}))
      (lift (const (X := Δ[0]) (v 0)) (const (v 1)))) _⦋0⦌) :=
  ⟨yonedaEquiv (pullback.lift (curry (fst Δ[1] Δ[0])) (𝟙 Δ[0]) (by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [yonedaBifibration, Category.assoc, lift_fst, Category.id_comp, curry_ev]
    · simp only [yonedaBifibration, Category.assoc, lift_fst, lift_snd, Category.id_comp,
        curry_ev]))⟩

/-- Non-instance: the vertex `0 : Δ[0] ⟶ Δ[1]` is not final (there is no arrow `1 → 0`); the
vertex `1` is, since colimits over `Δ[1]` are values at `1`. -/
theorem not_isFinal_vertex_zero : ¬ IsFinal (const (X := Δ[0]) (v.{u} 0)) := fun h => by
  obtain ⟨x⟩ := nonempty_of_isContractible (h (v 1))
  exact isEmpty_yonedaFibre_one_zero.elim x

/-- A final functor into an ∞-category with an object has a nonempty source. -/
theorem IsFinal.nonempty {D C : SSet.{u}} {F : D ⟶ C} (h : IsFinal F) (c : C _⦋0⦌) :
    Nonempty (D _⦋0⦌) := by
  obtain ⟨x⟩ := nonempty_of_isContractible (h c)
  exact ⟨(pullback.snd _ _ : _ ⟶ D).app _ x⟩

/-- Instance: the identity of the point is final (`Δ[0] ×_{Δ⁰} (Δ⁰)_{*/}` is the point). -/
theorem isFinal_id_stdSimplex_zero : IsFinal (𝟙 (Δ[0] : SSet.{u})) := fun _ =>
  isContractible_of_isTerminal (isTerminalPullback _ _ (isTerminalIhomZero Δ[1])
    stdSimplex.isTerminalObj₀
    (isTerminalTensor stdSimplex.isTerminalObj₀ stdSimplex.isTerminalObj₀))

end FoundationsSanity

end SSet

namespace CategoryTheory.SimplicialObject.FoundationsSanity

open MonoidalClosed.FunctorCategory

/-- Representability: maps `S × X ⟶ T` correspond to maps `X ⟶ Funct(S, T)`. -/
theorem nonempty_funct_homEquiv (S T X : SimplicialObject SSet.{u}) :
    Nonempty ((S ⊗ X ⟶ T) ≃ (X ⟶ funct S T)) :=
  ⟨(ihom.adjunction S).homEquiv X T⟩

/-- Functors out of the terminal bisimplicial set are the target: `Funct(*, T) ≅ T`. -/
theorem nonempty_funct_unit (T : SimplicialObject SSet.{u}) : Nonempty (funct (𝟙_ _) T ≅ T) :=
  ⟨(MonoidalClosed.unitNatIso.app T).symm⟩

end CategoryTheory.SimplicialObject.FoundationsSanity

namespace SSet.FoundationsSanity

/-- Non-instance, written out: the empty simplicial set `⊥ ⊆ Δ[0]` is not cocomplete. Catches an
`IsCocomplete` that asks colimits only of inhabited diagrams.
Catalogue: rt-def-cocomplete-category. -/
theorem not_isCocomplete_bot :
    ¬ IsCocomplete.{w} ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) :=
  not_isCocomplete_empty

/-- Non-instance, written out: the empty simplicial set `⊥ ⊆ Δ[0]` is not presentable. Catches an
`IsPresentable` without its cocompleteness clause.
Catalogue: rt-def-presentable-∞-category-2. -/
theorem not_isPresentable_bot :
    ¬ IsPresentable.{w} ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) :=
  not_isPresentable_empty

/-- Non-instance, written out: the empty simplicial set `⊥ ⊆ Δ[0]` is not `1`-filtered (the empty
diagram has no cocone). Catches an `IsCardinalFiltered` without its cocone clause.
Catalogue: rt-def-presentable-∞-category-2. -/
theorem not_isCardinalFiltered_one_bot :
    ¬ IsCardinalFiltered.{w} 1 ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) :=
  not_isCardinalFiltered_empty 1 zero_lt_one

/-- Test in `Δ[1]`, written out: the Yoneda fibre over `(1, 0)`, `Map(1, 0)`, is empty. Catches
a Yoneda bifibration with `ev₀` and `ev₁` swapped.
Catalogue: rt-def-yoneda-embedding. -/
theorem isEmpty_yonedaFibre_obj₀Equiv_one_zero :
    IsEmpty ((pullback (yonedaBifibration (Δ[1] : SSet.{u}))
      (lift (const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1))
        (const (stdSimplex.obj₀Equiv.symm 0)))) _⦋0⦌) :=
  isEmpty_yonedaFibre_one_zero

/-- Non-instance, written out: the vertex `0 : Δ[0] ⟶ Δ[1]` is not final. Catches an `IsFinal`
built on over-slices, under which `0` is final (`Map(0, 0)` and `Map(0, 1)` are points).
Catalogue: rt-def-cofinal-functor. -/
theorem not_isFinal_const_obj₀Equiv_zero :
    ¬ IsFinal (const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌)) :=
  not_isFinal_vertex_zero

end SSet.FoundationsSanity

end

namespace AliasAgreement.TwoCat

universe u

/-- `InfinityTwoCat` is the strict full subcategory on Conditions 0–2, with strict maps. It is
not the source's 2-Cat, whose localisation is not formed here. This records two facts. A
simplicial object underlies an object of `InfinityTwoCat` exactly when it satisfies
`IsInfinityTwoCategory`. Morphisms correspond bijectively to their underlying maps. -/
theorem twoCat_agreement (E : CategoryTheory.SimplicialObject SSet.{u}) :
    ((∃ X : CategoryTheory.SimplicialObject.InfinityTwoCat, X.obj = E) ↔
      E.IsInfinityTwoCategory) ∧
    ∀ X Y : CategoryTheory.SimplicialObject.InfinityTwoCat.{u},
      Function.Bijective (fun f : X ⟶ Y => f.hom) :=
  ⟨⟨fun ⟨X, h⟩ => h ▸ X.property, fun h => ⟨⟨E, h⟩, rfl⟩⟩,
    fun _ _ => ⟨fun _ _ h => CategoryTheory.ObjectProperty.hom_ext _ h,
      fun g => ⟨CategoryTheory.ObjectProperty.homMk g, rfl⟩⟩⟩

end AliasAgreement.TwoCat

namespace AliasAgreement.FunctorCategory

universe u

open Simplicial

/-- `sHom D C` plays the role of the source's `Funct(D, C)`, but only for a quasi-category `C`,
which is not proved here. Its `n`-simplices are the maps `D × Δ[n] ⟶ C` and its vertices are
the functors `D ⟶ C`. `Funct(∗, C)` has the objects of `C` as its vertices. -/
theorem sHom_agreement (D C : SSet.{u}) (n : ℕ) :
    Nonempty ((CategoryTheory.SimplicialCategory.sHom D C) _⦋n⦌ ≃
      (CategoryTheory.MonoidalCategory.tensorObj D Δ[n] ⟶ C)) ∧
    Nonempty ((D ⟶ C) ≃ (CategoryTheory.SimplicialCategory.sHom D C) _⦋0⦌) ∧
    Nonempty ((CategoryTheory.SimplicialCategory.sHom (Δ[0] : SSet.{u}) C) _⦋0⦌ ≃ C _⦋0⦌) :=
  ⟨⟨SSet.yonedaEquiv.symm.trans ((CategoryTheory.Functor.functorHomEquiv D C Δ[n]).trans
      (CategoryTheory.Functor.homObjEquiv D C Δ[n]))⟩,
    ⟨CategoryTheory.SimplicialCategory.homEquiv' D C⟩,
    ⟨(CategoryTheory.SimplicialCategory.homEquiv' _ C).symm.trans SSet.yonedaEquiv⟩⟩

end AliasAgreement.FunctorCategory

namespace SSet.FoundationsSanity

universe w u

open CategoryTheory Simplicial

/-- Forward half, on discrete diagrams: in a cocomplete ∞-category every small discrete diagram,
a map from the constant simplicial set on a `w`-small type `I`, has a colimit cocone: `X` has
all `w`-small coproducts (direct sums). The converse, for stable `X`, is not proved here.
Catalogue: rt-def-cocomplete-category. -/
theorem exists_isColimitCocone_const_of_isCocomplete :
    ∀ (X : SSet.{u}), IsCocomplete.{w} X → ∀ (I : Type u) [Small.{w} I]
      (p : ((Functor.const _).obj I : SSet.{u}) ⟶ X),
        ∃ c : (coconeSpace p) _⦋0⦌, IsColimitCocone c :=
  fun _ h I _ p => h _ (fun _ => (inferInstance : Small.{w} I)) p

end SSet.FoundationsSanity

namespace SSet.FoundationsSanity

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial

/-- For the inclusion of a vertex `v` the fibre products of the definition are the mapping spaces
into `v`: the inclusion is final exactly when `Map(c, v)` is contractible for every vertex `c`. -/
theorem isFinal_const_iff {Q : SSet.{u}} (v : Q _⦋0⦌) :
    IsFinal (const (X := Δ[0]) v) ↔ ∀ c : Q _⦋0⦌, IsContractible (homSpace Q c v) :=
  Iff.rfl

/-- In the nerve of a preorder the mapping space `Map(a, b)` is contractible exactly when
`a ≤ b`: it is a point when `a ≤ b` and is empty otherwise. -/
theorem isContractible_homSpace_nerve_iff {P : Type u} [Preorder P] (a b : P) :
    IsContractible (homSpace (nerve P) (nerveEquiv.symm a) (nerveEquiv.symm b)) ↔ a ≤ b := by
  constructor
  · intro h
    obtain ⟨x⟩ := nonempty_of_isContractible h
    exact le_of_hom_homSpace_nerve (yonedaEquiv.symm x)
  · intro h
    exact isContractible_of_isTerminal (isTerminalHomSpaceNerveOfLE h)

/-- The source's example in the nerve of a preorder, which is an ∞-category: the inclusion of
an object `a` is final exactly when `a` is a greatest element, that is, a terminal object. -/
theorem isFinal_const_nerve_iff {P : Type u} [Preorder P] (a : P) :
    IsFinal (const (X := Δ[0]) (Y := nerve P) (nerveEquiv.symm a)) ↔ ∀ b : P, b ≤ a := by
  refine (isFinal_const_iff _).trans ⟨fun h b => ?_, fun h c => ?_⟩
  · exact (isContractible_homSpace_nerve_iff b a).1 (h _)
  · obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective c
    exact (isContractible_homSpace_nerve_iff b a).2 (h b)

/-- The nerve of a preorder is a quasi-category, so these examples are functors of
∞-categories. -/
theorem quasicategory_nerve_preorder' (P : Type u) [Preorder P] : (nerve P).Quasicategory :=
  inferInstance

/-- The inclusion of the greatest element of a preorder is final. -/
theorem isFinal_const_nerve_top (P : Type u) [Preorder P] [OrderTop P] :
    IsFinal (const (X := Δ[0]) (Y := nerve P) (nerveEquiv.symm ⊤)) :=
  (isFinal_const_nerve_iff ⊤).2 fun _ => le_top

/-- In the nerve of `0 < 1 < 2` the inclusion of `2` is final, and the inclusions of `0` and of
`1` are not. -/
theorem isFinal_const_nerve_fin_three :
    IsFinal (const (X := Δ[0]) (Y := nerve (Fin 3)) (nerveEquiv.symm 2)) ∧
      ¬ IsFinal (const (X := Δ[0]) (Y := nerve (Fin 3)) (nerveEquiv.symm 0)) ∧
      ¬ IsFinal (const (X := Δ[0]) (Y := nerve (Fin 3)) (nerveEquiv.symm 1)) :=
  ⟨(isFinal_const_nerve_iff 2).2 fun b => Fin.le_last b,
    fun h => absurd ((isFinal_const_nerve_iff 0).1 h 2) (by decide),
    fun h => absurd ((isFinal_const_nerve_iff 1).1 h 2) (by decide)⟩

/-- No object of the nerve of `ℕ` has a final inclusion. -/
theorem not_isFinal_const_nerve_nat (n : ℕ) :
    ¬ IsFinal (const (X := Δ[0]) (Y := nerve ℕ) (nerveEquiv.symm n)) :=
  fun h => absurd ((isFinal_const_nerve_iff n).1 h (n + 1)) (Nat.not_succ_le_self n)

end SSet.FoundationsSanity

namespace SSet.FoundationsSanity

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial

/-! ### Functors that preserve small colimits

In the finite chain `Δ[n]` a colimit of a diagram is the supremum of its vertices, and the
colimit of the empty diagram is the least vertex `0`. A map of chains is monotone, so it
preserves the suprema of non-empty diagrams; it preserves small colimits exactly when it also
preserves the least vertex. -/

/-- Characterisation: a map of finite chains preserves small colimits exactly when it preserves
the least vertex, the colimit of the empty diagram. -/
theorem preservesSmallColimits_stdSimplex_iff {n m : ℕ} (F : (Δ[n] : SSet.{u}) ⟶ Δ[m]) :
    PreservesSmallColimits.{w} F ↔
      F.app _ (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.obj₀Equiv.symm 0 := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := ChainColimit.exists_isColimitCocone
      (stdSimplex.isTerminalObj₀.from emptySSet.{u} ≫
        (const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[n]))
    exact (ChainColimit.mapsToColimit_iff_of_isEmpty F hc).1
      (h _ (fun _ => inferInstance) _ c hc)
  · intro h K _ q c hc
    rcases isEmpty_or_nonempty (K _⦋0⦌) with hK | hK
    · exact (ChainColimit.mapsToColimit_iff_of_isEmpty F hc).2 h
    · exact ChainColimit.mapsToColimit_of_nonempty F hc

/-- Example: the inclusion of the least vertex of `Δ[1]` preserves small colimits. -/
theorem preservesSmallColimits_vertex_zero :
    PreservesSmallColimits.{w}
      (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
  (preservesSmallColimits_stdSimplex_iff _).2 (InitialVertex.const_app_zero _ _)

/-- Non-example: the inclusion of the greatest vertex of `Δ[1]` does not preserve small
colimits: the vertex `1` is not initial in `Δ[1]`, so the colimit of the empty diagram is lost. -/
theorem not_preservesSmallColimits_vertex_one :
    ¬ PreservesSmallColimits.{w}
      (const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := fun h => by
  have h1 := (preservesSmallColimits_stdSimplex_iff _).1 h
  rw [InitialVertex.const_app_zero] at h1
  exact absurd (stdSimplex.obj₀Equiv.symm.injective h1) (by decide)

/-- Example: the identity functor preserves small colimits. -/
theorem preservesSmallColimits_id (X : SSet.{u}) : PreservesSmallColimits.{w} (𝟙 X) :=
  fun _ _ _ c hc => ⟨c, rfl, rfl, hc⟩

/-- Functors that preserve small colimits compose. -/
theorem PreservesSmallColimits.comp {X Y Z : SSet.{u}} {F : X ⟶ Y} {G : Y ⟶ Z}
    (hF : PreservesSmallColimits.{w} F) (hG : PreservesSmallColimits.{w} G) :
    PreservesSmallColimits.{w} (F ≫ G) := fun K hK p c hc => by
  obtain ⟨c₁, h₁, h₂, h₃⟩ := hF K hK p c hc
  obtain ⟨c₂, h₄, h₅, h₆⟩ := hG K hK _ c₁ h₃
  refine ⟨c₂, h₄.trans (congrArg _ h₁), h₅.trans ((congrArg _ h₂).trans ?_), h₆⟩
  simp only [Functor.map_comp, NatTrans.comp_app]
  rfl

end SSet.FoundationsSanity

namespace SSet.FoundationsSanity

universe w u

open CategoryTheory Simplicial Cardinal

/-! ### Filtered quasi-categories: nerves of preorders

In the nerve of a preorder the cocones of a diagram are the upper bounds of its vertices.  So
the nerve is `κ`-filtered exactly when every set of fewer than `κ` elements has an upper bound:
the nerve of `ℕ` is `ℵ₀`-filtered and not `ℵ₁`-filtered, and two unrelated points are not
`ℵ₀`-filtered.
-/

/-- The nerve of a preorder is `κ`-filtered exactly when every set of fewer than `κ` elements
has an upper bound. -/
theorem isCardinalFiltered_nerve_iff {P : Type u} [Preorder P] (κ : Cardinal.{w}) :
    SSet.IsCardinalFiltered κ (nerve P) ↔ ∀ S : Set P, HasCardinalLT S κ → BddAbove S :=
  isCardinalFiltered_nerve_iff_bddAbove κ

/-- The nerve of a preorder is `ℵ₀`-filtered exactly when the preorder is nonempty and
directed. -/
theorem isCardinalFiltered_aleph0_nerve_iff {P : Type u} [Preorder P] :
    SSet.IsCardinalFiltered.{w} ℵ₀ (nerve P) ↔ Nonempty P ∧ IsDirected P (· ≤ ·) := by
  rw [isCardinalFiltered_nerve_iff]
  constructor
  · intro h
    refine ⟨?_, ⟨fun a b => ?_⟩⟩
    · obtain ⟨a, -⟩ := h ∅ ((hasCardinalLT_aleph0_iff _).2 inferInstance)
      exact ⟨a⟩
    · obtain ⟨c, hc⟩ := h {a, b} ((hasCardinalLT_aleph0_iff _).2
        ((Set.finite_singleton b).insert a).to_subtype)
      exact ⟨c, hc (Set.mem_insert a _), hc (Set.mem_insert_of_mem a rfl)⟩
  · rintro ⟨_, _⟩ S hS
    exact Set.Finite.bddAbove (Set.finite_coe_iff.1 ((hasCardinalLT_aleph0_iff _).1 hS))

/-- For a regular cardinal `κ`, the nerve of a preorder is `κ`-filtered exactly when the
preorder is a `κ`-filtered category. -/
theorem isCardinalFiltered_nerve_iff_categoryTheory {P : Type u} [Preorder P]
    (κ : Cardinal.{u}) [Fact κ.IsRegular] :
    SSet.IsCardinalFiltered κ (nerve P) ↔ CategoryTheory.IsCardinalFiltered P κ := by
  rw [isCardinalFiltered_nerve_iff]
  constructor
  · intro h
    refine isCardinalFiltered_preorder P κ fun K s hK => ?_
    obtain ⟨j, hj⟩ := h (Set.range s) (((hasCardinalLT_iff_cardinal_mk_lt K κ).2 hK).of_surjective
      _ Set.rangeFactorization_surjective)
    exact ⟨j, fun k => hj ⟨k, rfl⟩⟩
  · intro h S hS
    exact ⟨IsCardinalFiltered.max (fun s : S => s.1) hS, fun s hs =>
      leOfHom (IsCardinalFiltered.toMax (fun s : S => s.1) hS ⟨s, hs⟩)⟩

/-- On nerves of preorders the notion agrees with `InfinityCat.IsCardinalFiltered`, which asks
that every diagram with fewer than `κ` nondegenerate simplices extends over the join of its
indexing simplicial set with a point, instead of asking for a vertex of the simplicial set of
cocones. -/
theorem isCardinalFiltered_nerve_iff_infinityCat {P : Type u} [Preorder P] (κ : Cardinal.{w})
    [Fact κ.IsRegular] :
    SSet.IsCardinalFiltered κ (nerve P) ↔ InfinityCat.IsCardinalFiltered κ (nerve P) :=
  (InfinityCat.isCardinalFiltered_nerve_iff_sset κ).symm

/-- The nerve of `ℕ` is `ℵ₀`-filtered. -/
theorem isCardinalFiltered_aleph0_nerve_nat : SSet.IsCardinalFiltered.{w} ℵ₀ (nerve ℕ) :=
  isCardinalFiltered_aleph0_nerve_iff.2 ⟨inferInstance, inferInstance⟩

/-- The nerve of `ℕ` is not `ℵ₁`-filtered: the countable set of all natural numbers has no upper
bound. -/
theorem not_isCardinalFiltered_aleph1_nerve_nat : ¬ SSet.IsCardinalFiltered.{w} ℵ₁ (nerve ℕ) :=
  fun h => not_bddAbove_univ ((isCardinalFiltered_nerve_iff ℵ₁).1 h Set.univ (by
    simp [HasCardinalLT]))

/-- The nerve of a preorder with a greatest element is `κ`-filtered for every `κ`. -/
theorem isCardinalFiltered_nerve_of_orderTop {P : Type u} [Preorder P] [OrderTop P]
    (κ : Cardinal.{w}) : SSet.IsCardinalFiltered κ (nerve P) :=
  (isCardinalFiltered_nerve_iff κ).2 fun S _ => OrderTop.bddAbove S

attribute [local instance 2000] Preorder.smallCategory in
/-- Two points without an edge between them do not form an `ℵ₀`-filtered quasi-category. -/
theorem not_isCardinalFiltered_aleph0_nerve_sum :
    ¬ SSet.IsCardinalFiltered.{w} ℵ₀ (nerve (Unit ⊕ Unit)) := fun h => by
  obtain ⟨c, hc⟩ := (isCardinalFiltered_aleph0_nerve_iff.1 h).2.directed (Sum.inl ()) (Sum.inr ())
  rcases c with c | c
  · exact Sum.not_inr_le_inl hc.2
  · exact Sum.not_inl_le_inr hc.1

end SSet.FoundationsSanity

namespace SSet.FoundationsSanity

universe w v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Cardinal

/-! ### Filtered quasi-categories: nerves of categories with parallel arrows

A common cocone for every small family of vertices is not enough: a cocone of a diagram with
two parallel edges coequalises them.  So in a category whose nerve is `ℵ₀`-filtered every pair
of parallel arrows is coequalised by some arrow; the category with two parallel arrows is not
`ℵ₀`-filtered, and a group, seen as a category with one object, is `ℵ₀`-filtered exactly when
it is trivial.
-/

/-- In a category whose nerve is `ℵ₀`-filtered, every pair of parallel arrows `f` and `g` is
coequalised by some arrow `k`: `f ≫ k = g ≫ k`. -/
theorem exists_comp_eq_comp_of_isCardinalFiltered {C : Type u} [Category.{v} C]
    (h : SSet.IsCardinalFiltered.{w} ℵ₀ (nerve C)) {X Y : C} (f g : X ⟶ Y) :
    ∃ (Z : C) (k : Y ⟶ Z), f ≫ k = g ≫ k := by
  obtain ⟨K, hK, p, e₁, e₂, hs, ht, h₁, h₂⟩ := InfinityCat.exists_finite_parallel_edges f g
  have hg : Function.Surjective fun t : K.N =>
      (⟨t.dim, t.simplex, t.nonDegenerate⟩ : Σ n : ℕ, K.nonDegenerate n) :=
    fun x => ⟨SSet.N.mk x.2.1 x.2.2, rfl⟩
  obtain ⟨c⟩ := h.2 K p ((hasCardinalLT_aleph0_iff _).2 (Finite.of_surjective _ hg))
  obtain ⟨h0, h1⟩ := uncurry_uncurry_fst_ends p (yonedaEquiv.symm c)
  obtain ⟨y, hy⟩ : ∃ y : (Δ[0] : SSet.{max u v}) _⦋1⦌,
      y = (Δ[0] : SSet.{max u v}).σ 0 (stdSimplex.obj₀Equiv.symm 0) := ⟨_, rfl⟩
  have ha : ∀ e : K _⦋1⦌, ∃ v, (snd K Δ[0] ≫ yonedaEquiv.symm c ≫ pullback.snd _ _).app _
      (e, y) = (nerve C).σ 0 v := fun e => ⟨_, by
    subst hy
    exact σ_naturality_apply (yonedaEquiv.symm c ≫ pullback.snd _ _) 0 _⟩
  exact InfinityCat.exists_comp_eq_comp_of_nerve_homotopy f g _ (fst K Δ[0] ≫ p)
    (snd K Δ[0] ≫ yonedaEquiv.symm c ≫ pullback.snd _ _) h0 h1 (e₁, y) (e₂, y)
    (Prod.ext hs rfl) (Prod.ext ht rfl) h₁ h₂ (ha e₁) (ha e₂)

/-- The category with two objects and two parallel arrows between them is not `ℵ₀`-filtered: its
two objects have a common target, but no arrow coequalises the two parallel arrows. -/
theorem not_isCardinalFiltered_aleph0_nerve_walkingParallelPair :
    ¬ SSet.IsCardinalFiltered.{w} ℵ₀ (nerve WalkingParallelPair) := fun h => by
  obtain ⟨Z, k, hk⟩ := exists_comp_eq_comp_of_isCardinalFiltered h (X := WalkingParallelPair.zero)
    (Y := WalkingParallelPair.one) WalkingParallelPairHom.left WalkingParallelPairHom.right
  rcases k with _ | _ | _
  have hk' : WalkingParallelPairHom.left = WalkingParallelPairHom.right := hk
  cases hk'

/-- The nerve of a group, seen as a category with one object, is `ℵ₀`-filtered only if the
group is trivial. -/
theorem subsingleton_of_isCardinalFiltered_aleph0_nerve_singleObj (G : Type u) [Group G]
    (h : SSet.IsCardinalFiltered.{w} ℵ₀ (nerve (SingleObj G))) : Subsingleton G := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨Z, k, hk⟩ := exists_comp_eq_comp_of_isCardinalFiltered h (X := SingleObj.star G)
    (Y := SingleObj.star G) a b
  exact mul_left_cancel (a := k) hk

/-- The nerve of a monoid with one element, seen as a category with one object, is `κ`-filtered
for every `κ`. -/
theorem isCardinalFiltered_nerve_singleObj_of_subsingleton (M : Type u) [Monoid M]
    [Subsingleton M] (κ : Cardinal.{w}) : SSet.IsCardinalFiltered κ (nerve (SingleObj M)) := by
  have hs : ∀ (m : ℕ) (F G : ComposableArrows (SingleObj M) m), F = G := fun m F G =>
    CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim (α := M) _ _
  have hm : ∀ {Z : SSet.{u}} (a b : Z ⟶ nerve (SingleObj M)), a = b := fun a b => by
    ext n x : 4
    exact hs _ _ _
  exact ⟨inferInstance, fun A p _ => ⟨yonedaEquiv (pullback.lift
    (curry (curry (const (ComposableArrows.mk₀ (SingleObj.star M)))))
    (const (ComposableArrows.mk₀ (SingleObj.star M)))
    ((coconeSpace_condition_iff p _ _).2 ⟨hm _ _, hm _ _⟩))⟩⟩

/-- The nerve of a group, seen as a category with one object, is `ℵ₀`-filtered exactly when the
group is trivial. -/
theorem isCardinalFiltered_aleph0_nerve_singleObj_iff (G : Type u) [Group G] :
    SSet.IsCardinalFiltered.{w} ℵ₀ (nerve (SingleObj G)) ↔ Subsingleton G :=
  ⟨subsingleton_of_isCardinalFiltered_aleph0_nerve_singleObj G, fun _ =>
    isCardinalFiltered_nerve_singleObj_of_subsingleton G ℵ₀⟩

/-- For a regular cardinal `κ`, the nerve of a category is `κ`-filtered exactly when the category
is `κ`-filtered in the sense of Mathlib. -/
theorem isCardinalFiltered_nerve_iff_isCardinalFiltered {C : Type (max u v)} [Category.{v} C]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    SSet.IsCardinalFiltered κ (nerve C) ↔ CategoryTheory.IsCardinalFiltered C κ :=
  SatakeTheory.IndCompletion.isCardinalFiltered_nerve_iff

end SSet.FoundationsSanity

namespace SSet.FoundationsSanity

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

/-! ### Final functors whose source is not a vertex

Over the point the fibre product of the definition is the source, so `D ⟶ Δ[0]` is final exactly
when `D` is weakly contractible; and the identity of any `C` is final, since the comma object
`c ↓ 𝟙` deforms onto the identity arrow of `c`. -/

/-- Contractibility passes along isomorphisms. -/
theorem isContractible_iff_of_iso {X Y : SSet.{u}} (e : X ≅ Y) :
    IsContractible X ↔ IsContractible Y :=
  CofinalitySanity.isContractible_iff_of_isWeakEquivalence
    (isWeakEquivalence_of_retraction e.hom e.inv e.hom_inv_id (homotopyOfEq e.inv_hom_id))

/-- Over the point the fibre product of the definition is the source itself: a functor
`D ⟶ Δ[0]` is final exactly when `D` is weakly contractible. Here the source is any simplicial
set, not a single vertex. -/
theorem isFinal_toPoint_iff {D : SSet.{u}} (F : D ⟶ Δ[0]) : IsFinal F ↔ IsContractible D := by
  have hy : IsIso (yonedaBifibration (Δ[0] : SSet.{u})) :=
    isIso_of_isTerminal (isTerminalIhomZero Δ[1])
      (isTerminalTensor stdSimplex.isTerminalObj₀ stdSimplex.isTerminalObj₀) _
  have key : ∀ c : (Δ[0] : SSet.{u}) _⦋0⦌,
      IsContractible (pullback (yonedaBifibration Δ[0]) (lift (const c) F)) ↔
        IsContractible D := fun c =>
    isContractible_iff_of_iso (asIso (pullback.snd (yonedaBifibration Δ[0]) (lift (const c) F)))
  exact ⟨fun h => (key (stdSimplex.obj₀Equiv.symm 0)).1 (h _), fun h c => (key c).2 h⟩

/-- Instance with a source larger than a vertex: the projection of the simplex `Δ[n]` to the
point is final. -/
theorem isFinal_stdSimplex_toPoint (n : ℕ) :
    IsFinal (stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u})) :=
  (isFinal_toPoint_iff _).2 (CofinalitySanity.isContractible_stdSimplex n)

/-- Non-instance with a source larger than a vertex: the projection of two points `∂Δ[1]` to the
point is not final, although each of the two points is final in `Δ[0]`, and each mapping space
of the point is contractible. -/
theorem not_isFinal_boundary_one_toPoint :
    ¬ IsFinal (stdSimplex.isTerminalObj₀.from
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u})) :=
  fun h => CofinalitySanity.not_isContractible_boundary_one ((isFinal_toPoint_iff _).1 h)

/-- The empty functor to the point is not final. -/
theorem not_isFinal_empty_toPoint :
    ¬ IsFinal (stdSimplex.isTerminalObj₀.from emptySSet.{u}) :=
  fun h => (nonempty_of_isContractible ((isFinal_toPoint_iff _).1 h)).elim
    fun x => isEmptyElim x

/-- `min(0, s) = 0`. -/
theorem lift_const_zero_minMap :
    lift (const (v.{u} 0)) (𝟙 (Δ[1] : SSet.{u})) ≫ minMap.{u} = const (v 0) := by
  ext n x
  obtain ⟨n⟩ := n
  induction n using SimplexCategory.rec with | _ n => ?_
  ext i
  exact inf_of_le_left (Fin.zero_le _)

/-- `min(1, s) = s`. -/
theorem lift_const_one_minMap :
    lift (const (v.{u} 1)) (𝟙 (Δ[1] : SSet.{u})) ≫ minMap.{u} = 𝟙 _ := by
  ext n x
  obtain ⟨n⟩ := n
  induction n using SimplexCategory.rec with | _ n => ?_
  ext i
  exact inf_of_le_right (Fin.le_last _)

variable (C : SSet.{u}) (c : C _⦋0⦌)

/-- The first component of the Yoneda bifibration is evaluation at `0`. -/
theorem yonedaBifibration_fst :
    yonedaBifibration C ≫ fst _ _ = lift (const (v 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app C :=
  lift_fst _ _

/-- The second component of the Yoneda bifibration is evaluation at `1`. -/
theorem yonedaBifibration_snd :
    yonedaBifibration C ≫ snd _ _ = lift (const (v 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app C :=
  lift_snd _ _

/-- Evaluating a point of the comma object `c ↓ 𝟙` at `0` gives `c`. -/
theorem commaId_fst_ev_zero :
    pullback.fst (yonedaBifibration C) (lift (const c) (𝟙 C)) ≫ lift (const (v 0)) (𝟙 _) ≫
      (ihom.ev Δ[1]).app C = const c := by
  have h := pullback.condition (f := yonedaBifibration C) (g := lift (const c) (𝟙 C)) =≫ fst _ _
  rwa [Category.assoc, Category.assoc, yonedaBifibration_fst, lift_fst, comp_const] at h

/-- Evaluating a point of the comma object `c ↓ 𝟙` at `1` gives its target. -/
theorem commaId_fst_ev_one :
    pullback.fst (yonedaBifibration C) (lift (const c) (𝟙 C)) ≫ lift (const (v 1)) (𝟙 _) ≫
      (ihom.ev Δ[1]).app C = pullback.snd _ _ := by
  have h := pullback.condition (f := yonedaBifibration C) (g := lift (const c) (𝟙 C)) =≫ snd _ _
  rwa [Category.assoc, Category.assoc, yonedaBifibration_snd, lift_snd, Category.comp_id] at h

/-- The path `(s, (γ, t)) ↦ γ (min(t, s))` in `C`, for `γ` in the comma object `c ↓ 𝟙`. -/
noncomputable def commaIdPath :
    Δ[1] ⊗ (pullback (yonedaBifibration C) (lift (const c) (𝟙 C)) ⊗ Δ[1]) ⟶ C :=
  lift (lift (snd _ _ ≫ snd _ _) (fst _ _) ≫ minMap) (snd _ _ ≫ fst _ _ ≫ pullback.fst _ _) ≫
    (ihom.ev Δ[1]).app C

/-- A path evaluated at a constant parameter. -/
theorem lift_const_ev {X Y : SSet.{u}} (t : (Δ[1] : SSet.{u}) _⦋0⦌) (g : Y ⟶ (ihom Δ[1]).obj X) :
    lift (const t) g ≫ (ihom.ev Δ[1]).app X = g ≫ lift (const t) (𝟙 _) ≫ (ihom.ev Δ[1]).app X := by
  rw [← Category.assoc]
  congr 1

theorem lift_const_zero_commaIdPath :
    lift (const (v 0)) (𝟙 _) ≫ commaIdPath C c = const c := by
  have e : lift (const (v.{u} 0)) (𝟙 _) ≫ lift (snd Δ[1] (pullback (yonedaBifibration C)
      (lift (const c) (𝟙 C)) ⊗ Δ[1]) ≫ snd _ _) (fst _ _) = snd _ _ ≫ ι₀ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [comp_const])
  rw [commaIdPath, ← Category.assoc, comp_lift, reassoc_of% e, ι₀_minMap, comp_const,
    lift_snd_assoc, Category.id_comp, lift_const_ev, Category.assoc, commaId_fst_ev_zero,
    comp_const]

theorem lift_const_one_commaIdPath :
    lift (const (v 1)) (𝟙 _) ≫ commaIdPath C c =
      lift (snd _ _) (fst _ _ ≫ pullback.fst _ _) ≫ (ihom.ev Δ[1]).app C := by
  have e : lift (const (v.{u} 1)) (𝟙 _) ≫ lift (snd Δ[1] (pullback (yonedaBifibration C)
      (lift (const c) (𝟙 C)) ⊗ Δ[1]) ≫ snd _ _) (fst _ _) = snd _ _ ≫ ι₁ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [comp_const])
  rw [commaIdPath, ← Category.assoc, comp_lift, reassoc_of% e, ι₁_minMap, Category.comp_id,
    lift_snd_assoc, Category.id_comp]

/-- The deformation `(γ, t) ↦ γ (min(t, -))` of the comma object `c ↓ 𝟙` onto the identity
arrow of `c`. -/
noncomputable def commaIdDeformationMap :
    pullback (yonedaBifibration C) (lift (const c) (𝟙 C)) ⊗ Δ[1] ⟶
      pullback (yonedaBifibration C) (lift (const c) (𝟙 C)) :=
  pullback.lift (curry (commaIdPath C c))
    (lift (snd _ _) (fst _ _ ≫ pullback.fst _ _) ≫ (ihom.ev Δ[1]).app C) (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, Category.assoc, yonedaBifibration_fst, curry_ev,
          lift_const_zero_commaIdPath, lift_fst, comp_const]
      · rw [Category.assoc, Category.assoc, yonedaBifibration_snd, curry_ev,
          lift_const_one_commaIdPath, lift_snd, Category.comp_id])

/-- The identity arrow of `c`, a vertex of the comma object `c ↓ 𝟙`. -/
noncomputable def commaIdPoint :
    (Δ[0] : SSet.{u}) ⟶ pullback (yonedaBifibration C) (lift (const c) (𝟙 C)) :=
  pullback.lift (curry (const c)) (const c) (by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, yonedaBifibration_fst, curry_ev, comp_const,
        lift_fst, comp_const]
    · rw [Category.assoc, Category.assoc, yonedaBifibration_snd, curry_ev, comp_const,
        lift_snd, Category.comp_id])

/-- At `t = 0` the deformation is constant at the identity arrow of `c`. -/
theorem ι₀_commaIdDeformationMap :
    ι₀ ≫ commaIdDeformationMap C c = stdSimplex.isTerminalObj₀.from _ ≫ commaIdPoint C c := by
  refine pullback.hom_ext ?_ ?_
  · simp only [commaIdDeformationMap, commaIdPoint, Category.assoc, pullback.lift_fst]
    rw [← curry_natural_left, ← curry_natural_left]
    congr 1
    have e : Δ[1] ◁ ι₀ ≫ lift (snd Δ[1] (pullback (yonedaBifibration C)
        (lift (const c) (𝟙 C)) ⊗ Δ[1]) ≫ snd _ _) (fst _ _) =
          fst _ _ ≫ lift (const (v.{u} 0)) (𝟙 _) :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp [comp_const]) (by simp)
    rw [commaIdPath, ← Category.assoc, comp_lift, reassoc_of% e, lift_const_zero_minMap,
      comp_const, whiskerLeft_snd_assoc, ι₀_fst_assoc, lift_const_ev, Category.assoc,
      commaId_fst_ev_zero, comp_const, comp_const]
  · simp only [commaIdDeformationMap, commaIdPoint, Category.assoc, pullback.lift_snd]
    rw [← Category.assoc, comp_lift, ι₀_snd, ι₀_fst_assoc, lift_const_ev, commaId_fst_ev_zero,
      comp_const]

/-- At `t = 1` the deformation is the identity. -/
theorem ι₁_commaIdDeformationMap :
    ι₁ ≫ commaIdDeformationMap C c = 𝟙 _ := by
  refine pullback.hom_ext ?_ ?_
  · simp only [commaIdDeformationMap, Category.assoc, pullback.lift_fst, Category.id_comp]
    rw [← curry_natural_left, curry_eq_iff, uncurry_eq]
    have e : Δ[1] ◁ ι₁ ≫ lift (snd Δ[1] (pullback (yonedaBifibration C)
        (lift (const c) (𝟙 C)) ⊗ Δ[1]) ≫ snd _ _) (fst _ _) =
          fst _ _ ≫ lift (const (v.{u} 1)) (𝟙 _) :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp [comp_const]) (by simp)
    rw [commaIdPath, ← Category.assoc, comp_lift, reassoc_of% e, lift_const_one_minMap,
      Category.comp_id, whiskerLeft_snd_assoc, ι₁_fst_assoc]
    congr 1
  · simp only [commaIdDeformationMap, Category.assoc, pullback.lift_snd, Category.id_comp]
    rw [← Category.assoc, comp_lift, ι₁_snd, ι₁_fst_assoc, lift_const_ev, commaId_fst_ev_one]

/-- The comma object `c ↓ 𝟙` of the identity functor is contractible: it deforms onto the
identity arrow of `c`. -/
theorem isContractible_commaId :
    IsContractible (pullback (yonedaBifibration C) (lift (const c) (𝟙 C))) :=
  CofinalitySanity.isContractible_of_homotopy' (commaIdPoint C c)
    (RelativeMorphism.Homotopy.mk (commaIdDeformationMap C c) (ι₀_commaIdDeformationMap C c)
      (ι₁_commaIdDeformationMap C c) (by
        ext k ⟨⟨x, hx⟩, _⟩ <;> exact False.elim hx))

/-- Property with an arbitrary source: the identity functor of any `C` is final. For
`C = ∂Δ[1]`, two points, this is a final functor whose source is not contractible. -/
theorem isFinal_id : IsFinal (𝟙 C) := fun c => isContractible_commaId C c

/-- A final functor whose source is not contractible: the identity of two points. -/
theorem isFinal_id_boundary_one_and_not_isContractible :
    IsFinal (𝟙 ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u})) ∧
      ¬ IsContractible ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) :=
  ⟨isFinal_id _, CofinalitySanity.not_isContractible_boundary_one⟩

end SSet.FoundationsSanity

namespace SSet.FoundationsSanity

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Cardinal

/-! ### The legs of a cocone as a map `Δ[1] ⊗ K ⟶ X`

The legs map of a cocone on `p : K ⟶ X` is a homotopy from `p` to the constant map at the apex,
and every such homotopy is the legs map of exactly one cocone with that apex.
-/

section Legs

variable {K X : SSet.{u}} {p : K ⟶ X}

/-- The legs map of a cocone, through the homotopy `Δ¹ ⊗ (K ⊗ Δ⁰) ⟶ X` that the cocone is. -/
theorem coconeHomotopy_eq_uncurry (c : (coconeSpace p) _⦋0⦌) :
    coconeHomotopy c = Δ[1] ◁ lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫
      uncurry (uncurry (yonedaEquiv.symm c ≫ pullback.fst _ _)) := by
  have e : (yonedaEquiv.symm (coconeLegs c) : Δ[0] ⟶ (ihom K).obj ((ihom Δ[1]).obj X)) =
      yonedaEquiv.symm c ≫ pullback.fst _ _ :=
    (yonedaEquiv_symm_comp c (pullback.fst _ _)).symm
  exact (congrArg (fun t : Δ[0] ⟶ (ihom K).obj ((ihom Δ[1]).obj X) =>
    Δ[1] ◁ (lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫ uncurry t) ≫
      (ihom.ev Δ[1]).app X) e).trans
    ((congrArg (· ≫ (ihom.ev Δ[1]).app X) (MonoidalCategory.whiskerLeft_comp _ _ _)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (uncurry_eq _).symm)))

/-- At the vertex `0` of `Δ[1]` the legs map of a cocone is the diagram. -/
theorem coconeHomotopy_zero (c : (coconeSpace p) _⦋0⦌) :
    lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫ coconeHomotopy c = p := by
  have h := (uncurry_uncurry_fst_ends p (yonedaEquiv.symm c)).1
  have e : lift (const (stdSimplex.obj₀Equiv.symm 0) : K ⟶ Δ[1]) (𝟙 K) ≫
      Δ[1] ◁ lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) =
        lift (stdSimplex.isTerminalObj₀.from K) (lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K)) ≫
          (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Δ[0]) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  rw [coconeHomotopy_eq_uncurry, reassoc_of% e, h]
  simp

/-- At the vertex `1` of `Δ[1]` the legs map of a cocone is constant at the apex. -/
theorem coconeHomotopy_one (c : (coconeSpace p) _⦋0⦌) :
    lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 K) ≫ coconeHomotopy c =
      const (coconeApex c) := by
  have h := (uncurry_uncurry_fst_ends p (yonedaEquiv.symm c)).2
  have e : lift (const (stdSimplex.obj₀Equiv.symm 1) : K ⟶ Δ[1]) (𝟙 K) ≫
      Δ[1] ◁ lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) =
        lift (stdSimplex.isTerminalObj₀.from K) (lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K)) ≫
          (const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Δ[0]) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  rw [coconeHomotopy_eq_uncurry, reassoc_of% e, h]
  simp only [yonedaEquiv_symm_zero, const_comp, comp_const]
  rfl

/-- On vertices, the legs map of a cocone starts at the diagram. -/
theorem coconeHomotopy_app_zero (c : (coconeSpace p) _⦋0⦌) (k : K _⦋0⦌) :
    (coconeHomotopy c).app _ (stdSimplex.obj₀Equiv.symm 0, k) = p.app _ k :=
  (congrArg (fun t => (coconeHomotopy c).app (Opposite.op ⦋0⦌) (t, k))
    (InitialVertex.const_app_zero (stdSimplex.obj₀Equiv.symm 0) k)).symm.trans
      (congrArg (fun χ : K ⟶ X => χ.app (Opposite.op ⦋0⦌) k) (coconeHomotopy_zero c))

/-- On vertices, the legs map of a cocone ends at the apex. -/
theorem coconeHomotopy_app_one (c : (coconeSpace p) _⦋0⦌) (k : K _⦋0⦌) :
    (coconeHomotopy c).app _ (stdSimplex.obj₀Equiv.symm 1, k) = coconeApex c :=
  (congrArg (fun t => (coconeHomotopy c).app (Opposite.op ⦋0⦌) (t, k))
    (InitialVertex.const_app_zero (stdSimplex.obj₀Equiv.symm 1) k)).symm.trans
      ((congrArg (fun χ : K ⟶ X => χ.app (Opposite.op ⦋0⦌) k) (coconeHomotopy_one c)).trans
        (InitialVertex.const_app_zero _ k))

/-- Every homotopy `H : Δ[1] ⊗ K ⟶ X` from the diagram `p` to the constant map at a vertex `a`
is the legs map of a cocone on `p` with apex `a`. -/
theorem exists_coconeHomotopy_eq (H : Δ[1] ⊗ K ⟶ X) (a : X _⦋0⦌)
    (h0 : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫ H = p)
    (h1 : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 K) ≫ H = const a) :
    ∃ c : (coconeSpace p) _⦋0⦌, coconeApex c = a ∧ coconeHomotopy c = H := by
  have e : ∀ i : Fin 2, (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷
      (K ⊗ Δ[0]) ≫ Δ[1] ◁ fst K Δ[0] = snd Δ[0] (K ⊗ Δ[0]) ≫ fst K Δ[0] ≫
        lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 K) := fun i =>
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  have hc := (coconeSpace_condition_iff p (Δ[1] ◁ fst K Δ[0] ≫ H) (const a : Δ[0] ⟶ X)).2
    ⟨by rw [reassoc_of% e 0, h0], by rw [reassoc_of% e 1, h1]; simp⟩
  refine ⟨yonedaEquiv (pullback.lift _ _ hc), ?_, ?_⟩
  · exact (congrArg (fun χ : (Δ[0] : SSet.{u}) ⟶ X => χ.app (Opposite.op ⦋0⦌)
      (yonedaEquiv (𝟙 Δ[0]))) (pullback.lift_snd _ _ hc)).trans (InitialVertex.const_app_zero a _)
  · rw [coconeHomotopy_eq_uncurry, Equiv.symm_apply_apply]
    erw [pullback.lift_fst]
    rw [uncurry_curry, uncurry_curry, ← MonoidalCategory.whiskerLeft_comp_assoc, lift_fst,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- A cocone is determined by its legs map and its apex. -/
theorem eq_of_coconeHomotopy_eq {c c' : (coconeSpace p) _⦋0⦌}
    (h : coconeHomotopy c = coconeHomotopy c') (ha : coconeApex c = coconeApex c') : c = c' := by
  have : IsIso (lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K)) :=
    ⟨⟨fst K Δ[0], lift_fst _ _, CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩⟩
  rw [coconeHomotopy_eq_uncurry, coconeHomotopy_eq_uncurry, cancel_epi] at h
  refine yonedaEquiv.symm.injective (pullback.hom_ext (uncurry_injective (uncurry_injective h)) ?_)
  rw [yonedaEquiv_symm_zero, yonedaEquiv_symm_zero, const_comp, const_comp]
  exact congrArg const ha

/-- Example: in `Δ[1]`, the cocone on the vertex `0` with apex `1` whose legs map is the
projection `Δ[1] ⊗ Δ[0] ⟶ Δ[1]`, the edge from `0` to `1`. -/
theorem exists_coconeHomotopy_eq_fst :
    ∃ c : (coconeSpace (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) _⦋0⦌,
      coconeApex c = stdSimplex.obj₀Equiv.symm 1 ∧ coconeHomotopy c = fst Δ[1] Δ[0] :=
  exists_coconeHomotopy_eq (fst Δ[1] Δ[0]) _ (lift_fst _ _) (lift_fst _ _)

end Legs

/-! ### Compact objects of the nerve of a preorder

In the nerve of a preorder the comma object `x ↓ q` is the part of the source of `q` on which
`x ≤ q`.  An element `x` for which `x ≤ y` and `z ≤ y` imply `x ≤ z` is `κ`-compact for every
`κ`: over the legs of a cocone the comma object is everything or nothing.  The least element and
every element of a discrete preorder are of this kind.  The greatest element of `ℕ∞` is not
`ℵ₀`-compact: it is the colimit of the chain of the natural numbers, and lies under none of them.
-/

section Compact

/-- Whenever the comma object `x ↓ q` is all of `Δ⁰ × (Δ¹ × K)`, the inclusion of its fibre over
`{0} × K` is a weak equivalence: the fibre is a deformation retract. -/
theorem isWeakEquivalence_fibre_of_isIso {K X : SSet.{u}} (x : X _⦋0⦌) (q : Δ[1] ⊗ K ⟶ X)
    [IsIso (comma.toProd (const (X := Δ[0]) x) q)] :
    IsWeakEquivalence (pullback.fst (comma.toProd (const (X := Δ[0]) x) q)
      (Δ[0] ◁ lift (const (v 0)) (𝟙 K))) := by
  set T := comma.toProd (const (X := Δ[0]) x) q
  set j : (Δ[0] : SSet.{u}) ⊗ K ⟶ Δ[0] ⊗ (Δ[1] ⊗ K) := Δ[0] ◁ lift (const (v 0)) (𝟙 K)
  have hc : inv (pullback.snd T j) ≫ pullback.fst T j = j ≫ inv T := by
    rw [IsIso.eq_comp_inv, Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]
  refine isWeakEquivalence_of_retraction _ (T ≫ (Δ[0] ◁ snd Δ[1] K) ≫ inv (pullback.snd T j))
    ?_ (homotopyCongr ?_ ?_ (homotopyPostcomp (homotopyPrecomp T (fibreDeformation K)) (inv T)))
  · rw [reassoc_of% pullback.condition]
    dsimp only [j]
    rw [← whiskerLeft_comp_assoc, lift_snd, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      IsIso.hom_inv_id]
  · change T ≫ (Δ[0] ◁ snd Δ[1] K) ≫ j ≫ inv T =
      (T ≫ (Δ[0] ◁ snd Δ[1] K) ≫ inv (pullback.snd T j)) ≫ pullback.fst T j
    simp only [Category.assoc, hc]
  · simp only [Category.comp_id, IsIso.hom_inv_id]

/-- In the nerve of a preorder, the values of the legs map of a cocone lie under its apex. -/
theorem coconeHomotopy_app_le_coconeApex {P : Type u} [Preorder P] {K : SSet.{u}}
    {p : K ⟶ nerve P} (c : (coconeSpace p) _⦋0⦌) (z : (Δ[1] ⊗ K : SSet.{u}) _⦋0⦌) :
    nerveEquiv ((coconeHomotopy c).app _ z) ≤ nerveEquiv (coconeApex c) := by
  obtain ⟨t, k⟩ := z
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  fin_cases i
  · exact (congrArg nerveEquiv (coconeHomotopy_app_zero c k)).trans_le
      (nerve_app_le_coconeApex p c k)
  · exact (congrArg nerveEquiv (coconeHomotopy_app_one c k)).le

/-- In the nerve of a preorder, an element `x` such that `x ≤ y` and `z ≤ y` imply `x ≤ z` is
`κ`-compact for every `κ`: over the legs of a cocone with apex `y`, the comma object of `x` is
everything when `x ≤ y`, and empty otherwise. -/
theorem isCardinalCompact_nerve_of_le {P : Type u} [Preorder P] (x : P)
    (hx : ∀ y z : P, x ≤ y → z ≤ y → x ≤ z) (κ : Cardinal.{w}) :
    IsCardinalCompact.{w} κ (X := nerve P) (nerveEquiv.symm x) := by
  intro K _ p c _ _
  have hconst : ∀ e : (Δ[0] : SSet.{u}) _⦋0⦌, nerveEquiv ((const (X := Δ[0]) (Y := nerve P)
      (nerveEquiv.symm x)).app _ e) = x := fun e =>
    (congrArg nerveEquiv (InitialVertex.const_app_zero (Y := nerve P) (nerveEquiv.symm x) e)).trans
      (Equiv.apply_symm_apply _ _)
  by_cases h : x ≤ nerveEquiv (coconeApex c)
  · have : IsIso (comma.toProd (const (X := Δ[0]) (nerveEquiv.symm x)) (coconeHomotopy c)) :=
      CommaNerve.isIso_toProd _ _ fun z => (hconst z.1).trans_le
        (hx _ _ h (coconeHomotopy_app_le_coconeApex c z.2))
    exact isWeakEquivalence_fibre_of_isIso _ _
  · have hC : IsEmpty ((comma (const (X := Δ[0]) (nerveEquiv.symm x)) (coconeHomotopy c)) _⦋0⦌) :=
      ⟨fun w => h (((hconst _).symm.trans_le (CommaNerve.le_of_comma_vertex _ _ w)).trans
        (coconeHomotopy_app_le_coconeApex c _))⟩
    exact isWeakEquivalence_of_isEmpty_vertices ⟨fun z => hC.elim
      (NatTrans.app (pullback.fst (comma.toProd (const (X := Δ[0]) (Y := nerve P)
        (nerveEquiv.symm x)) (coconeHomotopy c)) (Δ[0] ◁ lift (const (v 0)) (𝟙 K))) _ z)⟩ hC _

/-- Example: the least element of a preorder is `κ`-compact in its nerve, for every `κ`. -/
theorem isCardinalCompact_nerve_bot {P : Type u} [Preorder P] [OrderBot P] (κ : Cardinal.{w}) :
    IsCardinalCompact.{w} κ (X := nerve P) (nerveEquiv.symm ⊥) :=
  isCardinalCompact_nerve_of_le ⊥ (fun _ _ _ _ => bot_le) κ

attribute [local instance 2000] Preorder.smallCategory in
/-- Example: both vertices of the nerve of two unrelated points are `κ`-compact, for every
`κ`. -/
theorem isCardinalCompact_nerve_sum (κ : Cardinal.{w}) (x : Unit ⊕ Unit) :
    IsCardinalCompact.{w} κ (X := nerve (Unit ⊕ Unit)) (nerveEquiv.symm x) :=
  isCardinalCompact_nerve_of_le x (fun y z hxy hzy => by
    rcases x with ⟨⟩ | ⟨⟩ <;> rcases y with ⟨⟩ | ⟨⟩ <;> rcases z with ⟨⟩ | ⟨⟩ <;>
      first
        | exact le_rfl
        | exact absurd hxy Sum.not_inl_le_inr
        | exact absurd hxy Sum.not_inr_le_inl
        | exact absurd hzy Sum.not_inl_le_inr
        | exact absurd hzy Sum.not_inr_le_inl) κ

/-- In the nerve of a preorder, a `κ`-compact element under the colimit of a `κ`-filtered diagram
with a vertex lies under a member of the diagram.  Otherwise the comma object would have no
vertex over `{0} × K`, while it has the vertices over the apex. -/
theorem exists_le_app_of_isCardinalCompact {P : Type u} [Preorder P] {κ : Cardinal.{w}} {x : P}
    (hx : IsCardinalCompact.{w} κ (X := nerve P) (nerveEquiv.symm x)) {K : SSet.{u}}
    (hK : ∀ n, Small.{w} (K.obj n)) {p : K ⟶ nerve P} {c : (coconeSpace p) _⦋0⦌}
    (hfil : IsCardinalFiltered.{w} κ K) (hc : IsColimitCocone c) (k₀ : K _⦋0⦌)
    (hle : x ≤ nerveEquiv (coconeApex c)) : ∃ k : K _⦋0⦌, x ≤ nerveEquiv (p.app _ k) := by
  by_contra hno
  have hw := hx K hK p c hfil hc
  have hconst : ∀ e : (Δ[0] : SSet.{u}) _⦋0⦌, nerveEquiv ((const (X := Δ[0]) (Y := nerve P)
      (nerveEquiv.symm x)).app _ e) = x := fun e =>
    (congrArg nerveEquiv (InitialVertex.const_app_zero (Y := nerve P) (nerveEquiv.symm x) e)).trans
      (Equiv.apply_symm_apply _ _)
  let T := comma.toProd (const (X := Δ[0]) (Y := nerve P) (nerveEquiv.symm x)) (coconeHomotopy c)
  let j : (Δ[0] : SSet.{u}) ⊗ K ⟶ Δ[0] ⊗ (Δ[1] ⊗ K) := Δ[0] ◁ lift (const (v 0)) (𝟙 K)
  have hP : IsEmpty ((pullback T j) _⦋0⦌) := by
    refine ⟨fun z => hno ⟨((pullback.snd T j).app _ z).2, ?_⟩⟩
    have hz : (T.app _ ((pullback.fst T j).app _ z)).2 =
        (stdSimplex.obj₀Equiv.symm 0, ((pullback.snd T j).app _ z).2) :=
      (congrArg (fun χ : pullback T j ⟶ (Δ[0] : SSet.{u}) ⊗ (Δ[1] ⊗ K) =>
        (χ.app (Opposite.op ⦋0⦌) z).2) (pullback.condition (f := T) (g := j))).trans
          (Prod.ext (show (const (v 0) : K ⟶ Δ[1]).app _
            ((pullback.snd T j).app _ z).2 = _ from InitialVertex.const_app_zero _ _) rfl)
    have hle' := CommaNerve.le_of_comma_vertex (const (X := Δ[0]) (Y := nerve P)
      (nerveEquiv.symm x)) (coconeHomotopy c) ((pullback.fst T j).app _ z)
    rw [hconst] at hle'
    exact hle'.trans_eq ((congrArg (fun y => nerveEquiv ((coconeHomotopy c).app (Opposite.op ⦋0⦌) y))
      hz).trans (congrArg nerveEquiv (coconeHomotopy_app_zero c _)))
  obtain ⟨w, -⟩ := CommaNerve.exists_comma_vertex (const (X := Δ[0]) (Y := nerve P)
    (nerveEquiv.symm x)) (coconeHomotopy c)
      (stdSimplex.obj₀Equiv.symm 0, (stdSimplex.obj₀Equiv.symm 1, k₀))
      ((hconst _).trans_le (hle.trans_eq (congrArg nerveEquiv (coconeHomotopy_app_one c _)).symm))
  exact (isEmpty_vertices_of_isWeakEquivalence hw hP).elim w

/-- Non-example: the greatest element of `ℕ∞` is not `ℵ₀`-compact in its nerve.  It is the
colimit of the `ℵ₀`-filtered chain of the natural numbers, and no natural number lies above
it. -/
theorem not_isCardinalCompact_aleph0_nerve_enat_top :
    ¬ IsCardinalCompact.{0} ℵ₀ (X := nerve ℕ∞) (nerveEquiv.symm ⊤) := by
  intro hcomp
  let p : nerve ℕ ⟶ nerve ℕ∞ :=
    nerveMap (Monotone.functor (f := fun n : ℕ => (n : ℕ∞)) Nat.mono_cast)
  have hp : ∀ k : (nerve ℕ) _⦋0⦌, nerveEquiv (p.app _ k) = ((nerveEquiv k : ℕ) : ℕ∞) :=
    fun _ => rfl
  obtain ⟨c, hc⟩ := exists_coconeApex_eq_of_upperBound p ⊤ fun _ => le_top
  have hcol : IsColimitCocone c := by
    rw [isColimitCocone_nerve_iff_isLUB, hc]
    refine ⟨fun _ _ => le_top, fun b hb => top_le_iff.2 (ENat.eq_top_iff_forall_ge.2 fun m => ?_)⟩
    exact hb ⟨nerveEquiv.symm m, (hp _).trans (congrArg _ (Equiv.apply_symm_apply _ _))⟩
  obtain ⟨k, hk⟩ := exists_le_app_of_isCardinalCompact hcomp (fun _ => inferInstance)
    isCardinalFiltered_aleph0_nerve_nat hcol (nerveEquiv.symm 0) hc.ge
  exact ENat.natCast_ne_top _ (top_le_iff.1 (hk.trans_eq (hp k)))

attribute [local instance 2000] Preorder.smallCategory in
/-- Non-example in an ambient quasi-category that is not filtered: in the nerve of the disjoint
union of `ℕ∞` and a point, the greatest element of `ℕ∞` is still not `ℵ₀`-compact.  Only the
diagram of the natural numbers has to be `ℵ₀`-filtered, not the ambient quasi-category. -/
theorem not_isCardinalCompact_aleph0_nerve_enat_sum_top :
    ¬ IsCardinalCompact.{0} ℵ₀ (X := nerve (ℕ∞ ⊕ Unit)) (nerveEquiv.symm (Sum.inl ⊤)) := by
  intro hcomp
  let p : nerve ℕ ⟶ nerve (ℕ∞ ⊕ Unit) :=
    nerveMap (Monotone.functor (f := fun n : ℕ => (Sum.inl (n : ℕ∞) : ℕ∞ ⊕ Unit))
      fun _ _ h => Sum.inl_le_inl_iff.2 (Nat.mono_cast h))
  have hp : ∀ k : (nerve ℕ) _⦋0⦌,
      nerveEquiv (p.app _ k) = Sum.inl ((nerveEquiv k : ℕ) : ℕ∞) := fun _ => rfl
  obtain ⟨c, hc⟩ := exists_coconeApex_eq_of_upperBound p (Sum.inl ⊤)
    fun _ => Sum.inl_le_inl_iff.2 le_top
  have hcol : IsColimitCocone c := by
    rw [isColimitCocone_nerve_iff_isLUB, hc]
    refine ⟨?_, fun b hb => ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact Sum.inl_le_inl_iff.2 le_top
    · have h0 := fun m : ℕ => hb ⟨nerveEquiv.symm m, (hp _).trans
        (congrArg (fun n : ℕ => (Sum.inl (n : ℕ∞) : ℕ∞ ⊕ Unit)) (Equiv.apply_symm_apply _ _))⟩
      rcases b with b | b
      · exact Sum.inl_le_inl_iff.2 (top_le_iff.2 (ENat.eq_top_iff_forall_ge.2 fun m =>
          Sum.inl_le_inl_iff.1 (h0 m)))
      · exact absurd (h0 0) Sum.not_inl_le_inr
  obtain ⟨k, hk⟩ := exists_le_app_of_isCardinalCompact hcomp (fun _ => inferInstance)
    isCardinalFiltered_aleph0_nerve_nat hcol (nerveEquiv.symm 0) hc.ge
  exact ENat.natCast_ne_top _ (top_le_iff.1 (Sum.inl_le_inl_iff.1 (hk.trans_eq (hp k))))

/-- Every vertex of a contractible simplicial set, nerve of a preorder or not, is `κ`-compact.
The comma object over the cylinder of a cocone and its fibre over `{0} × K` are trivially fibred
over `Δ⁰ × (Δ¹ × K)` and `Δ⁰ × K`, and the second of these is a deformation retract of the
first. -/
theorem isCardinalCompact_of_contractible {C : SSet.{u}} (hC : trivialFibrations (toUnit C))
    (κ : Cardinal.{w}) (x : C _⦋0⦌) : IsCardinalCompact.{w} κ x := by
  intro K _ p c _ _ L _
  set T := comma.toProd (const (X := Δ[0]) x) (coconeHomotopy c)
  set j : (Δ[0] : SSet.{u}) ⊗ K ⟶ Δ[0] ⊗ (Δ[1] ⊗ K) := Δ[0] ◁ lift (const (v 0)) (𝟙 K)
  have hT : trivialFibrations T := trivialFibrations_comma_toProd_of_contractible hC _ _
  have hw := isWeakEquivalence_of_trivialFibrations hT L
  have hs := isWeakEquivalence_of_trivialFibrations
    (MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u}).rlp)
      (IsPullback.of_hasPullback T j) hT) L
  have hj : IsWeakEquivalence j := isWeakEquivalence_of_retraction j (Δ[0] ◁ snd Δ[1] K)
    (by rw [← MonoidalCategory.whiskerLeft_comp, lift_snd, MonoidalCategory.whiskerLeft_id])
    (fibreDeformation K)
  refine ⟨fun g => ?_, fun a b hab => ?_⟩
  · obtain ⟨g', hg'⟩ := hs.1 g
    obtain ⟨g'', hg''⟩ := (hj L).1 g'
    refine ⟨T ≫ g'', ?_⟩
    rw [← Category.assoc, pullback.condition, Category.assoc]
    exact .trans _ _ _ (eqvGen_precomp (pullback.snd T j) hg'') hg'
  · obtain ⟨a', ha⟩ := hw.1 a
    obtain ⟨b', hb⟩ := hw.1 b
    refine .trans _ _ _ (.symm _ _ ha) (.trans _ _ _ ?_ hb)
    refine eqvGen_precomp T ((hj L).2 _ _ (hs.2 _ _ ?_))
    rw [← Category.assoc, ← Category.assoc, ← pullback.condition, Category.assoc, Category.assoc]
    exact .trans _ _ _ (eqvGen_precomp _ ha) (.trans _ _ _ hab
      (.symm _ _ (eqvGen_precomp _ hb)))

end Compact

end SSet.FoundationsSanity

namespace SSet.FoundationsSanity

universe w u

open CategoryTheory Simplicial Opposite InfinityCat.DiscreteDiagram

/-! ### Colimit-preserving maps between nerves of preorders

A map between nerves of preorders preserves small colimits exactly when it preserves the least
upper bounds of small sets.  The lower adjoint of a Galois connection does.  The monotone map
`x ↦ (x = ⊤)` from `ℕ∞` to the truth values preserves the least element and the least upper
bounds of finite sets, but not the least upper bound of the natural numbers: it carries the
colimit cocones of the diagrams with finitely many vertices to colimit cocones and does not
preserve small colimits.
-/

section PreservesNerve

/-- A map between nerves of preorders preserves small colimits exactly when it preserves the least
upper bounds of small sets. -/
theorem preservesSmallColimits_nerve_iff {P Q : Type u} [Preorder P] [Preorder Q]
    (F : nerve P ⟶ nerve Q) :
    PreservesSmallColimits.{w} F ↔ ∀ (s : Set P) (a : P), Small.{w} s → IsLUB s a →
      IsLUB ((fun x => nerveEquiv (F.app (op ⦋0⦌) (nerveEquiv.symm x))) '' s)
        (nerveEquiv (F.app (op ⦋0⦌) (nerveEquiv.symm a))) := by
  constructor
  · intro h s a hs ha
    let p : sset s ⟶ nerve P := hom fun x : s => nerveEquiv.symm x.1
    have hp' : ∀ k : s, p.app (op ⦋0⦌) k = nerveEquiv.symm k.1 := fun k =>
      hom_app_zero (C := nerve P) (fun x : s => nerveEquiv.symm x.1) k
    have hp : ∀ k : s, nerveEquiv (p.app (op ⦋0⦌) k) = k.1 := fun k =>
      (congrArg nerveEquiv (hp' k)).trans (Equiv.apply_symm_apply _ _)
    have hr : (Set.range fun k : (sset s) _⦋0⦌ => nerveEquiv (p.app _ k)) = s :=
      (congrArg Set.range (funext hp)).trans Subtype.range_coe
    obtain ⟨c, hc⟩ := exists_coconeApex_eq_of_upperBound p a fun k => (hp k).trans_le (ha.1 k.2)
    have hcol : IsColimitCocone c := by
      rw [isColimitCocone_nerve_iff_isLUB, hr, hc]
      exact ha
    have hm := (mapsToColimit_nerve_iff_isLUB F p c).1 (h (sset s) (fun _ => hs) p c hcol)
    rw [(Equiv.eq_symm_apply _).2 hc] at hm
    have hr' : (Set.range fun k : (sset s) _⦋0⦌ => nerveEquiv ((p ≫ F).app _ k)) =
        (fun x => nerveEquiv (F.app (op ⦋0⦌) (nerveEquiv.symm x))) '' s := by
      ext y
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨(k : s).1, (k : s).2,
          (congrArg (fun z => nerveEquiv (F.app (op ⦋0⦌) z)) (hp' k)).symm⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨(⟨x, hx⟩ : s), congrArg (fun z => nerveEquiv (F.app (op ⦋0⦌) z)) (hp' ⟨x, hx⟩)⟩
    rwa [hr'] at hm
  · intro h K hK p c hc
    have : Small.{w} (K _⦋0⦌) := hK _
    have hl := h _ _ (small_range fun k : K _⦋0⦌ => nerveEquiv (p.app _ k))
      ((isColimitCocone_nerve_iff_isLUB p c).1 hc)
    have e1 : nerveEquiv.symm (nerveEquiv (coconeApex c)) = coconeApex c :=
      Equiv.symm_apply_apply _ _
    have e2 : (fun x => nerveEquiv (F.app (op ⦋0⦌) (nerveEquiv.symm x))) ''
        (Set.range fun k : K _⦋0⦌ => nerveEquiv (p.app _ k)) =
          Set.range fun k : K _⦋0⦌ => nerveEquiv ((p ≫ F).app _ k) := by
      rw [← Set.range_comp]
      exact congrArg Set.range (funext fun k => congrArg (fun y => nerveEquiv (F.app (op ⦋0⦌) y))
        (Equiv.symm_apply_apply _ _))
    rw [e2, e1] at hl
    exact (mapsToColimit_nerve_iff_isLUB F p c).2 hl

/-- The map of nerves induced by the lower adjoint of a Galois connection preserves small
colimits. -/
theorem preservesSmallColimits_nerveMap_of_galoisConnection {P Q : Type u} [Preorder P]
    [Preorder Q] {l : P → Q} {r : Q → P} (gc : GaloisConnection l r) :
    PreservesSmallColimits.{w} (nerveMap gc.monotone_l.functor) :=
  (preservesSmallColimits_nerve_iff _).2 fun _ _ _ ha => gc.isLUB_l_image ha

/-- The map `x ↦ (x = ⊤)` from `ℕ∞` to the truth values is monotone. -/
theorem monotone_enat_eq_top : Monotone fun x : ℕ∞ => x = ⊤ :=
  fun _ _ hab ha => top_le_iff.1 (ha ▸ hab)

/-- The map `x ↦ (x = ⊤)` of nerves carries the colimit cocones of the diagrams with finitely
many vertices in `ℕ∞` to colimit cocones. -/
theorem mapsToColimit_enat_eq_top_of_finite {K : SSet.{0}} [Finite (K _⦋0⦌)] {p : K ⟶ nerve ℕ∞}
    {c : (coconeSpace p) _⦋0⦌} (hc : IsColimitCocone c) :
    MapsToColimit (nerveMap monotone_enat_eq_top.functor) c :=
  mapsToColimit_nerveMap_of_finite monotone_enat_eq_top (eq_false (by simp)) hc

/-- Non-example: the map `x ↦ (x = ⊤)` of nerves does not preserve small colimits, though it
preserves the least element and all finite colimits: the natural numbers have the least upper
bound `⊤`, and none of them is sent to a true proposition. -/
theorem not_preservesSmallColimits_enat_eq_top :
    ¬ PreservesSmallColimits.{0} (nerveMap monotone_enat_eq_top.functor) := by
  intro h
  have hl := (preservesSmallColimits_nerve_iff _).1 h (Set.range fun n : ℕ => (n : ℕ∞)) ⊤
    inferInstance ⟨fun _ _ => le_top, fun b hb => top_le_iff.2 (ENat.eq_top_iff_forall_ge.2
      fun m => hb ⟨m, rfl⟩)⟩
  have hub : (False : Prop) ∈ upperBounds ((fun x : ℕ∞ => nerveEquiv
      ((nerveMap monotone_enat_eq_top.functor).app (op ⦋0⦌) (nerveEquiv.symm x))) ''
        Set.range fun n : ℕ => (n : ℕ∞)) := by
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact fun e : ((n : ℕ∞) = ⊤) => ENat.natCast_ne_top n e
  exact hl.2 hub rfl

end PreservesNerve

end SSet.FoundationsSanity

namespace SSet.FoundationsSanity

universe w u

open CategoryTheory Simplicial NerveColimit InfinityCat.DiscreteDiagram

/-! ### Cocomplete nerves of preorders, and the word small

In the nerve of a preorder a colimit of a diagram is a least upper bound of its vertices.  So the
nerve is cocomplete exactly when every small set of elements has a least upper bound: complete
lattices qualify, `ℕ` does not, and the ordinals of one universe have all small suprema and no
supremum of all of them. -/

/-- Characterisation: the nerve of a preorder is cocomplete exactly when every small set of its
elements has a least upper bound. -/
theorem isCocomplete_nerve_iff (P : Type u) [Preorder P] :
    IsCocomplete.{w} (nerve P) ↔ ∀ S : Set P, Small.{w} S → ∃ b, IsLUB S b := by
  constructor
  · intro h S hS
    obtain ⟨b, hb⟩ := (exists_isColimitCocone_iff (setDiagram S)).1
      (h (sset S) (fun _ => hS) (setDiagram S))
    rw [range_setDiagram] at hb
    exact ⟨b, hb⟩
  · intro h K hK p
    have : Small.{w} (K _⦋0⦌) := hK _
    exact (exists_isColimitCocone_iff p).2 (h _ (small_range _))

/-- Example: the nerve of a complete lattice is cocomplete. -/
theorem isCocomplete_nerve_of_completeLattice (L : Type u) [CompleteLattice L] :
    IsCocomplete.{w} (nerve L) :=
  (isCocomplete_nerve_iff L).2 fun S _ => ⟨sSup S, isLUB_sSup S⟩

/-- Examples: the nerves of `ℕ∞` and of the subsets of `ℕ` are cocomplete. -/
theorem isCocomplete_nerve_enat_and_set_nat :
    IsCocomplete.{0} (nerve ℕ∞) ∧ IsCocomplete.{0} (nerve (Set ℕ)) :=
  ⟨isCocomplete_nerve_of_completeLattice _, isCocomplete_nerve_of_completeLattice _⟩

/-- Non-example: the nerve of `ℕ` is not cocomplete, as `ℕ` has no greatest element. -/
theorem not_isCocomplete_nerve_nat : ¬ IsCocomplete.{0} (nerve ℕ) := fun h => by
  obtain ⟨b, hb⟩ := (isCocomplete_nerve_iff ℕ).1 h Set.univ inferInstance
  exact Nat.not_succ_le_self b (hb.1 (Set.mem_univ (b + 1)))

/-- Non-example: upper bounds are not enough.  Among the non-empty subsets of a two-point set
every family has an upper bound, the whole set, and the empty family has no least one. -/
theorem not_isCocomplete_nerve_nonempty_sets :
    ¬ IsCocomplete.{0} (nerve {s : Set Bool // s.Nonempty}) := fun h => by
  obtain ⟨b, hb⟩ := (isCocomplete_nerve_iff _).1 h ∅ inferInstance
  have hbot := isLUB_empty_iff.1 hb
  obtain ⟨x, hx⟩ := b.2
  have h1 : x = true := hbot ⟨{true}, Set.singleton_nonempty _⟩ hx
  have h2 : x = false := hbot ⟨{false}, Set.singleton_nonempty _⟩ hx
  exact Bool.noConfusion (h1.symm.trans h2)

/-- The word small: the ordinals of the first universe have the suprema of all small sets, so
their nerve has all small colimits. -/
theorem isCocomplete_nerve_ordinal : IsCocomplete.{0} (nerve Ordinal.{0}) :=
  (isCocomplete_nerve_iff _).2 fun S hS =>
    haveI := hS
    ⟨sSup S, isLUB_csSup' Ordinal.bddAbove_of_small⟩

/-- The word small: the set of all ordinals of the first universe, small in the next universe, has
no supremum, so the same nerve has not all colimits of that size. -/
theorem not_isCocomplete_succ_nerve_ordinal : ¬ IsCocomplete.{1} (nerve Ordinal.{0}) := fun h => by
  obtain ⟨b, hb⟩ := (isCocomplete_nerve_iff _).1 h Set.univ inferInstance
  exact lt_irrefl b ((Order.lt_succ b).trans_le (hb.1 (Set.mem_univ _)))

end SSet.FoundationsSanity

namespace SSet.FoundationsSanity

universe w u

open CategoryTheory Simplicial Opposite NerveColimit InfinityCat.DiscreteDiagram

/-! ### Presentable nerves of preorders, and the small set of generators

The nerve of a preorder is locally small, and its colimits are least upper bounds.  So it is
presentable exactly when small sets have least upper bounds and a small set of `κ`-compact
elements generates, every element being the least upper bound of some of them.  A preorder in
which every element lies under every other has a presentable nerve, however many elements it
has: one of them generates.  The ordinals of a universe have all small least upper bounds, and
no small set of them generates: their nerve is cocomplete and locally small and not
presentable. -/

/-- Characterisation: the nerve of a preorder is presentable exactly when every small set has a
least upper bound and, for some regular cardinal `κ`, there is a small set `S` of `κ`-compact
elements such that every element is the least upper bound of a subset of `S`. -/
theorem isPresentable_nerve_iff (P : Type u) [Preorder P] :
    IsPresentable.{w} (nerve P) ↔ (∀ S : Set P, Small.{w} S → ∃ b, IsLUB S b) ∧
      ∃ (κ : Cardinal.{w}) (S : Set P), κ.IsRegular ∧ Small.{w} S ∧
        (∀ s ∈ S, IsCardinalCompact.{w} κ (X := nerve P) (nerveEquiv.symm s)) ∧
        ∀ x : P, ∃ T ⊆ S, IsLUB T x := by
  constructor
  · rintro ⟨-, hc, -, κ, S, hκ, hS, hcomp, hgen⟩
    have := hS
    refine ⟨(isCocomplete_nerve_iff P).1 hc, κ, nerveEquiv '' S, hκ,
      @small_of_surjective _ _ hS _ Set.imageFactorization_surjective, ?_,
      fun x => ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      rw [Equiv.symm_apply_apply]
      exact hcomp s hs
    · obtain ⟨K, -, p, c, hp, hcol, hx⟩ := hgen (nerveEquiv.symm x)
      refine ⟨Set.range fun k : K _⦋0⦌ => nerveEquiv (p.app _ k), ?_, ?_⟩
      · rintro _ ⟨k, rfl⟩
        exact ⟨_, hp k, rfl⟩
      · have hl := (isColimitCocone_nerve_iff_isLUB p c).1 hcol
        rwa [hx, Equiv.apply_symm_apply] at hl
  · rintro ⟨hlub, κ, S, hκ, hS, hcomp, hgen⟩
    have := hS
    refine ⟨inferInstance, (isCocomplete_nerve_iff P).2 hlub,
      fun a b => exists_small_isWeakEquivalence_homSpace_nerve a b, κ, nerveEquiv.symm '' S, hκ,
      small_of_surjective Set.imageFactorization_surjective, ?_, fun x => ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact hcomp s hs
    · obtain ⟨T, hT, hl⟩ := hgen (nerveEquiv x)
      have hsT : Small.{w} T := small_subset hT
      obtain ⟨c, hc⟩ := exists_coconeApex_eq_of_upperBound (setDiagram T) (nerveEquiv x)
        fun k => hl.1 ((range_setDiagram T).subset ⟨k, rfl⟩)
      refine ⟨sset T, fun _ => hsT, setDiagram T, c, fun k => ?_, ?_, ?_⟩
      · rw [setDiagram_app_zero]
        exact ⟨_, hT (k : T).2, rfl⟩
      · rw [isColimitCocone_nerve_iff_isLUB, range_setDiagram, hc]
        exact hl
      · exact nerveEquiv.injective hc

/-- Example with as many vertices as one likes: the nerve of a non-empty preorder in which every
element lies under every other, a quasi-category equivalent to the point, is presentable.  Any one
element is compact and generates. -/
theorem isPresentable_nerve_of_forall_le {P : Type u} [Preorder P] [Nonempty P]
    (h : ∀ a b : P, a ≤ b) : IsPresentable.{w} (nerve P) := by
  obtain ⟨x₀⟩ := ‹Nonempty P›
  exact (isPresentable_nerve_iff P).2 ⟨fun _ _ => ⟨x₀, fun _ _ => h _ _, fun _ _ => h _ _⟩,
    Cardinal.aleph0, {x₀}, Cardinal.isRegular_aleph0, inferInstance,
    fun s _ => isCardinalCompact_nerve_of_le s (fun _ _ _ _ => h _ _) _,
    fun _ => ⟨{x₀}, subset_rfl, fun _ _ => h _ _, fun _ _ => h _ _⟩⟩

/-- Non-example: the nerve of the ordinals of the first universe is not presentable, though it is
a locally small quasi-category with all small colimits (`isCocomplete_nerve_ordinal`).  A small
set of ordinals is bounded, and the least upper bounds of its subsets lie under the bound, so no
small set generates. -/
theorem not_isPresentable_nerve_ordinal : ¬ IsPresentable.{0} (nerve Ordinal.{0}) := fun h => by
  obtain ⟨-, κ, S, -, hS, -, hgen⟩ := (isPresentable_nerve_iff _).1 h
  obtain ⟨T, hT, hl⟩ := hgen (Order.succ (sSup S))
  exact (Order.lt_succ (sSup S)).not_ge
    (hl.2 fun t ht => le_csSup Ordinal.bddAbove_of_small (hT ht))

/-- Non-example: the nerve of `ℕ` is not presentable, as the set of all natural numbers has no
least upper bound. -/
theorem not_isPresentable_nerve_nat : ¬ IsPresentable.{0} (nerve ℕ) := fun h =>
  not_isCocomplete_nerve_nat h.2.1

end SSet.FoundationsSanity

namespace SSet.FoundationsSanity

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

/-! ### Relative to the next universe: compact objects that are not least, presentable lattices

Let small mean small in the universe above that of a preorder `P`, and let `κ` be the cardinal
of the universe of `P`.  A `κ`-filtered diagram of the universe of `P` then has a cocone on its
own identity, a deformation of the diagram onto one of its vertices.  So every element of `P` is
`κ`-compact in the nerve, and the nerve is presentable exactly when every set of elements has a
least upper bound.  The nerves of `ℕ∞` and of the subsets of `ℕ` are presentable in this sense,
and the greatest element of `ℕ∞` is compact for `κ` and not for `ℵ₀`.

Compactness relative to the universe of `P` itself is treated at the end of the file. -/

section Univ

/-- Postcomposition preserves the equivalence relation generated by homotopy. -/
theorem eqvGen_postcomp {X Y K : SSet.{u}} {a b : X ⟶ Y}
    (h : Relation.EqvGen (fun a b : X ⟶ Y ↦ Nonempty (Homotopy a b)) a b) (g : Y ⟶ K) :
    Relation.EqvGen (fun a b : X ⟶ K ↦ Nonempty (Homotopy a b)) (a ≫ g) (b ≫ g) := by
  induction h with
  | rel a b hab => exact .rel _ _ (hab.map fun H => homotopyPostcomp H g)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- A map `f` with a retraction `r` such that `r ≫ f` is joined to the identity by a chain of
homotopies is a weak equivalence. -/
theorem isWeakEquivalence_of_retraction_of_eqvGen {P C : SSet.{u}} (f : P ⟶ C) (r : C ⟶ P)
    (hr : f ≫ r = 𝟙 P)
    (H : Relation.EqvGen (fun a b : C ⟶ C ↦ Nonempty (Homotopy a b)) (r ≫ f) (𝟙 C)) :
    IsWeakEquivalence f := by
  intro K _
  refine ⟨fun g => ⟨r ≫ g, ?_⟩, fun h h' hh => ?_⟩
  · rw [← Category.assoc, hr, Category.id_comp]
    exact .refl _
  · have e : ∀ k : C ⟶ K, Relation.EqvGen (fun a b : C ⟶ K ↦ Nonempty (Homotopy a b))
        (r ≫ f ≫ k) k := fun k => by
      have := eqvGen_postcomp H k
      rwa [Category.assoc, Category.id_comp] at this
    exact .trans _ _ _ (.symm _ _ (e h)) (.trans _ _ _ (eqvGen_precomp r hh) (e h'))

variable {K : SSet.{u}} (G : Δ[1] ⊗ K ⟶ K)

/-- `(a, (s, k), t) ↦ (a, (s, G (min(s, t), k)))`. -/
noncomputable def slideMap :
    ((Δ[0] : SSet.{u}) ⊗ (Δ[1] ⊗ K)) ⊗ Δ[1] ⟶ Δ[0] ⊗ (Δ[1] ⊗ K) :=
  lift (fst _ Δ[1] ≫ fst Δ[0] (Δ[1] ⊗ K))
    (lift (fst _ Δ[1] ≫ snd Δ[0] (Δ[1] ⊗ K) ≫ fst Δ[1] K)
      (lift (lift (fst _ Δ[1] ≫ snd Δ[0] (Δ[1] ⊗ K) ≫ fst Δ[1] K) (snd _ Δ[1]) ≫ minMap)
        (fst _ Δ[1] ≫ snd Δ[0] (Δ[1] ⊗ K) ≫ snd Δ[1] K) ≫ G))

/-- `(a, (s, k), t) ↦ (a, (min(s, t), G (s, k)))`. -/
noncomputable def dropMap :
    ((Δ[0] : SSet.{u}) ⊗ (Δ[1] ⊗ K)) ⊗ Δ[1] ⟶ Δ[0] ⊗ (Δ[1] ⊗ K) :=
  lift (fst _ Δ[1] ≫ fst Δ[0] (Δ[1] ⊗ K))
    (lift (lift (fst _ Δ[1] ≫ snd Δ[0] (Δ[1] ⊗ K) ≫ fst Δ[1] K) (snd _ Δ[1]) ≫ minMap)
      (fst _ Δ[1] ≫ snd Δ[0] (Δ[1] ⊗ K) ≫ G))

/-- `(a, (s, k)) ↦ (a, (s, G (s, k)))`. -/
noncomputable def midMap : (Δ[0] : SSet.{u}) ⊗ (Δ[1] ⊗ K) ⟶ Δ[0] ⊗ (Δ[1] ⊗ K) :=
  lift (fst Δ[0] (Δ[1] ⊗ K))
    (lift (snd Δ[0] (Δ[1] ⊗ K) ≫ fst Δ[1] K) (snd Δ[0] (Δ[1] ⊗ K) ≫ G))

theorem ι₀_slideMap (h0 : lift (const (v 0)) (𝟙 K) ≫ G = 𝟙 K) :
    ι₀ ≫ slideMap G = 𝟙 _ := by
  have e : ι₀ ≫ lift (fst _ Δ[1] ≫ snd Δ[0] (Δ[1] ⊗ K) ≫ fst Δ[1] K) (snd _ Δ[1]) =
      (snd Δ[0] (Δ[1] ⊗ K) ≫ fst Δ[1] K) ≫ (ι₀ : (Δ[1] : SSet.{u}) ⟶ _) :=
    CartesianMonoidalCategory.hom_ext _ _ rfl rfl
  have e' : lift (const (v 0)) (snd Δ[0] (Δ[1] ⊗ K) ≫ snd Δ[1] K) =
      (snd Δ[0] (Δ[1] ⊗ K) ≫ snd Δ[1] K) ≫ lift (const (v 0)) (𝟙 K) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  refine CartesianMonoidalCategory.hom_ext _ _ rfl
    (CartesianMonoidalCategory.hom_ext _ _ rfl ?_)
  simp only [slideMap, Category.assoc, lift_snd]
  rw [← Category.assoc ι₀, CartesianMonoidalCategory.comp_lift, reassoc_of% e, ι₀_minMap,
    comp_const]
  erw [e']
  rw [Category.assoc, h0, Category.comp_id, Category.id_comp]

theorem ι₁_slideMap : ι₁ ≫ slideMap G = midMap G := by
  have e : ι₁ ≫ lift (fst _ Δ[1] ≫ snd Δ[0] (Δ[1] ⊗ K) ≫ fst Δ[1] K) (snd _ Δ[1]) =
      (snd Δ[0] (Δ[1] ⊗ K) ≫ fst Δ[1] K) ≫ (ι₁ : (Δ[1] : SSet.{u}) ⟶ _) :=
    CartesianMonoidalCategory.hom_ext _ _ rfl rfl
  refine CartesianMonoidalCategory.hom_ext _ _ rfl
    (CartesianMonoidalCategory.hom_ext _ _ rfl ?_)
  simp only [slideMap, midMap, Category.assoc, lift_snd]
  rw [← Category.assoc ι₁, CartesianMonoidalCategory.comp_lift, reassoc_of% e, ι₁_minMap,
    Category.comp_id]
  exact congrArg (· ≫ G) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))

theorem ι₀_dropMap :
    ι₀ ≫ dropMap G = (Δ[0] ◁ G) ≫ (Δ[0] ◁ lift (const (v 0)) (𝟙 K)) := by
  have e : ι₀ ≫ lift (fst _ Δ[1] ≫ snd Δ[0] (Δ[1] ⊗ K) ≫ fst Δ[1] K) (snd _ Δ[1]) =
      (snd Δ[0] (Δ[1] ⊗ K) ≫ fst Δ[1] K) ≫ (ι₀ : (Δ[1] : SSet.{u}) ⟶ _) :=
    CartesianMonoidalCategory.hom_ext _ _ rfl rfl
  refine CartesianMonoidalCategory.hom_ext _ _ rfl
    (CartesianMonoidalCategory.hom_ext _ _ ?_ rfl)
  simp only [dropMap, Category.assoc, lift_snd, lift_fst, reassoc_of% e, ι₀_minMap, comp_const]
  rfl

theorem ι₁_dropMap : ι₁ ≫ dropMap G = midMap G := by
  have e : ι₁ ≫ lift (fst _ Δ[1] ≫ snd Δ[0] (Δ[1] ⊗ K) ≫ fst Δ[1] K) (snd _ Δ[1]) =
      (snd Δ[0] (Δ[1] ⊗ K) ≫ fst Δ[1] K) ≫ (ι₁ : (Δ[1] : SSet.{u}) ⟶ _) :=
    CartesianMonoidalCategory.hom_ext _ _ rfl rfl
  refine CartesianMonoidalCategory.hom_ext _ _ rfl
    (CartesianMonoidalCategory.hom_ext _ _ ?_ rfl)
  simp only [dropMap, midMap, Category.assoc, lift_snd, lift_fst, reassoc_of% e, ι₁_minMap,
    Category.comp_id]


variable {P : Type u} [Preorder P]

/-- Let `G : Δ¹ × K ⟶ K` restrict to the identity over the vertex `0`, and let `q : Δ¹ × K ⟶ N(P)`
satisfy `q z ≤ q (0, G z)` at all vertices.  Then the inclusion of the fibre over `{0} × K` into
the comma object `x ↓ q` is a weak equivalence: `(s, k) ↦ (0, G (s, k))` retracts the comma object
onto the fibre, and is joined to the identity through `(s, k) ↦ (s, G (s, k))`. -/
theorem isWeakEquivalence_fibre_nerve_of_deformation (x : P) (q : Δ[1] ⊗ K ⟶ nerve P)
    (h0 : lift (const (v 0)) (𝟙 K) ≫ G = 𝟙 K)
    (hG : ∀ z : (Δ[1] ⊗ K : SSet.{u}) _⦋0⦌,
      nerveEquiv (q.app _ z) ≤ nerveEquiv (q.app _ (v 0, G.app _ z))) :
    IsWeakEquivalence (pullback.fst (comma.toProd (const (X := Δ[0]) (nerveEquiv.symm x)) q)
      (Δ[0] ◁ lift (const (v 0)) (𝟙 K))) := by
  set cx : (Δ[0] : SSet.{u}) ⟶ nerve P := const (nerveEquiv.symm x)
  set T := comma.toProd cx q
  set j : (Δ[0] : SSet.{u}) ⊗ K ⟶ Δ[0] ⊗ (Δ[1] ⊗ K) := Δ[0] ◁ lift (const (v 0)) (𝟙 K) with hj
  have : Mono (lift ((nerve P).evVertex 0) ((nerve P).evVertex 1)) :=
    CommaNerve.mono_lift_evVertex (NerveLimit.vertexSeparated_nerve P)
  have hmono : Mono T := by dsimp only [T, comma.toProd, comma]; infer_instance
  have hconst : ∀ e : (Δ[0] : SSet.{u}) _⦋0⦌, nerveEquiv (cx.app _ e) = x := fun e =>
    (congrArg nerveEquiv (InitialVertex.const_app_zero (Y := nerve P) (nerveEquiv.symm x) e)).trans
      (Equiv.apply_symm_apply _ _)
  have hw : ∀ w : (comma cx q) _⦋0⦌, x ≤ nerveEquiv (q.app _ (T.app _ w).2) := fun w =>
    (hconst _).symm.trans_le (CommaNerve.le_of_comma_vertex cx q w)
  have hle : ∀ {W : SSet.{u}} (b : W ⟶ Δ[0] ⊗ (Δ[1] ⊗ K)),
      (∀ t : W _⦋0⦌, x ≤ nerveEquiv (q.app _ (b.app _ t).2)) →
      ∀ t : W _⦋0⦌, nerveEquiv ((b ≫ fst _ _ ≫ cx).app _ t) ≤
        nerveEquiv ((b ≫ snd _ _ ≫ q).app _ t) :=
    fun b h t => le_of_eq_of_le (show nerveEquiv ((b ≫ fst _ _ ≫ cx).app _ t) = x from
      hconst (b.app _ t).1) (h t)
  have hjr : j ≫ (Δ[0] ◁ G) = 𝟙 _ := by
    rw [hj, ← MonoidalCategory.whiskerLeft_comp, h0, MonoidalCategory.whiskerLeft_id]
  have hι : ∀ (i : Fin 2) (w : (comma cx q) _⦋0⦌), ((lift (𝟙 _) (const (v i)) :
      comma cx q ⟶ comma cx q ⊗ Δ[1]).app _ w) = (w, v i) := fun i w =>
    Prod.ext rfl (show (const (v i) : comma cx q ⟶ Δ[1]).app _ w = v i from
      InitialVertex.const_app_zero _ _)
  -- the retraction
  have hv : ∀ y : (Δ[0] ⊗ (Δ[1] ⊗ K) : SSet.{u}) _⦋0⦌,
      (((Δ[0] ◁ G) ≫ j).app _ y).2 = (v 0, G.app _ y.2) := fun y =>
    Prod.ext (show (const (v 0) : K ⟶ Δ[1]).app _ (G.app _ y.2) = v 0 from
      InitialVertex.const_app_zero _ _) rfl
  have hr_le : ∀ w : (comma cx q) _⦋0⦌,
      x ≤ nerveEquiv (q.app _ ((T ≫ (Δ[0] ◁ G) ≫ j).app _ w).2) := fun w =>
    ((hw w).trans (hG _)).trans_eq (congrArg (fun y => nerveEquiv (q.app _ y))
      (hv (T.app _ w)).symm)
  let ρ : comma cx q ⟶ comma cx q := CommaNerve.commaLift cx q (T ≫ (Δ[0] ◁ G) ≫ j) (hle _ hr_le)
  have hρ : ρ ≫ T = T ≫ (Δ[0] ◁ G) ≫ j := CommaNerve.commaLift_toProd _ _ _ _
  let r : comma cx q ⟶ pullback T j := pullback.lift ρ (T ≫ (Δ[0] ◁ G)) (by
    rw [hρ, Category.assoc])
  have hfr : pullback.fst T j ≫ r = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp, ← cancel_mono T, Category.assoc, hρ,
        pullback.condition_assoc, reassoc_of% hjr, pullback.condition]
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp, pullback.condition_assoc, hjr,
        Category.comp_id]
  have hrf : r ≫ pullback.fst T j = ρ := pullback.lift_fst _ _ _
  -- the slide
  have hb₁0 : (ι₀ : comma cx q ⟶ _) ≫ (T ▷ Δ[1]) ≫ slideMap G = T := by
    rw [← Category.assoc, show (ι₀ : comma cx q ⟶ _) ≫ (T ▷ Δ[1]) = T ≫ ι₀ from
      CartesianMonoidalCategory.hom_ext _ _ rfl rfl, Category.assoc, ι₀_slideMap G h0,
      Category.comp_id]
  have hb₁1 : (ι₁ : comma cx q ⟶ _) ≫ (T ▷ Δ[1]) ≫ slideMap G = T ≫ midMap G := by
    rw [← Category.assoc, show (ι₁ : comma cx q ⟶ _) ≫ (T ▷ Δ[1]) = T ≫ ι₁ from
      CartesianMonoidalCategory.hom_ext _ _ rfl rfl, Category.assoc, ι₁_slideMap G]
  have hs : ∀ t : (comma cx q ⊗ Δ[1] : SSet.{u}) _⦋0⦌,
      x ≤ nerveEquiv (q.app _ (((T ▷ Δ[1]) ≫ slideMap G).app _ t).2) := by
    have h0' : ∀ w : (comma cx q) _⦋0⦌, nerveEquiv (q.app _
        (((T ▷ Δ[1]) ≫ slideMap G).app _ (w, v 0)).2) = nerveEquiv (q.app _ (T.app _ w).2) :=
      fun w => (congrArg (fun y => nerveEquiv (q.app _
        (((T ▷ Δ[1]) ≫ slideMap G).app _ y).2)) (hι 0 w)).symm.trans
          (congrArg (fun χ : comma cx q ⟶ Δ[0] ⊗ (Δ[1] ⊗ K) => nerveEquiv (q.app _
            (χ.app (Opposite.op ⦋0⦌) w).2)) hb₁0)
    have h01 : ∀ w : (comma cx q) _⦋0⦌, nerveEquiv (q.app _
        (((T ▷ Δ[1]) ≫ slideMap G).app _ (w, v 0)).2) ≤ nerveEquiv (q.app _
        (((T ▷ Δ[1]) ≫ slideMap G).app _ (w, v 1)).2) := fun w => by
      have h := nerve_app_zero_le_app_one (lift (const w) (𝟙 (Δ[1] : SSet.{u})) ≫
        (T ▷ Δ[1]) ≫ slideMap G ≫ snd _ _ ≫ q)
      have e : ∀ i : Fin 2, (lift (const w) (𝟙 (Δ[1] : SSet.{u})) :
          Δ[1] ⟶ comma cx q ⊗ Δ[1]).app _ (v i) = (w, v i) := fun i =>
        Prod.ext (show (const w : (Δ[1] : SSet.{u}) ⟶ comma cx q).app _ (v i) = w from
          InitialVertex.const_app_zero _ _) rfl
      exact ((congrArg (fun y => nerveEquiv (q.app _
        (((T ▷ Δ[1]) ≫ slideMap G).app _ y).2)) (e 0)).symm.trans_le h).trans_eq
          (congrArg (fun y => nerveEquiv (q.app _
            (((T ▷ Δ[1]) ≫ slideMap G).app _ y).2)) (e 1))
    rintro ⟨w, s⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
    fin_cases i
    · exact (hw w).trans_eq (h0' w).symm
    · exact ((hw w).trans_eq (h0' w).symm).trans (h01 w)
  let Φ₁ : comma cx q ⊗ Δ[1] ⟶ comma cx q :=
    CommaNerve.commaLift cx q ((T ▷ Δ[1]) ≫ slideMap G) (hle _ hs)
  have hΦ₁ : Φ₁ ≫ T = (T ▷ Δ[1]) ≫ slideMap G := CommaNerve.commaLift_toProd _ _ _ _
  have hΦ₁0 : ι₀ ≫ Φ₁ = 𝟙 _ := by
    rw [← cancel_mono T, Category.assoc, hΦ₁, hb₁0, Category.id_comp]
  have hΦ₁1 : (ι₁ ≫ Φ₁) ≫ T = T ≫ midMap G := by
    rw [Category.assoc, hΦ₁, hb₁1]
  -- the drop
  have hb₂0 : (ι₀ : comma cx q ⟶ _) ≫ (T ▷ Δ[1]) ≫ dropMap G = T ≫ (Δ[0] ◁ G) ≫ j := by
    rw [← Category.assoc, show (ι₀ : comma cx q ⟶ _) ≫ (T ▷ Δ[1]) = T ≫ ι₀ from
      CartesianMonoidalCategory.hom_ext _ _ rfl rfl, Category.assoc, ι₀_dropMap G]
  have hb₂1 : (ι₁ : comma cx q ⟶ _) ≫ (T ▷ Δ[1]) ≫ dropMap G = T ≫ midMap G := by
    rw [← Category.assoc, show (ι₁ : comma cx q ⟶ _) ≫ (T ▷ Δ[1]) = T ≫ ι₁ from
      CartesianMonoidalCategory.hom_ext _ _ rfl rfl, Category.assoc, ι₁_dropMap G]
  have hd : ∀ t : (comma cx q ⊗ Δ[1] : SSet.{u}) _⦋0⦌,
      x ≤ nerveEquiv (q.app _ (((T ▷ Δ[1]) ≫ dropMap G).app _ t).2) := by
    rintro ⟨w, s⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
    fin_cases i
    · exact (hr_le w).trans_eq ((congrArg (fun χ : comma cx q ⟶ Δ[0] ⊗ (Δ[1] ⊗ K) =>
        nerveEquiv (q.app _ (χ.app (Opposite.op ⦋0⦌) w).2)) hb₂0).symm.trans
          (congrArg (fun y => nerveEquiv (q.app _
            (((T ▷ Δ[1]) ≫ dropMap G).app _ y).2)) (hι 0 w)))
    · exact (hs (w, v 1)).trans_eq ((congrArg (fun y => nerveEquiv (q.app _
        (((T ▷ Δ[1]) ≫ slideMap G).app _ y).2)) (hι 1 w)).symm.trans
          ((congrArg (fun χ : comma cx q ⟶ Δ[0] ⊗ (Δ[1] ⊗ K) =>
            nerveEquiv (q.app _ (χ.app (Opposite.op ⦋0⦌) w).2)) (hb₁1.trans hb₂1.symm)).trans
              (congrArg (fun y => nerveEquiv (q.app _
                (((T ▷ Δ[1]) ≫ dropMap G).app _ y).2)) (hι 1 w))))
  let Φ₂ : comma cx q ⊗ Δ[1] ⟶ comma cx q :=
    CommaNerve.commaLift cx q ((T ▷ Δ[1]) ≫ dropMap G) (hle _ hd)
  have hΦ₂ : Φ₂ ≫ T = (T ▷ Δ[1]) ≫ dropMap G := CommaNerve.commaLift_toProd _ _ _ _
  have hΦ₂0 : ι₀ ≫ Φ₂ = ρ := by
    rw [← cancel_mono T, Category.assoc, hΦ₂, hb₂0, hρ]
  have hΦ₂1 : ι₁ ≫ Φ₂ = ι₁ ≫ Φ₁ := by
    rw [← cancel_mono T, Category.assoc, hΦ₂, hb₂1, hΦ₁1]
  refine isWeakEquivalence_of_retraction_of_eqvGen _ r hfr ?_
  rw [hrf]
  exact .trans _ _ _
    (.rel _ _ ⟨RelativeMorphism.Homotopy.mk Φ₂ hΦ₂0 hΦ₂1 (by
      ext k ⟨⟨x, hx⟩, _⟩; exact False.elim hx)⟩)
    (.symm _ _ (.rel _ _ ⟨RelativeMorphism.Homotopy.mk Φ₁ hΦ₁0 rfl (by
      ext k ⟨⟨x, hx⟩, _⟩; exact False.elim hx)⟩))


/-- Relative to the next universe, every element of a preorder is compact in its nerve for the
cardinal `κ` of the universe of the preorder.  A `κ`-filtered diagram `K` of that universe has a
cocone on its own identity, which is a deformation of `K` onto a vertex `a`; the colimit of a
diagram `p` on `K` is then `p a`, and the deformation retracts the comma object of `x` over the
legs onto its fibre over `{0} × K`. -/
theorem isCardinalCompact_univ_nerve {P : Type u} [Preorder P] (x : P) :
    IsCardinalCompact.{u + 1} Cardinal.univ.{u, u + 1} (X := nerve P) (nerveEquiv.symm x) := by
  intro K _ p c hfil hcol
  obtain ⟨d⟩ := hfil.2 K (𝟙 K) (by
    rw [Cardinal.lift_univ]
    exact Cardinal.lift_lt_univ' _)
  have hle : ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ≤ nerveEquiv (p.app _ (coconeApex d)) := by
    intro k
    have h := nerve_app_zero_le_app_one (lift (𝟙 (Δ[1] : SSet.{u})) (const k) ≫
      coconeHomotopy d ≫ p)
    have e : ∀ i : Fin 2, (lift (𝟙 (Δ[1] : SSet.{u})) (const k) : Δ[1] ⟶ Δ[1] ⊗ K).app _ (v i) =
        (v i, k) := fun i =>
      Prod.ext rfl (show (const k : (Δ[1] : SSet.{u}) ⟶ K).app _ (v i) = k from
        InitialVertex.const_app_zero _ _)
    exact ((congrArg (fun y => nerveEquiv (p.app _ y)) ((congrArg (fun y =>
      (coconeHomotopy d).app (Opposite.op ⦋0⦌) y) (e 0)).trans
        (coconeHomotopy_app_zero d k))).symm.trans_le h).trans_eq
          (congrArg (fun y => nerveEquiv (p.app _ y)) ((congrArg (fun y =>
            (coconeHomotopy d).app (Opposite.op ⦋0⦌) y) (e 1)).trans (coconeHomotopy_app_one d k)))
  have hl := (isColimitCocone_nerve_iff_isLUB p c).1 hcol
  refine isWeakEquivalence_fibre_nerve_of_deformation (coconeHomotopy d) x (coconeHomotopy c)
    (coconeHomotopy_zero d) ?_
  rintro ⟨t, k⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  fin_cases i
  · exact le_of_eq (congrArg (fun y => nerveEquiv ((coconeHomotopy c).app (Opposite.op ⦋0⦌)
      (v 0, y))) (coconeHomotopy_app_zero d k).symm)
  · refine (congrArg nerveEquiv (coconeHomotopy_app_one c k)).trans_le
      (((hl.2 (by rintro _ ⟨k', rfl⟩; exact hle k')).trans_eq
        (congrArg nerveEquiv (coconeHomotopy_app_zero c (coconeApex d)).symm)).trans_eq
          (congrArg (fun y => nerveEquiv ((coconeHomotopy c).app (Opposite.op ⦋0⦌) (v 0, y)))
            (coconeHomotopy_app_one d k).symm))


/-- Example of a compact vertex that is not a least element, and of the role of the cardinal:
relative to the second universe, the greatest element of `ℕ∞` is compact in the nerve for the
cardinal of the first universe, and is not `ℵ₀`-compact. -/
theorem isCardinalCompact_univ_and_not_aleph0_nerve_enat_top :
    IsCardinalCompact.{1} Cardinal.univ.{0, 1} (X := nerve ℕ∞) (nerveEquiv.symm ⊤) ∧
      ¬ IsCardinalCompact.{1} Cardinal.aleph0 (X := nerve ℕ∞) (nerveEquiv.symm ⊤) := by
  refine ⟨isCardinalCompact_univ_nerve ⊤, fun hcomp => ?_⟩
  let p : nerve ℕ ⟶ nerve ℕ∞ :=
    nerveMap (Monotone.functor (f := fun n : ℕ => (n : ℕ∞)) Nat.mono_cast)
  have hp : ∀ k : (nerve ℕ) _⦋0⦌, nerveEquiv (p.app _ k) = ((nerveEquiv k : ℕ) : ℕ∞) :=
    fun _ => rfl
  obtain ⟨c, hc⟩ := exists_coconeApex_eq_of_upperBound p ⊤ fun _ => le_top
  have hcol : IsColimitCocone c := by
    rw [isColimitCocone_nerve_iff_isLUB, hc]
    refine ⟨fun _ _ => le_top, fun b hb => top_le_iff.2 (ENat.eq_top_iff_forall_ge.2 fun m => ?_)⟩
    exact hb ⟨nerveEquiv.symm m, (hp _).trans (congrArg _ (Equiv.apply_symm_apply _ _))⟩
  obtain ⟨k, hk⟩ := exists_le_app_of_isCardinalCompact hcomp (fun _ => inferInstance)
    isCardinalFiltered_aleph0_nerve_nat hcol (nerveEquiv.symm 0) hc.ge
  exact ENat.natCast_ne_top _ (top_le_iff.1 (hk.trans_eq (hp k)))

/-- Characterisation relative to the next universe: the nerve of a preorder is presentable,
small meaning small in the universe above that of the preorder, exactly when every set of
elements has a least upper bound.  The cardinal of the universe of the preorder serves, and
every element is compact for it. -/
theorem isPresentable_succ_nerve_iff (P : Type u) [Preorder P] :
    IsPresentable.{u + 1} (nerve P) ↔ ∀ S : Set P, ∃ b, IsLUB S b := by
  constructor
  · intro h S
    exact ((isPresentable_nerve_iff P).1 h).1 S inferInstance
  · intro h
    exact (isPresentable_nerve_iff P).2 ⟨fun S _ => h S, Cardinal.univ.{u, u + 1}, Set.univ,
      Cardinal.IsInaccessible.univ.isRegular, inferInstance,
      fun s _ => isCardinalCompact_univ_nerve s,
      fun x => ⟨{x}, Set.subset_univ _, isLUB_singleton⟩⟩

/-- Examples that are not equivalent to the point: relative to the second universe, the nerves
of `ℕ∞` and of the lattice of subsets of `ℕ` are presentable. -/
theorem isPresentable_succ_nerve_enat_and_set_nat :
    IsPresentable.{1} (nerve ℕ∞) ∧ IsPresentable.{1} (nerve (Set ℕ)) :=
  ⟨(isPresentable_succ_nerve_iff _).2 fun S => ⟨sSup S, isLUB_sSup S⟩,
    (isPresentable_succ_nerve_iff _).2 fun S => ⟨sSup S, isLUB_sSup S⟩⟩

/-- Non-example relative to the second universe: the nerve of `ℕ` is not presentable. -/
theorem not_isPresentable_succ_nerve_nat : ¬ IsPresentable.{1} (nerve ℕ) := fun h => by
  obtain ⟨b, hb⟩ := (isPresentable_succ_nerve_iff ℕ).1 h Set.univ
  exact Nat.not_succ_le_self b (hb.1 (Set.mem_univ (b + 1)))

end Univ

end SSet.FoundationsSanity

namespace SSet.FoundationsSanity

universe w v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Cardinal Opposite NerveColimit InfinityCat.DiscreteDiagram

/-! ### Filtered quasi-categories are weakly contractible, and compact objects

In a `κ`-filtered quasi-category, for `κ` infinite, a finite diagram has a cocone, a homotopy to
a constant map.  So the quasi-category is weakly contractible.  In the nerve of a category an
object `x` is therefore compact as soon as every morphism from `x` to the colimit of a filtered
diagram factors through a member and two factorisations become equal further out: the
elementary form of `Hom(x, -)` preserving filtered colimits.  In the nerve of a partial order
the `ℵ₀`-compact objects are exactly the compact elements, and in the nerve of the category of
types the finite types are `ℵ₀`-compact.
-/

section FilteredContractible

/-- In a `κ`-filtered quasi-category, `κ` infinite, a finite diagram is homotopic to a constant
map. -/
theorem exists_nullhomotopy_of_isCardinalFiltered {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ) {K : SSet.{u}}
    (hK : IsCardinalFiltered.{w} κ K) (S : SSet.{u}) [S.Finite] (s : S ⟶ K) :
    ∃ (a : K _⦋0⦌) (H : S ⊗ Δ[1] ⟶ K), ι₀ ≫ H = s ∧ ι₁ ≫ H = const a := by
  have hg : Function.Surjective fun t : S.N =>
      (⟨t.dim, t.simplex, t.nonDegenerate⟩ : Σ n : ℕ, S.nonDegenerate n) :=
    fun x => ⟨SSet.N.mk x.2.1 x.2.2, rfl⟩
  have := Finite.of_surjective _ hg
  obtain ⟨c⟩ := hK.2 S s (lt_of_lt_of_le
    (Cardinal.lift_lt_aleph0.2 (Cardinal.lt_aleph0_of_finite _))
    (Cardinal.aleph0_le_lift.2 hκ))
  have e : ∀ i : Fin 2, (lift (𝟙 S) (const (stdSimplex.obj₀Equiv.symm i)) : S ⟶ S ⊗ Δ[1]) ≫
      (β_ _ _).hom = lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 S) := fun i =>
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  refine ⟨coconeApex c, (β_ _ _).hom ≫ coconeHomotopy c, ?_, ?_⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ coconeHomotopy c) (e 0)).trans
      (coconeHomotopy_zero c))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ coconeHomotopy c) (e 1)).trans
      (coconeHomotopy_one c))

/-- A `κ`-filtered quasi-category, `κ` infinite, is weakly contractible (HTT 5.3.1.18).  For
`κ = 1` only the empty diagram need have a cocone, and two points qualify. -/
theorem isContractible_of_isCardinalFiltered {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ) {K : SSet.{u}}
    (hK : IsCardinalFiltered.{w} κ K) : IsContractible K :=
  isContractible_of_finite_nullhomotopic fun S _ s =>
    exists_nullhomotopy_of_isCardinalFiltered hκ hK S s

/-- The boundary of `Δ[1]`, two points, is not `ℵ₀`-filtered: it is not weakly contractible. -/
theorem not_isCardinalFiltered_boundary_one :
    ¬ IsCardinalFiltered.{w} ℵ₀ ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) := fun h =>
  CofinalitySanity.not_isContractible_boundary_one
    (isContractible_of_isCardinalFiltered le_rfl h)

/-- The horn `Λ[3, 3]` is no quasi-category: the edges `0 ⟶ 1 ⟶ 2` lie in it, and the only
triangle that fills them, the face opposite to the vertex `3`, is missing. -/
theorem not_quasicategory_horn_three_three : ¬ (Λ[3, 3] : SSet.{u}).Quasicategory := by
  intro _
  have h : stdSimplex.δ (0 : Fin 2) ≫
        yonedaEquiv.symm (horn.edge₃.{u} 3 3 0 1 (by decide) le_rfl) =
      stdSimplex.δ (1 : Fin 2) ≫
        yonedaEquiv.symm (horn.edge₃ 3 3 1 2 (by decide) le_rfl) := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm]
    congr 1
    refine Subtype.ext (stdSimplex.ext _ _ fun i => ?_)
    fin_cases i
    rfl
  obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling (by decide) (by decide)
    (horn₂₁.isPushout.desc _ _ h)
  have σ₂ : (Λ[3, 3] : SSet.{u}).δ 2 (yonedaEquiv σ) = horn.edge₃ 3 3 0 1 (by decide) le_rfl := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι_assoc (1 : Fin 3) 2 (by simp), ← hσ]
    exact yonedaEquiv.symm.injective
      ((yonedaEquiv.symm_apply_apply _).trans (horn₂₁.isPushout.inl_desc _ _ h))
  have σ₀ : (Λ[3, 3] : SSet.{u}).δ 0 (yonedaEquiv σ) = horn.edge₃ 3 3 1 2 (by decide) le_rfl := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι_assoc (1 : Fin 3) 0 (by simp), ← hσ]
    exact yonedaEquiv.symm.injective
      ((yonedaEquiv.symm_apply_apply _).trans (horn₂₁.isPushout.inr_desc _ _ h))
  refine (yonedaEquiv σ).2 (Set.eq_univ_of_forall fun j => ?_)
  fin_cases j
  · exact .inl ⟨0, congrArg (fun s => stdSimplex.asOrderHom s.1 0) σ₂⟩
  · exact .inl ⟨1, congrArg (fun s => stdSimplex.asOrderHom s.1 1) σ₂⟩
  · exact .inl ⟨2, congrArg (fun s => stdSimplex.asOrderHom s.1 1) σ₀⟩
  · exact .inr rfl

/-- Non-instance: the horn `Λ[3, 3]` is not `ℵ₀`-filtered.  It contracts to its vertex `3`, so that
every diagram in it has a cocone, but it is no quasi-category. -/
theorem not_isCardinalFiltered_horn : ¬ IsCardinalFiltered.{w} ℵ₀ (Λ[3, 3] : SSet.{u}) :=
  fun h => not_quasicategory_horn_three_three h.1

end FilteredContractible

section CompactNerveCat

variable {D : Type (max u v)} [Category.{v} D]

/-- The legs map of a cocone is the cylinder of the cocone with the factors in the other
order. -/
theorem coconeHomotopy_eq_coconeCylinder {K X : SSet.{u}} {p : K ⟶ X}
    (c : (coconeSpace p) _⦋0⦌) : coconeHomotopy c = (β_ _ _).hom ≫ coconeCylinder c := by
  rw [coconeHomotopy_eq_uncurry, coconeCylinder, ← Category.assoc]
  congr 1

/-- In the nerve of a category, `x` is `κ`-compact, `κ` infinite, as soon as for every colimit
cocone on a small `κ`-filtered diagram, with legs `α` and apex `a`, every morphism `x ⟶ a`
factors through a leg and two factorisations through one leg become equal along an edge. -/
theorem isCardinalCompact_nerve_of_factor (x : D) {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ)
    (H : ∀ (K : SSet.{max u v}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ nerve D)
      (c : (coconeSpace p) _⦋0⦌), IsCardinalFiltered.{w} κ K → IsColimitCocone c →
      ∀ (a : D) (α : ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ⟶ a),
        coconeApex c = nerveEquiv.symm a →
        (∀ k, (coconeCylinder c).app _ ((K.σ 0 k, yonedaEquiv (𝟙 (Δ[1] : SSet.{max u v}))) :
          (K ⊗ Δ[1]) _⦋1⦌) = ComposableArrows.mk₁ (α k)) →
        (∀ {k k' : K _⦋0⦌} (e : Edge k k'), nerve.homEquiv (e.map p) ≫ α k' = α k) →
        (∀ f : x ⟶ a, ∃ (k : K _⦋0⦌) (g : x ⟶ nerveEquiv (p.app _ k)), g ≫ α k = f) ∧
        ∀ (k : K _⦋0⦌) (g g' : x ⟶ nerveEquiv (p.app _ k)), g ≫ α k = g' ≫ α k →
          ∃ (k' : K _⦋0⦌) (e : Edge k k'),
            g ≫ nerve.homEquiv (e.map p) = g' ≫ nerve.homEquiv (e.map p)) :
    IsCardinalCompact.{w} κ (X := nerve D) (nerveEquiv.symm x) := by
  intro K hsmall p c hfil hcol
  obtain ⟨a, α, ha, hα, hcomp⟩ := InfinityCat.exists_legs_of_cocone (coconeCylinder c)
    (ι₀_coconeCylinder c) (coconeApex c) (ι₁_coconeCylinder c)
  obtain ⟨hs, hi⟩ := H K hsmall p c hfil hcol a α ha hα hcomp
  refine CommaNerveCat.isWeakEquivalence_fst x (coconeHomotopy c)
    ((coconeHomotopy_one c).trans (congrArg const ha))
    (exists_nullhomotopy_of_isCardinalFiltered hκ hfil) p (coconeHomotopy_zero c) α
    (fun k => ?_) hs hi
  rw [coconeHomotopy_eq_coconeCylinder]
  exact hα k

end CompactNerveCat

section CompactOrder

/-- In the nerve of a preorder and for `κ` infinite, `x` is `κ`-compact exactly when `x` lies
under a member of every small `κ`-filtered diagram under whose colimit it lies. -/
theorem isCardinalCompact_nerve_iff {P : Type u} [Preorder P] (x : P) {κ : Cardinal.{w}}
    (hκ : ℵ₀ ≤ κ) :
    IsCardinalCompact.{w} κ (X := nerve P) (nerveEquiv.symm x) ↔
      ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ nerve P)
        (c : (coconeSpace p) _⦋0⦌), IsCardinalFiltered.{w} κ K → IsColimitCocone c →
        x ≤ nerveEquiv (coconeApex c) → ∃ k : K _⦋0⦌, x ≤ nerveEquiv (p.app _ k) := by
  constructor
  · intro hx K hK p c hfil hcol hle
    obtain ⟨k₀, -⟩ := exists_nullhomotopy_of_isCardinalFiltered hκ hfil
      emptySSet.{u} (SSet.fromOfIsEmptyVertices inferInstance K)
    exact exists_le_app_of_isCardinalCompact hx hK hfil hcol k₀ hle
  · intro H
    refine isCardinalCompact_nerve_of_factor.{w, u, u} x hκ
      fun K hK p c hfil hcol a α ha _ _ => ⟨fun f => ?_, fun k g g' _ =>
        ⟨k, Edge.id k, congrArg (· ≫ _) (Subsingleton.elim g g')⟩⟩
    obtain ⟨k, hk⟩ := H K hK p c hfil hcol
      ((leOfHom f).trans_eq (((congrArg nerveEquiv ha).trans (Equiv.apply_symm_apply _ _)).symm))
    exact ⟨k, homOfLE hk, Subsingleton.elim _ _⟩

/-- In the nerve of a partial order the `ℵ₀`-compact objects, relative to the universe of the
order, are exactly the compact elements: those under a member of every non-empty directed set
under whose least upper bound they lie. -/
theorem isCardinalCompact_aleph0_nerve_iff {P : Type u} [PartialOrder P] (x : P) :
    IsCardinalCompact.{u} ℵ₀ (X := nerve P) (nerveEquiv.symm x) ↔ IsCompactElement x := by
  rw [isCardinalCompact_nerve_iff x le_rfl]
  constructor
  · intro h s l hne hdir hl hle
    have := hne.to_subtype
    let p : nerve s ⟶ nerve P :=
      nerveMap (Monotone.functor (f := fun t : s => (t : P)) fun _ _ h => h)
    have hp : ∀ k : (nerve s) _⦋0⦌, nerveEquiv (p.app _ k) = ((nerveEquiv k : s) : P) :=
      fun _ => rfl
    have hr : (Set.range fun k : (nerve s) _⦋0⦌ => nerveEquiv (p.app _ k)) = s := by
      ext y
      constructor
      · rintro ⟨k, rfl⟩
        exact (nerveEquiv k : s).2
      · intro hy
        exact ⟨nerveEquiv.symm ⟨y, hy⟩, (hp _).trans
          (congrArg Subtype.val (Equiv.apply_symm_apply _ _))⟩
    obtain ⟨c, hc⟩ := exists_coconeApex_eq_of_upperBound p l fun k => hl.1 (nerveEquiv k : s).2
    have hcol : IsColimitCocone c := by
      rw [isColimitCocone_nerve_iff_isLUB, hr, hc]
      exact hl
    have hd : IsDirected s (· ≤ ·) := ⟨fun a b => by
      obtain ⟨z, hz, hza, hzb⟩ := hdir a.1 a.2 b.1 b.2
      exact ⟨⟨z, hz⟩, hza, hzb⟩⟩
    obtain ⟨k, hk⟩ := h (nerve s) (fun _ => inferInstance) p c
      (isCardinalFiltered_aleph0_nerve_iff.2 ⟨inferInstance, hd⟩) hcol (hle.trans_eq hc.symm)
    exact ⟨_, (nerveEquiv k : s).2, hk⟩
  · intro hx K _ p c hfil hcol hle
    obtain ⟨k₀, -⟩ := exists_nullhomotopy_of_isCardinalFiltered le_rfl hfil
      emptySSet.{u} (SSet.fromOfIsEmptyVertices inferInstance K)
    have hl := (isColimitCocone_nerve_iff_isLUB p c).1 hcol
    have hdir : DirectedOn (· ≤ ·) (Set.range fun k : K _⦋0⦌ => nerveEquiv (p.app _ k)) := by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      let R : K.Subcomplex := ⨆ i : ULift.{u} Bool,
        Subcomplex.range (const (cond i.down a b) : Δ[0] ⟶ K)
      have : SSet.Finite (R : SSet.{u}) := (finite_iSup_iff _).2 fun _ => inferInstance
      obtain ⟨m, G, h₀, h₁⟩ := exists_nullhomotopy_of_isCardinalFiltered le_rfl hfil _ R.ι
      have key : ∀ i : Bool, nerveEquiv (p.app _ (cond i a b)) ≤ nerveEquiv (p.app _ m) := fun i =>
        have hi : cond i a b ∈ R.obj (op ⦋0⦌) :=
          le_iSup (fun i : ULift.{u} Bool => Subcomplex.range (const (cond i.down a b) : Δ[0] ⟶ K))
            ⟨i⟩ _ ⟨stdSimplex.obj₀Equiv.symm 0, InitialVertex.const_app_zero _ _⟩
        leOfHom (nerve.homEquiv ((show Edge (cond i a b) m from CommaNerveCat.toVertex G h₀ h₁
          (show (R : SSet.{u}) _⦋0⦌ from Subtype.mk (cond i a b) hi)).map p))
      exact ⟨_, ⟨m, rfl⟩, key true, key false⟩
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ :=
      hx _ _ (Set.range_nonempty_iff_nonempty.2 ⟨k₀⟩) hdir hl hle
    exact ⟨k, hk⟩

/-- The supremum of two `ℵ₀`-compact elements is `ℵ₀`-compact: compact objects are closed under
finite colimits. -/
theorem isCardinalCompact_aleph0_nerve_sup {P : Type u} [SemilatticeSup P] {x y : P}
    (hx : IsCardinalCompact.{u} ℵ₀ (X := nerve P) (nerveEquiv.symm x))
    (hy : IsCardinalCompact.{u} ℵ₀ (X := nerve P) (nerveEquiv.symm y)) :
    IsCardinalCompact.{u} ℵ₀ (X := nerve P) (nerveEquiv.symm (x ⊔ y)) := by
  rw [isCardinalCompact_aleph0_nerve_iff] at hx hy ⊢
  intro s l hne hdir hl hle
  obtain ⟨a, ha, hxa⟩ := hx s l hne hdir hl (le_sup_left.trans hle)
  obtain ⟨b, hb, hyb⟩ := hy s l hne hdir hl (le_sup_right.trans hle)
  obtain ⟨m, hm, ham, hbm⟩ := hdir a ha b hb
  exact ⟨m, hm, sup_le (hxa.trans ham) (hyb.trans hbm)⟩

/-- A finite set is `ℵ₀`-compact in the nerve of the subsets of a type. -/
theorem isCardinalCompact_aleph0_nerve_set_of_finite {A : Type u} {x : Set A} (hx : x.Finite) :
    IsCardinalCompact.{u} ℵ₀ (X := nerve (Set A)) (nerveEquiv.symm x) := by
  rw [isCardinalCompact_aleph0_nerve_iff,
    CompleteLattice.isCompactElement_iff_le_of_directed_sSup_le]
  intro s hne hdir hle
  have h : (hx.toFinset : Set A) ⊆ ⋃ t ∈ s, id t := by
    rw [Set.Finite.coe_toFinset]
    intro z hz
    obtain ⟨t, ht, hzt⟩ := hle hz
    exact Set.mem_biUnion ht hzt
  obtain ⟨t, ht, hxt⟩ := hdir.exists_mem_subset_of_finset_subset_biUnion hne h
  exact ⟨t, ht, by rwa [Set.Finite.coe_toFinset] at hxt⟩

/-- An infinite set is not `ℵ₀`-compact: it is the union of its finite subsets. -/
theorem finite_of_isCardinalCompact_aleph0_nerve_set {A : Type u} {x : Set A}
    (h : IsCardinalCompact.{u} ℵ₀ (X := nerve (Set A)) (nerveEquiv.symm x)) : x.Finite := by
  rw [isCardinalCompact_aleph0_nerve_iff,
    CompleteLattice.isCompactElement_iff_le_of_directed_sSup_le] at h
  obtain ⟨t, ⟨htf, -⟩, hxt⟩ := h {t | t.Finite ∧ t ⊆ x} ⟨∅, Set.finite_empty, Set.empty_subset _⟩
    (fun a ha b hb => ⟨a ∪ b, ⟨ha.1.union hb.1, Set.union_subset ha.2 hb.2⟩,
      Set.subset_union_left, Set.subset_union_right⟩)
    (fun z hz => ⟨{z}, ⟨Set.finite_singleton z, Set.singleton_subset_iff.2 hz⟩, rfl⟩)
  exact htf.subset hxt

/-- Example in the universe of the lattice: the nerve of the subsets of `ℕ` is presentable, the
finite sets being `ℵ₀`-compact generators, and the set of all natural numbers is not one. -/
theorem isPresentable_nerve_set_nat :
    IsPresentable.{0} (nerve (Set ℕ)) ∧
      ¬ IsCardinalCompact.{0} ℵ₀ (X := nerve (Set ℕ)) (nerveEquiv.symm Set.univ) :=
  ⟨(isPresentable_nerve_iff _).2 ⟨fun S _ => ⟨sSup S, isLUB_sSup S⟩, ℵ₀, {x | x.Finite},
      Cardinal.isRegular_aleph0, inferInstance,
      fun _ hs => isCardinalCompact_aleph0_nerve_set_of_finite hs,
      fun x => ⟨{t | ∃ z ∈ x, t = {z}}, by rintro _ ⟨z, -, rfl⟩; exact Set.finite_singleton z,
        by rintro _ ⟨z, hz, rfl⟩; exact Set.singleton_subset_iff.2 hz,
        fun b hb z hz => Set.singleton_subset_iff.1 (hb ⟨z, hz, rfl⟩)⟩⟩,
    fun h => Set.infinite_univ (finite_of_isCardinalCompact_aleph0_nerve_set h)⟩

end CompactOrder

section CompactTypes

/-- A finite type is `ℵ₀`-compact in the nerve of the category of types: maps from it commute
with filtered colimits. -/
theorem isCardinalCompact_aleph0_nerve_type (A : Type u) [Finite A] :
    IsCardinalCompact.{u} ℵ₀ (X := nerve (Type u)) (nerveEquiv.symm A) := by
  refine isCardinalCompact_nerve_of_factor.{u, u, u + 1} A le_rfl
    fun K hK p c hfil hcol a α ha hα hcomp => ?_
  have : Small.{u} (K _⦋0⦌) := hK _
  have hc := (isColimitCocone_nerve_iff_infinityCat.{u, u + 1} c).1 hcol
  rw [ha] at hc
  have hu := (InfinityCat.isColimitCocone_nerve_iff_of_legs.{u, u + 1} (coconeCylinder c)
    (ι₀_coconeCylinder c) ((ι₁_coconeCylinder c).trans (congrArg const ha)) hα).1 hc
  have hnull := exists_nullhomotopy_of_isCardinalFiltered le_rfl hfil
  exact ⟨fun f => FilteredTypeColimit.exists_factor hnull p α hu hcomp f,
    fun k g g' h => FilteredTypeColimit.exists_edge_eq hnull p α hu k g g' h⟩

/-- In the nerve of the category of types every type is the colimit of the discrete diagram of
points on its elements, and small diagrams have colimits. -/
theorem exists_isColimitCocone_points (X : Type u) :
    ∃ (K : SSet.{u + 1}) (_ : ∀ n, Small.{u} (K.obj n)) (p : K ⟶ nerve (Type u))
      (c : (coconeSpace p) _⦋0⦌), (∀ k : K _⦋0⦌, p.app _ k = nerveEquiv.symm PUnit) ∧
        IsColimitCocone c ∧ coconeApex c = nerveEquiv.symm X := by
  let K : SSet.{u + 1} := sset (ULift.{u + 1} X)
  let p : K ⟶ nerve (Type u) := const (nerveEquiv.symm PUnit)
  have hp : ∀ k : K _⦋0⦌, p.app _ k = nerveEquiv.symm PUnit :=
    fun k => InitialVertex.const_app_zero _ _
  let α : ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ⟶ X := fun k => ↾fun _ => (show ULift X from k).down
  have hedge : ∀ {k k' : K _⦋0⦌} (e : Edge k k'), k = k' := fun e => e.src_eq.symm.trans e.tgt_eq
  have hid : ∀ {k k' : K _⦋0⦌} (e : Edge k k') (y), nerve.homEquiv (e.map p) y = y :=
    fun e y => rfl
  obtain ⟨h, h₀, h₁, hl⟩ := InfinityCat.exists_cocone_of_legs.{u, u + 1} p X α fun e =>
    ConcreteCategory.hom_ext _ _ fun _ =>
      congrArg (fun k => (show ULift X from k).down) (hedge e).symm
  obtain ⟨c, hc, hx⟩ := exists_coconeCylinder_eq h (nerveEquiv.symm X) h₀ h₁
  refine ⟨K, fun n => (inferInstance : Small.{u} (ULift.{u + 1} X)), p, c, hp, ?_, hx⟩
  rw [isColimitCocone_nerve_iff_infinityCat.{u, u + 1}, hc, hx,
    InfinityCat.isColimitCocone_nerve_iff_of_legs.{u, u + 1} h h₀ h₁ hl]
  intro b β _
  refine ⟨↾fun z => β (ULift.up z : ULift.{u + 1} X) PUnit.unit,
    fun k => ConcreteCategory.hom_ext _ _ fun _ => rfl,
    fun g hg => ConcreteCategory.hom_ext _ _ fun z =>
      ConcreteCategory.congr_hom (hg (ULift.up z : ULift.{u + 1} X)) PUnit.unit⟩

/-- Example with mapping spaces that are neither empty nor points: the nerve of the category of
types is presentable, generated by the one point, an `ℵ₀`-compact object. -/
theorem isPresentable_nerve_type : IsPresentable.{u} (nerve (Type u)) := by
  refine ⟨inferInstance, fun K hK p => ?_, fun a b => ?_, ℵ₀, {nerveEquiv.symm PUnit},
    Cardinal.isRegular_aleph0,
    small_of_surjective (f := fun _ : PUnit.{u + 1} => ⟨_, rfl⟩)
      (fun ⟨_, hs⟩ => ⟨.unit, Subtype.ext (Eq.symm hs)⟩),
    ?_, fun x => ?_⟩
  · have : Small.{u} (K _⦋0⦌) := hK _
    exact (exists_isColimitCocone_nerve_iff_exists_infinityCat.{u, u + 1} p).2
      (InfinityCat.hasColimitsOfShape_nerve_type K p)
  · obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective a
    obtain ⟨Y, rfl⟩ := nerveEquiv.symm.surjective b
    exact ⟨_, small_homSpace_nerve_obj.{u, u, u + 1} X Y, 𝟙 _, isWeakEquivalence_of_isIso _⟩
  · rintro s rfl
    exact isCardinalCompact_aleph0_nerve_type PUnit
  · obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective x
    obtain ⟨K, hK, p, c, hp, hc, hX⟩ := exists_isColimitCocone_points X
    exact ⟨K, hK, p, c, hp, hc, hX⟩

section FiniteSubsets

variable (X : Type u)

/-- A numbering of a finite subset. -/
noncomputable def numbering (F : Finset X) : ULift.{u} (Fin F.card) ≃ F :=
  Equiv.ulift.trans F.equivFin.symm

/-- The inclusion of finite subsets, on numberings. -/
noncomputable def numberingMap {F G : Finset X} (h : F ⊆ G) :
    ULift.{u} (Fin F.card) ⟶ ULift.{u} (Fin G.card) :=
  ↾fun y => (numbering X G).symm ⟨(numbering X F y).1, h (numbering X F y).2⟩

/-- The inclusion on numberings keeps the element. -/
theorem numbering_numberingMap {F G : Finset X} (h : F ⊆ G) (y : ULift.{u} (Fin F.card)) :
    (numbering X G (numberingMap X h y)).1 = (numbering X F y).1 :=
  congrArg Subtype.val ((numbering X G).apply_symm_apply _)

/-- An edge between finite subsets is an inclusion. -/
theorem subset_of_edge {k k' : (nerve (ULift.{u + 1} (Finset X))) _⦋0⦌} (ε : Edge k k') :
    (nerveEquiv k).down ⊆ (nerveEquiv k').down :=
  leOfHom (x := nerveEquiv k) (y := nerveEquiv k') (nerve.homEquiv ε)

/-- The inclusions on numberings compose. -/
theorem numberingMap_comp {F G H : Finset X} (h : F ⊆ G) (h' : G ⊆ H) (h'' : F ⊆ H) :
    numberingMap X h ≫ numberingMap X h' = numberingMap X h'' :=
  ConcreteCategory.hom_ext _ _ fun y => (numbering X H).injective (Subtype.ext
    (((numbering_numberingMap X h' _).trans (numbering_numberingMap X h y)).trans
      (numbering_numberingMap X h'' y).symm))

/-- The diagram of the finite subsets of a type, numbered. -/
noncomputable def finiteSubsets : nerve (ULift.{u + 1} (Finset X)) ⟶ nerve (Type u) :=
  InfinityCat.nerveLift (A := nerve (ULift.{u + 1} (Finset X))) (E := Type u)
    (fun k => ULift.{u} (Fin (nerveEquiv k).down.card))
    (fun ε => numberingMap X (subset_of_edge X ε))
    (fun _ => ConcreteCategory.hom_ext _ _ fun y => (numbering X _).symm_apply_apply y)
    (fun _ => numberingMap_comp X _ _ _)

/-- The diagram of finite subsets sends an inclusion to the inclusion on numberings. -/
theorem homEquiv_map_finiteSubsets {k k' : (nerve (ULift.{u + 1} (Finset X))) _⦋0⦌}
    (ε : Edge k k') :
    nerve.homEquiv (ε.map (finiteSubsets X)) = numberingMap X (subset_of_edge X ε) :=
  InfinityCat.mk₁_injective ((InfinityCat.mk₁_homEquiv_map _ ε).trans
    (InfinityCat.nerveLift_app_edge (A := nerve (ULift.{u + 1} (Finset X))) (E := Type u)
      (fun k => ULift.{u} (Fin (nerveEquiv k).down.card))
      (fun ε => numberingMap X (subset_of_edge X ε)) _
      (fun _ => numberingMap_comp X _ _ _) ε))

/-- Every type is a colimit of the filtered diagram of its numbered finite subsets. -/
theorem exists_isColimitCocone_finiteSubsets :
    ∃ c : (coconeSpace (finiteSubsets X)) _⦋0⦌,
      SSet.IsColimitCocone c ∧ coconeApex c = nerveEquiv.symm X := by
  classical
  let α : ∀ k, nerveEquiv ((finiteSubsets X).app (op ⦋0⦌) k) ⟶ X := fun k =>
    ↾fun y => (numbering X (nerveEquiv k).down y).1
  have hedge := @homEquiv_map_finiteSubsets X
  have hα : ∀ {k k' : (nerve (ULift.{u + 1} (Finset X))) _⦋0⦌} (ε : Edge k k'),
      nerve.homEquiv (ε.map (finiteSubsets X)) ≫ α k' = α k := fun {k k'} ε => by
    rw [hedge ε]
    exact ConcreteCategory.hom_ext _ _ fun y =>
      numbering_numberingMap X (subset_of_edge X ε) y
  obtain ⟨H, h₀, h₁, hl⟩ := InfinityCat.exists_cocone_of_legs.{u, u + 1} (finiteSubsets X) X α hα
  obtain ⟨c, hc, hx⟩ := exists_coconeCylinder_eq H (nerveEquiv.symm X) h₀ h₁
  refine ⟨c, ?_, hx⟩
  rw [isColimitCocone_nerve_iff_infinityCat.{u, u + 1}, hc, hx,
    InfinityCat.isColimitCocone_nerve_iff_of_legs.{u, u + 1} H h₀ h₁ hl]
  intro b β hβ
  let single : X → (nerve (ULift.{u + 1} (Finset X))) _⦋0⦌ := fun z =>
    nerveEquiv.symm (ULift.up {z})
  have sing : ∀ z : X, (nerveEquiv (single z)).down = {z} := fun z =>
    congrArg ULift.down (Equiv.apply_symm_apply nerveEquiv _)
  let el : ∀ z : X, ULift.{u} (Fin (nerveEquiv (single z)).down.card) := fun z =>
    (numbering X _).symm ⟨z, (sing z).symm ▸ Finset.mem_singleton_self z⟩
  have hel : ∀ z, (numbering X _ (el z)).1 = z := fun z =>
    congrArg Subtype.val ((numbering X _).apply_symm_apply _)
  refine ⟨↾fun z => β (single z) (el z), fun k => ?_, fun g hg => ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun y => ?_
    change β (single (α k y)) (el (α k y)) = β k y
    have hsub : (nerveEquiv (single (α k y))).down ⊆ (nerveEquiv k).down :=
      (sing _).symm ▸ Finset.singleton_subset_iff.2 (numbering X (nerveEquiv k).down y).2
    let ε : Edge (single (α k y)) k := nerve.homEquiv.symm (homOfLE hsub)
    have h0 := hβ ε
    rw [hedge ε] at h0
    refine (ConcreteCategory.congr_hom h0 (el _)).symm.trans (congrArg (β k) ?_)
    exact (numbering X _).injective
      (Subtype.ext ((numbering_numberingMap X _ _).trans (hel _)))
  · refine ConcreteCategory.hom_ext _ _ fun z => ?_
    exact (congrArg g (hel z)).symm.trans (ConcreteCategory.congr_hom (hg (single z)) (el z))

/-- In the nerve of the category of types, relative to its own universe, exactly the finite types
are `ℵ₀`-compact: an infinite type is the filtered colimit of its finite subsets, and its
identity factors through none of them. -/
theorem isCardinalCompact_aleph0_nerve_type_iff :
    IsCardinalCompact.{u} ℵ₀ (X := nerve (Type u)) (nerveEquiv.symm X) ↔ Finite X := by
  classical
  refine ⟨fun hX => ?_, fun _ => isCardinalCompact_aleph0_nerve_type X⟩
  obtain ⟨c, hc, hx⟩ := exists_isColimitCocone_finiteSubsets X
  have hfil : SSet.IsCardinalFiltered.{u} ℵ₀ (nerve (ULift.{u + 1} (Finset X))) := by
    refine isCardinalFiltered_aleph0_nerve_iff.2 ⟨⟨ULift.up ∅⟩, ⟨fun F G => ?_⟩⟩
    exact ⟨ULift.up (F.down ∪ G.down), Finset.subset_union_left, Finset.subset_union_right⟩
  obtain ⟨a, α, ha, hα, -⟩ := InfinityCat.exists_legs_of_cocone.{u, u + 1} (coconeCylinder c)
    (ι₀_coconeCylinder c) (coconeApex c) (ι₁_coconeCylinder c)
  obtain rfl : a = X := nerveEquiv.symm.injective (ha.symm.trans hx)
  obtain ⟨k, g, hg⟩ := CommaNerveCat.exists_factor_of_isWeakEquivalence.{u, u + 1}
    a (coconeHomotopy c) ((coconeHomotopy_one c).trans (congrArg const ha))
    (nerveEquiv.symm (ULift.up ∅)) (finiteSubsets a) (coconeHomotopy_zero c) α
    (fun k => by rw [coconeHomotopy_eq_coconeCylinder]; exact hα k)
    (hX _ (fun n => small_nerve_obj _ n) (finiteSubsets a) c hfil hc) (𝟙 a)
  have : Finite (nerveEquiv ((finiteSubsets a).app (op ⦋0⦌) k) : Type u) :=
    inferInstanceAs (Finite (ULift.{u} (Fin (nerveEquiv k).down.card)))
  exact Finite.of_surjective (fun y => α k y) fun z =>
    ⟨g z, ConcreteCategory.congr_hom hg z⟩

end FiniteSubsets

end CompactTypes

/-! ### Essentially small mapping spaces -/

/-- A contractible simplicial set is presentable, whatever the size of its sets of simplices: its
mapping spaces are contractible, so they are essentially small. -/
theorem isPresentable_of_contractible {C : SSet.{u}} (hC : trivialFibrations (toUnit C)) :
    IsPresentable.{w} C := by
  have := kanComplex_of_trivialFibrations_toUnit hC
  obtain ⟨s⟩ := nonempty_hom_of_trivialFibrations_toUnit hC
  have hsmall : ∀ n, Small.{w} ((Δ[0] : SSet.{u}).obj n) := fun n => inferInstance
  refine ⟨inferInstance, fun K _ p => ?_, fun a b => ?_, ℵ₀, {yonedaEquiv s},
    Cardinal.isRegular_aleph0, small_of_surjective (f := fun _ : PUnit.{w + 1} => ⟨_, rfl⟩)
      (fun ⟨_, hs⟩ => ⟨.unit, Subtype.ext (Eq.symm hs)⟩),
    fun _ _ => isCardinalCompact_of_contractible hC _ _, fun x => ?_⟩
  · obtain ⟨c, -⟩ := exists_coconeApex_eq_of_contractible hC p (yonedaEquiv s)
    exact ⟨c, isColimitCocone_of_contractible hC c⟩
  · have h := trivialFibrations_toUnit_homSpace_of_contractible hC a b
    obtain ⟨f⟩ := nonempty_hom_of_trivialFibrations_toUnit h
    exact ⟨Δ[0], hsmall, f, HomotopyColimitSanity.isWeakEquivalence_of_comp_right
      (isWeakEquivalence_of_trivialFibrations h)
      (isWeakEquivalence_toUnit_of_isTerminal stdSimplex.isTerminalObj₀)⟩
  · obtain ⟨c, hc⟩ := exists_coconeApex_eq_of_contractible hC s x
    refine ⟨Δ[0], hsmall, s, c, fun k => ?_, isColimitCocone_of_contractible hC c, hc⟩
    rw [Subsingleton.elim k (yonedaEquiv (𝟙 Δ[0]))]
    exact (yonedaEquiv_comp _ _).symm.trans (congrArg yonedaEquiv (Category.id_comp s))

section VectorSpaces

open SmallVectorSpaces

/-- The vector spaces with a small basis over a large field `k` satisfy everything but the clause on
the mapping spaces: they have small colimits and the line is an `ℵ₀`-compact generator, but its
endomorphisms are the elements of `k`. -/
theorem isPresentable_nerve_smallVectorSpaces_iff (k : Type (w + 1)) [Field k] :
    IsPresentable.{w} (nerve (SmallVectorSpaces k)) ↔ Small.{w} k := by
  refine ⟨fun h => ?_, fun _ => ⟨inferInstance, fun K hK p => ?_, fun a b => ?_, ℵ₀,
    {nerveEquiv.symm (line k)}, Cardinal.isRegular_aleph0,
    small_of_surjective (f := fun _ : PUnit.{w + 1} => ⟨_, rfl⟩)
      (fun ⟨_, hs⟩ => ⟨.unit, Subtype.ext (Eq.symm hs)⟩), ?_, fun x => ?_⟩⟩
  · obtain ⟨Y, hY, f, hf⟩ := h.2.2.1 (nerveEquiv.symm (line k)) (nerveEquiv.symm (line k))
    have : Small.{w} (Y _⦋0⦌) := hY _
    have := small_hom_of_isWeakEquivalence (line k) (line k) f hf
    refine small_of_surjective (f := fun g : line k ⟶ line k =>
      lin g (Finsupp.single PUnit.unit 1) PUnit.unit) fun r => ⟨ofLin (r • LinearMap.id), ?_⟩
    change r • Finsupp.single PUnit.unit (1 : k) PUnit.unit = r
    rw [Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · have : Small.{w} (K _⦋0⦌) := hK _
    exact exists_isColimitCocone p
  · obtain ⟨I, rfl⟩ := nerveEquiv.symm.surjective a
    obtain ⟨J, rfl⟩ := nerveEquiv.symm.surjective b
    have : Small.{w} (basis J →₀ k) := small_of_injective DFunLike.coe_injective
    have : Small.{w} (I ⟶ J) := small_of_injective
      (f := fun g (i : basis I) => lin g (Finsupp.single i 1)) fun g g' h =>
        SmallVectorSpaces.hom_ext (Finsupp.lhom_ext' fun i => LinearMap.ext_ring (congrFun h i))
    exact ⟨_, small_homSpace_nerve_obj.{w, w + 1, w + 1} I J, 𝟙 _, isWeakEquivalence_of_isIso _⟩
  · rintro s rfl K hK p c hfil hcol
    have : Small.{w} (K _⦋0⦌) := hK _
    exact isWeakEquivalence_fst (exists_nullhomotopy_of_isCardinalFiltered le_rfl hfil) hcol
      (coconeHomotopy_eq_coconeCylinder c)
  · obtain ⟨I, rfl⟩ := nerveEquiv.symm.surjective x
    obtain ⟨K, hK, p, c, hp, hc, hI⟩ := exists_isColimitCocone_lines I
    exact ⟨K, hK, p, c, hp, hc, hI⟩

end VectorSpaces

/-- The notion and `InfinityCat.IsPresentable`, which asks that the small diagrams of generators
be `κ`-filtered, are related: that one implies this one. -/
theorem isPresentable_of_infinityCat_isPresentable {C : SSet.{u}} [C.Quasicategory]
    (h : InfinityCat.IsPresentable.{w} C) : IsPresentable.{w} C := by
  obtain ⟨hco, hsmall, κ, S, hκ, hS, hc, hgen⟩ := h
  refine ⟨inferInstance, hco, hsmall, κ, S, hκ, hS, hc, fun x => ?_⟩
  obtain ⟨K, hK, p, c, -, hp, hcol, hx⟩ := hgen x
  exact ⟨K, hK, p, c, hp, hcol, hx⟩

end SSet.FoundationsSanity

namespace SSet.FoundationsSanity

universe w u

open CategoryTheory Simplicial

/-- Left adjoints of quasi-categories preserve small colimits. -/
theorem preservesSmallColimits_of_adjunction {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (adj : InfinityCat.Adjunction F G) : PreservesSmallColimits.{w} F.hom :=
  fun _ _ _ _ hc => adj.mapsToColimit hc

end SSet.FoundationsSanity
