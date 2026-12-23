import Canon.CategoryTheory.Adjunction.UnitCounit
import Canon.CategoryTheory.Functor.Restriction
import Canon.CategoryTheory.Limits.Weighted.Basic
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Limits.Opposites
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions

universe w v u u₁ u₂

namespace CategoryTheory

open Limits MonoidalCategory Opposite

namespace Enriched

attribute [local instance] MonoidalClosed.enrichedCategorySelf

section EnrichedCauchyComplete

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V]
  [BraidedCategory V]

omit [MonoidalCategory V] [MonoidalClosed V] [BraidedCategory V] in
/-- An object whose identity factors through a zero object is a zero object. -/
theorem isZero_of_id_eq_comp {X Y : V} (hY : IsZero Y) (p : X ⟶ Y) (q : Y ⟶ X)
    (h : 𝟙 X = p ≫ q) : IsZero X :=
  ⟨fun Z => ⟨⟨⟨p ≫ hY.to_ Z⟩, fun f => by
      rw [← Category.id_comp f, h, Category.assoc, hY.eq_of_src (q ≫ f) (hY.to_ Z)]; rfl⟩⟩,
    fun Z => ⟨⟨⟨hY.from_ Z ≫ q⟩, fun f => by
      rw [← Category.comp_id f, h, ← Category.assoc, hY.eq_of_tgt (f ≫ p) (hY.from_ Z)]; rfl⟩⟩⟩

/-- In a closed braided `V` with a zero object, `Z ⊗ T` is zero when `Z` is. -/
theorem isZero_tensor_left [HasZeroObject V] {Z : V} (hZ : IsZero Z) (T : V) :
    IsZero (Z ⊗ T) :=
  (IsZero.of_iso (isZero_zero V) (HasZeroObject.zeroIsoIsInitial
    (IsInitial.isInitialObj (tensorLeft T) Z hZ.isInitial)).symm).of_iso (β_ Z T)

/-- Degenerate case: if `V` has a zero object, every weight on an empty `V`-category is absolute.
Its weighted colimits are the objects `c` with `M(c, m)` zero for all `m`; then `M(c, c)` is zero,
so the identity of `G c` factors through zero and every `N(G c, n)` is zero. -/
theorem isAbsoluteWeight_of_isEmpty [HasZeroObject V] {D : Type u₁} [EnrichedCategory V D]
    [IsEmpty D] (W : EnrichedFunctor V Dᵒᵖ V) : Enriched.IsAbsoluteWeight.{u₂} W := by
  intro M _ N _ F G c hc
  have hZ : IsZero (c.pt ⟶[V] c.pt) := by
    have h := fun A : V => hc A c.pt isEmptyElim isEmptyElim
    exact IsZero.of_iso (isZero_zero V) (HasZeroObject.zeroIsoIsTerminal (IsTerminal.ofUniqueHom
      (fun A => (h A).exists.choose) (fun A g => (h A).unique (fun d => isEmptyElim d)
        (h A).exists.choose_spec))).symm
  intro A n ν _
  have hT : IsZero (G.obj c.pt ⟶[V] n) := by
    refine isZero_of_id_eq_comp (isZero_tensor_left hZ _) ((λ_ _).inv ≫ eId V c.pt ▷ _)
      (G.map c.pt c.pt ▷ _ ≫ eComp V _ _ n) ?_
    rw [Category.assoc, ← comp_whiskerRight_assoc, EnrichedFunctor.map_id, e_id_comp]
  exact ⟨hT.from_ A, fun d => isEmptyElim d, fun g _ => hT.eq_of_tgt _ _⟩

/-- For `V = ModuleCat k`, the empty weight is absolute: the zero object is an absolute colimit. -/
theorem isAbsoluteWeight_moduleCat_of_isEmpty (k : Type w) [CommRing k] {D : Type u₁}
    [EnrichedCategory (ModuleCat.{w} k) D] [IsEmpty D]
    (W : EnrichedFunctor (ModuleCat.{w} k) Dᵒᵖ (ModuleCat.{w} k)) :
    Enriched.IsAbsoluteWeight.{u₂} W :=
  isAbsoluteWeight_of_isEmpty W

/-- The `V`-category structure on an empty type. -/
abbrev enrichedCategoryOfIsEmpty (D : Type u₁) [IsEmpty D] : EnrichedCategory V D where
  Hom X := isEmptyElim X
  id X := isEmptyElim X
  comp X := isEmptyElim X
  id_comp X := isEmptyElim X
  comp_id X := isEmptyElim X
  assoc X := isEmptyElim X

/-- If `V` has a zero object, an empty `V`-category is not Cauchy complete: the empty weight is
absolute, and its colimit would be an object. -/
theorem not_hasAbsoluteColimits_of_isEmpty [HasZeroObject V] (M : Type u₁) [IsEmpty M]
    [EnrichedCategory V M] : ¬ Enriched.HasAbsoluteColimits V M := by
  intro h
  let _ := enrichedCategoryOfIsEmpty (V := V) PEmpty.{w + 1}
  let W : EnrichedFunctor V PEmpty.{w + 1}ᵒᵖ V :=
    { obj := fun x => x.unop.elim, map := fun x => x.unop.elim,
      map_id := fun x => x.unop.elim, map_comp := fun x => x.unop.elim }
  let F : EnrichedFunctor V PEmpty.{w + 1} M :=
    { obj := PEmpty.elim, map := fun x => x.elim, map_id := fun x => x.elim,
      map_comp := fun x => x.elim }
  obtain ⟨c, -⟩ := (h.hasWeightedColimit _ W (isAbsoluteWeight_of_isEmpty W) F).exists_isColimit
  exact isEmptyElim c.pt

/-- A `V`-cocomplete `V`-category is Cauchy complete. -/
theorem hasAbsoluteColimits_of_hasWeightedColimits (M : Type u₁) [EnrichedCategory V M]
    [HasWeightedColimits.{w} V M] : Enriched.HasAbsoluteColimits V M :=
  ⟨fun D _ W _ F => HasWeightedColimits.hasWeightedColimit D W F⟩

end EnrichedCauchyComplete

section TypeEnriched

/-- The self-enriched hom `PUnit ⟶[Type w] PUnit` is a point, so maps into it are equal. -/
theorem types_hom_ext_punit {X : Type w} (f g : X ⟶ (ihom PUnit.{w + 1}).obj PUnit.{w + 1}) :
    f = g :=
  TypeCat.homEquiv.injective (funext fun _ => TypeCat.homEquiv.injective (funext fun _ => rfl))

/-- The `Type w`-functor from `M` to the self-enriched `Type w` constant at `PUnit`. -/
def constPUnitFunctor (M : Type u₁) [EnrichedCategory (Type w) M] :
    EnrichedFunctor (Type w) M (Type w) where
  obj _ := PUnit
  map _ _ := TypeCat.ofHom fun _ => 𝟙 PUnit
  map_id _ := types_hom_ext_punit _ _
  map_comp _ _ _ := types_hom_ext_punit _ _

/-- For `V = Type w`, a weight on an empty `V`-category is not absolute (the enriched form of
`not_isAbsoluteWeight_of_isEmpty`): the empty type is the `W`-weighted colimit of any `F` into the
self-enriched `Type w`, and the `V`-functor constant at `PUnit` does not preserve it. -/
theorem not_isAbsoluteWeight_types_of_isEmpty {D : Type u₁} [EnrichedCategory (Type w) D]
    [IsEmpty D] (W : EnrichedFunctor (Type w) Dᵒᵖ (Type w)) :
    ¬ Enriched.IsAbsoluteWeight.{w + 1} W := by
  intro h
  let F : EnrichedFunctor (Type w) D (Type w) :=
    { obj := isEmptyElim, map := fun x => isEmptyElim x, map_id := fun x => isEmptyElim x,
      map_comp := fun x => isEmptyElim x }
  let c : WeightedCocone W F :=
    { pt := PEmpty, ι := fun d => isEmptyElim d, naturality := fun d => isEmptyElim d }
  have hc : c.IsColimit := fun A m _ _ =>
    ⟨TypeCat.ofHom fun _ => (TypeCat.ofHom PEmpty.elim : PEmpty.{w + 1} ⟶ m),
      fun d => isEmptyElim d, fun _ _ => TypeCat.homEquiv.injective (funext fun _ =>
        TypeCat.homEquiv.injective (funext fun x => x.elim))⟩
  obtain ⟨g, -⟩ := h (Type w) (Type w) F (constPUnitFunctor (Type w)) c hc PUnit PEmpty
    (fun d => isEmptyElim d) (fun d => isEmptyElim d)
  have x : PUnit.{w + 1} ⟶ PEmpty.{w + 1} := g PUnit.unit
  exact (x PUnit.unit).elim

/-- For `V = Type w`, an empty `V`-category is Cauchy complete (unlike for `V` with a zero
object, `not_hasAbsoluteColimits_of_isEmpty`): a `V`-functor into it has an empty domain, whose
weights are not absolute. -/
theorem hasAbsoluteColimits_types_of_isEmpty (M : Type v) [IsEmpty M]
    [EnrichedCategory (Type w) M] : Enriched.HasAbsoluteColimits (Type w) M :=
  ⟨fun D _ W hW F => by
    have : IsEmpty D := ⟨fun d => isEmptyElim (F.obj d)⟩
    exact absurd hW (not_isAbsoluteWeight_types_of_isEmpty W)⟩

end TypeEnriched

end Enriched

section CauchyComplete

/-- The conical encoding of the `W`-weighted colimit agrees with Canon's
`Limits.HasWeightedColimit` (`ht-def-weighted-colimit`). -/
theorem hasColimit_iff_hasWeightedColimit {J : Type u} [Category.{w} J] {C : Type u₁}
    [Category.{u₂} C] (W : Jᵒᵖ ⥤ Type v) (F : J ⥤ C) :
    HasColimit ((CategoryOfElements.π W).leftOp ⋙ F) ↔ HasWeightedColimit W F :=
  hasLimit_rightOp_iff_hasColimit.symm

/-- For an absolute weight `W`, every colimit cocone of the conical diagram is an absolute colimit
(`ht-def-absolute-colimit`), tested against categories of the same size as `C`. -/
theorem isAbsoluteColimit_of_isAbsoluteWeight {J : Type w} [SmallCategory J] {W : Jᵒᵖ ⥤ Type w}
    (hW : IsAbsoluteWeight.{v, u} W) {C : Type u} [Category.{v} C] (F : J ⥤ C)
    {c : Cocone ((CategoryOfElements.π W).leftOp ⋙ F)} (hc : IsColimit c) :
    c.IsAbsoluteColimit.{v, u} :=
  ⟨⟨hc⟩, fun D _ G => (hW C D F G).preserves hc⟩

/-- Colimits weighted by a weight on an empty category are initial objects, and they are not
absolute: the functor `Type w ⥤ Type w` constant at `PUnit` does not preserve the empty type. -/
theorem not_isAbsoluteWeight_of_isEmpty {J : Type w} [SmallCategory J] [IsEmpty J]
    (W : Jᵒᵖ ⥤ Type w) : ¬ IsAbsoluteWeight.{w, w + 1, w} W := by
  intro h
  let F : J ⥤ Type w := (Functor.const J).obj PUnit
  let G : Type w ⥤ Type w := (Functor.const (Type w)).obj PUnit
  let K := (CategoryOfElements.π W).leftOp ⋙ F
  obtain ⟨hG⟩ := (h (Type w) (Type w) F G).preserves (colimit.isColimit K)
  have h₁ : (TypeCat.ofHom (fun _ => ULift.up true) : G.obj (colimit K) ⟶ ULift.{w} Bool) =
      TypeCat.ofHom (fun _ => ULift.up false) :=
    hG.hom_ext (fun j => isEmptyElim j.unop.1.unop)
  exact absurd (congrArg ULift.down (types_congr_hom h₁ PUnit.unit) : true = false) (by decide)

/-- The empty category is Cauchy complete: its only diagrams are indexed by empty categories,
whose weights are not absolute. -/
theorem hasAbsoluteColimits_discrete_pEmpty :
    HasAbsoluteColimits.{w} (Discrete PEmpty.{u + 1}) := by
  refine ⟨fun {J} _ W hW F => ?_⟩
  have : IsEmpty J := ⟨fun j => (F.obj j).as.elim⟩
  exact absurd hW (not_isAbsoluteWeight_of_isEmpty W)

/-- `Type w` is Cauchy complete (it has all small colimits). -/
theorem hasAbsoluteColimits_type : HasAbsoluteColimits.{w} (Type w) :=
  ⟨fun _ _ _ => inferInstance⟩

namespace IdempotentWeight

/-- The terminal weight on the walking idempotent `SingleObj (ZMod 2)` (the idempotent is `0`);
its weighted colimits are splittings. -/
abbrev idemWeight : (SingleObj (ZMod 2))ᵒᵖ ⥤ Type := (Functor.const _).obj PUnit

/-- The element of `idemWeight` over the unique object. -/
def idemBase : idemWeight.Elementsᵒᵖ :=
  op (idemWeight.elementsMk (op (SingleObj.star _)) PUnit.unit)

/-- The morphism `0` from any element of `idemWeight` to `idemBase`. -/
def toBase (j : idemWeight.Elementsᵒᵖ) : j ⟶ idemBase :=
  Quiver.Hom.op ⟨Quiver.Hom.op (show j.unop.1.unop ⟶ SingleObj.star (ZMod 2) from (0 : ZMod 2)),
    rfl⟩

theorem comp_toBase {j j' : idemWeight.Elementsᵒᵖ} (g : j ⟶ j') :
    g ≫ toBase j' = toBase j := by
  apply Quiver.Hom.unop_inj
  apply CategoryOfElements.ext
  apply Quiver.Hom.unop_inj
  exact (zero_mul _ : (0 : ZMod 2) * _ = 0)

/-- The cocone with vertex `K idemBase` and legs `K (toBase j)`. -/
def toBaseCocone {C : Type u} [Category.{v} C] (K : idemWeight.Elementsᵒᵖ ⥤ C) :
    Cocone K where
  pt := K.obj idemBase
  ι :=
    { app := fun j => K.map (toBase j)
      naturality := fun j j' g => by
        dsimp
        rw [← K.map_comp, comp_toBase, Category.comp_id] }

theorem desc_toBase_comp {C : Type u} [Category.{v} C] {K : idemWeight.Elementsᵒᵖ ⥤ C}
    {c : Cocone K} (hc : IsColimit c) : hc.desc (toBaseCocone K) ≫ c.ι.app idemBase = 𝟙 c.pt :=
  hc.hom_ext fun j => by
    have h₁ : c.ι.app j ≫ hc.desc (toBaseCocone K) = K.map (toBase j) := hc.fac _ j
    calc c.ι.app j ≫ hc.desc (toBaseCocone K) ≫ c.ι.app idemBase
        = (c.ι.app j ≫ hc.desc (toBaseCocone K)) ≫ c.ι.app idemBase :=
          (Category.assoc _ _ _).symm
      _ = K.map (toBase j) ≫ c.ι.app idemBase := by rw [h₁]; rfl
      _ = c.ι.app j ≫ 𝟙 c.pt := (c.w (toBase j)).trans (Category.comp_id _).symm

/-- A cocone with a section `s` of one leg, through which every leg factors via the diagram, is
preserved by every functor. -/
theorem isColimit_map_of_section {E : Type*} [Category E] {C : Type*} [Category C] {D : Type*}
    [Category D] {K : E ⥤ C} (c : Cocone K) (j₀ : E) (s : c.pt ⟶ K.obj j₀)
    (hs : s ≫ c.ι.app j₀ = 𝟙 _) (f : ∀ j, j ⟶ j₀) (hf : ∀ j, c.ι.app j ≫ s = K.map (f j))
    (G : C ⥤ D) : Nonempty (IsColimit (G.mapCocone c)) :=
  ⟨{ desc := fun q => G.map s ≫ q.ι.app j₀
     fac := fun q j => by
       change G.map (c.ι.app j) ≫ G.map s ≫ q.ι.app j₀ = q.ι.app j
       rw [← G.map_comp_assoc, hf]
       exact q.w (f j)
     uniq := fun q m hm => by
       rw [← hm j₀]
       change m = G.map s ≫ G.map (c.ι.app j₀) ≫ m
       rw [← G.map_comp_assoc, hs, G.map_id, Category.id_comp] }⟩

/-- The weight of idempotent splittings is absolute. -/
theorem idemWeight_isAbsolute : IsAbsoluteWeight.{v, u} idemWeight := by
  intro C _ D _ F G
  refine ⟨fun {c} hc => ?_⟩
  exact isColimit_map_of_section c idemBase (hc.desc (toBaseCocone _)) (desc_toBase_comp hc)
    toBase (fun j => hc.fac _ j) G

private theorem zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

/-- The monoid map `ZMod 2 →* End X` sending `0` to an idempotent `p`. -/
def idemHom {C : Type u} [Category.{v} C] {X : C} (p : X ⟶ X) (hp : p ≫ p = p) :
    ZMod 2 →* End X where
  toFun a := if a = 0 then p else 𝟙 X
  map_one' := if_neg (by decide)
  map_mul' a b := by
    have h₁₀ : (1 : ZMod 2) ≠ 0 := by decide
    rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;>
      simp only [mul_zero, mul_one, ↓reduceIte, End.mul_def, hp, h₁₀, Category.id_comp,
        Category.comp_id]

end IdempotentWeight

open IdempotentWeight

/-- A Cauchy complete category is idempotent complete: the splitting of `p` is the colimit
weighted by the absolute weight `idemWeight`. -/
theorem isIdempotentComplete_of_hasAbsoluteColimits (C : Type u) [Category.{v} C]
    [HasAbsoluteColimits.{0} C] : IsIdempotentComplete C := by
  refine ⟨fun X p hp => ?_⟩
  let K := (CategoryOfElements.π idemWeight).leftOp ⋙ SingleObj.functor (idemHom p hp)
  have : HasColimit K := HasAbsoluteColimits.hasColimit idemWeight idemWeight_isAbsolute _
  refine ⟨colimit K, colimit.desc K (toBaseCocone K), colimit.ι K idemBase,
    desc_toBase_comp (colimit.isColimit K), ?_⟩
  have h₂ : (toBaseCocone K).ι.app idemBase = p := by
    first
    | exact if_pos rfl
    | exact (if_pos rfl : (if (0 : ZMod 2) = 0 then p else 𝟙 X) = p)
  exact (colimit.ι_desc (toBaseCocone K) idemBase).trans h₂

/-- The one-object category of the multiplicative monoid `ZMod 2` is not Cauchy complete: its
idempotent `0` does not split, since `r * i = 1` and `i * r = 0` cannot both hold. -/
theorem not_hasAbsoluteColimits_singleObj_zmod_two :
    ¬ HasAbsoluteColimits.{0} (SingleObj (ZMod 2)) := by
  intro h
  obtain ⟨Y, i, r, h₁, h₂⟩ :=
    (isIdempotentComplete_of_hasAbsoluteColimits (SingleObj (ZMod 2))).idempotents_split
      (SingleObj.star _) (0 : ZMod 2) (mul_zero (0 : ZMod 2))
  have e₁ : (show ZMod 2 from r) * (show ZMod 2 from i) = 1 := h₁
  have e₂ : (show ZMod 2 from i) * (show ZMod 2 from r) = 0 := h₂
  rw [mul_comm, e₂] at e₁
  exact absurd e₁ (by decide)

end CauchyComplete

namespace MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A A' : C}
  {f : 𝟙_ C ⟶ A' ⊗ A} {g : A ⊗ A' ⟶ 𝟙_ C}

/-- In `Type u` (cartesian), `g` is forced and the idempotent is the constant map at the first
component of `f ()`, so `A*` is a point. -/
theorem dualIdempotent_types {A A' : Type u} (f : 𝟙_ (Type u) ⟶ A' ⊗ A)
    (g : A ⊗ A' ⟶ 𝟙_ (Type u)) (x : A') : dualIdempotent f g x = (f PUnit.unit : A' × A).1 := by
  rfl

/-- A splitting forces the idempotent law: `e ≫ e = e`. -/
theorem DualSplitting.dualIdempotent_idem (S : DualSplitting f g) :
    dualIdempotent f g ≫ dualIdempotent f g = dualIdempotent f g := by
  rw [← S.r_i]
  simp only [Category.assoc, Retract.retract_assoc]

/-- In an idempotent-complete category every idempotent `dualIdempotent f g` has a splitting. -/
theorem DualSplitting.nonempty_of_isIdempotentComplete [IsIdempotentComplete C]
    (h : dualIdempotent f g ≫ dualIdempotent f g = dualIdempotent f g) :
    Nonempty (DualSplitting f g) := by
  obtain ⟨Y, i, r, h₁, h₂⟩ := IsIdempotentComplete.idempotents_split _ _ h
  exact ⟨⟨Y, ⟨i, r, h₁⟩, h₂⟩⟩

/-- The zigzag identity on `A*`, `(id ⊗ ε) ∘ α ∘ (η ⊗ id) = ρ⁻¹ ∘ λ`, holds for every
splitting, with no further hypothesis on `f` and `g`. -/
theorem DualSplitting.coevaluation_evaluation (S : DualSplitting f g) :
    S.coevaluation ▷ S.obj ≫ (α_ S.obj A S.obj).hom ≫ S.obj ◁ S.evaluation =
      (λ_ S.obj).hom ≫ (ρ_ S.obj).inv := by
  have h₁ : f ▷ A' ≫ (α_ A' A A').hom ≫ A' ◁ g =
      (λ_ A').hom ≫ dualIdempotent f g ≫ (ρ_ A').inv := by
    simp only [dualIdempotent, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
      Category.comp_id]
  simp only [DualSplitting.coevaluation, DualSplitting.evaluation, comp_whiskerRight,
    whiskerLeft_comp, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, ← whisker_exchange,
    ← associator_naturality_right_assoc, ← whisker_exchange_assoc, reassoc_of% h₁,
    leftUnitor_naturality_assoc, ← rightUnitor_inv_naturality, ← S.r_i]
  simp only [Category.assoc, Retract.retract_assoc]

end MonoidalCategory

namespace UnitCounitSanity

section CauchyModels

/-- `ModuleCat ℚ` is Cauchy complete: every small colimit exists (Cooke, Example 3.21: for
`V = kMod` Cauchy completeness is idempotent completeness with all direct sums). -/
instance hasAbsoluteColimits_moduleCat_rat : HasAbsoluteColimits.{0} (ModuleCat.{0} ℚ) :=
  ⟨fun _ _ _ => inferInstance⟩

/-- The rank-one idempotent `(a, b) ↦ (a, 0)` on `ℚ²`, as a morphism of `ModuleCat ℚ`. -/
abbrev projIdem : ModuleCat.of ℚ (ℚ × ℚ) ⟶ ModuleCat.of ℚ (ℚ × ℚ) :=
  ModuleCat.ofHom (LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ)

theorem projIdem_idem : projIdem ≫ projIdem = projIdem :=
  ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- Splittings of an idempotent are unique up to isomorphism. -/
def splittingIso {C : Type u} [Category.{v} C] {X Y Y' : C} {p : X ⟶ X}
    (i : Y ⟶ X) (e : X ⟶ Y) (i' : Y' ⟶ X) (e' : X ⟶ Y')
    (h₁ : i ≫ e = 𝟙 Y) (h₂ : e ≫ i = p) (h₁' : i' ≫ e' = 𝟙 Y') (h₂' : e' ≫ i' = p) :
    Y ≅ Y' where
  hom := i ≫ e'
  inv := i' ≫ e
  hom_inv_id := by
    rw [Category.assoc, reassoc_of% h₂', ← h₂, Category.assoc, reassoc_of% h₁, h₁]
  inv_hom_id := by
    rw [Category.assoc, reassoc_of% h₂, ← h₂', Category.assoc, reassoc_of% h₁', h₁']

/-- Test (rank 2): in the Cauchy complete `ModuleCat ℚ` the idempotent `(a, b) ↦ (a, 0)` on
`ℚ²` splits, through `isIdempotentComplete_of_hasAbsoluteColimits`, with image `ℚ`. -/
theorem exists_splitting_projIdem :
    ∃ (Y : ModuleCat.{0} ℚ) (i : Y ⟶ ModuleCat.of ℚ (ℚ × ℚ)) (e : ModuleCat.of ℚ (ℚ × ℚ) ⟶ Y),
      i ≫ e = 𝟙 Y ∧ e ≫ i = projIdem ∧ Nonempty (Y ≅ ModuleCat.of ℚ ℚ) := by
  obtain ⟨Y, i, e, h₁, h₂⟩ :=
    (isIdempotentComplete_of_hasAbsoluteColimits (ModuleCat.{0} ℚ)).idempotents_split _ projIdem
      projIdem_idem
  refine ⟨Y, i, e, h₁, h₂, ⟨splittingIso i e (ModuleCat.ofHom (LinearMap.inl ℚ ℚ ℚ))
    (ModuleCat.ofHom (LinearMap.fst ℚ ℚ ℚ)) h₁ h₂ ?_ ?_⟩⟩
  · exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  · rfl

/-- The empty `Type`-category (the degenerate witness of `Enriched.HasAbsoluteColimits`). -/
instance pEmptyTypeEnriched : EnrichedCategory (Type 0) PEmpty.{1} :=
  Enriched.enrichedCategoryOfIsEmpty (V := Type 0) PEmpty.{1}

theorem enriched_hasAbsoluteColimits_pEmpty :
    Enriched.HasAbsoluteColimits (Type 0) PEmpty.{1} :=
  Enriched.hasAbsoluteColimits_types_of_isEmpty PEmpty.{1}

end CauchyModels

section DualSplittingModels

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- BDSV's `f : 𝟙 ⟶ A' ⊗ A` for a retract `i : X ⟶ A'` of the left member of an exact pairing
`(X, Y)`: the coevaluation followed by the inclusion, `A = Y`. -/
def retractCoev (Y : C) {X A' : C} [ExactPairing X Y] (i : X ⟶ A') : 𝟙_ C ⟶ A' ⊗ Y :=
  η_ X Y ≫ i ▷ Y

/-- BDSV's `g : A ⊗ A' ⟶ 𝟙` for a retraction `r : A' ⟶ X`: the retraction followed by the
evaluation. -/
def retractEv (Y : C) {X A' : C} [ExactPairing X Y] (r : A' ⟶ X) : Y ⊗ A' ⟶ 𝟙_ C :=
  Y ◁ r ≫ ε_ X Y

/-- BDSV's idempotent `(77)` for `(retractCoev Y i, retractEv Y r)` is `r ≫ i` (zigzag on `X`). -/
theorem dualIdempotent_retract (Y : C) {X A' : C} [ExactPairing X Y] (i : X ⟶ A') (r : A' ⟶ X) :
    dualIdempotent (retractCoev Y i) (retractEv Y r) = r ≫ i := by
  simp only [dualIdempotent, retractCoev, retractEv, comp_whiskerRight, whiskerLeft_comp,
    Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
    rightUnitor_naturality, ← associator_naturality_right_assoc, ← whisker_exchange_assoc,
    ← leftUnitor_inv_naturality_assoc, ExactPairing.evaluation_coevaluation_assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]

/-- The splitting of BDSV's idempotent for a retract `X ↪ A' ↠ X` of the left member of an exact
pairing: `A* = X`, `v = i`, `u = r`. -/
def DualSplitting.ofRetract (Y : C) {X A' : C} [ExactPairing X Y] (h : Retract X A') :
    DualSplitting (retractCoev Y h.i) (retractEv Y h.r) where
  obj := X
  retract := h
  r_i := (dualIdempotent_retract Y h.i h.r).symm

/-- `ℚ²` as an object of `FGModuleCat ℚ`. -/
abbrev qTwo : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ (Fin 2 → ℚ)

/-- `A' = ℚ² ⊕ ℚ²` as an object of `FGModuleCat ℚ`. -/
abbrev qTwoSq : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ ((Fin 2 → ℚ) × (Fin 2 → ℚ))

/-- The retract `ℚ² ↪ ℚ² ⊕ ℚ² ↠ ℚ²` onto the first summand. -/
def qTwoRetract : Retract qTwo qTwoSq where
  i := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.inl ℚ (Fin 2 → ℚ) (Fin 2 → ℚ)))
  r := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.fst ℚ (Fin 2 → ℚ) (Fin 2 → ℚ)))
  retract := rfl

/-- BDSV's `f` on `A' = ℚ² ⊕ ℚ²`, `A = (ℚ²)*`. -/
noncomputable abbrev qTwoCoev :
    𝟙_ (FGModuleCat.{0} ℚ) ⟶ qTwoSq ⊗ FGModuleCat.FGModuleCatDual ℚ qTwo :=
  retractCoev (FGModuleCat.FGModuleCatDual ℚ qTwo) qTwoRetract.i

/-- BDSV's `g` on `A' = ℚ² ⊕ ℚ²`, `A = (ℚ²)*`. -/
noncomputable abbrev qTwoEv :
    FGModuleCat.FGModuleCatDual ℚ qTwo ⊗ qTwoSq ⟶ 𝟙_ (FGModuleCat.{0} ℚ) :=
  retractEv (FGModuleCat.FGModuleCatDual ℚ qTwo) qTwoRetract.r

/-- A model of `DualSplitting`: in `FGModuleCat ℚ`, BDSV's idempotent `(77)` on `A' = ℚ² ⊕ ℚ²`
built from `(f, g) = (qTwoCoev, qTwoEv)` is the projection onto the first summand; its splitting
`A* = ℚ²` is the dual of `A = (ℚ²)*` (BDSV §4.5, (77)–(78)). -/
noncomputable def qTwoDualSplitting : DualSplitting qTwoCoev qTwoEv :=
  DualSplitting.ofRetract (FGModuleCat.FGModuleCatDual ℚ qTwo) qTwoRetract

/-- The split object `A*` is two-dimensional. -/
theorem finrank_qTwoDualSplitting_obj : Module.finrank ℚ qTwoDualSplitting.obj = 2 := by
  show Module.finrank ℚ (Fin 2 → ℚ) = 2
  simp

/-- `A'` is four-dimensional, so `A*` is a proper summand. -/
theorem finrank_qTwoSq : Module.finrank ℚ qTwoSq = 4 := by
  show Module.finrank ℚ ((Fin 2 → ℚ) × (Fin 2 → ℚ)) = 4
  simp [Module.finrank_prod]

/-- The split idempotent is not the identity of `A'` (it kills `(0, (1, 1))`). -/
theorem dualIdempotent_qTwo_ne_id : dualIdempotent qTwoCoev qTwoEv ≠ 𝟙 qTwoSq := by
  rw [dualIdempotent_retract]
  intro h
  have h' := congrArg
    (fun φ : qTwoSq ⟶ qTwoSq => (φ.hom.hom ((0 : Fin 2 → ℚ), fun _ => (1 : ℚ))).2 0) h
  exact zero_ne_one h'

end DualSplittingModels

end UnitCounitSanity

namespace UnitCounitSanity.TypeSelfColim

attribute [local instance] MonoidalClosed.enrichedCategorySelf

/-- Evaluate an element of the internal hom of `Type`. -/
abbrev ev {X Y : Type} (f : (ihom X).obj Y) (x : X) : Y :=
  TypeCat.homEquiv (X := X) (Y := Y) f x

theorem ihom_ext {X Y : Type} {f g : (ihom X).obj Y} (h : ∀ x, ev f x = ev g x) : f = g :=
  TypeCat.homEquiv.injective (funext h)

/-- An element of the internal hom of `Type` from a function. -/
abbrev lam {X Y : Type} (f : X → Y) : (ihom X).obj Y := TypeCat.homEquiv.symm f

variable {D : Type} [EnrichedCategory Type D] (W : EnrichedFunctor Type Dᵒᵖ Type)
  (F : EnrichedFunctor Type D Type)

/-- The relation `(f^* w', x) ~ (w', f_* x)` generating the weighted colimit in `Type`. -/
inductive ColimRel : (Σ d : D, W.obj (op d) × F.obj d) → (Σ d : D, W.obj (op d) × F.obj d) →
    Prop
  | mk (d d' : D) (f : EnrichedCategory.Hom (V := Type) d d') (w : W.obj (op d'))
      (x : F.obj d) :
      ColimRel ⟨d, ev (W.map (op d') (op d) f) w, x⟩ ⟨d', w, ev (F.map d d' f) x⟩

/-- The weighted colimit in `Type`: `Σ d, W d × F d` modulo the `D`-action. -/
def ColimPt : Type := Quot (ColimRel W F)

/-- The weighted colimit cocone in `Type`, with legs the quotient map. -/
def colimCocone : Enriched.WeightedCocone W F where
  pt := ColimPt W F
  ι d := ↾fun w ↦ lam fun x ↦ Quot.mk _ ⟨d, w, x⟩
  naturality d d' := by
    ext ⟨f, w⟩
    exact ihom_ext fun x ↦ Quot.sound (ColimRel.mk d d' f w x)

theorem isColimit_colimCocone : (colimCocone W F).IsColimit := by
  intro A m ν hν
  have hν' : ∀ d d' f w a x, ev (ν d (ev (W.map (op d') (op d) f) w, a)) x =
      ev (ν d' (w, a)) (ev (F.map d d' f) x) := fun d d' f w a x ↦
    congrArg (fun φ ↦ ev (φ (f, (w, a))) x) (hν d d')
  refine ⟨↾fun a ↦ lam (Quot.lift (fun p ↦ ev (ν p.1 (p.2.1, a)) p.2.2) ?_),
    fun d ↦ ?_, fun g hg ↦ ?_⟩
  · rintro _ _ ⟨d, d', f, w, x⟩
    exact hν' d d' f w a x
  · ext ⟨w, a⟩
    exact ihom_ext fun x ↦ rfl
  · ext a
    refine ihom_ext (Quot.ind fun ⟨d, w, x⟩ ↦ ?_)
    exact congrArg (fun φ ↦ ev (φ (w, a)) x) (hg d)

end UnitCounitSanity.TypeSelfColim

namespace Enriched

section TypeSelfCauchyComplete

attribute [local instance] MonoidalClosed.enrichedCategorySelf

open UnitCounitSanity.TypeSelfColim in
/-- `Type`, enriched over itself, satisfies `Enriched.HasAbsoluteColimits` (a non-degenerate
instance): the self-enriched `Type` is Cauchy complete, since it is `Type`-cocomplete (every
weighted colimit exists, with `colim_W F` the quotient of `Σ d, W d × F d` by the `D`-action).

See more: Cooke, Excision of skein categories and factorisation homology, Definition 3.20.
Catalogue: qt-def-cauchy-complete-category. -/
theorem typeSelf_prepWitness : Enriched.HasAbsoluteColimits Type Type :=
  letI : Enriched.HasWeightedColimits Type Type :=
    ⟨fun _ _ W F ↦ ⟨⟨colimCocone W F, isColimit_colimCocone W F⟩⟩⟩
  hasAbsoluteColimits_of_hasWeightedColimits Type

end TypeSelfCauchyComplete

end Enriched

namespace UnitCounitSanity

section AdjunctionAgreement

variable {C : Type u₁} [Category.{v} C] {D : Type u₂} [Category.{w} D] {F : C ⥤ D} {G : D ⥤ C}

/-- Agreement of Mathlib's `Adjunction.unit` with Lurie's unit (pp. 38–39): `u_C` is
`φ_{C,F(C)}(id_{F(C)})`, and the map `Hom_D(F(C), D) → Hom_C(C, G(D))`, `h ↦ G(h) ∘ u_C`, induced by
the unit is the adjunction bijection `φ_{C,D}` (so it is bijective).

Catalogue: qt-def-unit-of-an-adjunction. -/
theorem adjunction_unit_agreement (adj : F ⊣ G) (X : C) :
    (Adjunction.unit adj).app X = adj.homEquiv X (F.obj X) (𝟙 (F.obj X)) ∧
      (∀ (Y : D) (h : F.obj X ⟶ Y),
        adj.homEquiv X Y h = (Adjunction.unit adj).app X ≫ G.map h) ∧
      ∀ Y : D, Function.Bijective
        (fun h : F.obj X ⟶ Y => (Adjunction.unit adj).app X ≫ G.map h) :=
  ⟨(adj.homEquiv_id X).symm, fun _ _ => rfl, fun Y => (adj.homEquiv X Y).bijective⟩

/-- Agreement of Mathlib's `Adjunction.counit` with Lurie's counit (p. 39): the map
`Hom_C(C, G(D)) → Hom_D(F(C), D)`, `f ↦ v_D ∘ F(f)`, induced by the counit is the inverse of the
adjunction bijection, hence bijective, and `v_D` is the image of `id_{G(D)}`.

Catalogue: qt-def-counit-of-an-adjunction. -/
theorem adjunction_counit_agreement (adj : F ⊣ G) (Y : D) :
    (Adjunction.counit adj).app Y = (adj.homEquiv (G.obj Y) Y).symm (𝟙 (G.obj Y)) ∧
      (∀ (X : C) (f : X ⟶ G.obj Y),
        (adj.homEquiv X Y).symm f = F.map f ≫ (Adjunction.counit adj).app Y) ∧
      ∀ X : C, Function.Bijective
        (fun f : X ⟶ G.obj Y => F.map f ≫ (Adjunction.counit adj).app Y) :=
  ⟨by simp [Adjunction.homEquiv_counit], fun _ _ => rfl,
    fun X => (adj.homEquiv X Y).symm.bijective⟩

end AdjunctionAgreement

end UnitCounitSanity

end CategoryTheory

namespace CategoryTheory

namespace UnitCounitSanity

section ValueFacts

/-- Both truth values of `Limits.IsAbsoluteWeight` on explicit weights: the terminal weight on the
walking idempotent is absolute, the weight on the empty category `Discrete PEmpty` is not. This
rules out both junk values ⸤always True⸥ and ⸤always False⸥.
Catalogue: qt-def-cauchy-complete-category. -/
theorem isAbsoluteWeight_test :
    Limits.IsAbsoluteWeight.{0, 1, 0} IdempotentWeight.idemWeight ∧
      ¬ Limits.IsAbsoluteWeight.{0, 1, 0}
        ((Functor.const (Discrete PEmpty.{1})ᵒᵖ).obj PUnit.{1}) := by
  have : IsEmpty (Discrete PEmpty.{1}) := ⟨fun j => j.as.elim⟩
  exact ⟨IdempotentWeight.idemWeight_isAbsolute, not_isAbsoluteWeight_of_isEmpty _⟩

attribute [local instance] MonoidalClosed.enrichedCategorySelf

/-- The empty `ModuleCat ℚ`-category. -/
instance pEmptyModuleCatEnriched : EnrichedCategory (ModuleCat.{0} ℚ) PEmpty.{1} :=
  Enriched.enrichedCategoryOfIsEmpty (V := ModuleCat.{0} ℚ) PEmpty.{1}

/-- The (empty) weight on the empty `ModuleCat ℚ`-category. -/
def emptyWeightModuleCat :
    EnrichedFunctor (ModuleCat.{0} ℚ) PEmpty.{1}ᵒᵖ (ModuleCat.{0} ℚ) where
  obj x := x.unop.elim
  map x := x.unop.elim
  map_id x := x.unop.elim
  map_comp x := x.unop.elim

/-- The (empty) weight on the empty `Type`-category. -/
def emptyWeightType : EnrichedFunctor (Type 0) PEmpty.{1}ᵒᵖ (Type 0) where
  obj x := x.unop.elim
  map x := x.unop.elim
  map_id x := x.unop.elim
  map_comp x := x.unop.elim

/-- Both truth values of `Enriched.IsAbsoluteWeight` on explicit weights: the empty weight is
absolute over `V = ModuleCat ℚ` (its colimit is the zero module) and not absolute over
`V = Type` (the `V`-functor constant at `PUnit` does not preserve `PEmpty`). This rules out both
junk values ⸤always True⸥ and ⸤always False⸥.
Catalogue: qt-def-cauchy-complete-category. -/
theorem enriched_isAbsoluteWeight_test :
    Enriched.IsAbsoluteWeight.{1} emptyWeightModuleCat ∧
      ¬ Enriched.IsAbsoluteWeight.{1} emptyWeightType :=
  ⟨Enriched.isAbsoluteWeight_moduleCat_of_isEmpty ℚ emptyWeightModuleCat,
    Enriched.not_isAbsoluteWeight_types_of_isEmpty emptyWeightType⟩

/-- The empty diagram into the self-enriched `Type`. -/
def emptyFunctorType : EnrichedFunctor (Type 0) PEmpty.{1} (Type 0) where
  obj := isEmptyElim
  map x := isEmptyElim x
  map_id x := isEmptyElim x
  map_comp x := isEmptyElim x

/-- The `emptyWeightType`-weighted cocone with vertex `PEmpty` (a weighted colimit). -/
def emptyCoconeType : Enriched.WeightedCocone emptyWeightType emptyFunctorType where
  pt := PEmpty
  ι d := isEmptyElim d
  naturality d := isEmptyElim d

/-- The value of `WeightedCocone.map` on the cocone `emptyCoconeType` (vertex `PEmpty`) and the
`V`-functor constant at `PUnit`: the vertex is `PUnit`, not the vertex `PEmpty` of the original
cocone, and the image is not a weighted colimit (unlike `emptyCoconeType`). This rules out a
value that ignores `G`.
Catalogue: qt-def-cauchy-complete-category. -/
theorem weightedCocone_map_test :
    (Enriched.WeightedCocone.map emptyCoconeType
        (Enriched.constPUnitFunctor (Type 0))).pt = PUnit.{1} ∧
      ¬ (Enriched.WeightedCocone.map emptyCoconeType
        (Enriched.constPUnitFunctor (Type 0))).IsColimit := by
  refine ⟨rfl, fun h => ?_⟩
  obtain ⟨g, -⟩ := h PUnit.{1} PEmpty.{1} (fun d => isEmptyElim d) (fun d => isEmptyElim d)
  have x : PUnit.{1} ⟶ PEmpty.{1} := g PUnit.unit
  exact (x PUnit.unit).elim

end ValueFacts

end UnitCounitSanity

end CategoryTheory
