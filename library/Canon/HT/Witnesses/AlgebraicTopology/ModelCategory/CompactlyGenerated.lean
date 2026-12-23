import Canon.AlgebraicTopology.ModelCategory.CompactlyGenerated
import Mathlib.AlgebraicTopology.ModelCategory.Instances
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Presentable.IsCardinalFiltered
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.Topology.Category.TopCat.Limits.Basic
import Mathlib.Topology.CompactOpen

open CategoryTheory Limits HomotopicalAlgebra
open MorphismProperty MonoidalCategory Opposite

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.ModelCategory.CompactlyGenerated

section CofibrationHypothesis

/-- The class consisting of the single map `S⁻¹ = ∅ ⟶ D⁰ = *` of spaces, the generating
cofibration of dimension `0`. -/
def cellZero :
    MorphismProperty TopCat.{0} :=
  MorphismProperty.ofHoms fun _ : Unit ↦
    (TopCat.ofHom
      ⟨PEmpty.elim, continuous_of_discreteTopology⟩ : TopCat.of PEmpty ⟶ TopCat.of PUnit)

/-- Any map belonging to `cellZero` starts at an empty space. -/
theorem isEmpty_of_cellZero {S T : TopCat.{0}} {u : S ⟶ T} (hu : cellZero u) :
    IsEmpty S := by
  unfold cellZero at hu
  rw [MorphismProperty.ofHoms_iff] at hu
  obtain ⟨_, e⟩ := hu
  have hS : S = TopCat.of PEmpty := congrArg Arrow.left e
  subst hS
  exact ⟨fun s ↦ PEmpty.elim s⟩

/-- Any coproduct of maps belonging to `cellZero` starts at an empty space. -/
theorem isEmpty_of_coproducts {S T : TopCat.{0}} {u : S ⟶ T}
    (hu : MorphismProperty.coproducts.{0} cellZero u) :
    IsEmpty S := by
  rw [MorphismProperty.coproducts_iff] at hu
  obtain ⟨ι, hι⟩ := hu
  induction hι with
  | mk K L c d hc hd α hα =>
    refine ⟨fun s ↦ ?_⟩
    obtain ⟨k, z, _⟩ :=
      Types.jointly_surjective_of_isColimit (isColimitOfPreserves (forget TopCat) hc) s
    have hk := isEmpty_of_cellZero (hα k)
    exact hk.false z

/-- Pushing out a map whose source is empty yields an h-cofibration, for spaces acting on
themselves. A homotopy is regarded as a map into the path space `C(I, Y)`; on `E` it is the
prescribed one, on the added points it is constant, and the pushout property glues the two. -/
theorem isHCofibration_of_isPushout {K L X Z : TopCat.{0}}
    {u : K ⟶ X} {v : K ⟶ L} {i : X ⟶ Z} {w : L ⟶ Z}
    (po : IsPushout u v i w) [IsEmpty K] :
    IsHCofibration i := by
  intro W f H hH
  let paths : TopCat.{0} := TopCat.of C(TopCat.I.{0}, W)
  let flipX : C(X × TopCat.I.{0}, TopCat.I.{0} × X) := ⟨Prod.swap, continuous_swap⟩
  let flipZ : C(TopCat.I.{0} × Z, Z × TopCat.I.{0}) := ⟨Prod.swap, continuous_swap⟩
  let onX : X ⟶ paths := TopCat.ofHom (ContinuousMap.curry (H.hom.comp flipX))
  let onL : L ⟶ paths :=
    TopCat.ofHom (ContinuousMap.curry
      ((w ≫ f).hom.comp (ContinuousMap.fst : C(L × TopCat.I.{0}, L))))
  let glue : Z ⟶ paths := po.desc onX onL (by ext k; exact isEmptyElim k)
  have glueX : i ≫ glue = onX := po.inl_desc onX onL _
  have glueL : w ≫ glue = onL := po.inr_desc onX onL _
  -- the glued homotopy starts at `f`
  let start : paths ⟶ W := TopCat.ofHom ⟨fun c ↦ c 0, continuous_eval_const _⟩
  have glueStart : glue ≫ start = f := by
    refine po.hom_ext ?_ ?_
    · rw [← Category.assoc, glueX]
      ext x
      exact ConcreteCategory.congr_hom hH x
    · rw [← Category.assoc, glueL]
      rfl
  refine ⟨TopCat.ofHom
    ((ContinuousMap.uncurry glue.hom).comp flipZ), ?_, ?_⟩
  · ext ⟨t, x⟩
    exact congrArg (fun c : paths ↦ c t) (ConcreteCategory.congr_hom glueX x)
  · ext z
    exact ConcreteCategory.congr_hom glueStart z

/-- Spaces, acting on themselves by `×` and with `U = 𝟭 TopCat`, satisfy the Cofibration
Hypothesis for the generating cofibration `S⁻¹ = ∅ ⟶ D⁰ = *` of dimension `0`. Indeed a cobase
change of a coproduct of copies of `∅ ⟶ *` attaches a discrete set of points, which is an
h-cofibration, while the identity functor preserves every colimit.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Cofibration
Hypothesis 5.3 (for `A = C` the spaces). -/
theorem cofibrationHypothesis_cellZero : CofibrationHypothesis.{0}
    (𝟭 TopCat.{0}) cellZero := by
  refine ⟨?_, fun _ _ ↦ inferInstance⟩
  rintro X Z i ⟨K, L, v, u, w, hv, po⟩
  have : IsEmpty K := isEmpty_of_coproducts hv
  exact isHCofibration_of_isPushout po

end CofibrationHypothesis

section TruncatedSet

/-- Injections of types lift on the left against surjections. -/
theorem types_hasLiftingProperty {S T U V : Type} (m : S ⟶ T) (e : U ⟶ V)
    (hm : Function.Injective m) (he : Function.Surjective e) :
    HasLiftingProperty m e := by
  refine ⟨fun {a b} sq ↦ ?_⟩
  -- every point of `T` has an admissible value, and the lift chooses one
  have pick (t : T) : ∃ x : U, e x = b t ∧ ∀ s : S, m s = t → a s = x := by
    rcases Classical.em (∃ s : S, m s = t) with ⟨s, rfl⟩ | hn
    · have comm := ConcreteCategory.congr_hom sq.w s
      exact ⟨a s, comm, fun s' hs ↦ by rw [hm hs]⟩
    · obtain ⟨x, hx⟩ := he (b t)
      exact ⟨x, hx, fun s hs ↦ (hn ⟨s, hs⟩).elim⟩
  choose d hd hd' using pick
  refine ⟨⟨CommSq.LiftStruct.mk (TypeCat.ofHom d) ?_ ?_⟩⟩
  · ext s
    exact (hd' (m s) s rfl).symm
  · ext t
    exact hd t

/-- A map with empty target lifts on the left against any map of types. -/
theorem types_hasLiftingProperty_of_isEmpty {S T U V : Type} (m : S ⟶ T) (e : U ⟶ V)
    [IsEmpty T] : HasLiftingProperty m e := by
  refine ⟨fun _ ↦ ⟨⟨CommSq.LiftStruct.mk (TypeCat.ofHom fun t ↦ isEmptyElim t) ?_ ?_⟩⟩⟩
  · ext s
    exact isEmptyElim (m s)
  · ext t
    exact isEmptyElim t

/-- The weak equivalences for the (−1)-truncated model structure on `Type`: a map counts
as one when its source and target are both nonempty or both empty. -/
abbrev truncWeakEquivalences :
    CategoryWithWeakEquivalences Type :=
  ⟨fun S T _ ↦ (Nonempty S ↔ Nonempty T)⟩

/-- The fibrations for the (−1)-truncated model structure: maps with empty source,
together with all surjections. -/
abbrev truncFibrations :
    CategoryWithFibrations Type :=
  ⟨fun S _ e ↦ IsEmpty S ∨ Function.Surjective e⟩

/-- The cofibrations for the (−1)-truncated model structure: the monomorphisms, that is,
the injections. -/
abbrev truncCofibrations :
    CategoryWithCofibrations Type := ⟨MorphismProperty.monomorphisms Type⟩

attribute [local instance] truncWeakEquivalences
attribute [local instance] truncFibrations truncCofibrations

/-- What it means to be a (−1)-truncated weak equivalence. -/
theorem trunc_weakEquivalences_iff {S T : Type} (u : S ⟶ T) :
    weakEquivalences Type u ↔ (Nonempty S ↔ Nonempty T) :=
  Iff.rfl

/-- What it means to be a (−1)-truncated fibration. -/
theorem trunc_fibrations_iff {S T : Type} (u : S ⟶ T) :
    fibrations Type u ↔ IsEmpty S ∨ Function.Surjective u :=
  Iff.rfl

/-- Being a (−1)-truncated cofibration amounts to injectivity. -/
theorem trunc_cofibrations_iff {S T : Type} (u : S ⟶ T) :
    cofibrations Type u ↔ Function.Injective u :=
  mono_iff_injective u

/-- Every (−1)-truncated trivial fibration is surjective. -/
theorem trunc_surjective_of_trivialFibration {S T : Type} (u : S ⟶ T)
    (hu : trivialFibrations Type u) :
    Function.Surjective u := by
  obtain ⟨hfib, hweq⟩ := hu
  intro t
  obtain hS | hsurj := (trunc_fibrations_iff u).1 hfib
  · obtain ⟨s⟩ := ((trunc_weakEquivalences_iff u).1 hweq).2 ⟨t⟩
    exact (hS.false s).elim
  · exact hsurj t

/-- Being a (−1)-truncated trivial fibration amounts to surjectivity. -/
theorem trunc_trivialFibrations_iff {S T : Type} (u : S ⟶ T) :
    trivialFibrations Type u ↔ Function.Surjective u := by
  constructor
  · exact trunc_surjective_of_trivialFibration u
  · intro hu
    refine ⟨Or.inr hu, ?_⟩
    refine (trunc_weakEquivalences_iff u).2 ⟨fun ⟨s⟩ ↦ ⟨u s⟩, fun ⟨t⟩ ↦ ?_⟩
    obtain ⟨s, _⟩ := hu t
    exact ⟨s⟩

/-- Two-out-of-three for the (−1)-truncated weak equivalences. -/
instance trunc_twoOutOfThree :
    (weakEquivalences Type).HasTwoOutOfThreeProperty where
  comp_mem _ _ hu hv := Iff.trans hu hv
  of_postcomp _ _ hv huv := Iff.trans huv (Iff.symm hv)
  of_precomp _ _ hu huv := Iff.trans (Iff.symm hu) huv

/-- A retract of a (−1)-truncated weak equivalence is again one. -/
instance trunc_weakEquivalences_retracts :
    (weakEquivalences Type).IsStableUnderRetracts :=
  ⟨fun {_ _ _ _ _ _} ρ hv ↦ by
    refine ⟨fun ⟨s⟩ ↦ ?_, fun ⟨t⟩ ↦ ?_⟩
    · obtain ⟨t⟩ := hv.1 ⟨ρ.i.left s⟩
      exact ⟨ρ.r.right t⟩
    · obtain ⟨s⟩ := hv.2 ⟨ρ.i.right t⟩
      exact ⟨ρ.r.left s⟩⟩

/-- A retract of a (−1)-truncated fibration is again one. -/
instance trunc_fibrations_retracts :
    (fibrations Type).IsStableUnderRetracts :=
  ⟨fun {_ _ _ _ u v} ρ hv ↦ by
    rcases hv with hnone | honto
    · exact Or.inl ⟨fun s ↦ hnone.false (ρ.i.left s)⟩
    · refine Or.inr fun t ↦ ?_
      obtain ⟨z, hz⟩ := honto (ρ.i.right t)
      have comm := ConcreteCategory.congr_hom ρ.r.w z
      have retr := ConcreteCategory.congr_hom ρ.retract_right t
      have hcomm : u (ρ.r.left z) = ρ.r.right (v z) := comm
      have hretr : ρ.r.right (ρ.i.right t) = t := retr
      exact ⟨ρ.r.left z,
        hcomm.trans ((congrArg (fun x ↦ ρ.r.right x) hz).trans hretr)⟩⟩

/-- A retract of a (−1)-truncated cofibration is again one. -/
instance trunc_cofibrations_retracts :
    (cofibrations Type).IsStableUnderRetracts := by
  change (MorphismProperty.monomorphisms Type).IsStableUnderRetracts
  infer_instance

/-- The lifting axiom CM4a, for a trivial cofibration and a fibration. -/
theorem trunc_cm4a {S T U V : Type} (m : S ⟶ T) (e : U ⟶ V)
    [Cofibration m] [WeakEquivalence m] [Fibration e] :
    HasLiftingProperty m e := by
  have hweq := (trunc_weakEquivalences_iff m).1 (mem_weakEquivalences m)
  obtain hU | honto := (trunc_fibrations_iff e).1 (mem_fibrations e)
  · refine ⟨fun {a b} sq ↦ ?_⟩
    have : IsEmpty T := by
      refine ⟨fun t ↦ ?_⟩
      obtain ⟨s⟩ := hweq.2 ⟨t⟩
      exact hU.false (a s)
    exact (types_hasLiftingProperty_of_isEmpty m e).sq_hasLift sq
  · exact types_hasLiftingProperty m e ((trunc_cofibrations_iff m).1 (mem_cofibrations m)) honto

/-- The lifting axiom CM4b, for a cofibration and a trivial fibration. -/
theorem trunc_cm4b {S T U V : Type} (m : S ⟶ T) (e : U ⟶ V)
    [Cofibration m] [Fibration e] [WeakEquivalence e] :
    HasLiftingProperty m e := by
  have honto : Function.Surjective e :=
    trunc_surjective_of_trivialFibration e ⟨mem_fibrations e, mem_weakEquivalences e⟩
  exact types_hasLiftingProperty m e ((trunc_cofibrations_iff m).1 (mem_cofibrations m)) honto

/-- The factorization axiom CM5a; `f : X ⟶ Y` factors through `X ⊕ (X × Y)` as a trivial
cofibration and then a fibration. -/
instance trunc_cm5a :
    (trivialCofibrations Type).HasFactorization (fibrations Type) :=
  ⟨fun {S T} u ↦ by
    refine ⟨⟨S ⊕ (S × T), TypeCat.ofHom Sum.inl,
      TypeCat.ofHom (Sum.elim (fun s ↦ u s) (fun st ↦ st.2)),
      by ext; rfl,
      ⟨(trunc_cofibrations_iff _).2 Sum.inl_injective, ⟨fun ⟨s⟩ ↦ ⟨Sum.inl s⟩, ?_⟩⟩, ?_⟩⟩
    · rintro ⟨s | ⟨s, _⟩⟩
      · exact ⟨s⟩
      · exact ⟨s⟩
    · rcases isEmpty_or_nonempty S with hS | ⟨⟨s⟩⟩
      · exact Or.inl ⟨fun z ↦ z.elim (fun s ↦ hS.false s) (fun st ↦ hS.false st.1)⟩
      · exact Or.inr fun t ↦ ⟨Sum.inr (s, t), rfl⟩⟩

/-- The factorization axiom CM5b; `f : X ⟶ Y` factors through `X ⊕ Y` as a cofibration
and then a trivial fibration. -/
instance trunc_cm5b :
    (cofibrations Type).HasFactorization (trivialFibrations Type) :=
  ⟨fun {S T} u ↦ by
    refine ⟨⟨S ⊕ T, TypeCat.ofHom Sum.inl, TypeCat.ofHom (Sum.elim (fun s ↦ u s) id),
      by ext; rfl, (trunc_cofibrations_iff _).2 Sum.inl_injective, ?_⟩⟩
    exact (trunc_trivialFibrations_iff _).2 fun t ↦ ⟨Sum.inr t, rfl⟩⟩

/-- The model structure on `Type` presenting (−1)-truncated types. Its cofibrations are the
injections, its weak equivalences the maps `f : X ⟶ Y` for which `Nonempty X ↔ Nonempty Y`, and
its fibrations the maps that are surjective or have empty source. -/
abbrev truncModelCategory :
    ModelCategory Type where
  cm4a := trunc_cm4a
  cm4b := trunc_cm4b

attribute [local instance]
  truncModelCategory

/-- The class of the one generating cofibration, `∅ ⟶ 1`. -/
def truncI :
    MorphismProperty Type :=
  MorphismProperty.ofHoms fun _ : Unit ↦
    (TypeCat.ofHom PEmpty.elim : PEmpty ⟶ PUnit)

/-- The class of the one generating trivial cofibration, the map `1 ⟶ 2` with value
`false`. -/
def truncJ :
    MorphismProperty Type :=
  MorphismProperty.ofHoms fun _ : Unit ↦
    (TypeCat.ofHom fun _ ↦ false : PUnit ⟶ Bool)

/-- Lifting on the right against `∅ ⟶ 1` characterizes the trivial fibrations, i.e. the
surjections. -/
theorem truncI_rlp :
    truncI.rlp = trivialFibrations Type := by
  ext U V e
  rw [trunc_trivialFibrations_iff, truncI, rlp_ofHoms_iff_hasLiftingProperty]
  constructor
  · intro hlp t
    have square : CommSq
        (TypeCat.ofHom PEmpty.elim : PEmpty ⟶ U)
        (TypeCat.ofHom PEmpty.elim : PEmpty ⟶ PUnit)
        e (TypeCat.ofHom fun _ ↦ t) :=
      ⟨by ext z; exact z.elim⟩
    have ht := ConcreteCategory.congr_hom square.fac_right PUnit.unit
    exact ⟨square.lift PUnit.unit, ht⟩
  · intro honto
    exact types_hasLiftingProperty _ e (fun z ↦ z.elim) honto

/-- Lifting on the right against `1 ⟶ 2` characterizes the fibrations. -/
theorem truncJ_rlp :
    truncJ.rlp = fibrations Type := by
  ext U V e
  rw [trunc_fibrations_iff, truncJ, rlp_ofHoms_iff_hasLiftingProperty]
  constructor
  · intro hlp
    rcases isEmpty_or_nonempty U with hU | ⟨⟨s⟩⟩
    · exact Or.inl hU
    · refine Or.inr fun t ↦ ?_
      have square : CommSq
          (TypeCat.ofHom fun _ ↦ s : PUnit ⟶ U)
          (TypeCat.ofHom fun _ ↦ false : PUnit ⟶ Bool)
          e (TypeCat.ofHom fun c ↦ if c then t else e s) :=
        ⟨by ext; rfl⟩
      have ht := ConcreteCategory.congr_hom square.fac_right true
      exact ⟨square.lift true, ht⟩
  · rintro (hU | honto)
    · exact ⟨fun {a _} _ ↦ (hU.false (a PUnit.unit)).elim⟩
    · exact types_hasLiftingProperty _ e (fun _ _ _ ↦ rfl) honto

/-- Finite types are small relative to any class of maps of `Type`. They are finitely
presentable, and a `μ`-sequence with `μ` regular is a filtered diagram. -/
theorem isSmallRelativeTo_of_finite
    (P : MorphismProperty Type) (S : Type) [Finite S] :
    MorphismProperty.IsSmallRelativeTo.{0} P S := by
  have regular := Cardinal.fact_isRegular_aleph0.{0}
  refine ⟨Cardinal.aleph0, regular, fun κ _ hκ D _ _ ↦ ?_⟩
  have small : HasCardinalLT S Cardinal.aleph0.{0} :=
    (hasCardinalLT_aleph0_iff _).2 inferInstance
  have presentable : IsFinitelyPresentable.{0} S := small.isCardinalPresentable
  have filtered : IsCardinalFiltered κ.ord.ToType Cardinal.aleph0 :=
    IsCardinalFiltered.of_le _ hκ
  have preserves :=
    (coyoneda.obj (op S)).preservesColimitsOfShape_of_isCardinalAccessible
      Cardinal.aleph0 κ.ord.ToType
  infer_instance

/-- Generators for the (−1)-truncated model structure on `Type`: the cofibration `∅ ⟶ 1` and the
trivial cofibration `1 ⟶ 2`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Example C.1.4.
See more: Schwede, Symmetric spectra, Definition 1.3 (the definition); Antolín-Camarena–Barthel, The
nine model category structures on the category of sets, arXiv:2508.15731, Theorem 4.3 (row:
cofibrations inj, homotopy category (−1)-types) (the model structure). -/
def truncCofibrantGenerators :
    ModelCategory.CofibrantGenerators.{0} Type where
  I := truncI
  J := truncJ
  isSmall_I := by
    unfold truncI
    infer_instance
  isSmall_J := by
    unfold truncJ
    infer_instance
  rlp_I := truncI_rlp
  rlp_J := truncJ_rlp
  isSmallRelativeTo_I _ _ _ hu := by
    obtain ⟨_⟩ := hu
    refine isSmallRelativeTo_of_finite _ _
  isSmallRelativeTo_J _ _ _ hu := by
    obtain ⟨_⟩ := hu
    refine isSmallRelativeTo_of_finite _ _

/-- `Type` has all limits and colimits, and its (−1)-truncated model structure is cofibrantly
generated, with `I = {∅ ⟶ 1}` and `J = {1 ⟶ 2}`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Example C.1.4.
See more: Schwede, Symmetric spectra, Definition 1.3 (the definition); Antolín-Camarena–Barthel, The
nine model category structures on the category of sets, arXiv:2508.15731, Theorem 4.3 (row:
cofibrations inj, homotopy category (−1)-types) (the model structure); Schwede–Shipley, Algebras and
modules in monoidal model categories, arXiv:math/9801082; Goerss–Schemmerhorn, Model Categories and
Simplicial Methods, arXiv:math/0609537. -/
theorem isCofibrantlyGenerated_truncModelCategory : ModelCategory.IsCofibrantlyGenerated.{0}
    Type := by
  refine ⟨?_, ?_, ⟨truncCofibrantGenerators⟩⟩
  · infer_instance
  · infer_instance

/-- Any two elements of the terminal type agree. -/
theorem terminal_types_subsingleton : Subsingleton (⊤_ Type) := by
  refine ⟨fun a b ↦ ?_⟩
  have same : (TypeCat.ofHom (fun _ ↦ a) : PUnit.{1} ⟶ (⊤_ Type)) = TypeCat.ofHom (fun _ ↦ b) :=
    terminal.hom_ext _ _
  exact ConcreteCategory.congr_hom same PUnit.unit

/-- All objects of the (−1)-truncated model structure are fibrant. -/
theorem trunc_isFibrant (S : Type) :
    IsFibrant S := by
  rw [isFibrant_iff, fibration_iff]
  refine (trunc_fibrations_iff _).2 ?_
  rcases isEmpty_or_nonempty S with hS | ⟨⟨s⟩⟩
  · exact Or.inl hS
  · exact Or.inr fun _ ↦ ⟨s, terminal_types_subsingleton.allEq _ _⟩

/-- The functor `X ↦ X ⊕ (X × 1)`, the object through which `X ⟶ 1` is functorially
factored. -/
@[simps]
def truncReplacement :
    Type ⥤ Type where
  obj S := S ⊕ (S × PUnit.{1})
  map u := TypeCat.ofHom (Sum.map u (Prod.map u id))
  map_id _ := by
    ext z
    rcases z with s | ⟨s, c⟩ <;> rfl
  map_comp _ _ := by
    ext z
    rcases z with s | ⟨s, c⟩ <;> rfl

/-- A fibrant replacement functor for the (−1)-truncated model structure on `Type`. It comes from
factoring `X ⟶ 1` functorially as a trivial cofibration and a fibration,
`X ⟶ X ⊕ (X × 1) ⟶ 1`: thus `K X = X ⊕ (X × 1)` and `i_X = inl`, which is a weak equivalence
because `K X` is empty exactly when `X` is.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Example C.1.4.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 4.1.6 (the definition);
Antolín-Camarena–Barthel, The nine model category structures on the category of sets,
arXiv:2508.15731, Theorem 4.3 (row: cofibrations inj, homotopy category (−1)-types) (the model
structure). -/
def truncFibrantReplacementFunctor :
    FibrantReplacementFunctor Type where
  functor := truncReplacement
  ι := { app _ := TypeCat.ofHom Sum.inl }
  isFibrant_obj _ := trunc_isFibrant _
  weakEquivalence_ι_app S := by
    rw [weakEquivalence_iff]
    refine (trunc_weakEquivalences_iff _).2 ⟨?_, ?_⟩
    · rintro ⟨s⟩
      exact ⟨Sum.inl s⟩
    · rintro ⟨s | ⟨s, _⟩⟩
      · exact ⟨s⟩
      · exact ⟨s⟩

end TruncatedSet

end CompactlyGenerated

end HT.Witnesses.AlgebraicTopology.ModelCategory
