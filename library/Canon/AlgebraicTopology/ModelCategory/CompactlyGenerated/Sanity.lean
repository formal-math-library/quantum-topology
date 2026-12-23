import Canon.AlgebraicTopology.ModelCategory.CompactlyGenerated
import Canon.AlgebraicTopology.Spectrum.SModule.CellAlgebra
import Canon.Lemmas.ComplementaryLemmas.CompactSpaces
import Canon.Lemmas.ComplementaryLemmas.TrivialModelStructure
import Mathlib.AlgebraicTopology.ModelCategory.Instances
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Presentable.IsCardinalFiltered
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting
import Mathlib.CategoryTheory.Types.Monomorphisms
import Mathlib.Topology.Category.TopCat.Adjunctions
import Mathlib.Topology.Category.TopCat.Limits.Basic
import Mathlib.Topology.Category.TopCat.Monoidal
import Mathlib.Topology.CompactOpen

universe w w' v u v₁ u₁

open CategoryTheory
open MonoidalCategory Limits
open Opposite HomotopicalAlgebra
open scoped MonoidalLeftAction

namespace CompactlyGeneratedSanity

section CofibrationHypothesis

variable {K : Type u₁} [Category.{v₁} K]
  [MonoidalLeftAction TopCat.{w'} K]

/-- For the forgetful functor of a monad `T` and the free cells `T (i k)`, the Cofibration
Hypothesis is EKMM's Cofibration Hypothesis on `T` with the h-cofibrations of `C`.
Catalogue: ht-def-cofibration-hypothesis. -/
theorem cofibrationHypothesis_forget_iff (S : Monad K)
    {κ : Type w} {P Q : κ → K} (c : ∀ k, P k ⟶ Q k) :
    CofibrationHypothesis.{w} S.forget
        (MorphismProperty.ofHoms fun j ↦ S.free.map (c j)) ↔
      Monad.CofibrationHypothesis.{w} S c (fun _ _ m ↦ IsHCofibration m) := by
  constructor
  · intro H
    exact ⟨H.pushouts_coproducts_le, H.preservesColimit⟩
  · intro H
    exact ⟨H.pushout, H.sequence⟩

/-- Under the Cofibration Hypothesis every map of `I` is an h-cofibration in `C`.
Catalogue: ht-def-cofibration-hypothesis. -/
theorem isHCofibration_map_of_mem {B : Type u} [Category.{v} B]
    {V : B ⥤ K} {J : MorphismProperty B}
    (hyp : CofibrationHypothesis.{w} V J)
    {S T : B} (m : S ⟶ T) (hm : J m) : IsHCofibration (V.map m) := by
  refine hyp.pushouts_coproducts_le m ?_
  exact MorphismProperty.le_pushouts _ m (MorphismProperty.le_coproducts _ m hm)

/-- Isomorphisms are h-cofibrations. -/
lemma isHCofibration_of_isIso {S T : K} (e : S ⟶ T) [IsIso e] :
    IsHCofibration e := by
  intro Z g H hH
  refine ⟨MonoidalLeftActionStruct.actionHomRight TopCat.I (inv e) ≫ H, by simp, ?_⟩
  rw [← MonoidalLeftAction.action_exchange_assoc,
    MonoidalLeftAction.actionUnitIso_inv_naturality_assoc, hH]
  simp

/-- With no cells (`I = ⊥`) the Cofibration Hypothesis is exactly clause (ii): the only coproduct
of no maps is a map between initial objects, whose cobase changes are isomorphisms.
Catalogue: ht-def-cofibration-hypothesis. -/
theorem cofibrationHypothesis_bot_iff {B : Type u} [Category.{v} B]
    (V : B ⥤ K) :
    CofibrationHypothesis.{w} V ⊥ ↔
      ∀ G : ℕ ⥤ B,
        (∀ k : ℕ, IsHCofibration (V.map (G.map (homOfLE k.le_succ)))) →
          PreservesColimit G V := by
  constructor
  · exact fun H ↦ H.preservesColimit
  · intro hseq
    have hle : MorphismProperty.coproducts.{w} (⊥ : MorphismProperty B) ≤
        MorphismProperty.isomorphisms B := by
      have stable :
          MorphismProperty.IsStableUnderCoproducts.{w} (MorphismProperty.isomorphisms B) :=
        ⟨fun _ ↦ inferInstance⟩
      exact le_trans (MorphismProperty.coproducts_monotone bot_le)
        (MorphismProperty.coproducts_le (MorphismProperty.isomorphisms B))
    refine ⟨?_, hseq⟩
    intro X Y p hp
    have : IsIso p := MorphismProperty.pushouts_le_iff.2 hle p hp
    exact isHCofibration_of_isIso (V.map p)

end CofibrationHypothesis

section
  CofibrationHypothesisSpaces

/-- The fold map `2 ⟶ 1` of spaces. -/
def fold :
    TopCat.of Bool ⟶ TopCat.of PUnit.{1} :=
  TopCat.ofHom <|
    ContinuousMap.const _ PUnit.unit

/-- The fold map `2 ⟶ 1` is not an h-cofibration: the homotopy `(t, b) ↦ if b then t else 0`
starts at the constant map `0` but does not factor through the fold map at `t = 1`. -/
theorem not_isHCofibration_fold :
    ¬ IsHCofibration fold := by
  intro hfold
  let paths : C(Bool, C(TopCat.I.{0}, TopCat.I.{0})) :=
    ⟨fun s ↦ cond s (ContinuousMap.id _) (ContinuousMap.const _ (ULift.up 0)),
      continuous_of_discreteTopology⟩
  let flip : C(TopCat.I.{0} × Bool, Bool × TopCat.I.{0}) := ⟨Prod.swap, continuous_swap⟩
  let H : TopCat.I.{0} ⊙ₗ TopCat.of Bool ⟶ TopCat.I.{0} :=
    TopCat.ofHom ((ContinuousMap.uncurry paths).comp flip)
  obtain ⟨H', hH', -⟩ := hfold (TopCat.const (Y := TopCat.I.{0}) (ULift.up 0)) H (by
    ext b
    cases b <;> rfl)
  have atTrue := ConcreteCategory.congr_hom hH' (ULift.up 1, true)
  have atFalse := ConcreteCategory.congr_hom hH' (ULift.up 1, false)
  have heq : (ULift.up 1 : TopCat.I.{0}) = ULift.up 0 := atTrue.symm.trans atFalse
  exact one_ne_zero (congrArg (fun s : TopCat.I.{0} ↦ (s.down : ℝ)) heq)

/-- The Cofibration Hypothesis excludes something: for spaces (`U = 𝟭`) and all maps (`I = ⊤`) it
fails, since the fold map `2 ⟶ 1` is not an h-cofibration.
Catalogue: ht-def-cofibration-hypothesis. -/
theorem not_cofibrationHypothesis_top : ¬ CofibrationHypothesis.{0} (𝟭 TopCat.{0}) ⊤ := by
  intro H
  refine not_isHCofibration_fold (H.pushouts_coproducts_le fold ?_)
  exact MorphismProperty.le_pushouts _ _ (MorphismProperty.le_coproducts _ _ trivial)

/-- An injection of sets is an h-cofibration of discrete spaces: the homotopy on the image is the
given one, and constant elsewhere. -/
theorem isHCofibration_discrete_map {S T : Type}
    (m : S ⟶ T) (inj : Function.Injective m) :
    IsHCofibration (TopCat.discrete.map m) := by
  classical
  intro Y f H hH
  let P : TopCat.{0} := TopCat.of C(TopCat.I.{0}, Y)
  let flipS : C(TopCat.discrete.obj S × TopCat.I.{0}, TopCat.I.{0} × TopCat.discrete.obj S) :=
    ⟨Prod.swap, continuous_swap⟩
  let flipT : C(TopCat.I.{0} × TopCat.discrete.obj T, TopCat.discrete.obj T × TopCat.I.{0}) :=
    ⟨Prod.swap, continuous_swap⟩
  let ψ : C(TopCat.discrete.obj S, P) := ContinuousMap.curry (H.hom.comp flipS)
  let m₀ : S → T := m
  have hm₀ : Function.Injective m₀ := inj
  let moving : S → P := fun a ↦ ψ a
  let still : T → P := fun b ↦ ContinuousMap.const _ (f b)
  let φ : C(TopCat.discrete.obj T, P) :=
    ⟨Function.extend m₀ moving still, continuous_of_discreteTopology⟩
  refine ⟨TopCat.ofHom ((ContinuousMap.uncurry φ).comp flipT), ?_, ?_⟩
  · ext ⟨t, a⟩
    change Function.extend m₀ moving still (m₀ (show S from a)) t = H (t, a)
    rw [hm₀.extend_apply]
    rfl
  · ext b
    change Function.extend m₀ moving still b 0 = f b
    by_cases hb : ∃ a, m₀ a = b
    · obtain ⟨a, rfl⟩ := hb
      rw [hm₀.extend_apply]
      exact ConcreteCategory.congr_hom hH a
    · rw [Function.extend_apply' _ _ _ (fun ⟨a, ha⟩ ↦ hb ⟨a, ha⟩)]
      rfl

/-- Inhabitant: the Cofibration Hypothesis for the discrete-space functor `U : Type ⥤ TopCat`
(faithful, not the identity) and `I` all injections, cells of every cardinality. Clause (i): a
cobase change of a coproduct of injections is an injection, and an injection of discrete spaces
is an h-cofibration; clause (ii): `U` is left adjoint to the forgetful functor, so it preserves
every colimit.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Cofibration
Hypothesis 5.3. -/
theorem cofibrationHypothesis_discrete :
    CofibrationHypothesis.{0} TopCat.discrete.{0} (MorphismProperty.monomorphisms Type) := by
  have hcolim := TopCat.adj₁.{0}.leftAdjoint_preservesColimits
  refine ⟨?_, fun G _ ↦ inferInstance⟩
  intro S T m hm
  have hmono : MorphismProperty.monomorphisms Type m :=
    MorphismProperty.pushouts_le_iff.2
      (MorphismProperty.monomorphisms Type).coproducts_le m hm
  have hinj := (mono_iff_injective m).1 hmono
  exact isHCofibration_discrete_map m hinj

end CofibrationHypothesisSpaces

section Compact

/-- A space is a weak Hausdorff object if two families of maps to it, over a compact Hausdorff
space, agree on a closed set.
Catalogue: ht-def-compact-object-w-r-t-h-cofibration-sequences. -/
theorem isWeakHausdorff_iff_isClosed (Y : TopCat.{v}) :
    ComplementaryLemmas.IsWeakHausdorff Y ↔ ∀ (X K : TopCat.{v}) [CompactSpace K] [T2Space K]
      (f g : C(K × X, Y)), IsClosed {k | ∀ x, f (k, x) = g (k, x)} := by
  have key (X K : TopCat.{v}) (f g : K ⊙ₗ X ⟶ Y) :
      {k : K | (TopCat.const k : 𝟙_ TopCat ⟶ K) ⊵ₗ X ≫ f = TopCat.const k ⊵ₗ X ≫ g} =
        {k | ∀ x : X, f.hom (k, x) = g.hom (k, x)} :=
    Set.ext fun k ↦ ⟨fun h x ↦ ConcreteCategory.congr_hom h (PUnit.unit, x),
      fun h ↦ TopCat.ext fun p ↦ h p.2⟩
  exact ⟨fun h X K _ _ f g ↦ key X K (TopCat.ofHom f) (TopCat.ofHom g) ▸ h X K _ _,
    fun h X K _ _ f g ↦ (key X K f g).symm ▸ h X K f.hom g.hom⟩

/-- The weak Hausdorff objects among the compactly generated spaces are the weak Hausdorff spaces.
Catalogue: ht-def-compact-object-w-r-t-h-cofibration-sequences. -/
theorem isWeakHausdorff_iff_weakHausdorffSpace (Y : TopCat.{v}) [UCompactlyGeneratedSpace.{v} Y] :
    ComplementaryLemmas.IsWeakHausdorff Y ↔ WeakHausdorffSpace.{v} Y :=
  (isWeakHausdorff_iff_isClosed Y).trans (ComplementaryLemmas.weakHausdorffSpace_iff_isClosed Y).symm

/-- Hausdorff spaces are weak Hausdorff objects.
Catalogue: ht-def-compact-object-w-r-t-h-cofibration-sequences. -/
theorem isWeakHausdorff_of_t2Space (Y : TopCat.{v}) [T2Space Y] : ComplementaryLemmas.IsWeakHausdorff Y :=
  (isWeakHausdorff_iff_isClosed Y).2 fun X K _ _ f g ↦ by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun x ↦ isClosed_eq (by fun_prop) (by fun_prop)

/-- Compact spaces are compact relative to h-cofibration sequences of spaces.
Catalogue: ht-def-compact-object-w-r-t-h-cofibration-sequences. -/
theorem isCompactRelHCofibrations_of_compactSpace (K : TopCat.{v}) [CompactSpace K] :
    IsCompactRelHCofibrations (𝟭 TopCat.{v}) K := fun F hF hY ↦
  have (n : ℕ) : T1Space (F.obj n) :=
    ComplementaryLemmas.t1Space_of_isClosed ((isWeakHausdorff_iff_isClosed _).1 (hY n))
  ComplementaryLemmas.preservesColimit_coyoneda_of_compactSpace K hF

/-- The unit interval is compact relative to h-cofibration sequences of spaces.
Catalogue: ht-def-compact-object-w-r-t-h-cofibration-sequences. -/
theorem isCompactRelHCofibrations_unitInterval :
    IsCompactRelHCofibrations (𝟭 TopCat.{0}) (TopCat.of unitInterval) :=
  isCompactRelHCofibrations_of_compactSpace _

/-- Spheres are compact relative to h-cofibration sequences of spaces.
Catalogue: ht-def-compact-object-w-r-t-h-cofibration-sequences. -/
theorem isCompactRelHCofibrations_sphere (n : ℕ) : IsCompactRelHCofibrations (𝟭 TopCat.{0})
    (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
  isCompactRelHCofibrations_of_compactSpace _

/-- Discs are compact relative to h-cofibration sequences of spaces.
Catalogue: ht-def-compact-object-w-r-t-h-cofibration-sequences. -/
theorem isCompactRelHCofibrations_disc (n : ℕ) : IsCompactRelHCofibrations (𝟭 TopCat.{0})
    (TopCat.of (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
  isCompactRelHCofibrations_of_compactSpace _

/-- A discrete space is compact relative to h-cofibration sequences of spaces just when it is
finite.
Catalogue: ht-def-compact-object-w-r-t-h-cofibration-sequences. -/
theorem isCompactRelHCofibrations_discrete_iff (K : TopCat.{v}) [DiscreteTopology K] :
    IsCompactRelHCofibrations (𝟭 TopCat.{v}) K ↔ Finite K := by
  refine ⟨fun hK ↦ not_infinite_iff_finite.1 fun _ ↦ ?_,
    fun _ ↦ isCompactRelHCofibrations_of_compactSpace K⟩
  obtain ⟨F, hF, hi, h⟩ := ComplementaryLemmas.exists_not_preservesColimit_coyoneda K
  exact h (hK F (fun n ↦ ComplementaryLemmas.isHCofibration_of_injective (X := F.obj (n + 1)) (hi n))
    fun n ↦ isWeakHausdorff_of_t2Space (F.obj n))

/-- The one-point space is compact relative to h-cofibration sequences of spaces.
Catalogue: ht-def-compact-object-w-r-t-h-cofibration-sequences. -/
theorem isCompactRelHCofibrations_point : IsCompactRelHCofibrations
    (𝟭 TopCat.{0}) (TopCat.of PUnit.{1}) := by
  intro G _ _
  let points : coyoneda.obj (op (TopCat.of PUnit.{1})) ≅ forget TopCat :=
    NatIso.ofComponents
      (fun Z ↦ Equiv.toIso
        ({ toFun := fun (p : TopCat.of PUnit.{1} ⟶ Z) ↦ p PUnit.unit
           invFun := fun (z : Z) ↦ TopCat.ofHom (ContinuousMap.const _ z)
           left_inv := fun p ↦ by ext ⟨⟩; rfl
           right_inv := fun z ↦ rfl } : (TopCat.of PUnit.{1} ⟶ Z) ≃ Z))
      (fun _ ↦ rfl)
  exact preservesColimit_of_natIso G points.symm

/-- Identities are h-cofibrations. -/
lemma isHCofibration_id (X : TopCat.{0}) : IsHCofibration (𝟙 X) := by
  intro Z g H hH
  refine ⟨H, by simp, ?_⟩
  simpa using hH

/-- The sequence `0 ≤ 1 ≤ 2 ≤ ⋯` in `ℕ ∪ {∞}`. -/
def natSeq : ℕ ⥤ WithTop ℕ :=
  Monotone.functor (f := ((↑) : ℕ → WithTop ℕ))
    fun _ _ hab ↦ WithTop.coe_le_coe.2 hab

/-- The cocone `n ≤ ∞`. -/
def natSeqCocone : Cocone natSeq :=
  { pt := ⊤
    ι :=
      { app := fun _ ↦ homOfLE le_top
        naturality := fun _ _ _ ↦ rfl } }

/-- `∞` is the colimit of `0 ≤ 1 ≤ 2 ≤ ⋯`. -/
def natSeqCoconeIsColimit : IsColimit natSeqCocone :=
  { desc := fun t ↦
      homOfLE (WithTop.eq_top_iff_forall_ge.2 fun k ↦ leOfHom (t.ι.app k)).ge
    fac := fun _ _ ↦ rfl
    uniq := fun _ _ _ ↦ rfl }

/-- In `ℕ ∪ {∞}` over the one-point space (every map an h-cofibration), `∞` is not compact: the
identity of `∞` factors through no `n`.
Catalogue: ht-def-compact-object-w-r-t-h-cofibration-sequences. -/
theorem not_isCompactRelHCofibrations_top : ¬ IsCompactRelHCofibrations
    ((Functor.const (WithTop ℕ)).obj (TopCat.of PUnit.{1})) (⊤ : WithTop ℕ) := by
  intro hcompact
  have := hcompact natSeq (fun _ ↦ isHCofibration_id _) fun _ ↦
    isWeakHausdorff_of_t2Space (TopCat.of PUnit.{1})
  have hlim := isColimitOfPreserves
    (coyoneda.obj (op (⊤ : WithTop ℕ))) natSeqCoconeIsColimit
  obtain ⟨m, q, -⟩ := Types.jointly_surjective_of_isColimit hlim (𝟙 (⊤ : WithTop ℕ))
  have hm := leOfHom (q : (⊤ : WithTop ℕ) ⟶ (m : WithTop ℕ))
  exact WithTop.not_top_le_coe m hm

end Compact

section CofibrantlyGenerated

variable {M : Type u} [Category.{v} M]
  [ModelCategory M]

/-- The cofibrations are the `I`-cofibrations `ᴸ(Iᴿ)`.
Catalogue: ht-def-cofibrantly-generated-model-category. -/
theorem llp_rlp_I (gen : ModelCategory.CofibrantGenerators.{w} M) :
    gen.I.rlp.llp = cofibrations M := by
  rw [gen.rlp_I]
  apply MorphismProperty.llp_eq_of_wfs

/-- The acyclic cofibrations are the `J`-cofibrations `ᴸ(Jᴿ)`.
Catalogue: ht-def-cofibrantly-generated-model-category. -/
theorem llp_rlp_J (gen : ModelCategory.CofibrantGenerators.{w} M) :
    gen.J.rlp.llp = trivialCofibrations M := by
  rw [gen.rlp_J]
  apply MorphismProperty.llp_eq_of_wfs

/-- The generating acyclic cofibrations are acyclic cofibrations.
Catalogue: ht-def-cofibrantly-generated-model-category. -/
theorem J_le_trivialCofibrations
    (gen : ModelCategory.CofibrantGenerators.{w} M) :
    gen.J ≤ trivialCofibrations M := by
  rw [← llp_rlp_J gen]
  exact MorphismProperty.le_llp_rlp _

/-- Relative `I`-cell complexes are cofibrations.
Catalogue: ht-def-cofibrantly-generated-model-category. -/
theorem transfiniteCompositions_pushouts_I_le
    (gen : ModelCategory.CofibrantGenerators.{w} M) :
    MorphismProperty.transfiniteCompositions.{w} gen.I.pushouts ≤
      cofibrations M := by
  have hpush : gen.I.pushouts ≤ gen.I.rlp.llp := MorphismProperty.pushouts_le_llp_rlp _
  rw [← llp_rlp_I gen]
  rwa [MorphismProperty.transfiniteCompositions_le_iff]

/-- The domains of the generating maps of a model structure on sets are of bounded size.
Catalogue: ht-def-cofibrantly-generated-model-category. -/
theorem exists_injective_of_mem [ModelCategory (Type v)]
    (g : ModelCategory.CofibrantGenerators.{v} (Type v)) :
    ∃ S : Type v, ∀ ⦃X Y : Type v⦄ (i : X ⟶ Y), g.I i ∨ g.J i →
      ∃ f : X → S, Function.Injective f := by
  obtain ⟨ι, A, B, i, hI⟩ := (MorphismProperty.isSmall_iff_eq_ofHoms.{v} _).1 g.isSmall_I
  obtain ⟨κ, A', B', j, hJ⟩ := (MorphismProperty.isSmall_iff_eq_ofHoms.{v} _).1 g.isSmall_J
  refine ⟨(Σ k, A k) ⊕ Σ k, A' k, fun X Y f hf => ?_⟩
  rw [hI, hJ] at hf
  rcases hf with ⟨⟨k⟩⟩ | ⟨⟨k⟩⟩
  · exact ⟨fun x => .inl ⟨k, x⟩, Sum.inl_injective.comp sigma_mk_injective⟩
  · exact ⟨fun x => .inr ⟨k, x⟩, Sum.inr_injective.comp sigma_mk_injective⟩

open ComplementaryLemmas.TrivialModelStructure in
/-- The lattice of all classes of sets, with the isomorphisms as weak equivalences, is not
cofibrantly generated: no set of inclusions detects the isomorphisms.
Catalogue: ht-def-cofibrantly-generated-model-category. -/
theorem not_isCofibrantlyGenerated_classes :
    letI := isoModelCategory (Set (Type v))
    ¬ ModelCategory.IsCofibrantlyGenerated.{v} (Set (Type v)) := by
  let _ := isoModelCategory (Set (Type v))
  rintro ⟨-, -, ⟨g⟩⟩
  obtain ⟨ι, A, B, i, hI⟩ := (MorphismProperty.isSmall_iff_eq_ofHoms.{v} _).1 g.isSmall_I
  obtain ⟨S, hS⟩ : ∃ S : Type v, ∀ k, B k ≠ {S} := by
    by_contra! h
    choose k hk using h
    exact not_small_type.{v} (small_of_injective (β := ι) (f := k) fun S T h =>
      Set.singleton_injective ((hk S).symm.trans ((congrArg B h).trans (hk T))))
  have h : g.I.rlp (homOfLE (Set.empty_subset {S})) := by
    rw [hI]
    rintro _ _ _ ⟨k⟩
    refine ⟨fun {a b} _ => ⟨⟨⟨homOfLE ?_, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩⟩⟩
    exact ((Set.subset_singleton_iff_eq.1 (leOfHom b)).resolve_right (hS k)).le
  rw [g.rlp_I] at h
  have : IsIso (homOfLE (Set.empty_subset {S})) := h.2
  exact (leOfHom (inv (homOfLE (Set.empty_subset {S}))) rfl).elim

end CofibrantlyGenerated

section FibrantReplacement

variable {M : Type u} [Category.{v} M]
  [ModelCategory M]

/-- If every object is fibrant, the identity functor with `i = 𝟙` is a fibrant replacement
functor.
Catalogue: ht-def-fibrant-replacement-functor. -/
theorem exists_fibrantReplacementFunctor_id
    (hfib : ∀ Z : M, IsFibrant Z) :
    ∃ (Q : FibrantReplacementFunctor M) (hQ : Q.functor = 𝟭 M),
      Q.ι = 𝟙 (𝟭 M) ≫ eqToHom hQ.symm := by
  refine ⟨⟨𝟭 M, 𝟙 _, hfib, fun _ ↦ inferInstance⟩, rfl, ?_⟩
  simp

/-- `X` is weakly contractible iff its fibrant replacement `KX` is.
Catalogue: ht-def-fibrant-replacement-functor. -/
theorem weakEquivalence_terminal_from_iff
    (Q : FibrantReplacementFunctor M) (Z : M) :
    WeakEquivalence (terminal.from Z) ↔
      WeakEquivalence (terminal.from (Q.functor.obj Z)) := by
  have hι := Q.weakEquivalence_ι_app Z
  have hfac : Q.ι.app Z ≫ terminal.from (Q.functor.obj Z) = terminal.from Z :=
    terminal.hom_ext _ _
  rw [← hfac]
  constructor
  · intro hcomp
    exact weakEquivalence_of_precomp (Q.ι.app Z) _
  · intro hK
    infer_instance

end FibrantReplacement

section FinThree

/-- Weak equivalences on `{0 < 1 < 2}`, the identities and `0 ≤ 1`. -/
abbrev finWeakEquivalences :
    CategoryWithWeakEquivalences (Fin 3) :=
  ⟨fun i j _ ↦ i = j ∨ j ≤ 1⟩

/-- Fibrations on `{0 < 1 < 2}`, the maps `x ≤ y` with `y = 0` or `1 ≤ x`. -/
abbrev finFibrations :
    CategoryWithFibrations (Fin 3) :=
  ⟨fun i j _ ↦ j = 0 ∨ 1 ≤ i⟩

/-- Cofibrations on `{0 < 1 < 2}`, all maps. -/
abbrev finCofibrations :
    CategoryWithCofibrations (Fin 3) :=
  ⟨⊤⟩

attribute [local instance] finWeakEquivalences
attribute [local instance] finFibrations
attribute [local instance] finCofibrations

/-- The weak equivalences on `Fin 3`, unfolded. -/
lemma fin_weakEquivalences_iff {i j : Fin 3} (m : i ⟶ j) :
    weakEquivalences (Fin 3) m ↔ i = j ∨ j ≤ 1 :=
  Iff.rfl

/-- The fibrations on `Fin 3`, unfolded. -/
lemma fin_fibrations_iff {i j : Fin 3} (m : i ⟶ j) :
    fibrations (Fin 3) m ↔ j = 0 ∨ 1 ≤ i :=
  Iff.rfl

/-- Lifting in the poset `Fin 3`. -/
lemma hasLiftingProperty_fin {s t i j : Fin 3}
    (l : s ⟶ t) (r : i ⟶ j)
    (crit : t ≤ j → t ≤ i ∨ ¬ s ≤ i) :
    HasLiftingProperty l r := by
  refine ⟨fun {top bot} _ ↦ ?_⟩
  have hti : t ≤ i := (crit (leOfHom bot)).elim id fun hn ↦ absurd (leOfHom top) hn
  exact ⟨⟨⟨homOfLE hti, rfl, rfl⟩⟩⟩

/-- Two-out-of-three on `Fin 3`. -/
instance fin_twoOutOfThree :
    (weakEquivalences (Fin 3)).HasTwoOutOfThreeProperty where
  comp_mem {i j k} m n hm hn := by
    have hij := leOfHom m
    have hjk := leOfHom n
    simp only [fin_weakEquivalences_iff] at hm hn ⊢
    omega
  of_postcomp {i j k} m n hn hmn := by
    have hij := leOfHom m
    have hjk := leOfHom n
    simp only [fin_weakEquivalences_iff] at hn hmn ⊢
    omega
  of_precomp {i j k} m n hm hmn := by
    have hij := leOfHom m
    have hjk := leOfHom n
    simp only [fin_weakEquivalences_iff] at hm hmn ⊢
    omega

/-- In a poset a retract of a map is the map itself. -/
lemma fin_retract_eq
    {i j k l : Fin 3} {m : i ⟶ j} {n : k ⟶ l}
    (ρ : RetractArrow m n) :
    i = k ∧ j = l :=
  ⟨le_antisymm (leOfHom ρ.i.left) (leOfHom ρ.r.left),
    le_antisymm (leOfHom ρ.i.right) (leOfHom ρ.r.right)⟩

/-- Weak equivalences on `Fin 3` are stable under retracts. -/
instance fin_weakEquivalences_retracts :
    MorphismProperty.IsStableUnderRetracts (weakEquivalences (Fin 3)) :=
  ⟨fun ρ hρ ↦ by
    obtain ⟨rfl, rfl⟩ := fin_retract_eq ρ
    exact hρ⟩

/-- Fibrations on `Fin 3` are stable under retracts. -/
instance fin_fibrations_retracts :
    MorphismProperty.IsStableUnderRetracts (fibrations (Fin 3)) :=
  ⟨fun ρ hρ ↦ by
    obtain ⟨rfl, rfl⟩ := fin_retract_eq ρ
    exact hρ⟩

/-- Cofibrations on `Fin 3` are stable under retracts. -/
instance fin_cofibrations_retracts :
    MorphismProperty.IsStableUnderRetracts (cofibrations (Fin 3)) :=
  ⟨fun _ _ ↦ trivial⟩

/-- `x ≤ y` factors as a trivial cofibration followed by a fibration, through `1` when
`x = 0 < 1 ≤ y`. -/
instance fin_cm5a :
    (trivialCofibrations (Fin 3)).HasFactorization
      (fibrations (Fin 3)) := by
  refine ⟨fun {i j} m ↦ ?_⟩
  by_cases hij : 1 ≤ j ∧ i = 0
  · have hi : i ≤ 1 := by omega
    exact ⟨⟨1, homOfLE hi, homOfLE hij.1, rfl, ⟨trivial, Or.inr le_rfl⟩, Or.inr le_rfl⟩⟩
  · have hm : fibrations (Fin 3) m := by
      rw [fin_fibrations_iff]
      omega
    exact ⟨⟨i, 𝟙 i, m, Category.id_comp m, ⟨trivial, Or.inl rfl⟩, hm⟩⟩

/-- `x ≤ y` factors as a cofibration followed by a trivial fibration, `x ≤ y = y`. -/
instance fin_cm5b :
    (cofibrations (Fin 3)).HasFactorization
      (trivialFibrations (Fin 3)) := by
  refine ⟨fun {_ j} m ↦ ?_⟩
  have hj : fibrations (Fin 3) (𝟙 j) := by
    rw [fin_fibrations_iff]
    omega
  exact ⟨⟨j, m, 𝟙 j, Category.comp_id m, trivial, ⟨hj, Or.inl rfl⟩⟩⟩

/-- The model structure on `{0 < 1 < 2}` with weak equivalences the identities and
`0 ≤ 1`, fibrations the maps `x ≤ y` with `y = 0` or `1 ≤ x`, and every map a cofibration. -/
abbrev finModelCategory :
    ModelCategory (Fin 3) where
  cm4a l r _ _ _ := by
    have hl := leOfHom l
    have hr := leOfHom r
    have hweq := (fin_weakEquivalences_iff l).1 (mem_weakEquivalences l)
    have hfib := (fin_fibrations_iff r).1 (mem_fibrations r)
    refine hasLiftingProperty_fin l r ?_
    omega
  cm4b l r _ _ _ := by
    have hl := leOfHom l
    have hr := leOfHom r
    have hweq := (fin_weakEquivalences_iff r).1 (mem_weakEquivalences r)
    have hfib := (fin_fibrations_iff r).1 (mem_fibrations r)
    refine hasLiftingProperty_fin l r ?_
    omega

attribute [local instance]
  finModelCategory

/-- In the `Fin 3` model structure the fibrant objects are `1` and `2`. -/
lemma fin_isFibrant_iff (i : Fin 3) :
    IsFibrant i ↔ 1 ≤ i := by
  have hterm : (⊤_ Fin 3) = 2 := le_antisymm (by omega) (leOfHom (terminal.from 2))
  rw [isFibrant_iff, fibration_iff]
  rw [fin_fibrations_iff]
  omega

/-- `0` is not fibrant in the `Fin 3` model structure. -/
lemma not_isFibrant_zero : ¬ IsFibrant (0 : Fin 3) :=
  fun h ↦ absurd ((fin_isFibrant_iff 0).1 h) (by decide)

/-- The functor `x ↦ max x 1` on `Fin 3`. -/
def finReplacement :
    Fin 3 ⥤ Fin 3 :=
  Monotone.functor (f := fun a ↦ max a 1) fun _ _ hab ↦ max_le_max hab le_rfl

/-- The fibrant replacement functor `K x = max x 1`, `i_x : x ≤ max x 1`, of the `Fin 3`
model structure: `K` lands in the fibrant objects `1, 2`, and `i_0 : 0 ≤ 1` is a weak
equivalence (while `0 ≤ 2` would not be one, and `K = 𝟭` fails at the non-fibrant `0`). -/
def finFibrantReplacementFunctor :
    FibrantReplacementFunctor (Fin 3) where
  functor := finReplacement
  ι := { app := fun a ↦ homOfLE (le_max_left a 1) }
  isFibrant_obj a := (fin_isFibrant_iff _).2 (le_max_right a 1)
  weakEquivalence_ι_app a := by
    rw [weakEquivalence_iff]
    change a = max a 1 ∨ max a 1 ≤ 1
    by_cases ha : a ≤ 1
    · exact Or.inr (max_le ha le_rfl)
    · exact Or.inl (max_eq_left (not_le.1 ha).le).symm

/-- Inhabitant: a fibrant replacement functor on the model category `{0 < 1 < 2}`, which has the
non-fibrant object `0`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 4.1.6. -/
theorem nonempty_fibrantReplacementFunctor_fin :
    Nonempty (FibrantReplacementFunctor (Fin 3)) :=
  Nonempty.intro finFibrantReplacementFunctor

end FinThree

namespace TruncPrep

noncomputable section

open MorphismProperty

/-- In `Type`, an injection has the left lifting property against a surjection. -/
theorem types_hasLiftingProperty
    {S T P Q : Type} (l : S ⟶ T) (r : P ⟶ Q)
    (hl : Function.Injective l) (hr : Function.Surjective r) :
    HasLiftingProperty l r := by
  let l₀ : S → T := l
  have hl₀ : Function.Injective l₀ := hl
  refine ⟨fun {top bot} square => ?_⟩
  let top₀ : S → P := top
  let pick : T → P := fun t => Function.surjInv hr (bot t)
  refine ⟨⟨CommSq.LiftStruct.mk (TypeCat.ofHom (Function.extend l₀ top₀ pick)) ?_ ?_⟩⟩
  · ext s
    change Function.extend l₀ top₀ pick (l₀ s) = top₀ s
    exact hl₀.extend_apply top₀ pick s
  · ext t
    change r (Function.extend l₀ top₀ pick t) = bot t
    by_cases ht : ∃ s, l₀ s = t
    · obtain ⟨s, rfl⟩ := ht
      rw [hl₀.extend_apply]
      exact ConcreteCategory.congr_hom square.w s
    · rw [Function.extend_apply' _ _ _ ht]
      exact Function.surjInv_eq hr (bot t)

/-- A map into the empty type has the left lifting property against every map. -/
theorem types_hasLiftingProperty_of_isEmpty
    {S T P Q : Type} (l : S ⟶ T) (r : P ⟶ Q)
    [IsEmpty T] : HasLiftingProperty l r := by
  refine ⟨fun _ => ⟨⟨CommSq.LiftStruct.mk (TypeCat.ofHom fun t => isEmptyElim t) ?_ ?_⟩⟩⟩
  · ext s
    exact isEmptyElim (l s)
  · ext t
    exact isEmptyElim t

/-- Weak equivalences of the (−1)-truncated model structure on `Type`, the maps
`f : X ⟶ Y` with `X` nonempty iff `Y` is. -/
abbrev truncWeakEquivalences :
    CategoryWithWeakEquivalences Type :=
  ⟨fun S T _ => (Nonempty S ↔ Nonempty T)⟩

/-- Fibrations of the (−1)-truncated model structure, the surjections and the maps out of
the empty type. -/
abbrev truncFibrations :
    CategoryWithFibrations Type :=
  ⟨fun S _ q => IsEmpty S ∨ Function.Surjective q⟩

/-- Cofibrations of the (−1)-truncated model structure, the injections. -/
abbrev truncCofibrations :
    CategoryWithCofibrations Type :=
  ⟨monomorphisms Type⟩

attribute [local instance] truncWeakEquivalences
attribute [local instance] truncFibrations
attribute [local instance] truncCofibrations

/-- The weak equivalences of the (−1)-truncated structure, unfolded. -/
theorem trunc_weakEquivalences_iff
    {S T : Type} (m : S ⟶ T) :
    weakEquivalences Type m ↔ (Nonempty S ↔ Nonempty T) :=
  Iff.rfl

/-- The fibrations of the (−1)-truncated structure, unfolded. -/
theorem trunc_fibrations_iff
    {S T : Type} (m : S ⟶ T) :
    fibrations Type m ↔ IsEmpty S ∨ Function.Surjective m :=
  Iff.rfl

/-- The cofibrations of the (−1)-truncated structure are the injections. -/
theorem trunc_cofibrations_iff
    {S T : Type} (m : S ⟶ T) :
    cofibrations Type m ↔ Function.Injective m :=
  mono_iff_injective m

/-- A trivial fibration of the (−1)-truncated structure is a surjection. -/
theorem trunc_surjective_of_trivialFibration
    {S T : Type} (m : S ⟶ T) (hm : trivialFibrations Type m) :
    Function.Surjective m := by
  obtain ⟨hempty | hsurj, hw⟩ := hm
  · intro t
    have hS : Nonempty S := ((trunc_weakEquivalences_iff m).1 hw).2 ⟨t⟩
    exact absurd hS (not_nonempty_iff.2 hempty)
  · exact hsurj

/-- The trivial fibrations of the (−1)-truncated structure are the surjections. -/
theorem trunc_trivialFibrations_iff
    {S T : Type} (m : S ⟶ T) :
    trivialFibrations Type m ↔ Function.Surjective m :=
  ⟨trunc_surjective_of_trivialFibration m, fun hm =>
    ⟨Or.inr hm, fun ⟨s⟩ => ⟨m s⟩, fun ⟨t⟩ => ⟨(hm t).choose⟩⟩⟩

/-- The (−1)-truncated weak equivalences satisfy two-out-of-three. -/
instance trunc_twoOutOfThree :
    (weakEquivalences Type).HasTwoOutOfThreeProperty where
  comp_mem _ _ h₁ h₂ := Iff.trans h₁ h₂
  of_postcomp _ _ h₂ h₁₂ := Iff.trans h₁₂ (Iff.symm h₂)
  of_precomp _ _ h₁ h₁₂ := Iff.trans (Iff.symm h₁) h₁₂

/-- The (−1)-truncated weak equivalences are stable under retracts. -/
instance trunc_weakEquivalences_retracts :
    MorphismProperty.IsStableUnderRetracts (weakEquivalences Type) :=
  ⟨fun {_ _ _ _ _ _} ρ hρ =>
    ⟨fun ⟨a⟩ => ⟨ρ.r.right ((hρ.1 ⟨ρ.i.left a⟩).some)⟩,
      fun ⟨b⟩ => ⟨ρ.r.left ((hρ.2 ⟨ρ.i.right b⟩).some)⟩⟩⟩

/-- The (−1)-truncated fibrations are stable under retracts. -/
instance trunc_fibrations_retracts :
    MorphismProperty.IsStableUnderRetracts (fibrations Type) :=
  ⟨fun {_ _ _ _ _ _} ρ hρ => by
    rcases hρ with hempty | hsurj
    · exact Or.inl ⟨fun s => hempty.false (ρ.i.left s)⟩
    · refine Or.inr fun t => ?_
      obtain ⟨z, hz⟩ := hsurj (ρ.i.right t)
      have hsq := ConcreteCategory.congr_hom ρ.r.w z
      have hid := ConcreteCategory.congr_hom ρ.retract_right t
      simp only [Arrow.mk_hom, ConcreteCategory.comp_apply] at hsq hid
      refine ⟨ρ.r.left z, ?_⟩
      rw [hsq, hz, hid]
      rfl⟩

/-- The (−1)-truncated cofibrations are stable under retracts. -/
instance trunc_cofibrations_retracts :
    MorphismProperty.IsStableUnderRetracts (cofibrations Type) :=
  inferInstanceAs (monomorphisms Type).IsStableUnderRetracts

/-- Trivial cofibrations lift against fibrations (CM4a). -/
theorem trunc_cm4a
    {S T P Q : Type} (l : S ⟶ T) (r : P ⟶ Q)
    [Cofibration l] [WeakEquivalence l] [Fibration r] :
    HasLiftingProperty l r := by
  rcases (trunc_fibrations_iff r).1 (mem_fibrations r) with hempty | hsurj
  · have hne := (trunc_weakEquivalences_iff l).1 (mem_weakEquivalences l)
    refine ⟨fun {top bot} square => ?_⟩
    have : IsEmpty T := ⟨fun t => hempty.false (top (hne.2 ⟨t⟩).some)⟩
    exact (types_hasLiftingProperty_of_isEmpty l r).sq_hasLift square
  · exact types_hasLiftingProperty l r
      ((trunc_cofibrations_iff l).1 (mem_cofibrations l)) hsurj

/-- Cofibrations lift against trivial fibrations (CM4b). -/
theorem trunc_cm4b
    {S T P Q : Type} (l : S ⟶ T) (r : P ⟶ Q)
    [Cofibration l] [Fibration r] [WeakEquivalence r] :
    HasLiftingProperty l r := by
  have hinj := (trunc_cofibrations_iff l).1 (mem_cofibrations l)
  have hsurj := trunc_surjective_of_trivialFibration r
    ⟨mem_fibrations r, mem_weakEquivalences r⟩
  exact types_hasLiftingProperty l r hinj hsurj

/-- Factorization as a trivial cofibration followed by a fibration (CM5a). -/
instance trunc_cm5a :
    (trivialCofibrations Type).HasFactorization
      (fibrations Type) :=
  ⟨fun {S T} m => ⟨⟨S ⊕ (S × T), TypeCat.ofHom Sum.inl,
    TypeCat.ofHom (Sum.elim (fun s => m s) (fun c => c.2)), by ext; rfl,
    ⟨(trunc_cofibrations_iff _).2 Sum.inl_injective, ⟨fun ⟨s⟩ => ⟨Sum.inl s⟩,
        fun ⟨z⟩ => z.elim (fun s => ⟨s⟩) (fun c => ⟨c.1⟩)⟩⟩, by
    rcases isEmpty_or_nonempty S with hS | hS
    · exact Or.inl ⟨fun z => z.elim (fun s => hS.false s) (fun c => hS.false c.1)⟩
    · exact Or.inr fun t => ⟨Sum.inr (hS.some, t), rfl⟩⟩⟩⟩

/-- Factorization as a cofibration followed by a trivial fibration (CM5b). -/
instance trunc_cm5b :
    (cofibrations Type).HasFactorization
      (trivialFibrations Type) :=
  ⟨fun {S T} m => ⟨⟨S ⊕ T, TypeCat.ofHom Sum.inl,
    TypeCat.ofHom (Sum.elim (fun s => m s) id), by ext; rfl,
    (trunc_cofibrations_iff _).2 Sum.inl_injective,
    ⟨Or.inr fun t => ⟨Sum.inr t, rfl⟩,
      ⟨fun ⟨z⟩ => ⟨Sum.elim (fun s => m s) id z⟩,
        fun ⟨t⟩ => ⟨Sum.inr t⟩⟩⟩⟩⟩⟩

/-- The (−1)-truncated model structure on `Type`: cofibrations the injections, weak
equivalences the maps `f : X ⟶ Y` with `Nonempty X ↔ Nonempty Y`, fibrations the surjections and
the maps out of the empty type. -/
abbrev truncModelCategory :
    ModelCategory Type where
  cm4a := trunc_cm4a
  cm4b := trunc_cm4b

attribute [local instance]
  truncModelCategory

/-- The generating cofibration `∅ ⟶ 1`. -/
def truncI :
    MorphismProperty Type :=
  MorphismProperty.ofHoms fun (_ : Unit) ↦
    (TypeCat.ofHom PEmpty.elim : PEmpty ⟶ PUnit)

/-- The generating trivial cofibration `1 ⟶ 2`, picking `false`. -/
def truncJ :
    MorphismProperty Type :=
  MorphismProperty.ofHoms fun (_ : Unit) ↦
    (TypeCat.ofHom fun _ ↦ false : PUnit ⟶ Bool)

/-- The maps with the right lifting property against `∅ ⟶ 1` are the surjections. -/
theorem truncI_rlp :
    truncI.rlp = trivialFibrations Type := by
  ext S T r
  rw [truncI, rlp_ofHoms_iff_hasLiftingProperty,
    trunc_trivialFibrations_iff]
  refine ⟨fun hr t ↦ ?_, fun hr ↦ ?_⟩
  · have square : CommSq (TypeCat.ofHom PEmpty.elim : PEmpty ⟶ S)
        (TypeCat.ofHom PEmpty.elim : PEmpty ⟶ PUnit) r (TypeCat.ofHom fun _ ↦ t) :=
      ⟨by ext e; exact e.elim⟩
    refine ⟨square.lift PUnit.unit, ?_⟩
    exact ConcreteCategory.congr_hom square.fac_right PUnit.unit
  · exact types_hasLiftingProperty _ r (fun e ↦ e.elim) hr

/-- The maps with the right lifting property against `1 ⟶ 2` are the fibrations. -/
theorem truncJ_rlp :
    truncJ.rlp = fibrations Type := by
  ext S T r
  rw [truncJ, rlp_ofHoms_iff_hasLiftingProperty,
    trunc_fibrations_iff]
  constructor
  · intro hr
    rcases isEmpty_or_nonempty S with hS | hS
    · exact Or.inl hS
    · obtain ⟨s₀⟩ := hS
      refine Or.inr fun t ↦ ?_
      have square : CommSq (TypeCat.ofHom fun _ ↦ s₀ : PUnit ⟶ S)
          (TypeCat.ofHom fun _ ↦ false : PUnit ⟶ Bool) r
          (TypeCat.ofHom fun b ↦ if b then t else r s₀) :=
        ⟨by ext; rfl⟩
      refine ⟨square.lift true, ?_⟩
      exact ConcreteCategory.congr_hom square.fac_right true
  · rintro (hempty | hsurj)
    · exact ⟨fun {top _} _ ↦ (hempty.false (top PUnit.unit)).elim⟩
    · exact types_hasLiftingProperty _ r (fun _ _ _ ↦ rfl) hsurj

/-- A finite type is small relative to every class of maps of `Type` (it is finitely
presentable, and every `μ`-sequence for `μ` regular is filtered). -/
theorem isSmallRelativeTo_of_finite
    (D : MorphismProperty Type) (S : Type) [Finite S] :
    MorphismProperty.IsSmallRelativeTo.{0} D S := by
  refine ⟨Cardinal.aleph0, Cardinal.fact_isRegular_aleph0, fun μ _ hμ G _ _ ↦ ?_⟩
  have hreg := Cardinal.fact_isRegular_aleph0.{0}
  have hfilt : IsCardinalFiltered μ.ord.ToType Cardinal.aleph0 := IsCardinalFiltered.of_le _ hμ
  have hfp : IsFinitelyPresentable.{0} S :=
    ((hasCardinalLT_aleph0_iff S).2 inferInstance).isCardinalPresentable
  have hpres :=
    (coyoneda.obj (op S)).preservesColimitsOfShape_of_isCardinalAccessible
      Cardinal.aleph0 μ.ord.ToType
  infer_instance

end

end TruncPrep

section TruncCofibrantlyGenerated

open TruncPrep

attribute [local instance] truncWeakEquivalences
attribute [local instance] truncFibrations
attribute [local instance] truncCofibrations
attribute [local instance] truncModelCategory

/-- Inhabitant: the generating cofibration `I = {∅ ⟶ 1}` and the generating acyclic cofibration
`J = {1 ⟶ 2}` of the (−1)-truncated model structure on `Type` (cofibrations the injections, weak
equivalences the maps `f : X ⟶ Y` with `Nonempty X ↔ Nonempty Y`, fibrations the surjections and
the maps out of `∅`). Not degenerate: `I` and `J` are nonempty sets of non-isomorphisms, `I.rlp`
(the surjections) and `J.rlp` (the fibrations) are neither all maps nor the isomorphisms, and
differ (`∅ ⟶ 1` is in the second only), and the model structure has non-weak-equivalences
(`∅ ⟶ 1`).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Example C.1.4.
See more: Schwede, Symmetric spectra, Definition 1.3 (the definition); Antolín-Camarena–Barthel, The
nine model category structures on the category of sets, arXiv:2508.15731, Theorem 4.3, table row
inj, surj ∪ inj_∅, (−1)-types (the model structure).
Catalogue: ht-def-cofibrantly-generated-model-category. -/
def truncCofibrantGenerators_prepWitness :
    ModelCategory.CofibrantGenerators.{0} Type where
  I := truncI
  J := truncJ
  isSmall_I := by
    unfold truncI
    infer_instance
  isSmall_J := by
    unfold truncJ
    infer_instance
  rlp_J := truncJ_rlp
  rlp_I := truncI_rlp
  isSmallRelativeTo_I := by
    rintro _ _ _ ⟨_⟩
    exact isSmallRelativeTo_of_finite ..
  isSmallRelativeTo_J := by
    rintro _ _ _ ⟨_⟩
    exact isSmallRelativeTo_of_finite ..

/-- Example: the (−1)-truncated model structure on `Type` is cofibrantly generated, by
`I = {∅ ⟶ 1}` and `J = {1 ⟶ 2}`; `Type` is complete and cocomplete.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Example C.1.4.
See more: Schwede, Symmetric spectra, Definition 1.3 (the definition); Antolín-Camarena–Barthel, The
nine model category structures on the category of sets, arXiv:2508.15731, Theorem 4.3, table row
inj, surj ∪ inj_∅, (−1)-types (the model structure).
Catalogue: ht-def-cofibrantly-generated-model-category. -/
theorem
    isCofibrantlyGenerated_truncModelCategory_prepWitness :
    ModelCategory.IsCofibrantlyGenerated.{0} Type := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  exact ⟨truncCofibrantGenerators_prepWitness⟩

end TruncCofibrantlyGenerated

end CompactlyGeneratedSanity
