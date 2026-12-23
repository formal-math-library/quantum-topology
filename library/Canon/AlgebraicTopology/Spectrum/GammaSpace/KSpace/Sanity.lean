import Canon.AlgebraicTopology.Spectrum.GammaSpace.KSpace
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Separation.Lemmas

universe u

noncomputable section

namespace GammaKSpace.Sanity

open CategoryTheory FinBasedSet

/-- The representable Γ-space `Γ(m₊, –)`, with discrete values, as a Γ-k-space. -/
def representableK (m : ℕ) : GammaKSpace.{u} :=
  ⟨GammaSpace.representable.{u} m, fun A => by
    change CompactlyGeneratedSpace (TopCat.discrete.obj (ULift (plus m ⟶ A)))
    infer_instance⟩

/-- The constant one-point Γ-space, as a Γ-k-space. -/
def constPoint : GammaKSpace.{u} :=
  ⟨⟨(Functor.const FinBasedSet).obj (TopCat.of PUnit), ⟨⟨⟨PUnit.unit⟩, fun _ => rfl⟩⟩⟩,
    fun _ => inferInstanceAs (CompactlyGeneratedSpace PUnit)⟩

/-- The Γ-space `A ↦ A` with the indiscrete topology, a based map acting as itself. -/
def indiscrete : GammaSpace.{0} :=
  ⟨{ obj A := TopCat.trivial.obj A.obj.X
     map f := TopCat.trivial.map (TypeCat.ofHom f.hom.toFun)
     map_id _ := rfl
     map_comp _ _ := rfl },
    ⟨⟨⟨none⟩, fun o => by
      cases o with
      | none => rfl
      | some i => exact i.elim0⟩⟩⟩

/-- The representable `Γ(1₊, –)` is a Γ-k-space. -/
theorem exists_representable_one :
    ∃ X : GammaKSpace, X.obj = GammaSpace.representable 1 :=
  ⟨representableK 1, rfl⟩

/-- For every `m`, every representable `Γ(m₊, –)` is a Γ-k-space. -/
theorem exists_representable : ∀ m : ℕ, ∃ X : GammaKSpace, X.obj = GammaSpace.representable m :=
  fun m => ⟨representableK m, rfl⟩

/-- The forgetful functor from Γ-k-spaces to Γ-spaces is full and faithful. -/
theorem forget_full_faithful :
    (ObjectProperty.ι _ : GammaKSpace.{u} ⥤ GammaSpace.{u}).Full ∧
      (ObjectProperty.ι _ : GammaKSpace.{u} ⥤ GammaSpace.{u}).Faithful :=
  ⟨inferInstance, inferInstance⟩

/-- A map of Γ-k-spaces yields the underlying natural transformation of functors. -/
def underlyingNatTrans {X Y : GammaKSpace.{u}} (f : X ⟶ Y) : X.obj.obj ⟶ Y.obj.obj :=
  f.hom.hom

/-- In the degenerate case, the constant one-point functor is a Γ-k-space. -/
theorem exists_const_point :
    ∃ X : GammaKSpace.{u}, ∀ A : FinBasedSet, Nonempty (Unique (X.obj.obj.obj A)) :=
  ⟨constPoint, fun _ => ⟨inferInstanceAs (Unique PUnit)⟩⟩

/-- A Γ-space with a value that is not a k-space is not a Γ-k-space. -/
theorem not_exists_of_not_compactlyGenerated :
    ∀ (Y : GammaSpace.{u}) (A : FinBasedSet), ¬ CompactlyGeneratedSpace (Y.obj.obj A) →
      ¬ ∃ X : GammaKSpace.{u}, X.obj = Y := by
  rintro Y A h ⟨X, rfl⟩
  exact h (X.property A)

open Classical in
/-- The Γ-space `n₊ ↦ ℝⁿ`: its value at `A` is the space of maps `x : A → ℝ` with `x(∗) = 0`, and a
based map `f` acts by summing over fibres, `(f_* x)(b) = ∑_{f(a) = b} x(a)` off the basepoint. -/
def realPowers : GammaSpace.{0} :=
  ⟨{ obj A := TopCat.of {x : A.obj.X → ℝ // x A.obj.point = 0}
     map {A B} f := TopCat.ofHom ⟨fun x => ⟨fun b => if b = B.obj.point then 0 else
         ∑ᶠ a, if f.hom.toFun a = b then x.1 a else 0, if_pos rfl⟩, by
       have : Finite A.obj.X := A.property
       refine Continuous.subtype_mk (continuous_pi fun b => ?_) _
       refine Continuous.if_const _ continuous_const ?_
       exact continuous_finsum (fun a => Continuous.if_const _
         ((continuous_apply a).comp continuous_subtype_val) continuous_const)
         (locallyFinite_of_finite _)⟩
     map_id A := by
       ext x b
       show (if b = A.obj.point then 0 else ∑ᶠ a, if a = b then x.1 a else 0) = x.1 b
       by_cases hb : b = A.obj.point
       · rw [if_pos hb, hb, x.2]
       · rw [if_neg hb, finsum_eq_single _ b (fun a ha => if_neg ha), if_pos rfl]
     map_comp {A B C} f g := by
       have : Finite A.obj.X := A.property
       have : Finite B.obj.X := B.property
       have := Fintype.ofFinite A.obj.X
       have := Fintype.ofFinite B.obj.X
       ext x c
       show (if c = C.obj.point then 0 else
           ∑ᶠ a, if g.hom.toFun (f.hom.toFun a) = c then x.1 a else 0) =
         if c = C.obj.point then 0 else ∑ᶠ b, if g.hom.toFun b = c then
           (if b = B.obj.point then 0 else ∑ᶠ a, if f.hom.toFun a = b then x.1 a else 0) else 0
       by_cases hc : c = C.obj.point
       · rw [if_pos hc, if_pos hc]
       rw [if_neg hc, if_neg hc, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
       have step : ∀ b, (if g.hom.toFun b = c then
           (if b = B.obj.point then 0 else ∑ᶠ a, if f.hom.toFun a = b then x.1 a else 0)
             else 0) =
           ∑ a, if f.hom.toFun a = b then (if g.hom.toFun b = c then x.1 a else 0) else 0 := by
         intro b
         rw [finsum_eq_sum_of_fintype]
         by_cases hb : b = B.obj.point
         · have hgb : g.hom.toFun b ≠ c := by
             rw [hb, g.hom.map_point]
             exact Ne.symm hc
           simp [hgb]
         · by_cases hgb : g.hom.toFun b = c
           · simp [hb, hgb]
           · simp [hgb]
       rw [Finset.sum_congr rfl fun b _ => step b, Finset.sum_comm]
       refine Finset.sum_congr rfl fun a _ => ?_
       rw [Finset.sum_eq_single (f.hom.toFun a)]
       · rw [if_pos rfl]
       · intro b _ hb
         exact if_neg (Ne.symm hb)
       · intro h
         exact absurd (Finset.mem_univ _) h },
    ⟨⟨⟨⟨0, rfl⟩⟩, fun x => Subtype.ext (funext fun o => by
      cases o with
      | none => exact x.2
      | some i => exact i.elim0)⟩⟩⟩

/-- The Γ-space `n₊ ↦ ℝⁿ` is a Γ-k-space (its values are metrizable), and its value at `1₊`
is not discrete. -/
theorem exists_realPowers :
    (∃ X : GammaKSpace.{0}, X.obj = realPowers) ∧
      ¬ DiscreteTopology (realPowers.obj.obj (FinBasedSet.plus 1)) := by
  refine ⟨⟨⟨realPowers, fun A => ?_⟩, rfl⟩, fun hd => ?_⟩
  · have : Finite A.obj.X := A.property
    change CompactlyGeneratedSpace {x : A.obj.X → ℝ // x A.obj.point = 0}
    infer_instance
  · let v : ℝ → realPowers.obj.obj (plus 1) := fun t =>
      ⟨fun o => Option.elim o 0 fun _ => t, rfl⟩
    have hv : Continuous v := Continuous.subtype_mk (continuous_pi fun o => by
      cases o with
      | none => exact continuous_const
      | some _ => exact continuous_id) _
    have h := (isOpen_discrete {v 0}).preimage hv
    have e : v ⁻¹' {v 0} = ({0} : Set ℝ) := by
      ext t
      exact ⟨fun h => Set.mem_singleton_iff.2 (congrArg
          (fun y => (y : {x : (plus 1).obj.X → ℝ // x (plus 1).obj.point = 0}).1 (some 0))
          (Set.mem_singleton_iff.1 h)),
        fun h => by rw [Set.mem_singleton_iff.1 h]; rfl⟩
    rw [e] at h
    exact not_isOpen_singleton (0 : ℝ) h

section Cocountable

/-- The cocountable topology on `Set (ULift ℕ)`, an uncountable type: the open sets are the empty
set and the sets with countable complement. -/
@[instance_reducible]
def cocountableTop : TopologicalSpace (Set (ULift.{u} ℕ)) where
  IsOpen U := U = ∅ ∨ Uᶜ.Countable
  isOpen_univ := Or.inr (by rw [Set.compl_univ]; exact Set.countable_empty)
  isOpen_inter U V hU hV := by
    rcases hU with rfl | hU
    · exact Or.inl (Set.empty_inter V)
    rcases hV with rfl | hV
    · exact Or.inl (Set.inter_empty U)
    exact Or.inr (by rw [Set.compl_inter]; exact hU.union hV)
  isOpen_sUnion S hS := by
    by_cases h : ∃ U ∈ S, U ≠ ∅
    · obtain ⟨U, hUS, hU⟩ := h
      exact Or.inr (((hS U hUS).resolve_left hU).mono
        (Set.compl_subset_compl.2 (Set.subset_sUnion_of_mem hUS)))
    · exact Or.inl (Set.sUnion_eq_empty.2 fun U hU => by_contra fun hne => h ⟨U, hU, hne⟩)

attribute [local instance] cocountableTop

open Classical in
/-- The Γ-space `A ↦ ∗ ⊔ (A ∖ ∗) × Z`, with `Z` the cocountable `Set (ULift ℕ)`: a based map acts
on the first factor and sends a point over the basepoint to the basepoint `∗`. -/
def cocountableGamma : GammaSpace.{u} :=
  ⟨{ obj A :=
      TopCat.of (PUnit.{u + 1} ⊕ Σ _ : {a : A.obj.X // a ≠ A.obj.point}, Set (ULift.{u} ℕ))
     map {A B} f := TopCat.ofHom ⟨Sum.elim (fun _ => Sum.inl PUnit.unit) fun p =>
         if h : f.hom.toFun p.1.1 = B.obj.point then Sum.inl PUnit.unit
         else Sum.inr ⟨⟨f.hom.toFun p.1.1, h⟩, p.2⟩, by
       refine continuous_sum_dom.2 ⟨continuous_const, continuous_sigma_iff.2 fun i => ?_⟩
       by_cases h : f.hom.toFun i.1 = B.obj.point
       · simp only [Function.comp_apply, Sum.elim_inr, dif_pos h]
         exact continuous_const
       · simp only [Function.comp_apply, Sum.elim_inr, dif_neg h]
         exact continuous_inr.comp (continuous_sigmaMk (σ := fun _ => Set (ULift.{u} ℕ))
           (i := (⟨f.hom.toFun i.1, h⟩ : {b : B.obj.X // b ≠ B.obj.point})))⟩
     map_id A := by
       ext (_ | ⟨⟨a, ha⟩, z⟩)
       · rfl
       · exact dif_neg ha
     map_comp {A B C} f g := by
       ext (_ | ⟨⟨a, ha⟩, z⟩)
       · rfl
       · by_cases h1 : f.hom.toFun a = B.obj.point
         · simp [h1, g.hom.map_point]
         · by_cases h2 : g.hom.toFun (f.hom.toFun a) = C.obj.point
           · simp [h1, h2]
           · simp [h1, h2] },
    ⟨⟨⟨Sum.inl PUnit.unit⟩, by
      rintro (_ | ⟨⟨a, ha⟩, z⟩)
      · rfl
      · cases a with
        | none => exact absurd rfl ha
        | some i => exact i.elim0⟩⟩⟩

/-- The value of `cocountableGamma` at `1₊` is not a k-space: a compact subset of the cocountable
`Z` is finite, so every subset of the value meets each test map in a closed set, while the copy of
`Z ∖ {∅}` is not closed. -/
theorem not_compactlyGenerated_cocountableGamma :
    ¬ CompactlyGeneratedSpace (cocountableGamma.{u}.obj.obj (plus 1)) := by
  intro hk
  have closed_of_countable : ∀ F : Set (Set (ULift.{u} ℕ)), F.Countable → IsClosed F :=
    fun F hF => isOpen_compl_iff.1 (Or.inr (by rw [compl_compl]; exact hF))
  have finite_of_compact : ∀ T : Set (Set (ULift.{u} ℕ)), IsCompact T → T.Finite := by
    intro T hT
    by_contra hinf
    let e := Set.Infinite.natEmbedding T hinf
    let S' : Set (Set (ULift.{u} ℕ)) := Set.range fun n => (e n : Set (ULift.{u} ℕ))
    have hS'c : S'.Countable := Set.countable_range _
    have hS'i : S'.Infinite :=
      Set.infinite_range_of_injective (Subtype.val_injective.comp e.injective)
    have hS'T : S' ⊆ T := by
      rintro _ ⟨n, rfl⟩
      exact (e n).2
    have hS'k : IsCompact S' := hT.of_isClosed_subset (closed_of_countable S' hS'c) hS'T
    obtain ⟨t, ht⟩ := hS'k.elim_finite_subcover (fun x : S' => (S' \ {x.1})ᶜ)
      (fun x => Or.inr (by rw [compl_compl]; exact hS'c.mono Set.sdiff_subset))
      (fun y hy => Set.mem_iUnion.2 ⟨⟨y, hy⟩, fun h => h.2 rfl⟩)
    refine hS'i ((t.finite_toSet.image Subtype.val).subset fun y hy => ?_)
    obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.1 (ht hy)
    refine ⟨x, hx, ?_⟩
    by_contra hne
    exact hyx ⟨hy, fun h => hne (Eq.symm h)⟩
  let i₀ : {a : (plus 1).obj.X // a ≠ (plus 1).obj.point} := ⟨some 0, Option.some_ne_none 0⟩
  let r : cocountableGamma.{u}.obj.obj (plus 1) → Set (ULift.{u} ℕ) :=
    Sum.elim (fun _ => ∅) fun p => p.2
  have hr : Continuous r :=
    continuous_sum_dom.2 ⟨continuous_const, continuous_sigma_iff.2 fun _ => continuous_id⟩
  let j : Set (ULift.{u} ℕ) → cocountableGamma.{u}.obj.obj (plus 1) := fun z => Sum.inr ⟨i₀, z⟩
  have hj : Continuous j := continuous_inr.comp continuous_sigmaMk
  let S : Set (Set (ULift.{u} ℕ)) := {∅}ᶜ
  have hs : IsClosed (Set.range Sum.inr ∩ r ⁻¹' S :
      Set (cocountableGamma.{u}.obj.obj (plus 1))) := by
    refine CompactlyGeneratedSpace.isClosed' fun K _ _ _ f hf => ?_
    rw [Set.preimage_inter]
    refine (isClosed_range_inr.preimage hf).inter ?_
    have hfin := finite_of_compact _ (isCompact_range (hr.comp hf))
    have e : f ⁻¹' (r ⁻¹' S) = (r ∘ f) ⁻¹' (S ∩ Set.range (r ∘ f)) := by
      ext k
      simp
    rw [e]
    exact (closed_of_countable _ (hfin.subset Set.inter_subset_right).countable).preimage
      (hr.comp hf)
  have hS : IsClosed S := by
    have h := hs.preimage hj
    have e : j ⁻¹' (Set.range Sum.inr ∩ r ⁻¹' S) = S := by
      ext z
      show j z ∈ Set.range Sum.inr ∧ r (j z) ∈ S ↔ z ∈ S
      exact ⟨fun h => h.2, fun h => ⟨Set.mem_range_self _, h⟩⟩
    rwa [e] at h
  have hopen : IsOpen ({∅} : Set (Set (ULift.{u} ℕ))) := by
    have h := hS.isOpen_compl
    rwa [compl_compl] at h
  rcases hopen with h | h
  · exact Set.singleton_ne_empty _ h
  · have hu : (Set.univ : Set (Set (ULift.{u} ℕ))).Countable := by
      rw [← Set.compl_union_self {∅}]
      exact h.union (Set.countable_singleton _)
    have := Set.countable_univ_iff.1 hu
    obtain ⟨g, hg⟩ := exists_surjective_nat (Set (ULift.{u} ℕ))
    exact Function.cantor_surjective (g ∘ ULift.down) (hg.comp ULift.down_surjective)

end Cocountable

/-- The cocountable Γ-space `A ↦ ∗ ⊔ (A ∖ ∗) × Z` is not a Γ-k-space. -/
theorem not_exists_cocountableGamma : ¬ ∃ X : GammaKSpace, X.obj = cocountableGamma :=
  not_exists_of_not_compactlyGenerated _ _ not_compactlyGenerated_cocountableGamma

/-- The Γ-space `A ↦ A`, indiscrete, is a Γ-k-space. -/
theorem exists_indiscrete : ∃ X : GammaKSpace, X.obj = indiscrete :=
  ⟨⟨indiscrete, fun A => by
    change CompactlyGeneratedSpace (TopCat.trivial.obj A.obj.X)
    have : FirstCountableTopology (TopCat.trivial.obj A.obj.X) :=
      ⟨fun x => by rw [show nhds x = ⊤ from nhds_top]; infer_instance⟩
    infer_instance⟩, rfl⟩

/-- The constant functor at the two-point discrete space is not a Γ-k-space. -/
theorem not_exists_const_bool :
    ¬ ∃ X : GammaKSpace.{0}, X.obj.obj = (Functor.const FinBasedSet).obj (TopCat.of Bool) := by
  rintro ⟨X, hX⟩
  obtain ⟨h⟩ := X.obj.property
  rw [hX] at h
  have e : Unique Bool := h
  exact Bool.false_ne_true ((e.uniq false).trans (e.uniq true).symm)

end GammaKSpace.Sanity

end

#print axioms GammaKSpace.Sanity.exists_representable_one
#print axioms GammaKSpace.Sanity.exists_representable
#print axioms GammaKSpace.Sanity.forget_full_faithful
#print axioms GammaKSpace.Sanity.underlyingNatTrans
#print axioms GammaKSpace.Sanity.exists_const_point
#print axioms GammaKSpace.Sanity.exists_realPowers
#print axioms GammaKSpace.Sanity.not_exists_of_not_compactlyGenerated
#print axioms GammaKSpace.Sanity.not_exists_cocountableGamma
#print axioms GammaKSpace.Sanity.exists_indiscrete
#print axioms GammaKSpace.Sanity.not_exists_const_bool
