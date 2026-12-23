import Canon.AlgebraicTopology.Quasicategory.ExactFunctor.Sanity
import Canon.InfinityCat.StableRelativeTensor.Sanity
import Canon.Lemmas.FurtherTheorems.PerfectStacks.SmallTensor.Contractible
import Canon.Lemmas.FurtherTheorems.PerfectStacks.SmallTensor.EvenComplexes
import Canon.Lemmas.FurtherTheorems.PerfectStacks.SmallTensor.StableTensorProduct
import Canon.FurtherTheorems.PerfectStacks.SmallTensor
import Canon.Models.FurtherTheorems.PerfectStacks.SmallTensor.PerfectPoint
import Canon.Models.FurtherTheorems.PerfectStacks.SmallTensor.PerfectUnitLaw

/-!
# Tests of relative tensor products of small stable infinity-categories

The compact objects of a compactly generated stable infinity-category and the perfect complexes on a
perfect stack are objects of `st`. All sheaves on `Spec k` are too many, the complexes of vector
spaces of even total dimension lack retracts, and the truth values have no zero object.

With the trivial actions of the point on the truth values, conjunction is balanced and exact in each
variable, and the first projection is exact in the first variable only. With the extended natural
numbers under multiplication acting on themselves from both sides, `(x, y) ↦ x * y` is balanced and
`(x, y) ↦ sign x * y` is not.

Every functor that is balanced and exact in each variable factors through the tensor product, up to
natural equivalence in one way. Over the point it is the tensor product of stable
infinity-categories. For a map `X ⟶ Y` of perfect stacks the perfect complexes on `X` are the
tensor product of those on `X` and on `Y` over those on `Y`.
-/

namespace FurtherTheorems.PerfectStacks.SmallTensorSanity

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
  InfinityCat DerivedGeometry DerivedGeometry.Prestack

open scoped Cardinal

/-! ### Small stable infinity-categories -/

/-- **Compact objects.** The compact objects of a compactly generated stable infinity-category form
an object of `st`. -/
theorem isSmallStable_compact {C : SSet.{u}} (hC : SSet.IsStableCategory C)
    (hg : InfinityCat.IsCompactlyGenerated.{w} C) :
    IsSmallStable.{w} (InfinityCat.fullSubcomplex C
      {x | SSet.IsCardinalCompact.{w} ℵ₀ x} : SSet.{u}) :=
  isSmallStable_compactObjects hC hg

/-- **Perfect complexes.** The perfect complexes on a perfect stack form an object of `st`. -/
theorem isSmallStable_perfectComplexes {k : Type u} [CommRing k] {Y : Prestack k}
    (hY : IsPerfectQC Y) :
    IsSmallStable.{u} (deltaUnderlying 1 (associativeMonoidal (perfProj Y)) : SSet.{u + 1}) :=
  isSmallStable_perf hY

/-- **Size.** Over a nonzero ring `k` the sheaves on `Spec k` form a stable infinity-category in
which idempotents split, but no object of `st`: they are too many. -/
theorem not_isSmallStable_sheaves (k : Type u) [CommRing k] [Nontrivial k] :
    SSet.IsStableCategory (QC (point k) : SSet.{u + 1}) ∧
      SSet.IsIdempotentComplete (QC (point k) : SSet.{u + 1}) ∧
        ¬ IsSmallStable.{u} (QC (point k) : SSet.{u + 1}) := by
  have hco : SSet.IsCocomplete.{u} (QC (point k) : SSet.{u + 1}) :=
    (DerivedGeometry.FurtherTheory.compactlyGenerated_qc_point k).1.2.1
  obtain ⟨x, hx⟩ := exists_not_isZeroVertex_qc_point k
  exact ⟨FurtherTheory.SimplicialModules.isStableCategory_qc _,
    fun p => hco idemShape (fun _ => Countable.toSmall _) p, fun h => hx (h.isZeroVertex hco x)⟩

/-- **Idempotents.** The complexes of vector spaces whose total homology has finite even dimension
form a stable infinity-category that is no object of `st`, however large the sets of simplices may
be: a line is a retract of a plane. -/
theorem not_isSmallStable_evenComplexes (k : Type u) [Field k] :
    SSet.IsStableCategory (InfinityCat.fullSubcomplex (derivedInfinityCategory (ModuleCat.{u} k))
      (evenComplexes k) : SSet.{u + 1}) ∧
    ¬ IsSmallStable.{u + 1} (InfinityCat.fullSubcomplex
      (derivedInfinityCategory (ModuleCat.{u} k)) (evenComplexes k) : SSet.{u + 1}) :=
  ⟨isStableCategory_evenComplexes, fun h => not_isIdempotentComplete_evenComplexes k h.2.1⟩

/-- **Stability.** The truth values with implication have all colimits, but no zero object. -/
theorem not_isSmallStable_prop :
    SSet.IsIdempotentComplete (nerve Prop) ∧ ¬ IsSmallStable.{0} (nerve Prop) := by
  have hp := PresentableCategorySanity.isPresentable_succ_nerve_of_completeLattice Prop
  refine ⟨fun p => hp.1 idemShape (fun _ => inferInstance) p, ?_⟩
  rintro ⟨hs, -⟩
  obtain ⟨z, hi, ht⟩ := hs.exists_zero
  obtain ⟨q, rfl⟩ := nerveEquiv.symm.surjective z
  exact (SSet.trivialFibrations_toUnit_homSpace_nerve_iff q False).1
    (hi (nerveEquiv.symm False)) ((SSet.NerveLimit.isHomTerminal_nerve_iff q).1 ht True trivial)

/-- **Smallness is up to equivalence.** The category with one isomorphism between any two `w`-small
types is equivalent to a point, so it is an object of `st`, though it has too many objects to be
`w`-small. -/
theorem isSmallStable_codiscrete :
    IsSmallStable.{w} (nerve (Codiscrete (Type w))) ∧
      ¬ Small.{w} ((nerve (Codiscrete (Type w))) _⦋0⦌) := by
  refine ⟨isSmallStable_of_contractible
    (StableTensorProductSanity.trivialFibrations_toUnit_indiscrete PUnit)
    (nerveEquiv.symm ⟨PUnit⟩), fun (_ : Small.{w} ((nerve (Codiscrete (Type w))) _⦋0⦌)) =>
      not_small_type.{w, w} (small_of_injective (β := (nerve (Codiscrete (Type w))) _⦋0⦌)
        (f := fun X => nerveEquiv.symm ⟨X⟩) fun _ _ h =>
          congrArg Codiscrete.as (nerveEquiv.symm.injective h))⟩

/-- **Invariance.** Of two equivalent infinity-categories both or none are objects of `st`. -/
theorem isSmallStable_iff_of_isEquivalence {X Y : SSet.{u}} {F : X ⟶ Y}
    (hF : InfinityCat.IsEquivalence F) : IsSmallStable.{w} X ↔ IsSmallStable.{w} Y := by
  obtain ⟨_, _, G, h₁, h₂⟩ := id hF
  exact ⟨fun h => h.of_isEquivalence hF,
    fun h => h.of_isEquivalence ⟨inferInstance, inferInstance, F, h₂.symm, h₁.symm⟩⟩

/-- **Smallness in the own universe.** If `w` is the universe of the simplicial sets, then every
stable infinity-category in which idempotents split is an object of `st`. -/
theorem isSmallStable_iff_of_universe {T : SSet.{u}} :
    IsSmallStable.{u} T ↔ SSet.IsStableCategory T ∧ SSet.IsIdempotentComplete T :=
  isSmallStable_self_iff

/-! ### Functors exact in each variable -/

/-- **Colimits in each variable.** A balanced functor that preserves small colimits in each variable
is exact in each variable. -/
theorem isBalancedExact_of_isBalancedCocontinuous {A M N E : SSet.{u}} {p : A ⟶ NDelta.{u} 1}
    {r : M ⟶ A} {l : N ⟶ A} {G : pullback r l ⟶ E} (h : IsBalancedCocontinuous.{w} p r l G) :
    IsBalancedExact p r l G := by
  obtain ⟨h₀, H, ⟨h₁, h₂⟩, e⟩ := h
  exact ⟨h₀, H, fun y K _ => h₁ y K fun _ => inferInstance,
    fun x K _ => h₂ x K fun _ => inferInstance, e⟩

/-- With the trivial actions of the point on the truth values, each pair of objects lies in the
fibre of the bar construction over `[0]`. -/
theorem exists_barEnds_eq (x y : (tensoredUnderlying (𝟙 (NDelta.{0} 1)) (snd (nerve Prop) _) :
      SSet.{0}) _⦋0⦌) :
    ∃ b, (barEnds (𝟙 (NDelta.{0} 1)) (snd (nerve Prop) _) (snd (nerve Prop) _)).app _ b =
      (x, y) := by
  have h (z : (tensoredUnderlying (𝟙 (NDelta.{0} 1)) (snd (nerve Prop) _) : SSet.{0}) _⦋0⦌) :
      (snd (nerve Prop) (NDelta.{0} 1)).app _ z.1 = NDelta.pt fun _ => ⦋0⦌ :=
    (vertex_mem_fibre_iff _ _ _).1 z.2
  obtain ⟨b, h₁, h₂⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback
    (snd (nerve Prop) (NDelta.{0} 1)) (snd (nerve Prop) (NDelta.{0} 1))) (Δ := op ⦋0⦌)
    x.1 y.1 ((h x).trans (h y).symm)
  exact ⟨⟨b, (vertex_mem_fibre_iff _ _ _).2 ((congrArg (fun z => (snd (nerve Prop)
    (NDelta.{0} 1)).app (op ⦋0⦌) z) h₁).trans (h x))⟩, Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)⟩

/-- A functor on the truth values that gives a functor `K` on the bar construction over `[0]` has
the values of `K`. -/
theorem exists_values {K : nerve Prop ⊗ nerve Prop ⟶ nerve Prop}
    {H : (tensoredUnderlying (𝟙 (NDelta.{0} 1)) (snd (nerve Prop) _) : SSet.{0}) ⊗
      (tensoredUnderlying (𝟙 (NDelta.{0} 1)) (snd (nerve Prop) _) : SSet.{0}) ⟶ nerve Prop}
    (h : AreNaturallyEquivalent ((fibre (barToBase (𝟙 (NDelta.{0} 1)) (snd (nerve Prop) _)
      (snd (nerve Prop) _)) (NDelta.pt fun _ => ⦋0⦌)).ι ≫
        lift (pullback.fst _ _ ≫ fst _ _) (pullback.snd _ _ ≫ fst _ _) ≫ K)
      (barEnds (𝟙 (NDelta.{0} 1)) (snd (nerve Prop) _) (snd (nerve Prop) _) ≫ H)) :
    ∃ i : (tensoredUnderlying (𝟙 (NDelta.{0} 1)) (snd (nerve Prop) (NDelta.{0} 1)) : SSet.{0}) ≅
      nerve Prop, (i.inv ⊗ₘ i.inv) ≫ H = K := by
  obtain ⟨i, hi⟩ := StableRelativeTensorSanity.exists_underlyingIso Prop
  refine ⟨i, nerve_hom_ext_of_isThin fun k => nerveEquiv.injective ?_⟩
  obtain ⟨b, hb⟩ := exists_barEnds_eq (i.inv.app _ k.1) (i.inv.app _ k.2)
  have e := StableRelativeTensorSanity.app_eq_of_areNaturallyEquivalent h b
  rw [StableRelativeTensorSanity.barEnds_comp, ← hi] at e
  refine (congrArg (fun z => nerveEquiv (H.app _ z)) hb.symm).trans (e.symm.trans ?_)
  refine (congrArg (fun z => nerveEquiv (((i.hom ⊗ₘ i.hom) ≫ K).app _ z)) hb).trans ?_
  exact congrArg (fun φ => nerveEquiv (φ.app (op ⦋0⦌) k))
    (show (i.inv ⊗ₘ i.inv) ≫ (i.hom ⊗ₘ i.hom) ≫ K = K by
      rw [tensorHom_comp_tensorHom_assoc, i.inv_hom_id, id_tensorHom_id, Category.id_comp])

/-- **Exact in each variable, not in both together.** With the trivial actions of the point on the
truth values, conjunction is balanced and exact in each variable. It is exact in no sense on pairs:
it does not carry the join of `(True, False)` and `(False, True)` to a join. -/
theorem inf_balanced_exact :
    let r := snd (nerve Prop) (NDelta.{0} 1)
    let U : SSet.{0} := tensoredUnderlying (𝟙 _) r
    let G : pullback r r ⟶ nerve Prop :=
      lift (pullback.fst r r ≫ fst _ _) (pullback.snd r r ≫ fst _ _) ≫ MeetFam.infMap Prop
    IsBalancedExact (𝟙 _) r r G ∧
      ¬ ∃ H : U ⊗ U ⟶ nerve Prop, SSet.IsRightExact H ∧
        AreNaturallyEquivalent ((fibre (barToBase (𝟙 _) r r) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ G)
          (barEnds (𝟙 _) r r ≫ H) := by
  refine ⟨isBalancedExact_of_isBalancedCocontinuous
    StableRelativeTensorSanity.inf_balanced_not_tensor.2.1, ?_⟩
  rintro ⟨H, hH, h⟩
  obtain ⟨i, hi⟩ := exists_values h
  have hK := SSet.isRightExact_comp
    (SSet.isRightExact_of_isIso ((nerveProdOrderIso Prop).inv ≫ (i.inv ⊗ₘ i.inv))) hH
  rw [Category.assoc, hi, MeetFam.infMap, Iso.inv_hom_id_assoc,
    SSet.isRightExact_nerveMap_iff_isLUB] at hK
  have hl := hK {⟨True, False⟩, ⟨False, True⟩} (Set.toFinite _) ⟨True, True⟩
    ⟨fun _ _ => ⟨le_top, le_top⟩, fun _ hb => ⟨(hb (Or.inl rfl)).1, (hb (Or.inr rfl)).2⟩⟩
  refine (show True ⊓ True ≤ False from (isLUB_le_iff hl).2 ?_) ⟨trivial, trivial⟩
  rintro _ ⟨x, rfl | rfl, rfl⟩
  exacts [fun h => h.2, fun h => h.1]

/-- **Exact in one variable alone.** The first projection inverts the coCartesian edges and is exact
in the first variable, but it is constant in the second. -/
theorem fst_not_balanced_exact :
    let r := snd (nerve Prop) (NDelta.{0} 1)
    let U : SSet.{0} := tensoredUnderlying (𝟙 _) r
    let G : pullback r r ⟶ nerve Prop :=
      lift (pullback.fst r r ≫ fst _ _) (pullback.snd r r ≫ fst _ _) ≫ fst _ _
    (∀ e, IsCoCartesianEdge (barToBase (𝟙 _) r r) e →
        InfinityCat.IsInvertibleEdge (Edge.mk' (G.app _ e))) ∧
      (∃ H : U ⊗ U ⟶ nerve Prop, (∀ y, SSet.IsRightExact (lift (𝟙 U) (SSet.const y) ≫ H)) ∧
        AreNaturallyEquivalent ((fibre (barToBase (𝟙 _) r r) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ G)
          (barEnds (𝟙 _) r r ≫ H)) ∧
      ¬ IsBalancedExact (𝟙 _) r r G := by
  intro r U G
  have e : G = pullback.fst r r ≫ fst _ _ := lift_fst _ _
  obtain ⟨h₁, ⟨H, hH, h₂⟩, -⟩ := StableRelativeTensorSanity.fst_not_balanced.{0}
  rw [e]
  refine ⟨h₁, ⟨H, fun y K _ => hH y K fun _ => inferInstance, h₂⟩, ?_⟩
  rintro ⟨-, H, -, hH, h⟩
  rw [← e] at h
  obtain ⟨i, hi⟩ := exists_values h
  obtain ⟨t, ht⟩ : ∃ t : (nerve Prop) _⦋0⦌, nerveEquiv t = True := nerveEquiv.surjective True
  have ht' : i.inv ≫ lift (SSet.const (i.inv.app _ t)) (𝟙 _) ≫ H =
      nerveMap (monotone_const (α := Prop) (c := True)).functor := by
    rw [comp_lift_assoc, SSet.comp_const, Category.comp_id, ← SSet.const_comp,
      ← Category.id_comp i.inv, ← lift_map_assoc, Category.id_comp, hi, lift_fst]
    exact nerve_hom_ext_of_isThin fun k => nerveEquiv.injective ht
  have hx := SSet.isRightExact_comp (SSet.isRightExact_of_isIso i.inv) (hH (i.inv.app _ t))
  rw [ht', SSet.isRightExact_nerveMap_iff_sup_bot] at hx
  exact true_ne_false hx.1

/-- **Exactness does not give balancing.** Take the base for the right module and its part over the
nonzero intervals for the left one: no object lies in the fibre of the bar construction over `[0]`,
so every functor is exact in each variable there, but the nerve of the cut functor does not invert
the coCartesian edge from `[2]` to `[1]` at the outer vertices. -/
theorem cut_not_balanced_exact :
    let p := 𝟙 (NDelta.{0} 1)
    let P := InfinityCat.fullSubcomplex (NDelta.{0} 1) {x | 0 < ((nerveEquiv x).unop.shape 0).len}
    let G : pullback p P.ι ⟶ NFin.{0} := pullback.fst p P.ι ≫ NDelta.cut 1
    (∃ H : (tensoredUnderlying p p : SSet.{0}) ⊗ (tensoredUnderlying p P.ι : SSet.{0}) ⟶ NFin.{0},
      (∀ y, SSet.IsRightExact (lift (𝟙 _) (SSet.const y) ≫ H)) ∧
        (∀ x, SSet.IsRightExact (lift (SSet.const x) (𝟙 _) ≫ H)) ∧
          AreNaturallyEquivalent ((fibre (barToBase p p P.ι) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ G)
            (barEnds p p P.ι ≫ H)) ∧
      ¬ IsBalancedExact p p P.ι G := by
  intro p P G
  obtain ⟨⟨H, ⟨h₁, h₂⟩, e⟩, hn⟩ := StableRelativeTensorSanity.cut_not_balanced.{0}
  exact ⟨⟨H, fun y K _ => h₁ y K fun _ => inferInstance,
    fun x K _ => h₂ x K fun _ => inferInstance, e⟩, fun h => hn ⟨h.1, H, ⟨h₁, h₂⟩, e⟩⟩

section RealAction

open FurtherTheory.StableRelativeTensor FurtherTheory.StableRelativeTensor.OrderedBar
open MonoidBar OrderedAction StableRelativeTensorSanity

attribute [local instance] isOrderedSMul_self

/-- **A real action.** With the extended natural numbers under multiplication acting on themselves
from both sides, `(x, y) ↦ x * y` is balanced and exact in each variable. `(x, y) ↦ sign x * y` is
exact in each variable but not balanced. -/
theorem mul_balanced_exact_enat :
    IsBalancedExact (orderedBarProj ℕ∞) (rightProj ℕ∞) (proj ℕ∞ ℕ∞) (cutMap mul_mono_enat) ∧
      ¬ IsBalancedExact (orderedBarProj ℕ∞) (rightProj ℕ∞) (proj ℕ∞ ℕ∞) (cutMap signMul_mono) := by
  refine ⟨isBalancedExact_of_isBalancedCocontinuous mul_balanced_enat.1, fun h => ?_⟩
  obtain ⟨⟨H, hH, e⟩, hn, -⟩ := signMul_not_balanced_enat
  exact hn ⟨h.1, H, hH, e⟩

end RealAction

/-- **Not only the equivalences.** The natural transformation from the constant `False` to
conjunction is an edge among the functors that are balanced and exact in each variable, and it is
not invertible. -/
theorem exists_edge_not_invertible :
    ∃ e : ((ihom (pullback (snd (nerve Prop) (NDelta.{0} 1)) (snd (nerve Prop) (NDelta.{0} 1)))).obj
        (nerve Prop)) _⦋1⦌,
      e ∈ (balancedExactFunctors (𝟙 (NDelta.{0} 1)) (snd (nerve Prop) _) (snd (nerve Prop) _)
        (nerve Prop)).obj (op ⦋1⦌) ∧ ¬ InfinityCat.IsInvertibleEdge (Edge.mk' e) := by
  obtain ⟨e, he, hn⟩ := StableRelativeTensorSanity.exists_edge_not_invertible
  exact ⟨e, fun v => isBalancedExact_of_isBalancedCocontinuous (he v), hn⟩

/-! ### Tensor products -/

section Setting

variable {A M N T : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A} {P : pullback r l ⟶ T}

/-- **The universal property.** Every functor to an object of `st` that is balanced and exact in
each variable factors through the tensor product, by an exact functor that is unique up to natural
equivalence. -/
theorem exists_unique_factor (h : IsSmallStableTensor.{w} p r l P) {E : SSet.{u}}
    (hE : IsSmallStable.{w} E) {G : pullback r l ⟶ E} (hG : IsBalancedExact p r l G) :
    ∃ φ : T ⟶ E, SSet.IsRightExact φ ∧ AreNaturallyEquivalent (P ≫ φ) G ∧
      ∀ ψ : T ⟶ E, SSet.IsRightExact ψ → AreNaturallyEquivalent (P ≫ ψ) G →
        AreNaturallyEquivalent φ ψ := by
  have := hE.1.quasicategory
  obtain ⟨φ, hφ, e⟩ := h.exists_factor hE hG
  exact ⟨φ, hφ, e, fun ψ hψ e' => h.areNaturallyEquivalent hE hφ hψ (e.trans e'.symm)⟩

/-- Two tensor products are equivalent compatibly with their universal functors. -/
theorem exists_isEquivalence (h : IsSmallStableTensor.{w} p r l P) {T' : SSet.{u}}
    {P' : pullback r l ⟶ T'} (h' : IsSmallStableTensor.{w} p r l P') :
    ∃ φ : T ⟶ T', InfinityCat.IsEquivalence φ ∧ AreNaturallyEquivalent (P ≫ φ) P' :=
  h.exists_isEquivalence h'

end Setting

/-- **The tensor product without an action.** Let the point act on `M` from the right and on `N`
from the left, and let `U` and `V` be models of the two underlying infinity-categories. Then the
tensor product over the point is the tensor product of `U` and `V` as stable infinity-categories in
which idempotents split. -/
theorem isSmallStableTensor_iff_absolute {M N U V T : SSet.{u}} {p : NDelta.{u} 1 ⟶ NDelta.{u} 1}
    (hp : p = 𝟙 _) {r : M ⟶ NDelta.{u} 1} {l : N ⟶ NDelta.{u} 1}
    {R : (tensoredUnderlying p r : SSet.{u}) ⟶ U} {L : (tensoredUnderlying p l : SSet.{u}) ⟶ V}
    (hr : IsLeftTensored (reversedMonoidal p) r) (hl : IsLeftTensored p l)
    (hR : InfinityCat.IsEquivalence R) (hL : InfinityCat.IsEquivalence L) {P : pullback r l ⟶ T}
    {H : U ⊗ V ⟶ T}
    (hH : AreNaturallyEquivalent ((fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ P)
      ((barEnds p r l ≫ (R ⊗ₘ L)) ≫ H)) :
    IsSmallStableTensor.{u} p r l P ↔
      (∀ e, IsCoCartesianEdge (barToBase p r l) e →
        InfinityCat.IsInvertibleEdge (Edge.mk' (P.app _ e))) ∧
      (SSet.IsIdempotentComplete U ∧ SSet.IsIdempotentComplete V) ∧
        ∃ (D : SSet.StableTensorProduct U V) (e : D.carrier = T), D.mul ≫ eqToHom e = H := by
  subst hp
  exact isSmallStableTensor_iff_stableTensorProduct hr hl hR hL hH

/-- Over the point acting on itself, every value of a functor that is balanced and exact in each
variable is initial. -/
theorem isHomInitial_of_balanced_exact_point {E : SSet.{u}} [Quasicategory E]
    {G : pullback (𝟙 (NDelta.{u} 1)) (𝟙 (NDelta.{u} 1)) ⟶ E}
    (hG : IsBalancedExact (𝟙 _) (𝟙 _) (𝟙 _) G) (v : _) : IsHomInitial E (G.app (op ⦋0⦌) v) := by
  let φ := barToBase (𝟙 (NDelta.{u} 1)) (𝟙 _) (𝟙 _)
  have : IsIso φ := by unfold φ barToBase; infer_instance
  let z₀ : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ => ⦋0⦌
  let w : (fibre φ z₀ : SSet.{u}) _⦋0⦌ :=
    ⟨(inv φ).app _ z₀, (vertex_mem_fibre_iff _ _ _).2 (app_app_inv φ z₀)⟩
  obtain ⟨hi, H, hH, -, hGH⟩ := hG
  have hU := EnvelopingAlgebraSanity.isTerminalFibre (𝟙 (NDelta.{u} 1) ≫ 𝟙 _) z₀
  have := ExactFunctorSanity.quasicategory_of_isTerminal hU
  have hw : IsStronglyInitial (G.app _ w.1) := by
    let a := (barEnds (𝟙 (NDelta.{u} 1)) (𝟙 _) (𝟙 _)).app _ w
    have h := isStronglyInitial_app_of_isRightExact (hH a.2)
      (isStronglyInitial_of_isHomInitial (ExactFunctorSanity.isHomInitial_of_isTerminal hU a.1))
    have ha : (lift (𝟙 _) (SSet.const a.2) ≫ H).app _ a.1 = H.app _ a :=
      congrArg (H.app _) (Prod.ext rfl (SSet.const_app_vertex a.2 a.1))
    obtain ⟨e, he⟩ := hGH.symm.exists_edge w
    exact (ha ▸ h).of_invStruct he.nonempty_invStruct.some
  obtain ⟨n, hn⟩ := nerveEquiv.symm.surjective (φ.app _ v)
  let g : n ⟶ nerveEquiv z₀ := (show (nerveEquiv z₀).unop ⟶ n.unop from fun _ =>
    SimplexCategory.const _ _ 0).op
  let ψ : NDelta.{u} 1 ⟶ pullback (𝟙 (NDelta.{u} 1)) (𝟙 _) := inv φ
  let d : (NDelta.{u} 1) _⦋0⦌ := nerveEquiv.symm n
  let c : (NDelta.{u} 1) _⦋0⦌ := nerveEquiv.symm (nerveEquiv z₀)
  let e : Edge (ψ.app _ d) (ψ.app _ c) := Edge.map (nerve.edgeMk g) ψ
  have hv : ψ.app _ d = v :=
    (congrArg (ψ.app _) hn).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id φ) _) v)
  have hz : ψ.app _ c = w.1 := congrArg (ψ.app _) (nerveEquiv.symm_apply_apply z₀)
  have he : InfinityCat.IsInvertibleEdge (e.map G) :=
    isInvertibleEdge_of_edge_eq (f := Edge.mk' (G.app _ e.edge)) rfl
      (hi _ (isCoCartesianEdge_of_isIso φ _))
  rw [← hz] at hw
  obtain ⟨I⟩ := he.nonempty_invStruct
  exact hv ▸ (hw.of_invStruct (e := I.inv) ⟨_, I.invHomId, I.homInvId⟩).isHomInitial

/-- **Equivalent models count.** Two isomorphic zero objects exhibit the tensor product of the
point with itself over the point as well as one. -/
theorem isSmallStableTensor_two_zeros :
    IsSmallStableTensor.{0} (𝟙 (NDelta.{0} 1)) (𝟙 (NDelta.{0} 1)) (𝟙 (NDelta.{0} 1))
      (SSet.const (nerveEquiv.symm (Codiscrete.mk true)) : _ ⟶ nerve (Codiscrete Bool)) := by
  let z : (nerve (Codiscrete Bool)) _⦋0⦌ := nerveEquiv.symm (Codiscrete.mk true)
  have hz : ∀ x : (nerve (Codiscrete Bool)) _⦋0⦌, IsHomInitial _ x :=
    StableTensorProductSanity.isHomInitial_indiscrete
  have hexact {X Y : SSet.{0}} [Quasicategory Y] {o : Y _⦋0⦌} (ho : IsHomInitial Y o) :
      SSet.IsRightExact (SSet.const o : X ⟶ Y) := fun K _ =>
    preservesSmallColimits_const_of_isHomInitial.{0} ho K fun _ => inferInstance
  have hbal : IsBalancedExact (𝟙 (NDelta.{0} 1)) (𝟙 _) (𝟙 _)
      (SSet.const z : _ ⟶ nerve (Codiscrete Bool)) := by
    refine ⟨fun e _ => isInvertibleEdge_of_edge_eq (f := Edge.id z) rfl (isInvertibleEdge_id _),
      SSet.const z, fun y => ?_, fun x => ?_, ?_⟩
    · erw [SSet.comp_const]; exact hexact (hz z)
    · erw [SSet.comp_const]; exact hexact (hz z)
    · rw [SSet.comp_const, SSet.comp_const]
      exact areNaturallyEquivalent_refl _
  have hU := EnvelopingAlgebraSanity.isTerminalFibre (𝟙 (NDelta.{0} 1) ≫ 𝟙 _)
    (NDelta.pt fun _ => ⦋0⦌)
  have := ExactFunctorSanity.quasicategory_of_isTerminal hU
  have hUs := isSmallStable_of_contractible.{0}
    (ExactFunctorSanity.trivialFibrations_toUnit_of_isTerminal hU)
    (ExactFunctorSanity.vertexOfIsTerminal hU)
  refine (isSmallStableTensor_iff hbal).2 ⟨⟨hUs, hUs, isSmallStable_of_contractible
    (StableTensorProductSanity.trivialFibrations_toUnit_indiscrete true) z⟩, fun E _ hE => ?_⟩
  obtain ⟨o, ho, -⟩ := hE.1.exists_zero
  let x : (SSet.rightExactFunctors (nerve (Codiscrete Bool)) E : SSet.{0}) _⦋0⦌ :=
    ⟨homVertexEquiv _ E (SSet.const o), (mem_rightExactFunctors_iff _).2
      (by rw [Equiv.symm_apply_apply]; exact hexact ho)⟩
  refine isEquivalence_of_initialValued ⟨x.1, (vertex_mem_fullSubcomplex_iff _).1 x.2⟩
    ⟨((exactRestriction hbal E).app _ x).1,
      (vertex_mem_fullSubcomplex_iff _).1 ((exactRestriction hbal E).app _ x).2⟩
    (fun F hF a => ?_) (fun F hF b => ?_) (exactRestriction hbal E)
  · exact (isStronglyInitial_app_of_isRightExact ((mem_rightExactFunctors_iff F).1
      ((vertex_mem_fullSubcomplex_iff _).2 hF))
        (isStronglyInitial_of_isHomInitial (hz a))).isHomInitial
  · exact isHomInitial_of_balanced_exact_point hF b

/-- **The empty category is no factor.** It has no zero object. -/
theorem not_isSmallStableTensor_empty {T : SSet.{u}}
    (P : pullback (⊥ : (NDelta.{u} 1).Subcomplex).ι (𝟙 _) ⟶ T) :
    ¬ IsSmallStableTensor.{w} (𝟙 _) (⊥ : (NDelta.{u} 1).Subcomplex).ι (𝟙 _) P := fun h => by
  obtain ⟨z, -⟩ := h.1.1.1.exists_zero
  exact z.1.2

/-- **The universal property has content.** A functor with a zero object as its only value exhibits
a tensor product only if every object of its target is initial. -/
theorem isHomInitial_of_isSmallStableTensor_const {A M N T : SSet.{u}} {p : A ⟶ NDelta.{u} 1}
    {r : M ⟶ A} {l : N ⟶ A} {z : T _⦋0⦌} (hz : IsZeroVertex T z)
    (h : IsSmallStableTensor.{w} p r l (SSet.const z)) (t : T _⦋0⦌) : IsHomInitial T t := by
  have := h.1.2.2.1.quasicategory
  have he : AreNaturallyEquivalent (𝟙 T) (SSet.const z) :=
    h.areNaturallyEquivalent h.1.2.2 (isRightExact_id T) (fun K _ =>
      preservesSmallColimits_const_of_isHomInitial.{u} hz.1 K fun _ => inferInstance)
      (by rw [Category.comp_id, SSet.comp_const]; exact areNaturallyEquivalent_refl _)
  let pt : T ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from T
  have hpt : InfinityCat.IsEquivalence pt :=
    ⟨inferInstance, HomInitial.quasicategory_point, SSet.const z, by rwa [SSet.comp_const], by
      rw [stdSimplex.isTerminalObj₀.hom_ext ((SSet.const z : Δ[0] ⟶ T) ≫ pt) (𝟙 _)]
      exact areNaturallyEquivalent_refl _⟩
  refine (hpt.isStronglyInitial_of_app (x := t) ?_).isHomInitial
  exact fun n σ _ => ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩

/-- **Perfect complexes.** Along a map `f : X ⟶ Y` of perfect stacks the perfect complexes on `Y`
act on those on `X`, and the perfect complexes on `X` are the tensor product of those on `X` and on
`Y` over those on `Y`. -/
theorem exists_isSmallStableTensor_perfectComplexes {k : Type u} [CommRing k] {X Y : Prestack k}
    (hX : IsPerfectQC X) (hY : IsPerfectQC Y) (f : X ⟶ Y) :
    ∃ P, IsSmallStableTensor.{u} (associativeMonoidal (perfProj Y))
      (rightModuleOfFunctor.toAlgebra (associativeMonoidal (perfProj X)) (perfMonoidalPullback f))
      (leftModuleOfFunctor.toAlgebra (associativeMonoidal (perfProj Y)) (𝟙 _))
      (T := deltaUnderlying 1 (associativeMonoidal (perfProj X))) P :=
  exists_isSmallStableTensor_perf hX hY f

/-- **The unit law.** Over a nonzero ring `k`, the perfect complexes on `Spec k` are the tensor
product of themselves with themselves over themselves, and they are not all zero. The functor with a
zero complex as its only value does not exhibit them as the tensor product. -/
theorem isSmallStableTensor_perfect_point (k : Type u) [CommRing k] [Nontrivial k] :
    let q := associativeMonoidal (perfProj (point k))
    let r := rightModuleOfFunctor.toAlgebra q (perfMonoidalPullback (𝟙 (point k)))
    let l := leftModuleOfFunctor.toAlgebra q (𝟙 _)
    let T : SSet.{u + 1} := deltaUnderlying 1 q
    (∃ P : pullback r l ⟶ T, IsSmallStableTensor.{u} q r l P) ∧ (∃ t, ¬ IsHomInitial T t) ∧
      ∀ z, IsZeroVertex T z →
        ¬ IsSmallStableTensor.{u} q r l (SSet.const z : pullback r l ⟶ T) := by
  have hk := DerivedGeometry.FurtherTheory.isPerfectQC_point k
  obtain ⟨t, ht⟩ := exists_not_isHomInitial_perf_point k
  exact ⟨exists_isSmallStableTensor_perf hk hk _, ⟨t, ht⟩, fun _ hz h =>
    ht (isHomInitial_of_isSmallStableTensor_const hz h t)⟩

end FurtherTheorems.PerfectStacks.SmallTensorSanity
