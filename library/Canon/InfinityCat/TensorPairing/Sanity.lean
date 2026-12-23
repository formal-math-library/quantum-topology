import Canon.InfinityCat.TensorPairing
import Canon.Lemmas.InfinityCat.CoCartesianHomotopyEnds
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.EquivalentOverPullback
import Canon.Lemmas.InfinityCat.InverseOverBase
import Canon.Lemmas.InfinityCat.LeftModuleFamilyEquivalence
import Canon.Lemmas.InfinityCat.Monadicity.Transfer
import Canon.Lemmas.InfinityCat.OrderedMonoidLeftModules
import Canon.Lemmas.InfinityCat.OrderedMonoidModulesPush
import Canon.Lemmas.InfinityCat.OrderedMonoidSelfModule
import Canon.Lemmas.InfinityCat.OrderedMonoidShift
import Canon.Lemmas.InfinityCat.RelativeTensor.ModuleInvariance
import Canon.Lemmas.InfinityCat.TensorPairingExistence.Action
import Canon.Lemmas.InfinityCat.TensorPairingExistence.BarConstruction
import Canon.Lemmas.FurtherNotions.ModuleTensor.Realise
import Canon.Lemmas.FurtherNotions.SelfModule.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Ring.Parity

/-!
# Tests for the pairing of left modules with objects of a module

Over every module the pairing exists on the two-sided bar construction and is determined up to
natural equivalence, it inverts the edges along which the objects of `q` act, and the object
underlying its value is the action of that underlying the left module and of these objects.  The
functor of pairs exists, has no other balanced values, and whether it exhibits the tensor product
depends on the pairing alone.  The edges of the limit squares are inert, as in the source.

In an ordered commutative monoid as a module over itself every pairing takes an element `m`,
elements `c₁, …, cₙ` and a left module `x` to `x * c₁ * … * cₙ * m`.  Among the sets of natural
numbers, the odd numbers act on their multiples of `3`; with `{7}` and `{5}` these give the odd
multiples of `105`, and twice this set is not the value of a pairing.
-/

namespace InfinityCat.TensorPairingSanity

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

section Module

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  {A : (algebraObjects (associativeMonoidal q)) _⦋0⦌}

/-- Over a module there is a functor out of the tensor product that the pairing gives. -/
theorem nonempty_tensorPairing (h : IsCommutativeModule q s r)
    (A : (algebraObjects (associativeMonoidal q)) _⦋0⦌) : Nonempty (TensorPairing q s r A) :=
  h.nonempty_tensorPairing A

/-- A functor that is naturally equivalent to the pairing is the pairing. -/
theorem isTensorPairing_of_areNaturallyEquivalent {h : IsCommutativeModule q s r}
    {Q Q' : pairingBar q s r A h.comp_eq ⟶
      (fibre (leftModuleFamily.toBase q s r A) (NMarked.pt 0) : SSet.{u})}
    (hQ : IsTensorPairing h A Q) (hQ' : AreNaturallyEquivalent Q Q') : IsTensorPairing h A Q' := by
  obtain ⟨P, hP, hF, H, hH, hH₀, hH₁, hHc⟩ := hQ
  have hb := leftModuleFamily.isCoCartesianFibration_toBase A h
  have := hb.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  obtain ⟨E, hE₀, hE₁, hE⟩ := hQ'
  let i := (fibre (leftModuleFamily.toBase q s r A) (NMarked.pt 0)).ι
  obtain ⟨c, hc, hc₀, hc₁, hcc⟩ := exists_coCartesianHomotopy_of_areNaturallyEquivalentOver hb H hHc
    (areNaturallyEquivalentOver_of_transformation (E ≫ i) (by rw [reassoc_of% hE₀, hH₁])
      (by rw [reassoc_of% hE₁]) (by
        rw [hH₁, Category.assoc, Category.assoc, fibre_ι_comp, comp_const, comp_const, comp_const])
      fun k => isInvertibleEdge_of_edge_eq
        (f := (Edge.mk' (SSet.yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ E))).map i) rfl ((hE k).map i))
  exact ⟨P, hP, hF, c, hc.trans hH, hc₀.trans hH₀, hc₁, hcc⟩

/-- Over a module the pairing exists on the two-sided bar construction, and it is determined up to
natural equivalence. -/
theorem exists_isTensorPairing (h : IsCommutativeModule q s r)
    (A : (algebraObjects (associativeMonoidal q)) _⦋0⦌) :
    ∃ Q, ∀ Q', IsTensorPairing h A Q' ↔ AreNaturallyEquivalent Q Q' := by
  obtain ⟨P⟩ := h.nonempty_tensorPairing A
  obtain ⟨Q, -, hQ⟩ := P.isTensorPairing
  exact ⟨Q, fun Q' => ⟨hQ.areNaturallyEquivalent, isTensorPairing_of_areNaturallyEquivalent hQ⟩⟩

/-- The pairing is balanced: it inverts the edges of the bar construction along which the objects of
`q` act on the left module and on the object of the module. -/
theorem isInvertibleEdge_app {h : IsCommutativeModule q s r}
    {Q : pairingBar q s r A h.comp_eq ⟶
      (fibre (leftModuleFamily.toBase q s r A) (NMarked.pt 0) : SSet.{u})}
    (hQ : IsTensorPairing h A Q) (e : (pairingBar q s r A h.comp_eq) _⦋1⦌)
    (he : IsCoCartesianEdge (pairingBar.interval A h.comp_eq) e) :
    IsInvertibleEdge (Edge.mk' (Q.app _ e)) := by
  have hb := leftModuleFamily.isCoCartesianFibration_toBase A h
  have := hb.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  have hV := FurtherNotions.isCommutativeModule_selfModule h.isSymmetricMonoidal
  obtain ⟨P⟩ := h.nonempty_tensorPairing A
  obtain ⟨Q', ⟨j, G, ⟨hjm, hjN, hjt⟩, hG⟩, hQ'⟩ := P.isTensorPairing
  have hN := leftModuleFamily.toAlgebra_comp q (selfModule.toBase q) (selfModule.toAlgebra q) A
  have sq := (FurtherNotions.bilinearDomain.isPullback_ofBar q s r _ _ h.comp_eq hN).paste_horiz
    (FurtherNotions.bilinearDomain.isPullback_swap ..)
  have hp := bilinearDomain.isCoCartesianFibration_toBase hN
    (leftModuleFamily.isCoCartesianFibration_toBase A hV)
    (leftModuleFamily.isCoCartesianEdge_toAlgebra A hV) h
  have hj : FurtherNotions.bilinearDomain.ofBar q s r _ _ h.comp_eq hN ≫
      FurtherNotions.bilinearDomain.swap .. = j := by
    refine bilinearDomain.hom_ext ?_ ?_ ?_ <;>
      simp [FurtherNotions.bilinearDomain.ofBar, hjN, hjm, hjt]
  rw [hj] at sq
  have : InnerFibration (pairingBar.interval A h.comp_eq) :=
    (IsCoCartesianFibration.of_isPullback sq hp).1
  have : Quasicategory (pairingBar q s r A h.comp_eq) :=
    quasicategory_of_innerFibration (pairingBar.interval A h.comp_eq)
  have : Quasicategory (fibre (leftModuleFamily.toBase q s r A) (NMarked.pt 0) : SSet.{u}) :=
    quasicategory_fibre _ _
  refine isInvertibleEdge_of_edge_eq (f := (Edge.mk' e).map Q) rfl
    ((isInvertibleEdge_map_iff_of_areNaturallyEquivalent (hQ'.areNaturallyEquivalent hQ) _).1 ?_)
  exact isInvertibleEdge_of_edge_eq (f := Edge.mk' (Q'.app _ e)) rfl
    (FurtherNotions.IsTransportToFibre.isInvertibleEdge_app hb.1 ⟨G, hG⟩ (P.isCoCartesianEdge_map _
      ((Straightening.isCoCartesianEdge_app_iff_of_isPullback hp sq e).2 he)))

/-- The functor of pairs determines the pairing: all its balanced values are pairings. -/
theorem isTensorPairing_of_isBalancedValue (P : TensorPairing q s r A)
    {Q : pairingBar q s r A P.isCommutativeModule.comp_eq ⟶
      (fibre (leftModuleFamily.toBase q s r A) (NMarked.pt 0) : SSet.{u})}
    (hQ : modulePairs.IsBalancedValue q _ _ s r (leftModuleFamily.toBase q s r A)
      (leftModuleFamily.toAlgebra_comp q _ _ A) P.isCommutativeModule.comp_eq P.map Q) :
    IsTensorPairing P.isCommutativeModule A Q := by
  have hb := leftModuleFamily.isCoCartesianFibration_toBase A P.isCommutativeModule
  have := hb.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  obtain ⟨Q', ⟨j', G', ⟨hjm', hjN', hjt'⟩, hG'⟩, hQ'⟩ := P.isTensorPairing
  obtain ⟨j, G, ⟨hjm, hjN, hjt⟩, hG⟩ := hQ
  obtain rfl : j = j' := bilinearDomain.hom_ext (hjN.trans hjN'.symm) (hjm.trans hjm'.symm)
    (hjt.trans hjt'.symm)
  exact isTensorPairing_of_areNaturallyEquivalent hQ'
    (FurtherNotions.IsTransportToFibre.areNaturallyEquivalent hb ⟨G', hG'⟩ ⟨G, hG⟩ (.refl _ _))

/-- Whether the functor of pairs exhibits the left modules in the module as the tensor product
depends on the pairing alone. -/
theorem isModuleTensorProduct_iff (P P' : TensorPairing q s r A) :
    IsModuleTensorProduct.{w} q (leftModuleFamily.toBase q (selfModule.toBase q)
          (selfModule.toAlgebra q) A)
        (leftModuleFamily.toAlgebra q (selfModule.toBase q) (selfModule.toAlgebra q) A) s r
        (leftModuleFamily.toBase q s r A) (leftModuleFamily.toAlgebra q s r A) P.map ↔
      IsModuleTensorProduct.{w} q (leftModuleFamily.toBase q (selfModule.toBase q)
          (selfModule.toAlgebra q) A)
        (leftModuleFamily.toAlgebra q (selfModule.toBase q) (selfModule.toAlgebra q) A) s r
        (leftModuleFamily.toBase q s r A) (leftModuleFamily.toAlgebra q s r A) P'.map := by
  have h (P P' : TensorPairing q s r A) (hP : IsModuleTensorProduct.{w} q _ _ s r
      (leftModuleFamily.toBase q s r A) (leftModuleFamily.toAlgebra q s r A) P.map) :
      IsModuleTensorProduct.{w} q _ _ s r
        (leftModuleFamily.toBase q s r A) (leftModuleFamily.toAlgebra q s r A) P'.map := by
    obtain ⟨Q, hPQ, hQ⟩ := P'.isTensorPairing
    exact hP.of_areNaturallyEquivalent P'.map_toAlgebra P'.map_toBase P'.isCoCartesianEdge_map hPQ
      fun _ hR => (isTensorPairing_of_isBalancedValue P hR).areNaturallyEquivalent hQ
  exact ⟨h P P', h P' P⟩

/-- The map `J` takes a pair of a left module `N` in `q` and an object `m` to the pair of an object
underlying `N` and of `m`. -/
def IsUnderlyingPair (J : pairingPairs q s r A ⟶ selfDomain q s r) : Prop :=
  (∃ U, leftModuleFamily.IsUnderlyingFunctor q (selfModule.toBase q) (selfModule.toAlgebra q) A U ∧
      J ≫ selfDomain.fstVar q s r = pairingPairs.module q s r A ≫ U) ∧
    J ≫ selfDomain.sndVar q s r = pairingPairs.object q s r A ∧
    J ≫ selfDomain.toBase q s r = pairingPairs.set q s r A

/-- An underlying functor of left modules preserves coCartesian edges. -/
theorem isCoCartesianEdge_app_underlying (h : IsCommutativeModule q s r)
    {U : leftModuleFamily q s r A ⟶ M} (hU : leftModuleFamily.IsUnderlyingFunctor q s r A U)
    (e : (leftModuleFamily q s r A : SSet.{u}) _⦋1⦌)
    (he : IsCoCartesianEdge (leftModuleFamily.toBase q s r A) e) :
    IsCoCartesianEdge s (U.app _ e) := by
  obtain ⟨H, -, -, h₀, hc, rfl⟩ := hU
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  refine isCoCartesianEdge_app_end h.isCoCartesianFibration.1 H e (h₀ ▸ ?_) hc
  exact (congrArg (IsCoCartesianEdge s) (congrArg (fun z => (leftModuleFamily.value q s r A).app _
    (z, e)) (const_app_one (NDelta.pt.{u} fun _ : Fin 1 => ⦋0⦌) e).symm)).mp
      (leftModuleFamily.isCoCartesianEdge_value A h e he (NDelta.pt fun _ => ⦋0⦌))

/-- The formula of the source: if `act` is the action of `q` on the module, then the object
underlying the value is the action on `m` of the object underlying `N` and of the objects `c`. -/
theorem areNaturallyEquivalent_action {h : IsCommutativeModule q s r}
    {Q : pairingBar q s r A h.comp_eq ⟶
      (fibre (leftModuleFamily.toBase q s r A) (NMarked.pt 0) : SSet.{u})}
    (hQ : IsTensorPairing h A Q) {act : selfDomain q s r ⟶ M} (ha : IsSelfAction h act)
    {U : leftModuleFamily q s r A ⟶ M} (hU : leftModuleFamily.IsUnderlyingFunctor q s r A U)
    {J : pairingPairs q s r A ⟶ selfDomain q s r} (hJ : IsUnderlyingPair J)
    {R : pairingBar q s r A h.comp_eq ⟶ (fibre s (NMarked.pt 0) : SSet.{u})}
    (hR : modulePairs.IsBalancedValue q _ _ s r s (leftModuleFamily.toAlgebra_comp q _ _ A)
      h.comp_eq (J ≫ act) R) :
    AreNaturallyEquivalent R (Q ≫ fibreMap U hU.comp_base (NMarked.pt 0)) := by
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := h.isCoCartesianFibration.1
  have : Quasicategory (fibre s (NMarked.pt 0) : SSet.{u}) := quasicategory_fibre _ _
  obtain ⟨P, hP⟩ := pairingPairs.exists_isTensor A h
  obtain ⟨⟨U', hU', hJ⟩, hJ', hs⟩ := hJ
  obtain ⟨j, G, hj, hG⟩ := hR
  obtain ⟨Q', G', hG'⟩ := FurtherNotions.exists_isTransportToFibre (s := NMarked.pt 0)
    (leftModuleFamily.isCoCartesianFibration_toBase A h) (j ≫ P)
    (H := pairingBar.interval A h.comp_eq ▷ Δ[1] ≫ NMarked.absorbSteps)
    (by
      have := hj.2.2 =≫ NMarked.relabel NMarked.keepBoth
      simp only [Category.assoc, FurtherNotions.NMarked.relabel_otherPoint_keepBoth] at this
      rw [ι₀_comp_assoc, FurtherNotions.NMarked.ι₀_absorbSteps, Category.assoc, hP.1.1]
      exact this.symm)
    (by rw [ι₁_comp_assoc, FurtherNotions.NMarked.ι₁_absorbSteps, comp_const])
  have hQ' := hP.isTensorPairing ⟨j, G', hj, hG'⟩
  obtain ⟨θ, hθ₀, hθ₁, hθ, hθi⟩ :=
    (hP.areNaturallyEquivalentOver_action h ha hU hU' hJ hJ' hs).exists_invertibleTransformation
  refine (FurtherNotions.IsTransportToFibre.areNaturallyEquivalent h.isCoCartesianFibration ⟨G, hG⟩
    (FurtherNotions.IsTransportToFibre.comp_right ⟨G', hG'⟩ U hU.comp_base
      (isCoCartesianEdge_app_underlying h hU)) ?_).trans ((hQ'.areNaturallyEquivalent hQ).comp_right _)
  refine areNaturallyEquivalentOver_of_transformation (j ▷ Δ[1] ≫ θ) ?_ ?_ ?_ (hθi.restrict j)
  · rw [ι₀_comp_assoc, hθ₀]
  · rw [ι₁_comp_assoc, hθ₁, Category.assoc]
  · have := hθ =≫ pullback.snd _ _
    simp only [Category.assoc, h.toAlgebraOver_snd] at this
    rw [Category.assoc, this, whiskerRight_fst_assoc]
    simp only [Category.assoc]

/-- The edges from the limit `(c, A, …, A, N, m)` to the objects are inert: they are given by the
coCartesian edges that forget `N` and then the steps. -/
theorem isLimitFamily_iff (h : IsCommutativeModule q s r) {K : SSet.{u}}
    (N : K ⟶ algebraModules q A) (m : K ⟶ M) (t : K ⟶ NMarked.{u} (Fin 2))
    (F : NDelta.{u} 1 ⊗ K ⟶ M) :
    IsLimitFamily h N m t F ↔ ∃ G : NDelta.{u} 1 ⊗ K ⟶ M,
      HasCoCartesianEdges s r F G
          ((NDelta.{u} 1 ◁ t) ≫
            nervePairArrow (Functor.whiskerLeft (MarkedFin.addSteps 0) MarkedFin.forgetPromoted))
          ((NDelta.{u} 1 ◁ N) ≫ algebraModules.markedEdge q A) ∧
        HasCoCartesianEdges s r G (snd _ _ ≫ m)
          ((NDelta.{u} 1 ◁ t) ≫ nervePairArrow MarkedFin.forgetStepsRight)
          ((NDelta.{u} 1 ◁ N) ≫ algebraModules.coefficientEdge q A) :=
  InfinityCat.isLimitFamily_iff h

end Module

section Value

open OrderedMonoidModule

variable {G : Type u} [CommMonoid G] [PartialOrder G] [MulLeftMono G]

/-- Merging multiplies the element of the last point into the marked one and keeps the others. -/
theorem map_mergePromoted (b : MarkedFin.{u} (Fin 2)) (w : Fin (b.card + 1 + 1) → G) :
    (actionFunctor G).map (MarkedFin.mergePromoted.app b) w =
      (Fin.lastCases (w (Fin.last b.card).castSucc * w (Fin.last (b.card + 1)))
        fun j => w j.castSucc.castSucc : Fin (b.card + 1) → G) := by
  refine funext fun (j : Fin (b.card + 1)) => ?_
  change ∏ i : Fin (b.card + 1 + 1) with
    MarkedPos.keepMap (MarkedPos.sendLast (MarkedPos.marked ())) i = some j, w i = _
  rw [Finset.prod_filter, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  induction j using Fin.lastCases with
  | last =>
    simp [MarkedPos.keepMap, MarkedPos.sendLast, MarkedPos.keep, (Fin.castSucc_lt_last _).ne]
  | cast j =>
    simp [MarkedPos.keepMap, MarkedPos.sendLast, MarkedPos.keep, (Fin.castSucc_lt_last _).ne']

variable {a : G} (h₁ : 1 ≤ a) (h₂ : a * a ≤ a)

/-- The two-sided bar construction of `G` as a module over itself and the left modules over `a`. -/
noncomputable abbrev Bar : SSet.{u} :=
  pairingBar (proj G) (OrderedMonoidModule.toBase G) (toAlgebra G) (algebraVertex h₁ h₂)
    (isCommutativeModule G).comp_eq

/-- The object `b` of the bar construction is the sequence `(m, c₁, …, cₙ, x)` of an element `m`,
the elements `cᵢ` and a left module `x` over `a`: the family of the left module is `(c, a, …, a, x)`
at every interval. -/
def IsSequence {n : ℕ} (m : G) (c : Fin n → G) (x : G) (b : (Bar h₁ h₂) _⦋0⦌) : Prop :=
  (pairingBar.set _ _).app _ b = NMarked.pt n ∧
    (pairingBar.object _ _).app _ b = nerveEquiv.symm ⟨MarkedFin.of n, Fin.snoc c m⟩ ∧
    ∀ X : (DeltaN.{u} 1)ᵒᵖ,
      (algebraModules.markedEdge (proj G) (algebraVertex h₁ h₂) ≫ arrowEnd _ 0).app (op ⦋0⦌)
          ((nerveEquiv.symm X : (NDelta.{u} 1) _⦋0⦌), (pairingBar.module _ _).app _ b) =
        nerveEquiv.symm ⟨FinPtd.of (n + (MarkedFin.cut.obj X).card + 1),
          stepsFamily a _ (Fin.snoc c x)⟩

/-- The left module `L` is the element `x`, on which the elements `c` act: its family is
`(c, a, …, a, x)` at every interval. -/
def IsElement {n : ℕ} (c : Fin n → G) (x : G) (L : (modulesOver h₁ h₂) _⦋0⦌) : Prop :=
  ∀ X : (DeltaN.{u} 1)ᵒᵖ, ((leftModuleFamily.evaluation _ _ _ _).app (op ⦋0⦌)
      ((nerveEquiv.symm X : (NDelta.{u} 1) _⦋0⦌), L)).1 =
    nerveEquiv.symm ⟨MarkedFin.of (n + (MarkedFin.cut.obj X).card),
      stepsFamily a _ (Fin.snoc c x)⟩

/-- The families over a set determine their elements. -/
theorem val_injective {b : MarkedFin.{u} Unit} {v v' : (actionFunctor G).obj b}
    (h : (nerveEquiv.symm ⟨b, v⟩ : (nerve (OrderedElements (actionFunctor G))) _⦋0⦌) =
      nerveEquiv.symm ⟨b, v'⟩) : v = v' :=
  eq_of_heq (OrderedElements.mk.inj (nerveEquiv.symm.injective h)).2

/-- The map of marked sets that a transformation gives at a sequence. -/
theorem ihomEdge_set {n : ℕ} {b : (Bar h₁ h₂) _⦋0⦌}
    (hb : (pairingBar.set _ _).app _ b = NMarked.pt n) (X : (DeltaN.{u} 1)ᵒᵖ)
    {H K : MarkedFin.{u} (Fin 2) × (DeltaN.{u} 1)ᵒᵖ ⥤ MarkedFin.{u} Unit} (α : H ⟶ K) :
    ihomEdge (((NDelta.{u} 1 ◁ pairingBar.set _ _) ≫ nervePairArrow α).app (op ⦋0⦌)
        ((nerveEquiv.symm X : (NDelta.{u} 1) _⦋0⦌), b)) =
      ComposableArrows.mk₁ (α.app (MarkedFin.of n, X)) :=
  (congrArg (fun t => ihomEdge ((nervePairArrow α).app (op ⦋0⦌)
    ((nerveEquiv.symm X : (NDelta.{u} 1) _⦋0⦌), t))) hb).trans
      (ihomEdge_nervePairArrow α (MarkedFin.of n) X)

/-- The limit of the left module `x` and the element `m` of a sequence is `(c, a, …, a, x, m)` at
every interval. -/
theorem app_of_isLimitFamily
    {F : NDelta.{u} 1 ⊗ Bar h₁ h₂ ⟶ nerve (OrderedElements (actionFunctor G))}
    (hF : IsLimitFamily (isCommutativeModule G) (pairingBar.module _ _) (pairingBar.object _ _)
      (pairingBar.set _ _) F)
    {n : ℕ} {c : Fin n → G} {x m : G} {b : (Bar h₁ h₂) _⦋0⦌} (hb : IsSequence h₁ h₂ m c x b)
    (X : (DeltaN.{u} 1)ᵒᵖ) :
    F.app (op ⦋0⦌) ((nerveEquiv.symm X : (NDelta.{u} 1) _⦋0⦌), b) =
      nerveEquiv.symm ⟨MarkedFin.of (n + (MarkedFin.cut.obj X).card + 1),
        (Fin.snoc (stepsFamily a _ (Fin.snoc c x)) m : Fin _ → G)⟩ := by
  obtain ⟨hset, hm, hy⟩ := hb
  obtain ⟨F', hF₁, η, hη, hη₀, hη₁, hηs, -⟩ := (isLimitFamily_iff ..).1 hF
  have hr := hF₁.comp_algebra.1
  obtain ⟨ζ, hζ, hζ₀, hζ₁, hζs, -⟩ := hF₁
  let y : (NDelta.{u} 1 ⊗ Bar h₁ h₂ : SSet.{u}) _⦋0⦌ :=
    ((nerveEquiv.symm X : (NDelta.{u} 1) _⦋0⦌), b)
  obtain ⟨w, hw, hw'⟩ := exists_pushed (hζ y) (hζs ▸ ihomEdge_set h₁ h₂ hset X _)
  obtain ⟨w₂, hw₂, hw₂'⟩ := exists_pushed (hη y) (hηs ▸ ihomEdge_set h₁ h₂ hset X _)
  rw [hζ₀] at hw
  rw [hζ₁] at hw'
  rw [hη₀] at hw₂
  rw [hη₁] at hw₂'
  obtain rfl := val_injective (hw₂.symm.trans hw')
  refine hw.trans (congrArg (fun v => nerveEquiv.symm (OrderedElements.mk _ v)) ?_)
  refine funext fun (j : Fin (n + (MarkedFin.cut.obj X).card + 1 + 1)) => ?_
  induction j using Fin.lastCases with
  | last =>
    refine Eq.trans ?_ (Fin.snoc_last (α := fun _ => G) m _).symm
    exact ((map_last _ (pairingPairs.forgetStepsRight_ne_marked (MarkedFin.of n, X)) _).trans
      (map_last _ (pairingPairs.forgetPromoted_ne_marked (MarkedFin.of n, X)) w)).symm.trans
        ((congrFun (val_injective (hw₂'.symm.trans hm)) (Fin.last n)).trans
          (Fin.snoc_last (α := fun _ => G) m c))
  | cast j =>
    refine Eq.trans ?_ (Fin.snoc_castSucc (α := fun _ => G) m _ j).symm
    have h := congrArg nerveEquiv ((congrArg ((toAlgebra G).app _) hw).symm.trans
      ((app_app_of_comp_eq hr y).trans (hy X)))
    rw [Equiv.apply_symm_apply] at h
    exact (map_forgetMarked G (n + (MarkedFin.cut.obj X).card + 1) w j).symm.trans
      (congrFun (eq_of_heq (OrderedElements.mk.inj h).2) j)

/-- The value: in an ordered monoid as a module over itself the pairing takes `m`, elements `c` and
a left module `x` to the left module `x * ∏ c * m`. -/
theorem isElement_isTensorPairing
    {Q : Bar h₁ h₂ ⟶ (fibre (leftModuleFamily.toBase (proj G) (OrderedMonoidModule.toBase G)
      (toAlgebra G) (algebraVertex h₁ h₂)) (NMarked.pt 0) : SSet.{u})}
    (hQ : IsTensorPairing (isCommutativeModule G) (algebraVertex h₁ h₂) Q) {n : ℕ} {c : Fin n → G}
    {x m : G} {b : (Bar h₁ h₂) _⦋0⦌} (hb : IsSequence h₁ h₂ m c x b) :
    IsElement h₁ h₂ ![] (x * (∏ i, c i) * m) (Q.app _ b).1 := fun X => by
  obtain ⟨P, -, ⟨F, hF, ε, hε, hε₀, hε₁, hεs, -⟩, H, hH, hH₀, hH₁, hHc⟩ := hQ
  -- the left module acts on the element
  let B : MarkedFin.{u} (Fin 2) := MarkedFin.of (n + (MarkedFin.cut.obj X).card)
  obtain ⟨w, hw, hPb⟩ := exists_pushed (hε ((nerveEquiv.symm X : (NDelta.{u} 1) _⦋0⦌), b))
    (hεs ▸ ihomEdge_set h₁ h₂ hb.1 X _)
  rw [hε₀] at hw
  rw [hε₁] at hPb
  obtain rfl := val_injective (hw.symm.trans (app_of_isLimitFamily h₁ h₂ hF hb X))
  have hB : (actionFunctor G).map (MarkedFin.mergePromoted.app B)
      (Fin.snoc (stepsFamily a _ (Fin.snoc c x)) m : Fin (B.card + 1 + 1) → G) =
        stepsFamily a _ (Fin.snoc c (x * m)) := by
    refine (map_mergePromoted B _).trans (funext fun i => ?_)
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.lastCases_last, Fin.snoc_last, Fin.snoc_castSucc, stepsFamily_last, Fin.snoc_last]
      exact ((stepsFamily_last _).trans (Fin.snoc_last (α := fun _ => G) (x * m) c)).symm
    | cast i =>
      refine (Fin.lastCases_castSucc i).trans ((Fin.snoc_castSucc (α := fun _ => G) m _ _).trans ?_)
      refine (stepsFamily_castSucc _ _).trans (Eq.trans ?_ (stepsFamily_castSucc _ _).symm)
      exact congrArg (fun f : Fin n → G => (Fin.addCases f (fun _ => a) i : G))
        (funext fun j => (Fin.snoc_castSucc (α := fun _ => G) x c j).trans
          (Fin.snoc_castSucc (α := fun _ => G) (x * m) c j).symm)
  replace hPb := hPb.trans (congrArg (fun v => nerveEquiv.symm (OrderedElements.mk _ v)) hB)
  -- and then the other elements
  obtain ⟨I, hI⟩ : ∃ I, (pairingBar.interval _ _).app _ b = nerveEquiv.symm I :=
    ⟨nerveEquiv _, (Equiv.symm_apply_apply _ _).symm⟩
  obtain rfl : (MarkedFin.cut.obj I).card = n := by
    have h := hb.1
    rw [pairingBar.set, NatTrans.comp_app_apply, hI] at h
    exact congrArg (fun σ : ComposableArrows (MarkedFin.{u} (Fin 2)) 0 => (σ.obj 0).card) h
  obtain ⟨v, hv, hvQ⟩ := exists_pushed_value h₁ h₂ (hHc b) (f := fun _ => MarkedPos.marked ()) (by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hH, lift_whiskerRight_assoc, const_comp, hI]
    exact component_nerveHomotopy _ I) X
  rw [δ_one_component, hH₀] at hv
  rw [δ_zero_component, hH₁] at hvQ
  obtain rfl : v = stepsFamily a _ (Fin.snoc c (x * m)) :=
    eq_of_heq (OrderedElements.mk.inj (nerveEquiv.symm.injective (hv.symm.trans hPb))).2
  refine hvQ.trans (congrArg (fun w => nerveEquiv.symm (OrderedElements.mk _ w)) ?_)
  refine (funext (map_addSteps_marked _ (Fin.snoc c (x * m)))).trans (congrArg (stepsFamily a _) ?_)
  refine funext fun j => ?_
  obtain rfl := Subsingleton.elim j (Fin.last 0)
  refine (Fin.prod_univ_castSucc _).trans ((congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ =>
    Fin.snoc_castSucc (α := fun _ => G) (x * m) c i)
      (Fin.snoc_last (α := fun _ => G) (x * m) c)).trans ?_)
  exact ((mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm).trans
    (Fin.snoc_last (α := fun _ => G) (x * (∏ i, c i) * m) ![]).symm

/-- Vertices with equal images give maps with equal composites. -/
theorem yonedaEquiv_symm_comp_eq {X Y Z : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {x : X _⦋0⦌}
    {y : Y _⦋0⦌} (w : f.app _ x = g.app _ y) :
    SSet.yonedaEquiv.symm x ≫ f = SSet.yonedaEquiv.symm y ≫ g :=
  SSet.yonedaEquiv.injective (by
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, w])

/-- A left module in `q` and an object of the module over the same interval, with the same objects
of `q`, are an object of the bar construction. -/
theorem exists_bar_vertex {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit}
    {r : M ⟶ V} {A : (algebraObjects (associativeMonoidal q)) _⦋0⦌}
    (h : r ≫ q = s ≫ NMarked.collapse) (N : (algebraModules q A) _⦋0⦌) (m : M _⦋0⦌)
    (I : (NDelta.{u} 1) _⦋0⦌)
    (hN : (leftModuleFamily.toBase q (selfModule.toBase q) (selfModule.toAlgebra q) A).app _ N =
      NMarked.cut.app _ I)
    (hm : s.app _ m = NMarked.cutFirst.app _ I)
    (hr : (leftModuleFamily.toAlgebra q (selfModule.toBase q) (selfModule.toAlgebra q) A).app _ N =
      r.app _ m) :
    ∃ b, (pairingBar.interval A h).app _ b = I ∧ (pairingBar.object A h).app _ b = m ∧
      (pairingBar.module A h).app _ b = N := by
  let z := pullback.lift
    (pullback.lift (SSet.yonedaEquiv.symm m) (SSet.yonedaEquiv.symm I)
      (yonedaEquiv_symm_comp_eq hm))
    (pullback.lift (SSet.yonedaEquiv.symm N) (SSet.yonedaEquiv.symm I)
      (yonedaEquiv_symm_comp_eq hN))
    (f := rightRestrictionToMonoidal q s r h) (g := commutativeModuleRestrictionToMonoidal q _ _
      (leftModuleFamily.toAlgebra_comp q (selfModule.toBase q) (selfModule.toAlgebra q) A)) (by
      refine pullback.hom_ext ?_ ?_
      · simp only [rightRestrictionToMonoidal, commutativeModuleRestrictionToMonoidal,
          Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
        exact (yonedaEquiv_symm_comp_eq hr).symm
      · simp only [rightRestrictionToMonoidal, commutativeModuleRestrictionToMonoidal,
          Category.assoc, pullback.lift_snd])
  refine ⟨SSet.yonedaEquiv z, ?_, ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp]
    refine (congrArg SSet.yonedaEquiv ?_).trans (Equiv.apply_symm_apply _ I)
    have hR : rightRestrictionToMonoidal q s r h ≫ associativeMonoidal q = pullback.snd _ _ :=
      pullback.lift_snd _ _ _
    simp only [z, pairingBar.interval, barToBase, hR, pullback.lift_fst_assoc, pullback.lift_snd]
  · rw [← SSet.yonedaEquiv_comp]
    refine (congrArg SSet.yonedaEquiv ?_).trans (Equiv.apply_symm_apply _ m)
    simp only [z, pairingBar.object, pullback.lift_fst_assoc, pullback.lift_fst]
  · rw [← SSet.yonedaEquiv_comp]
    refine (congrArg SSet.yonedaEquiv ?_).trans (Equiv.apply_symm_apply _ N)
    simp only [z, pairingBar.module, pullback.lift_snd_assoc, pullback.lift_fst]

/-- Forgetting the marked entry of a family forgets the element there. -/
theorem toOrdered_eq (n : ℕ) (w w' : Fin (n + 1) → G)
    (h : ∀ j : Fin n, w j.castSucc = w' j.castSucc) :
    (OrderedElementsModule.toOrdered (forgetMap G)).obj ⟨MarkedFin.of n, w⟩ =
      (OrderedElementsModule.toOrdered (forgetMap G)).obj ⟨MarkedFin.of n, w'⟩ := by
  refine congrArg (fun v : Fin n → G =>
    (⟨FinPtd.of n, v⟩ : OrderedElements (monoidFunctor G))) (funext fun j => ?_)
  exact (map_forgetMarked G n w j).trans ((h j).trans (map_forgetMarked G n w' j).symm)

/-- Every element `m`, elements `c`, one for each step of an interval, and left module `x` over `a`,
that is `a * x ≤ x`, form a sequence. -/
theorem exists_isSequence (I : (DeltaN.{u} 1)ᵒᵖ) (m : G) (c : Fin (MarkedFin.cut.obj I).card → G)
    (x : G) (hx : a * x ≤ x) : ∃ b, IsSequence h₁ h₂ m c x b := by
  let n := (MarkedFin.cut.obj I).card
  obtain ⟨f, hs, hr, hco, hval⟩ := exists_toSelfModule (G := G)
  obtain ⟨h, hb, ha, he, -⟩ := leftModuleFamily.exists_map (A := algebraVertex h₁ h₂)
    (FurtherNotions.isCommutativeModule_selfModule (isCommutativeModule G).isSymmetricMonoidal)
    f hs hr hco
  have last (z : G) : (Fin.snoc c z : Fin (n + 1) → G) (Fin.last n) = z := Fin.snoc_last _ _
  have cast (z : G) (j : Fin n) : (Fin.snoc c z : Fin (n + 1) → G) j.castSucc = c j :=
    Fin.snoc_castSucc _ _ _
  obtain ⟨L, hLb, hLa, hLf⟩ := exists_leftModules_vertex h₁ h₂ n (Fin.snoc c x)
    ((congrArg (a * ·) (last x)).trans_le (hx.trans_eq (last x).symm))
  let o : (nerve (OrderedElements (actionFunctor G))) _⦋0⦌ :=
    nerveEquiv.symm ⟨MarkedFin.of n, Fin.snoc c m⟩
  obtain ⟨b, hI, hobj, hmod⟩ := exists_bar_vertex (isCommutativeModule G).comp_eq (h.app _ L) o
    (nerveEquiv.symm I)
    ((app_app_of_comp_eq hb L).trans (hLb.trans (ComposableArrows.ext₀ rfl)))
    (ComposableArrows.ext₀ rfl) (by
      refine (app_app_of_comp_eq ha L).trans (hLa.trans ?_)
      exact (congrArg nerveEquiv.symm (toOrdered_eq n _ _ fun j =>
        (cast x j).trans (cast m j).symm)).trans (ComposableArrows.ext₀ rfl))
  refine ⟨b, ?_, hobj, fun X => ?_⟩
  · rw [pairingBar.set, NatTrans.comp_app_apply, hI]
    exact ComposableArrows.ext₀ rfl
  have e : (NDelta.{u} 1 ◁ h) ≫ algebraModules.markedEdge (proj G) (algebraVertex h₁ h₂) ≫
      arrowEnd _ 0 = (leftModuleFamily.evaluation _ _ _ _ ≫ fst _ _) ≫ nerveMap withMarked := by
    rw [← hval]
    simp only [algebraModules.markedEdge, algebraModules.evaluation, Category.assoc]
    rw [reassoc_of% he]
  rw [hmod]
  refine (congrArg (fun φ => φ.app (op ⦋0⦌)
    ((nerveEquiv.symm X : (NDelta.{u} 1) _⦋0⦌), L)) e).trans
      ((congrArg ((nerveMap withMarked).app _) (hLf X)).trans ?_)
  exact ComposableArrows.ext₀ rfl

/-- The pairs of a left module over `a` and an element of `G`, in `G` as a module over itself. -/
noncomputable abbrev Pairs : SSet.{u} :=
  modulePairs
    (leftModuleFamily.toBase (proj G) (selfModule.toBase (proj G)) (selfModule.toAlgebra (proj G))
      (algebraVertex h₁ h₂))
    (leftModuleFamily.toAlgebra (proj G) (selfModule.toBase (proj G))
      (selfModule.toAlgebra (proj G)) (algebraVertex h₁ h₂))
    (OrderedMonoidModule.toBase G) (toAlgebra G)

/-- The pair `p` is that of the left module `x` over `a` and the element `m`: the family of the left
module is `(a, …, a, x)` at every interval. -/
def IsPair (x m : G) (p : (Pairs h₁ h₂) _⦋0⦌) : Prop :=
  (bilinearDomain.toBase _ _ _ _).app _ p = NMarked.pt 0 ∧
    (bilinearDomain.sndVar _ _ _ _).app _ p = nerveEquiv.symm ⟨MarkedFin.of 0, fun _ => m⟩ ∧
    ∀ X : (DeltaN.{u} 1)ᵒᵖ,
      (algebraModules.markedEdge (proj G) (algebraVertex h₁ h₂) ≫ arrowEnd _ 0).app (op ⦋0⦌)
          ((nerveEquiv.symm X : (NDelta.{u} 1) _⦋0⦌), (bilinearDomain.fstVar _ _ _ _).app _ p) =
        nerveEquiv.symm ⟨FinPtd.of (0 + (MarkedFin.cut.obj X).card + 1),
          stepsFamily a _ fun _ => x⟩

omit [CommMonoid G] [PartialOrder G] [MulLeftMono G] in
/-- A family of one element is constant. -/
theorem snoc_empty (z : G) : (Fin.snoc ![] z : Fin 1 → G) = fun _ => z :=
  funext fun (i : Fin 1) => by
    obtain rfl := Subsingleton.elim i (Fin.last 0)
    exact Fin.snoc_last _ _

/-- Every left module `x` over `a` and every element `m` form a pair. -/
theorem exists_isPair (x m : G) (hx : a * x ≤ x) : ∃ p, IsPair h₁ h₂ x m p := by
  obtain ⟨P⟩ := (isCommutativeModule G).nonempty_tensorPairing (algebraVertex h₁ h₂)
  obtain ⟨Q, ⟨j, -, ⟨hjm, hjN, hjt⟩, -⟩, -⟩ := P.isTensorPairing
  obtain ⟨b, hset, hm, hN⟩ := exists_isSequence h₁ h₂ (op (DeltaN.of fun _ => ⦋0⦌)) m ![] x hx
  refine ⟨j.app _ b, (app_app_of_comp_eq hjt b).trans hset,
    (app_app_of_comp_eq hjm b).trans (hm.trans ?_), fun X => ?_⟩
  · exact congrArg (fun w => nerveEquiv.symm (OrderedElements.mk (MarkedFin.of 0) w)) (snoc_empty m)
  · rw [← snoc_empty x]
    refine Eq.trans ?_ (hN X)
    exact congrArg (fun N => (algebraModules.markedEdge (proj G) (algebraVertex h₁ h₂) ≫
      arrowEnd _ 0).app (op ⦋0⦌) ((nerveEquiv.symm X : (NDelta.{u} 1) _⦋0⦌), N))
      (app_app_of_comp_eq hjN b)

/-- The value of the linear functor: it takes a left module `x` and an element `m` to `x * m`. -/
theorem isElement_map (P : TensorPairing (proj G) (OrderedMonoidModule.toBase G) (toAlgebra G)
      (algebraVertex h₁ h₂)) {x m : G} {p : (Pairs h₁ h₂) _⦋0⦌} (hp : IsPair h₁ h₂ x m p) :
    IsElement h₁ h₂ ![] (x * m) (P.map.app _ p) := fun X => by
  obtain ⟨hset, hm, hx⟩ := hp
  obtain ⟨Q, ⟨j, H, ⟨hjm, hjN, hjt⟩, hH, hH₀, hH₁, hHc⟩, hQ⟩ := P.isTensorPairing
  let I : (DeltaN.{u} 1)ᵒᵖ := op (DeltaN.of fun _ => ⦋0⦌)
  obtain ⟨b, hI, hbm, hbN⟩ := exists_bar_vertex (isCommutativeModule G).comp_eq
    ((bilinearDomain.fstVar _ _ _ _).app _ p) ((bilinearDomain.sndVar _ _ _ _).app _ p)
    (nerveEquiv.symm I) (by
      rw [app_app_of_comp_eq (bilinearDomain.fstVar_comp _ _ _ _), NatTrans.comp_app_apply, hset]
      exact ComposableArrows.ext₀ rfl) (by
      rw [app_app_of_comp_eq (bilinearDomain.sndVar_comp _ _ _ _), NatTrans.comp_app_apply, hset]
      exact ComposableArrows.ext₀ rfl)
    (app_app_of_comp_eq (bilinearDomain.sndVar_comp_algebra _ _ _ _) p).symm
  have hb : IsSequence h₁ h₂ m ![] x b := by
    refine ⟨?_, hbm.trans (snoc_empty m ▸ hm), fun X => ?_⟩
    · rw [pairingBar.set, NatTrans.comp_app_apply, hI]
      exact ComposableArrows.ext₀ rfl
    · rw [hbN, snoc_empty]
      exact hx X
  have hjb : j.app _ b = p := by
    have h : SSet.yonedaEquiv.symm b ≫ j = SSet.yonedaEquiv.symm p := by
      refine bilinearDomain.hom_ext ?_ ?_ ?_
      · rw [Category.assoc, hjN]
        exact yonedaEquiv_symm_comp_eq hbN
      · rw [Category.assoc, hjm]
        exact yonedaEquiv_symm_comp_eq hbm
      · rw [Category.assoc, hjt]
        exact yonedaEquiv_symm_comp_eq (hb.1.trans hset.symm)
    have := congrArg SSet.yonedaEquiv h
    rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
  obtain ⟨v, hv, hvQ⟩ := exists_pushed_value h₁ h₂ (hHc b) (n := 0)
    (f := fun _ => MarkedPos.marked ()) (by
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hH, lift_whiskerRight_assoc, const_comp]
      refine (congrArg (fun i => SSet.yonedaEquiv (lift (SSet.const i) (𝟙 Δ[1]) ≫
        NMarked.absorbSteps)) hI).trans (component_nerveHomotopy _ I)) X
  rw [δ_one_component, hH₀, NatTrans.comp_app_apply, hjb] at hv
  rw [δ_zero_component, hH₁] at hvQ
  have h : (MarkedPos.sumMap () (fun _ => MarkedPos.marked ()) MarkedPos.elem :
      Fin (0 + (MarkedFin.cut.obj X).card) → MarkedPos Unit (0 + _)) = MarkedPos.elem :=
    funext (Fin.addCases (fun i => i.elim0) fun i => Fin.addCases_right i)
  have hxm : x * (∏ i, (![] : Fin 0 → G) i) * m = x * m := by simp
  refine hv.trans (Eq.trans ?_ (hvQ.symm.trans (hxm ▸ isElement_isTensorPairing h₁ h₂ hQ hb X)))
  rw [h]
  exact congrArg (fun w => nerveEquiv.symm (OrderedElements.mk _ w))
    (congrArg (fun φ => φ v) ((actionFunctor G).map_id _)).symm

end Value

section Numbers

open OrderedMonoidModule
open scoped Pointwise

/-- The odd numbers: an algebra in the ordered monoid of the sets of natural numbers. -/
noncomputable abbrev oddNumbers : (algebraObjects (associativeMonoidal (proj (Set ℕ)))) _⦋0⦌ :=
  algebraVertex (a := {n | Odd n}) (Set.one_subset.2 odd_one)
    (Set.mul_subset_iff.2 fun _ hm _ hn => hm.mul hn)

/-- The odd multiples of `k`. -/
abbrev oddMultiples (k : ℕ) : Set ℕ :=
  {n | Odd n ∧ k ∣ n}

/-- The odd multiples of `k` are a left module over the odd numbers. -/
theorem odd_mul_oddMultiples_le (k : ℕ) : {n | Odd n} * oddMultiples k ≤ oddMultiples k := by
  rintro _ ⟨m, hm, n, hn, rfl⟩
  exact ⟨hm.mul hn.1, hn.2.mul_left m⟩

/-- The odd multiples of `k`, multiplied by an odd number. -/
theorem oddMultiples_mul (k : ℕ) {l : ℕ} (hl : Odd l) :
    oddMultiples k * {l} = oddMultiples (k * l) := by
  refine Set.mul_singleton.trans (Set.ext fun n => ⟨?_, ?_⟩)
  · rintro ⟨n, ⟨hn, hk⟩, rfl⟩
    exact ⟨hn.mul hl, mul_dvd_mul_right hk l⟩
  · rintro ⟨hn, m, rfl⟩
    exact ⟨k * m, ⟨Nat.Odd.of_mul_left (by rwa [mul_right_comm] at hn), dvd_mul_right k m⟩,
      mul_right_comm k m l⟩

/-- Example: among the sets of natural numbers, the odd multiples of `3` are a left module over the
odd numbers.  With the sets `{5}` and `{7}` they are a sequence over the interval `[1]`.  There is a
pairing, and every one takes it to the odd multiples of `105`. -/
theorem exists_isSequence_numbers :
    ∃ b, IsSequence (a := {n | Odd n}) _ _ {5} ![{7}] (oddMultiples 3) b ∧
      (∃ Q, IsTensorPairing (isCommutativeModule (Set ℕ)) oddNumbers Q) ∧
        ∀ Q, IsTensorPairing (isCommutativeModule (Set ℕ)) oddNumbers Q →
          IsElement (a := {n | Odd n}) _ _ ![] (oddMultiples 105) (Q.app _ b).1 := by
  obtain ⟨b, hb⟩ := exists_isSequence (a := {n | Odd n}) (Set.one_subset.2 odd_one)
    (Set.mul_subset_iff.2 fun _ hm _ hn => hm.mul hn) (op (DeltaN.of fun _ => ⦋1⦌)) {5} ![{7}]
    (oddMultiples 3) (odd_mul_oddMultiples_le 3)
  obtain ⟨P⟩ := (isCommutativeModule (Set ℕ)).nonempty_tensorPairing oddNumbers
  obtain ⟨Q, -, hQ⟩ := P.isTensorPairing
  have h : oddMultiples 3 * (∏ i, (![{7}] : Fin 1 → Set ℕ) i) * {5} = oddMultiples 105 := by
    rw [Fin.prod_univ_one]
    exact (congrArg (· * {5}) (oddMultiples_mul 3 (by decide))).trans
      (oddMultiples_mul 21 (by decide))
  exact ⟨b, hb, ⟨Q, hQ⟩, fun Q hQ => h ▸ isElement_isTensorPairing _ _ hQ hb⟩

/-- Twice a pairing, which also inverts the edges along which the sets act, is no pairing: an odd
number is not twice another one. -/
theorem exists_not_isTensorPairing :
    ∃ Q : Bar (a := ({n | Odd n} : Set ℕ)) _ _ ⟶ (fibre (leftModuleFamily.toBase (proj (Set ℕ))
        (OrderedMonoidModule.toBase (Set ℕ)) (toAlgebra (Set ℕ)) oddNumbers) (NMarked.pt 0) :
          SSet.{0}),
      (∀ e, IsCoCartesianEdge (pairingBar.interval _ _) e →
        IsInvertibleEdge (Edge.mk' (Q.app _ e))) ∧
        ¬ IsTensorPairing (isCommutativeModule _) oddNumbers Q := by
  obtain ⟨b, -, ⟨Q, hQ⟩, hb⟩ := exists_isSequence_numbers
  obtain ⟨h, hbase, -, hv, -, -⟩ := exists_shift oddNumbers {2}
  refine ⟨Q ≫ fibreMap h hbase (NMarked.pt 0), fun e he => ?_, fun hQh => ?_⟩
  · exact isInvertibleEdge_of_edge_eq (f := (Edge.mk' (Q.app _ e)).map (fibreMap h hbase _)) rfl
      ((isInvertibleEdge_app hQ e he).map _)
  · let X : (DeltaN.{0} 1)ᵒᵖ := op (DeltaN.of fun _ => ⦋0⦌)
    have e := congrArg (fun φ => φ.app (op ⦋0⦌)
      ((nerveEquiv.symm X : (NDelta.{0} 1) _⦋0⦌), (Q.app _ b).1)) hv
    have h' := last_eq_of_shift ((hb _ hQh X).symm.trans (e.trans
      (congrArg ((nerveMap (shiftFunctor {2})).app (op ⦋0⦌)) (hb Q hQ X))))
    simp only [stepsFamily, Fin.lastCases_last] at h'
    obtain ⟨k, -, _, rfl, hk⟩ := h'.le ⟨(by decide : Odd 105), dvd_rfl⟩
    change k * 2 = 105 at hk
    omega

/-- The functor `F` of pairs lies over the ordered monoid and over merging the two marked points,
and it is linear in each variable. -/
def IsLinear {G : Type u} [CommMonoid G] [PartialOrder G] [MulLeftMono G] {a : G} {h₁ : 1 ≤ a}
    {h₂ : a * a ≤ a} (F : Pairs h₁ h₂ ⟶ modulesOver h₁ h₂) : Prop :=
  F ≫ leftModuleFamily.toAlgebra _ _ _ _ = bilinearDomain.toAlgebra _ _ _ _ ∧
    F ≫ leftModuleFamily.toBase _ _ _ _ =
      bilinearDomain.toBase _ _ _ _ ≫ NMarked.relabel NMarked.keepBoth ∧
    ∀ e, IsCoCartesianEdge (bilinearDomain.toBase _ _ _ _) e →
      IsCoCartesianEdge (leftModuleFamily.toBase _ _ _ _) (F.app _ e)

/-- Example: the odd multiples of `3` and the set `{5}` form a pair, and every linear functor that
the pairing gives takes it to the odd multiples of `15`. -/
theorem exists_isPair_numbers :
    ∃ (_ : TensorPairing (proj (Set ℕ)) (OrderedMonoidModule.toBase (Set ℕ)) (toAlgebra (Set ℕ))
        oddNumbers) (p : _),
      IsPair (a := {n | Odd n}) _ _ (oddMultiples 3) {5} p ∧
        ∀ P : TensorPairing (proj (Set ℕ)) (OrderedMonoidModule.toBase (Set ℕ))
          (toAlgebra (Set ℕ)) oddNumbers,
          IsElement (a := {n | Odd n}) _ _ ![] (oddMultiples 15) (P.map.app _ p) := by
  obtain ⟨P⟩ := (isCommutativeModule (Set ℕ)).nonempty_tensorPairing oddNumbers
  obtain ⟨p, hp⟩ := exists_isPair (a := {n | Odd n}) (Set.one_subset.2 odd_one)
    (Set.mul_subset_iff.2 fun _ hm _ hn => hm.mul hn) (oddMultiples 3) {5}
    (odd_mul_oddMultiples_le 3)
  exact ⟨P, p, hp, fun P' => oddMultiples_mul 3 (by decide : Odd 5) ▸ isElement_map _ _ P' hp⟩

/-- Twice such a functor, which is also linear in each variable, is none. -/
theorem exists_forall_map_ne :
    ∃ F : Pairs (a := ({n | Odd n} : Set ℕ)) _ _ ⟶ modulesOver (a := ({n | Odd n} : Set ℕ)) _ _,
      IsLinear F ∧ ∀ P : TensorPairing (proj (Set ℕ)) (OrderedMonoidModule.toBase (Set ℕ))
        (toAlgebra (Set ℕ)) oddNumbers, P.map ≠ F := by
  obtain ⟨P, p, -, hp⟩ := exists_isPair_numbers
  obtain ⟨h, hb, ha, hv, -, hc⟩ := exists_shift oddNumbers {2}
  refine ⟨P.map ≫ h, ⟨?_, ?_, fun e he => hc _ (P.isCoCartesianEdge_map e he)⟩, fun P' hP' => ?_⟩
  · rw [Category.assoc, ha, P.map_toAlgebra]
  · rw [Category.assoc, hb, P.map_toBase]
  · let X : (DeltaN.{0} 1)ᵒᵖ := op (DeltaN.of fun _ => ⦋0⦌)
    have e := congrArg (fun φ => φ.app (op ⦋0⦌)
      ((nerveEquiv.symm X : (NDelta.{0} 1) _⦋0⦌), P.map.app _ p)) hv
    have h' := last_eq_of_shift ((hP' ▸ hp P' X).symm.trans (e.trans
      (congrArg ((nerveMap (shiftFunctor {2})).app (op ⦋0⦌)) (hp P X))))
    simp only [stepsFamily, Fin.lastCases_last] at h'
    obtain ⟨k, -, _, rfl, hk⟩ := h'.le ⟨(by decide : Odd 15), dvd_rfl⟩
    change k * 2 = 15 at hk
    omega

end Numbers

/-- There is no pairing for maps that do not form a module: here they lie over different sets. -/
theorem isEmpty_tensorPairing_of_not_over
    (A : (algebraObjects (associativeMonoidal (𝟙 NFin.{u}))) _⦋0⦌) :
    IsEmpty (TensorPairing (𝟙 NFin.{u})
      (SSet.const (NMarked.pt 0) : (Δ[0] : SSet.{u}) ⟶ NMarked.{u} Unit)
      (SSet.const (NFin.pt 1)) A) := by
  refine ⟨fun P => ?_⟩
  have h := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ NFin.{u} =>
    FinPtd.card ((f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).obj 0))
    P.isCommutativeModule.comp_eq
  exact absurd h (show ¬ (1 : ℕ) = 0 by decide)

end InfinityCat.TensorPairingSanity
