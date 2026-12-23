/-
Examples of the perverse sheaf of a pair of Lagrangians.
-/
import Canon.FurtherTheory.LagrangianFloer.PerverseSheaf
import Canon.Lemmas.FurtherTheory.LagrangianFloer.CleanStalk
import Canon.Lemmas.FurtherTheory.LagrangianFloer.PuncturedLine
import Canon.Lemmas.FurtherNotions.PerverseDescent.SelfPair
import Canon.Lemmas.FurtherNotions.SimplyConnectedCycles
import Canon.Models.FurtherNotions.CleanPerverseSheaf
import Canon.Models.FurtherNotions.PowerPerverseSheaf

/-!
# Examples of the perverse sheaf of a pair of Lagrangians

* For the graph of the differential of `x₁² + ⋯ + xₐ²`, which meets the zero section cleanly in a
  space of dimension `m`, it is the constant sheaf in degree `-m` and nothing else
  (`isPerverseSheafOfPair_quadric_iff`); for `m = 0` the Lagrangians meet transversely in one point.
* For one Lagrangian of dimension `n`, taken twice with the same spin structure, it is the constant
  sheaf in degree `-n` (`isPerverseSheafOfPair_self_iff`).
* For the zero section over the punctured line with two spin structures, the constant sheaf appears
  exactly if the spin structures are isomorphic (`isPerverseSheafOfPair_linePair_iff`).
* Every pair has charts around all points of the intersection (`exists_chart`) and exactly one
  perverse sheaf in the derived category (`exists_forall_isPerverseSheafOfPair_iff`); its
  isomorphisms are natural for all comparisons of charts (`exists_isCompatible_familyMap`).
* A complex which is isomorphic to the vanishing cycles of a chart around each point need not be the
  perverse sheaf (`nonempty_chart_iso_and_not_isPerverseSheafOfPair`).
* Near a point where the Lagrangians meet cleanly in dimension `l` it is the constant sheaf in
  degree `-l` (`exists_iso_of_isCleanAt`), so that its stalk has rank one
  (`homology_stalk_of_isCleanAt`); for the function `q ^ n` the rank is the Milnor number `n - 1`
  (`homology_stalk_pow`).
* It is an object of the derived category (`isPerverseSheafOfPair_iff_of_iso`), which is unique if
  one chart contains the intersection (`nonempty_iso_of_isPerverseSheafOfPair`).
* For Lagrangians in a normed space with volume forms, the other definition of the library gives the
  same (`isPerverseSheafOfPair_iff_embedded`).
-/

noncomputable section

namespace FurtherTheory.LagrangianFloer.PerverseSheafTest

open Set Manifold TopologicalSpace CategoryTheory Cotangent
open FarTopology.SkeinFloer (IsCleanAt PairData rankOneSheaf)
open FurtherNotions.PerverseDescent (FamilyMap)
open scoped Manifold ContDiff

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard graphChartedSpace graph_isManifold

instance {n : ℕ} : SimplyConnectedSpace (⊤ : Opens (Coord n)) :=
  (Homeomorph.Set.univ (Coord n)).toHomotopyEquiv.simplyConnectedSpace

/-- **The perverse sheaf of a clean intersection**: for the function `x₁² + ⋯ + xₐ²` on `ℂ^{m+a}`
it is the constant sheaf on the critical points, a space of dimension `m`, in degree `-m`. -/
theorem isPerverseSheafOfPair_quadric_iff {m a : ℕ} (k : Type) [Field k]
    (S₀ : CanonicalRoot (m + a) (graph (zeroOn (⊤ : Opens (Coord (m + a))))))
    (S₁ : CanonicalRoot (m + a) (graph (quadricOn m a ⊤)))
    (hj : IsIntersection (X := (quadricPair m a S₀ S₁).intersection) (quadricPair m a S₀ S₁)
      Subtype.val)
    (K : CochainComplex.Plus ((quadricPair m a S₀ S₁).intersection.Sheaf (ModuleCat.{0} k))) :
    IsPerverseSheafOfPair k hj K ↔ Nonempty (DerivedCategory.Q.obj K.obj ≅
      (DerivedCategory.singleFunctor _ (-(m : ℤ))).obj (rankOneSheaf k _)) := by
  have h0 : ∀ q ∈ (⊤ : Opens (Coord (m + a))), (1 : ℂ) ≠ 0 := fun _ _ => one_ne_zero
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (((-2 : ℂ) ^ a)⁻¹) two_pos
  exact (exists_isEmbeddedPair (quadricOn m a ⊤) continuousOn_const h0 S₀ S₁).elim fun s₀ h =>
    h.elim fun s₁ H => isPerverseSheafOfPair_iff_of_root k (fun q _ => differential_quadric q)
      continuousOn_const h0 continuousOn_const (fun _ _ => (congrArg (· * _) hc).trans
        (inv_mul_cancel₀ (pow_ne_zero a (by simp)))) H hj (quadricChart S₀ S₁)
        (fun _ => mem_source_quadricChart) K

/-- **The twist by the spin structures**: the zero section over the punctured line, taken twice with
the square roots of the volume forms `dq` and `qˡ dq`, has the constant sheaf as its perverse sheaf
exactly if `l` is even. -/
theorem isPerverseSheafOfPair_linePair_iff (k : Type) [Field k] (h2 : (2 : k) ≠ 0) (l : ℕ)
    (hj : IsIntersection (X := (linePair l).intersection) (linePair l) Subtype.val)
    (K : CochainComplex.Plus ((linePair l).intersection.Sheaf (ModuleCat.{0} k)))
    (hK : Nonempty (DerivedCategory.Q.obj K.obj ≅
      (DerivedCategory.singleFunctor _ (-1)).obj (rankOneSheaf k _))) :
    IsPerverseSheafOfPair k hj K ↔ Even l := by
  have H := isEmbeddedPair_rootOn (zeroOn puncturedLine) (continuousOn_pow l) (pow_ne_zero_of_mem l)
  refine ⟨fun h => ?_, ?_⟩
  · refine hK.elim fun e => (exists_bijective_germ_of_iso_single e).elim fun s hs => ?_
    refine Nat.not_odd_iff_even.1 fun hl => not_isPerverseSheafOfPair_line k h2 hl K s hs ?_
    exact (isPerverseSheafOfPair_embedded_iff H hj (fun _ => rfl) k K).2 h
  · rintro ⟨b, hb⟩
    have : Nonempty (show Opens (Coord (1 + 0)) from puncturedLine) :=
      inferInstanceAs (Nonempty puncturedLine)
    refine (isPerverseSheafOfPair_iff_of_root (m := 1) (a := 0) k
      (fun q _ => differential_zeroOn q) (continuousOn_pow l) (pow_ne_zero_of_mem l)
      (r := fun x => x.1 0 ^ b) (by fun_prop) (fun x _ => ?_) H hj
      (chart (zeroOn puncturedLine) _ _) (fun x => (LZeroChart.mem_source_iff _).2
        ⟨x.2.1.1, .of_forall fun _ _ => rfl⟩) K).2 hK
    rw [pow_zero, mul_one, ← pow_mul, mul_two, hb]

/-- **Isomorphisms near each point do not suffice**: for odd `l` the constant sheaf is isomorphic to
the vanishing cycles of a chart around each point, but it is not the perverse sheaf. -/
theorem nonempty_chart_iso_and_not_isPerverseSheafOfPair (k : Type) [Field k] (h2 : (2 : k) ≠ 0)
    {l : ℕ} (hl : Odd l)
    (hj : IsIntersection (X := (linePair l).intersection) (linePair l) Subtype.val)
    (K : CochainComplex.Plus ((linePair l).intersection.Sheaf (ModuleCat.{0} k)))
    (hK : Nonempty (DerivedCategory.Q.obj K.obj ≅
      (DerivedCategory.singleFunctor _ (-1)).obj (rankOneSheaf k _))) :
    (∀ x : (linePair l).intersection, ∃ c : LZeroChart (linePair l), x.1 ∈ c.toChart.source ∧
      Nonempty (InverseImageIso k (c.toFamily.toIntersection hj) K.obj
        (c.toFamily.vanishingCycles k))) ∧ ¬ IsPerverseSheafOfPair k hj K := by
  refine ⟨fun x => ?_, fun h =>
    Nat.not_even_iff_odd.2 hl ((isPerverseSheafOfPair_linePair_iff k h2 l hj K hK).1 h)⟩
  obtain ⟨e⟩ := hK
  obtain ⟨c, hx, hc, h, h'⟩ := FurtherNotions.SimplyConnectedCycles.exists_chart (linePair l).fst.spin
    (linePair l).snd.spin x.2.1
  exact ⟨c, hx, FurtherNotions.SimplyConnectedCycles.nonempty_inverseImage_iso
    c.toFamily.isDoubleCovering (fun z => congrFun hc z.1.2) _ _ (by simp) e⟩

section General

variable {k : Type} [CommRing k] {n : ℕ} {L : LagrangianPair n} {X : TopCat.{0}} {j : X → L.ambient}
  (hj : IsIntersection L j)

include hj in
/-- **The charts cover the intersection** of every pair. -/
theorem exists_chart (x : X) : ∃ c : LZeroChart L, j x ∈ c.toChart.source := by
  obtain ⟨h₀, h₁⟩ : j x ∈ L.fst.carrier ∩ L.snd.carrier := hj.range_eq ▸ mem_range_self x
  exact exists_LZeroChart L h₀ h₁

/-- **The vanishing cycles can be glued, in one way**: every pair has a perverse sheaf, and all
complexes with the property are isomorphic to it in the derived category. -/
theorem exists_forall_isPerverseSheafOfPair_iff [SecondCountableTopology X] :
    ∃ P : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} k)), ∀ K, IsPerverseSheafOfPair k hj K ↔
      Nonempty (DerivedCategory.Q.obj K.obj ≅ DerivedCategory.Q.obj P.obj) :=
  FurtherNotions.PerverseDescent.exists_forall_isPerverseSheafOfPair_iff k hj

/-- **Comparisons of charts**: the isomorphisms of the perverse sheaf with the vanishing cycles can
be chosen natural for all holomorphic maps of families that respect the functions and the points of
the intersection.  On the double covers these maps act by the signs of their determinants. -/
theorem exists_isCompatible_familyMap [SecondCountableTopology X]
    {K : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} k))} (h : IsPerverseSheafOfPair k hj K) :
    ∃ θ : ∀ {d : ℕ} (F : LZeroChartFamily L d),
        InverseImageIso k (F.toIntersection hj) K.obj (F.vanishingCycles k),
      ∀ {d' d : ℕ} {F' : LZeroChartFamily L d'} {F : LZeroChartFamily L d} (g : FamilyMap F' F),
        (θ F).IsCompatible (θ F') g.criticalMap (g.criticalMap_toIntersection hj)
          (g.vanishingCyclesPullback k) :=
  FurtherNotions.PerverseDescent.exists_isCompatible_familyMap h

/-- **A Lagrangian and itself**, with one spin structure: the perverse sheaf is the constant sheaf
in degree `-n`, where `n` is the dimension of the Lagrangian. -/
theorem isPerverseSheafOfPair_self_iff [SecondCountableTopology X] (h : L.snd = L.fst)
    (K : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} k))) : IsPerverseSheafOfPair k hj K ↔
      Nonempty (DerivedCategory.Q.obj K.obj ≅
        (DerivedCategory.singleFunctor _ (-(n : ℤ))).obj (rankOneSheaf k X)) :=
  FurtherNotions.PerverseDescent.isPerverseSheafOfPair_self_iff h

end General

section Derived

variable {k : Type} [CommRing k] {n : ℕ} {L : LagrangianPair n} {X : TopCat.{0}} {j : X → L.ambient}
  {hj : IsIntersection L j} {K K' : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} k))}

/-- The perverse sheaf is an object of the derived category. -/
theorem isPerverseSheafOfPair_iff_of_iso
    (e : DerivedCategory.Q.obj K.obj ≅ DerivedCategory.Q.obj K'.obj) :
    IsPerverseSheafOfPair k hj K ↔ IsPerverseSheafOfPair k hj K' :=
  ⟨fun h => h.of_iso e, fun h => h.of_iso e.symm⟩

/-- The perverse sheaf is unique if one chart contains the intersection. -/
theorem nonempty_iso_of_isPerverseSheafOfPair (h : IsPerverseSheafOfPair k hj K)
    (h' : IsPerverseSheafOfPair k hj K') (c : LZeroChart L) (hc : ∀ x, j x ∈ c.toChart.source) :
    Nonempty (DerivedCategory.Q.obj K.obj ≅ DerivedCategory.Q.obj K'.obj) :=
  h.nonempty_iso h' c hc

end Derived

/-- **Clean intersections**: where the Lagrangians meet cleanly in dimension `l`, the stalk of the
perverse sheaf has rank one, in degree `-l`. -/
theorem homology_stalk_of_isCleanAt {k : Type} [CommRing k] {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] {L : PairData V} {A : LagrangianPair L.halfDim}
    {ι : A.ambient → V} {s₀ : ∀ x, A.fst.spin.fibre x} {s₁ : ∀ x, A.snd.spin.fibre x}
    (H : IsEmbeddedPair (L := L) ι s₀ s₁) {X : TopCat.{0}} {j : X → A.ambient}
    {hj : IsIntersection A j} {K : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} k))}
    (hK : IsPerverseSheafOfPair k hj K) {x : X} {l : ℕ} (hx : IsCleanAt L l (ι (j x))) :
    Nonempty (((stalkFunctor k x).obj K.obj).homology (-(l : ℤ)) ≃ₗ[k] k) ∧
      ∀ i ≠ -(l : ℤ), Limits.IsZero (((stalkFunctor k x).obj K.obj).homology i) :=
  H.homology_stalk hK hx

/-- **Clean intersections are local systems**: near a point where the Lagrangians meet cleanly in
dimension `l`, the perverse sheaf is the constant sheaf in degree `-l`. -/
theorem exists_iso_of_isCleanAt {k : Type} [Field k] {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] {L : PairData V} {A : LagrangianPair L.halfDim}
    {ι : A.ambient → V} {s₀ : ∀ x, A.fst.spin.fibre x} {s₁ : ∀ x, A.snd.spin.fibre x}
    (H : IsEmbeddedPair (L := L) ι s₀ s₁) {X : TopCat.{0}} {j : X → A.ambient}
    {hj : IsIntersection A j} {K : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} k))}
    (hK : IsPerverseSheafOfPair k hj K) {x : X} {l : ℕ} (hx : IsCleanAt L l (ι (j x))) :
    ∃ (W : TopCat.{0}) (i : W ⟶ X), Topology.IsOpenEmbedding i ∧ x ∈ range i ∧
      Nonempty (DerivedCategory.Q.obj (inverseImage k i K.obj) ≅
        (DerivedCategory.singleFunctor _ (-(l : ℤ))).obj (rankOneSheaf k W)) :=
  FurtherNotions.CleanPerverseSheaf.exists_iso_of_isCleanAt H hK hx

/-- **Milnor numbers**: where the zero section of `T*ℂ` meets the graph of the differential of
`q ^ n`, the stalk of the perverse sheaf has rank `n - 1`. -/
theorem homology_stalk_pow {k : Type} [CommRing k] {n : ℕ} (hn : 2 ≤ n)
    {f : HolomorphicOn (⊤ : Opens (Coord 1))} (hf : ∀ q, f.1 q = q 0 ^ n)
    {S₀ : CanonicalRoot 1 (graph (zeroOn (⊤ : Opens (Coord 1))))} {S₁ : CanonicalRoot 1 (graph f)}
    {X : TopCat.{0}} {j : X → (pair f S₀ S₁).ambient} {hj : IsIntersection (pair f S₀ S₁) j}
    {K : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} k))} (hK : IsPerverseSheafOfPair k hj K)
    (x : X) : Nonempty (((stalkFunctor k x).obj K.obj).homology 0 ≃ₗ[k] (Fin (n - 1) → k)) :=
  FurtherNotions.PowerPerverseSheaf.homology_stalk hn hf hK x

/-- For a pair of Lagrangians in a normed space, whose volume forms are the squares of sections of
the spin structures, the two definitions of the library agree. -/
theorem isPerverseSheafOfPair_iff_embedded (k : Type) [Field k] {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [CompleteSpace V] {L : PairData V} {A : LagrangianPair L.halfDim}
    [Nonempty A.ambient] {ι : A.ambient → V} {s₀ : ∀ x, A.fst.spin.fibre x}
    {s₁ : ∀ x, A.snd.spin.fibre x} (H : IsEmbeddedPair (L := L) ι s₀ s₁)
    {j : L.intersection → A.ambient} (hj : IsIntersection A j) (hι : ∀ x, ι (j x) = x.1)
    (K : CochainComplex.Plus (L.intersection.Sheaf (ModuleCat.{0} k))) :
    FarTopology.SkeinFloer.IsPerverseSheafOfPair L k K ↔ IsPerverseSheafOfPair k hj K :=
  isPerverseSheafOfPair_embedded_iff H hj hι k K

end FurtherTheory.LagrangianFloer.PerverseSheafTest

end
