/-
The target of the maps which carry a character of finite order.
-/
import Canon.Knot.ZeroSurgeryOfLift
import Canon.Lemmas.CassonGordon.Signature.QuotientCochains
import Canon.Lemmas.Covering.TransportCochain
import Canon.Lemmas.RelativeCohomology.Basic
import Canon.Lemmas.SingularCohomology.One
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Maps.OpenQuotient

/-!
# The target of the maps which carry a character of finite order

The non-zero vectors of `ℂ³`, on which `ℤ/m` acts freely by roots of unity, cover their quotient.
The quotient has a cocycle with values in `ℤ/m` whose pull-back along the map induced by an
equivariant map of the cyclic cover of a cocycle `a` agrees with `a` on the cycles.

## Main definitions and results

* `Knot.CassonGordon.TorsionSphere`, `Knot.CassonGordon.TorsionTarget`: the cover and the quotient.
* `Knot.CassonGordon.exists_coverCocycle`: the cocycle of a quotient covering.
* `Knot.CassonGordon.exists_comp_eq_torsionProj`: equivariant maps induce maps of the quotient.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Topology

noncomputable section

namespace Knot.CassonGordon

variable (m : ℕ) [NeZero m]

/-- The non-zero vectors of `ℂ³`, with the action of `ℤ/m` by roots of unity. -/
def TorsionSphere (_m : ℕ) : Type := {z : Fin 3 → ℂ // z ≠ 0}

/-- The topology of the non-zero vectors. -/
instance : TopologicalSpace (TorsionSphere m) :=
  inferInstanceAs (TopologicalSpace {z : Fin 3 → ℂ // z ≠ 0})

/-- The non-zero vectors are Hausdorff. -/
instance : T2Space (TorsionSphere m) := inferInstanceAs (T2Space {z : Fin 3 → ℂ // z ≠ 0})

/-- The non-zero vectors are locally compact. -/
instance : LocallyCompactSpace (TorsionSphere m) :=
  (isOpen_ne (x := (0 : Fin 3 → ℂ))).isOpenEmbedding_subtypeVal.locallyCompactSpace

variable {m}

/-- The action by roots of unity. -/
instance : MulAction (Multiplicative (ZMod m)) (TorsionSphere m) where
  smul g z := ⟨(ZMod.toCircle g.toAdd : ℂ) • z.1, smul_ne_zero (Circle.coe_ne_zero _) z.2⟩
  one_smul z := Subtype.ext (show (ZMod.toCircle (0 : ZMod m) : ℂ) • z.1 = z.1 by
    rw [AddChar.map_zero_eq_one, Circle.coe_one, one_smul])
  mul_smul g h z := Subtype.ext (show (ZMod.toCircle (g.toAdd + h.toAdd) : ℂ) • z.1 =
      (ZMod.toCircle g.toAdd : ℂ) • (ZMod.toCircle h.toAdd : ℂ) • z.1 by
    rw [AddChar.map_add_eq_mul, Circle.coe_mul, mul_smul])

/-- Translations are continuous. -/
instance : ContinuousConstSMul (Multiplicative (ZMod m)) (TorsionSphere m) :=
  ⟨fun g => Continuous.subtype_mk
    (continuous_subtype_val.const_smul (ZMod.toCircle g.toAdd : ℂ)) fun z =>
      smul_ne_zero (Circle.coe_ne_zero _) z.2⟩

/-- The action is free. -/
instance : IsCancelSMul (Multiplicative (ZMod m)) (TorsionSphere m) where
  right_cancel' g g' z h := by
    have h' : ((ZMod.toCircle g.toAdd : ℂ) - ZMod.toCircle g'.toAdd) • z.1 = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact congrArg Subtype.val h
    have h2 := (smul_eq_zero.1 h').resolve_right z.2
    exact Multiplicative.toAdd.injective
      (ZMod.injective_toCircle (Circle.coe_injective (sub_eq_zero.1 h2)))

variable (m)

/-- The quotient of the non-zero vectors by the roots of unity. -/
def TorsionTarget : Type :=
  MulAction.orbitRel.Quotient (Multiplicative (ZMod m)) (TorsionSphere m)

/-- The quotient topology. -/
instance : TopologicalSpace (TorsionTarget m) :=
  inferInstanceAs (TopologicalSpace
    (Quotient (MulAction.orbitRel (Multiplicative (ZMod m)) (TorsionSphere m))))

/-- The projection. -/
def torsionProj : C(TorsionSphere m, TorsionTarget m) :=
  ⟨Quotient.mk'', continuous_quotient_mk'⟩

/-- The projection is a quotient covering. -/
theorem isQuotientCoveringMap_torsionProj :
    IsQuotientCoveringMap (torsionProj m) (Multiplicative (ZMod m)) :=
  (isQuotientMap_quotient_mk'
    (s := MulAction.orbitRel (Multiplicative (ZMod m)) (TorsionSphere m))
    ).isQuotientCoveringMap_of_properlyDiscontinuousSMul Quotient.eq''

variable {m}

/-- An equivariant map induces a map of the quotient. -/
theorem exists_comp_eq_torsionProj {E N : Type} [TopologicalSpace E] [TopologicalSpace N]
    [MulAction (Multiplicative (ZMod m)) E] {p : C(E, N)}
    (hp : IsQuotientCoveringMap p (Multiplicative (ZMod m))) (F : C(E, TorsionSphere m))
    (hF : ∀ (g : Multiplicative (ZMod m)) e, F (g • e) = g • F e) :
    ∃ f : C(N, TorsionTarget m), ∀ e, f (p e) = torsionProj m (F e) := by
  have hfac : Function.FactorsThrough ((torsionProj m).comp F) p := fun e e' h => by
    obtain ⟨g, rfl⟩ := hp.apply_eq_iff_mem_orbit.1 h
    show torsionProj m (F (g • e')) = torsionProj m (F e')
    rw [hF]
    exact (isQuotientCoveringMap_torsionProj m).map_smul g
  exact ⟨hp.toIsQuotientMap.lift _ hfac, fun e =>
    DFunLike.congr_fun (hp.toIsQuotientMap.lift_comp _ hfac) e⟩

/-- A cochain whose pull-back to a quotient covering is the increase of a function is a
cocycle. -/
theorem mem_singularCocycles_of_increase {X E H : Type} [TopologicalSpace X] [TopologicalSpace E]
    [CommGroup H] [MulAction H E] {G : Type} [AddCommGroup G] {a : singularCochain X G 1}
    {p : C(E, X)} (hp : IsQuotientCoveringMap p H) {b : E → G}
    (h : ∀ e : (TopCat.toSSet.obj (TopCat.of E)) _⦋1⦌, a (singularSimplexMap 1 p e) =
      b (toMap e (stdSimplex.vertex 1)) - b (toMap e (stdSimplex.vertex 0))) :
    a ∈ singularCocyclesB ℤ X G 1 := by
  refine (singularCocycles_one_eq ℤ X G).ge fun s => ?_
  obtain ⟨e₀, he₀⟩ := hp.surjective (toMap s (stdSimplex.vertex 0))
  obtain ⟨τ, rfl, -⟩ := _root_.CassonGordon.exists_lift_quotient hp s e₀ he₀
  have hv : ∀ i, a ((TopCat.toSSet.obj (TopCat.of X)).δ i (singularSimplexMap 2 p τ)) =
      b (toMap τ (stdSimplex.vertex (i.succAbove 1))) -
        b (toMap τ (stdSimplex.vertex (i.succAbove 0))) := fun i => by
    have he := h ((TopCat.toSSet.obj (TopCat.of E)).δ i τ)
    rw [SingularSimplex.toMap_δ_vertex, SingularSimplex.toMap_δ_vertex] at he
    rw [← he]
    exact congrArg a (ext_toMap fun t => by rfl)
  rw [hv, hv, hv]
  simp only [show ((0 : Fin 3).succAbove 0 : Fin 3) = 1 from rfl,
    show ((0 : Fin 3).succAbove 1 : Fin 3) = 2 from rfl,
    show ((1 : Fin 3).succAbove 0 : Fin 3) = 0 from rfl,
    show ((1 : Fin 3).succAbove 1 : Fin 3) = 2 from rfl,
    show ((2 : Fin 3).succAbove 0 : Fin 3) = 0 from rfl,
    show ((2 : Fin 3).succAbove 1 : Fin 3) = 1 from rfl]
  abel

/-- The increase of a function along the edges vanishes on cycles. -/
theorem linearCombination_increase_eq_zero {X G : Type} [TopologicalSpace X] [AddCommGroup G]
    (D : X → G) {c : singularChain X 1} (hc : singularChainBoundary X 1 c = 0) :
    Finsupp.linearCombination ℤ (fun e : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ =>
      D (toMap e (stdSimplex.vertex 1)) - D (toMap e (stdSimplex.vertex 0))) c = 0 := by
  have h := linearCombination_singularCoboundaryTo (R := ℤ) 1
    (fun v : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌ => D (toMap v (stdSimplex.vertex 0))) c
  rw [hc, map_zero] at h
  refine (congrArg (fun φ => Finsupp.linearCombination ℤ φ c) (funext fun e => ?_)).trans h
  change _ = singularCoboundaryTo ℤ X G (0 + 1) _ e
  rw [singularCoboundaryTo_succ, singularCoboundary_apply_eq_sum, Fin.sum_univ_two,
    SingularSimplex.toMap_δ_vertex, SingularSimplex.toMap_δ_vertex]
  simp [sub_eq_add_neg]

/-- **The cocycle of a quotient covering.**  The map induced by an equivariant map of the cover of
a cocycle `a` pulls it back to a cocycle with the values of `a` on cycles. -/
theorem exists_coverCocycle {G S T : Type} [AddCommGroup G] [TopologicalSpace S]
    [TopologicalSpace T] [MulAction (Multiplicative G) S] {π : C(S, T)}
    (hπ : IsQuotientCoveringMap π (Multiplicative G)) :
    ∃ aT : singularCochain T G 1, aT ∈ singularCocyclesB ℤ T G 1 ∧
    ∀ (E N : Type) [TopologicalSpace E] [TopologicalSpace N]
      [MulAction (Multiplicative G) E] (p : C(E, N)) (a : singularCochain N G 1)
      (b : E → G), IsQuotientCoveringMap p (Multiplicative G) →
      IsCocycleCover a p b → (∀ (g : Multiplicative G) e, b (g • e) = g.toAdd + b e) →
      ∀ (F : C(E, S)) (f : C(N, T)),
        (∀ (g : Multiplicative G) e, F (g • e) = g • F e) →
        (∀ e, f (p e) = π (F e)) → ∀ c, singularChainBoundary N 1 c = 0 →
          Finsupp.linearCombination ℤ aT (IsZeroSurgeryOfLift.chainImage f c) =
            Finsupp.linearCombination ℤ a c := by
  have := hπ.isCancelSMul
  choose out hout using hπ.surjective
  -- the translation from the chosen point of the orbit
  choose K hK using fun z : S => hπ.apply_eq_iff_mem_orbit.1
    (hout (π z)).symm
  have hKs : ∀ (g : Multiplicative (G)) z, (K (g • z)).toAdd = g.toAdd + (K z).toAdd := by
    intro g z
    have h1 : π (g • z) = π z := hπ.map_smul g
    have h2 := hK (g • z)
    simp only [h1] at h2
    have h3 : K (g • z) • out (π z) =
        (g * K z) • out (π z) := by
      rw [mul_smul]
      exact h2.trans (congrArg (g • ·) (hK z)).symm
    rw [IsCancelSMul.right_cancel _ _ _ h3]
    rfl
  -- a lift of every edge
  choose r hr using fun ρ : (TopCat.toSSet.obj (TopCat.of T)) _⦋1⦌ =>
    hπ.surjective (toMap ρ (stdSimplex.vertex 0))
  choose L hL _ using fun ρ => _root_.CassonGordon.exists_lift_quotient hπ ρ (r ρ) (hr ρ)
  set aX : singularCochain T (G) 1 := fun ρ =>
    (K (toMap (L ρ) (stdSimplex.vertex 1))).toAdd - (K (toMap (L ρ) (stdSimplex.vertex 0))).toAdd
    with haX
  have edge : ∀ τ : (TopCat.toSSet.obj (TopCat.of S)) _⦋1⦌,
      aX (singularSimplexMap 1 π τ) = (K (toMap τ (stdSimplex.vertex 1))).toAdd -
        (K (toMap τ (stdSimplex.vertex 0))).toAdd := fun τ => by
    obtain ⟨g, hg⟩ := _root_.CassonGordon.exists_deck_lift_eq hπ (τ := τ)
      (τ' := L (singularSimplexMap 1 π τ)) (hL _)
    have hv : ∀ v, toMap (L (singularSimplexMap 1 π τ)) v = g • toMap τ v :=
      fun v => by
        rw [← hg]
        rfl
    simp only [haX, hv, hKs]
    abel
  refine ⟨aX, mem_singularCocycles_of_increase hπ edge, ?_⟩
  intro E N _ _ _ p a b hp ha hb F f hF hf c hc
  choose s hs using hp.surjective
  set D : N → G := fun x => (K (F (s x))).toAdd - b (s x) with hD
  have hDp : ∀ e, D (p e) = (K (F e)).toAdd - b e := fun e => by
    obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 (hs (p e))
    simp only [hD, ← hg, hF, hb, hKs]
    abel
  have hedge : ∀ ρ : (TopCat.toSSet.obj (TopCat.of N)) _⦋1⦌,
      aX (singularSimplexMap 1 f ρ) = a ρ +
        (D (toMap ρ (stdSimplex.vertex 1)) - D (toMap ρ (stdSimplex.vertex 0))) := fun ρ => by
    obtain ⟨τ, rfl, -⟩ := _root_.CassonGordon.exists_lift_quotient hp ρ
      (s (toMap ρ (stdSimplex.vertex 0))) (hs _)
    have h1 : singularSimplexMap 1 f (singularSimplexMap 1 p τ) =
        singularSimplexMap 1 π (singularSimplexMap 1 F τ) :=
      ext_toMap fun t => hf (toMap τ t)
    have h2 := ha.edge τ
    rw [h1, edge]
    simp only [toMap_singularSimplexMap, ContinuousMap.comp_apply, hDp]
    rw [← h2]
    abel
  rw [IsZeroSurgeryOfLift.chainImage, Finsupp.linearCombination_mapDomain]
  refine (congrArg (fun φ => Finsupp.linearCombination ℤ φ c) (funext hedge)).trans ?_
  refine Eq.trans ?_ (add_eq_left.2 (linearCombination_increase_eq_zero D hc))
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, smul_add, Finset.sum_add_distrib]

end Knot.CassonGordon
