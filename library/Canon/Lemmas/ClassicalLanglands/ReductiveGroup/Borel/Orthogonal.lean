/-
The orthogonal of the Lie algebra of a Borel subgroup.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Criterion
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.SolvableLie
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.MaximalTorus
import Mathlib.LinearAlgebra.Lagrange

/-!
# Vectors orthogonal to a Borel subalgebra are nilpotent

Let `b` be the Lie algebra of a Borel subgroup, a maximal solvable one, and let `x` be orthogonal
to `b` for the trace form of a faithful representation.  An eigenvector of `b` in the orthogonal
modulo `b` would enlarge `b` to a solvable subalgebra by Cartan's criterion, so `x` lies in `b`.
Then `b` also contains the replicas of the semisimple part `s` of `x`, and the pairing of `x` with
them is that of `s`, so `s = 0`.  Neither conjugacy of Borel subgroups nor a maximal torus in the
subgroup is used.

## Main results

* `HopfAlgebra.le_idealLie_of_isSolvable`: the Lie algebra of a Borel subgroup is maximal.
* `HopfAlgebra.mem_idealLie_of_forall_traceForm`: its orthogonal lies in it.
* `HopfAlgebra.mem_nilpotentCone_of_forall_traceForm`: the orthogonal is nilpotent.
-/

noncomputable section

open Module WithConv

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

namespace HopfAlgebra

attribute [local instance] FDComod.lieActionLieRingModule FDComod.lieActionLieModule

/-- A polynomial in an endomorphism keeps the subspaces that it keeps. -/
private theorem aeval_apply_mem {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {T : Module.End R V} {U : Submodule R V} (hT : ∀ u ∈ U, T u ∈ U) (p : Polynomial R) :
    ∀ u ∈ U, Polynomial.aeval T p u ∈ U := by
  induction p using Polynomial.induction_on with
  | C c => exact fun u hu => by simpa [Module.algebraMap_end_eq_smul_id] using U.smul_mem c hu
  | add p q hp hq =>
    exact fun u hu => by rw [map_add, LinearMap.add_apply]; exact add_mem (hp u hu) (hq u hu)
  | monomial n c ih =>
    intro u hu
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, Module.End.mul_apply]
    exact ih _ (hT u hu)

section Replica

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X]

/-- The vector of `g ∘ l` on a torus acts as a polynomial in the action of the vector of `l`. -/
theorem exists_aeval_lieAction_torusLie (φ : H →ₐc[k] AddMonoidAlgebra k X) (M : FDComod k H)
    {l m : X →+ k} {g : k → k} (hm : ∀ χ, m χ = g (l χ)) :
    ∃ p : Polynomial k,
      Polynomial.aeval (FDComod.lieAction M (torusLie φ l)) p =
        FDComod.lieAction M (torusLie φ m) := by
  classical
  let T := (FDComod.finite_setOf_weightSpace_ne_bot φ M).toFinset.image l
  refine ⟨Lagrange.interpolate T id g, LinearMap.ext fun v => ?_⟩
  have hv : v ∈ ⨆ χ, FDComod.weightSpace φ M χ := FDComod.iSup_weightSpace φ M ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem χ w hw =>
    by_cases hw0 : w = 0
    · simp [hw0]
    have hχ : l χ ∈ T := Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).2
      ((Submodule.ne_bot_iff _).2 ⟨w, hw, hw0⟩))
    rw [FDComod.lieAction_torusLie_of_mem M hw, Module.End.aeval_apply_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.2 (FDComod.lieAction_torusLie_of_mem M hw l), hw0⟩, hm]
    congr 1
    simpa using Lagrange.eval_interpolate_at_node g (Function.injective_id.injOn) hχ
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, ha, hb]

end Replica

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {J : Ideal H}
  (hJ : Minimal (fun I : Ideal H =>
    IsOppositeBorelPair.IsSmoothConnected k I ∧ Group.IsSolvable (pointsOn k I)) J)

include hJ in
/-- The Lie algebra of a Borel subgroup is a maximal solvable subalgebra. -/
theorem le_idealLie_of_isSolvable [J.IsHopfIdeal k] {L : LieSubalgebra k (PointDerivation k H)}
    [LieAlgebra.IsSolvable L] (h : idealLie k J ≤ L) : L ≤ idealLie k J := by
  have := hJ.prop.1.2.2
  have hle : generatedIdeal L.toSubmodule ≤ J := by
    rw [eq_generatedIdeal_idealLie (k := k) J]
    exact generatedIdeal_anti h
  have hle' := hJ.le_of_le
    ⟨isSmoothConnected_generatedIdeal _, isSolvable_closure_generatedIdeal L⟩ hle
  exact fun ξ hξ a ha => toForm_eq_zero_of_mem_generatedIdeal _ (hle' ha) hξ

variable {M : FDComod k H} (hM : Algebra.adjoin k (FDComod.coeffSpan M : Set H) = ⊤)

include hJ hM in
/-- The orthogonal of the Lie algebra of a Borel subgroup lies in it. -/
theorem mem_idealLie_of_forall_traceForm [J.IsHopfIdeal k] {x : PointDerivation k H}
    (hx : ∀ y ∈ idealLie k J,
      LieModule.traceForm k (PointDerivation k H) M x y = 0) :
    x ∈ idealLie k J := by
  have : FiniteDimensional k (PointDerivation k H) :=
    FiniteDimensional.of_injective M.lieAction.toLinearMap (FDComod.lieAction_injective hM)
  set B := LieModule.traceForm k (PointDerivation k H) M
  set b := idealLie k J
  have : LieAlgebra.IsSolvable b := isSolvable_idealLie hJ.prop.1 hJ.prop.2
  have hbb : ∀ p ∈ b, ∀ q ∈ b, ∀ r ∈ b, B p ⁅q, r⁆ = 0 := fun p hp q hq r hr =>
    traceForm_lie_eq_zero_of_isSolvable_pointsOn hJ.prop.1 hJ.prop.2 M hp hq hr
  let W : LieSubmodule k b (PointDerivation k H) :=
    { carrier := {w | ∀ y ∈ b, B w y = 0}
      add_mem' := fun {p q} hp hq y hy => by rw [map_add, LinearMap.add_apply, hp y hy, hq y hy,
        add_zero]
      zero_mem' := fun y _ => by rw [map_zero, LinearMap.zero_apply]
      smul_mem' := fun c p hp y hy => by rw [map_smul, LinearMap.smul_apply, hp y hy, smul_zero]
      lie_mem := fun {a w} hw y hy => by
        change B ⁅(a : PointDerivation k H), w⁆ y = 0
        rw [← lie_skew, map_neg, LinearMap.neg_apply, LieModule.traceForm_apply_lie_apply,
          hw _ (b.lie_mem a.2 hy), neg_zero] }
  by_contra hxb
  let P : LieSubmodule k b W := b.toLieSubmodule.comap W.incl
  have hne : (P : Submodule k W) ≠ ⊤ := fun e =>
    hxb (show (⟨x, hx⟩ : W) ∈ (P : Submodule k W) from e ▸ Submodule.mem_top)
  have : Nontrivial (W ⧸ P) := Submodule.Quotient.nontrivial_iff.2 hne
  obtain ⟨χ, hχ⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable k b (W ⧸ P)
  obtain ⟨⟨q, hq⟩, hq0⟩ := exists_ne (0 : LieModule.weightSpace (W ⧸ P) χ)
  rw [LieModule.mem_weightSpace] at hq
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hvb : (v : PointDerivation k H) ∉ b := fun hv =>
    hq0 (Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2 hv))
  have hav : ∀ a (ha : a ∈ b),
      ⁅a, (v : PointDerivation k H)⁆ - χ ⟨a, ha⟩ • (v : PointDerivation k H) ∈ b :=
    fun a ha => by
      have := hq ⟨a, ha⟩
      change LieSubmodule.Quotient.mk (N := P) ⁅(⟨a, ha⟩ : b), v⁆ = _ at this
      have hP : ⁅(⟨a, ha⟩ : b), v⁆ - χ ⟨a, ha⟩ • v ∈ P := (Submodule.Quotient.eq _).1 this
      exact hP
  set w : PointDerivation k H := v.1
  have hmem : ∀ {z}, z ∈ b.toSubmodule ⊔ Submodule.span k {w} ↔ ∃ a ∈ b, ∃ c : k, z = a + c • w :=
    fun {z} => by
      refine Submodule.mem_sup.trans ⟨?_, ?_⟩
      · rintro ⟨a, ha, y, hy, rfl⟩
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
        exact ⟨a, ha, c, rfl⟩
      · rintro ⟨a, ha, c, rfl⟩
        exact ⟨a, ha, _, Submodule.mem_span_singleton.2 ⟨c, rfl⟩, rfl⟩
  let L : LieSubalgebra k (PointDerivation k H) :=
    { b.toSubmodule ⊔ Submodule.span k {w} with
      lie_mem' := fun {p q} hp hq => by
        obtain ⟨a, ha, c, rfl⟩ := hmem.1 hp
        obtain ⟨a', ha', c', rfl⟩ := hmem.1 hq
        refine hmem.2 ⟨⁅a, a'⁆ + c' • (⁅a, w⁆ - χ ⟨a, ha⟩ • w) - c • (⁅a', w⁆ - χ ⟨a', ha'⟩ • w),
          sub_mem (add_mem (b.lie_mem ha ha') (b.smul_mem c' (hav a ha)))
            (b.smul_mem c (hav a' ha')), c' * χ ⟨a, ha⟩ - c * χ ⟨a', ha'⟩, ?_⟩
        simp only [lie_add, add_lie, lie_smul, smul_lie, lie_self, smul_zero, add_zero]
        rw [← lie_skew w a']
        module }
  have hbL : b ≤ L := fun a ha => hmem.2 ⟨a, ha, 0, by rw [zero_smul, add_zero]⟩
  have h1 : ∀ y ∈ b, B w y = 0 := v.2
  have h2 : ∀ p ∈ b, ∀ q ∈ b, B p ⁅q, w⁆ = 0 := fun p hp q hq => by
    rw [← LieModule.traceForm_apply_lie_apply, LieModule.traceForm_comm, h1 _ (b.lie_mem hp hq)]
  have h3 : ∀ q, B w ⁅w, q⁆ = 0 := fun q => by
    rw [← LieModule.traceForm_apply_lie_apply, lie_self, map_zero, LinearMap.zero_apply]
  have : LieAlgebra.IsSolvable L := by
    refine LieModule.isSolvable_of_forall_traceForm_lie (M := M)
      (fun p q h => Subtype.ext (FDComod.lieAction_injective hM h)) fun p q r => ?_
    change B p.1 ⁅q.1, r.1⁆ = 0
    obtain ⟨a, ha, c, hp⟩ := hmem.1 p.2
    obtain ⟨a₁, ha₁, c₁, hq'⟩ := hmem.1 q.2
    obtain ⟨a₂, ha₂, c₂, hr⟩ := hmem.1 r.2
    have h4 : B a ⁅w, a₂⁆ = 0 := by rw [← lie_skew, map_neg, h2 a ha a₂ ha₂, neg_zero]
    have h5 : B w ⁅a₁, w⁆ = 0 := by rw [← lie_skew, map_neg, h3, neg_zero]
    rw [hp, hq', hr]
    simp only [lie_add, add_lie, lie_smul, smul_lie, lie_self, smul_zero, add_zero, map_add,
      map_smul, LinearMap.add_apply, LinearMap.smul_apply, hbb a ha a₁ ha₁ a₂ ha₂,
      h1 _ (b.lie_mem ha₁ ha₂), h2 a ha a₁ ha₁, h3, h4, h5]
  exact hvb (le_idealLie_of_isSolvable hJ hbL
    (hmem.2 ⟨0, b.zero_mem, 1, by rw [one_smul, zero_add]⟩))

include hJ hM in
/-- **A vector orthogonal to the Lie algebra of a Borel subgroup is nilpotent.** -/
theorem mem_nilpotentCone_of_forall_traceForm {x : PointDerivation k H}
    (hx : ∀ y : PointDerivation k H, (∀ a ∈ J, PointDerivation.toForm k H y a = 0) →
      LieModule.traceForm k (PointDerivation k H) M x y = 0) :
    x ∈ nilpotentCone k H := by
  have := hJ.prop.1.1
  have : FiniteDimensional k (PointDerivation k H) :=
    FiniteDimensional.of_injective M.lieAction.toLinearMap (FDComod.lieAction_injective hM)
  set b := idealLie k J
  have : LieAlgebra.IsSolvable b := isSolvable_idealLie hJ.prop.1 hJ.prop.2
  have hxb : x ∈ b := mem_idealLie_of_forall_traceForm hJ hM hx
  set s := x.semisimplePart with hs
  have hssp : ∀ N : FDComod k H, FDComod.lieAction N s = Module.End.semisimplePart _
      (Module.End.iSup_maxGenEigenspace_eq_top (FDComod.lieAction N x)) := fun N =>
    Module.End.ext_maxGenEigenspace (Module.End.iSup_maxGenEigenspace_eq_top _) fun a v hv => by
      rw [Module.End.semisimplePart_apply _ _ hv, FDComod.lieAction_semisimplePart_apply N x hv]
  have hnilM : IsNilpotent (FDComod.lieAction M x - FDComod.lieAction M s) := by
    rw [hssp M]
    exact Module.End.isNilpotent_sub_semisimplePart_of_finite _ _
  have hss : ∀ N : FDComod k H, ∀ U : Submodule k N,
      (∀ u ∈ U, FDComod.lieAction N x u ∈ U) → ∀ u ∈ U, FDComod.lieAction N s u ∈ U := by
    intro N U hU u hu
    rw [hssp N, show u = U.subtype ⟨u, hu⟩ from rfl,
      ← Module.End.semisimplePart_intertwine
        (Module.End.iSup_maxGenEigenspace_eq_top ((FDComod.lieAction N x).restrict hU))
        (Module.End.iSup_maxGenEigenspace_eq_top _) U.subtype (fun _ => rfl)]
    exact Subtype.property _
  have hsM : (FDComod.lieAction M s).IsSemisimple :=
    Module.End.isSemisimple_of_top_le_iSup_eigenspace <|
      (Module.End.iSup_maxGenEigenspace_eq_top (M.lieAction x)).ge.trans (iSup_mono fun a v hv =>
        Module.End.mem_eigenspace_iff.2 (FDComod.lieAction_semisimplePart_apply M x hv))
  have hcomm : Commute (FDComod.lieAction M x) (FDComod.lieAction M s) :=
    Module.End.ext_maxGenEigenspace (f := M.lieAction x)
      (Module.End.iSup_maxGenEigenspace_eq_top _) fun a v hv => by
        simp only [Module.End.mul_apply, FDComod.lieAction_semisimplePart_apply M x hv, map_smul,
          hs, FDComod.lieAction_semisimplePart_apply M x
            (Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl _) a hv)]
  -- the torus of the semisimple part
  let t := Submodule.span k {s}
  have ht : PointDerivation.IsToral t :=
    { lie_eq_zero := fun ξ hξ η hη => by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hξ
        obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 hη
        rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
      semisimplePart_eq := fun ξ hξ => by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hξ
        refine semisimplePart_eq_of_isSemisimple hM ?_
        rw [map_smul]
        exact Module.End.IsSemisimple_smul c hsM }
  let φ := toralTorusMap ht
  have hφ : Function.Surjective φ := toralTorusMap_surjective ht
  obtain ⟨l, hl⟩ : s ∈ LinearMap.range (torusLieHom φ) :=
    range_torusLieHom (φ := φ) ▸ ht.le_range_map (Submodule.mem_span_singleton_self s)
  rw [torusLieHom_apply] at hl
  have hl0 : l = 0 := by
    refine eq_zero_of_forall_traceForm_torusLie hφ hM fun f => ?_
    set m := (algebraMap ℚ k).toAddMonoidHom.comp (f.toAddMonoidHom.comp l)
    set r := torusLie φ m
    obtain ⟨p, hp⟩ := exists_aeval_lieAction_torusLie φ M (l := l) (m := m)
      (g := fun z => algebraMap ℚ k (f z)) fun _ => rfl
    obtain ⟨p', hp'⟩ := exists_aeval_lieAction_torusLie φ (adjointComodule k H) (l := l) (m := m)
      (g := fun z => algebraMap ℚ k (f z)) fun _ => rfl
    have hrb : ∀ a ∈ b, ⁅r, a⁆ ∈ b := fun a ha => by
      let U : Submodule k (adjointComodule k H) := b.toSubmodule
      have hsb : ∀ u ∈ U, FDComod.lieAction (adjointComodule k H) s u ∈ U := by
        refine hss (adjointComodule k H) U fun u hu => ?_
        change (adjointComodule k H).toRightComodule.lieAction x u ∈ b.toSubmodule
        exact (lieAction_adjointComodule x u).symm ▸ b.lie_mem hxb hu
      have h := LinearMap.congr_fun hp' a ▸
        aeval_apply_mem (hl.symm ▸ hsb) p' a (show a ∈ U from ha)
      exact lieAction_adjointComodule r a ▸ h
    have hmem : ∀ {z}, z ∈ b.toSubmodule ⊔ Submodule.span k {r} ↔
        ∃ a ∈ b, ∃ c : k, z = a + c • r := fun {z} => by
      refine Submodule.mem_sup.trans ⟨?_, ?_⟩
      · rintro ⟨a, ha, y, hy, rfl⟩
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
        exact ⟨a, ha, c, rfl⟩
      · rintro ⟨a, ha, c, rfl⟩
        exact ⟨a, ha, _, Submodule.mem_span_singleton.2 ⟨c, rfl⟩, rfl⟩
    have hlie : ∀ p ∈ b.toSubmodule ⊔ Submodule.span k {r},
        ∀ q ∈ b.toSubmodule ⊔ Submodule.span k {r}, ⁅p, q⁆ ∈ b := by
      intro p hp q hq
      obtain ⟨a, ha, c, rfl⟩ := hmem.1 hp
      obtain ⟨a', ha', c', rfl⟩ := hmem.1 hq
      simp only [lie_add, add_lie, lie_smul, smul_lie, lie_self, smul_zero, add_zero]
      exact add_mem (add_mem (b.lie_mem ha ha') (b.smul_mem c (hrb a' ha')))
        (b.smul_mem c' (by rw [← lie_skew]; exact neg_mem (hrb a ha)))
    let L : LieSubalgebra k (PointDerivation k H) :=
      { b.toSubmodule ⊔ Submodule.span k {r} with
        lie_mem' := fun {p q} hp hq => Submodule.mem_sup_left (hlie p hp q hq) }
    have : LieAlgebra.IsSolvable L := by
      let D := LieAlgebra.derivedSeries k L 1
      have hD : ∀ d ∈ D, (d : PointDerivation k H) ∈ b := by
        intro d hd
        have hd' : d ∈ ⁅(⊤ : LieIdeal k L), (⊤ : LieSubmodule k L L)⁆ := hd
        clear hd
        rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hd'
        induction hd' using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨p, -, q, -, rfl⟩ := hy
          exact hlie _ p.2 _ q.2
        | zero => exact b.zero_mem
        | add p q _ _ hp hq => exact b.add_mem hp hq
        | smul c p _ hp => exact b.smul_mem c hp
      let incl : D →ₗ⁅k⁆ b :=
        { toFun := fun d => ⟨d.1.1, hD d.1 d.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          map_lie' := rfl }
      have : LieAlgebra.IsSolvable D := Function.Injective.lieAlgebra_isSolvable (f := incl)
        fun p q h => Subtype.ext (Subtype.ext (congrArg (fun z : b => z.1) h))
      obtain ⟨n, hn⟩ := LieAlgebra.IsSolvable.solvable k D
      rw [LieIdeal.derivedSeries_eq_bot_iff] at hn
      refine LieAlgebra.IsSolvable.mk (R := k) (k := n + 1) ?_
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_add]
      exact hn
    have hr : r ∈ b := le_idealLie_of_isSolvable (L := L) hJ
      (fun a ha => hmem.2 ⟨a, ha, 0, by rw [zero_smul, add_zero]⟩)
      (hmem.2 ⟨0, b.zero_mem, 1, by rw [one_smul, zero_add]⟩)
    have hxr : Commute (FDComod.lieAction M x - FDComod.lieAction M s)
        (FDComod.lieAction M r) := by
      rw [← hp, hl]
      clear hp
      induction p using Polynomial.induction_on' with
      | add u v hu hv => rw [map_add]; exact hu.add_right hv
      | monomial n c =>
        rw [Polynomial.aeval_monomial]
        exact (Algebra.commute_algebraMap_right _ _).mul_right
          ((hcomm.sub_left (Commute.refl _)).pow_right n)
    have hnil : IsNilpotent ((FDComod.lieAction M x - FDComod.lieAction M s) *
        FDComod.lieAction M r) := by
      exact hxr.isNilpotent_mul_right hnilM
    have h0 := (LinearMap.isNilpotent_trace_of_isNilpotent hnil).eq_zero
    rw [sub_mul, map_sub, sub_eq_zero] at h0
    exact hl ▸ h0.symm.trans (hx r hr)
  have hs0 : s = 0 := by rw [← hl, hl0, ← torusLieHom_apply, map_zero]
  rw [mem_nilpotentCone_iff_isNilpotent_action hM, action_eq_lieAction]
  rwa [hs0, map_zero, sub_zero] at hnilM

end HopfAlgebra

end
