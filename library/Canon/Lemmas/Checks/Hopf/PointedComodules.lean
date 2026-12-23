/-
A Hopf algebra is pointed exactly when its simple comodules are one-dimensional.
-/
import Canon.Lemmas.Checks.SimpleCoalgebra
import Canon.Lemmas.Hopf.ComoduleRep
import Canon.Lemmas.Hopf.DoubleHopf
import Canon.Lemmas.InvariantTheory.Comodule.Basic
import Canon.RingTheory.HopfAlgebra.Pointed.Basic
import Mathlib.RingTheory.SimpleModule.Isotypic

/-!
# Pointed Hopf algebras and simple comodules

`HopfAlgebra.IsPointed` says that the coradical is spanned by the group-like elements.  This is
the same as the condition on comodules: all simple right comodules are one-dimensional, or all
simple left ones.  The comodules may have any dimension.

* `Checks.PointedComodules.isPointed_iff_right`: the condition on right comodules.
* `Checks.PointedComodules.isPointed_iff_left`: the condition on left comodules.

A simple comodule `M` over a coalgebra `C` is embedded in `C` by its matrix elements, so `C`
contains a sum of copies of `M` that is a subcoalgebra, and a simple subcoalgebra in it is a sum of
copies of `M` too.
-/

open TensorProduct Coalgebra HandleCalculus.Coalg

noncomputable section

namespace Checks.PointedComodules

universe u

variable {k C M : Type*} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C] [AddCommGroup M]
  [Module k M]

/-- A right comodule is simple: it is not zero, and no subspace but zero and the whole is a
subcomodule. -/
structure IsSimple (P : RightComodule k C M) : Prop where
  nontrivial : Nontrivial M
  eq_bot_or_top : ∀ N : Submodule k M, P.IsStable N → N = ⊥ ∨ N = ⊤

/-- The dual algebra acts on a comodule. -/
def act (P : RightComodule k C M) : Hopf.Dual k C →ₐ[k] Module.End k M :=
  Hopf.Dual.comoduleRep P.coact P.coassoc P.coact_counit

/-- A linear form acts by its contraction with the coaction. -/
theorem act_apply (P : RightComodule k C M) (f : Hopf.Dual k C) (m : M) :
    act P f m = TensorProduct.rid k M ((Hopf.Dual.linearEquiv k C f).lTensor M (P.coact m)) :=
  rfl

omit [Coalgebra k C] in
/-- A tensor lies in `N ⊗ C` when its contractions with all linear forms lie in `N`. -/
theorem mem_range_of_contract {N : Submodule k M} {t : M ⊗[k] C}
    (h : ∀ f : C →ₗ[k] k, TensorProduct.rid k M (f.lTensor M t) ∈ N) :
    t ∈ LinearMap.range (N.subtype.rTensor C) := by
  classical
  let b := Module.Free.chooseBasis k C
  have key (i) (t : M ⊗[k] C) : TensorProduct.equivFinsuppOfBasisRight b t i =
      TensorProduct.rid k M ((b.coord i).lTensor M t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul m c => simp
    | add x y hx hy => simp [hx, hy]
  rw [← (TensorProduct.equivFinsuppOfBasisRight b).symm_apply_apply t,
    TensorProduct.equivFinsuppOfBasisRight_symm_apply]
  exact Submodule.sum_mem _ fun i _ => ⟨⟨_, (key i t).symm ▸ h _⟩ ⊗ₜ b i, rfl⟩

/-- The subcomodules are the subspaces that the dual algebra keeps. -/
theorem isStable_iff {P : RightComodule k C M} {N : Submodule k M} :
    P.IsStable N ↔ ∀ f, ∀ m ∈ N, act P f m ∈ N := by
  refine ⟨fun h f m hm => ?_, fun h m hm => mem_range_of_contract fun f =>
    h ((Hopf.Dual.linearEquiv k C).symm f) m hm⟩
  obtain ⟨y, hy⟩ := h m hm
  rw [act_apply, ← hy, RightComodule.rid_lTensor_rTensor]
  exact Submodule.coe_mem _

/-- The values of the matrix elements of a comodule. -/
theorem apply_matrixElement (P : RightComodule k C M) (φ : Module.Dual k M) (g : Hopf.Dual k C)
    (m : M) : g (P.matrixElement φ m) = φ (act P g m) := by
  simp only [RightComodule.matrixElement, act_apply]
  induction P.coact m using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => simp [mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The left action of a linear form on a matrix element acts on the vector. -/
theorem hitL_matrixElement (P : RightComodule k C M) (φ : Module.Dual k M) (f : Hopf.Dual k C)
    (m : M) : hitL f (P.matrixElement φ m) = P.matrixElement φ (act P f m) :=
  eq_of_apply_eq fun g => by
    rw [apply_hitL, apply_matrixElement, apply_matrixElement, map_mul, Module.End.mul_apply]

/-- A nonzero subspace that both actions keep contains a simple subcoalgebra. -/
theorem exists_isSimpleSubcoalgebra_le {K : Submodule k C} (hK : IsStable K) (h0 : K ≠ ⊥) :
    ∃ E ≤ K, E.IsSimpleSubcoalgebra := by
  obtain ⟨x, hxK, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨D, hD, hfin, hxD⟩ := SimpleCoalgebra.exists_finiteDimensional_isSubcoalgebra (k := k) x
  have hst : IsStable (D ⊓ K) := fun f y hy =>
    ⟨⟨(isStable_of_isSubcoalgebra hD f y hy.1).1, (hK f y hy.2).1⟩,
      ⟨(isStable_of_isSubcoalgebra hD f y hy.1).2, (hK f y hy.2).2⟩⟩
  have hex : ∃ n : ℕ, ∃ E ≤ D ⊓ K, IsStable E ∧ E ≠ ⊥ ∧ Module.finrank k E = n :=
    ⟨_, _, le_rfl, hst, fun h => hx ((Submodule.mem_bot k).1 (h ▸ ⟨hxD, hxK⟩)), rfl⟩
  classical
  obtain ⟨E, hE, hEs, hE0, hn⟩ := Nat.find_spec hex
  refine ⟨E, hE.trans inf_le_right, isSubcoalgebra_of_isStable hEs, hE0, fun F hF hFs => ?_⟩
  refine or_iff_not_imp_left.2 fun hF0 => ?_
  have : FiniteDimensional k E := Submodule.finiteDimensional_of_le (hE.trans inf_le_left)
  refine Submodule.eq_of_le_of_finrank_le hF (hn ▸ Nat.find_min' hex
    ⟨F, hF.trans hE, isStable_of_isSubcoalgebra hFs, hF0, rfl⟩)

/-- In a pointed coalgebra the simple comodules are one-dimensional. -/
theorem finrank_eq_one (hC : Coalgebra.IsPointed k C) {P : RightComodule k C M}
    (hP : IsSimple P) : Module.finrank k M = 1 := by
  let : Module (Hopf.Dual k C) M := Module.compHom M (act P).toRingHom
  let : Module (Hopf.Dual k C) C :=
    Module.compHom C (act (RightComodule.self k C)).toRingHom
  have hC' (f : Hopf.Dual k C) (x : C) : f • x = hitL f x := rfl
  have : IsScalarTower k (Hopf.Dual k C) M := ⟨fun c f m =>
    LinearMap.congr_fun (map_smul (act P) c f) m⟩
  have : IsScalarTower k (Hopf.Dual k C) C := ⟨fun c f m =>
    LinearMap.congr_fun (map_smul (act (RightComodule.self k C)) c f) m⟩
  have hn := hP.nontrivial
  have hs : IsSimpleModule (Hopf.Dual k C) M := (isSimpleModule_iff _ _).2
    ⟨fun N => by
      have := hP.eq_bot_or_top (N.restrictScalars k) (isStable_iff.2 fun f m hm => N.smul_mem f hm)
      rwa [Submodule.restrictScalars_eq_bot_iff, Submodule.restrictScalars_eq_top_iff] at this⟩
  -- the matrix elements of `M` lie in the sum `K` of the subcomodules isomorphic to `M`
  let Φ (φ : Module.Dual k M) : M →ₗ[Hopf.Dual k C] C :=
    { toFun := P.matrixElement φ
      map_add' := fun x y => by simp only [RightComodule.matrixElement, map_add]
      map_smul' := fun f m => (hitL_matrixElement P φ f m).symm }
  let K : Submodule (Hopf.Dual k C) C := isotypicComponent (Hopf.Dual k C) C M
  have hK : IsStable (K.restrictScalars k) := fun f x hx => by
    let h : C →ₗ[Hopf.Dual k C] C :=
      { toFun := hitR f
        map_add' := map_add _
        map_smul' := fun g y => hitR_hitL f g y }
    exact ⟨K.smul_mem f hx, LinearMap.le_comap_isotypicComponent M h hx⟩
  have hK0 : K.restrictScalars k ≠ ⊥ := fun h0 => by
    obtain ⟨m, hm⟩ := exists_ne (0 : M)
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k hm
    have hne : Φ φ m ≠ 0 := fun h => hφ (by
      have := apply_matrixElement P φ 1 m
      rwa [map_one, Module.End.one_apply, show P.matrixElement φ m = 0 from h, map_zero,
        eq_comm] at this)
    have hinj : Function.Injective (Φ φ) :=
      (Φ φ).injective_or_eq_zero.resolve_right fun h => hne (by rw [h]; rfl)
    have hle : LinearMap.range (Φ φ) ≤ K := le_sSup ⟨(LinearEquiv.ofInjective _ hinj).symm⟩
    exact hne ((Submodule.mem_bot k).1 (h0 ▸ hle (LinearMap.mem_range_self _ m)))
  -- it contains a simple subcoalgebra, and that a simple subcomodule `N`
  obtain ⟨E, hEK, hE⟩ := exists_isSimpleSubcoalgebra_le hK hK0
  let F : Submodule (Hopf.Dual k C) C :=
    { E with smul_mem' := fun f x hx => (isStable_of_isSubcoalgebra hE.isSubcoalgebra f x hx).1 }
  have hF : IsSemisimpleModule (Hopf.Dual k C) F := IsSemisimpleModule.of_injective
    (Submodule.inclusion (show F ≤ K from hEK)) (Submodule.inclusion_injective _)
  have hF0 : Nontrivial F := (Submodule.nontrivial_iff_ne_bot (p := E)).2 hE.ne_bot
  obtain ⟨N', hN'⟩ := IsSemisimpleModule.exists_simple_submodule (Hopf.Dual k C) F
  let N := N'.map F.subtype
  have hN : IsSimpleModule (Hopf.Dual k C) N :=
    IsSimpleModule.congr (N'.equivMapOfInjective _ F.subtype_injective).symm
  have hNF : N ≤ F := Submodule.map_subtype_le _ _
  -- `N` is isomorphic to `M` and to the line of a group-like element
  obtain ⟨e⟩ := isIsotypicOfType_submodule_iff.1
    (IsIsotypicOfType.isotypicComponent (Hopf.Dual k C) C M) N (hNF.trans hEK)
  let S : Set (Submodule (Hopf.Dual k C) C) :=
    {L | ∃ g, IsGroupLikeElem k g ∧ L.restrictScalars k = k ∙ g}
  have hS : ∀ L : S, IsSimpleModule (Hopf.Dual k C) L := by
    rintro ⟨L, g, hg, hL⟩
    have ha := nonzero_span_atom g hg.ne_zero (K := k)
    rw [← hL] at ha
    have hb (W : Submodule (Hopf.Dual k C) C) :=
      Submodule.restrictScalars_eq_bot_iff k (Hopf.Dual k C) C (p := W)
    exact isSimpleModule_iff_isAtom.2 ⟨fun h => ha.1 ((hb L).2 h), fun W hW =>
      (hb W).1 (ha.2 (W.restrictScalars k) hW)⟩
  have hle : N ≤ sSup S := by
    have hG : Submodule.span k {g : C | IsGroupLikeElem k g} ≤ (sSup S).restrictScalars k :=
      Submodule.span_le.2 fun g hg => by
        let L : Submodule (Hopf.Dual k C) C :=
          { k ∙ g with
            smul_mem' := fun f x hx => by
              obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
              refine Submodule.mem_span_singleton.2 ⟨c * f g, ?_⟩
              rw [hC', map_smul, hitL, LinearMap.comp_apply, LinearMap.comp_apply,
                hg.comul_eq_tmul_self]
              simp [mul_smul] }
        exact le_sSup (show L ∈ S from ⟨g, hg, rfl⟩) (Submodule.mem_span_singleton_self g)
    exact fun x hx => hG (hC ▸
      (le_iSup₂ (f := fun (D : Submodule k C) (_ : D.IsSimpleSubcoalgebra) => D) E hE) (hNF hx))
  obtain ⟨L, ⟨g, hg, hL⟩, ⟨e'⟩⟩ := N.linearEquiv_of_le_sSup _ hle
  have h1 := (e.symm.trans e').restrictScalars k
  have h2 : Module.finrank k (L.restrictScalars k) = 1 := by
    rw [hL]
    exact finrank_span_singleton hg.ne_zero
  exact h1.finrank_eq.trans h2

/-- A subcomodule is a comodule. -/
theorem exists_restrict (P : RightComodule k C M) {N : Submodule k M} (hN : P.IsStable N) :
    ∃ Q : RightComodule k C N, ∀ n, N.subtype.rTensor C (Q.coact n) = P.coact n := by
  have hi := Module.Flat.rTensor_preserves_injective_linearMap (M := C) _ N.injective_subtype
  choose q hq using fun n : N => hN n n.2
  let c : N →ₗ[k] N ⊗[k] C :=
    { toFun := q
      map_add' := fun x y => hi (by rw [map_add, hq, hq, hq, Submodule.coe_add, map_add])
      map_smul' := fun a x => hi (by
        rw [map_smul, hq, hq, Submodule.coe_smul, map_smul, RingHom.id_apply]) }
  have hc : N.subtype.rTensor C ∘ₗ c = P.coact ∘ₗ N.subtype := LinearMap.ext hq
  refine ⟨⟨c, LinearMap.ext fun n => ?_, LinearMap.ext fun n => ?_⟩, hq⟩
  · refine Module.Flat.rTensor_preserves_injective_linearMap (M := C ⊗[k] C) _
      N.injective_subtype ?_
    have h1 (z : (N ⊗[k] C) ⊗[k] C) : N.subtype.rTensor (C ⊗[k] C) (TensorProduct.assoc k N C C z) =
        TensorProduct.assoc k M C C ((N.subtype.rTensor C).rTensor C z) :=
      LinearMap.congr_fun (TensorProduct.ext_threefold (fun _ _ _ => rfl) :
        N.subtype.rTensor (C ⊗[k] C) ∘ₗ (TensorProduct.assoc k N C C).toLinearMap =
          (TensorProduct.assoc k M C C).toLinearMap ∘ₗ (N.subtype.rTensor C).rTensor C) z
    have h2 (z : N ⊗[k] C) : N.subtype.rTensor (C ⊗[k] C) (comul.lTensor N z) =
        comul.lTensor M (N.subtype.rTensor C z) := by
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
        LinearMap.lTensor_comp_rTensor]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [h1, h2, ← LinearMap.rTensor_comp_apply, hc, LinearMap.rTensor_comp_apply]
    exact (congrArg _ (congrArg _ (hq n))).trans ((P.assoc_rTensor_coact n).trans
      (congrArg _ (hq n).symm))
  · refine Subtype.ext ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [← Submodule.subtype_apply, ← RightComodule.rid_lTensor_rTensor]
    exact (congrArg _ (congrArg _ (hq n))).trans (P.rid_lTensor_counit_coact n)

/-- The line of a group-like element is a simple subcoalgebra. -/
theorem isSimpleSubcoalgebra_span {g : C} (hg : IsGroupLikeElem k g) :
    (k ∙ g).IsSimpleSubcoalgebra where
  isSubcoalgebra x hx := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [map_smul, hg.comul_eq_tmul_self]
    exact Submodule.smul_mem _ _ (Submodule.apply_mem_map₂ _
      (Submodule.mem_span_singleton_self g) (Submodule.mem_span_singleton_self g))
  ne_bot := (nonzero_span_atom g hg.ne_zero).1
  eq_bot_or_eq E hE _ := (nonzero_span_atom g hg.ne_zero).le_iff.1 hE

/-- If the coaction takes `v ≠ 0` to `v ⊗ c`, then `c` is group-like and `v` is a multiple of it. -/
theorem isGroupLikeElem_of_comul {v c : C} (hv : v ≠ 0) (h : comul (R := k) v = v ⊗ₜ c) :
    IsGroupLikeElem k c ∧ v = counit (R := k) v • c := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one k hv
  have h1 := Coalgebra.coassoc_apply (R := k) v
  have h2 := Coalgebra.lTensor_counit_comul (R := k) v
  have h3 := Coalgebra.rTensor_counit_comul (R := k) v
  rw [h, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, h, TensorProduct.assoc_tmul] at h1
  rw [h, LinearMap.lTensor_tmul] at h2
  rw [h, LinearMap.rTensor_tmul] at h3
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have := congrArg (fun t => φ (TensorProduct.rid k C t)) h2
    simpa [hφ] using this
  · have := congrArg (fun t => TensorProduct.lid k _ (φ.rTensor (C ⊗[k] C) t)) h1
    simpa [hφ] using this.symm
  · have := congrArg (TensorProduct.lid k C) h3
    simpa using this.symm

/-- A nonzero subcomodule of finite dimension of a comodule contains a simple comodule. -/
theorem exists_isSimple (P : RightComodule k C M) {W : Submodule k M} [FiniteDimensional k W]
    (hW : P.IsStable W) (h0 : W ≠ ⊥) : ∃ N ≤ W, ∃ Q : RightComodule k C N, IsSimple Q ∧
      ∀ n, N.subtype.rTensor C (Q.coact n) = P.coact n := by
  have hex : ∃ n : ℕ, ∃ N ≤ W, P.IsStable N ∧ N ≠ ⊥ ∧ Module.finrank k N = n :=
    ⟨_, W, le_rfl, hW, h0, rfl⟩
  classical
  obtain ⟨N, hNW, hN, hN0, hn⟩ := Nat.find_spec hex
  have : FiniteDimensional k N := Submodule.finiteDimensional_of_le hNW
  obtain ⟨Q, hQ⟩ := exists_restrict P hN
  refine ⟨N, hNW, Q, ⟨(Submodule.nontrivial_iff_ne_bot).2 hN0, fun L hL => ?_⟩, hQ⟩
  refine or_iff_not_imp_left.2 fun hL0 => ?_
  have hst : P.IsStable (L.map N.subtype) := isStable_iff.2 fun f m hm => by
    obtain ⟨x, hx, rfl⟩ := hm
    refine ⟨act Q f x, isStable_iff.1 hL f x hx, ?_⟩
    rw [act_apply, act_apply, ← RightComodule.rid_lTensor_rTensor, hQ, Submodule.subtype_apply]
  have h1 := Nat.find_min' hex ⟨L.map N.subtype, (Submodule.map_subtype_le _ _).trans hNW, hst,
    fun h => hL0 (Submodule.map_injective_of_injective N.subtype_injective
      (h.trans (Submodule.map_bot _).symm)), rfl⟩
  rw [← hn, (L.equivMapOfInjective _ N.subtype_injective).symm.finrank_eq] at h1
  exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le L) h1)

/-- A coalgebra is pointed when its simple comodules are one-dimensional. -/
theorem isPointed_of_forall {C : Type u} [AddCommGroup C] [Module k C] [Coalgebra k C]
    (h : ∀ (M : Type u) [AddCommGroup M] [Module k M] (P : RightComodule k C M), IsSimple P →
      Module.finrank k M = 1) : Coalgebra.IsPointed k C := by
  refine le_antisymm (iSup₂_le fun E hE => ?_) (Submodule.span_le.2 fun g hg =>
    le_iSup₂ (f := fun (D : Submodule k C) (_ : D.IsSimpleSubcoalgebra) => D) _
      (isSimpleSubcoalgebra_span hg) (Submodule.mem_span_singleton_self g))
  have hst := isStable_of_isSubcoalgebra hE.isSubcoalgebra
  obtain ⟨x, hxE, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hE.ne_bot
  obtain ⟨D, hD, hfin, hxD⟩ := SimpleCoalgebra.exists_finiteDimensional_isSubcoalgebra (k := k) x
  let W := D ⊓ E
  have hW : (RightComodule.self k C).IsStable W := isStable_iff.2 fun f y hy =>
    ⟨(isStable_of_isSubcoalgebra hD f y hy.1).1, (hst f y hy.2).1⟩
  obtain ⟨N, hNW, Q, hQ, hres⟩ := exists_isSimple (RightComodule.self k C) hW
    fun h => hx ((Submodule.mem_bot k).1 (h ▸ ⟨hxD, hxE⟩))
  obtain ⟨v, hv, hspan⟩ := finrank_eq_one_iff'.1 (h N Q hQ)
  have hten (t : N ⊗[k] C) : ∃ c, t = v ⊗ₜ c := by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, (tmul_zero _ _).symm⟩
    | tmul n c =>
      obtain ⟨a, rfl⟩ := hspan n
      exact ⟨a • c, by rw [smul_tmul]⟩
    | add s t hs ht =>
      obtain ⟨a, rfl⟩ := hs
      obtain ⟨b, rfl⟩ := ht
      exact ⟨a + b, (tmul_add _ _ _).symm⟩
  obtain ⟨c, hc⟩ := hten (Q.coact v)
  have hΔ : comul (R := k) (v : C) = (v : C) ⊗ₜ c := by
    have := hres v
    rw [hc] at this
    exact this.symm
  have hv0 : (v : C) ≠ 0 := fun h0 => hv (Subtype.ext h0)
  obtain ⟨hg, hvc⟩ := isGroupLikeElem_of_comul hv0 hΔ
  have hcE : c ∈ E := (Submodule.smul_mem_iff E fun h0 => hv0 (by rw [hvc, h0, zero_smul])).1
    (hvc ▸ (hNW v.2).2)
  have hline := isSimpleSubcoalgebra_span hg
  rw [← (hE.eq_bot_or_eq _ ((Submodule.span_singleton_le_iff_mem _ _).2 hcE)
    hline.isSubcoalgebra).resolve_left hline.ne_bot]
  exact Submodule.span_mono (Set.singleton_subset_iff.2 hg)

section Left

omit [Coalgebra k C] in
/-- The reversal `a ⊗ (b ⊗ m) ↦ m ⊗ (b ⊗ a)`. -/
def reversal : C ⊗[k] (C ⊗[k] M) ≃ₗ[k] M ⊗[k] (C ⊗[k] C) :=
  (TensorProduct.assoc k C C M).symm ≪≫ₗ TensorProduct.comm k (C ⊗[k] C) M ≪≫ₗ
    TensorProduct.congr (LinearEquiv.refl k M) (TensorProduct.comm k C C)

omit [Coalgebra k C] in
/-- Coassociativity of a left coaction `c`, one side: the coaction that `c` becomes by an exchange
of the factors, applied twice, is `c` applied twice, with the factors reversed. -/
theorem assoc_comm (c : M →ₗ[k] C ⊗[k] M) :
    (TensorProduct.assoc k M C C).toLinearMap ∘ₗ
      ((TensorProduct.comm k C M).toLinearMap ∘ₗ c).rTensor C ∘ₗ
        (TensorProduct.comm k C M).toLinearMap ∘ₗ c =
      reversal.toLinearMap ∘ₗ c.lTensor C ∘ₗ c := by
  have h : (TensorProduct.assoc k M C C).toLinearMap ∘ₗ
      ((TensorProduct.comm k C M).toLinearMap ∘ₗ c).rTensor C ∘ₗ
        (TensorProduct.comm k C M).toLinearMap = reversal.toLinearMap ∘ₗ c.lTensor C := by
    ext a m
    simp only [TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
        LinearMap.coe_restrictScalars, LinearMap.comp_apply, LinearEquiv.coe_coe,
        TensorProduct.comm_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
    induction c m using TensorProduct.induction_on with
    | zero => simp
    | tmul b n => rfl
    | add x y hx hy => simp only [map_add, add_tmul, tmul_add, hx, hy]
  exact LinearMap.ext fun m => LinearMap.congr_fun h (c m)

omit [Coalgebra k C] in
/-- The other side: the reversed coproduct after an exchange of the factors is the coproduct, with
the factors reversed. -/
theorem lTensor_comm (d : C →ₗ[k] C ⊗[k] C) :
    ((TensorProduct.comm k C C).toLinearMap ∘ₗ d).lTensor M ∘ₗ
      (TensorProduct.comm k C M).toLinearMap =
    reversal.toLinearMap ∘ₗ (TensorProduct.assoc k C C M).toLinearMap ∘ₗ d.rTensor M := by
  ext a m
  simp only [TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
    LinearMap.coe_restrictScalars, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.comm_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
  induction d a using TensorProduct.induction_on with
  | zero => simp
  | tmul b n => rfl
  | add x y hx hy => simp only [map_add, add_tmul, tmul_add, hx, hy]

omit [Coalgebra k C] in
/-- The counit on the right after an exchange of the factors is the counit on the left. -/
theorem rid_comm (e : C →ₗ[k] k) :
    (TensorProduct.rid k M).toLinearMap ∘ₗ e.lTensor M ∘ₗ
      (TensorProduct.comm k C M).toLinearMap =
    (TensorProduct.lid k M).toLinearMap ∘ₗ e.rTensor M := by
  ext a m
  simp

/-- A left comodule is a right comodule over the coalgebra with the reversed coproduct. -/
def ofLeft (Q : LeftComodule k C M) : @RightComodule k C M _ _ _ (Hopf.copCoalgebra k C) _ _ :=
  @RightComodule.mk k C M _ _ _ (Hopf.copCoalgebra k C) _ _
    ((TensorProduct.comm k C M).toLinearMap ∘ₗ Q.coact)
    ((assoc_comm Q.coact).trans (by
      rw [← Q.coassoc]
      exact LinearMap.ext fun m => (LinearMap.congr_fun (lTensor_comm comul) (Q.coact m)).symm))
    (by
      have h := rid_comm (M := M) (counit (R := k) (A := C))
      exact LinearMap.ext fun m => (LinearMap.congr_fun h (Q.coact m)).trans
        (LinearMap.congr_fun Q.counit_coact m))

/-- Every right comodule over the coalgebra with the reversed coproduct arises from a left one. -/
theorem exists_ofLeft (P : @RightComodule k C M _ _ _ (Hopf.copCoalgebra k C) _ _) :
    ∃ Q : LeftComodule k C M, ofLeft Q = P := by
  obtain ⟨c, h1, h2⟩ := P
  obtain ⟨d, rfl⟩ : ∃ d : M →ₗ[k] C ⊗[k] M, (TensorProduct.comm k C M).toLinearMap ∘ₗ d = c :=
    ⟨(TensorProduct.comm k C M).symm.toLinearMap ∘ₗ c, by ext; simp⟩
  refine ⟨⟨d, ?_, ?_⟩, rfl⟩
  · refine LinearMap.ext fun m => reversal.injective ?_
    exact (LinearMap.congr_fun (lTensor_comm comul) (d m)).symm.trans
      ((LinearMap.congr_fun h1 m).symm.trans (LinearMap.congr_fun (assoc_comm d) m))
  · exact LinearMap.ext fun m => (LinearMap.congr_fun (rid_comm counit) (d m)).symm.trans
      (LinearMap.congr_fun h2 m)

/-- A left comodule is simple: it is not zero, and no subspace but zero and the whole is a
subcomodule. -/
structure IsSimpleLeft (Q : LeftComodule k C M) : Prop where
  nontrivial : Nontrivial M
  eq_bot_or_top : ∀ N : Submodule k M,
    (∀ m ∈ N, Q.coact m ∈ LinearMap.range (N.subtype.lTensor C)) → N = ⊥ ∨ N = ⊤

omit [Coalgebra k C] in
/-- A tensor in `C ⊗ M` lies in `C ⊗ N` exactly if the exchanged tensor lies in `N ⊗ C`. -/
theorem comm_mem_range {N : Submodule k M} {t : C ⊗[k] M} :
    TensorProduct.comm k C M t ∈ LinearMap.range (N.subtype.rTensor C) ↔
      t ∈ LinearMap.range (N.subtype.lTensor C) := by
  have h (y : N ⊗[k] C) : (TensorProduct.comm k C M).symm (N.subtype.rTensor C y) =
      N.subtype.lTensor C (TensorProduct.comm k N C y) := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul n c => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  refine ⟨fun ⟨y, hy⟩ => ⟨TensorProduct.comm k N C y, ?_⟩, fun ⟨y, hy⟩ =>
    ⟨(TensorProduct.comm k N C).symm y, ?_⟩⟩
  · rw [← h, hy, LinearEquiv.symm_apply_apply]
  · rw [← LinearEquiv.symm_apply_eq, h, LinearEquiv.apply_symm_apply, hy]

/-- A left comodule is simple exactly if the right comodule which it gives is simple. -/
theorem isSimple_ofLeft {Q : LeftComodule k C M} :
    @IsSimple k C M _ _ _ (Hopf.copCoalgebra k C) _ _ (ofLeft Q) ↔ IsSimpleLeft Q :=
  have h (N : Submodule k M) :
      @RightComodule.IsStable k C M _ _ _ (Hopf.copCoalgebra k C) _ _ (ofLeft Q) N ↔
        ∀ m ∈ N, Q.coact m ∈ LinearMap.range (N.subtype.lTensor C) :=
    forall₂_congr fun _ _ => comm_mem_range
  ⟨fun hs => ⟨@IsSimple.nontrivial k C M _ _ _ (Hopf.copCoalgebra k C) _ _ _ hs, fun N hN =>
      @IsSimple.eq_bot_or_top k C M _ _ _ (Hopf.copCoalgebra k C) _ _ _ hs N ((h N).2 hN)⟩,
    fun hs => @IsSimple.mk k C M _ _ _ (Hopf.copCoalgebra k C) _ _ _ hs.nontrivial
      fun N hN => hs.eq_bot_or_top N ((h N).1 hN)⟩

/-- The coalgebra with the reversed coproduct has the same subcoalgebras. -/
theorem isSubcoalgebra_copCoalgebra {D : Submodule k C} :
    @Submodule.IsSubcoalgebra k C _ _ _ (Hopf.copCoalgebra k C) D ↔ D.IsSubcoalgebra := by
  have h {t : C ⊗[k] C} (ht : t ∈ Submodule.map₂ (TensorProduct.mk k C C) D D) :
      TensorProduct.comm k C C t ∈ Submodule.map₂ (TensorProduct.mk k C C) D D :=
    (Submodule.map₂_le (p := D) (q := D) (r := (Submodule.map₂ (TensorProduct.mk k C C) D D).comap
      (TensorProduct.comm k C C).toLinearMap)).2
        (fun x hx y hy => Submodule.apply_mem_map₂ _ hy hx) ht
  exact forall₂_congr fun x _ => ⟨fun hx =>
    (TensorProduct.comm k C C).symm_apply_apply (comul (R := k) x) ▸ h hx, h⟩

/-- The coalgebra with the reversed coproduct is pointed exactly if the coalgebra is. -/
theorem isPointed_copCoalgebra :
    @Coalgebra.IsPointed k C _ _ _ (Hopf.copCoalgebra k C) ↔ Coalgebra.IsPointed k C := by
  have h (D : Submodule k C) : @Submodule.IsSimpleSubcoalgebra k C _ _ _ (Hopf.copCoalgebra k C) D ↔
      D.IsSimpleSubcoalgebra :=
    ⟨fun hD => ⟨isSubcoalgebra_copCoalgebra.1 (@Submodule.IsSimpleSubcoalgebra.isSubcoalgebra
        k C _ _ _ (Hopf.copCoalgebra k C) D hD),
      @Submodule.IsSimpleSubcoalgebra.ne_bot k C _ _ _ (Hopf.copCoalgebra k C) D hD,
      fun E hE hEs => @Submodule.IsSimpleSubcoalgebra.eq_bot_or_eq k C _ _ _
        (Hopf.copCoalgebra k C) D hD E hE (isSubcoalgebra_copCoalgebra.2 hEs)⟩,
    fun hD => @Submodule.IsSimpleSubcoalgebra.mk k C _ _ _ (Hopf.copCoalgebra k C) D
      (isSubcoalgebra_copCoalgebra.2 hD.isSubcoalgebra) hD.ne_bot
      fun E hE hEs => hD.eq_bot_or_eq E hE (isSubcoalgebra_copCoalgebra.1 hEs)⟩
  have hg (g : C) : @IsGroupLikeElem k C _ _ _ (Hopf.copCoalgebra k C) g ↔
      IsGroupLikeElem k g := by
    have e : TensorProduct.comm k C C (comul (R := k) g) = g ⊗ₜ g ↔ comul (R := k) g = g ⊗ₜ g :=
      ⟨fun h => (TensorProduct.comm k C C).injective h, fun h => by rw [h]; rfl⟩
    exact (@isGroupLikeElem_iff k C _ _ _ (Hopf.copCoalgebra k C) g).trans
      ((and_congr_right fun _ => e).trans (isGroupLikeElem_iff k g).symm)
  have h1 : @Coalgebra.coradical k C _ _ _ (Hopf.copCoalgebra k C) = coradical k C :=
    iSup_congr fun D => iSup_congr_Prop (h D) fun _ => rfl
  have h2 : {g : C | @IsGroupLikeElem k C _ _ _ (Hopf.copCoalgebra k C) g} =
      {g | IsGroupLikeElem k g} := Set.ext hg
  exact Eq.congr h1 (congrArg (Submodule.span k) h2)

end Left

section Hopf

variable {A : Type u} [Ring A] [HopfAlgebra k A]

/-- **Pointed Hopf algebras and right comodules.** A Hopf algebra is pointed exactly when all its
simple right comodules are one-dimensional. -/
theorem isPointed_iff_right : HopfAlgebra.IsPointed k A ↔
    ∀ (M : Type u) [AddCommGroup M] [Module k M] (P : RightComodule k A M), IsSimple P →
      Module.finrank k M = 1 :=
  ⟨fun h _ _ _ _ hP => finrank_eq_one h hP, isPointed_of_forall⟩

/-- **Pointed Hopf algebras and left comodules.** A Hopf algebra is pointed exactly when all its
simple left comodules are one-dimensional. -/
theorem isPointed_iff_left : HopfAlgebra.IsPointed k A ↔
    ∀ (M : Type u) [AddCommGroup M] [Module k M] (Q : LeftComodule k A M), IsSimpleLeft Q →
      Module.finrank k M = 1 := by
  refine ⟨fun h M _ _ Q hQ => ?_, fun h => isPointed_copCoalgebra.1 ?_⟩
  · exact @finrank_eq_one k A M _ _ _ (Hopf.copCoalgebra k A) _ _ (isPointed_copCoalgebra.2 h) _
      (isSimple_ofLeft.2 hQ)
  · refine @isPointed_of_forall k _ A _ _ (Hopf.copCoalgebra k A) fun M _ _ P hP => ?_
    obtain ⟨Q, rfl⟩ := exists_ofLeft P
    exact h M Q (isSimple_ofLeft.1 hP)

end Hopf

end Checks.PointedComodules
