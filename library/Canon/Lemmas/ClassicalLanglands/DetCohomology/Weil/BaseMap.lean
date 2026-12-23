import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Triple
import Mathlib.Algebra.Algebra.Tower
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-!
# Maps of modules over a change of base

A map to a change of base of the sections on the overlap carries the sections on a chart to
sections spanning those of the target chart. When the sections on a chart are a direct summand on
the overlap, the chart is then a change of base as well.

## Main statements

* `DetCohomology.Weil.Spans.isBaseChange_restrict`, `DetCohomology.Weil.Spans.span_image2`,
  `DetCohomology.Weil.Spans.span_alternating`.
-/

universe u

namespace DetCohomology.Weil

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {P P' : Type u} [CommRing P] [Algebra R P] [CommRing P'] [Algebra S P'] [Algebra R P']
  [IsScalarTower R S P']

instance Obj.isScalarTower_base (M : Obj P') : IsScalarTower R S M.carrier :=
  IsScalarTower.of_algebraMap_smul fun r m ↦ by
    rw [← IsScalarTower.algebraMap_smul P' (algebraMap R S r) m,
      ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_smul]

/-- A map of modules on the overlap over a change of base. -/
structure BaseMap (S : Type u) [CommRing S] [Algebra R S] [Algebra S P'] [IsScalarTower R S P']
    (φ : P →ₐ[R] P') (M : Obj P) (M' : Obj P') where
  /-- The map. -/
  toLin : M.carrier →ₗ[R] M'.carrier
  map_smul : ∀ (p : P) m, toLin (p • m) = φ p • toLin m
  isBaseChange : IsBaseChange S toLin

/-- A map carries `U` to elements spanning `U'` over the new base. -/
structure Spans (S : Type u) [CommRing S] {M M' : Type u} [AddCommGroup M'] [Module S M']
    (j : M → M') (U : Set M) (U' : Set M') : Prop where
  mapsTo : ∀ x ∈ U, j x ∈ U'
  mem_span : ∀ y ∈ U', y ∈ Submodule.span S (j '' U)

namespace Spans

section

variable {M M' : Type u} [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M'] [Module S M']
  [IsScalarTower R S M']

/-- The map of sections on a chart. -/
def restrict {j : M →ₗ[R] M'} {U : Submodule R M} {U' : Submodule S M'} (h : Spans S j U U') :
    U →ₗ[R] U' where
  toFun x := ⟨j x, h.mapsTo _ x.2⟩
  map_add' _ _ := Subtype.ext (map_add j _ _)
  map_smul' _ _ := Subtype.ext (map_smul j _ _)

/-- A direct summand spanning a chart is a change of base. -/
theorem isBaseChange_restrict {j : M →ₗ[R] M'} (hj : IsBaseChange S j) {U : Submodule R M}
    {U' : Submodule S M'} (h : Spans S j U U') {T : M →ₗ[R] M} (hT : ∀ x, T x ∈ U)
    (hT' : ∀ x ∈ U, T x = x) :
    IsBaseChange S h.restrict := by
  let r : M →ₗ[R] TensorProduct R S U :=
    (TensorProduct.mk R S U 1).comp (T.codRestrict U hT)
  let s : U' →ₗ[S] TensorProduct R S U := (hj.lift r).comp U'.subtype
  let i : TensorProduct R S U →ₗ[S] U' := TensorProduct.AlgebraTensorModule.lift
    (LinearMap.toSpanSingleton S _ h.restrict)
  have hsi : ∀ x : U, s ⟨j x, h.mapsTo _ x.2⟩ = 1 ⊗ₜ x := fun x ↦ by
    show hj.lift r (j x) = _
    rw [hj.lift_eq]
    exact congrArg (fun y ↦ (1 : S) ⊗ₜ y) (Subtype.ext (hT' _ x.2))
  have hi : ∀ x : U, i (1 ⊗ₜ x) = ⟨j x, h.mapsTo _ x.2⟩ := fun x ↦ by simp [i, restrict]
  refine IsBaseChange.of_equiv (LinearEquiv.ofLinearMap i s ?_ ?_) fun x ↦ hi x
  · have key : ∀ y ∈ Submodule.span S (j '' U), ∀ hy : y ∈ U', i (s ⟨y, hy⟩) = ⟨y, hy⟩ := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨x, hx, rfl⟩ := hy
        intro hy'
        rw [show (⟨j x, hy'⟩ : U') = ⟨j (⟨x, hx⟩ : U), h.mapsTo _ hx⟩ from rfl, hsi, hi]
      | zero => intro hy; rw [show (⟨0, hy⟩ : U') = 0 from rfl, map_zero, map_zero]
      | add a b ha hb iha ihb =>
        intro hy
        have hmem : ∀ z ∈ Submodule.span S (j '' U), z ∈ U' := fun z hz ↦
          Submodule.span_le.2 (fun w hw ↦ by obtain ⟨x, hx, rfl⟩ := hw; exact h.mapsTo x hx) hz
        rw [show (⟨a + b, hy⟩ : U') = ⟨a, hmem a ha⟩ + ⟨b, hmem b hb⟩ from rfl, map_add, map_add,
          iha, ihb]
      | smul c a ha iha =>
        intro hy
        have hmem : a ∈ U' := Submodule.span_le.2 (fun w hw ↦ by obtain ⟨x, hx, rfl⟩ := hw; exact h.mapsTo x hx) ha
        rw [show (⟨c • a, hy⟩ : U') = c • ⟨a, hmem⟩ from rfl, map_smul, map_smul, iha]
    exact LinearMap.ext fun y ↦ key y.1 (h.mem_span _ y.2) y.2
  · refine TensorProduct.AlgebraTensorModule.curry_injective (LinearMap.ext fun c ↦
      LinearMap.ext fun x ↦ ?_)
    simp only [TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
      LinearMap.restrictScalars_apply, LinearMap.comp_apply, LinearMap.id_apply]
    rw [← mul_one c, ← smul_eq_mul, ← TensorProduct.smul_tmul', LinearMap.comp_apply,
      map_smul, hi]
    exact (map_smul s c _).trans (by rw [hsi])

end

variable {φ : P →ₐ[R] P'} {A : Subalgebra R P} {A' : Subalgebra S P'}

omit [Algebra R S] [IsScalarTower R S P'] in
theorem smul_mem {M : Obj P} {M' : Obj P'} {j : M.carrier →ₗ[R] M'.carrier}
    (hj : ∀ (p : P) m, j (p • m) = φ p • j m) (hA : Spans S φ (A : Set P) (A' : Set P'))
    (U : Submodule A M.carrier) {a : P'} (ha : a ∈ A') {x : M'.carrier}
    (hx : x ∈ Submodule.span S (j '' U)) : a • x ∈ Submodule.span S (j '' U) := by
  have ha' := hA.mem_span a ha
  clear ha
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    induction ha' using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨p, hp, rfl⟩ := ha
      rw [← hj]
      exact Submodule.subset_span ⟨_, U.smul_mem ⟨p, hp⟩ hu, rfl⟩
    | zero => simp
    | add a b _ _ ha hb => rw [add_smul]; exact add_mem ha hb
    | smul c a _ ha => rw [smul_assoc]; exact Submodule.smul_mem _ c ha
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ c hx

theorem mem_of_mem_span {M : Type u} {M' : Obj P'} {j : M → M'.carrier} {U : Set M}
    {U' : Submodule A' M'.carrier} (h : ∀ x ∈ U, j x ∈ U') {y : M'.carrier}
    (hy : y ∈ Submodule.span S (j '' U)) : y ∈ U' :=
  (Submodule.span_le (p := U'.restrictScalars S)).2 (fun z hz ↦ by
    obtain ⟨x, hx, rfl⟩ := hz; exact h x hx) hy

omit [Algebra R S] [IsScalarTower R S P'] in
/-- Products of spanning sections span. -/
theorem span_image2 {M N O : Obj P} {M' N' O' : Obj P'} {f : M.carrier →ₗ[R] M'.carrier}
    {g : N.carrier →ₗ[R] N'.carrier} {h : O.carrier →ₗ[R] O'.carrier}
    (hh : ∀ (p : P) m, h (p • m) = φ p • h m) (hA : Spans S φ (A : Set P) (A' : Set P'))
    (β : M.carrier →ₗ[P] N.carrier →ₗ[P] O.carrier)
    (β' : M'.carrier →ₗ[P'] N'.carrier →ₗ[P'] O'.carrier)
    (hβ : ∀ m n, h (β m n) = β' (f m) (g n)) {U : Set M.carrier} {V : Set N.carrier}
    {U' : Set M'.carrier} {V' : Set N'.carrier} (hU : Spans S f U U') (hV : Spans S g V V') :
    Spans S h (Submodule.span A {x | ∃ v ∈ U, ∃ y ∈ V, β v y = x} : Set O.carrier)
      (Submodule.span A' {x | ∃ v ∈ U', ∃ y ∈ V', β' v y = x} : Set O'.carrier) where
  mapsTo x hx := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, hv, y, hy, rfl⟩ := hx
      exact Submodule.subset_span ⟨_, hU.mapsTo v hv, _, hV.mapsTo y hy, (hβ v y).symm⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx =>
      rw [Subalgebra.smul_def, hh]
      exact Submodule.smul_mem _ (⟨φ c, hA.mapsTo c c.2⟩ : A') hx
  mem_span x hx := by
    set W := Submodule.span A {x | ∃ v ∈ U, ∃ y ∈ V, β v y = x}
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, hv, y, hy, rfl⟩ := hx
      have hv' := hU.mem_span v hv
      have hy' := hV.mem_span y hy
      clear hv hy
      induction hv' using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨m, hm, rfl⟩ := hv
        induction hy' using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨n, hn, rfl⟩ := hy
          rw [← hβ]
          exact Submodule.subset_span ⟨_, Submodule.subset_span ⟨m, hm, n, hn, rfl⟩, rfl⟩
        | zero => simp
        | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
        | smul c a _ ha => rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ c ha
      | zero => simp
      | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply]; exact add_mem ha hb
      | smul c a _ ha =>
        rw [LinearMap.map_smul_of_tower, LinearMap.smul_apply]
        exact Submodule.smul_mem _ c ha
    | zero => simp
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul c x _ hx => exact smul_mem hh hA W c.2 hx

omit [Algebra R S] [IsScalarTower R S P'] in
/-- Products of wedges of spanning sections with spanning sections span. -/
theorem span_alternating {r : ℕ} {M K N O : Obj P} {M' K' N' O' : Obj P'}
    {f : M.carrier →ₗ[R] M'.carrier} {k : K.carrier →ₗ[R] K'.carrier}
    {g : N.carrier →ₗ[R] N'.carrier} {h : O.carrier →ₗ[R] O'.carrier}
    (hh : ∀ (p : P) m, h (p • m) = φ p • h m) (hA : Spans S φ (A : Set P) (A' : Set P'))
    (α : M.carrier [⋀^Fin r]→ₗ[P] K.carrier) (α' : M'.carrier [⋀^Fin r]→ₗ[P'] K'.carrier)
    (hα : ∀ v : Fin r → M.carrier, k (α v) = α' fun i ↦ f (v i))
    (γ : K.carrier →ₗ[P] N.carrier →ₗ[P] O.carrier)
    (γ' : K'.carrier →ₗ[P'] N'.carrier →ₗ[P'] O'.carrier)
    (hγ : ∀ m n, h (γ m n) = γ' (k m) (g n)) {U : Set M.carrier} {V : Set N.carrier}
    {U' : Set M'.carrier} {V' : Set N'.carrier} (hU : Spans S f U U') (hV : Spans S g V V') :
    Spans S h
      (Submodule.span A {x | ∃ v : Fin r → M.carrier, (∀ i, v i ∈ U) ∧ ∃ y ∈ V, γ (α v) y = x} :
        Set O.carrier)
      (Submodule.span A' {x | ∃ v : Fin r → M'.carrier, (∀ i, v i ∈ U') ∧
        ∃ y ∈ V', γ' (α' v) y = x} : Set O'.carrier) where
  mapsTo x hx := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, hv, y, hy, rfl⟩ := hx
      refine Submodule.subset_span ⟨_, fun i ↦ hU.mapsTo _ (hv i), _, hV.mapsTo y hy, ?_⟩
      rw [hγ, hα]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx =>
      rw [Subalgebra.smul_def, hh]
      exact Submodule.smul_mem _ (⟨φ c, hA.mapsTo c c.2⟩ : A') hx
  mem_span x hx := by
    classical
    set W := Submodule.span A
      {x | ∃ v : Fin r → M.carrier, (∀ i, v i ∈ U) ∧ ∃ y ∈ V, γ (α v) y = x}
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, hv, y, hy, rfl⟩ := hx
      suffices key : ∀ s : Finset (Fin r), ∀ v : Fin r → M'.carrier, (∀ i ∈ s, v i ∈ U') →
          (∀ i ∉ s, v i ∈ f '' U) → γ' (α' v) y ∈ Submodule.span S (h '' W) from
        key Finset.univ v (fun i _ ↦ hv i) (fun i hi ↦ absurd (Finset.mem_univ i) hi)
      intro s
      induction s using Finset.induction with
      | empty =>
        intro v _ hv
        choose m hm hmv using fun i ↦ hv i (Finset.notMem_empty i)
        have hy' := hV.mem_span y hy
        clear hy
        induction hy' using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨n, hn, rfl⟩ := hy
          rw [← funext hmv, ← hα, ← hγ]
          exact Submodule.subset_span ⟨_, Submodule.subset_span ⟨m, hm, n, hn, rfl⟩, rfl⟩
        | zero => simp
        | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
        | smul c a _ ha => rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ c ha
      | insert a s has ih =>
        intro v hv hv'
        have hva := hU.mem_span _ (hv a (Finset.mem_insert_self a s))
        suffices ∀ z ∈ Submodule.span S (f '' U),
            γ' (α' (Function.update v a z)) y ∈ Submodule.span S (h '' W) by
          simpa [Function.update_eq_self] using this _ hva
        intro z hz
        induction hz using Submodule.span_induction with
        | mem z hz =>
          refine ih _ (fun i hi ↦ ?_) fun i hi ↦ ?_
          · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi has)]
            exact hv i (Finset.mem_insert_of_mem hi)
          · rcases eq_or_ne i a with rfl | hia
            · rwa [Function.update_self]
            · rw [Function.update_of_ne hia]
              exact hv' i (by simp [hia, hi])
        | zero => simp [AlternatingMap.map_update_zero]
        | add b c _ _ hb hc =>
          rw [AlternatingMap.map_update_add, map_add, LinearMap.add_apply]
          exact add_mem hb hc
        | smul c b _ hb =>
          rw [← algebraMap_smul P' c b, AlternatingMap.map_update_smul, map_smul,
            LinearMap.smul_apply, algebraMap_smul]
          exact Submodule.smul_mem _ c hb
    | zero => simp
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul c x _ hx => exact smul_mem hh hA W c.2 hx

end Spans

end DetCohomology.Weil
