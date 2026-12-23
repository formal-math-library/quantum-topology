/-
Subquotients of free sheaves under isomorphisms of diagrams of graded rings.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Subquotient
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.IsoTransport.Basic

/-!
# Subquotients and transport

Along an isomorphism of diagrams and an injection of index sets, coordinates are forgotten one
way and filled with zeros the other way.  If the data correspond under these two maps, the sheaves
correspond under transport; this is kept by restriction to corresponding ideals, by pullback and
by tensor products.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.Map.IsReindexing.Corresponds`, with `restrictTo`,
  `pullback`, `tensor`
* `AlgebraicGeometry.GradedRingDiagram.Map.IsReindexing.Corresponds.toModuleIso`
-/

open CategoryTheory

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram.Map.IsReindexing

open Subquotient

variable {P Q P' Q' : Type} [Preorder P] [Preorder Q] [Preorder P'] [Preorder Q']
  {X : GradedRingDiagram P} {Y : GradedRingDiagram Q} {X' : GradedRingDiagram P'}
  {Y' : GradedRingDiagram Q'} {φ : Map X' X} (hφ : φ.IsReindexing) {χ : Map Y' Y}
  (hχ : χ.IsReindexing) {ι ι' κ κ' : Type} (e : ι' ↪ ι) (f : κ' ↪ κ)

variable (φ) in
/-- The coordinates in the smaller index set. -/
def forgetVec (U : P') (v : ι → X.ring (φ.base U)) : ι' → X'.ring U :=
  φ.app U ∘ v ∘ e

/-- Filling up with zeros. -/
def fillVec (U : P') (v : ι' → X'.ring U) : ι → X.ring (φ.base U) :=
  Function.extend e ((φ.appEquiv hφ.bijective_app U).symm ∘ v) 0

theorem fillVec_apply (U : P') (v : ι' → X'.ring U) (i : ι') :
    fillVec hφ e U v (e i) = (φ.appEquiv hφ.bijective_app U).symm (v i) :=
  e.injective.extend_apply _ _ i

theorem fillVec_of_notMem (U : P') (v : ι' → X'.ring U) {p : ι} (hp : ¬∃ i, e i = p) :
    fillVec hφ e U v p = 0 :=
  Function.extend_apply' _ _ p hp

theorem forgetVec_fillVec (U : P') (v : ι' → X'.ring U) :
    forgetVec φ e U (fillVec hφ e U v) = v :=
  funext fun i => (congrArg (φ.app U) (fillVec_apply hφ e U v i)).trans
    ((φ.appEquiv hφ.bijective_app U).apply_symm_apply (v i))

theorem forgetVec_zero (U : P') : forgetVec φ e U 0 = 0 :=
  funext fun _ => map_zero _

theorem forgetVec_add (U : P') (v w : ι → X.ring (φ.base U)) :
    forgetVec φ e U (v + w) = forgetVec φ e U v + forgetVec φ e U w :=
  funext fun _ => map_add _ _ _

theorem forgetVec_smul (U : P') (r : X.ring (φ.base U)) (v : ι → X.ring (φ.base U)) :
    forgetVec φ e U (r • v) = φ.app U r • forgetVec φ e U v :=
  funext fun _ => map_mul _ _ _

theorem fillVec_zero (U : P') : fillVec hφ e U 0 = 0 := funext fun p => by
  by_cases hp : ∃ i, e i = p
  · obtain ⟨i, rfl⟩ := hp
    exact (fillVec_apply hφ e U 0 i).trans (map_zero _)
  · exact fillVec_of_notMem hφ e U 0 hp

theorem fillVec_add (U : P') (v w : ι' → X'.ring U) :
    fillVec hφ e U (v + w) = fillVec hφ e U v + fillVec hφ e U w := funext fun p => by
  by_cases hp : ∃ i, e i = p
  · obtain ⟨i, rfl⟩ := hp
    simp only [Pi.add_apply, fillVec_apply, map_add]
  · simp only [Pi.add_apply, fillVec_of_notMem hφ e U _ hp, add_zero]

theorem fillVec_smul (U : P') (r : X'.ring U) (v : ι' → X'.ring U) :
    fillVec hφ e U (r • v) =
      (φ.appEquiv hφ.bijective_app U).symm r • fillVec hφ e U v := funext fun p => by
  by_cases hp : ∃ i, e i = p
  · obtain ⟨i, rfl⟩ := hp
    simp only [Pi.smul_apply, smul_eq_mul, fillVec_apply, map_mul]
  · simp only [Pi.smul_apply, smul_eq_mul, fillVec_of_notMem hφ e U _ hp, mul_zero]

/-- Data corresponding under an isomorphism of diagrams and an injection of indices. -/
structure Corresponds (S' : X'.Subquotient ι') (S : X.Subquotient ι) : Prop where
  exp_eq : ∀ i, S'.exp i = S.exp (e i)
  forget_num : ∀ U, ∀ v ∈ S.num (φ.base U), forgetVec φ e U v ∈ S'.num U
  forget_den : ∀ U, ∀ v ∈ S.den (φ.base U), forgetVec φ e U v ∈ S'.den U
  fill_num : ∀ U, ∀ v ∈ S'.num U, fillVec hφ e U v ∈ S.num (φ.base U)
  fill_den : ∀ U, ∀ v ∈ S'.den U, fillVec hφ e U v ∈ S.den (φ.base U)
  sub_fill_mem : ∀ U, ∀ v ∈ S.num (φ.base U),
    v - fillVec hφ e U (forgetVec φ e U v) ∈ S.den (φ.base U)

variable {hφ e f} {S' : X'.Subquotient ι'} {S : X.Subquotient ι}

namespace Corresponds

/-- Restrictions to corresponding ideals correspond. -/
theorem restrictTo (h : hφ.Corresponds e S' S) {I' : ∀ U, Ideal (X'.ring U)}
    {hI' : ∀ {U V : P'} (h : U ≤ V), ∀ x ∈ I' U, X'.res h x ∈ I' V} {I : ∀ U, Ideal (X.ring U)}
    {hI : ∀ {U V : P} (h : U ≤ V), ∀ x ∈ I U, X.res h x ∈ I V}
    (hII : ∀ U x, φ.app U x ∈ I' U ↔ x ∈ I (φ.base U)) :
    hφ.Corresponds e (S'.restrictTo I' hI') (S.restrictTo I hI) where
  exp_eq := h.exp_eq
  forget_num := h.forget_num
  fill_num := h.fill_num
  sub_fill_mem U v hv := Submodule.mem_sup_left (h.sub_fill_mem U v hv)
  forget_den U v hv := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    rw [forgetVec_add]
    refine add_mem (Submodule.mem_sup_left (h.forget_den U a ha)) (Submodule.mem_sup_right ?_)
    refine Submodule.smul_induction_on hb (fun r hr u hu => ?_) fun x y hx hy => ?_
    · rw [forgetVec_smul]
      exact Submodule.smul_mem_smul ((hII U r).2 hr) (h.forget_num U u hu)
    · rw [forgetVec_add]
      exact add_mem hx hy
  fill_den U v hv := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    rw [fillVec_add]
    refine add_mem (Submodule.mem_sup_left (h.fill_den U a ha)) (Submodule.mem_sup_right ?_)
    refine Submodule.smul_induction_on hb (fun r hr u hu => ?_) fun x y hx hy => ?_
    · rw [fillVec_smul]
      refine Submodule.smul_mem_smul ((hII U _).1 ?_) (h.fill_num U u hu)
      exact ((φ.appEquiv hφ.bijective_app U).apply_symm_apply r).symm ▸ hr
    · rw [fillVec_add]
      exact add_mem hx hy

section Pullback

variable {hχ} {T' : Y'.Subquotient κ'} {T : Y.Subquotient κ}

private theorem span_induction_forget {U : P'} (ψ : Map X Y) (ψ' : Map X' Y')
    (hψ : φ.comp ψ = ψ'.comp χ) {M : Set (κ → Y.ring (ψ.base (φ.base U)))}
    {N : Submodule (X'.ring U) (κ' → X'.ring U)}
    (hMN : ∀ v ∈ M, (φ.comp ψ).app U ∘ v ∘ f ∈ N) {v : κ → X.ring (φ.base U)}
    (hv : v ∈ Submodule.span (X.ring (φ.base U)) ((ψ.app (φ.base U) ∘ ·) '' M)) :
    forgetVec φ f U v ∈ N := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨u, hu, rfl⟩ := hv
    exact hMN u hu
  | zero => exact (forgetVec_zero (φ := φ) f U).symm ▸ zero_mem _
  | add a b _ _ ha hb => exact (forgetVec_add (φ := φ) f U a b).symm ▸ add_mem ha hb
  | smul r a _ ha => exact (forgetVec_smul (φ := φ) f U r a).symm ▸ Submodule.smul_mem _ _ ha

/-- Pullbacks along the horizontal sides of a square correspond. -/
theorem pullback (h : hχ.Corresponds f T' T) (ψ : Map X Y) (ψ' : Map X' Y')
    (hψ : φ.comp ψ = ψ'.comp χ) :
    hφ.Corresponds f (Subquotient.pullbackSpan ψ' T') (Subquotient.pullbackSpan ψ T) := by
  have base_eq (U : P') : ψ.base (φ.base U) = χ.base (ψ'.base U) :=
    congrFun (congrArg Map.base hψ) U
  -- Sections of `T` at the two names of one open.
  have forget_eq' : ∀ θ : Map X' Y, θ = ψ'.comp χ →
      ∀ (U : P') (M : ∀ W, Submodule (Y.ring W) (κ → Y.ring W))
      (M' : ∀ W, Submodule (Y'.ring W) (κ' → Y'.ring W)),
      (∀ W, ∀ v ∈ M (χ.base W), forgetVec χ f W v ∈ M' W) →
      ∀ v ∈ M (θ.base U), θ.app U ∘ v ∘ f ∈
        Submodule.span (X'.ring U) ((ψ'.app U ∘ ·) '' (M' (ψ'.base U) : Set _)) := by
    rintro _ rfl U M M' hMM' v hv
    exact Submodule.subset_span ⟨_, hMM' _ v hv, rfl⟩
  have fill_eq' : ∀ θ : Map X' Y, θ = ψ'.comp χ →
      ∀ (U : P') (M : ∀ W, Submodule (Y.ring W) (κ → Y.ring W))
      (v : κ' → Y'.ring (ψ'.base U)), fillVec hχ f (ψ'.base U) v ∈ M (χ.base (ψ'.base U)) →
      ∃ u ∈ M (θ.base U), ψ'.app U ∘ v = θ.app U ∘ u ∘ f ∧
        ∀ p, (¬∃ i, f i = p) → u p = 0 := by
    rintro _ rfl U M v hv
    exact ⟨_, hv, funext fun i => congrArg (ψ'.app U)
      (congrFun (forgetVec_fillVec hχ f (ψ'.base U) v) i).symm,
      fun p hp => fillVec_of_notMem hχ f _ v hp⟩
  have fill_span : ∀ (U : P') (M : ∀ W, Submodule (Y.ring W) (κ → Y.ring W))
      (M' : ∀ W, Submodule (Y'.ring W) (κ' → Y'.ring W)),
      (∀ W, ∀ v ∈ M' W, fillVec hχ f W v ∈ M (χ.base W)) →
      ∀ v ∈ Submodule.span (X'.ring U) ((ψ'.app U ∘ ·) '' (M' (ψ'.base U) : Set _)),
        fillVec hφ f U v ∈ Submodule.span (X.ring (φ.base U))
          ((ψ.app (φ.base U) ∘ ·) '' (M (ψ.base (φ.base U)) : Set _)) := by
    intro U M M' hMM' v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨u', hu', rfl⟩ := hv
      obtain ⟨u, hu, he, h0⟩ := fill_eq' _ hψ U M u' (hMM' _ u' hu')
      refine Submodule.subset_span ⟨u, hu, funext fun p => ?_⟩
      by_cases hp : ∃ i, f i = p
      · obtain ⟨i, rfl⟩ := hp
        rw [fillVec_apply]
        show ψ.app (φ.base U) (u (f i)) =
          (φ.appEquiv hφ.bijective_app U).symm (ψ'.app U (u' i))
        rw [show ψ'.app U (u' i) = φ.app U (ψ.app (φ.base U) (u (f i))) from congrFun he i]
        exact ((φ.appEquiv hφ.bijective_app U).symm_apply_apply _).symm
      · rw [fillVec_of_notMem hφ f U _ hp]
        exact (congrArg (ψ.app (φ.base U)) (h0 p hp)).trans (map_zero _)
    | zero => exact (fillVec_zero hφ f U).symm ▸ zero_mem _
    | add a b _ _ ha hb => exact (fillVec_add hφ f U a b).symm ▸ add_mem ha hb
    | smul r a _ ha => exact (fillVec_smul hφ f U r a).symm ▸ Submodule.smul_mem _ _ ha
  have sub_fill : ∀ (U : P') (v : κ → Y.ring (ψ.base (φ.base U))),
      v ∈ T.num (ψ.base (φ.base U)) → ∃ u ∈ T.den (ψ.base (φ.base U)),
        ψ.app (φ.base U) ∘ v - fillVec hφ f U (forgetVec φ f U (ψ.app (φ.base U) ∘ v)) =
          ψ.app (φ.base U) ∘ u := by
    intro U v hv
    have key : ∀ W, W = χ.base (ψ'.base U) → ∀ v ∈ T.num W, ∃ u ∈ T.den W,
        (∀ i, u (f i) = 0) ∧ ∀ p, (¬∃ i, f i = p) → u p = v p := by
      rintro W rfl v hv
      refine ⟨_, h.sub_fill_mem _ v hv, fun i => ?_, fun p hp => ?_⟩
      · rw [Pi.sub_apply, fillVec_apply, sub_eq_zero]
        exact ((χ.appEquiv hχ.bijective_app _).symm_apply_apply _).symm
      · rw [Pi.sub_apply, fillVec_of_notMem hχ f _ _ hp, sub_zero]
    obtain ⟨u, hu, h1, h2⟩ := key _ (base_eq U) v hv
    refine ⟨u, hu, funext fun p => ?_⟩
    by_cases hp : ∃ i, f i = p
    · obtain ⟨i, rfl⟩ := hp
      rw [Pi.sub_apply, fillVec_apply, Function.comp_apply (g := u), h1, map_zero, sub_eq_zero]
      exact ((φ.appEquiv hφ.bijective_app U).symm_apply_apply _).symm
    · rw [Pi.sub_apply, fillVec_of_notMem hφ f U _ hp, sub_zero]
      exact congrArg (ψ.app (φ.base U)) (h2 p hp).symm
  exact
    { exp_eq := h.exp_eq
      forget_num := fun U _ hv =>
        span_induction_forget ψ ψ' hψ (forget_eq' _ hψ U T.num T'.num h.forget_num) hv
      forget_den := fun U _ hv =>
        span_induction_forget ψ ψ' hψ (forget_eq' _ hψ U T.den T'.den h.forget_den) hv
      fill_num := fun U => fill_span U T.num T'.num h.fill_num
      fill_den := fun U => fill_span U T.den T'.den h.fill_den
      sub_fill_mem := fun U v hv => by
        induction hv using Submodule.span_induction with
        | mem v hv =>
          obtain ⟨u, hu, rfl⟩ := hv
          obtain ⟨w, hw, he⟩ := sub_fill U u hu
          exact Submodule.subset_span ⟨w, hw, he.symm⟩
        | zero => rw [forgetVec_zero, fillVec_zero, sub_zero]; exact zero_mem _
        | add a b _ _ ha hb =>
          rw [forgetVec_add, fillVec_add, add_sub_add_comm]
          exact add_mem ha hb
        | smul r a _ ha =>
          rw [forgetVec_smul, fillVec_smul,
            show (φ.appEquiv hφ.bijective_app U).symm (φ.app U r) = r from
              (φ.appEquiv hφ.bijective_app U).symm_apply_apply r, ← smul_sub]
          exact Submodule.smul_mem _ r ha }

end Pullback

/-- Tensor products of corresponding data correspond. -/
theorem tensor {T' : X'.Subquotient κ'} {T : X.Subquotient κ} (h : hφ.Corresponds e S' S)
    (h' : hφ.Corresponds f T' T) :
    hφ.Corresponds (e.prodMap f) (S'.tensorSpan T') (S.tensorSpan T) := by
  have forget_mul (U : P') (v : ι → X.ring (φ.base U)) (w : κ → X.ring (φ.base U)) :
      forgetVec φ (e.prodMap f) U (fun p => v p.1 * w p.2) =
        fun p => forgetVec φ e U v p.1 * forgetVec φ f U w p.2 :=
    funext fun _ => map_mul _ _ _
  have fill_mul (U : P') (v : ι' → X'.ring U) (w : κ' → X'.ring U) :
      fillVec hφ (e.prodMap f) U (fun p => v p.1 * w p.2) =
        fun p => fillVec hφ e U v p.1 * fillVec hφ f U w p.2 := funext fun p => by
    by_cases hp : ∃ q, e.prodMap f q = p
    · obtain ⟨q, rfl⟩ := hp
      rw [fillVec_apply, map_mul]
      exact (congrArg₂ (· * ·) (fillVec_apply hφ e U v q.1) (fillVec_apply hφ f U w q.2)).symm
    · rw [fillVec_of_notMem _ _ _ _ hp]
      by_cases h1 : ∃ i, e i = p.1
      · rw [fillVec_of_notMem hφ f U w fun ⟨j, hj⟩ => hp
          (h1.elim fun i hi => ⟨(i, j), Prod.ext hi hj⟩), mul_zero]
      · rw [fillVec_of_notMem hφ e U v h1, zero_mul]
  have forget_span : ∀ (U : P') (A : Submodule (X.ring (φ.base U)) (ι → X.ring (φ.base U)))
      (B : Submodule (X.ring (φ.base U)) (κ → X.ring (φ.base U)))
      (A' : Submodule (X'.ring U) (ι' → X'.ring U)) (B' : Submodule (X'.ring U) (κ' → X'.ring U)),
      (∀ v ∈ A, forgetVec φ e U v ∈ A') → (∀ v ∈ B, forgetVec φ f U v ∈ B') →
      ∀ v ∈ productSubmodule A B,
        forgetVec φ (e.prodMap f) U v ∈ productSubmodule A' B' := by
    intro U A B A' B' hA hB v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hv
      exact Submodule.subset_span ⟨_, hA a ha, _, hB b hb, forget_mul U a b⟩
    | zero => exact (forgetVec_zero (φ := φ) _ U).symm ▸ zero_mem _
    | add a b _ _ ha hb => exact (forgetVec_add (φ := φ) _ U a b).symm ▸ add_mem ha hb
    | smul r a _ ha => exact (forgetVec_smul (φ := φ) _ U r a).symm ▸ Submodule.smul_mem _ _ ha
  have fill_span : ∀ (U : P') (A : Submodule (X.ring (φ.base U)) (ι → X.ring (φ.base U)))
      (B : Submodule (X.ring (φ.base U)) (κ → X.ring (φ.base U)))
      (A' : Submodule (X'.ring U) (ι' → X'.ring U)) (B' : Submodule (X'.ring U) (κ' → X'.ring U)),
      (∀ v ∈ A', fillVec hφ e U v ∈ A) → (∀ v ∈ B', fillVec hφ f U v ∈ B) →
      ∀ v ∈ productSubmodule A' B',
        fillVec hφ (e.prodMap f) U v ∈ productSubmodule A B := by
    intro U A B A' B' hA hB v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hv
      exact Submodule.subset_span ⟨_, hA a ha, _, hB b hb, fill_mul U a b⟩
    | zero => exact (fillVec_zero hφ _ U).symm ▸ zero_mem _
    | add a b _ _ ha hb => exact (fillVec_add hφ _ U a b).symm ▸ add_mem ha hb
    | smul r a _ ha => exact (fillVec_smul hφ _ U r a).symm ▸ Submodule.smul_mem _ _ ha
  exact
    { exp_eq := fun p => congrArg₂ (· + ·) (h.exp_eq p.1) (h'.exp_eq p.2)
      forget_num := fun U => forget_span U _ _ _ _ (h.forget_num U) (h'.forget_num U)
      fill_num := fun U => fill_span U _ _ _ _ (h.fill_num U) (h'.fill_num U)
      forget_den := fun U v hv => by
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
        rw [forgetVec_add]
        exact add_mem
          (Submodule.mem_sup_left (forget_span U _ _ _ _ (h.forget_den U) (h'.forget_num U) a ha))
          (Submodule.mem_sup_right (forget_span U _ _ _ _ (h.forget_num U) (h'.forget_den U) b hb))
      fill_den := fun U v hv => by
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
        rw [fillVec_add]
        exact add_mem
          (Submodule.mem_sup_left (fill_span U _ _ _ _ (h.fill_den U) (h'.fill_num U) a ha))
          (Submodule.mem_sup_right (fill_span U _ _ _ _ (h.fill_num U) (h'.fill_den U) b hb))
      sub_fill_mem := fun U v hv => by
        induction hv using Submodule.span_induction with
        | mem v hv =>
          obtain ⟨a, ha, b, hb, rfl⟩ := hv
          rw [forget_mul, fill_mul]
          refine Submodule.mem_sup.2 ⟨fun p => (a - fillVec hφ e U (forgetVec φ e U a)) p.1 * b p.2,
            Submodule.subset_span ⟨_, h.sub_fill_mem U a ha, b, hb, rfl⟩,
            fun p => fillVec hφ e U (forgetVec φ e U a) p.1 *
              (b - fillVec hφ f U (forgetVec φ f U b)) p.2,
            Submodule.subset_span ⟨_, h.fill_num U _ (h.forget_num U a ha), _,
              h'.sub_fill_mem U b hb, rfl⟩, funext fun p => ?_⟩
          simp only [Pi.add_apply, Pi.sub_apply]
          ring
        | zero => rw [forgetVec_zero, fillVec_zero, sub_zero]; exact zero_mem _
        | add a b _ _ ha hb =>
          rw [forgetVec_add, fillVec_add, add_sub_add_comm]
          exact add_mem ha hb
        | smul r a _ ha =>
          rw [forgetVec_smul, fillVec_smul,
            show (φ.appEquiv hφ.bijective_app U).symm (φ.app U r) = r from
              (φ.appEquiv hφ.bijective_app U).symm_apply_apply r, ← smul_sub]
          exact Submodule.smul_mem _ r ha }

variable (h : hφ.Corresponds e S' S)

include h

theorem fillVec_mem_weightPart (B : X'.Site) {v : ι' → X'.ring B.pos} (hv : v ∈ S'.weightPart B) :
    fillVec hφ e B.pos v ∈ S.weightPart (⟨φ.base B.pos, B.wt⟩ : X.Site) := by
  refine ⟨h.fill_num _ v hv.1, fun p => ?_⟩
  by_cases hp : ∃ i, e i = p
  · obtain ⟨i, rfl⟩ := hp
    rw [fillVec_apply, ← h.exp_eq i]
    refine φ.mem_piece_of_app_mem hφ.bijective_app ?_
    exact ((φ.appEquiv hφ.bijective_app _).apply_symm_apply (v i)).symm ▸ hv.2 i
  · rw [fillVec_of_notMem _ _ _ _ hp]
    exact zero_mem _

/-- Filling up on the sections of one open and weight. -/
def fillSection (B : X'.Site) :
    (S'.weightPart B ⧸ S'.weightZero B) →ₗ[ℂ]
      S.weightPart (⟨φ.base B.pos, B.wt⟩ : X.Site) ⧸
        S.weightZero (⟨φ.base B.pos, B.wt⟩ : X.Site) :=
  Submodule.mapQ _ _
    { toFun := fun v => ⟨_, fillVec_mem_weightPart h B v.2⟩
      map_add' := fun v w => Subtype.ext (fillVec_add hφ e B.pos v.1 w.1)
      map_smul' := fun c v => Subtype.ext <| funext fun p => by
        show fillVec hφ e B.pos (c • v.1) p = c • fillVec hφ e B.pos v.1 p
        by_cases hp : ∃ i, e i = p
        · obtain ⟨i, rfl⟩ := hp
          rw [fillVec_apply, fillVec_apply]
          exact map_smul _ c _
        · rw [fillVec_of_notMem _ _ _ _ hp, fillVec_of_notMem _ _ _ _ hp, smul_zero] }
    fun v hv => h.fill_den _ v.1 hv

theorem bijective_fillSection (B : X'.Site) : Function.Bijective (fillSection h B) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x => ?_, fun y => ?_⟩
  · induction x using Submodule.Quotient.induction_on with
    | H v =>
      intro hv
      refine (Submodule.Quotient.mk_eq_zero _).2 ?_
      have h2 : fillVec hφ e B.pos v.1 ∈ S.den (φ.base B.pos) :=
        (Submodule.Quotient.mk_eq_zero (S.weightZero (⟨φ.base B.pos, B.wt⟩ : X.Site))
          (x := ⟨_, fillVec_mem_weightPart h B v.2⟩)).1
          ((Submodule.mapQ_apply _ _ _ _).symm.trans hv :)
      have h1 := h.forget_den B.pos _ h2
      show v.1 ∈ S'.den B.pos
      exact (forgetVec_fillVec hφ e B.pos v.1) ▸ h1
  · induction y using Submodule.Quotient.induction_on with
    | H v =>
      refine ⟨Submodule.Quotient.mk ⟨forgetVec φ e B.pos v.1, h.forget_num _ _ v.2.1, fun i => ?_⟩,
        ((Submodule.Quotient.eq _).2 ?_).symm⟩
      · rw [h.exp_eq i]
        exact φ.app_mem_piece (v.2.2 (e i))
      · exact h.sub_fill_mem _ _ v.2.1

omit h in
/-- Filling up commutes with restricting and multiplying. -/
theorem fillVec_compVal {B C : X'.Site} (g : B ⟶ C) (v : ι' → X'.ring B.pos) (p : ι) :
    fillVec hφ e C.pos (fun i => Site.compVal B (v i) g.1) p =
      Site.compVal (X := X) ⟨φ.base B.pos, B.wt⟩ (B := ⟨φ.base B.pos, B.wt⟩)
        (D := ⟨φ.base C.pos, C.wt⟩) (fillVec hφ e B.pos v p) (hφ.site.map g).1 := by
  by_cases hle : B.pos ≤ C.pos
  · refine Eq.trans ?_ (Site.compVal_eq (X := X) (A := ⟨φ.base B.pos, B.wt⟩)
      (B := ⟨φ.base B.pos, B.wt⟩) (D := ⟨φ.base C.pos, C.wt⟩) (fun hn => absurd le_rfl hn) _
      (φ.base_monotone hle)).symm
    by_cases hp : ∃ i, e i = p
    · obtain ⟨i, rfl⟩ := hp
      rw [fillVec_apply, fillVec_apply, Site.compVal_eq (fun hn => absurd le_rfl hn) _ hle]
      refine (hφ.bijective_app C.pos).1 ?_
      refine ((φ.appEquiv hφ.bijective_app C.pos).apply_symm_apply _).trans ?_
      refine Eq.trans ?_ (map_mul (φ.app C.pos) _ _).symm
      exact congrArg₂ (· * ·) (((congrArg (X'.res hle)
        ((φ.appEquiv hφ.bijective_app B.pos).apply_symm_apply (v i))).symm.trans
          (φ.natural hle _))) (φ.siteFunctor_map_app hφ.bijective_app g).symm
    · rw [fillVec_of_notMem _ _ _ _ hp, fillVec_of_notMem _ _ _ _ hp]
      exact ((congrArg (· * _) (map_zero (X.res (φ.base_monotone hle)))).trans (zero_mul _)).symm
  · have hz : (fun i => Site.compVal B (v i) g.1) = (0 : ι' → X'.ring C.pos) :=
      funext fun i => Site.compVal_of_not_le (A := B) (v i) g hle
    rw [hz, fillVec_zero]
    exact (Site.compVal_of_not_le (X := X) (A := ⟨φ.base B.pos, B.wt⟩)
      (B := ⟨φ.base B.pos, B.wt⟩) (D := ⟨φ.base C.pos, C.wt⟩) _ (hφ.site.map g)
      fun h' => hle (hφ.le_of_base_le h')).symm

/-- **Corresponding data give corresponding sheaves.** -/
def toModuleIso : S'.toModule ≅ hφ.restriction.obj S.toModule :=
  ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun B => (LinearEquiv.ofBijective (fillSection h B) (bijective_fillSection h B)).toModuleIso)
    fun {B C} g => ModuleCat.hom_ext <| LinearMap.ext fun x => by
      induction x using Submodule.Quotient.induction_on with
      | H v =>
        refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun p => ?_))
        exact fillVec_compVal g v.1 p)

end Corresponds

end AlgebraicGeometry.GradedRingDiagram.Map.IsReindexing

end
