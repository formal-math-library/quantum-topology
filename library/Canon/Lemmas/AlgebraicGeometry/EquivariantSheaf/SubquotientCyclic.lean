/-
Cyclic subquotients of equivariant free sheaves.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SubquotientHom
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Totalisation
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Trivialised
import Mathlib.RingTheory.Ideal.Maps

/-!
# Cyclic subquotients

On an open a subquotient is cyclic, with generator `g`, form `φ` and ideal `I`, when `g` generates
its sections and is killed exactly by `I`.  A line bundle on a closed subscheme is so on the opens
that trivialise it.  Cyclic subquotients pull back and multiply, the ideals adding, and the sum of
the weights of their sheaf is the ring modulo the ideal.

## Main definitions and results

* `GradedRingDiagram.Subquotient.IsCyclicBy`, with `.pullback`, `.tensor`
* `GradedRingDiagram.Subquotient.IsTrivialisedBy.isCyclicBy_restrictTo`
* `GradedRingDiagram.Subquotient.IsCyclicBy.totEquiv`
-/

open CategoryTheory Matrix DirectSum LaurentCoaction LaurentPolynomial

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q}

/-- An ideal containing the parts of pure weight of its elements. -/
def HasComponents {U : P} (I : Ideal (X.ring U)) : Prop :=
  ∀ x ∈ I, ∀ d, (X.coaction U x).coeff d ∈ I

theorem HasComponents.bot (U : P) : HasComponents (X := X) (⊥ : Ideal (X.ring U)) :=
  fun x hx d => by rw [(Submodule.mem_bot _).1 hx]; simp

theorem HasComponents.sup {U : P} {I J : Ideal (X.ring U)} (hI : HasComponents I)
    (hJ : HasComponents J) : HasComponents (I ⊔ J) := fun x hx d => by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  exact add_mem (Ideal.mem_sup_left (hI a ha d)) (Ideal.mem_sup_right (hJ b hb d))

/-- Pullback keeps the property. -/
theorem HasComponents.map (f : Map X Y) {U : P} {I : Ideal (Y.ring (f.base U))}
    (hI : HasComponents I) : HasComponents (X := X) (I.map (f.app U).toRingHom) := fun x hx => by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    intro d
    show (X.coaction U (f.app U y)).coeff d ∈ _
    rw [f.equivariant, coeff_eval₂_C_comp]
    exact Ideal.mem_map_of_mem _ (hI y hy d)
  | zero => intro d; simp
  | add a b _ _ ha hb =>
    intro d
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_mem (ha d) (hb d)
  | smul r a _ ha =>
    induction r using piece_induction with
    | hpiece i r hr =>
      intro d
      rw [smul_eq_mul, coeff_coaction_mul hr]
      exact Ideal.mul_mem_left _ _ (ha _)
    | hadd r s hrr hs =>
      intro d
      rw [add_smul, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      exact add_mem (hrr d) (hs d)

namespace Subquotient

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The vector `g` of weight `η` generates the subquotient on `U` and the form `φ` identifies its
multiples with the functions modulo the ideal `I`. -/
structure IsCyclicBy (S : X.Subquotient ι) (U : P) (g φ : ι → X.ring U) (η : ℤ)
    (I : Ideal (X.ring U)) : Prop where
  mem_num : g ∈ S.num U
  isHomogeneous : IsHomogeneous S.exp η g
  isHomogeneous_form : IsHomogeneous (fun i => -S.exp i) (-η) φ
  dot_eq_one : φ ⬝ᵥ g = 1
  hasComponents : HasComponents I
  dot_den : ∀ v ∈ S.den U, φ ⬝ᵥ v ∈ I
  smul_mem : ∀ a ∈ I, a • g ∈ S.den U
  sub_mem : ∀ v ∈ S.num U, v - (φ ⬝ᵥ v) • g ∈ S.den U

/-- A trivialised subquotient restricted to a closed subscheme is cyclic. -/
theorem IsTrivialisedBy.isCyclicBy_restrictTo {S : X.Subquotient ι} {U : P}
    {g φ : ι → X.ring U} {η : ℤ} (h : S.IsTrivialisedBy U g φ η) (I : ∀ U, Ideal (X.ring U))
    (hI : ∀ {U V : P} (h : U ≤ V), ∀ x ∈ I U, X.res h x ∈ I V) (hc : HasComponents (I U)) :
    (S.restrictTo I hI).IsCyclicBy U g φ η (I U) where
  mem_num := h.mem_num
  isHomogeneous := h.isHomogeneous
  isHomogeneous_form := h.isHomogeneous_form
  dot_eq_one := h.dot_eq_one
  hasComponents := hc
  dot_den v hv := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    rw [dotProduct_add, h.dot_den a ha, zero_add]
    refine Submodule.smul_induction_on hb (fun r hr u _ => ?_) fun x y hx hy => ?_
    · rw [dotProduct_smul, smul_eq_mul]
      exact Ideal.mul_mem_right _ _ hr
    · rw [dotProduct_add]
      exact add_mem hx hy
  smul_mem a ha := Submodule.mem_sup_right (Submodule.smul_mem_smul ha h.mem_num)
  sub_mem v hv := Submodule.mem_sup_left (h.sub_mem v hv)

namespace IsCyclicBy

variable {S : X.Subquotient ι} {U : P} {g φ : ι → X.ring U} {η : ℤ} {I : Ideal (X.ring U)}

/-- Cyclic subquotients pull back. -/
theorem pullback (f : Map X Y) {T : Y.Subquotient ι} {V : P} {g φ : ι → Y.ring (f.base V)}
    {η : ℤ} {I : Ideal (Y.ring (f.base V))} (h : T.IsCyclicBy (f.base V) g φ η I) :
    (T.pullbackSpan f).IsCyclicBy V (f.app V ∘ g) (f.app V ∘ φ) η (I.map (f.app V).toRingHom) := by
  have hdot : ∀ v : ι → Y.ring (f.base V), (f.app V ∘ φ) ⬝ᵥ (f.app V ∘ v) = f.app V (φ ⬝ᵥ v) :=
    fun v => ((f.app V).toRingHom.map_dotProduct φ v).symm
  refine ⟨Submodule.subset_span ⟨g, h.mem_num, rfl⟩, fun i => f.app_mem_piece (h.isHomogeneous i),
    fun i => f.app_mem_piece (h.isHomogeneous_form i), by rw [hdot, h.dot_eq_one, map_one],
    h.hasComponents.map f, fun u hu => ?_, fun a ha => ?_, fun u hu => ?_⟩
  · induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨v, hv, rfl⟩ := hu
      rw [hdot]
      exact Ideal.mem_map_of_mem _ (h.dot_den v hv)
    | zero => rw [dotProduct_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [dotProduct_add]; exact add_mem ha hb
    | smul r a _ ha => rw [dotProduct_smul]; exact Ideal.mul_mem_left _ r ha
  · induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨b, hb, rfl⟩ := ha
      exact Submodule.subset_span ⟨b • g, h.smul_mem b hb, funext fun i => map_mul _ _ _⟩
    | zero => rw [zero_smul]; exact zero_mem _
    | add a b _ _ ha hb => rw [add_smul]; exact add_mem ha hb
    | smul r a _ ha => rw [smul_assoc]; exact Submodule.smul_mem _ r ha
  · induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨v, hv, rfl⟩ := hu
      refine Submodule.subset_span ⟨_, h.sub_mem v hv, ?_⟩
      rw [hdot]
      exact funext fun i => by simp
    | zero =>
      rw [dotProduct_zero, zero_smul, sub_zero]
      exact zero_mem _
    | add a b _ _ ha hb =>
      rw [dotProduct_add, add_smul, add_sub_add_comm]
      exact add_mem ha hb
    | smul r a _ ha =>
      rw [dotProduct_smul, smul_assoc, ← smul_sub]
      exact Submodule.smul_mem _ r ha

/-- The pairing of products is the product of the pairings. -/
theorem dot_mul_mul {R : Type} [CommRing R] (a v : ι → R) (b w : κ → R) :
    (fun p : ι × κ => a p.1 * b p.2) ⬝ᵥ (fun p => v p.1 * w p.2) = (a ⬝ᵥ v) * (b ⬝ᵥ w) := by
  simp only [dotProduct, Fintype.sum_prod_type, Finset.sum_mul_sum, mul_mul_mul_comm]

/-- Cyclic subquotients multiply, the ideals adding. -/
theorem tensor (h : S.IsCyclicBy U g φ η I) {T : X.Subquotient κ} {g' φ' : κ → X.ring U} {η' : ℤ}
    {J : Ideal (X.ring U)} (h' : T.IsCyclicBy U g' φ' η' J) :
    (S.tensorSpan T).IsCyclicBy U (fun p => g p.1 * g' p.2) (fun p => φ p.1 * φ' p.2) (η + η')
      (I ⊔ J) := by
  refine ⟨Submodule.subset_span ⟨g, h.mem_num, g', h'.mem_num, rfl⟩, fun p => ?_, fun p => ?_,
    by rw [dot_mul_mul, h.dot_eq_one, h'.dot_eq_one, one_mul], h.hasComponents.sup h'.hasComponents,
    fun u hu => ?_, fun a ha => ?_, fun u hu => ?_⟩
  · show g p.1 * g' p.2 ∈ X.piece U (η + η' - (S.exp p.1 + T.exp p.2))
    rw [add_sub_add_comm]
    exact mul_mem_piece (h.isHomogeneous p.1) (h'.isHomogeneous p.2)
  · show φ p.1 * φ' p.2 ∈ X.piece U (-(η + η') - -(S.exp p.1 + T.exp p.2))
    rw [neg_add, neg_add, add_sub_add_comm]
    exact mul_mem_piece (h.isHomogeneous_form p.1) (h'.isHomogeneous_form p.2)
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hu
    rw [dotProduct_add]
    clear hu
    refine add_mem (Ideal.mem_sup_left ?_) (Ideal.mem_sup_right ?_)
    · induction ha using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨v, hv, w, hw, rfl⟩ := hx
        rw [dot_mul_mul]
        exact Ideal.mul_mem_right _ _ (h.dot_den v hv)
      | zero => rw [dotProduct_zero]; exact zero_mem _
      | add a b _ _ ha hb => rw [dotProduct_add]; exact add_mem ha hb
      | smul r a _ ha => rw [dotProduct_smul]; exact Ideal.mul_mem_left _ r ha
    · induction hb using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨v, hv, w, hw, rfl⟩ := hx
        rw [dot_mul_mul]
        exact Ideal.mul_mem_left _ _ (h'.dot_den w hw)
      | zero => rw [dotProduct_zero]; exact zero_mem _
      | add a b _ _ ha hb => rw [dotProduct_add]; exact add_mem ha hb
      | smul r a _ ha => rw [dotProduct_smul]; exact Ideal.mul_mem_left _ r ha
  · obtain ⟨a, ha', b, hb, rfl⟩ := Submodule.mem_sup.1 ha
    rw [add_smul]
    refine add_mem (Submodule.mem_sup_left (Submodule.subset_span ⟨_, h.smul_mem a ha', g',
      h'.mem_num, ?_⟩)) (Submodule.mem_sup_right (Submodule.subset_span ⟨g, h.mem_num, _,
        h'.smul_mem b hb, ?_⟩))
    · funext p; simp only [Pi.smul_apply, smul_eq_mul]; ring
    · funext p; simp only [Pi.smul_apply, smul_eq_mul]; ring
  · induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, hv, w, hw, rfl⟩ := hx
      rw [dot_mul_mul]
      have e : (fun p : ι × κ => v p.1 * w p.2) -
          ((φ ⬝ᵥ v) * (φ' ⬝ᵥ w)) • (fun p : ι × κ => g p.1 * g' p.2) =
        (fun p : ι × κ => (v - (φ ⬝ᵥ v) • g) p.1 * w p.2) +
          fun p : ι × κ => ((φ ⬝ᵥ v) • g) p.1 * (w - (φ' ⬝ᵥ w) • g') p.2 := funext fun p => by
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        ring
      rw [e]
      exact add_mem (Submodule.mem_sup_left (Submodule.subset_span ⟨_, h.sub_mem v hv, w, hw, rfl⟩))
        (Submodule.mem_sup_right (Submodule.subset_span
          ⟨_, Submodule.smul_mem _ _ h.mem_num, _, h'.sub_mem w hw, rfl⟩))
    | zero =>
      rw [dotProduct_zero, zero_smul, sub_zero]
      exact zero_mem _
    | add a b _ _ ha hb =>
      rw [dotProduct_add, add_smul, add_sub_add_comm]
      exact add_mem ha hb
    | smul r a _ ha =>
      rw [dotProduct_smul, smul_assoc, ← smul_sub]
      exact Submodule.smul_mem _ r ha

section Tot

variable (h : S.IsCyclicBy U g φ η I)
include h

/-- The value of the form on a section, modulo the ideal. -/
def value (k : ℤ) : S.toModule.obj.obj (⟨U, k⟩ : X.Site) →ₗ[ℂ] X.ring U ⧸ I :=
  Submodule.liftQ _
    { toFun := fun v : S.weightPart (⟨U, k⟩ : X.Site) => Ideal.Quotient.mk I (φ ⬝ᵥ v.1)
      map_add' := fun v w => by
        show Ideal.Quotient.mk I (φ ⬝ᵥ (v.1 + w.1)) = _
        rw [dotProduct_add, map_add]
      map_smul' := fun r v => by
        show Ideal.Quotient.mk I (φ ⬝ᵥ (r • v.1)) = r • Ideal.Quotient.mk I (φ ⬝ᵥ v.1)
        rw [dotProduct_smul]
        rfl }
    fun v hv => Ideal.Quotient.eq_zero_iff_mem.2 (h.dot_den v.1 hv)

theorem value_mk (k : ℤ) (v : S.weightPart (⟨U, k⟩ : X.Site)) :
    h.value k (Submodule.Quotient.mk v) = Ideal.Quotient.mk I (φ ⬝ᵥ v.1) :=
  rfl

/-- The value of the form on a sum of sections of all weights. -/
def totValue : Tot S.toModule U →ₗ[ℂ] X.ring U ⧸ I :=
  DirectSum.toModule ℂ ℤ _ h.value

theorem totValue_totOf (k : ℤ) (x : S.toModule.obj.obj (⟨U, k⟩ : X.Site)) :
    h.totValue (totOf _ U k x) = h.value k x :=
  DirectSum.toModule_lof _ _ _

/-- The form has the weight opposite to the generator. -/
theorem dot_mem_piece {v : ι → X.ring U} {k : ℤ} (hv : IsHomogeneous S.exp k v) :
    φ ⬝ᵥ v ∈ X.piece U (k - η) :=
  Submodule.sum_mem _ fun i _ => by
    rw [show k - η = (-η - -S.exp i) + (k - S.exp i) by ring]
    exact mul_mem_piece (h.isHomogeneous_form i) (hv i)

theorem totValue_smul (f : X.ring U) (z : Tot S.toModule U) :
    h.totValue (f • z) = f • h.totValue z := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | add z z' hz hz' => rw [smul_add, map_add, map_add, hz, hz', smul_add]
  | of k x =>
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    induction f using piece_induction with
    | hadd a b ha hb => rw [add_smul, map_add, ha, hb, add_smul]
    | hpiece i a ha =>
      show h.totValue (a • totOf _ U k _) = a • h.totValue (totOf _ U k _)
      refine (congrArg h.totValue (smul_totOf (e := k + i) rfl ha _)).trans ?_
      refine ((h.totValue_totOf (k + i) _).trans ?_).trans
        (congrArg (a • ·) (h.totValue_totOf k _)).symm
      refine (congrArg (fun w => Ideal.Quotient.mk I (φ ⬝ᵥ w))
        (act_homMk (k := k) (show a ∈ X.piece U (k + i - k) by
          rwa [add_sub_cancel_left]) v.1)).trans ?_
      rw [dotProduct_smul]
      rfl

/-- The part of weight `k - η` of a class. -/
def part (k : ℤ) : X.ring U ⧸ I →ₗ[ℂ] X.ring U ⧸ I :=
  Submodule.liftQ (I.restrictScalars ℂ)
    { toFun := fun r => Ideal.Quotient.mk I ((X.coaction U r).coeff (k - η))
      map_add' := fun r s => by simp
      map_smul' := fun c r => by
        show Ideal.Quotient.mk I ((X.coaction U (c • r)).coeff (k - η)) =
          c • Ideal.Quotient.mk I ((X.coaction U r).coeff (k - η))
        rw [map_smul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply]
        rfl }
    fun r hr => Ideal.Quotient.eq_zero_iff_mem.2 (h.hasComponents r hr _)

theorem part_totValue (k : ℤ) (z : Tot S.toModule U) :
    h.part k (h.totValue z) = h.value k (z k) := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | add z z' hz hz' => rw [map_add, map_add, hz, hz', DirectSum.add_apply, map_add]
  | of l x =>
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    show h.part k (h.totValue (totOf _ U l _)) = h.value k (totOf _ U l _ k)
    refine (congrArg (h.part k) (h.totValue_totOf l _)).trans ?_
    show Ideal.Quotient.mk I ((X.coaction U (φ ⬝ᵥ v.1)).coeff (k - η)) = _
    rw [(mem_piece _).1 (h.dot_mem_piece v.2.2), coeff_C_mul_T]
    by_cases hl : l = k
    · subst hl
      rw [if_pos rfl]
      exact (h.value_mk l v).symm.trans (congrArg (h.value l) (DirectSum.lof_apply (R := ℂ)
        (M := fun d : ℤ => S.toModule.obj.obj (⟨U, d⟩ : X.Site)) _ _)).symm
    · rw [if_neg (fun e => hl (by change k - η = l - η at e; omega)), map_zero]
      refine ((congrArg (h.value k) ?_).trans (map_zero _)).symm
      exact DirectSum.of_eq_of_ne (β := fun d : ℤ => S.toModule.obj.obj (⟨U, d⟩ : X.Site))
        _ _ _ (Ne.symm hl)

/-- **The sum of the weights of a cyclic subquotient** is the ring modulo the ideal. -/
def totEquiv : Tot S.toModule U ≃ₗ[X.ring U] X.ring U ⧸ I :=
  LinearEquiv.ofBijective
    { toFun := h.totValue
      map_add' := map_add _
      map_smul' := h.totValue_smul }
    ⟨(injective_iff_map_eq_zero _).2 fun z hz => by
      refine DirectSum.ext_component ℂ fun k => ?_
      obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (z k)
      have h0 : h.value k (z k) = 0 := by
        rw [← h.part_totValue, show h.totValue z = 0 from hz, map_zero]
      rw [← hv, h.value_mk, Ideal.Quotient.eq_zero_iff_mem] at h0
      show z k = 0
      rw [← hv]
      refine (Submodule.Quotient.mk_eq_zero _).2 ?_
      show v.1 ∈ S.den U
      rw [← sub_add_cancel v.1 ((φ ⬝ᵥ v.1) • g)]
      exact add_mem (h.sub_mem v.1 v.2.1) (h.smul_mem _ h0),
    fun y => by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
      induction r using piece_induction with
      | hadd a b ha hb =>
        obtain ⟨z, hz⟩ := ha
        obtain ⟨z', hz'⟩ := hb
        exact ⟨z + z', by rw [map_add, map_add, hz, hz']⟩
      | hpiece d a ha =>
        refine ⟨totOf _ U (d + η) (Submodule.Quotient.mk ⟨a • g, Submodule.smul_mem _ _ h.mem_num,
          fun i => ?_⟩), ?_⟩
        · rw [show (⟨U, d + η⟩ : X.Site).wt - S.exp i = d + (η - S.exp i) by
            show d + η - S.exp i = d + (η - S.exp i)
            ring]
          exact mul_mem_piece ha (h.isHomogeneous i)
        · refine (h.totValue_totOf _ _).trans ?_
          show Ideal.Quotient.mk I (φ ⬝ᵥ (a • g)) = _
          rw [dotProduct_smul, h.dot_eq_one, smul_eq_mul, mul_one]⟩

theorem totEquiv_totOf (k : ℤ) (v : S.weightPart (⟨U, k⟩ : X.Site)) :
    h.totEquiv (totOf _ U k (Submodule.Quotient.mk v)) = Ideal.Quotient.mk I (φ ⬝ᵥ v.1) :=
  (h.totValue_totOf k _).trans (h.value_mk k v)

end Tot

end IsCyclicBy

end Subquotient

end AlgebraicGeometry.GradedRingDiagram

end
