/-
Tensors of states from the values of closed diagrams.
-/
import Canon.Bridge.Proofs.TQFT.Reconstruction.ClosedValue
import Canon.Bridge.Proofs.TQFT.Reconstruction.FamilyCup
import Canon.Bridge.Proofs.TQFT.Reconstruction.Spanning
import Canon.Bridge.Proofs.TQFT.Reconstruction.StateModel

/-!
# Tensors of states from the values of closed diagrams

The tensors which realise the values of closed diagrams of generators give every state a tensor:
that of any open diagram that cuts out the state.  They form a state model.

## Main results

* `TensorReconstruction.Seed.exists_stateModel`: a seed with countably many colours has a state
  model.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace TensorReconstruction

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {G : Type} {X : G → C}

/-- Two relabellings are one. -/
theorem comp_relabel_relabel {A : C} {L M N : Type} [Fintype L] [Fintype M] [Fintype N] {c : L → G}
    {d : M → G} {e : N → G} (x : A ⟶ prodObj X c) {σ : L ≃ M} {τ : M ≃ N}
    (h : ∀ l, d (σ l) = c l) (h' : ∀ l, e (τ l) = d l) {υ : L ≃ N} (hυ : ∀ l, τ (σ l) = υ l)
    (h'' : ∀ l, e (υ l) = c l) :
    (x ≫ (relabel σ h).hom) ≫ (relabel τ h').hom = x ≫ (relabel υ h'').hom := by
  rw [Category.assoc, relabel_trans]
  exact congrArg (x ≫ ·) (relabel_hom_congr hυ _ _)

/-- Relabellings that undo each other. -/
theorem comp_relabel_cancel {A : C} {L M : Type} [Fintype L] [Fintype M] {c : L → G} {d : M → G}
    (x : A ⟶ prodObj X c) {σ : L ≃ M} {τ : M ≃ L} (h : ∀ l, d (σ l) = c l)
    (h' : ∀ l, c (τ l) = d l) (hυ : ∀ l, τ (σ l) = l) :
    (x ≫ (relabel σ h).hom) ≫ (relabel τ h').hom = x := by
  rw [comp_relabel_relabel x h h' (υ := Equiv.refl L) hυ fun _ => rfl, relabel_refl, Iso.refl_hom,
    Category.comp_id]

/-- A relabelling that moves nothing. -/
theorem comp_relabel_self {A : C} {L : Type} [Fintype L] {c : L → G} (x : A ⟶ prodObj X c)
    {σ : L ≃ L} (hσ : ∀ l, σ l = l) (h : ∀ l, c (σ l) = c l) : x ≫ (relabel σ h).hom = x := by
  rw [relabel_hom_eq_id hσ, Category.comp_id]

/-- The generator of a state of a finite family, numbering the family. -/
def Generator.of {L : Type} [Fintype L] (c : L → G) (x : State X c) : Generator X where
  arity := Fintype.card L
  colour := c ∘ (Fintype.equivFin L).symm
  state := x ≫ (relabel (Fintype.equivFin L) fun l => congrArg c (Equiv.symm_apply_apply _ l)).hom

/-- The legs of one generator. -/
def legsSingle (v : Generator X) : Fin v.arity ≃ GenLegs fun _ : Unit => v :=
  (Equiv.uniqueSigma fun _ : Unit => Fin v.arity).symm

omit [SymmetricCategory C] in
/-- A single generator with all legs open has the colours of its legs. -/
theorem genColour_legsSingle (v : Generator X) (l : Fin v.arity) :
    genColour (fun _ : Unit => v) (legsSingle v l) = v.colour l :=
  rfl

/-- A single generator is the product of its family. -/
theorem isFamily_single (v : Generator X) :
    IsFamily (fun _ : Unit => v)
      (v.state ≫ (relabel (legsSingle v) (genColour_legsSingle v)).hom) := by
  let e : Unit ⊕ Empty ≃ Unit := Equiv.sumEmpty Unit Empty
  have h : ∀ l, v.colour (Equiv.sumEmpty (Fin v.arity)
    (GenLegs ((fun _ : Unit => v) ∘ e ∘ Sum.inr)) l) =
      Sum.elim v.colour (genColour ((fun _ : Unit => v) ∘ e ∘ Sum.inr)) l := by
    rintro (l | ⟨i, -⟩)
    exacts [rfl, i.elim]
  refine (IsFamily.step e (IsFamily.nil _)).of_eq ?_
  conv_lhs => rw [← mulState_emptyState_right (c' := genColour ((fun _ : Unit => v) ∘ e ∘ Sum.inr))
    v.state h]
  refine comp_relabel_relabel _ _ _ ?_ _
  rintro (l | ⟨i, -⟩)
  exacts [rfl, i.elim]

/-- The reversed empty state cuts nothing off. -/
theorem cutLeft_dag_emptyState (R : Reversal C) {L M : Type} [Fintype L] [IsEmpty L] [Fintype M]
    {c : L → G} {d : M → G} (h : ∀ l, d (Equiv.emptySum L M l) = Sum.elim c d l) :
    cutLeft (X := X) (c' := d) (R.dag (emptyState c)) =
      (relabel (Equiv.emptySum L M) h).hom := by
  rw [cutLeft, emptyState, Reversal.IsUnitary.dag_inv (R.isUnitary_emptyIso c),
    ← mulIso_emptyLeft c d h, Iso.inv_hom_id_assoc]

omit [SymmetricCategory C] in
/-- The tensor of a diagram with all legs open is the product of the tensors of its states. -/
theorem tensor_of_open {n : G → ℕ} {K : Type} {κ : K → G} (D : GenDiagram X κ)
    (φ : K ≃ GenLegs D.state) (hφ : ∀ k, φ k = D.open' k)
    (hp : ∀ q, κ (φ.symm q) = genColour D.state q)
    (T : Var (Generator.arity (X := X)) Generator.colour n → ℂ) (I : Index n κ) :
    D.tensor T I =
      ∏ i, T ⟨D.state i, fun l => Fin.cast (congrArg n (hp ⟨i, l⟩)) (I (φ.symm ⟨i, l⟩))⟩ := by
  classical
  have hopen : ∀ q, D.pair q = q := fun q =>
    (D.pair_eq_iff q).2 ⟨φ.symm q, (hφ _).symm.trans (φ.apply_symm_apply q)⟩
  let J₀ : Index n (genColour D.state) := fun q => Fin.cast (congrArg n (hp q)) (I (φ.symm q))
  simp only [Diagram.tensor, contract, LinearMap.coe_mk, AddHom.coe_mk]
  refine (Fintype.sum_eq_single J₀ fun J hJ => if_neg fun hc => hJ ?_).trans ((if_pos ?_).trans ?_)
  · funext q
    obtain ⟨k, rfl⟩ := φ.surjective q
    refine Fin.ext (((congrArg (fun q => (J q).val) (hφ k)).trans (hc.2 k)).trans ?_)
    exact (congrArg (fun k => (I k).val) (φ.symm_apply_apply k)).symm
  · refine ⟨fun q => congrArg (fun q => (J₀ q).val) (hopen q), fun k => ?_⟩
    exact (congrArg (fun q => (J₀ q).val) (hφ k).symm).trans
      (congrArg (fun k => (I k).val) (φ.symm_apply_apply k))
  · rfl

omit [SymmetricCategory C] in
/-- The tensor of a diagram contracts the product of the tensors of its states along its pairs. -/
theorem tensor_eq_sum {n : G → ℕ} {K P : Type} [Fintype P] [DecidableEq P] {κ : K → G}
    (D : GenDiagram X κ) (φ : P ⊕ K ≃ GenLegs D.state) (hφ : ∀ k, φ (Sum.inr k) = D.open' k)
    {p : P → G} (hp : ∀ q, Sum.elim p κ (φ.symm q) = genColour D.state q) {π : P → P}
    (hπ : ∀ q, D.pair (φ (Sum.inl q)) = φ (Sum.inl (π q)))
    (T : Var (Generator.arity (X := X)) Generator.colour n → ℂ) (I : Index n κ) :
    D.tensor T I = ∑ J : Index n p, matchTensor n p π J * ∏ i, T ⟨D.state i,
      fun l => Fin.cast (congrArg n (hp ⟨i, l⟩)) (joinIndex J I (φ.symm ⟨i, l⟩))⟩ := by
  classical
  let glue : Index n p → Index n (genColour D.state) := fun J q =>
    Fin.cast (congrArg n (hp q)) (joinIndex J I (φ.symm q))
  have hglue : ∀ J l, (glue J (φ l)).val = (joinIndex J I l).val := fun J l =>
    congrArg (fun l => (joinIndex J I l).val) (φ.symm_apply_apply l)
  have hp' : ∀ l, genColour D.state (φ (Sum.inl l)) = p l := fun l =>
    (hp _).symm.trans (congrArg (Sum.elim p κ) (φ.symm_apply_apply (Sum.inl l)))
  simp only [Diagram.tensor, contract, LinearMap.coe_mk, AddHom.coe_mk]
  refine (Fintype.sum_of_injective glue (fun J J' e => funext fun l => Fin.ext ?_) _ _
    (fun J' hJ' => if_neg fun hc => hJ' ⟨fun l => Fin.cast (congrArg n (hp' l))
      (J' (φ (Sum.inl l))), funext ?_⟩) fun J => ?_).symm
  · exact (hglue J (Sum.inl l)).symm.trans ((congrArg Fin.val (congrFun e _)).trans
      (hglue J' (Sum.inl l)))
  · refine φ.forall_congr_right.1 fun l => Fin.ext ((hglue _ l).trans ?_)
    rcases l with l | l
    · rfl
    · exact ((congrArg (fun q => (J' q).val) (hφ l)).trans (hc.2 l)).symm
  · have hiff : ((∀ q, (glue J (D.pair q)).val = (glue J q).val) ∧
        ∀ k, (glue J (D.open' k)).val = (I k).val) ↔ ∀ l, (J (π l)).val = (J l).val := by
      refine ⟨fun h l => ?_, fun h => ⟨φ.forall_congr_right.1 fun l => ?_, fun k => ?_⟩⟩
      · have := h.1 (φ (Sum.inl l))
        rw [hπ, hglue, hglue] at this
        exact this
      · rcases l with l | l
        · rw [hπ, hglue, hglue]
          exact h l
        · rw [(D.pair_eq_iff _).2 ⟨l, (hφ l).symm⟩]
      · rw [← hφ, hglue]
        rfl
    unfold matchTensor
    by_cases hJ : ∀ l, (J (π l)).val = (J l).val
    · rw [if_pos hJ, one_mul]
      exact (if_pos (hiff.2 hJ)).symm
    · rw [if_neg hJ, zero_mul]
      exact (if_neg fun h => hJ (hiff.1 h)).symm

namespace Seed

variable {S : Seed X}

/-- An open diagram puts in its product. -/
theorem closesTo_open {K : Type} [Fintype K] {κ : K → G} (D : GenDiagram X κ)
    (φ : K ≃ GenLegs D.state) (hφ : ∀ k, φ k = D.open' k)
    (hp : ∀ q, κ (φ.symm q) = genColour D.state q)
    {x : State X (genColour D.state)} (hx : IsFamily D.state x) :
    S.ClosesTo D (x ≫ (TensorReconstruction.relabel φ.symm hp).hom) := by
  have h := closesTo (S := S) D ((Equiv.emptySum Empty K).trans φ) hφ
    (p := fun e : Empty => e.elim) (fun q => hp q) (π := id) (fun e => e.elim)
    (IsPairing.nil (fun e : Empty => e.elim) id) hx
  rw [cutLeft_dag_emptyState _ (by rintro (e | k); exacts [e.elim, rfl])] at h
  have e := comp_relabel_relabel x (σ := ((Equiv.emptySum Empty K).trans φ).symm)
    (τ := Equiv.emptySum Empty K) (d := Sum.elim (fun e : Empty => e.elim) κ) (e := κ)
    (fun q => hp q) (by rintro (e | k); exacts [e.elim, rfl]) (υ := φ.symm) (fun q => rfl) hp
  rw [← e]
  exact h

/-- A diagram of one generator puts in its state. -/
theorem closesTo_single {K : Type} [Fintype K] {κ : K → G} (v : Generator X)
    (σ : K ≃ Fin v.arity) (h : ∀ k, v.colour (σ k) = κ k)
    (h' : ∀ l, κ (σ.symm l) = v.colour l) :
    S.ClosesTo (Diagram.single v σ h) (v.state ≫ (TensorReconstruction.relabel σ.symm h').hom) := by
  have e := closesTo_open (S := S) (Diagram.single v σ h) (σ.trans (legsSingle v)) (fun k => rfl)
    (fun q => h' q.2) (isFamily_single v)
  rw [← comp_relabel_relabel v.state (genColour_legsSingle v) (τ := (σ.trans (legsSingle v)).symm)
    (fun q => h' q.2) (υ := σ.symm) (fun _ => rfl) h']
  exact e

/-- The diagram of the numbered state puts in the state, moved along a bijection. -/
theorem closesTo_of {L K : Type} [Fintype L] [Fintype K] {c : L → G} {κ : K → G}
    (x : State X c) (σ : L ≃ K) (hσ : ∀ l, κ (σ l) = c l)
    (h : ∀ k, (Generator.of c x).colour ((σ.symm.trans (Fintype.equivFin L)) k) = κ k) :
    S.ClosesTo (Diagram.single (Generator.of c x) (σ.symm.trans (Fintype.equivFin L)) h)
      (x ≫ (TensorReconstruction.relabel σ hσ).hom) := by
  have e := closesTo_single (S := S) (Generator.of c x) (σ.symm.trans (Fintype.equivFin L)) h
    fun l => (hσ ((Fintype.equivFin L).symm l))
  rw [← comp_relabel_relabel x (σ := Fintype.equivFin L)
    (d := c ∘ (Fintype.equivFin L).symm) (fun l => congrArg c (Equiv.symm_apply_apply _ l))
    (τ := (σ.symm.trans (Fintype.equivFin L)).symm) (fun l => hσ ((Fintype.equivFin L).symm l))
    (υ := σ) (fun l => congrArg σ (Equiv.symm_apply_apply _ l)) hσ]
  exact e

/-- The diagram of the numbered state. -/
def stateDiagram {L : Type} [Fintype L] (c : L → G) (x : State X c) : GenDiagram X c :=
  Diagram.single (Generator.of c x) (Fintype.equivFin L) fun l =>
    congrArg c (Equiv.symm_apply_apply _ l)

/-- The diagram of a state cuts that state out. -/
theorem closesTo_stateDiagram {L : Type} [Fintype L] (c : L → G) (x : State X c) :
    S.ClosesTo (stateDiagram c x) x := by
  have e := closesTo_of (S := S) x (Equiv.refl L) (fun _ => rfl)
    (fun l => congrArg c (Equiv.symm_apply_apply _ l))
  exact (congrArg (S.ClosesTo _) (comp_relabel_self x (σ := Equiv.refl L) (fun _ => rfl) _)).mp e

variable (S) in
/-- The tensors kill the combinations which the values do not detect. -/
def Realises (T : Var (Generator.arity (X := X)) Generator.colour S.dim → ℂ) : Prop :=
  ∀ (K : Type) [Fintype K] (κ : K → G) (t : ℕ) (D : Fin t → GenDiagram X κ) (β : Fin t → ℂ),
    IsNegligible S.closedValue D β → ∑ j, β j • (D j).tensor T = 0

variable {T : Var (Generator.arity (X := X)) Generator.colour S.dim → ℂ}

variable (S) in
/-- The tensor of the diagram of a numbered state. -/
def stateTensor (T : Var (Generator.arity (X := X)) Generator.colour S.dim → ℂ) {L : Type}
    [Fintype L] (c : L → G) (x : State X c) : Index S.dim c → ℂ :=
  (stateDiagram c x).tensor T

/-- The tensor of a state is the value of its generator. -/
theorem stateTensor_apply {L : Type} [Fintype L] (c : L → G) (x : State X c) (I : Index S.dim c) :
    S.stateTensor T c x I =
      T ⟨Generator.of c x, fun l => I ((Fintype.equivFin L).symm l)⟩ := by
  have h := Diagram.tensor_single (Generator.of c x) (Fintype.equivFin L)
    (fun l => congrArg c (Equiv.symm_apply_apply _ l)) T I
    (k := fun l => I ((Fintype.equivFin L).symm l))
  exact h fun l => congrArg (fun l => (I l).val) (Equiv.symm_apply_apply _ l)

/-- A vanishing combination of states has vanishing combination of tensors. -/
theorem sum_smul_tensor (hT : S.Realises T) {L : Type} [Fintype L] {c : L → G} {t : ℕ}
    (D : Fin t → GenDiagram X c) (x : Fin t → State X c) (β : Fin t → ℂ)
    (hD : ∀ j, S.ClosesTo (D j) (x j)) (hx : S.Vanishes x β) :
    ∑ j, β j • (D j).tensor T = 0 :=
  hT _ _ _ D β (isNegligible_of_vanishes hD hx)

/-- Every diagram that puts in a state has its tensor. -/
theorem eq_stateTensor (hT : S.Realises T) {L : Type} [Fintype L] {c : L → G}
    {D : GenDiagram X c} {x : State X c} (hD : S.ClosesTo D x) (I : Index S.dim c) :
    D.tensor T I = S.stateTensor T c x I := by
  have h := congrFun (sum_smul_tensor hT ![D, stateDiagram c x] ![x, x] ![1, -1]
    (Fin.forall_fin_two.2 ⟨hD, closesTo_stateDiagram c x⟩)
    fun z => by simp [Fin.sum_univ_two]) I
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
    Pi.smul_apply, Pi.zero_apply, smul_eq_mul, one_mul, neg_one_mul, ← sub_eq_add_neg,
    sub_eq_zero] at h
  exact h

/-- Relabelling the legs of a state relabels its tensor. -/
theorem stateTensor_relabel (hT : S.Realises T) {L M : Type} [Fintype L] [Fintype M] {c : L → G}
    {d : M → G} (σ : L ≃ M) (h : ∀ l, d (σ l) = c l) (x : State X c) (I : Index S.dim d) :
    S.stateTensor T d (x ≫ (TensorReconstruction.relabel σ h).hom) I =
      S.stateTensor T c x fun l => Fin.cast (congrArg S.dim (h l)) (I (σ l)) := by
  have hs : ∀ m, (Generator.of c x).colour ((σ.symm.trans (Fintype.equivFin L)) m) = d m :=
    fun m => ((congrArg c (Equiv.symm_apply_apply _ _)).trans (h (σ.symm m)).symm).trans
      (congrArg d (σ.apply_symm_apply m))
  rw [← eq_stateTensor hT (closesTo_of x σ h hs) I, stateTensor_apply]
  exact Diagram.tensor_single _ _ _ T I fun m => congrArg (fun m => (I m).val) (by
    show σ ((Fintype.equivFin L).symm (Fintype.equivFin L (σ.symm m))) = m
    simp)

/-- The tensor of a product of states is the product of the tensors. -/
theorem stateTensor_mul (hT : S.Realises T) {L M : Type} [Fintype L] [Fintype M] {c : L → G}
    {d : M → G} (x : State X c) (y : State X d) (I : Index S.dim c) (J : Index S.dim d) :
    S.stateTensor T (Sum.elim c d) (mulState x y) (joinIndex I J) =
      S.stateTensor T c x I * S.stateTensor T d y J := by
  let f : Unit ⊕ Unit → Generator X :=
    Sum.elim (fun _ => Generator.of c x) fun _ => Generator.of d y
  let φ : L ⊕ M ≃ GenLegs f :=
    (((Fintype.equivFin L).trans (legsSingle (Generator.of c x))).sumCongr
      ((Fintype.equivFin M).trans (legsSingle (Generator.of d y)))).trans (legsSum _ _)
  have hφ : ∀ l, genColour f (φ l) = Sum.elim c d l := by
    rintro (l | l) <;> exact congrArg _ (Equiv.symm_apply_apply _ l)
  have hφ' : ∀ q, Sum.elim c d (φ.symm q) = genColour f q := fun q =>
    (hφ _).symm.trans (congrArg _ (φ.apply_symm_apply q))
  let D : GenDiagram X (Sum.elim c d) :=
    ⟨Unit ⊕ Unit, inferInstance, f, φ, id, φ.injective, fun _ => rfl, fun _ => rfl,
      fun q => iff_of_true rfl (φ.surjective q), hφ⟩
  have hc := closesTo_open (S := S) D φ (fun _ => rfl) hφ'
    ((isFamily_single (Generator.of c x)).mul (isFamily_single (Generator.of d y)))
  have hst : ((mulState ((Generator.of c x).state ≫ (TensorReconstruction.relabel
      (legsSingle _)
      (genColour_legsSingle (Generator.of c x))).hom)
      ((Generator.of d y).state ≫ (TensorReconstruction.relabel
      (legsSingle _)
      (genColour_legsSingle (Generator.of d y))).hom)) ≫
      (TensorReconstruction.relabel (legsSum _ _) (genColour_legsSum _ _)).hom) ≫
      (TensorReconstruction.relabel φ.symm hφ').hom = mulState x y := by
    have h₁ : ∀ l, genColour (fun _ : Unit => Generator.of c x)
        (((Fintype.equivFin L).trans (legsSingle (Generator.of c x))) l) = c l :=
      fun l => congrArg c (Equiv.symm_apply_apply _ l)
    have h₂ : ∀ l, genColour (fun _ : Unit => Generator.of d y)
        (((Fintype.equivFin M).trans (legsSingle (Generator.of d y))) l) = d l :=
      fun l => congrArg d (Equiv.symm_apply_apply _ l)
    have hs : ∀ l, Sum.elim (genColour fun _ : Unit => Generator.of c x)
        (genColour fun _ : Unit => Generator.of d y)
        (((Fintype.equivFin L).trans (legsSingle (Generator.of c x))).sumCongr
          ((Fintype.equivFin M).trans (legsSingle (Generator.of d y))) l) = Sum.elim c d l := by
      rintro (l | l)
      exacts [h₁ l, h₂ l]
    have e₁ : (Generator.of c x).state ≫ (TensorReconstruction.relabel (legsSingle _)
        (genColour_legsSingle (Generator.of c x))).hom =
        x ≫ (TensorReconstruction.relabel _ h₁).hom :=
      comp_relabel_relabel x _ _ (fun _ => rfl) h₁
    have e₂ : (Generator.of d y).state ≫ (TensorReconstruction.relabel (legsSingle _)
        (genColour_legsSingle (Generator.of d y))).hom =
        y ≫ (TensorReconstruction.relabel _ h₂).hom :=
      comp_relabel_relabel y _ _ (fun _ => rfl) h₂
    rw [e₁, e₂, ← mulState_relabel x y _ _ h₁ h₂ hs]
    refine (congrArg (· ≫ (TensorReconstruction.relabel φ.symm hφ').hom)
      (comp_relabel_relabel (mulState x y) hs _ (υ := φ) (fun _ => rfl) hφ)).trans ?_
    exact comp_relabel_cancel (mulState x y) hφ hφ' (fun l => φ.symm_apply_apply l)
  rw [← eq_stateTensor hT (hst ▸ hc) (joinIndex I J), stateTensor_apply, stateTensor_apply,
    tensor_of_open D φ (fun _ => rfl) hφ', Fintype.prod_sum_type, Fintype.prod_unique,
    Fintype.prod_unique]
  rfl

/-- The tensor of a cut state is the contraction with the matching tensor. -/
theorem stateTensor_cut (hT : S.Realises T) {P K : Type} [Fintype P] [DecidableEq P] [Fintype K]
    {p : P → G} {k : K → G} {π : P → P} {δ : State X p} (hδ : S.IsPairing p π δ)
    (z : State X (Sum.elim p k)) (I : Index S.dim k) :
    S.stateTensor T k (z ≫ cutLeft (S.dag δ)) I = ∑ J : Index S.dim p,
      matchTensor S.dim p π J * S.stateTensor T (Sum.elim p k) z (joinIndex J I) := by
  classical
  let v := Generator.of (Sum.elim p k) z
  let φ : P ⊕ K ≃ GenLegs fun _ : Unit => v :=
    (Fintype.equivFin (P ⊕ K)).trans (legsSingle v)
  have hφ : ∀ l, genColour (fun _ : Unit => v) (φ l) = Sum.elim p k l := fun l =>
    congrArg (Sum.elim p k) (Equiv.symm_apply_apply _ l)
  have hπ := hδ.isMatching
  obtain ⟨pr, hpr⟩ : ∃ pr : (GenLegs fun _ : Unit => v) → GenLegs fun _ : Unit => v,
      ∀ l, pr (φ l) = φ (Sum.map π id l) :=
    ⟨fun q => φ (Sum.map π id (φ.symm q)), fun l =>
      congrArg (fun l => φ (Sum.map π id l)) (φ.symm_apply_apply l)⟩
  let D : GenDiagram X k :=
    ⟨Unit, inferInstance, fun _ => v, fun i => φ (Sum.inr i), pr,
      fun i j e => Sum.inr_injective (φ.injective e),
      φ.forall_congr_right.1 fun l => by
        show pr (pr (φ l)) = φ l
        rw [hpr, hpr]
        rcases l with l | l
        · exact congrArg (fun l => φ (Sum.inl l)) (hπ.involutive l)
        · rfl,
      φ.forall_congr_right.1 fun l => by
        show genColour (fun _ : Unit => v) (pr (φ l)) = genColour (fun _ : Unit => v) (φ l)
        rw [hpr, hφ, hφ]
        rcases l with l | l
        exacts [hπ.colour l, rfl],
      φ.forall_congr_right.1 fun l => by
        show pr (φ l) = φ l ↔ φ l ∈ Set.range fun i => φ (Sum.inr i)
        rw [hpr]
        rcases l with l | l
        · refine iff_of_false (fun e => hπ.apply_ne l (Sum.inl_injective (φ.injective e))) ?_
          rintro ⟨i, e⟩
          exact Sum.inr_ne_inl (φ.injective e)
        · exact iff_of_true rfl ⟨l, rfl⟩,
      fun i => hφ (Sum.inr i)⟩
  have hc := closesTo (S := S) D φ (fun _ => rfl) (p := p)
    (fun q => (hφ _).symm.trans (congrArg _ (φ.apply_symm_apply q)))
    (fun l => hpr (Sum.inl l)) hδ (isFamily_single v)
  have hl : ∀ q, Sum.elim p k (φ.symm q) = genColour (fun _ : Unit => v) q := fun q =>
    (hφ _).symm.trans (congrArg _ (φ.apply_symm_apply q))
  have hz : (v.state ≫ (TensorReconstruction.relabel (legsSingle v)
      (genColour_legsSingle v)).hom) ≫ (TensorReconstruction.relabel φ.symm hl).hom = z :=
    (congrArg (· ≫ (TensorReconstruction.relabel φ.symm hl).hom)
      (comp_relabel_relabel z _ _ (υ := φ) (fun _ => rfl) hφ)).trans
      (comp_relabel_cancel z hφ hl fun l => φ.symm_apply_apply l)
  rw [hz] at hc
  rw [← eq_stateTensor hT hc I]
  refine (tensor_eq_sum D φ (fun _ => rfl) hl (π := π) (fun l => hpr (Sum.inl l)) T I).trans
    (Finset.sum_congr rfl fun J _ => ?_)
  rw [stateTensor_apply, Fintype.prod_unique]
  rfl

/-- Without legs the tensor of a scalar state is its value. -/
theorem stateTensor_scalar (hT : S.Realises T) {L : Type} [Fintype L] [IsEmpty L] (c : L → G)
    (s : 𝟙_ C ⟶ 𝟙_ C) (I : Index S.dim c) :
    S.stateTensor T c (s ≫ emptyState c) I = S.value s := by
  classical
  let D : GenDiagram X c :=
    ⟨Empty, inferInstance, fun i => i.elim, fun l => isEmptyElim l, fun q => q.1.elim,
      fun l => isEmptyElim l, fun q => q.1.elim, fun q => q.1.elim, fun q => q.1.elim,
      fun l => isEmptyElim l⟩
  have hD : S.ClosesTo D (emptyState c) := by
    have e := closesTo_open (S := S) D (Equiv.equivOfIsEmpty L _) (fun l => isEmptyElim l)
      (fun q => q.1.elim) (IsFamily.nil _)
    convert e using 1
    have := (IsPairing.nil (S := S) (genColour D.state) id).relabel
      (Equiv.equivOfIsEmpty L (GenLegs D.state)).symm (ρ := id) (d := c) (fun q => q.1.elim)
      fun q => q.1.elim
    exact (IsPairing.nil c id).unique this
  have hD' := closesTo_stateDiagram (S := S) c (s ≫ emptyState c)
  have h := congrFun (sum_smul_tensor hT ![stateDiagram c (s ≫ emptyState c), D]
    ![s ≫ emptyState c, emptyState c] ![1, -S.value s]
    (Fin.forall_fin_two.2 ⟨hD', hD⟩) fun w => by
      simp [Fin.sum_univ_two, Seed.pair, Category.assoc, S.value_comp]) I
  have h1 : D.tensor T I = 1 := by
    rw [tensor_of_open D (Equiv.equivOfIsEmpty L _) (fun l => isEmptyElim l) fun q => q.1.elim]
    exact Finset.prod_eq_one fun i => i.elim
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
    Pi.smul_apply, Pi.zero_apply, smul_eq_mul, one_mul, h1, mul_one, ← sub_eq_add_neg,
    sub_eq_zero] at h
  exact h

/-- Countably many spanning states give tensors for all states. -/
theorem exists_stateModel_of_spanning
    (hB : ∃ B : Set (Generator X), B.Countable ∧ ∀ v : Generator X,
      ∃ (t : ℕ) (b : Fin t → State X v.colour) (β : Fin t → ℂ),
        (∀ j, (⟨v.arity, v.colour, b j⟩ : Generator X) ∈ B) ∧
          S.Vanishes (Fin.cons v.state b) (Fin.cons (-1) β)) :
    Nonempty S.StateModel := by
  obtain ⟨B, hBc, hspan⟩ := hB
  have : Countable B := hBc.to_subtype
  have hsingle : ∀ (v : Generator X),
      S.ClosesTo (Diagram.single v (Equiv.refl _) fun _ => rfl) v.state := fun v => by
    have e := closesTo_single (S := S) v (Equiv.refl _) (fun _ => rfl) fun _ => rfl
    exact (congrArg (S.ClosesTo _) (comp_relabel_self v.state (σ := (Equiv.refl _).symm)
      (fun _ => rfl) _)).mp e
  obtain ⟨T, hT⟩ := (isInvariant_closedValue (S := S)).exists_tensor B fun v => by
    obtain ⟨t, b, β, hb, hv⟩ := hspan v
    refine ⟨t, fun j => ⟨_, hb j⟩, fun _ => Equiv.refl _, fun _ _ => rfl, β,
      isNegligible_of_vanishes (x := Fin.cons v.state b) (Fin.cases ?_ fun j => ?_) hv⟩
    · exact hsingle v
    · exact hsingle ⟨v.arity, v.colour, b j⟩
  exact ⟨{ tensor := S.stateTensor T
           tensor_relabel := stateTensor_relabel hT
           tensor_mul := stateTensor_mul hT
           tensor_cut := stateTensor_cut hT
           tensor_scalar := stateTensor_scalar hT }⟩

/-- A seed with countably many colours has a state model. -/
theorem exists_stateModel [Countable G] (S : Seed X) : Nonempty S.StateModel :=
  exists_stateModel_of_spanning (exists_countable_spanning S)

end Seed

end TensorReconstruction
