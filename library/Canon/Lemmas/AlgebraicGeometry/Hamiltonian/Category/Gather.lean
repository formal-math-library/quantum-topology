/-
Hamiltonian algebras of copies of a group as Hamiltonian algebras of two powers.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Category.Relation
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Category.Transport

/-!
# Hamiltonian algebras of powers

A Hamiltonian algebra with incoming and outgoing copies of `G` is the same as one whose source and
target are powers of `G`.

## Main definitions

* `HamiltonianAlgebra.gather`, `HamiltonianAlgebra.scatter`: the two constructions.

## Main results

* `HamiltonianAlgebra.scatter_gather`, `HamiltonianAlgebra.gather_scatter`: they are inverse.
* `HamiltonianAlgebra.isomorphic_gather`, `HamiltonianAlgebra.isCompositeThrough_gather`,
  `HamiltonianAlgebra.isomorphic_gather_external`: isomorphisms, composites and products are those
  of the powers.
-/

noncomputable section

open TensorProduct HopfAlgebra ComplexAlgebraicGroup FurtherTheorems.MooreTachikawa
open FurtherNotions.Hamiltonian
open GarsideBaxter.MooreTachikawa (isomorphic_refl map_mem_radical)

namespace HamiltonianAlgebra

section Relates

variable {σ : Type} {a : σ → ComplexAlgebraicGroup} {X Y W Z : HamiltonianAlgebra a}

/-- Two groups of a Hamiltonian algebra commute. -/
theorem commutingActions_of_ne (X : HamiltonianAlgebra a) {s t : σ} (h : s ≠ t) :
    CommutingActions (X.action s) (X.action t) :=
  ⟨X.act_comm s t h, X.act_comoment s t h, X.act_comoment t s h.symm⟩

/-- An isomorphism is one whose graph the actions respect. -/
theorem isomorphic_iff_relates : X.Isomorphic Y ↔ ∃ e : X.carrier ≃ₐ[ℂ] Y.carrier,
    (∀ x y, e (X.poisson.bracket x y) = Y.poisson.bracket (e x) (e y)) ∧
      ∀ s, Relates (e · = ·) (X.action s) (Y.action s) :=
  isomorphic_iff.trans <| exists_congr fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h s ↦ ⟨fun g x _ hxy ↦ hxy ▸ h.1 s g x, h.2 s⟩,
      fun h ↦ ⟨fun s g _ ↦ (h s).act g rfl, fun s ↦ (h s).comoment⟩⟩

/-- A subquotient is one whose map the actions respect. -/
theorem isSubquotient_iff_relates {I : Ideal W.carrier} {S M : Subalgebra ℂ W.carrier}
    {π : M →ₐ[ℂ] Z.carrier} : IsSubquotient W Z I S π ↔ ((∀ x, ∃ z, z.1 ∈ S ∧ π z = x) ∧
      (∀ z, π z = 0 ↔ z.1 ∈ I) ∧ ∀ z w, z.1 ∈ S → w.1 ∈ S →
        ∃ r : M, r.1 = W.poisson.bracket z.1 w.1 ∧ π r = Z.poisson.bracket (π z) (π w)) ∧
      ∀ s, Relates (fun w y ↦ ∃ r : M, r.1 = w ∧ π r = y) (W.action s) (Z.action s) := by
  refine ⟨fun h ↦ ⟨⟨h.exists_mem, h.eq_zero_iff, h.bracket⟩, fun s ↦ ⟨?_, h.comoment s⟩⟩,
    fun h ↦ ⟨h.1.1, h.1.2.1, h.1.2.2, fun s g z ↦ (h.2 s).act g ⟨z, rfl, rfl⟩,
      fun s ↦ (h.2 s).comoment⟩⟩
  rintro g _ _ ⟨r, rfl, rfl⟩
  exact h.act s g r

end Relates

variable {G : ComplexAlgebraicGroup} {ι κ τ : Type}

section Gather

variable (X : HamiltonianAlgebra fun _ : ι ⊕ κ ↦ G)

theorem pairwise_inl :
    Pairwise fun i j ↦ CommutingActions (X.action (.inl i)) (X.action (.inl j)) :=
  fun _ _ h ↦ X.commutingActions_of_ne (Sum.inl_injective.ne h)

theorem pairwise_inr :
    Pairwise fun i j ↦ CommutingActions (X.action (.inr i)) (X.action (.inr j)) :=
  fun _ _ h ↦ X.commutingActions_of_ne (Sum.inr_injective.ne h)

variable [Finite ι] [Finite κ]

/-- One action of each of two powers, by the actions of the factors. -/
abbrev gather : Between (power G ι) (power G κ) :=
  ofCommuting (a := powerAction _ X.pairwise_inl) (b := powerAction _ X.pairwise_inr)
    (commutingActions_powerAction _ fun _ ↦ (commutingActions_powerAction _ fun _ ↦
      X.commutingActions_of_ne Sum.inr_ne_inl).symm)

theorem pullAction_source_gather (i : ι) :
    pullAction (inclusion G i) X.gather.source = X.action (.inl i) :=
  pullAction_inclusion_powerAction _ X.pairwise_inl i

theorem pullAction_target_gather (k : κ) :
    pullAction (inclusion G k) X.gather.target = X.action (.inr k) :=
  pullAction_inclusion_powerAction _ X.pairwise_inr k

end Gather

/-- A source and a target respect a relation. -/
theorem forall_relates_between_iff {G H : ComplexAlgebraicGroup} {U V : Between G H}
    {R : U.carrier → V.carrier → Prop} : (∀ s, Relates R (U.action s) (V.action s)) ↔
      Relates R U.source V.source ∧ Relates R U.target V.target :=
  ⟨fun h ↦ ⟨h (.inl ()), h (.inr ())⟩, fun h ↦ Sum.rec (fun _ ↦ h.1) fun _ ↦ h.2⟩

/-- Equal actions give isomorphic Hamiltonian algebras. -/
theorem isomorphic_of_eq {G H : ComplexAlgebraicGroup} {A : Type} [CommRing A] [Algebra ℂ A]
    {P : PoissonAlgebra ℂ A} {a a' : HamiltonianAction P G} {b b' : HamiltonianAction P H}
    (ha : a = a') (hb : b = b') (h : CommutingActions a b) (h' : CommutingActions a' b') :
    (ofCommuting h).Isomorphic (ofCommuting h') := by
  subst ha hb
  exact isomorphic_refl _

variable [Finite ι] [Finite κ] [Finite τ]

/-- Isomorphisms are those of the powers. -/
theorem isomorphic_gather {X Y : HamiltonianAlgebra fun _ : ι ⊕ κ ↦ G} :
    X.gather.Isomorphic Y.gather ↔ X.Isomorphic Y := by
  rw [isomorphic_iff_relates, isomorphic_iff_relates]
  refine exists_congr fun e ↦ and_congr_right fun _ ↦ ?_
  have hR := isAdditive_algEquiv e
  exact forall_relates_between_iff.trans <| (and_congr
    (relates_power_iff hR X.pullAction_source_gather Y.pullAction_source_gather)
    (relates_power_iff hR X.pullAction_target_gather Y.pullAction_target_gather)).trans
      ⟨fun h ↦ Sum.rec h.1 h.2, fun h ↦ ⟨fun i ↦ h (.inl i), fun k ↦ h (.inr k)⟩⟩

/-- Relabelling the incoming factors permutes the factors of the source. -/
theorem gather_reindex {ι' : Type} [Finite ι'] (X : HamiltonianAlgebra fun _ : ι ⊕ κ ↦ G)
    (σ : ι' ≃ ι) : (gather (X.reindex (σ.sumCongr (Equiv.refl κ)))).Isomorphic
      (X.gather.pullSource (powerCongr G σ).symm.toBialgHom) := by
  have hs := powerAction_comp X.pairwise_inl σ fun _ _ h ↦
    X.commutingActions_of_ne (Sum.inl_injective.ne (σ.injective.ne h))
  have h := X.gather.commutingActions.pullSource (powerCongr G σ).symm.toBialgHom
  exact isomorphic_of_eq hs rfl (hs ▸ h) h

/-- With one factor on each side nothing changes. -/
theorem gather_unique (X : HamiltonianAlgebra fun _ : ι ⊕ κ ↦ G) (σ : Unit ≃ ι) (σ' : Unit ≃ κ) :
    ((X.reindex (σ.sumCongr σ')).split.pullTarget
      (powerUnique G (σ' ()) fun j ↦ (σ'.apply_symm_apply j).symm).toBialgHom).Isomorphic
      (X.gather.pullSource
        (powerUnique G (σ ()) fun j ↦ (σ.apply_symm_apply j).symm).symm.toBialgHom) := by
  have hs : X.action (.inl (σ ())) = pullAction (powerUnique G (σ ()) fun j ↦
      (σ.apply_symm_apply j).symm).symm.toBialgHom X.gather.source := by
    rw [powerUnique_symm, pullAction_source_gather]
  have ht := pullAction_powerUnique X.pairwise_inr (σ' ()) fun j ↦ (σ'.apply_symm_apply j).symm
  have h := (X.commutingActions_of_ne (Sum.inl_ne_inr (a := σ ()) (b := σ' ()))).pullTarget
    (powerUnique G (σ' ()) fun j ↦ (σ'.apply_symm_apply j).symm).toBialgHom
  have := isomorphic_of_eq hs ht h (X.gather.commutingActions.pullSource _)
  exact this

/-- The product of two Hamiltonian algebras, with the graph of an isomorphism. -/
theorem isProduct_iff_relates {σ σ' ρ : Type} {a : ρ → ComplexAlgebraicGroup} {p : σ → ρ}
    {q : σ' → ρ} {X : HamiltonianAlgebra fun s ↦ a (p s)} {Y : HamiltonianAlgebra fun s ↦ a (q s)}
    {Z : HamiltonianAlgebra a} : X.IsProduct Y Z ↔ Function.Bijective (Sum.elim p q) ∧
      ∃ e : X.carrier ⊗[ℂ] Y.carrier ≃ₐ[ℂ] Z.carrier,
        (∀ u v, e ((X.poisson.tensorProduct Y.poisson).bracket u v) =
          Z.poisson.bracket (e u) (e v)) ∧
        (∀ s, Relates (e · = ·) ((X.action s).extendLeft Y.poisson) (Z.action (p s))) ∧
          ∀ s, Relates (e · = ·) ((Y.action s).extendRight X.poisson) (Z.action (q s)) := by
  refine and_congr_right fun _ ↦ exists_congr fun e ↦ and_congr_right fun _ ↦
    ⟨fun ⟨h₁, h₂, h₃, h₄, _⟩ ↦ ⟨fun s ↦ ⟨?_, h₃ s⟩, fun s ↦ ⟨?_, h₄ s⟩⟩, fun h ↦
      ⟨fun s g u ↦ (h.1 s).act g rfl, fun s g u ↦ (h.2 s).act g rfl, fun s ↦ (h.1 s).comoment,
        fun s ↦ (h.2 s).comoment, fun h ↦ h.elim⟩⟩
  · rintro g x _ rfl
    exact h₁ s g x
  · rintro g x _ rfl
    exact h₂ s g x

section External

variable {ι' κ' ρ μ : Type} [Finite ι'] [Finite κ'] [Finite ρ] [Finite μ]

/-- Products are those of the powers. -/
theorem isomorphic_gather_external {X : HamiltonianAlgebra fun _ : ι ⊕ κ ↦ G}
    {Y : HamiltonianAlgebra fun _ : ι' ⊕ κ' ↦ G} {Z : HamiltonianAlgebra fun _ : ρ ⊕ μ ↦ G}
    (e : ι ⊕ ι' ≃ ρ) (e' : κ ⊕ κ' ≃ μ) :
    ((X.gather.external Y.gather).pullTarget (powerSum G e').toBialgHom).Isomorphic
        (Z.gather.pullSource (powerSum G e).symm.toBialgHom) ↔
      IsProduct (K := fun _ ↦ G) (p := Sum.map (fun i ↦ e (.inl i)) fun i ↦ e' (.inl i))
        (q := Sum.map (fun i ↦ e (.inr i)) fun i ↦ e' (.inr i)) X Y Z := by
  have hbij : Function.Bijective (Sum.elim (Sum.map (fun i ↦ e (.inl i)) fun i ↦ e' (.inl i))
      (Sum.map (fun i ↦ e (.inr i)) fun i ↦ e' (.inr i))) := by
    convert ((Equiv.sumSumSumComm ι κ ι' κ').trans (e.sumCongr e')).bijective using 1
    funext x
    rcases x with (_ | _) | (_ | _) <;> rfl
  rw [isomorphic_iff_relates, isProduct_iff_relates, and_iff_right hbij]
  refine exists_congr fun f ↦ and_congr_right fun _ ↦ forall_relates_between_iff.trans ?_
  have hR := isAdditive_algEquiv f
  have h₁ := relates_external_iff hR e X.pullAction_source_gather Y.pullAction_source_gather
    Z.pullAction_source_gather
  have h₂ := relates_external_iff hR e' X.pullAction_target_gather Y.pullAction_target_gather
    Z.pullAction_target_gather
  refine (and_congr h₁ ((relates_pullAction_iff _).trans h₂)).trans ?_
  exact ⟨fun h ↦ ⟨Sum.rec h.1.1 h.2.1, Sum.rec h.1.2 h.2.2⟩, fun h ↦
    ⟨⟨fun i ↦ h.1 (.inl i), fun i ↦ h.2 (.inl i)⟩, fun i ↦ h.1 (.inr i), fun i ↦ h.2 (.inr i)⟩⟩

end External

section Composition

variable {X : HamiltonianAlgebra (Sum.elim (fun _ : ι ↦ G) fun _ : κ ↦ G)}
  {Y : HamiltonianAlgebra (Sum.elim (fun _ : κ ↦ G) fun _ : τ ↦ G)}
  {Z : HamiltonianAlgebra (Sum.elim (fun _ : ι ↦ G) fun _ : τ ↦ G)}
  {s₁ : HamiltonianAction X.poisson (power G ι)} {t₁ : HamiltonianAction X.poisson (power G κ)}
  {s₂ : HamiltonianAction Y.poisson (power G κ)} {t₂ : HamiltonianAction Y.poisson (power G τ)}
  {s₃ : HamiltonianAction Z.poisson (power G ι)} {t₃ : HamiltonianAction Z.poisson (power G τ)}
  (h₁ : CommutingActions s₁ t₁) (h₂ : CommutingActions s₂ t₂) (h₃ : CommutingActions s₃ t₃)
  (hs₁ : ∀ i, pullAction (inclusion G i) s₁ = X.action (.inl i))
  (ht₁ : ∀ k, pullAction (inclusion G k) t₁ = X.action (.inr k))
  (hs₂ : ∀ k, pullAction (inclusion G k) s₂ = Y.action (.inl k))
  (ht₂ : ∀ m, pullAction (inclusion G m) t₂ = Y.action (.inr m))
  (hs₃ : ∀ i, pullAction (inclusion G i) s₃ = Z.action (.inl i))
  (ht₃ : ∀ m, pullAction (inclusion G m) t₃ = Z.action (.inr m))

include ht₁ hs₂ in
omit [Finite ι] [Finite τ] in
/-- A middle group as a factor of the middle power. -/
theorem pullAction_middleAction (k : κ) : pullAction (inclusion G k)
    (middleAction (ofCommuting h₁) (ofCommuting h₂) ()) = middleAction X Y k :=
  (pullAction_tensor _ _ _).trans (congrArg₂ HamiltonianAction.tensor (ht₁ k) (hs₂ k))

include ht₁ hs₂ in
omit [Finite ι] [Finite τ] in
/-- The zero fibre of the moment map of the middle power is that of the middle groups. -/
theorem momentIdeal_ofCommuting :
    momentIdeal (ofCommuting h₁) (ofCommuting h₂) = momentIdeal X Y := by
  have hmid := pullAction_middleAction h₁ h₂ ht₁ hs₂
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
  · have hrel : ∀ k, Relates (fun x (_ : X.carrier ⊗[ℂ] Y.carrier) ↦ x ∈ momentIdeal X Y)
        (middleAction X Y k) (middleAction X Y k) := fun k ↦ ⟨fun g x _ h ↦ by
      rw [middleAction_act]
      exact diagonalAct_mem_momentIdeal (X := X) (Y := Y) k g h,
        comoment_mem_momentIdeal (X := X) (Y := Y) k⟩
    have hadd : IsAdditive fun x (_ : X.carrier ⊗[ℂ] Y.carrier) ↦ x ∈ momentIdeal X Y :=
      ⟨zero_mem _, fun {_ _ _ _} ↦ add_mem⟩
    have h := (relates_power_iff hadd hmid hmid).2 hrel
    rintro _ ⟨⟨_, ζ⟩, rfl⟩
    exact h.comoment ζ
  · rintro _ ⟨⟨k, ξ⟩, rfl⟩
    have := comoment_mem_momentIdeal (X := ofCommuting h₁) (Y := ofCommuting h₂) ()
      (PointDerivation.map (inclusion G k) ξ)
    rwa [← pullAction_comoment, hmid] at this

include ht₁ hs₂ in
omit [Finite ι] [Finite τ] in
/-- The middle power and the middle groups leave the same functions invariant modulo an ideal that
they preserve. -/
theorem invariantsModulo_ofCommuting {I : Ideal (X.carrier ⊗[ℂ] Y.carrier)}
    (hI : ∀ k g, ∀ z ∈ I, diagonalAct X Y k g z ∈ I) :
    invariantsModulo (ofCommuting h₁) (ofCommuting h₂) I = invariantsModulo X Y I := by
  have h := fun z ↦ act_sub_mem_iff (pullAction_middleAction h₁ h₂ ht₁ hs₂) (I := I) (x := z)
    fun k g z ↦ by
      rw [middleAction_act]
      exact hI k g z
  simp only [middleAction_act] at h
  exact SetLike.ext fun z ↦ (forall_const Unit).trans (h z)

include hs₁ ht₂ hs₃ ht₃ in
omit [Finite κ] in
/-- The groups left after a composition act on a quotient as their powers do. -/
theorem isSubquotient_ofCommuting_iff {I : Ideal (X.carrier ⊗[ℂ] Y.carrier)}
    {S M : Subalgebra ℂ (X.carrier ⊗[ℂ] Y.carrier)} {π : M →ₐ[ℂ] Z.carrier} :
    IsSubquotient (outer (ofCommuting h₁) (ofCommuting h₂)) (ofCommuting h₃) I S π ↔
      IsSubquotient (outer X Y) Z I S π := by
  have hR : IsAdditive fun (w : X.carrier ⊗[ℂ] Y.carrier) y ↦ ∃ r : M, r.1 = w ∧ π r = y :=
    ⟨⟨0, rfl, map_zero π⟩, by
      rintro _ _ _ _ ⟨r, rfl, rfl⟩ ⟨s, rfl, rfl⟩
      exact ⟨r + s, rfl, map_add π r s⟩⟩
  have hs := relates_power_iff hR (c := s₁.extendLeft Y.poisson) (fun i ↦
    (pullAction_extendLeft _ _).trans (congrArg (HamiltonianAction.extendLeft · Y.poisson) (hs₁ i)))
    hs₃
  have ht := relates_power_iff hR (c := t₂.extendRight X.poisson) (fun i ↦
    (pullAction_extendRight _ _).trans (congrArg (HamiltonianAction.extendRight X.poisson) (ht₂ i)))
    ht₃
  refine isSubquotient_iff_relates.trans (Iff.trans (and_congr_right fun _ ↦
    forall_relates_between_iff.trans ((and_congr hs ht).trans ?_))
      (isSubquotient_iff_relates (W := outer X Y) (Z := Z)).symm)
  exact ⟨fun h ↦ Sum.rec h.1 h.2, fun h ↦ ⟨fun i ↦ h (.inl i), fun k ↦ h (.inr k)⟩⟩

include hs₁ ht₁ hs₂ ht₂ hs₃ ht₃ in
/-- Composites are those of the powers. -/
theorem isCompositeThrough_ofCommuting_iff {reduced : Prop} :
    IsCompositeThrough reduced (ofCommuting h₁) (ofCommuting h₂) (ofCommuting h₃) ↔
      IsCompositeThrough reduced X Y Z := by
  have hI : ∀ k g, ∀ z ∈ momentIdeal X Y, diagonalAct X Y k g z ∈ momentIdeal X Y := fun k g _ ↦
    diagonalAct_mem_momentIdeal (X := X) (Y := Y) k g
  have hinv := invariantsModulo_ofCommuting h₁ h₂ ht₁ hs₂ hI
  have hinv' := invariantsModulo_ofCommuting h₁ h₂ ht₁ hs₂ (I := (momentIdeal X Y).radical)
    fun k g _ ↦ map_mem_radical (diagonalAct X Y k g) (hI k g)
  have hmom := momentIdeal_ofCommuting h₁ h₂ ht₁ hs₂
  refine and_congr (imp_congr_right fun _ ↦ ?_) (imp_congr_right fun _ ↦ ?_)
  · rw [isReducedComposite_iff, isReducedComposite_iff, hmom, hinv, hinv']
    exact exists_congr fun π ↦ isSubquotient_ofCommuting_iff h₁ h₂ h₃ hs₁ ht₂ hs₃ ht₃
  · rw [isComposite_iff, isComposite_iff, hmom, hinv]
    exact exists_congr fun π ↦ isSubquotient_ofCommuting_iff h₁ h₂ h₃ hs₁ ht₂ hs₃ ht₃

end Composition

/-- **Composition over powers.**  Composites are those of the powers. -/
theorem isCompositeThrough_gather {reduced : Prop} {X : HamiltonianAlgebra fun _ : ι ⊕ κ ↦ G}
    {Y : HamiltonianAlgebra fun _ : κ ⊕ τ ↦ G} {Z : HamiltonianAlgebra fun _ : ι ⊕ τ ↦ G} :
    IsCompositeThrough reduced X.gather Y.gather Z.gather ↔
      IsCompositeThrough reduced X.split Y.split Z.split :=
  isCompositeThrough_ofCommuting_iff (X := X.split) (Y := Y.split) (Z := Z.split) _ _ _
    X.pullAction_source_gather X.pullAction_target_gather Y.pullAction_source_gather
    Y.pullAction_target_gather Z.pullAction_source_gather Z.pullAction_target_gather

section Scatter

/-- Two factors of a numbered power commute. -/
theorem commutingActions_finInclusion {A : Type} [CommRing A] [Algebra ℂ A]
    {P : PoissonAlgebra ℂ A} : ∀ {n : ℕ} (c : HamiltonianAction P (finPower G n)) {i j}, i ≠ j →
      CommutingActions (pullAction (finInclusion G i) c) (pullAction (finInclusion G j) c)
  | n + 1, c, i, j, h => by
    let c' : HamiltonianAction P (prodGroup G (finPower G n)) := c
    have hs : ∀ i : Fin n, pullAction (finInclusion G i.succ) c =
        pullAction (finInclusion G i) (pullAction (inr G (finPower G n)) c') := fun i ↦
      pullAction_comp _ _ c'
    have h₀ : ∀ j : Fin n, CommutingActions (pullAction (finInclusion G 0) c)
        (pullAction (finInclusion G j.succ) c) := fun j ↦ by
      rw [hs]
      exact (commutingActions_pullAction c').pullTarget _
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl h
      | succ j => exact h₀ j
    | succ i =>
      induction j using Fin.cases with
      | zero => exact (h₀ i).symm
      | succ j =>
        rw [hs, hs]
        exact commutingActions_finInclusion _ fun e ↦ h (congrArg Fin.succ e)

/-- Two factors of a power commute. -/
theorem commutingActions_inclusion {A : Type} [CommRing A] [Algebra ℂ A] {P : PoissonAlgebra ℂ A}
    (c : HamiltonianAction P (power G ι)) {i j : ι} (h : i ≠ j) :
    CommutingActions (pullAction (inclusion G i) c) (pullAction (inclusion G j) c) :=
  commutingActions_finInclusion c ((Finite.equivFin ι).injective.ne h)

/-- The actions of the factors of two powers. -/
abbrev scatter (X : Between (power G ι) (power G κ)) : HamiltonianAlgebra fun _ : ι ⊕ κ ↦ G where
  carrier := X.carrier
  poisson := X.poisson
  action
    | .inl i => pullAction (inclusion G i) X.source
    | .inr k => pullAction (inclusion G k) X.target
  act_comm
    | .inl i, .inl j, h => (commutingActions_inclusion X.source fun e ↦ h (congrArg _ e)).act
    | .inl i, .inr k, _ => ((X.commutingActions.pullSource _).pullTarget _).act
    | .inr k, .inl i, _ => ((X.commutingActions.pullSource _).pullTarget _).symm.act
    | .inr i, .inr j, h => (commutingActions_inclusion X.target fun e ↦ h (congrArg _ e)).act
  act_comoment
    | .inl i, .inl j, h =>
      (commutingActions_inclusion X.source fun e ↦ h (congrArg _ e)).act_comoment
    | .inl i, .inr k, _ => ((X.commutingActions.pullSource _).pullTarget _).act_comoment
    | .inr k, .inl i, _ => ((X.commutingActions.pullSource _).pullTarget _).symm.act_comoment
    | .inr i, .inr j, h =>
      (commutingActions_inclusion X.target fun e ↦ h (congrArg _ e)).act_comoment

/-- Hamiltonian algebras with equal actions are equal. -/
theorem mk_congr {σ : Type} {a : σ → ComplexAlgebraicGroup} {A : Type} [CommRing A] [Algebra ℂ A]
    {P : PoissonAlgebra ℂ A} {c d : ∀ s, HamiltonianAction P (a s)} (h : c = d) (h₁ h₂ h₃ h₄) :
    ({ carrier := A, poisson := P, action := c, act_comm := h₁, act_comoment := h₂ } :
      HamiltonianAlgebra a) =
        { carrier := A, poisson := P, action := d, act_comm := h₃, act_comoment := h₄ } := by
  subst h
  rfl

theorem scatter_gather (X : HamiltonianAlgebra fun _ : ι ⊕ κ ↦ G) : X.gather.scatter = X := by
  refine (mk_congr (funext ?_) _ _ _ _).trans X.underlying_eq
  rintro (i | k)
  exacts [X.pullAction_source_gather i, X.pullAction_target_gather k]

theorem gather_scatter (X : Between (power G ι) (power G κ)) : X.scatter.gather = X := by
  refine (mk_congr (funext ?_) _ _ _ _).trans X.underlying_eq
  rintro (_ | _)
  · exact (eq_powerAction _ fun _ ↦ rfl).symm
  · exact (eq_powerAction _ fun _ ↦ rfl).symm

end Scatter

end HamiltonianAlgebra
