/-
Products of finite families of states.
-/
import Canon.Bridge.Proofs.TQFT.Reconstruction.Pairing
import Canon.Lemmas.TQFT.Reconstruction.Partition

/-!
# Products of finite families of states

A generator is a state of a numbered family of colours.  A finite family of generators has a
product state on its legs which does not depend on the order of the factors.

## Main definitions

* `TensorReconstruction.Generator`, `TensorReconstruction.IsFamily`.

## Main results

* `TensorReconstruction.IsFamily.unique`, `TensorReconstruction.exists_isFamily`,
  `TensorReconstruction.IsFamily.mul`.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace TensorReconstruction

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {G : Type}

/-- A state of a numbered family of colours. -/
structure Generator (X : G → C) where
  /-- The number of the legs. -/
  arity : ℕ
  /-- The colours of the legs. -/
  colour : Fin arity → G
  /-- The state. -/
  state : State X colour

variable {X : G → C} {ι ι' : Type}

/-- The legs of a family of generators. -/
abbrev GenLegs (f : ι → Generator X) : Type := Legs Generator.arity f

/-- The colours of the legs of a family of generators. -/
abbrev genColour (f : ι → Generator X) : GenLegs f → G :=
  legColour Generator.arity Generator.colour f

/-- The legs of a family split off those of one member. -/
def legSplit (f : ι → Generator X) (e : Unit ⊕ ι' ≃ ι) :
    Fin (f (e (Sum.inl ()))).arity ⊕ GenLegs (f ∘ e ∘ Sum.inr) ≃ GenLegs f :=
  (((Equiv.uniqueSigma fun u : Unit => Fin (f (e (Sum.inl u))).arity).symm.sumCongr
      (Equiv.refl _)).trans
    (Equiv.sumSigmaDistrib fun s => Fin (f (e s)).arity).symm).trans (legsCongr e f)

omit [SymmetricCategory C] in
/-- Splitting off one member keeps the colours of the legs. -/
theorem genColour_legSplit (f : ι → Generator X) (e : Unit ⊕ ι' ≃ ι) : ∀ l,
    genColour f (legSplit f e l) =
      Sum.elim (f (e (Sum.inl ()))).colour (genColour (f ∘ e ∘ Sum.inr)) l := by
  rintro (_ | _) <;> rfl

/-- The legs of two families side by side. -/
def legsSum (f : ι → Generator X) (g : ι' → Generator X) :
    GenLegs f ⊕ GenLegs g ≃ GenLegs (Sum.elim f g) :=
  (Equiv.sumSigmaDistrib fun s => Fin (Sum.elim f g s).arity).symm

omit [SymmetricCategory C] in
/-- Putting the legs of two families side by side keeps their colours. -/
theorem genColour_legsSum (f : ι → Generator X) (g : ι' → Generator X) : ∀ l,
    genColour (Sum.elim f g) (legsSum f g l) = Sum.elim (genColour f) (genColour g) l := by
  rintro (_ | _) <;> rfl

/-- The legs of equal families. -/
def legsOfEq {f g : ι → Generator X} (h : f = g) : GenLegs f ≃ GenLegs g :=
  Equiv.sigmaCongrRight fun i => finCongr (congrArg Generator.arity (congrFun h i))

omit [SymmetricCategory C] in
/-- Equal families have legs of the same colours. -/
theorem genColour_legsOfEq {f g : ι → Generator X} (h : f = g) (l : GenLegs f) :
    genColour g (legsOfEq h l) = genColour f l := by
  subst h
  rfl

/-- The state is the product of the states of a family. -/
inductive IsFamily : ∀ {ι : Type} [Fintype ι] (f : ι → Generator X),
    State X (genColour f) → Prop
  /-- No factors. -/
  | nil {ι : Type} [Fintype ι] [IsEmpty ι] (f : ι → Generator X) : IsFamily f (emptyState _)
  /-- One more factor. -/
  | step {ι : Type} [Fintype ι] {ι' : Type} [Fintype ι'] {f : ι → Generator X}
      (e : Unit ⊕ ι' ≃ ι) {y : State X (genColour (f ∘ e ∘ Sum.inr))}
      (hy : IsFamily (f ∘ e ∘ Sum.inr) y) :
      IsFamily f (mulState (f (e (Sum.inl ()))).state y ≫
        (relabel (legSplit f e) (genColour_legSplit f e)).hom)

omit [SymmetricCategory C] in
/-- Renumbering the members keeps the colours of the legs. -/
theorem genColour_legsCongr (σ : ι ≃ ι') (f : ι' → Generator X) (l : GenLegs (f ∘ σ)) :
    genColour f (legsCongr σ f l) = genColour (f ∘ σ) l :=
  rfl

variable [Fintype ι] [Fintype ι']

/-- A state equal to the product state of a family is its product state. -/
theorem IsFamily.of_eq {f : ι → Generator X} {x x' : State X (genColour f)} (hx : IsFamily f x)
    (e : x' = x) : IsFamily f x' :=
  e ▸ hx

/-- The product state of a family is carried to that of an equal family. -/
theorem IsFamily.of_funext {f g : ι → Generator X} (h : f = g) {x : State X (genColour f)}
    (hx : IsFamily f x) :
    IsFamily g (x ≫ (relabel (legsOfEq h) (genColour_legsOfEq h)).hom) := by
  subst h
  exact hx.of_eq ((congrArg (x ≫ ·) (relabel_hom_eq_id (fun _ => rfl) _)).trans
    (Category.comp_id x))

/-- Products are kept by renumbering. -/
theorem IsFamily.congr (σ : ι ≃ ι') (f : ι' → Generator X) {x : State X (genColour (f ∘ σ))}
    (hx : IsFamily (f ∘ σ) x) :
    IsFamily f (x ≫ (relabel (legsCongr σ f) (genColour_legsCongr σ f)).hom) := by
  cases hx with
  | nil =>
    have : IsEmpty ι' := σ.symm.isEmpty
    refine (IsFamily.nil f).of_eq ?_
    rw [emptyState, emptyState, ← cancel_mono (emptyIso (X := X) (genColour f)).hom, Category.assoc,
      Iso.inv_hom_id, Iso.inv_comp_eq, Category.comp_id]
    exact Canon.MonoidalElbows.Lab.IsCoh.unique
      ((Canon.MonoidalElbows.Lab.isCoh_cohIso_hom _ _ _ _).comp
        (Canon.MonoidalElbows.Lab.isCoh_cohIso_hom _ _ _ _))
      (isCoh_emptyIso _ (legsCongr σ f) fun _ => rfl)
      (nodup_labIn_word _ (legsCongr σ f).injective)
  | step e hy =>
    refine (IsFamily.step (f := f) (e.trans σ) hy).of_eq ?_
    rw [Category.assoc, relabel_trans]
    exact congrArg (_ ≫ ·) (relabel_hom_congr (by rintro (_ | _) <;> rfl) _ _)

/-- Any member can be brought to the front. -/
theorem IsFamily.exists_front {f : ι → Generator X} {x : State X (genColour f)}
    (hx : IsFamily f x) (a : ι) :
    ∃ (ι' : Type) (_ : Fintype ι') (e : Unit ⊕ ι' ≃ ι) (y : State X (genColour (f ∘ e ∘ Sum.inr))),
      IsFamily (f ∘ e ∘ Sum.inr) y ∧ e (Sum.inl ()) = a ∧
        x = mulState (f (e (Sum.inl ()))).state y ≫
          (relabel (legSplit f e) (genColour_legSplit f e)).hom := by
  induction hx with
  | nil => exact isEmptyElim a
  | @step ι _ ι' _ f e y hy ih =>
    rcases ha : e.symm a with u | b
    · exact ⟨ι', inferInstance, e, y, hy, ((e.symm_apply_eq).1 ha).symm, rfl⟩
    · obtain ⟨ι₂, _, e₂, y₂, hy₂, hb, rfl⟩ := ih b
      let θ : Unit ⊕ (Unit ⊕ ι₂) ≃ ι :=
        (leftCommEquiv Unit Unit ι₂).trans (((Equiv.refl Unit).sumCongr e₂).trans e)
      have hl : ∀ l, Sum.elim (f (e (Sum.inl ()))).colour (Sum.elim
          ((f ∘ e ∘ Sum.inr) (e₂ (Sum.inl ()))).colour (genColour
              ((f ∘ e ∘ Sum.inr) ∘ e₂ ∘ Sum.inr)))
            (leftCommEquiv _ _ _ l) =
          Sum.elim ((f ∘ e ∘ Sum.inr) (e₂ (Sum.inl ()))).colour (Sum.elim
            (f (e (Sum.inl ()))).colour (genColour ((f ∘ e ∘ Sum.inr) ∘ e₂ ∘ Sum.inr))) l := by
        rintro (_ | _ | _) <;> rfl
      have hm : ∀ l, Sum.elim (f (e (Sum.inl ()))).colour (genColour (f ∘ e ∘ Sum.inr))
          ((Equiv.refl _).sumCongr (legSplit (f ∘ e ∘ Sum.inr) e₂) l) =
          Sum.elim (f (e (Sum.inl ()))).colour (Sum.elim
            ((f ∘ e ∘ Sum.inr) (e₂ (Sum.inl ()))).colour
              (genColour ((f ∘ e ∘ Sum.inr) ∘ e₂ ∘ Sum.inr))) l := by
        rintro (_ | l)
        · rfl
        · exact genColour_legSplit (f ∘ e ∘ Sum.inr) e₂ l
      refine ⟨Unit ⊕ ι₂, inferInstance, θ, _,
        IsFamily.step (f := f ∘ θ ∘ Sum.inr) (Equiv.refl (Unit ⊕ ι₂)) hy₂, ?_, ?_⟩
      · show e (Sum.inr (e₂ (Sum.inl ()))) = a
        rw [hb]
        exact ((e.symm_apply_eq).1 ha).symm
      · rw [← mulState_relabel_right _ _ (legSplit (f ∘ e ∘ Sum.inr) e₂)
          (genColour_legSplit _ e₂) hm,
          ← mulState_leftComm ((f ∘ e ∘ Sum.inr) (e₂ (Sum.inl ()))).state
            (f (e (Sum.inl ()))).state y₂ hl, Category.assoc, Category.assoc, relabel_trans]
        refine Eq.trans (congrArg (_ ≫ ·) (relabel_trans _ _ _ _)) ?_
        have hr : ∀ l, Sum.elim (f (θ (Sum.inl ()))).colour (genColour (f ∘ θ ∘ Sum.inr))
            ((Equiv.refl _).sumCongr (legSplit (f ∘ θ ∘ Sum.inr) (Equiv.refl (Unit ⊕ ι₂))) l) =
            Sum.elim (f (θ (Sum.inl ()))).colour (Sum.elim
              (f (e (Sum.inl ()))).colour (genColour ((f ∘ e ∘ Sum.inr) ∘ e₂ ∘ Sum.inr))) l := by
          rintro (_ | _ | _) <;> rfl
        refine Eq.trans ?_ (congrArg (· ≫ (relabel (legSplit f θ) (genColour_legSplit f θ)).hom)
          (mulState_relabel_right _ _ _ (genColour_legSplit _ _) hr))
        rw [Category.assoc]
        refine Eq.trans ?_ (congrArg (_ ≫ ·) (relabel_trans _ _ _ _)).symm
        exact congrArg (_ ≫ ·) (relabel_hom_congr (by rintro (_ | _ | _) <;> rfl) _ _)

/-- A family has one product only. -/
theorem IsFamily.unique {f : ι → Generator X} {x y : State X (genColour f)} (hx : IsFamily f x)
    (hy : IsFamily f y) : x = y := by
  induction hy with
  | nil f =>
    cases hx with
    | nil => rfl
    | step e _ => exact (IsEmpty.false (e (Sum.inl ()))).elim
  | @step ι _ ι' _ f e y hy ih =>
    obtain ⟨ι₂, _, e₂, y₂, hy₂, ha, rfl⟩ := hx.exists_front (e (Sum.inl ()))
    obtain ⟨θ, hθ⟩ := exists_restrict (e₂.trans e.symm) fun u => by simp [ha]
    obtain rfl : e₂ = ((Equiv.refl Unit).sumCongr θ).trans e := by
      refine Equiv.ext ?_
      rintro (u | b)
      · exact ha
      · exact (e.symm_apply_eq).1 (hθ b)
    have hm : ∀ l, Sum.elim (f (e (Sum.inl ()))).colour (genColour (f ∘ e ∘ Sum.inr))
        ((Equiv.refl _).sumCongr (legsCongr θ (f ∘ e ∘ Sum.inr)) l) =
        Sum.elim (f (e (Sum.inl ()))).colour (genColour ((f ∘ e ∘ Sum.inr) ∘ θ)) l := by
      rintro (_ | _) <;> rfl
    rw [← ih (hy₂.congr θ (f ∘ e ∘ Sum.inr))]
    refine Eq.trans ?_ (congrArg (· ≫ (relabel (legSplit f e) (genColour_legSplit f e)).hom)
      (mulState_relabel_right _ _ _ (fun _ => rfl) hm))
    rw [Category.assoc]
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (relabel_trans _ _ _ _)).symm
    exact congrArg (_ ≫ ·) (relabel_hom_congr (by rintro (_ | _) <;> rfl) _ _)

/-- Every finite family has a product. -/
theorem exists_isFamily (f : ι → Generator X) : ∃ x, IsFamily f x := by
  classical
  induction hn : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | _ n ih =>
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨a⟩⟩
    · exact ⟨_, .nil f⟩
    · let e : Unit ⊕ {i // i ≠ a} ≃ ι := Equiv.ofBijective (Sum.elim (fun _ => a) Subtype.val) (by
        refine ⟨?_, fun i => ?_⟩
        · rintro (_ | ⟨i, hi⟩) (_ | ⟨j, hj⟩) h <;> simp at h ⊢
          exacts [hj h.symm, hi h, h]
        · by_cases hi : i = a
          exacts [⟨Sum.inl (), hi.symm⟩, ⟨Sum.inr ⟨i, hi⟩, rfl⟩])
      obtain ⟨y, hy⟩ := ih (Fintype.card {i // i ≠ a}) (by
        rw [← hn]
        exact Fintype.card_subtype_lt (x := a) fun h => h rfl) (f ∘ e ∘ Sum.inr) rfl
      exact ⟨_, IsFamily.step e hy⟩

/-- The products of two families make that of their union. -/
theorem IsFamily.mul {f : ι → Generator X} {x : State X (genColour f)} (hx : IsFamily f x)
    {g : ι' → Generator X} {y : State X (genColour g)} (hy : IsFamily g y) :
    IsFamily (Sum.elim f g)
      (mulState x y ≫ (relabel (legsSum f g) (genColour_legsSum f g)).hom) := by
  induction hx with
  | @nil ι _ _ f =>
    refine (IsFamily.congr (Equiv.emptySum ι ι').symm (Sum.elim f g) hy).of_eq ?_
    have h : ∀ l, genColour g (Equiv.emptySum (GenLegs f) (GenLegs g) l) =
        Sum.elim (genColour f) (genColour g) l := by
      rintro (l | _)
      · exact isEmptyElim l
      · rfl
    conv_rhs => rw [← mulState_emptyState y h]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (_ ≫ ·) (Eq.trans ?_ (relabel_trans _ _ _ _).symm)
    exact relabel_hom_congr (by rintro (l | _); exacts [isEmptyElim l, rfl]) _ _
  | @step ι _ ι₂ _ f e z hz ih =>
    let e' : Unit ⊕ (ι₂ ⊕ ι') ≃ ι ⊕ ι' :=
      (Equiv.sumAssoc Unit ι₂ ι').symm.trans (e.sumCongr (Equiv.refl ι'))
    have hfun : Sum.elim (f ∘ e ∘ Sum.inr) g = Sum.elim f g ∘ e' ∘ Sum.inr :=
      funext (by rintro (_ | _) <;> rfl)
    refine (IsFamily.step e' (ih.of_funext hfun)).of_eq ?_
    have h₁ : ∀ l, Sum.elim (genColour f) (genColour g)
        ((legSplit f e).sumCongr (Equiv.refl (GenLegs g)) l) =
        Sum.elim (Sum.elim (f (e (Sum.inl ()))).colour (genColour (f ∘ e ∘ Sum.inr)))
          (genColour g) l := by
      rintro (l | l)
      · exact genColour_legSplit f e l
      · rfl
    have ha : ∀ l, Sum.elim (f (e (Sum.inl ()))).colour
        (Sum.elim (genColour (f ∘ e ∘ Sum.inr)) (genColour g)) (Equiv.sumAssoc _ _ _ l) =
        Sum.elim (Sum.elim (f (e (Sum.inl ()))).colour (genColour (f ∘ e ∘ Sum.inr)))
          (genColour g) l := by
      rintro ((_ | _) | _) <;> rfl
    rw [Category.assoc, relabel_trans]
    have h₂ : ∀ l, Sum.elim (f (e (Sum.inl ()))).colour (genColour (Sum.elim f g ∘ e' ∘ Sum.inr))
        ((Equiv.refl _).sumCongr ((legsSum (f ∘ e ∘ Sum.inr) g).trans (legsOfEq hfun)) l) =
        Sum.elim (f (e (Sum.inl ()))).colour
          (Sum.elim (genColour (f ∘ e ∘ Sum.inr)) (genColour g)) l := by
      rintro (_ | _ | _) <;> rfl
    refine Eq.trans ?_ (congrArg (· ≫ (relabel (legSplit _ e') (genColour_legSplit _ e')).hom)
      (mulState_relabel_right (f (e (Sum.inl ()))).state _
        ((legsSum (f ∘ e ∘ Sum.inr) g).trans (legsOfEq hfun))
        (fun l => (genColour_legsOfEq hfun _).trans (genColour_legsSum _ _ l)) h₂))
    rw [← mulState_relabel_left _ y (legSplit f e) (genColour_legSplit f e) h₁,
      ← mulState_assoc _ z y ha]
    simp only [Category.assoc, relabel_trans]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (_ ≫ ·) ?_
    refine Eq.trans ?_ (relabel_trans _ _ _ _).symm
    refine relabel_hom_congr ?_ _ _
    rintro ((_ | _) | _) <;> rfl

end TensorReconstruction
