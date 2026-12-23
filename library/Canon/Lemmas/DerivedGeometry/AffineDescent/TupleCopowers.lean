import Canon.Lemmas.DerivedGeometry.AffineMorphism.Calculus
import Canon.Lemmas.DerivedGeometry.SmoothDescent.CechSplit
import Canon.Lemmas.InfinityCat.NerveToHomotopy
import Canon.Lemmas.InfinityCat.PullbackCoproductInitial

/-!
# Tuples along a slice

Let `p : T ⟶ L` be a left fibration over a quasicategory, `b` an object of `L` and `U` the base
change of `T` to the slice under `b`.  A tuple of `U` over `T` is a point of the slice and a
shorter tuple, and the images of tuples in `L` form left fibrations.

## Main results

* `DerivedGeometry.AffineDescent.isPullback_head`: the head and the tail of a tuple.
* `DerivedGeometry.AffineDescent.leftFibrations_image_comp`: the images.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite

noncomputable section

namespace InfinityCat

/-- The functor to the homotopy category of a map out of a nerve. -/
abbrev diagramHo {I : Type u} [Category.{u} I] {B : SSet.{u}} (G : nerve I ⟶ B) :
    I ⥤ ((truncation 2).obj B).HomotopyCategory :=
  nerveToHo ⋙ (hoFunctor.map G).toFunctor

/-- The class of the image of an edge with the simplex of an arrow is that of the arrow. -/
theorem imageClass_edgeClass_eq_diagramHo {I : Type u} [Category.{u} I] {B X : SSet.{u}}
    {G : nerve I ⟶ B} (r : X ⟶ B) {i j : I} (θ : i ⟶ j) {a c : X _⦋0⦌} (e : SSet.Edge a c)
    (he : r.app _ e.edge = G.app _ (nerve.edgeMk θ).edge)
    (ha : r.app _ a = G.app (op ⦋0⦌) (nerveEquiv.symm i))
    (hc : r.app _ c = G.app (op ⦋0⦌) (nerveEquiv.symm j)) :
    imageClass r (edgeClass e) ≫ eqToHom (congrArg hoObj hc) =
      eqToHom (congrArg hoObj ha) ≫ (diagramHo G).map θ :=
  edgeClass_comp_eqToHom (e.map r) ((nerve.edgeMk θ).map G) he ha hc

/-- An equality of objects followed by its inverse cancels. -/
theorem eqToHom_comp_symm_comp {D : Type*} [Category D] {A B C E F : D} (h : A = B) (a : A ⟶ C)
    (b : C ⟶ E) (c : E ⟶ F) : eqToHom h ≫ (eqToHom h.symm ≫ a ≫ b) ≫ c = a ≫ b ≫ c := by
  subst h
  simp

/-- Bijectivity of precomposition with a pair of maps moves along equalities of the objects. -/
theorem bijective_comp_iff_of_eqToHom {D : Type*} [Category D] {B₁ B A₁ A P Q Z : D}
    {u₁ : B₁ ⟶ P} {u₂ : A₁ ⟶ P} {v₁ : B ⟶ Q} {v₂ : A ⟶ Q} (eP : P = Q) (eB : B₁ = B)
    (eA : A₁ = A) (h₁ : u₁ ≫ eqToHom eP = eqToHom eB ≫ v₁)
    (h₂ : u₂ ≫ eqToHom eP = eqToHom eA ≫ v₂) :
    (Function.Bijective fun t : P ⟶ Z => (u₁ ≫ t, u₂ ≫ t)) ↔
      Function.Bijective fun t : Q ⟶ Z => (v₂ ≫ t, v₁ ≫ t) := by
  subst eP eB eA
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at h₁ h₂
  subst h₁ h₂
  exact ⟨fun h => Prod.swap_bijective.comp h, fun h => Prod.swap_bijective.comp h⟩

end InfinityCat

namespace DerivedGeometry.AffineDescent

open InfinityCat

variable {T L : SSet.{u}} (p : T ⟶ L) (b : L _⦋0⦌)

/-- The base change of `p` to the slice under `b`. -/
abbrev cover : SSet.{u} :=
  pullback (altSlice.forget (SSet.const b : Δ[0] ⟶ L)) p

/-- Its map to `T`. -/
abbrev coverMap : cover p b ⟶ T :=
  pullback.snd _ _

/-- The first member of a tuple, in the slice. -/
def head (m : SimplexCategory) :
    fibrePowerObj (coverMap p b) m ⟶ altSlice (SSet.const b : Δ[0] ⟶ L) where
  app n := ↾fun t => (pullback.fst (altSlice.forget (SSet.const b : Δ[0] ⟶ L)) p).app n (t.1.2 0)
  naturality {n n'} φ := by
    refine ConcreteCategory.hom_ext _ _ fun t => ?_
    exact NatTrans.naturality_apply (pullback.fst (altSlice.forget _) p) φ (t.1.2 0)

/-- The other members. -/
def tail (n : ℕ) : fibrePowerObj (coverMap p b) ⦋n + 1⦌ ⟶ fibrePowerObj (coverMap p b) ⦋n⦌ :=
  (strictFibrePower (coverMap p b)).map (AsSmall.up.map (SimplexCategory.δ (0 : Fin (n + 2))).op)

/-- **A tuple is a point of the slice and a shorter tuple.** -/
theorem isPullback_head (n : ℕ) :
    IsPullback (head p b ⦋n + 1⦌) (tail p b n) (altSlice.forget (SSet.const b : Δ[0] ⟶ L))
      (fibrePowerObj.image (coverMap p b) ⦋n⦌ ≫ p) := by
  have hmem : ∀ {m : SimplexCategory} {l : SimplexCategoryᵒᵖ}
      (t : (fibrePowerObj (coverMap p b) m).obj l) a,
      (altSlice.forget (SSet.const b : Δ[0] ⟶ L)).app l
        ((pullback.fst _ p).app l (t.1.2 a)) = p.app l t.1.1 := fun t a =>
    (congrArg (fun φ : cover p b ⟶ L => φ.app _ (t.1.2 a)) pullback.condition).trans
      (congrArg (p.app _) (t.2 a))
  refine IsPullback.mk' ?_ (fun Z g g' h₁ h₂ => ?_) fun Z g g' hg => ?_
  · ext l t
    exact hmem t 0
  · ext l z
    have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ l) z
    have e₂ := ConcreteCategory.congr_hom (NatTrans.congr_app h₂ l) z
    have e₀ : (g.app l z).1.1 = (g'.app l z).1.1 := congrArg (fun t => t.1.1) e₂
    refine Subtype.ext (Prod.ext e₀ (funext fun a => ?_))
    induction a using Fin.cases with
    | zero =>
      obtain ⟨l⟩ := l
      induction l using SimplexCategory.rec with
      | _ l =>
        exact pullback_app_ext e₁ (((g.app _ z).2 0).trans (e₀.trans ((g'.app _ z).2 0).symm))
    | succ a => exact congrArg (fun t => t.1.2 a) e₂
  · have hw : g ≫ altSlice.forget (SSet.const b : Δ[0] ⟶ L) =
        (g' ≫ fibrePowerObj.image (coverMap p b) ⦋n⦌) ≫ p := by rw [hg, Category.assoc]
    let u : Z ⟶ cover p b := pullback.lift g (g' ≫ fibrePowerObj.image (coverMap p b) ⦋n⦌) hw
    have hu₁ : u ≫ pullback.fst _ _ = g := pullback.lift_fst _ _ _
    have hu₂ : u ≫ coverMap p b = g' ≫ fibrePowerObj.image (coverMap p b) ⦋n⦌ :=
      pullback.lift_snd _ _ _
    refine ⟨{ app := fun l => ↾fun z => ⟨((g'.app l z).1.1,
        Fin.cons (α := fun _ => (cover p b).obj l) (u.app l z) (g'.app l z).1.2), fun a => ?_⟩
              naturality := fun l l' φ => ?_ }, ?_, ?_⟩
    · induction a using Fin.cases with
      | zero => exact ConcreteCategory.congr_hom (NatTrans.congr_app hu₂ l) z
      | succ a => exact (g'.app l z).2 a
    · refine ConcreteCategory.hom_ext _ _ fun z => Subtype.ext (Prod.ext ?_ (funext fun a => ?_))
      · exact congrArg (fun t => t.1.1) (NatTrans.naturality_apply g' φ z)
      · induction a using Fin.cases with
        | zero => exact NatTrans.naturality_apply u φ z
        | succ a => exact congrArg (fun t => t.1.2 a) (NatTrans.naturality_apply g' φ z)
    · ext l z
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hu₁ l) z
    · ext l z
      exact Subtype.ext (Prod.ext rfl (funext fun a => rfl))

variable {p b} [Quasicategory L] (hp : leftFibrations p)

/-- A point as a tuple with one member. -/
def single : cover p b ⟶ fibrePowerObj (coverMap p b) ⦋0⦌ where
  app l := ↾fun y => ⟨((coverMap p b).app l y, fun _ => y), fun _ => rfl⟩
  naturality l l' θ := by
    refine ConcreteCategory.hom_ext _ _ fun y => ?_
    refine Subtype.ext ?_
    refine Prod.ext ?_ (funext fun _ => rfl)
    exact NatTrans.naturality_apply (coverMap p b) θ y

instance isIso_single : IsIso (single (p := p) (b := b)) := by
  have : ∀ l, IsIso ((single (p := p) (b := b)).app l) := fun l => (isIso_iff_bijective _).2
    ⟨fun y y' e => congrFun (congrArg (fun t => t.1.2) e) 0, fun t =>
      ⟨t.1.2 0, Subtype.ext (Prod.ext (t.2 0) (funext fun a =>
        congrArg t.1.2 (Subsingleton.elim (α := Fin 1) _ _)))⟩⟩
  exact NatIso.isIso_of_isIso_app _

include hp in
/-- The images of tuples form left fibrations. -/
theorem leftFibrations_image_comp (n : ℕ) :
    leftFibrations (fibrePowerObj.image (coverMap p b) ⦋n⦌ ≫ p) := by
  have hforget := altSlice.leftFibrations_forget (SSet.const b : Δ[0] ⟶ L)
  have hf : leftFibrations (coverMap p b) :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.{u}.rlp) _ _ hforget
  refine MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _ ?_ hp
  induction n with
  | zero =>
    have e : fibrePowerObj.image (coverMap p b) ⦋0⦌ = inv single ≫ coverMap p b := by
      rw [IsIso.eq_inv_comp]
      rfl
    rw [e]
    exact MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _
      (MorphismProperty.of_isIso _ _) hf
  | succ n ih =>
    exact MorphismProperty.comp_mem leftHornInclusions.{u}.rlp (tail p b n) _
      (MorphismProperty.of_isPullback (P := leftHornInclusions.{u}.rlp) (isPullback_head p b n)
        hforget) ih

end DerivedGeometry.AffineDescent

end
