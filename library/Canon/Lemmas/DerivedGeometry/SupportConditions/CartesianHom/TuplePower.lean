/-
Fibre powers of a map indexed by finite sets.
-/
import Canon.DerivedGeometry.CechPrestack.Strict
import Canon.DerivedGeometry.DeRham
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.InitialFibre
import Canon.Lemmas.InfinityCat.AltSliceLeftFibration
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Mathlib.CategoryTheory.FintypeCat

/-!
# Fibre powers indexed by finite sets

The fibre powers of a map `f : U ⟶ Y` are functorial in all maps of finite index sets, and
gluing of index sets gives fibre products.  If `f` is a left fibration corepresented by a vertex
and its fibre products with the affines of points are corepresented, so are all fibre powers
indexed by nonempty sets.

## Main definitions and results

* `DerivedGeometry.tuplePower f`: the fibre powers, with `tuplePower.image` and
  `tuplePower.member`.
* `DerivedGeometry.tuplePower.isPullback`: gluing of index sets.
* `DerivedGeometry.tuplePower.exists_isStronglyInitial`: initial tuples.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat (IsStronglyInitial)

noncomputable section

namespace DerivedGeometry

variable {U Y : SSet.{u}} (f : U ⟶ Y)

/-- The fibre powers of `f`, contravariant in the finite index set. -/
def tuplePower : FintypeCat.{0}ᵒᵖ ⥤ SSet.{u} where
  obj S :=
    { obj := fun m => {p : Y.obj m × (S.unop → U.obj m) // ∀ a, f.app m (p.2 a) = p.1}
      map := fun {m l} φ => ↾fun p => ⟨(Y.map φ p.1.1, fun a => U.map φ (p.1.2 a)), fun a => by
        dsimp only
        rw [NatTrans.naturality_apply f φ, p.2 a]⟩
      map_id := fun _ => ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext (Prod.ext
        (Functor.map_id_apply Y _ _) (funext fun _ => Functor.map_id_apply U _ _))
      map_comp := fun _ _ => ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext (Prod.ext
        (Functor.map_comp_apply Y _ _ _) (funext fun _ => Functor.map_comp_apply U _ _ _)) }
  map θ :=
    { app := fun _ => ↾fun p => ⟨(p.1.1, fun a => p.1.2 (θ.unop a)), fun _ => p.2 _⟩
      naturality := fun _ _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

namespace tuplePower

/-- Tuples are determined by their image and their members. -/
theorem ext {S : FintypeCat.{0}} {m : SimplexCategoryᵒᵖ}
    {p p' : ((tuplePower f).obj (op S)).obj m} (h : p.1.1 = p'.1.1)
    (h' : ∀ a, p.1.2 a = p'.1.2 a) : p = p' :=
  Subtype.ext (Prod.ext h (funext h'))

/-- The common image of a tuple. -/
def image : tuplePower f ⟶ (Functor.const _).obj Y where
  app _ :=
    { app := fun _ => ↾fun p => p.1.1
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

/-- The member at an index. -/
def member {S : FintypeCat.{0}} (s : S) : (tuplePower f).obj (op S) ⟶ U where
  app _ := ↾fun p => p.1.2 s
  naturality _ _ _ := rfl

theorem member_comp {S : FintypeCat.{0}} (s : S) :
    member f s ≫ f = (image f).app (op S) := by
  ext m p
  exact p.2 s

/-- **Gluing of index sets gives fibre products.** -/
theorem isPullback {R S S' T : FintypeCat.{0}} (a : R ⟶ S) (b : R ⟶ S') (i : S ⟶ T)
    (j : S' ⟶ T) (w : a ≫ i = b ≫ j) (hcover : ∀ t, (∃ s, i s = t) ∨ ∃ s, j s = t)
    (hi : ∀ s₁ s₂, i s₁ = i s₂ → s₁ = s₂) (hj : ∀ s₁ s₂, j s₁ = j s₂ → s₁ = s₂)
    (hmeet : ∀ s s', i s = j s' → ∃ r, a r = s ∧ b r = s') :
    IsPullback ((tuplePower f).map i.op) ((tuplePower f).map j.op)
      ((tuplePower f).map a.op) ((tuplePower f).map b.op) := by
  classical
  refine IsPullback.mk' (by rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, w])
    (fun Z g g' h₁ h₂ => ?_) fun Z g g' hg => ?_
  · ext m z
    have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ m) z
    have e₂ := ConcreteCategory.congr_hom (NatTrans.congr_app h₂ m) z
    refine ext f (congrArg (fun p => p.1.1) e₁) fun t => ?_
    obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := hcover t
    · exact congrArg (fun p => p.1.2 s) e₁
    · exact congrArg (fun p => p.1.2 s) e₂
  · have heq : ∀ m z, ((g.app m z).1.1 = (g'.app m z).1.1) ∧
        ∀ r, (g.app m z).1.2 (a r) = (g'.app m z).1.2 (b r) := fun m z =>
      ⟨congrArg (fun p => p.1.1) (ConcreteCategory.congr_hom (NatTrans.congr_app hg m) z),
        fun r => congrArg (fun p => p.1.2 r)
          (ConcreteCategory.congr_hom (NatTrans.congr_app hg m) z)⟩
    let val : ∀ (m : SimplexCategoryᵒᵖ) (_ : Z.obj m) (_ : T), U.obj m := fun m z t =>
      if h : ∃ s, i s = t then (g.app m z).1.2 h.choose
      else (g'.app m z).1.2 ((hcover t).resolve_left h).choose
    have val₁ : ∀ m z s, val m z (i s) = (g.app m z).1.2 s := fun m z s => by
      have h : ∃ s', i s' = i s := ⟨s, rfl⟩
      exact (dif_pos h).trans (congrArg _ (hi _ _ h.choose_spec))
    have val₂ : ∀ m z s, val m z (j s) = (g'.app m z).1.2 s := fun m z s => by
      by_cases h : ∃ s', i s' = j s
      · obtain ⟨r, hr, hr'⟩ := hmeet _ _ h.choose_spec
        refine (dif_pos h).trans ((congrArg _ hr.symm).trans (((heq m z).2 r).trans ?_))
        rw [hr']
      · exact (dif_neg h).trans (congrArg _ (hj _ _ ((hcover (j s)).resolve_left h).choose_spec))
    refine ⟨{ app := fun m => ↾fun z => ⟨((g.app m z).1.1, val m z), fun t => ?_⟩
              naturality := fun m l φ => ?_ }, ?_, ?_⟩
    · dsimp only
      obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := hcover t
      · rw [val₁]
        exact (g.app m z).2 s
      · rw [val₂, (heq m z).1]
        exact (g'.app m z).2 s
    · refine ConcreteCategory.hom_ext _ _ fun z => ext f ?_ fun t => ?_
      · exact congrArg (fun p => p.1.1) (NatTrans.naturality_apply g φ z)
      · obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := hcover t
        · exact (val₁ l _ s).trans ((congrArg (fun p => p.1.2 s)
            (NatTrans.naturality_apply g φ z)).trans (congrArg (U.map φ) (val₁ m z s).symm))
        · exact (val₂ l _ s).trans ((congrArg (fun p => p.1.2 s)
            (NatTrans.naturality_apply g' φ z)).trans (congrArg (U.map φ) (val₂ m z s).symm))
    · ext m z
      exact ext f rfl (val₁ m z)
    · ext m z
      exact ext f (heq m z).1 (val₂ m z)

/-- The members at the indices other than a given one. -/
def others {S : FintypeCat.{0}} (s : S) : FintypeCat.{0} :=
  FintypeCat.of {a : S // a ≠ s}

/-- The inclusion of the other indices. -/
def othersHom {S : FintypeCat.{0}} (s : S) : others s ⟶ S :=
  FintypeCat.homMk Subtype.val

/-- A tuple is a member together with a tuple on the other indices. -/
theorem isPullback_member {S : FintypeCat.{0}} (s : S) :
    IsPullback (member f s) ((tuplePower f).map (othersHom s).op) f
      ((image f).app (op (others s))) := by
  classical
  refine IsPullback.mk' (member_comp f s) (fun Z g g' h₁ h₂ => ?_) fun Z g g' hg => ?_
  · ext m z
    have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ m) z
    have e₂ := ConcreteCategory.congr_hom (NatTrans.congr_app h₂ m) z
    refine ext f (congrArg (fun p => p.1.1) e₂) fun a => ?_
    by_cases h : a = s
    · subst h
      exact e₁
    · exact congrArg (fun p => p.1.2 ⟨a, h⟩) e₂
  · have hgm : ∀ m z, f.app m (g.app m z) = (g'.app m z).1.1 := fun m z =>
      ConcreteCategory.congr_hom (NatTrans.congr_app hg m) z
    let val : ∀ (m : SimplexCategoryᵒᵖ) (_ : Z.obj m) (_ : S), U.obj m := fun m z a =>
      if h : a = s then g.app m z else (g'.app m z).1.2 ⟨a, h⟩
    refine ⟨{ app := fun m => ↾fun z => ⟨((g'.app m z).1.1, val m z), fun a => ?_⟩
              naturality := fun m l φ => ?_ }, ?_, ?_⟩
    · dsimp only [val]
      split_ifs with h
      · exact hgm m z
      · exact (g'.app m z).2 _
    · refine ConcreteCategory.hom_ext _ _ fun z => ext f ?_ fun a => ?_
      · exact congrArg (fun p => p.1.1) (NatTrans.naturality_apply g' φ z)
      · by_cases h : a = s
        · change val l (Z.map φ z) a = U.map φ (val m z a)
          dsimp only [val]
          rw [dif_pos h, dif_pos h]
          exact NatTrans.naturality_apply g φ z
        · change val l (Z.map φ z) a = U.map φ (val m z a)
          dsimp only [val]
          rw [dif_neg h, dif_neg h]
          exact congrArg (fun p => p.1.2 ⟨a, h⟩) (NatTrans.naturality_apply g' φ z)
    · ext m z
      exact dif_pos rfl
    · ext m z
      exact ext f rfl fun a => dif_neg a.2

/-- Tuples without members are their images. -/
theorem isIso_image_of_isEmpty (S : FintypeCat.{0}) [IsEmpty S] :
    IsIso ((image f).app (op S)) := by
  refine ⟨{ app := fun m => ↾fun y => ⟨(y, fun a => isEmptyElim a), fun a => isEmptyElim a⟩
            naturality := fun m l φ => by
              refine ConcreteCategory.hom_ext _ _ fun y => ext f ?_ fun a => isEmptyElim a
              rfl }, ?_, ?_⟩
  · ext m p
    exact ext f rfl fun a => isEmptyElim a
  · ext m y
    rfl

variable {f}

/-- The images of tuples form left fibrations. -/
theorem leftFibrations_image (hf : leftFibrations f) (S : FintypeCat.{0}) :
    leftFibrations ((image f).app (op S)) := by
  classical
  induction hn : Nat.card S using Nat.strong_induction_on generalizing S with
  | _ n ih =>
  obtain hS | ⟨⟨s⟩⟩ := isEmpty_or_nonempty S
  · have := isIso_image_of_isEmpty f S
    exact MorphismProperty.of_isIso leftHornInclusions.rlp _
  · have hcard : Nat.card (others s) < n :=
      hn ▸ Finite.card_subtype_lt (p := fun a => a ≠ s) (x := s) (by simp)
    have := MorphismProperty.comp_mem leftHornInclusions.rlp _ _
      (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (isPullback_member f s) hf)
      (ih _ hcard (others s) rfl)
    exact this

/-- The members of tuples form left fibrations. -/
theorem leftFibrations_member (hf : leftFibrations f) {S : FintypeCat.{0}} (s : S) :
    leftFibrations (member f s) := by
  classical
  exact MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (isPullback_member f s).flip
    (leftFibrations_image hf _)

/-- A single member is the tuple. -/
theorem isIso_member {S : FintypeCat.{0}} (s : S) [Subsingleton S] : IsIso (member f s) := by
  classical
  have : IsEmpty (others s) := ⟨fun a => a.2 (Subsingleton.elim _ _)⟩
  have := isIso_image_of_isEmpty f (others s)
  exact (isPullback_member f s).isIso_fst_of_isIso

/-- Restriction to one index is a left fibration. -/
theorem leftFibrations_map_of_subsingleton (hf : leftFibrations f) {R S : FintypeCat.{0}}
    [Subsingleton R] (r : R) (a : R ⟶ S) : leftFibrations ((tuplePower f).map a.op) := by
  have := isIso_member (f := f) r
  have h : (tuplePower f).map a.op = member f (a r) ≫ inv (member f r) := by
    rw [IsIso.eq_comp_inv]
    rfl
  rw [h]
  exact MorphismProperty.comp_mem leftHornInclusions.rlp _ _ (leftFibrations_member hf _)
    (MorphismProperty.of_isIso leftHornInclusions.rlp _)

/-- **Initial tuples.**  If `U` has a strongly initial vertex and the fibre products of `f` with
the affines of points have one, so do the fibre powers over nonempty index sets. -/
theorem exists_isStronglyInitial [Quasicategory Y] (hf : leftFibrations f) {u₀ : U _⦋0⦌}
    (hu₀ : IsStronglyInitial u₀)
    (hint : ∀ y : Y _⦋0⦌, ∃ w : (pullback f
      (InfinityCat.altSlice.forget (const y : Δ[0] ⟶ Y)) : SSet.{u}) _⦋0⦌, IsStronglyInitial w)
    (S : FintypeCat.{0}) [Nonempty S] :
    ∃ c : ((tuplePower f).obj (op S)) _⦋0⦌, IsStronglyInitial c := by
  classical
  induction hn : Nat.card S using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    obtain ⟨s⟩ := ‹Nonempty S›
    obtain hS | hS := isEmpty_or_nonempty (others s)
    · have : Subsingleton S := ⟨fun a b => by
        have h : ∀ a : S, a = s := fun a => by
          by_contra ha
          exact hS.elim ⟨a, ha⟩
        rw [h a, h b]⟩
      have := isIso_member (f := f) s
      refine ⟨(inv (member f s)).app _ u₀, ?_⟩
      exact (InfinityCat.isStronglyInitial_app_iff_of_trivialFibration
        (MorphismProperty.of_isIso (MorphismProperty.monomorphisms SSet.{u}).rlp _) u₀).2 hu₀
    · have hcard : Nat.card (others s) < n :=
        hn ▸ Finite.card_subtype_lt (p := fun a => a ≠ s) (x := s) (by simp)
      obtain ⟨d, hd⟩ := ih _ hcard (others s) rfl
      obtain ⟨w, hw⟩ := hint (((image f).app (op (others s))).app _ d)
      obtain ⟨z, hz, -⟩ := SSet.leftFibrations.exists_isStronglyInitial_pullback hf
        (InfinityCat.altSlice.leftFibrations_forget _) hf (leftFibrations_image hf _) hu₀
        (InfinityCat.HomInitial.isStronglyInitial_identity _) hu₀ hd rfl
        (SSet.yonedaEquiv_const _).symm hw
      exact ⟨_, (InfinityCat.isStronglyInitial_app_iff_of_trivialFibration
        (MorphismProperty.of_isIso (MorphismProperty.monomorphisms SSet.{u}).rlp
          (isPullback_member f s).isoPullback.inv) z).2 hz⟩

end tuplePower

end DerivedGeometry
