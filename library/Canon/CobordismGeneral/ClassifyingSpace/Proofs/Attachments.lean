import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# Attaching along weak equivalences, and contractible hulls

A subcomplex to which simplicial sets are attached along monomorphisms that are weak equivalences
includes into the result by a weak equivalence, also after countably many steps. Every simplicial
set maps injectively and naturally into one that is contractible by a natural contraction.

## Main definitions

* `CobordismGeneral.hull`: the contractible hull, as a functor.
* `CobordismGeneral.toHull`: the inclusion into the contractible hull.

## Main results

* `CobordismGeneral.isWeakEquivalence_homOfLE_of_attach`: one attachment.
* `CobordismGeneral.isWeakEquivalence_ι_of_chain`: a chain of attachments.
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
open HigherCat

namespace CobordismGeneral

variable {P Q : SSet.{u}}

/-- Attaching `P` to a subcomplex `A` along `ψ` gives a weak equivalence when `ψ` is injective
outside the preimage of `A`, and the preimage includes into `P` by a weak equivalence. -/
theorem isWeakEquivalence_homOfLE_of_attach (ψ : P ⟶ Q) (A : Q.Subcomplex)
    (hinj : ∀ (l : SimplexCategoryᵒᵖ) (x y : P.obj l), ψ.app l x ∉ A.obj l →
      ψ.app l x = ψ.app l y → x = y)
    (hA : IsWeakEquivalence (A.preimage ψ).ι) :
    IsWeakEquivalence
      (SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ SSet.Subcomplex.range ψ)) := by
  refine isWeakEquivalence_of_hasLiftingProperty_pre fun i _ W _ => ?_
  have := hA.hasLiftingProperty_pre i W
  have sq : IsPushout (SSet.Subcomplex.fromPreimage A ψ) (A.preimage ψ).ι
      (SSet.Subcomplex.homOfLE le_sup_left) (SSet.Subcomplex.lift ψ
        (le_sup_right : SSet.Subcomplex.range ψ ≤ A ⊔ SSet.Subcomplex.range ψ)) := by
    refine ⟨⟨rfl⟩, ⟨evaluationJointlyReflectsColimits _ fun l => ?_⟩⟩
    refine (isColimitMapCoconePushoutCoconeEquiv _ _).2 (IsPushout.isColimit ?_)
    refine Types.isPushout_of_isPullback_of_mono' ?_ ?_ ?_
    · rw [Types.isPullback_iff]
      refine ⟨rfl, fun x y h => Subtype.ext h.2, fun a x h => ?_⟩
      have h' : a.1 = ψ.app l x := congrArg Subtype.val h
      refine ⟨⟨x, ?_⟩, Subtype.ext h'.symm, rfl⟩
      show ψ.app l x ∈ A.obj l
      exact h' ▸ a.2
    · refine Set.eq_univ_of_forall fun z => ?_
      obtain hz | ⟨x, hx⟩ := z.2
      · exact Or.inl ⟨⟨z.1, hz⟩, rfl⟩
      · exact Or.inr ⟨x, Subtype.ext hx⟩
    · intro x y hx _ h
      exact hinj l x y (fun hm => hx ⟨⟨x, hm⟩, rfl⟩) (congrArg Subtype.val h)
  exact sq.hasLiftingProperty _

/-- A countable chain of subcomplexes that exhausts and whose steps are weak equivalences starts
with a weak equivalence. -/
theorem isWeakEquivalence_ι_of_chain (T : ℕ → Q.Subcomplex) (hle : ∀ k, T k ≤ T (k + 1))
    (hT : ∀ (l : SimplexCategoryᵒᵖ) (x : Q.obj l), ∃ k, x ∈ (T k).obj l)
    (h : ∀ k, IsWeakEquivalence (SSet.Subcomplex.homOfLE (hle k))) : IsWeakEquivalence (T 0).ι := by
  refine isWeakEquivalence_of_hasLiftingProperty_pre fun {A K} i _ W _ => ⟨fun {a b} sq => ?_⟩
  have step : ∀ k, ∀ c : (T k : SSet.{u}) ⟶ (ihom K).obj W,
      c ≫ (MonoidalClosed.pre i).app W = (T k).ι ≫ b →
        ∃ d : (T (k + 1) : SSet.{u}) ⟶ (ihom K).obj W, SSet.Subcomplex.homOfLE (hle k) ≫ d = c ∧
          d ≫ (MonoidalClosed.pre i).app W = (T (k + 1)).ι ≫ b := by
    intro k c hc
    have := (h k).hasLiftingProperty_pre i W
    have sq' : CommSq c (SSet.Subcomplex.homOfLE (hle k)) ((MonoidalClosed.pre i).app W)
        ((T (k + 1)).ι ≫ b) :=
      ⟨by rw [hc, SSet.Subcomplex.homOfLE_ι_assoc]⟩
    exact ⟨sq'.lift, sq'.fac_left, sq'.fac_right⟩
  choose d hd hd' using step
  let L : ∀ k, {c : (T k : SSet.{u}) ⟶ (ihom K).obj W //
      c ≫ (MonoidalClosed.pre i).app W = (T k).ι ≫ b} :=
    fun k => Nat.rec ⟨a, sq.w⟩ (fun j c => ⟨d j c.1 c.2, hd' j c.1 c.2⟩) k
  have hL : ∀ k, SSet.Subcomplex.homOfLE (hle k) ≫ (L (k + 1)).1 = (L k).1 := fun k => hd k _ _
  have mono : Monotone T := monotone_nat_of_le_succ hle
  have compat : ∀ j k (hjk : j ≤ k), SSet.Subcomplex.homOfLE (mono hjk) ≫ (L k).1 = (L j).1 := by
    intro j k hjk
    induction k, hjk using Nat.le_induction with
    | base => rfl
    | succ k hjk ih =>
      rw [← ih, ← hL k, SSet.Subcomplex.homOfLE_comp_assoc]
  choose N hN using hT
  let e : Q ⟶ (ihom K).obj W :=
    { app := fun l => TypeCat.ofHom fun x => (L (N l x)).1.app l ⟨x, hN l x⟩
      naturality := fun l l' g => by
        ext x
        let j := max (N l x) (N l' (Q.map g x))
        let x' : (T j).obj l := ⟨x, mono (le_max_left _ _) l (hN l x)⟩
        calc (L (N l' (Q.map g x))).1.app l' ⟨Q.map g x, hN l' _⟩
            = (L j).1.app l' ((T j : SSet.{u}).map g x') :=
              (congrArg (fun c => c.app l' ⟨Q.map g x, hN l' _⟩)
                (compat _ j (le_max_right _ _))).symm
          _ = ((ihom K).obj W).map g ((L j).1.app l x') :=
              NatTrans.naturality_apply (L j).1 g x'
          _ = ((ihom K).obj W).map g ((L (N l x)).1.app l ⟨x, hN l x⟩) :=
              congrArg (fun c => ((ihom K).obj W).map g (c.app l ⟨x, hN l x⟩))
                (compat _ j (le_max_left _ _)) }
  refine CommSq.HasLift.mk' { l := e, fac_left := ?_, fac_right := ?_ }
  · ext l x
    exact (congrArg (fun c => c.app l x) (compat 0 (N l x.1) (Nat.zero_le _))).trans rfl
  · ext l x
    exact congrArg (fun c => c.app l (⟨x, hN l x⟩ : (T (N l x)).obj l)) (L (N l x)).2

/-- The contractible hull of a simplicial set `X`: an `l`-simplex gives for every operator out of
`l` a simplex of `X` of the degree of its target, or nothing. -/
def hull : SSet.{u} ⥤ SSet.{u} where
  obj X :=
    { obj := fun l => ∀ k : SimplexCategoryᵒᵖ, (l ⟶ k) → Option (X.obj k)
      map := fun g => TypeCat.ofHom fun r k h => r k (g ≫ h) }
  map f :=
    { app := fun _ => TypeCat.ofHom fun r k h => (r k h).map (f.app k) }

/-- The inclusion of a simplicial set into its contractible hull. -/
def toHull : 𝟭 SSet.{u} ⟶ hull where
  app X :=
    { app := fun _ => TypeCat.ofHom fun x k h => some (X.map h x)
      naturality := fun l l' g => by
        ext x
        funext k h
        exact congrArg some (congrArg (fun φ => φ x) (X.map_comp g h)).symm }
  naturality X Y f := by
    ext l x
    funext k h
    exact congrArg some (NatTrans.naturality_apply f h x).symm

/-- A simplicial set is contained in its contractible hull. -/
theorem injective_toHull_app (X : SSet.{u}) (l : SimplexCategoryᵒᵖ) :
    Function.Injective ((toHull.app X).app l) := fun x y h => by
  have := congrFun (congrFun h l) (𝟙 l)
  have e : some (X.map (𝟙 l) x) = some (X.map (𝟙 l) y) := this
  simpa using e

/-- The contraction of the hull, natural in the simplicial set: outside the fibre of the first
vertex of the interval nothing is left. -/
noncomputable def hullContraction (X : SSet.{u}) : hull.obj X ⊗ Δ[1] ⟶ hull.obj X where
  app l := TypeCat.ofHom fun p k h =>
    open scoped Classical in
    if (Δ[1] : SSet.{u}).map h p.2 = SSet.stdSimplex.const 1 0 k then p.1 k h else none
  naturality l l' g := by
    ext p
    funext k h
    show (if _ then p.1 k (g ≫ h) else none) = if _ then p.1 k (g ≫ h) else none
    exact if_congr (Iff.of_eq (congrArg (· = SSet.stdSimplex.const 1 0 k)
      (congrArg (fun φ => φ p.2) ((Δ[1] : SSet.{u}).map_comp g h)).symm)) rfl rfl

/-- The contraction of the hull begins at the identity. -/
theorem ι₀_hullContraction (X : SSet.{u}) : SSet.ι₀ ≫ hullContraction X = 𝟙 (hull.obj X) := by
  ext l r
  funext k h
  exact if_pos rfl

/-- The contraction of the hull ends at the simplices with nothing in them. -/
theorem ι₁_hullContraction_app (X : SSet.{u}) (l : SimplexCategoryᵒᵖ) (r : (hull.obj X).obj l) :
    (SSet.ι₁ ≫ hullContraction X).app l r = fun _ _ => none := by
  funext k h
  refine if_neg fun e => ?_
  have := congrArg (fun t => SSet.stdSimplex.asOrderHom t 0) e
  exact one_ne_zero this

/-- The contraction of the hull is natural. -/
theorem hullContraction_naturality {X Y : SSet.{u}} (f : X ⟶ Y) (l : SimplexCategoryᵒᵖ)
    (r : (hull.obj X).obj l) (t : (Δ[1] : SSet.{u}).obj l) :
    (hullContraction Y).app l ((hull.map f).app l r, t) =
      (hull.map f).app l ((hullContraction X).app l (r, t)) := by
  funext k h
  show (if _ then (r k h).map (f.app k) else none) = Option.map _ (if _ then r k h else none)
  split_ifs <;> rfl

/-- A simplicial set with a contraction to a vertex is weakly contractible. -/
theorem isWeakEquivalence_toUnit_of_contraction {X : SSet.{u}} (v : 𝟙_ SSet.{u} ⟶ X)
    (H : X ⊗ Δ[1] ⟶ X) (h₀ : SSet.ι₀ ≫ H = 𝟙 X) (h₁ : SSet.ι₁ ≫ H = toUnit X ≫ v) :
    IsWeakEquivalence (toUnit X) :=
  isWeakEquivalence_of_homotopyInverse _ v
    (HomotopyClass.mk_eq_of_homotopy
      { h := H
        h₀ := h₀
        h₁ := h₁
        rel := by
          ext _ ⟨⟨_, hx⟩, _⟩
          simp at hx }).symm
    (congrArg HomotopyClass.mk (toUnit_unique _ _))

/-- The contractible hull is weakly contractible. -/
theorem isWeakEquivalence_toUnit_hull (X : SSet.{u}) :
    IsWeakEquivalence (toUnit (hull.obj X)) :=
  isWeakEquivalence_toUnit_of_contraction
    { app := fun _ => TypeCat.ofHom fun _ _ _ => none }
    (hullContraction X) (ι₀_hullContraction X) (by
      ext l r
      exact ι₁_hullContraction_app X l r)

end CobordismGeneral
