/-
The precosheaf of finitely many point defects on a space.
-/
import Canon.AlgebraicTopology.TQFT.FactorizationHomology.Skein
import Mathlib.Algebra.Group.Indicator
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# The precosheaf of point defects

For a set `P` of points and a commutative monoid `R`, the functions to `R` whose multiplicative
support lies in `U ∩ P` form a precosheaf in `U`.  It is multiplicative on disjoint unions, it
satisfies codescent for Weiss covers when `P` is finite, and it inverts exactly the inclusions
that add no point of `P`.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits TopologicalSpace Function

namespace DefectPrecosheaf

variable {X : Type} [TopologicalSpace X] (P : Set X) (R : Type) [CommMonoid R]

/-- The functions that differ from `1` only at the points of `P` in `U`. -/
abbrev Sections (U : Opens X) : Type := {f : X → R // mulSupport f ⊆ (U : Set X) ∩ P}

/-- The precosheaf of such functions; inclusions extend by `1`. -/
def functor : Opens X ⥤ Type where
  obj U := Sections P R U
  map h := TypeCat.ofHom fun f => ⟨f.1, f.2.trans (Set.inter_subset_inter_left _ h.le)⟩

/-- Pointwise multiplication into the union of two disjoint open sets. -/
def mul (U V : Opens X) (_ : Disjoint U V) :
    (functor P R).obj U ⊗ (functor P R).obj V ⟶ (functor P R).obj (U ⊔ V) :=
  TypeCat.ofHom fun (p : Sections P R U × Sections P R V) =>
    (⟨p.1.1 * p.2.1, fun _ hx => (mulSupport_mul _ _ hx).elim
      (fun h => ⟨Or.inl (p.1.2 h).1, (p.1.2 h).2⟩)
      fun h => ⟨Or.inr (p.2.2 h).1, (p.2.2 h).2⟩⟩ : Sections P R (U ⊔ V))

theorem isIso_mul (U V : Opens X) (h : Disjoint U V) : IsIso (mul P R U V h) := by
  classical
  have hd : ∀ x ∈ U, x ∉ V := fun x hU hV => by
    simpa only [Opens.mem_bot] using h.le_bot (Opens.mem_inf.2 ⟨hU, hV⟩)
  have out : ∀ {W : Opens X} (f : Sections P R W) {x : X}, x ∉ W → f.1 x = 1 :=
    fun {W} f {x} hx => by_contra fun hne => hx (f.2 hne).1
  refine (isIso_iff_bijective _).2 ⟨?_, fun g => ?_⟩
  · rintro ⟨f, g⟩ ⟨f', g'⟩ e
    have e' : ∀ x, f.1 x * g.1 x = f'.1 x * g'.1 x := congrFun (congrArg Subtype.val e)
    refine Prod.ext (Subtype.ext (funext fun x => ?_)) (Subtype.ext (funext fun x => ?_))
    · by_cases hx : x ∈ U
      · simpa only [out g (hd x hx), out g' (hd x hx), mul_one] using e' x
      · rw [out f hx, out f' hx]
    · by_cases hx : x ∈ V
      · simpa only [out f fun hU => hd x hU hx, out f' fun hU => hd x hU hx, one_mul] using e' x
      · rw [out g hx, out g' hx]
  · refine ⟨(⟨(U : Set X).mulIndicator g.1, fun x hx => ?_⟩,
      ⟨(U : Set X)ᶜ.mulIndicator g.1, fun x hx => ?_⟩), Subtype.ext ?_⟩
    · rw [Set.mulSupport_mulIndicator] at hx
      exact ⟨hx.1, (g.2 hx.2).2⟩
    · rw [Set.mulSupport_mulIndicator] at hx
      exact ⟨(Opens.mem_sup.1 (g.2 hx.2).1).resolve_left hx.1, (g.2 hx.2).2⟩
    · exact Set.mulIndicator_self_mul_compl _ _

/-- The unit: the constant function `1` on the empty set. -/
def unit : 𝟙_ Type ⟶ (functor P R).obj ⊥ :=
  TypeCat.ofHom fun _ : PUnit => (⟨fun _ => 1, by simp [mulSupport]⟩ : Sections P R ⊥)

theorem isIso_unit : IsIso (unit P R) :=
  (isIso_iff_bijective _).2 ⟨fun _ _ _ => rfl, fun g => ⟨PUnit.unit, Subtype.ext <| funext fun _ =>
    by_contra fun hne => (g.2 (Ne.symm hne)).1⟩⟩

theorem mul_naturality {U U' V V' : Opens X} (hU : U ≤ U') (hV : V ≤ V') (h : Disjoint U' V') :
    ((functor P R).map (homOfLE hU) ⊗ₘ (functor P R).map (homOfLE hV)) ≫ mul P R U' V' h =
      mul P R U V (h.mono hU hV) ≫ (functor P R).map (homOfLE (sup_le_sup hU hV)) :=
  ConcreteCategory.hom_ext _ _ fun _ => rfl

theorem mul_assoc' (U V W : Opens X) (h₁ : Disjoint U V) (h₂ : Disjoint (U ⊔ V) W)
    (h₃ : Disjoint V W) (h₄ : Disjoint U (V ⊔ W)) :
    mul P R U V h₁ ▷ (functor P R).obj W ≫ mul P R _ W h₂ ≫
        (functor P R).map (homOfLE (sup_assoc U V W).le) =
      (α_ _ _ _).hom ≫ (functor P R).obj U ◁ mul P R V W h₃ ≫ mul P R U _ h₄ :=
  ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext (mul_assoc _ _ _)

theorem mul_comm' (U V : Opens X) (h : Disjoint U V) :
    (β_ _ _).hom ≫ mul P R V U h.symm =
      mul P R U V h ≫ (functor P R).map (homOfLE (sup_comm U V).le) :=
  ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext (mul_comm _ _)

theorem unit_mul (U : Opens X) :
    unit P R ▷ (functor P R).obj U ≫ mul P R ⊥ U disjoint_bot_left =
      (λ_ _).hom ≫ (functor P R).map (homOfLE le_sup_right) :=
  ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext (one_mul _)

variable {P}

/-- An inclusion that adds no defect is sent to an isomorphism. -/
theorem isIso_map {U V : Opens X} (h : U ≤ V) (hP : ∀ x ∈ P, x ∈ V → x ∈ U) :
    IsIso ((functor P R).map (homOfLE h)) := by
  refine (isIso_iff_bijective _).2 ⟨fun f g e => Subtype.ext ?_, fun g => ?_⟩
  · have e' := congrArg Subtype.val e
    exact e'
  · exact ⟨⟨g.1, fun x hx => ⟨hP x (g.2 hx).2 (g.2 hx).1, (g.2 hx).2⟩⟩, rfl⟩

/-- An inclusion that adds a defect is not sent to an isomorphism. -/
theorem not_isIso_map {U V : Opens X} (h : U ≤ V) [Nontrivial R] {p : X} (hp : p ∈ P)
    (hV : p ∈ V) (hU : p ∉ U) : ¬ IsIso ((functor P R).map (homOfLE h)) := by
  classical
  intro hi
  obtain ⟨a, ha⟩ := exists_ne (1 : R)
  obtain ⟨f, hf⟩ := ((isIso_iff_bijective _).1 hi).2
    ⟨Pi.mulSingle p a, Pi.mulSupport_mulSingle_subset.trans
      (Set.singleton_subset_iff.2 ⟨hV, hp⟩)⟩
  have h1 : f.1 p = 1 := by_contra fun hne => hU (f.2 hne).1
  have h2 : f.1 p = Pi.mulSingle (M := fun _ => R) p a p := congrFun (congrArg Subtype.val hf) p
  rw [h1, Pi.mulSingle_eq_same] at h2
  exact ha h2.symm

/-- Weiss codescent: one member of a cover contains all the defects in the covered set. -/
theorem nonempty_isColimit (hfin : P.Finite) (U : Opens X) {ι : Type} (W : ι → Opens X)
    (hW : U.IsWeissCover W) :
    Nonempty (IsColimit ((functor P R).mapCocone (U.weissCocone W hW.1))) := by
  obtain ⟨i, hi⟩ := hW.2 (hfin.inter_of_right (U : Set X)).toFinset
    (by rw [Set.Finite.coe_toFinset]; exact Set.inter_subset_left)
  rw [Set.Finite.coe_toFinset] at hi
  let J := {V : Opens X // ∃ k, V ≤ W k}
  let top : J := ⟨W i, i, le_rfl⟩
  let k : (functor P R).obj (W i) ⟶ (functor P R).obj U := (functor P R).map (homOfLE (hW.1 i))
  have hk : IsIso k := isIso_map R (hW.1 i) fun x hx hU => hi ⟨hU, hx⟩
  refine ⟨{ desc := fun s => (@asIso _ _ _ _ k hk).inv ≫ s.ι.app top
            fac := fun s j => ?_
            uniq := fun s m hm => ?_ }⟩
  · let meet : J := ⟨j.1 ⊓ W i, i, inf_le_right⟩
    let a : (functor P R).obj meet.1 ⟶ (functor P R).obj j.1 :=
      (functor P R).map (homOfLE (show meet.1 ≤ j.1 from inf_le_left))
    let b : (functor P R).obj meet.1 ⟶ (functor P R).obj (W i) :=
      (functor P R).map (homOfLE (show meet.1 ≤ W i from inf_le_right))
    let l : (functor P R).obj j.1 ⟶ (functor P R).obj U :=
      (functor P R).map (homOfLE (j.2.choose_spec.trans (hW.1 _)))
    have ha : IsIso a := isIso_map R _ fun x hx hj =>
      Opens.mem_inf.2 ⟨hj, hi ⟨(j.2.choose_spec.trans (hW.1 _)) hj, hx⟩⟩
    have hal : a ≫ l = b ≫ k := ((functor P R).map_comp _ _).symm.trans
      ((congrArg (functor P R).map (Subsingleton.elim _ _)).trans ((functor P R).map_comp _ _))
    have e₁ : a ≫ s.ι.app j = s.ι.app meet :=
      s.w (homOfLE (show meet ≤ j from (inf_le_left : meet.1 ≤ j.1)))
    have e₂ : b ≫ s.ι.app top = s.ι.app meet :=
      s.w (homOfLE (show meet ≤ top from (inf_le_right : meet.1 ≤ W i)))
    refine (cancel_epi a).1 (Eq.trans ?_ e₁.symm)
    refine Eq.trans ?_ e₂
    exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hal).trans
      (Category.assoc _ _ _))).trans
        (congrArg (b ≫ ·) ((@asIso _ _ _ _ k hk).hom_inv_id_assoc _))
  · exact ((@asIso _ _ _ _ k hk).eq_inv_comp).2 (hm top)

end DefectPrecosheaf

end
