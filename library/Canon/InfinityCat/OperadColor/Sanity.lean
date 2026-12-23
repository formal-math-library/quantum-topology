import Canon.InfinityCat.OperadColor
import Mathlib.CategoryTheory.CodiscreteCategory
import Canon.InfinityCat.InfinityOperad
import Canon.InfinityCat.LeftModuleOperad.Sanity
import Canon.Lemmas.InfinityCat.MeetFamiliesMonoidal
import Canon.Lemmas.InfinityCat.NFinOperad
import Canon.AlgebraicTopology.Quasicategory.Operad.Basic.Sanity

/-!
# Tests of the colours of an ∞-operad

* The colours of a map `p : O ⟶ N(Fin_*)` are the vertices of `O` over `⟨1⟩`, each counted once.
* The commutative ∞-operad has one colour, and so has the simplicial subset of `N(Fin_*)` cut
  out by any class of maps containing the identities, for instance the trivial ∞-operad; the
  vertex `⟨2⟩` is not a colour.
* Colours are vertices, not edges or components: the constant map from the 1-simplex at `⟨1⟩`
  has two colours. A constant map at `⟨0⟩` has none.
* Colours are not taken up to equivalence: two isomorphic objects give two colours.
* In the symmetric monoidal category of a poset with finite meets the colours are the elements.
* The ∞-operad `LM^⊗` of left modules has two colours, one for algebras and one for modules.
* The colours of an ∞-operad are the objects of an ∞-category.
* The colours of a map to `N(Fin_*)` correspond to the colours, in the sense of `SSet.Color`,
  of the corresponding map to the other nerve `N(Fin∗)` of pointed finite sets in the library.
-/

namespace InfinityCat

universe u

open CategoryTheory SSet Simplicial Opposite

variable {O : SSet.{u}}

/-- An object of `O` is a colour exactly when it lies over `⟨1⟩`. -/
theorem exists_color_iff (p : O ⟶ NFin.{u}) (x : O _⦋0⦌) :
    (∃ c : Color p, c.1 = x) ↔ p.app _ x = NFin.pt 1 :=
  ⟨by rintro ⟨c, rfl⟩; exact (vertex_mem_fibre_iff p _ _).1 c.2,
    fun h => ⟨⟨x, (vertex_mem_fibre_iff p _ _).2 h⟩, rfl⟩⟩

/-- The colours of `O` are the objects of `O` over `⟨1⟩`, each counted once. -/
def colorEquiv (p : O ⟶ NFin.{u}) : Color p ≃ {x : O _⦋0⦌ // p.app _ x = NFin.pt 1} :=
  Equiv.subtypeEquivRight fun x => vertex_mem_fibre_iff p _ x

/-- The commutative ∞-operad has exactly one colour. -/
theorem card_color_comm : Nat.card (Color (𝟙 NFin.{u})) = 1 := by
  rw [Nat.card_congr (colorEquiv _)]
  exact Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩,
    ⟨⟨NFin.pt 1, rfl⟩⟩⟩

/-- The simplicial subset of `N(Fin_*)` cut out by a class of maps containing the identities has
exactly one colour: so has the trivial ∞-operad. -/
theorem card_color_arrows (W : MorphismProperty FinPtd.{u}) (hid : ∀ a : FinPtd.{u}, W (𝟙 a)) :
    Nat.card (Color (NFin.arrows W).ι) = 1 := by
  rw [Nat.card_congr (colorEquiv _)]
  exact Nat.card_eq_one_iff_unique.2
    ⟨⟨fun a b => Subtype.ext (Subtype.ext (a.2.trans b.2.symm))⟩,
      ⟨⟨⟨NFin.pt 1, NFin.arrows.vertex_mem hid _⟩, rfl⟩⟩⟩

/-- The object `⟨2⟩` of the commutative ∞-operad is not a colour. -/
theorem not_exists_color_comm_two : ¬ ∃ c : Color (𝟙 NFin.{u}), c.1 = NFin.pt 2 := fun h =>
  absurd (NFin.pt_injective ((exists_color_iff _ _).1 h)) (by decide)

/-- Colours are objects, not morphisms or components: over the constant map `Δ¹ → N(Fin_*)` at
`⟨1⟩` there are two colours, the two vertices of `Δ¹`. -/
theorem card_color_const :
    Nat.card (Color (SSet.const (NFin.pt 1) : (Δ[1] : SSet.{u}) ⟶ NFin.{u})) = 2 := by
  rw [Nat.card_congr ((colorEquiv _).trans ((Equiv.subtypeUnivEquiv fun _ => rfl).trans
    stdSimplex.obj₀Equiv))]
  simp

/-- Colours are not taken up to equivalence: over the constant map at `⟨1⟩` on the nerve of the
groupoid with two isomorphic objects there are two colours. -/
theorem card_color_codiscrete :
    Nat.card (Color (SSet.const (NFin.pt 1) : nerve (Codiscrete (ULift.{u} Bool)) ⟶ NFin.{u}))
      = 2 := by
  rw [Nat.card_congr ((colorEquiv _).trans ((Equiv.subtypeUnivEquiv fun _ => rfl).trans
    (nerveEquiv.trans (codiscreteEquiv.trans Equiv.ulift))))]
  simp

/-- Nothing over `⟨0⟩` is a colour: a constant map at `⟨0⟩` has no colours. -/
theorem isEmpty_color_const_zero (K : SSet.{u}) :
    IsEmpty (Color (SSet.const (NFin.pt 0) : K ⟶ NFin.{u})) :=
  ⟨fun c => absurd (NFin.pt_injective ((exists_color_iff _ _).1 ⟨c, rfl⟩)) (by decide)⟩

/-- The colours of a symmetric monoidal category, here of a partial order with finite meets under
the meet, are its objects: a colour is a family with one member, that is an element. -/
theorem nonempty_color_meetFam_equiv (L : Type u) [SemilatticeInf L] [OrderTop L] :
    Nonempty (Color (MeetFam.proj L) ≃ L) := by
  have key : ∀ v : (nerve (MeetFam L)) _⦋0⦌,
      (MeetFam.proj L).app _ v = NFin.pt 1 ↔ (nerveEquiv v).card = 1 := fun v => by
    have h : nerveEquiv ((MeetFam.proj L).app (op ⦋0⦌) v) = FinPtd.of (nerveEquiv v).card := rfl
    refine ⟨fun hv => ?_, fun hv => nerveEquiv.injective ?_⟩
    · rw [hv] at h
      exact (congrArg ULift.down h).symm
    · rw [h, hv]
      rfl
  refine ⟨(colorEquiv _).trans (((Equiv.subtypeEquiv (nerveEquiv (C := MeetFam L)) key :
      {v : (nerve (MeetFam L)) _⦋0⦌ // (MeetFam.proj L).app _ v = NFin.pt 1} ≃
        {X : MeetFam L // X.card = 1})).trans
    { toFun := fun X => X.1.mem ⟨0, lt_of_lt_of_eq Nat.zero_lt_one X.2.symm⟩
      invFun := fun a => ⟨⟨1, fun _ => a⟩, rfl⟩
      left_inv := ?_
      right_inv := fun _ => rfl })⟩
  rintro ⟨⟨m, x⟩, hm⟩
  change m = 1 at hm
  subst hm
  exact Subtype.ext (congrArg (MeetFam.mk 1) (funext fun i => congrArg x (Subsingleton.elim _ _)))

/-- An example with several colours: the ∞-operad `LM^⊗` of left modules has exactly two colours,
the algebra point `(⟨1⟩, ∅)` and the module point `(⟨1⟩, {1})`. -/
theorem card_color_leftModuleOperad : Nat.card (Color leftModuleOperad) = 2 := by
  rw [Nat.card_congr (colorEquiv _)]
  exact (LeftModuleOperadSanity.natCard_vertex_over 1).trans (pow_one 2)

/-- The colours of an ∞-operad are the objects of an ∞-category: the fibre over `⟨1⟩` of an
∞-operad is a quasicategory. -/
theorem quasicategory_underlying_of_isInfinityOperad {p : O ⟶ NFin.{u}}
    (hp : IsInfinityOperad p) : Quasicategory (underlying p : SSet.{u}) :=
  haveI := hp.1
  haveI : InnerFibration p := innerFibration_of_quasicategory_nerve (D := FinPtd.{u}) p
  quasicategory_fibre p (NFin.pt 1)

/-- The colours of a map `q` to `N(Fin_*)` correspond to the colours, in the sense of
`SSet.Color`, of a map `p` to the nerve `N(Fin∗)` of the category `CategoryTheory.FinPointed`
that is isomorphic to `q` over the isomorphism of the two nerves. -/
theorem nonempty_color_equiv {O₁ O₂ : SSet.{u}} {q : O₁ ⟶ NFin.{u}}
    {p : O₂ ⟶ finPointedNerve.{u}} (ψ : O₁ ≅ O₂) (w : ψ.hom ≫ p = q ≫ nfinIso.hom) :
    Nonempty (Color q ≃ SSet.Color p) :=
  ⟨(colorEquiv q).trans ((Equiv.subtypeEquiv (ψ.app (op ⦋0⦌)).toEquiv fun x => by
    change q.app _ x = NFin.pt 1 ↔ p.app _ (ψ.hom.app _ x) = finStarVertex 1
    rw [app_hom_of_comp ψ w, ← nfinIso_hom_pt]
    exact ⟨fun h => congrArg _ h, fun h => by
      have h' := congrArg (fun y => nfinIso.inv.app _ y) h
      simpa only [inv_hom_app] using h'⟩).trans (OperadBasicSanity.colorEquiv p).symm)⟩

end InfinityCat
