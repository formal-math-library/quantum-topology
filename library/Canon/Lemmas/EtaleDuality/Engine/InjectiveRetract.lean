import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Subobject
import Mathlib.CategoryTheory.Abelian.Injective.Basic
import Mathlib.CategoryTheory.Limits.MonoCoprod
import Mathlib.Order.TeichmullerTukey

/-!
# Injective objects as retracts of coproducts

Let `P` be a class of injective objects in a Grothendieck abelian category, such that every nonzero
object has a nonzero subobject that embeds in an object in `P`. If coproducts of injective objects
are injective, then every injective object is a retract of a coproduct of objects in `P`.

## Main results

* `EtaleDuality.exists_retract_sigma`: injective objects are retracts of coproducts.
-/

universe w v u

open CategoryTheory Limits

attribute [local instance] IsFiltered.isConnected

namespace EtaleDuality

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C] {J : C}

/-- A partial coproduct of a coproduct that embeds in an object embeds in it. -/
theorem mono_sigmaDesc_comp {α β : Type w} {A : β → C} {f : ∀ b, A b ⟶ J} (h : Mono (Sigma.desc f))
    {i : α → β} (hi : Function.Injective i) : Mono (Sigma.desc fun a ↦ f (i a)) := by
  have e : Sigma.desc (f := A ∘ i) (fun a ↦ f (i a)) =
      Sigma.desc (f := A ∘ i) (fun a ↦ Sigma.ι A (i a)) ≫ Sigma.desc f :=
    Sigma.hom_ext _ _ fun a ↦ by rw [Sigma.ι_desc, Sigma.ι_desc_assoc, Sigma.ι_desc]
  have := MonoCoprod.mono_of_injective' A i hi
  exact e ▸ mono_comp _ _

set_option backward.isDefEq.respectTransparency false in
/-- A coproduct embeds in an object if all finite partial coproducts do. -/
theorem mono_sigmaDesc_of_finset {α : Type w} {A : α → C} {f : ∀ a, A a ⟶ J}
    (h : ∀ s : Finset (Discrete α), Mono (Sigma.desc fun a : s ↦ f a.1.as)) :
    Mono (Sigma.desc f) := by
  let t : CoproductsFromFiniteFiltered.liftToFinsetObj (Discrete.functor A) ⟶
      (Functor.const _).obj J :=
    { app s := Sigma.desc fun a ↦ f a.1.as
      naturality s t g := Sigma.hom_ext _ _ fun a ↦ by simp }
  have h' s : Mono (t.app s) := h s
  have := NatTrans.mono_of_mono_app t
  exact colim.map_mono' t (CoproductsFromFiniteFiltered.isColimitFiniteSubproductsCocone A)
    (isColimitConstCocone _ J) _ fun s ↦ Sigma.hom_ext _ _ fun a ↦ by simp [t]

/-- A coproduct that embeds in an object and a further subobject that meets it in `0` embed
together. -/
theorem mono_sigmaDesc_insert {S : Type w} {A : S → C} {f : ∀ s, A s ⟶ J} {T : Set S} {m : S}
    (hm : m ∉ T) [Mono (f m)] (hT : Mono (Sigma.desc fun s : T ↦ f s))
    (h : ∀ {Z : C} (a : Z ⟶ A m) (b : Z ⟶ ∐ fun s : T ↦ A s),
      a ≫ f m = b ≫ Sigma.desc (fun s : T ↦ f s) → a = 0) :
    Mono (Sigma.desc fun s : ↑(insert m T) ↦ f s) := by
  classical
  refine Preadditive.mono_of_cancel_zero _ fun {Z} g hg ↦ ?_
  let i : A m ⟶ ∐ fun s : ↑(insert m T) ↦ A s :=
    Sigma.ι (fun s : ↑(insert m T) ↦ A s) ⟨m, T.mem_insert m⟩
  let j : (∐ fun s : T ↦ A s) ⟶ ∐ fun s : ↑(insert m T) ↦ A s :=
    Sigma.desc fun s ↦ Sigma.ι (fun s : ↑(insert m T) ↦ A s) ⟨s, T.mem_insert_of_mem m s.2⟩
  let p : (∐ fun s : ↑(insert m T) ↦ A s) ⟶ A m :=
    Sigma.desc fun s ↦ if hs : s.1 = m then eqToHom (by rw [hs]) else 0
  let q : (∐ fun s : ↑(insert m T) ↦ A s) ⟶ ∐ fun s : T ↦ A s :=
    Sigma.desc fun s ↦ if hs : s.1 ∈ T then Sigma.ι (fun s : T ↦ A s) ⟨s.1, hs⟩ else 0
  have hi : i ≫ Sigma.desc (fun s : ↑(insert m T) ↦ f s) = f m := Sigma.ι_desc _ _
  have hj : j ≫ Sigma.desc (fun s : ↑(insert m T) ↦ f s) = Sigma.desc fun s : T ↦ f s :=
    Sigma.hom_ext _ _ fun s ↦ by simp [j]
  have e : p ≫ i + q ≫ j = 𝟙 _ := by
    refine Sigma.hom_ext _ _ fun ⟨s, hs⟩ ↦ ?_
    rcases hs with rfl | hs
    · simp [p, q, i, j, hm]
    · have hs' : s ≠ m := fun h ↦ hm (h ▸ hs)
      simp [p, q, i, j, hs, hs']
  have h' : (g ≫ p) ≫ f m = (-(g ≫ q)) ≫ Sigma.desc (fun s : T ↦ f s) := by
    rw [← hi, ← hj, Preadditive.neg_comp, eq_neg_iff_add_eq_zero]
    simpa using congr(g ≫ $e ≫ Sigma.desc (fun s : ↑(insert m T) ↦ f s)).trans
      (by simpa using hg)
  have h₁ := h _ _ h'
  have h₂ : g ≫ q = 0 := by
    rw [h₁, zero_comp] at h'
    exact neg_eq_zero.1 (zero_of_comp_mono _ h'.symm)
  simpa [reassoc_of% h₁, reassoc_of% h₂] using congr(g ≫ $e).symm

/-- If every nonzero object has a nonzero subobject that embeds in an injective object in `P`, and
coproducts of injective objects are injective, then every injective object is a retract of a
coproduct of injective objects in `P`. -/
theorem exists_retract_sigma {P : ObjectProperty C}
    (hP : ∀ K : C, ¬ IsZero K → ∃ (M I : C) (i : M ⟶ K) (j : M ⟶ I),
      ¬ IsZero M ∧ Mono i ∧ Mono j ∧ Injective I ∧ P I)
    (h : ∀ {α : Type w} (I : α → C), (∀ a, Injective (I a)) → Injective (∐ I)) (J : C)
    [Injective J] :
    ∃ (α : Type w) (I : α → C), (∀ a, Injective (I a) ∧ P (I a)) ∧ Nonempty (Retract J (∐ I)) := by
  let S := Shrink.{w} (Subobject J)
  let A (s : S) : Subobject J := (equivShrink _).symm s
  let F : Set (Set S) := {T | (∀ s ∈ T, ¬ IsZero (A s : C) ∧ ∃ (I : C) (j : (A s : C) ⟶ I),
    Mono j ∧ Injective I ∧ P I) ∧ Mono (Sigma.desc fun s : T ↦ (A s).arrow)}
  have hF : Order.IsOfFiniteCharacter F := by
    refine fun T ↦ ⟨fun hT y hy _ ↦ ⟨fun s hs ↦ hT.1 s (hy hs),
      mono_sigmaDesc_comp (f := fun s : T ↦ (A s).arrow) hT.2 (Set.inclusion_injective hy)⟩,
      fun hT ↦ ⟨fun s hs ↦ (hT {s} (by simpa) (Set.finite_singleton s)).1 s rfl, ?_⟩⟩
    refine mono_sigmaDesc_of_finset fun s ↦ ?_
    let y : Set S := (fun a : Discrete T ↦ a.as.1) '' s
    have hy := (hT y (by rintro _ ⟨a, -, rfl⟩; exact a.as.2) (s.finite_toSet.image _)).2
    exact mono_sigmaDesc_comp (f := fun s : y ↦ (A s).arrow) hy
      (i := fun a : s ↦ ⟨a.1.as.1, a.1, a.2, rfl⟩)
      fun a b h ↦ Subtype.ext (Discrete.ext (Subtype.ext congr($h.1)))
  obtain ⟨T, -, hT⟩ := hF.exists_maximal (x := ∅)
    ⟨fun _ ↦ False.elim, Preadditive.mono_of_cancel_zero _ fun g _ ↦
      (IsZero.iff_id_eq_zero _ |>.2 (Sigma.hom_ext _ _ fun s ↦ s.2.elim)).eq_of_tgt _ _⟩
  choose I j hj hI hI' using fun s : T ↦ (hT.1.1 s s.2).2
  have := hT.1.2
  have := h I hI
  have := HasFiniteBiproducts.of_hasFiniteProducts (C := C)
  have : AB4OfSize.{w} C := AB4.of_AB5 C
  have hj' s : Mono ((Discrete.natTrans fun s ↦ j s.as :
    Discrete.functor (fun s : T ↦ (A s : C)) ⟶ Discrete.functor I).app s) := hj s.as
  have := NatTrans.mono_of_mono_app (Discrete.natTrans fun s ↦ j s.as :
    Discrete.functor (fun s : T ↦ (A s : C)) ⟶ Discrete.functor I)
  have : Mono (Limits.Sigma.map j) := colim.map_mono _
  let g := Injective.factorThru (Limits.Sigma.map j) (Sigma.desc fun s : T ↦ (A s).arrow)
  have hg : (Sigma.desc fun s : T ↦ (A s).arrow) ≫ g = Limits.Sigma.map j :=
    Injective.comp_factorThru _ _
  have : Mono g := by
    refine Preadditive.mono_of_isZero_kernel _ (by_contra fun hK ↦ ?_)
    obtain ⟨M, I', i, j', hM, _, _, hI₁, hI₂⟩ := hP _ hK
    let m : S := equivShrink _ (Subobject.mk (i ≫ kernel.ι g))
    have hm : A m = Subobject.mk (i ≫ kernel.ι g) := (equivShrink _).symm_apply_apply _
    have hZ {Z : C} (a : Z ⟶ A m) (b : Z ⟶ ∐ fun s : T ↦ (A s : C))
        (hab : a ≫ (A m).arrow = b ≫ Sigma.desc fun s : T ↦ (A s).arrow) : a = 0 := by
      have h₁ : (A m).arrow ≫ g = 0 := by
        rw [hm, ← Subobject.underlyingIso_hom_comp_eq_mk_assoc]
        simp
      have h₂ : b = 0 := by
        refine zero_of_comp_mono (Limits.Sigma.map j) ?_
        rw [← hg, ← Category.assoc, ← hab, Category.assoc, h₁, comp_zero]
      exact zero_of_comp_mono (A m).arrow (by rw [hab, h₂, zero_comp])
    let e : (A m : C) ≅ M := eqToIso (by rw [hm]) ≪≫ Subobject.underlyingIso _
    have hm₀ : ¬ IsZero (A m : C) := fun h ↦ hM (h.of_iso e.symm)
    have hm₁ : m ∉ T := fun h ↦ hm₀ ((IsZero.iff_id_eq_zero _).2
      (hZ (𝟙 _) (Sigma.ι (fun s : T ↦ (A s : C)) ⟨m, h⟩) (by simp)))
    refine hm₁ (hT.le_of_ge (y := insert m T) ⟨?_,
      mono_sigmaDesc_insert (f := fun s ↦ (A s).arrow) hm₁ hT.1.2 hZ⟩
      (Set.subset_insert m T) (Set.mem_insert m T))
    rintro s (rfl | hs)
    · exact ⟨hm₀, I', e.hom ≫ j', mono_comp _ _, hI₁, hI₂⟩
    · exact hT.1.1 s hs
  exact ⟨T, I, fun s ↦ ⟨hI s, hI' s⟩, ⟨⟨g, Injective.factorThru (𝟙 J) g,
    Injective.comp_factorThru _ _⟩⟩⟩

end EtaleDuality
