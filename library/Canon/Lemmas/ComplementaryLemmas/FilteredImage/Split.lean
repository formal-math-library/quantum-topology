/-
Splitting a filtration in two changes the filtered complex, not its graded pieces.
-/
import Canon.CategoryTheory.Triangulated.Filtered
import Canon.CategoryTheory.Triangulated.TStructure.Realization
import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.CategoryTheory.Abelian.FunctorCategory

/-!
# Splitting a filtration in two

A finitely filtered complex `K` has the part `F^1 K` and the quotient `K/F^1 K`, both with the
induced filtration. Their sum `F^1 K ⊕ K/F^1 K` has the graded pieces of `K`, naturally in `K`, and
is a different filtered complex in general.

## Main definitions

* `sub`, `quot`: the part `F^1` of a filtration and the quotient by it, as filtrations.
* `split`: their sum, as a functor of finitely filtered complexes.
* `grIso`: splitting does not change the graded pieces.

## Main results

* `quasiIso_split`: splitting preserves filtered quasi-isomorphisms.
-/

noncomputable section

namespace ComplementaryLemmas.FilteredSplit

open CategoryTheory Limits Opposite CochainComplex

universe w v u

variable {K : Type u} [Category.{v} K]

/-- A square with an isomorphism on one side and a monomorphism opposite to the corner is a
pullback. -/
theorem isPullback_of_isIso_of_mono {A B D E : K} {t : A ⟶ B} {l : A ⟶ D} {r : B ⟶ E} {b : D ⟶ E}
    [IsIso l] [Mono r] (h : t ≫ r = l ≫ b) : IsPullback t l r b :=
  ⟨⟨h⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ s.snd ≫ inv l)
    (fun s ↦ by rw [← cancel_mono r, Category.assoc, Category.assoc, h, IsIso.inv_hom_id_assoc,
      s.condition])
    (fun s ↦ by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id])
    (fun s m _ hm ↦ by rw [← hm, Category.assoc, IsIso.hom_inv_id, Category.comp_id])⟩⟩

section Diagram

/-- The maps of a diagram between equal indices are isomorphisms. -/
theorem isIso_map_of_eq (X : (WithBot (WithTop ℤ))ᵒᵖ ⥤ K) {i j : WithBot (WithTop ℤ)} (h : i ≤ j)
    (e : i = j) : IsIso (X.map (homOfLE h).op) := by
  subst e
  rw [Subsingleton.elim (homOfLE h) (𝟙 i), op_id, X.map_id]
  infer_instance

/-- The index 1. -/
abbrev one : WithBot (WithTop ℤ) := ((1 : ℤ) : WithTop ℤ)

/-- The part `F^1` of a filtration, with the induced filtration. -/
def sub : ((WithBot (WithTop ℤ))ᵒᵖ ⥤ K) ⥤ (WithBot (WithTop ℤ))ᵒᵖ ⥤ K :=
  (Functor.whiskeringLeft _ _ _).obj
    (Monotone.functor (f := fun i : WithBot (WithTop ℤ) ↦ max i one)
      fun _ _ h ↦ max_le_max h le_rfl).op

/-- The inclusion of `F^1`. -/
def incl : sub (K := K) ⟶ 𝟭 _ where
  app X :=
    { app i := X.map (homOfLE (le_max_left i.unop one)).op
      naturality i _ f := (X.map_comp _ _).symm.trans
        (X.map_comp (homOfLE (le_max_left i.unop one)).op f) }
  naturality X Y f := by
    ext i
    exact (f.naturality _).symm

variable [Abelian K]

/-- The arrows `F^max(i,1) ⟶ F^i`. -/
def arrows : ((WithBot (WithTop ℤ))ᵒᵖ ⥤ K) ⥤ (WithBot (WithTop ℤ))ᵒᵖ ⥤ Arrow K where
  obj X :=
    { obj i := Arrow.mk ((incl.app X).app i)
      map f := Arrow.homMk ((sub.obj X).map f) (X.map f) ((incl.app X).naturality f) }
  map f := { app i := Arrow.homMk ((sub.map f).app i) (f.app i) }

/-- The quotient by `F^1`, with the induced filtration. -/
def quot : ((WithBot (WithTop ℤ))ᵒᵖ ⥤ K) ⥤ (WithBot (WithTop ℤ))ᵒᵖ ⥤ K :=
  arrows ⋙ (Functor.whiskeringRight _ _ _).obj (coker K)

/-- The projection to the quotient by `F^1`. -/
def proj : 𝟭 _ ⟶ quot (K := K) where
  app X :=
    { app i := cokernel.π ((incl.app X).app i)
      naturality _ _ _ := (cokernel.π_desc _ _ _).symm }
  naturality X Y f := by
    ext i
    exact (cokernel.π_desc _ _ _).symm

/-- The quotient by `F^1` is a filtration when the diagram is one. -/
theorem mono_quot_map (X : (WithBot (WithTop ℤ))ᵒᵖ ⥤ K)
    (hX : ∀ ⦃i j : WithBot (WithTop ℤ)⦄ (h : i ≤ j), Mono (X.map (homOfLE h).op))
    ⦃i j : WithBot (WithTop ℤ)⦄ (h : i ≤ j) : Mono ((quot.obj X).map (homOfLE h).op) := by
  rcases le_total j one with hj | hj
  · have : Mono (((𝟭 ((WithBot (WithTop ℤ))ᵒᵖ ⥤ K)).obj X).map (homOfLE h).op) := hX h
    have : IsIso ((sub.obj X).map (homOfLE h).op) :=
      isIso_map_of_eq X (max_le_max h le_rfl) (by rw [max_eq_right hj, max_eq_right (h.trans hj)])
    exact Abelian.mono_cokernel_map_of_isPullback
      (isPullback_of_isIso_of_mono ((incl.app X).naturality (homOfLE h).op).symm)
  · have : IsIso ((incl.app X).app (op j)) :=
      isIso_map_of_eq X (le_max_left j one) (max_eq_left hj).symm
    have : IsZero ((quot.obj X).obj (op j)) := isZero_cokernel_of_epi ((incl.app X).app (op j))
    exact ⟨fun _ _ _ ↦ this.eq_of_tgt _ _⟩

/-- Up to the index 1, steps that are equal stay equal in the quotient by `F^1`. -/
theorem isIso_quot_map (X : (WithBot (WithTop ℤ))ᵒᵖ ⥤ K) ⦃i j : WithBot (WithTop ℤ)⦄ (h : i ≤ j)
    [IsIso (X.map (homOfLE h).op)] (hj : j ≤ one) : IsIso ((quot.obj X).map (homOfLE h).op) := by
  have : IsIso ((sub.obj X).map (homOfLE h).op) :=
    isIso_map_of_eq X (max_le_max h le_rfl) (by rw [max_eq_right hj, max_eq_right (h.trans hj)])
  have : IsIso ((arrows.obj X).map (homOfLE h).op).left := this
  have : IsIso ((arrows.obj X).map (homOfLE h).op).right := ‹IsIso (X.map (homOfLE h).op)›
  have : IsIso ((arrows.obj X).map (homOfLE h).op) := Arrow.isIso_of_isIso_left_of_isIso_right _
  exact inferInstanceAs (IsIso ((coker K).map _))

/-- From the index 1 on, the quotient by `F^1` is zero. -/
theorem isZero_quot_obj (X : (WithBot (WithTop ℤ))ᵒᵖ ⥤ K) {i : WithBot (WithTop ℤ)}
    (hi : one ≤ i) : IsZero ((quot.obj X).obj (op i)) :=
  have : IsIso ((incl.app X).app (op i)) :=
    isIso_map_of_eq X (le_max_left i one) (max_eq_left hi).symm
  isZero_cokernel_of_epi ((incl.app X).app (op i))

end Diagram

section Sum

variable {D : Type*} [Category* D] [Preadditive D] {X Y Z : D} {i : X ⟶ Z} {p : Z ⟶ X} {j : Y ⟶ Z}
  {q : Z ⟶ Y}

/-- An additive functor takes the projection to a summand to an isomorphism when it takes the
other summand to zero. -/
theorem isIso_map_of_isZero {E : Type*} [Category* E] [Preadditive E] (G : D ⥤ E) [G.Additive]
    (h : p ≫ i + q ≫ j = 𝟙 Z) (hi : i ≫ p = 𝟙 X) (hY : IsZero (G.obj Y)) : IsIso (G.map p) :=
  ⟨G.map i, by
    have := congrArg G.map h
    rwa [G.map_add, G.map_comp q, hY.eq_zero_of_tgt (G.map q), zero_comp, add_zero, G.map_comp,
      G.map_id] at this, by rw [← G.map_comp, hi, G.map_id]⟩

/-- A sum of two zero objects is zero. -/
theorem isZero_of_total (h : p ≫ i + q ≫ j = 𝟙 Z) (hX : IsZero X) (hY : IsZero Y) : IsZero Z := by
  rw [IsZero.iff_id_eq_zero, ← h, hX.eq_zero_of_tgt p, hY.eq_zero_of_tgt q, zero_comp, zero_comp,
    add_zero]

variable {X' Y' Z' : D} {i' : X' ⟶ Z'} {p' : Z' ⟶ X'} {j' : Y' ⟶ Z'} {q' : Z' ⟶ Y'} {f : X ⟶ X'}
  {g : Y ⟶ Y'} {k : Z ⟶ Z'}

/-- A map of sums is a monomorphism when it is one on both summands. -/
theorem mono_of_total (h : p ≫ i + q ≫ j = 𝟙 Z) (hp : k ≫ p' = p ≫ f) (hq : k ≫ q' = q ≫ g)
    [Mono f] [Mono g] : Mono k := by
  refine Preadditive.mono_of_cancel_zero _ fun t ht ↦ ?_
  have h₁ : t ≫ p = 0 := by
    rw [← cancel_mono f, Category.assoc, ← hp, ← Category.assoc, ht, zero_comp, zero_comp]
  have h₂ : t ≫ q = 0 := by
    rw [← cancel_mono g, Category.assoc, ← hq, ← Category.assoc, ht, zero_comp, zero_comp]
  rw [← Category.comp_id t, ← h, Preadditive.comp_add, ← Category.assoc, ← Category.assoc, h₁, h₂,
    zero_comp, zero_comp, add_zero]

/-- A map of sums is an isomorphism when it is one on both summands. -/
theorem isIso_of_total (h : p ≫ i + q ≫ j = 𝟙 Z) (h' : p' ≫ i' + q' ≫ j' = 𝟙 Z')
    (hp : k ≫ p' = p ≫ f) (hq : k ≫ q' = q ≫ g) (hi : i ≫ k = f ≫ i') (hj : j ≫ k = g ≫ j')
    [IsIso f] [IsIso g] : IsIso k :=
  ⟨p' ≫ inv f ≫ i + q' ≫ inv g ≫ j, by
    rw [Preadditive.comp_add, ← Category.assoc, hp, Category.assoc, IsIso.hom_inv_id_assoc,
      ← Category.assoc k, hq, Category.assoc, IsIso.hom_inv_id_assoc, h], by
    rw [Preadditive.add_comp, Category.assoc, Category.assoc, Category.assoc, Category.assoc, hi,
      hj, IsIso.inv_hom_id_assoc, IsIso.inv_hom_id_assoc, h']⟩

end Sum

section Graded

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The order of the integers among the indices. -/
theorem coe_le_coe {m n : ℤ} (h : m ≤ n) :
    ((m : WithTop ℤ) : WithBot (WithTop ℤ)) ≤ ((n : WithTop ℤ) : WithBot (WithTop ℤ)) :=
  WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 h)

variable (X : (WithBot (WithTop ℤ))ᵒᵖ ⥤ CochainComplex C ℤ) (p : ℤ)

/-- The map `F^(p+1) ⟶ F^p`. -/
abbrev step : X.obj (op (((p + 1 : ℤ) : WithTop ℤ) : WithBot (WithTop ℤ))) ⟶
    X.obj (op ((p : WithTop ℤ) : WithBot (WithTop ℤ))) :=
  X.map (homOfLE (coe_le_coe (by omega : p ≤ p + 1))).op

/-- The projection `F^p ⟶ Gr^p`. -/
def grπ : X.obj (op ((p : WithTop ℤ) : WithBot (WithTop ℤ))) ⟶ (gr p).obj X :=
  cokernel.π (step X p)

instance : Epi (grπ X p) := inferInstanceAs (Epi (cokernel.π (step X p)))

/-- The projection to the graded piece vanishes on the next step. -/
theorem step_grπ : step X p ≫ grπ X p = 0 := cokernel.condition _

variable {X} in
/-- The projection to the graded piece is natural. -/
theorem grπ_map {Y : (WithBot (WithTop ℤ))ᵒᵖ ⥤ CochainComplex C ℤ} (f : X ⟶ Y) :
    grπ X p ≫ (gr p).map f = f.app _ ≫ grπ Y p :=
  cokernel.π_desc _ _ _

/-- The graded pieces are additive functors of the filtration. -/
instance additive_gr :
    (gr p : ((WithBot (WithTop ℤ))ᵒᵖ ⥤ CochainComplex C ℤ) ⥤ CochainComplex C ℤ).Additive where
  map_add {X Y f g} := by
    rw [← cancel_epi (grπ X p), Preadditive.comp_add, grπ_map, grπ_map, grπ_map,
      ← Preadditive.add_comp]
    rfl

variable {p}

/-- The graded pieces from 1 on are those of `F^1`. -/
theorem isIso_gr_incl (hp : 1 ≤ p) : IsIso ((gr p).map (incl.app X)) := by
  have h {m : ℤ} (hm : 1 ≤ m) : IsIso ((incl.app X).app (op ((m : WithTop ℤ) : WithBot _))) :=
    isIso_map_of_eq X (le_max_left _ one) (max_eq_left (coe_le_coe hm)).symm
  let F : Arrow.mk (step (sub.obj X) p) ⟶ Arrow.mk (step X p) :=
    Arrow.homMk ((incl.app X).app _) ((incl.app X).app _) ((incl.app X).naturality _).symm
  have : IsIso F.left := h (by omega)
  have : IsIso F.right := h hp
  have : IsIso F := Arrow.isIso_of_isIso_left_of_isIso_right _
  exact inferInstanceAs (IsIso ((coker _).map F))

/-- The graded pieces of `F^1` up to 0 are zero. -/
theorem isZero_gr_sub (hp : p ≤ 0) : IsZero ((gr p).obj (sub.obj X)) :=
  have : IsIso (step (sub.obj X) p) :=
    isIso_map_of_eq X (max_le_max (coe_le_coe (by omega)) le_rfl)
      ((max_eq_right (coe_le_coe (by omega))).trans (max_eq_right (coe_le_coe (by omega))).symm)
  isZero_cokernel_of_epi (step (sub.obj X) p)

/-- The graded pieces of the quotient by `F^1` from 1 on are zero. -/
theorem isZero_gr_quot (hp : 1 ≤ p) : IsZero ((gr p).obj (quot.obj X)) :=
  .of_epi (grπ _ p) (isZero_quot_obj X (coe_le_coe hp))

/-- The graded pieces up to 0 are those of the quotient by `F^1`. -/
theorem isIso_gr_proj (hp : p ≤ 0) : IsIso ((gr p).map (proj.app X)) := by
  let π : X ⟶ quot.obj X := proj.app X
  have he (i : (WithBot (WithTop ℤ))ᵒᵖ) : Epi (π.app i) :=
    inferInstanceAs (Epi (cokernel.π ((incl.app X).app i)))
  have hle : (((p + 1 : ℤ) : WithTop ℤ) : WithBot (WithTop ℤ)) ≤
      max ((p : WithTop ℤ) : WithBot (WithTop ℤ)) one :=
    (coe_le_coe (by omega)).trans (le_max_right _ _)
  have h : (incl.app X).app (op ((p : WithTop ℤ) : WithBot (WithTop ℤ))) ≫ grπ X p = 0 :=
    (congrArg (· ≫ grπ X p) (X.map_comp (homOfLE hle).op _)).trans
      ((Category.assoc _ _ _).trans ((congrArg _ (step_grπ X p)).trans comp_zero))
  obtain ⟨d, hd⟩ : ∃ d : (quot.obj X).obj (op ((p : WithTop ℤ) : WithBot (WithTop ℤ))) ⟶
      (gr p).obj X, π.app _ ≫ d = grπ X p := ⟨cokernel.desc _ (grπ X p) h, cokernel.π_desc _ _ _⟩
  have h' : step (quot.obj X) p ≫ d = 0 := by
    rw [← cancel_epi (π.app _), comp_zero, ← Category.assoc, ← π.naturality, Category.assoc, hd]
    exact step_grπ X p
  obtain ⟨e, he⟩ : ∃ e : (gr p).obj (quot.obj X) ⟶ (gr p).obj X, grπ (quot.obj X) p ≫ e = d :=
    ⟨cokernel.desc (step (quot.obj X) p) d h', cokernel.π_desc _ _ _⟩
  change IsIso ((gr p).map π)
  refine ⟨e, ?_, ?_⟩
  · rw [← cancel_epi (grπ X p), ← Category.assoc, grπ_map, Category.assoc, he, hd, Category.comp_id]
  · rw [← cancel_epi (grπ (quot.obj X) p), ← cancel_epi (π.app _), ← Category.assoc _ e, he,
      ← Category.assoc, hd, grπ_map, Category.comp_id]

end Graded

section Functor

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The sum of the part `F^1` of a filtration and the quotient by it. -/
abbrev sum : ((WithBot (WithTop ℤ))ᵒᵖ ⥤ CochainComplex C ℤ) ⥤
    (WithBot (WithTop ℤ))ᵒᵖ ⥤ CochainComplex C ℤ :=
  sub ⊞ quot

/-- The identity of the sum, as the sum of its two projections. -/
theorem total_app (X : (WithBot (WithTop ℤ))ᵒᵖ ⥤ CochainComplex C ℤ) :
    (biprod.fst : sum ⟶ sub).app X ≫ (biprod.inl : sub ⟶ sum).app X +
      (biprod.snd : sum ⟶ quot).app X ≫ (biprod.inr : quot ⟶ sum).app X = 𝟙 (sum.obj X) :=
  congr_app (biprod.total (X := sub) (Y := quot)) X

/-- The sum of `F^1` and the quotient by it is finitely filtered. -/
theorem isFiniteFiltration_sum {X : (WithBot (WithTop ℤ))ᵒᵖ ⥤ CochainComplex C ℤ}
    (hX : IsFiniteFiltration C X) : IsFiniteFiltration C (sum.obj X) := by
  obtain ⟨hm, a, b, ha, hb⟩ := hX
  have ht (i : (WithBot (WithTop ℤ))ᵒᵖ) := congr_app (total_app X) i
  refine ⟨fun i j h ↦ ?_, min a 1, max b 1, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have : Mono ((sub.obj X).map (homOfLE h).op) := hm (max_le_max h le_rfl)
    have := mono_quot_map X hm h
    exact mono_of_total (ht _) (((biprod.fst : sum ⟶ sub).app X).naturality _)
      (((biprod.snd : sum ⟶ quot).app X).naturality _)
  · have hi' : i ≤ one := hi.trans (coe_le_coe (min_le_right a 1))
    have : IsIso (X.map (homOfLE (bot_le : ⊥ ≤ i)).op) :=
      ha i (hi.trans (coe_le_coe (min_le_left a 1)))
    have : IsIso ((sub.obj X).map (homOfLE (bot_le : ⊥ ≤ i)).op) :=
      isIso_map_of_eq X (max_le_max bot_le le_rfl) (by rw [max_eq_right bot_le, max_eq_right hi'])
    have := isIso_quot_map X (bot_le : ⊥ ≤ i) hi'
    exact isIso_of_total (ht _) (ht _) (((biprod.fst : sum ⟶ sub).app X).naturality _)
      (((biprod.snd : sum ⟶ quot).app X).naturality _)
      (((biprod.inl : sub ⟶ sum).app X).naturality _).symm
      (((biprod.inr : quot ⟶ sum).app X).naturality _).symm
  · exact isZero_of_total (ht _)
      (hb _ (((coe_le_coe (le_max_left b 1)).trans hi).trans (le_max_left _ _)))
      (isZero_quot_obj X ((coe_le_coe (le_max_right b 1)).trans hi))

variable (C) in
/-- Splitting a finite filtration in two. -/
def split : Filtered C ⥤ Filtered C :=
  ObjectProperty.lift _ ((IsFiniteFiltration C).ι ⋙ sum) fun X ↦ isFiniteFiltration_sum X.2

/-- The graded pieces of the sum from 1 on are those of `F^1`. -/
theorem isIso_gr_fst (X : (WithBot (WithTop ℤ))ᵒᵖ ⥤ CochainComplex C ℤ) {p : ℤ} (hp : 1 ≤ p) :
    IsIso ((gr p).map ((biprod.fst : sum ⟶ sub).app X)) :=
  isIso_map_of_isZero (gr p) (total_app X) (congr_app (biprod.inl_fst (X := sub) (Y := quot)) X)
    (isZero_gr_quot X hp)

/-- The graded pieces of the sum up to 0 are those of the quotient by `F^1`. -/
theorem isIso_gr_snd (X : (WithBot (WithTop ℤ))ᵒᵖ ⥤ CochainComplex C ℤ) {p : ℤ} (hp : p ≤ 0) :
    IsIso ((gr p).map ((biprod.snd : sum ⟶ quot).app X)) :=
  isIso_map_of_isZero (gr p) ((add_comm _ _).trans (total_app X))
    (congr_app (biprod.inr_snd (X := sub) (Y := quot)) X) (isZero_gr_sub X hp)

/-- A natural map that is an isomorphism on a graded piece. -/
def isoOfIsIso {G H : ((WithBot (WithTop ℤ))ᵒᵖ ⥤ CochainComplex C ℤ) ⥤
    (WithBot (WithTop ℤ))ᵒᵖ ⥤ CochainComplex C ℤ} (τ : G ⟶ H) (p : ℤ)
    (h : ∀ X, IsIso ((gr p).map (τ.app X))) : G ⋙ gr p ≅ H ⋙ gr p :=
  NatIso.ofComponents (fun X ↦ have := h X; asIso ((gr p).map (τ.app X))) fun f ↦ by
    have := congrArg (gr p).map (τ.naturality f)
    rwa [Functor.map_comp, Functor.map_comp] at this

/-- **Splitting does not change the graded pieces.** -/
def grIso (p : ℤ) : (sum : ((WithBot (WithTop ℤ))ᵒᵖ ⥤ CochainComplex C ℤ) ⥤ _) ⋙ gr p ≅ gr p :=
  if hp : 1 ≤ p then
    isoOfIsIso biprod.fst p (fun X ↦ isIso_gr_fst X hp) ≪≫
      isoOfIsIso incl p (fun X ↦ isIso_gr_incl X hp) ≪≫ Functor.leftUnitor _
  else
    isoOfIsIso biprod.snd p (fun X ↦ isIso_gr_snd X (by omega)) ≪≫
      (isoOfIsIso proj p fun X ↦ isIso_gr_proj X (by omega)).symm ≪≫ Functor.leftUnitor _

/-- Splitting keeps filtered quasi-isomorphisms. -/
theorem quasiIso_split {X Y : Filtered C} (f : X ⟶ Y) (hf : Filtered.quasiIso C f) :
    Filtered.quasiIso C ((split C).map f) := fun p ↦ by
  have := hf p
  exact (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoOfNatIso (grIso p) (Arrow.mk f.hom))).2 this

end Functor

end ComplementaryLemmas.FilteredSplit

end
