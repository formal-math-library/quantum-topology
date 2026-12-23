import Canon.HigherFusion.FusionTwo.GradedTwoVect
import Mathlib.CategoryTheory.Simple
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests for graded 2-vector spaces

The identity of a line has scalar endomorphisms alone, lines in different degrees have no non-zero
functor between them, the simple objects are those with one summand, there are direct sums, and
functors are matrices of vector spaces.
-/

namespace HigherFusion.GradedTwoVectSanity

open CategoryTheory CategoryTheory.Limits Bicategory
open scoped Classical

universe u v

open GradedTwoVect

variable {k : Type u} [Field k] {G : Type v}

/-- `Vect` in degree `g`. -/
noncomputable def line (k : Type u) (g : G) : GradedTwoVect k G := ⟨Unit, fun _ => g⟩

/-- `Vect ⊕ Vect` in degree `g`. -/
noncomputable def twoLines (k : Type u) (g : G) : GradedTwoVect k G := ⟨Bool, fun _ => g⟩

omit [Field k] in
/-- A functor between lines in different degrees has no basis vectors. -/
theorem isEmpty_basis {g h : G} (hgh : g ≠ h) (f : GradedTwoVect.Hom (line k g) (line k h)) :
    IsEmpty f.basis :=
  ⟨fun b => hgh (f.deg_tgt b).symm⟩

/-- Lines in different degrees have only zero functors between them. -/
theorem isZero_of_deg_ne {g h : G} (hgh : g ≠ h) (f : line k g ⟶ line k h) : IsZero f := by
  have he : IsEmpty f.basis := isEmpty_basis hgh f
  rw [IsZero.iff_id_eq_zero]
  ext b c
  exact he.elim b

omit [Field k] in
/-- Between lines of one degree every dimension occurs. -/
theorem exists_card_basis (g : G) (n : ℕ) :
    ∃ f : line k g ⟶ line k g, Fintype.card f.basis = n := by
  refine ⟨⟨Fin n, fun _ => (), fun _ => (), fun _ => rfl⟩, ?_⟩
  exact Fintype.card_fin n

omit [Field k] in
/-- Functors compose as matrices of vector spaces: on lines the dimensions multiply. -/
theorem card_basis_comp (g : G) (f f' : line k g ⟶ line k g) :
    Fintype.card (f ≫ f').basis = Fintype.card f.basis * Fintype.card f'.basis := by
  refine (Fintype.card_congr
    { toFun := fun p => (p.fst, p.snd)
      invFun := fun p => Meet.mk p.1 p.2 rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }).trans (Fintype.card_prod _ _)

/-- Natural transformations between functors on lines are all the matrices of their shape. -/
theorem finrank_hom₂_line (g : G) (f f' : line k g ⟶ line k g) :
    Module.finrank k (f ⟶ f') = Fintype.card f.basis * Fintype.card f'.basis := by
  let e : (f ⟶ f') ≃ₗ[k] (f.basis → f'.basis → k) :=
    { toFun := fun η => η.mat
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun m => ⟨m, fun _ _ h => absurd ⟨rfl, rfl⟩ h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [e.finrank_eq]
  simp [Module.finrank_pi_fintype]

/-- A natural transformation does not mix two simple summands. -/
theorem mat_eq_zero_of_ne (g : G) (η : 𝟙 (twoLines k g) ⟶ 𝟙 (twoLines k g)) :
    η.mat true false = 0 :=
  η.mat_eq_zero true false fun h => Bool.noConfusion h.1

/-- An endomorphism of an identity functor is a scalar on each summand: for one summand it is a
multiple of the identity. -/
theorem eq_smul_id (g : G) (η : 𝟙 (line k g) ⟶ 𝟙 (line k g)) :
    η = η.mat () () • 𝟙 (𝟙 (line k g)) := by
  ext b c
  refine Eq.trans ?_ ((congrArg (η.mat () () * ·)
    (if_pos (Subsingleton.elim (α := Unit) b c))).trans (mul_one _)).symm
  exact congrArg₂ η.mat (Subsingleton.elim (α := Unit) b ()) (Subsingleton.elim (α := Unit) c ())

/-- The identity of a graded 2-vector space is simple just when there is one simple summand. -/
theorem simple_id_iff (X : GradedTwoVect k G) : Simple (𝟙 X) ↔ Fintype.card X.ι = 1 := by
  constructor
  · intro hs
    have hne : Nonempty X.ι := by
      by_contra h
      rw [not_nonempty_iff] at h
      refine Simple.not_isZero (𝟙 X) ((IsZero.iff_id_eq_zero _).2 ?_)
      ext b
      exact h.elim b
    obtain ⟨x⟩ := hne
    refine Fintype.card_eq_one_iff.2 ⟨x, fun y => ?_⟩
    by_contra hyx
    let f : X ⟶ X := ⟨Unit, fun _ => x, fun _ => x, fun _ => rfl⟩
    let i : f ⟶ 𝟙 X :=
      ⟨fun _ c => if c = x then 1 else 0, fun _ c h => if_neg fun hc => h ⟨hc.symm, hc.symm⟩⟩
    have h₁ : ∀ u, i.mat u x = 1 := fun _ => if_pos rfl
    have h₂ : ∀ u, i.mat u y = 0 := fun _ => if_neg hyx
    have hi : Mono i := ⟨fun {Z} a b hab => by
      ext z u
      have h : ∑ c, a.mat z c * i.mat c x = ∑ c, b.mat z c * i.mat c x :=
        congrArg (fun t => t.mat z x) hab
      simp only [h₁, mul_one] at h
      rw [Fintype.sum_unique, Fintype.sum_unique] at h
      rwa [Subsingleton.elim u default]⟩
    have h0 : i ≠ 0 := fun h =>
      one_ne_zero ((h₁ ()).symm.trans (congrArg (fun t => t.mat () x) h))
    have := (hs.mono_isIso_iff_nonzero i).2 h0
    have h3 : ∑ c, (inv i).mat y c * i.mat c y = 1 :=
      (congrArg (fun t => t.mat y y) (IsIso.inv_hom_id i)).trans (if_pos rfl)
    simp only [h₂, mul_zero, Finset.sum_const_zero] at h3
    exact zero_ne_one h3
  · intro h
    obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 h
    refine ⟨fun {Z} i hi => ⟨?_, fun h0 => ?_⟩⟩
    · rintro hi' rfl
      have h3 := congrArg (fun t => t.mat x x) (IsIso.inv_hom_id (0 : Z ⟶ 𝟙 X))
      simp only [comp_zero] at h3
      exact zero_ne_one (h3.trans (if_pos rfl))
    · obtain ⟨b, hb⟩ : ∃ b, i.mat b x ≠ 0 := by
        by_contra! hb
        exact h0 (hom₂_ext fun b c => (congrArg (i.mat b) (hx c)).trans (hb b))
      let r : 𝟙 X ⟶ Z := ⟨fun _ c => if c = b then (i.mat b x)⁻¹ else 0, fun c d hne =>
        (hne ⟨(hx _).trans (hx _).symm, (hx _).trans (hx _).symm⟩).elim⟩
      have hr : r ≫ i = 𝟙 (𝟙 X) := by
        ext c d
        obtain rfl := (hx c).trans (hx d).symm
        obtain rfl := hx c
        rw [comp_mat]
        simp [r, Hom₂.mat, id_mat, hb]
      have : IsSplitEpi i := ⟨⟨r, hr⟩⟩
      exact isIso_of_mono_of_isSplitEpi i

/-- `Vect ⊕ Vect` is not simple. -/
theorem not_simple_twoLines (g : G) : ¬ Simple (𝟙 (twoLines k g)) := by
  intro h
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 ((simple_id_iff (twoLines k g)).1 h)
  exact Bool.false_ne_true ((hx false).trans (hx true).symm)

/-- Whiskering by a functor with a basis vector loses nothing on lines. -/
theorem whiskerLeft_injective (g : G) (f f₁ f₂ : line k g ⟶ line k g) (b : f.basis)
    (η θ : f₁ ⟶ f₂) (h : f ◁ η = f ◁ θ) : η = θ := by
  ext c d
  have h' := congrArg (fun t => t.mat (Meet.mk b c rfl) (Meet.mk b d rfl)) h
  simpa [whiskerLeft_mat] using h'

/-- Scalars on two composable identities of a line compose horizontally by multiplication. -/
theorem horizontal_mul (g : G) (η θ : 𝟙 (line k g) ⟶ 𝟙 (line k g))
    (p q : (𝟙 (line k g) ≫ 𝟙 (line k g)).basis) :
    ((η ▷ 𝟙 (line k g)) ≫ (𝟙 (line k g) ◁ θ)).mat p q = η.mat () () * θ.mat () () := by
  refine ((sum_whisker p q η θ).2).trans ?_
  exact congrArg₂ (· * ·)
    (congrArg₂ η.mat (Subsingleton.elim (α := Unit) _ _) (Subsingleton.elim (α := Unit) _ _))
    (congrArg₂ θ.mat (Subsingleton.elim (α := Unit) _ _) (Subsingleton.elim (α := Unit) _ _))

/-- The exchange of two elements. -/
def boolSwap : Bool ≃ Bool := ⟨not, not, Bool.not_not, Bool.not_not⟩

/-- Exchanging the two summands of `Vect ⊕ Vect` is a self-equivalence of order two. -/
theorem nonempty_swap_comp_swap (g : G) :
    Nonempty (reindex (X := twoLines k g) (Y := twoLines k g) boolSwap (fun _ => rfl) ≫
      reindex (X := twoLines k g) (Y := twoLines k g) boolSwap (fun _ => rfl) ≅
        𝟙 (twoLines k g)) := by
  let s := reindex (X := twoLines k g) (Y := twoLines k g) boolSwap (fun _ => rfl)
  refine ⟨relabel (f := s ≫ s) (g := 𝟙 (twoLines k g))
    { toFun := fun p => p.fst
      invFun := fun b => Meet.mk (f := s) (g := s) b (boolSwap b) rfl
      left_inv := fun p => Meet.ext rfl p.meet
      right_inv := fun _ => rfl }
    (fun _ => rfl) (fun p => ?_)⟩
  exact ((Bool.not_not p.fst).symm).trans (congrArg not p.meet)

/-- A functor and a natural transformation between two lines of one degree that are not zero. -/
theorem exists_nonzero_hom₂ (g : G) : ∃ (f : line k g ⟶ line k g) (η : f ⟶ f), η ≠ 0 :=
  ⟨𝟙 _, 𝟙 _, fun h => one_ne_zero (α := k)
    (((if_pos rfl).symm).trans (congrArg (fun t => t.mat () ()) h))⟩

/-- The unitors are the relabellings without coefficient: on the identity of a line they are `1`. -/
theorem leftUnitor_line (g : G) (p : (𝟙 (line k g) ≫ 𝟙 (line k g)).basis) :
    (λ_ (𝟙 (line k g))).hom.mat p p.snd = 1 := by
  rw [leftUnitor_eq, monoIso_hom]
  exact (monoHom_mat_apply (idCompEquiv (𝟙 (line k g))) _ (idCompEquiv_src _)
    (idCompEquiv_tgt _) p).trans
    Units.val_one

/-- The zero category is a graded 2-vector space: every functor out of it is zero. -/
theorem exists_zero_object : ∃ X : GradedTwoVect k G, ∀ (Y) (f : X ⟶ Y), IsZero f := by
  refine ⟨⟨Empty, Empty.elim⟩, fun Y f => ?_⟩
  have he : IsEmpty f.basis := ⟨fun b => (f.src b).elim⟩
  rw [IsZero.iff_id_eq_zero]
  ext b c
  exact he.elim b

/-- Two graded 2-vector spaces have a direct sum: each is a retract of it, and the inclusion of
one followed by the projection to the other is zero. -/
theorem exists_directSum (X Y : GradedTwoVect k G) :
    ∃ (S : GradedTwoVect k G) (i : X ⟶ S) (p : S ⟶ X) (j : Y ⟶ S) (q : S ⟶ Y),
      Nonempty (i ≫ p ≅ 𝟙 X) ∧ Nonempty (j ≫ q ≅ 𝟙 Y) ∧ IsZero (i ≫ q) ∧ IsZero (j ≫ p) := by
  let S : GradedTwoVect k G := ⟨X.ι ⊕ Y.ι, Sum.elim X.deg Y.deg⟩
  let i : X ⟶ S := ⟨X.ι, id, Sum.inl, fun _ => rfl⟩
  let p : S ⟶ X := ⟨X.ι, Sum.inl, id, fun _ => rfl⟩
  let j : Y ⟶ S := ⟨Y.ι, id, Sum.inr, fun _ => rfl⟩
  let q : S ⟶ Y := ⟨Y.ι, Sum.inr, id, fun _ => rfl⟩
  refine ⟨S, i, p, j, q, ⟨relabel (f := i ≫ p) (g := 𝟙 X)
    { toFun := fun m => m.fst
      invFun := fun x => Meet.mk (f := i) (g := p) x x rfl
      left_inv := fun m => Meet.ext rfl (Sum.inl_injective m.meet)
      right_inv := fun _ => rfl } (fun _ => rfl) fun m => Sum.inl_injective m.meet⟩,
    ⟨relabel (f := j ≫ q) (g := 𝟙 Y)
    { toFun := fun m => m.fst
      invFun := fun x => Meet.mk (f := j) (g := q) x x rfl
      left_inv := fun m => Meet.ext rfl (Sum.inr_injective m.meet)
      right_inv := fun _ => rfl } (fun _ => rfl) fun m => Sum.inr_injective m.meet⟩, ?_, ?_⟩
  · rw [IsZero.iff_id_eq_zero]
    ext m
    exact (Sum.inl_ne_inr m.meet).elim
  · rw [IsZero.iff_id_eq_zero]
    ext m
    exact (Sum.inr_ne_inl m.meet).elim

end HigherFusion.GradedTwoVectSanity
