/-
Tests for Rouquier's 2-category `A₁`.
-/
import Canon.KacMoody.RightDual
import Canon.KacMoody.TwoCategory.Sanity
import Canon.Lemmas.KacMoody.Brundan.Subst
import Canon.Lemmas.KLR.BraidCorrection
import Canon.Lemmas.KacMoody.BraidModel

/-!
# Tests for the 2-category `A₁`

The generating 1-morphisms and generating 2-morphisms of `A₁` are written `KacMoody.A1.E`,
`KacMoody.A1.F`, `KacMoody.A1.dot`, `KacMoody.A1.cross`, `KacMoody.A1.unit`,
`KacMoody.A1.counit`, and `KacMoody.A1.toA` is the strict 2-functor from `A₁` to the
2-Kac–Moody algebra `KacMoody.A`.

* Objects and 1-morphisms: every object is a weight exactly once; the 1-morphisms from `λ` to
  `λ'` are the words of weight `λ' - λ`, with `E_s` of weight `α_s` and `F_s` of weight `-α_s`;
  they are composed by concatenation, and the identity is the empty word; exchanging `E` and `F`
  in a word reverses its direction; for `sl₂` the 1-morphism `E` joins two different weights.
* The duality: the unit `η` and the counit `ε` satisfy both triangle identities, so `F_s` is
  right adjoint to `E_s`.
* The quiver Hecke relations: dots slide through crossings of strands of different colours, the
  two nil Hecke relations for equal colours, the square of `τ_ss`, and `τ_st ; τ_ts = Q_st`.
* The braid relations on three strands: the two ways of crossing `E_i E_j E_l` agree when
  `i ≠ l`; on `E_i E_j E_i` they differ by the correction
  `(Q_ij(x₁, x₂) - Q_ij(x₃, x₂)) / (x₁ - x₃)`, which is the identity for `Q_ij(u, v) = u + v`;
  then the identity of `E_i E_j E_i` is a difference of 2-morphisms through `E_j E_i E_i` and
  through `E_i E_i E_j`.
* The functor to `A`: it is the identity on weights and words, linear on 2-morphisms, and
  sends the generators to the generators.  Through it, for `sl₂` over `ℚ`, the identity of
  `E 1_{-1}` is not zero and the dot is not a scalar in `A₁`.
* `A₁` is not `A`: for `sl₂` the counit `ε : E F 1_1 → 1_1` has no right inverse in `A₁`, whereas
  it has one in `A`, where `ρ_{s,1}` is inverted.
-/

namespace KacMoody

universe u v w

open CategoryTheory PresentedBicategory Bicategory

variable {I : Type u} {X : Type v} [AddCommGroup X]

namespace A1

variable (k : Type w) [CommRing k] (α : I → X) (Q : I → I → MvPolynomial (Fin 2) k)

/-- The 1-morphism `E_i 1_λ` of `A₁`, from `λ` to `μ = λ + α_i`: the one-letter word `E_i`. -/
def E (i : I) (lam mu : X) (hw : lam + α i = mu) : obj k α Q lam ⟶ obj k α Q mu :=
  homMk [(1, i)] (by subst hw; simp [obj, wordAct, weight])

/-- The 1-morphism `F_i 1_λ` of `A₁`, from `λ` to `μ = λ - α_i`: the one-letter word `F_i`. -/
def F (i : I) (lam mu : X) (hw : lam - α i = mu) : obj k α Q lam ⟶ obj k α Q mu :=
  homMk [(-1, i)] (by subst hw; simp [obj, wordAct, weight, sub_eq_add_neg])

/-- The 2-morphism `x_{i,λ}` of `A₁`, the dot on `E_i 1_λ`. -/
noncomputable def dot (i : I) (lam : X) :
    E k α Q i lam (lam + α i) rfl ⟶ E k α Q i lam (lam + α i) rfl :=
  Presented.dot i lam

/-- The 2-morphism `τ_{ij,λ}` of `A₁`, from `E_i E_j 1_λ` to `E_j E_i 1_λ`; the target is brought
to the weight `λ + α_j + α_i` by the identity 1-morphism of an equality of weights. -/
noncomputable def cross (i j : I) (lam : X) :
    E k α Q j lam (lam + α j) rfl ≫ E k α Q i (lam + α j) (lam + α j + α i) rfl ⟶
      (E k α Q i lam (lam + α i) rfl ≫ E k α Q j (lam + α i) (lam + α i + α j) rfl) ≫
        eqToHom (congrArg (obj k α Q) (add_right_comm lam (α i) (α j))) :=
  Presented.cross i j lam

/-- The 2-morphism `η_{i,λ}` of `A₁`, from `1_λ` to `F_i E_i 1_λ`. -/
noncomputable def unit (i : I) (lam : X) :
    𝟙 (obj k α Q lam) ⟶ E k α Q i lam (lam + α i) rfl ≫
      F k α Q i (lam + α i) lam (add_sub_cancel_right lam (α i)) :=
  Presented.unit i lam

/-- The 2-morphism `ε_{i,λ}` of `A₁`, from `E_i F_i 1_λ` to `1_λ`. -/
noncomputable def counit (i : I) (lam : X) :
    F k α Q i lam (lam - α i) rfl ≫ E k α Q i (lam - α i) lam (sub_add_cancel lam (α i)) ⟶
      𝟙 (obj k α Q lam) :=
  Presented.cellOf _ _ (gen k α lam [] (Gen.counit i) [])

/-- The strict 2-functor from `A₁` to the 2-Kac–Moody algebra `A`, which is deduced from `A₁` by
inverting 2-morphisms: the identity on weights and on words, sending every generating
2-morphism of `A₁` to the generator of `A` of the same name. -/
noncomputable def toA (h : I → X →+ ℤ) : StrictPseudofunctor (A1 k α Q) (A k α h Q) :=
  substFunctor
    (Gen.substEx (PEmpty.elim : PEmpty → PreCell k (Letter I) (Gen I X (InvGen h))))
    (substEx_mem_cells _ fun e => e.elim)
    (fun a x y _ hρ _ =>
      mem_ideal_of_mem (Or.inl (subst_substEx_mem_coreRel _ Q hρ))
        (coreRel_subset_cells Q a x y (subst_substEx_mem_coreRel _ Q hρ)))

end A1

namespace Sanity

section General

variable (k : Type w) [CommRing k] (α : I → X) (Q : I → I → MvPolynomial (Fin 2) k)

/-- Every object of `A₁` is a weight, exactly once. -/
theorem A1_obj_bijective : Function.Bijective (A1.obj k α Q) :=
  ⟨fun _ _ e => congrArg PresentedBicategory.as e, fun a => ⟨a.as, rfl⟩⟩

/-- `Hom(λ, λ') = h⁻¹(λ' - λ)`: the 1-morphisms of `A₁` from the weight `λ` to the weight `μ`
are the words in the letters `E_i = (1, i)` and `F_i = (-1, i)` of weight `μ - λ`, the weight
of a word being the sum of the `α_i` over its letters `E_i` minus the sum of the `α_i` over its
letters `F_i`. -/
theorem A1_exists_hom_val_eq_iff (lam mu : X) (w : List (Letter I)) :
    (∃ f : A1.obj k α Q lam ⟶ A1.obj k α Q mu, f.1 = w) ↔
      mu - lam = (w.map fun l => ((l.1 : ℤˣ) : ℤ) • α l.2).sum := by
  have key : wordAct (act α) w lam = mu ↔
      mu - lam = (w.map fun l => ((l.1 : ℤˣ) : ℤ) • α l.2).sum := by
    rw [wordAct_act_eq_add_sum, sub_eq_iff_eq_add', eq_comm]
  exact ⟨fun ⟨f, hf⟩ => key.1 (hf ▸ f.2), fun hw => ⟨homMk w (key.2 hw), rfl⟩⟩

/-- The word with `E` and `F` exchanged acts backwards on the weights. -/
theorem wordAct_act_map_neg (w : List (Letter I)) (lam mu : X)
    (hw : wordAct (act α) w lam = mu) :
    wordAct (act α) (w.map fun l => (-l.1, l.2)) mu = lam := by
  rw [wordAct_act_eq_add_sum] at hw ⊢
  have hneg : (w.map fun l => (-l.1, l.2)).map (fun l => ((l.1 : ℤˣ) : ℤ) • α l.2) =
      (w.map fun l => ((l.1 : ℤˣ) : ℤ) • α l.2).map Neg.neg := by
    simp [List.map_map, Function.comp_def]
  rw [hneg, ← List.sum_neg, ← hw]
  abel

/-- Exchanging `E` and `F` in a word reverses its direction: where there is a 1-morphism of
`A₁` from `a` to `b`, there is one from `b` to `a`. -/
theorem A1_nonempty_hom_symm (a b : A1 k α Q) (hab : Nonempty (a ⟶ b)) : Nonempty (b ⟶ a) :=
  hab.elim fun f => ⟨homMk _ (wordAct_act_map_neg α f.1 _ _ f.2)⟩

/-- A 1-morphism of `A₁` is determined by its word. -/
theorem A1_hom_ext {a b : A1 k α Q} (f g : a ⟶ b) (hfg : f.1 = g.1) : f = g :=
  Subtype.ext hfg

/-- The word of `E_i 1_λ` is the single letter `(1, i)` and that of `F_i 1_λ` is the single
letter `(-1, i)`, whatever names their targets have. -/
theorem A1_E_val_and_F_val (i : I) (lam mu nu : X) (hE : lam + α i = mu) (hF : lam - α i = nu) :
    (A1.E k α Q i lam mu hE).1 = [(1, i)] ∧ (A1.F k α Q i lam nu hF).1 = [(-1, i)] :=
  ⟨rfl, rfl⟩

/-- Composition of 1-morphisms is the tensor product of words: the word of a composite is the
word of the second 1-morphism followed by the word of the first, and the identity 1-morphism is
the empty word. -/
theorem A1_comp_val {a b c : A1 k α Q} (f : a ⟶ b) (g : b ⟶ c) :
    (f ≫ g).1 = g.1 ++ f.1 ∧ (𝟙 a : a ⟶ a).1 = [] :=
  ⟨rfl, rfl⟩

/-- `F_i E_i 1_λ`, the composite of `E_i 1_λ` followed by `F_i 1_{λ + α_i}`, is the word
`F_i E_i`, and `E_i F_i 1_λ` is the word `E_i F_i`. -/
theorem A1_E_comp_F_val (i : I) (lam : X) :
    (A1.E k α Q i lam (lam + α i) rfl ≫
        A1.F k α Q i (lam + α i) lam (add_sub_cancel_right lam (α i))).1 = [(-1, i), (1, i)] ∧
      (A1.F k α Q i lam (lam - α i) rfl ≫
        A1.E k α Q i (lam - α i) lam (sub_add_cancel lam (α i))).1 = [(1, i), (-1, i)] :=
  ⟨rfl, rfl⟩

/-- Horizontal composition in `A₁` is `k`-linear in each 2-morphism. -/
theorem A1_whisker_smul_add {a b d : A1 k α Q} (f : a ⟶ b) {g g' : b ⟶ d} (r : k)
    (η θ : g ⟶ g') (e : d ⟶ a) :
    f ◁ (r • η + θ) = r • f ◁ η + f ◁ θ ∧ (r • η + θ) ▷ e = r • η ▷ e + θ ▷ e :=
  ⟨(A1 k α Q).str.2.2.2.2.1 f r η θ, (A1 k α Q).str.2.2.2.2.2 r η θ e⟩

/-- The first relation of the duality: `(E_i η_i) ; (ε_i E_i) = 1` on `E_i 1_λ`. -/
theorem A1_left_triangle (i : I) (lam : X) :
    leftZigzag (A1.unit k α Q i lam) (A1.counit k α Q i (lam + α i)) =
      (λ_ (A1.E k α Q i lam (lam + α i) rfl)).hom ≫ (ρ_ _).inv :=
  left_triangle (Q := Q) (fun _ _ _ => subset_rfl) i lam

/-- The second relation of the duality: `(η_i F_i) ; (F_i ε_i) = 1` on `F_i 1_{λ + α_i}`. -/
theorem A1_right_triangle (i : I) (lam : X) :
    rightZigzag (A1.unit k α Q i lam) (A1.counit k α Q i (lam + α i)) =
      (ρ_ (A1.F k α Q i (lam + α i) lam (add_sub_cancel_right lam (α i)))).hom ≫ (λ_ _).inv :=
  right_triangle (Q := Q) (fun _ _ _ => subset_rfl) i lam

/-- In `A₁`, `F_i 1_{λ + α_i}` is right adjoint to `E_i 1_λ`, with unit `η` and counit `ε`. -/
noncomputable def A1_adjunction (i : I) (lam : X) :
    Bicategory.Adjunction (A1.E k α Q i lam (lam + α i) rfl)
      (A1.F k α Q i (lam + α i) lam (add_sub_cancel_right lam (α i))) where
  unit := A1.unit k α Q i lam
  counit := A1.counit k α Q i (lam + α i)
  left_triangle := A1_left_triangle k α Q i lam
  right_triangle := A1_right_triangle k α Q i lam

/-- A dot on the strand `E_i` slides through a crossing with a strand `E_j` of another
colour. -/
theorem A1_dot_comp_cross (i j : I) (hij : i ≠ j) (lam : X) :
    (A1.E k α Q j lam (lam + α j) rfl ◁ A1.dot k α Q i (lam + α j)) ≫ A1.cross k α Q i j lam =
      A1.cross k α Q i j lam ≫
        ((A1.dot k α Q i lam ▷ A1.E k α Q j (lam + α i) (lam + α i + α j) rfl) ▷ eqToHom _) :=
  dot_comp_cross (Q := Q) (fun _ _ _ => subset_rfl) i j hij lam

/-- A dot on the strand `E_j` slides through a crossing with a strand `E_i` of another
colour. -/
theorem A1_dot_comp_cross' (i j : I) (hij : i ≠ j) (lam : X) :
    (A1.dot k α Q j lam ▷ A1.E k α Q i (lam + α j) (lam + α j + α i) rfl) ≫
        A1.cross k α Q i j lam =
      A1.cross k α Q i j lam ≫
        ((A1.E k α Q i lam (lam + α i) rfl ◁ A1.dot k α Q j (lam + α i)) ▷ eqToHom _) :=
  dot_comp_cross' (Q := Q) (fun _ _ _ => subset_rfl) i j hij lam

/-- The nil Hecke relation for two strands of the same colour: a dot on the left strand before
the crossing minus a dot on the right strand after the crossing is the identity. -/
theorem A1_dot_comp_cross_self (i : I) (lam : X) :
    ((A1.E k α Q i lam (lam + α i) rfl ◁ A1.dot k α Q i (lam + α i)) ≫ A1.cross k α Q i i lam -
      A1.cross k α Q i i lam ≫
        ((A1.dot k α Q i lam ▷ A1.E k α Q i (lam + α i) (lam + α i + α i) rfl) ▷ eqToHom _)) ≫
          (ρ_ _).hom = 𝟙 _ :=
  dot_comp_cross_self (Q := Q) (fun _ _ _ => subset_rfl) i lam

/-- The second nil Hecke relation: a dot on the right strand before the crossing minus a dot
on the left strand after the crossing is minus the identity. -/
theorem A1_dot_comp_cross_self' (i : I) (lam : X) :
    ((A1.dot k α Q i lam ▷ A1.E k α Q i (lam + α i) (lam + α i + α i) rfl) ≫
        A1.cross k α Q i i lam -
      A1.cross k α Q i i lam ≫
        ((A1.E k α Q i lam (lam + α i) rfl ◁ A1.dot k α Q i (lam + α i)) ▷ eqToHom _)) ≫
          (ρ_ _).hom = -𝟙 _ :=
  dot_comp_cross_self' (Q := Q) (fun _ _ _ => subset_rfl) i lam

/-- The square of the crossing of two strands of the same colour `i` is zero when
`Q i i = 0`. -/
theorem A1_cross_comp_cross_self (i : I) (hQ : Q i i = 0) (lam : X) :
    A1.cross k α Q i i lam ≫ (ρ_ _).hom ≫ A1.cross k α Q i i lam = 0 :=
  cross_comp_cross_self (fun _ _ _ => subset_rfl) i hQ lam

/-- The quadratic relation `τ_ij ; τ_ji = Q_ji(x₂, x₁)`: the crossing `τ_ij` followed by the
crossing `τ_ji` is the polynomial `Q j i` in the dot on the strand `E_j` (first variable) and
the dot on the strand `E_i` (second variable), as an endomorphism of `E_i E_j 1_λ`. -/
theorem A1_cross_comp_cross (i j : I) (lam : X) :
    A1.cross k α Q i j lam ≫ (A1.cross k α Q j i lam ▷ eqToHom _) ≫
        eqToHom (show ((A1.E k α Q j lam (lam + α j) rfl ≫
            A1.E k α Q i (lam + α j) (lam + α j + α i) rfl) ≫ eqToHom _) ≫ eqToHom _ =
          A1.E k α Q j lam (lam + α j) rfl ≫ A1.E k α Q i (lam + α j) (lam + α j + α i) rfl from
            Subtype.ext (by simp)) =
      ∑ m ∈ (Q j i).support, (Q j i).coeff m •
        (End.of (A1.dot k α Q j lam ▷ A1.E k α Q i (lam + α j) (lam + α j + α i) rfl) ^ m 0 *
          End.of (A1.E k α Q j lam (lam + α j) rfl ◁ A1.dot k α Q i (lam + α j)) ^ m 1) :=
  cross_comp_cross (fun _ _ _ => subset_rfl) i j lam

end General

section Braid

variable (k : Type w) [CommRing k] (α : I → X) (Q : I → I → MvPolynomial (Fin 2) k)

/-- The braid relation of `B` when `i ≠ l`: the two ways of crossing the three strands of
`E_i E_j E_l 1_λ` agree, `τ_ij E_l ; E_j τ_il ; τ_jl E_i = E_i τ_jl ; τ_il E_j ; E_l τ_ij` as
2-morphisms to `E_l E_j E_i 1_λ`. -/
theorem A1_cross_braid (i j l : I) (hil : i ≠ l) (lam mu : X)
    (hw : lam + α l + α j + α i = mu) :
    onFstSnd (A1.cross k α Q i j (lam + α l)) hw ≫ onSndThd (A1.cross k α Q i l lam) _ ≫
        onFstSnd (A1.cross k α Q j l (lam + α i)) _ =
      onSndThd (A1.cross k α Q j l lam) hw ≫ onFstSnd (A1.cross k α Q i l (lam + α j)) _ ≫
        onSndThd (A1.cross k α Q i j lam) _ :=
  cross_braid (fun _ _ _ => subset_rfl) i j l hil lam mu hw

/-- The cubic braid relation of `B` with its correction, on `E_i E_j E_i 1_λ`: the two ways of
crossing the three strands differ by `(Q_ij(x₁, x₂) - Q_ij(x₃, x₂)) / (x₁ - x₃)`, to which the
monomial `c u^p v^q` of `Q i j` contributes `c` times the sum over `a < p` of
`x₁^a ; x₃^(p - 1 - a) ; x₂^q`; here `x₁`, `x₂`, `x₃` are the dots on the first, second and
third strand. -/
theorem A1_cross_braid_sub (i j : I) (lam mu : X) (hw : lam + α i + α j + α i = mu) :
    onFstSnd (A1.cross k α Q i j (lam + α i)) hw ≫ onSndThd (A1.cross k α Q i i lam) _ ≫
        onFstSnd (A1.cross k α Q j i (lam + α i)) _ -
      onSndThd (A1.cross k α Q j i lam) hw ≫ onFstSnd (A1.cross k α Q i i (lam + α j)) _ ≫
        onSndThd (A1.cross k α Q i j lam) _ =
      ∑ m ∈ (Q i j).support, (Q i j).coeff m • ∑ a ∈ Finset.range (m 0),
        (End.of (onFst (A1.dot k α Q i (lam + α i + α j)) hw) ^ a) ≫
          (End.of (onThd (A1.dot k α Q i lam) hw) ^ (m 0 - 1 - a)) ≫
            (End.of (onSnd (A1.dot k α Q j (lam + α i)) hw) ^ m 1) :=
  cross_braid_sub (fun _ _ _ => subset_rfl) i j lam mu hw

/-- The cubic braid relation with its correction, in terms of diagrams: on a 1-morphism `f` of
`A₁` with the word `E_i E_j E_i`, the class of the difference of the two ways of crossing the
three strands, `τ_ij E_i ; E_j τ_ii ; τ_ji E_i - E_i τ_ji ; τ_ii E_j ; E_i τ_ij`, is the class of
the polynomial `(Q_ij(x₁, x₂) - Q_ij(x₃, x₂)) / (x₁ - x₃)` in the dots `x₁`, `x₂`, `x₃` on the
three strands. -/
theorem A1_cell_braid_sub (i j : I) {a b : A1 k α Q} (f : a ⟶ b)
    (hf : f.1 = [(1, i), (1, j), (1, i)])
    (h : gen k α a.as [] (Gen.cross i j) [(1, i)] * gen k α a.as [(1, j)] (Gen.cross i i) [] *
        gen k α a.as [] (Gen.cross j i) [(1, i)] -
      gen k α a.as [(1, i)] (Gen.cross j i) [] * gen k α a.as [] (Gen.cross i i) [(1, j)] *
        gen k α a.as [(1, i)] (Gen.cross i j) [] ∈ cells k _ _ _ _ a.as f.1 f.1)
    (h' : KLRAlgebra.divDiff (Q i j) 1 (gen k α a.as [] (Gen.dot i) [(1, j), (1, i)])
      (gen k α a.as [(1, i)] (Gen.dot j) [(1, i)])
      (gen k α a.as [(1, i), (1, j)] (Gen.dot i) []) ∈ cells k _ _ _ _ a.as f.1 f.1) :
    cell f f _ h = cell f f _ h' := by
  refine cell_eq_cell_iff.2 ?_
  have hρ := coreRel_mem_ideal (regEx := (PEmpty.elim : PEmpty → X)) (domEx := PEmpty.elim)
    (codEx := PEmpty.elim) (R := fun lam x y => coreRel k α Q lam x y) (fun _ _ _ => subset_rfl)
    (lam := a.as) (x := [(1, i), (1, j), (1, i)]) (y := [(1, i), (1, j), (1, i)])
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, rfl, rfl, rfl⟩)))))))
  rw [hf]
  exact hρ

/-- The value of the correction for `Q_ij(u, v) = u + v`, the matrix entry of two colours
joined by an edge in the quiver Hecke algebras of Khovanov and Lauda: on a 1-morphism `f` of
`A₁` with the word `E_i E_j E_i`, the two ways of crossing the three strands differ by the
identity 2-morphism, `τ_ij E_i ; E_j τ_ii ; τ_ji E_i - E_i τ_ji ; τ_ii E_j ; E_i τ_ij = 1`. -/
theorem A1_cell_braid_sub_eq_id (i j : I) (hQ : Q i j = MvPolynomial.X 0 + MvPolynomial.X 1)
    {a b : A1 k α Q} (f : a ⟶ b) (hf : f.1 = [(1, i), (1, j), (1, i)])
    (h : gen k α a.as [] (Gen.cross i j) [(1, i)] * gen k α a.as [(1, j)] (Gen.cross i i) [] *
        gen k α a.as [] (Gen.cross j i) [(1, i)] -
      gen k α a.as [(1, i)] (Gen.cross j i) [] * gen k α a.as [] (Gen.cross i i) [(1, j)] *
        gen k α a.as [(1, i)] (Gen.cross i j) [] ∈ cells k _ _ _ _ a.as f.1 f.1) :
    cell f f _ h = 𝟙 f := by
  have h3 : KLRAlgebra.divDiff (Q i j) 1 (gen k α a.as [] (Gen.dot i) [(1, j), (1, i)])
      (gen k α a.as [(1, i)] (Gen.dot j) [(1, i)])
      (gen k α a.as [(1, i), (1, j)] (Gen.dot i) []) =
        (1 : PreCell k (Letter I) (Gen I X PEmpty)) := by
    rw [hQ, KLRAlgebra.divDiff_add, KLRAlgebra.divDiff_X_zero, KLRAlgebra.divDiff_X_one, add_zero]
  exact (A1_cell_braid_sub k α Q i j f hf h (by rw [h3]; exact one_mem_cells _ _)).trans
    (cell_congr h3)

/-- The cubic braid relation with its correction, without naming a diagram: for
`Q_ij(u, v) = u + v` the identity 2-morphism of `E_i E_j E_i 1_λ` is the difference of a
2-morphism through `E_j E_i E_i 1_λ` and a 2-morphism through `E_i E_i E_j 1_λ`, namely of the
two ways of crossing the three strands. So `E_i E_j E_i 1_λ` is a retract of the direct sum of
`E_j E_i E_i 1_λ` and `E_i E_i E_j 1_λ`, as the Serre relation of two colours joined by an edge
demands. -/
theorem A1_exists_comp_sub_comp_eq_id (i j : I)
    (hQ : Q i j = MvPolynomial.X 0 + MvPolynomial.X 1) (lam mu : X)
    (h : wordAct (fun l lam => lam + A1.weight α l) [(1, i), (1, j), (1, i)] lam = mu)
    (h' : wordAct (fun l lam => lam + A1.weight α l) [(1, j), (1, i), (1, i)] lam = mu)
    (h'' : wordAct (fun l lam => lam + A1.weight α l) [(1, i), (1, i), (1, j)] lam = mu) :
    ∃ (p : A1.ofWord k α Q [(1, i), (1, j), (1, i)] lam mu h ⟶
          A1.ofWord k α Q [(1, j), (1, i), (1, i)] lam mu h')
      (q : A1.ofWord k α Q [(1, j), (1, i), (1, i)] lam mu h' ⟶
          A1.ofWord k α Q [(1, i), (1, j), (1, i)] lam mu h)
      (p' : A1.ofWord k α Q [(1, i), (1, j), (1, i)] lam mu h ⟶
          A1.ofWord k α Q [(1, i), (1, i), (1, j)] lam mu h'')
      (q' : A1.ofWord k α Q [(1, i), (1, i), (1, j)] lam mu h'' ⟶
          A1.ofWord k α Q [(1, i), (1, j), (1, i)] lam mu h),
      p ≫ q - p' ≫ q' = 𝟙 _ := by
  have e := A1_cell_braid_sub_eq_id k α Q i j hQ
    (A1.ofWord k α Q [(1, i), (1, j), (1, i)] lam mu h) rfl
    (sub_mem
      (mul_mem_cells (mul_mem_cells (gen_cross_mem_cells lam [] i j [(1, i)])
        (gen_cross_mem_cells lam [(1, j)] i i [])) (gen_cross_mem_cells lam [] j i [(1, i)]))
      (mul_mem_cells (mul_mem_cells (gen_cross_mem_cells lam [(1, i)] j i [])
        (gen_cross_mem_cells lam [] i i [(1, j)])) (gen_cross_mem_cells lam [(1, i)] i j [])))
  refine ⟨cell _ _ _ (gen_cross_mem_cells lam [] i j [(1, i)]),
    cell _ _ _ (mul_mem_cells (gen_cross_mem_cells lam [(1, j)] i i [])
      (gen_cross_mem_cells lam [] j i [(1, i)])),
    cell _ _ _ (gen_cross_mem_cells lam [(1, i)] j i []),
    cell _ _ _ (mul_mem_cells (gen_cross_mem_cells lam [] i i [(1, j)])
      (gen_cross_mem_cells lam [(1, i)] i j [])), ?_⟩
  exact (cell_comp_cell_sub_cell_comp_cell _ _ _ _).trans
    ((cell_congr (by rw [mul_assoc, mul_assoc]; rfl)).trans e)

/-- The same retraction in short: for `Q_ij(u, v) = u + v` and any three parallel 1-morphisms
`f`, `g`, `g'` of `A₁` with the words `E_i E_j E_i`, `E_j E_i E_i` and `E_i E_i E_j`, the
identity 2-morphism of `f` is the difference of a 2-morphism through `g` and a 2-morphism
through `g'`. -/
theorem A1_exists_comp_sub_comp_eq_id_of_word (i j : I)
    (hQ : Q i j = MvPolynomial.X 0 + MvPolynomial.X 1) {a b : A1 k α Q} (f g g' : a ⟶ b)
    (hf : f.1 = [(1, i), (1, j), (1, i)]) (hg : g.1 = [(1, j), (1, i), (1, i)])
    (hg' : g'.1 = [(1, i), (1, i), (1, j)]) :
    ∃ (p : f ⟶ g) (q : g ⟶ f) (p' : f ⟶ g') (q' : g' ⟶ f), p ≫ q - p' ≫ q' = 𝟙 f := by
  obtain ⟨lam⟩ := a
  obtain ⟨mu⟩ := b
  obtain ⟨wf, hwf⟩ := f
  obtain ⟨wg, hwg⟩ := g
  obtain ⟨wg', hwg'⟩ := g'
  subst hf hg hg'
  exact A1_exists_comp_sub_comp_eq_id k α Q i j hQ lam mu hwf hwg hwg'

end Braid

section Functor

variable (k : Type w) [CommRing k] (α : I → X) (Q : I → I → MvPolynomial (Fin 2) k)
  (h : I → X →+ ℤ)

/-- The functor from `A₁` to `A` is the identity on weights and on the words of 1-morphisms; in
particular it sends `E_i 1_λ` to `E_i 1_λ` and `F_i 1_λ` to `F_i 1_λ`. -/
theorem A1_toA_obj_and_map (lam mu nu : X) (i : I) (hE : lam + α i = mu) (hF : lam - α i = nu)
    {a b : A1 k α Q} (f : a ⟶ b) :
    (A1.toA k α Q h).obj (A1.obj k α Q lam) = A.obj k α h Q lam ∧
      ((A1.toA k α Q h).map f).1 = f.1 ∧
      (A1.toA k α Q h).map (A1.E k α Q i lam mu hE) = A.E k α h Q i lam mu hE ∧
      (A1.toA k α Q h).map (A1.F k α Q i lam nu hF) = A.F k α h Q i lam nu hF :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The functor from `A₁` to `A` is `k`-linear on 2-morphisms. -/
theorem A1_toA_map₂_smul_add {a b : A1 k α Q} {f g : a ⟶ b} (r : k) (η ζ : f ⟶ g) :
    (A1.toA k α Q h).map₂ (r • η + ζ) =
      r • (A1.toA k α Q h).map₂ η + (A1.toA k α Q h).map₂ ζ :=
  substFunctor_map₂_smul_add _ _ _ r η ζ

/-- The functor from `A₁` to `A` sends the dot `x_{i,λ}` to the dot of `A`. -/
theorem A1_toA_map₂_dot (i : I) (lam : X) :
    (A1.toA k α Q h).map₂ (A1.dot k α Q i lam) = A.dot k α h Q i lam := by
  rw [A1.dot, Presented.dot_eq_cell, A.dot_eq_cell]
  exact (substFunctor_map₂_cell _ _ _ _ _ _).trans
    (cell_congr (subst_substEx_gen_dot _ lam [] i []))

/-- The functor from `A₁` to `A` sends the unit `η_{i,λ}` to the unit of `A`. -/
theorem A1_toA_map₂_unit (i : I) (lam : X) :
    (A1.toA k α Q h).map₂ (A1.unit k α Q i lam) = A.unit k α h Q i lam := by
  rw [A1.unit, Presented.unit_eq_cell, A.unit_eq_cell]
  exact (substFunctor_map₂_cell _ _ _ _ _ _).trans
    (cell_congr (subst_substEx_gen_unit _ lam [] i []))

/-- The functor from `A₁` to `A` sends the counit `ε_{i,λ}` to the counit of `A`. -/
theorem A1_toA_map₂_counit (i : I) (lam : X) :
    (A1.toA k α Q h).map₂ (A1.counit k α Q i lam) = A.counit k α h Q i lam := by
  have h1 : A1.counit k α Q i lam =
      cell (A1.F k α Q i lam (lam - α i) rfl ≫
          A1.E k α Q i (lam - α i) lam (sub_add_cancel lam (α i)))
        (𝟙 _) (gen k α lam [] (Gen.counit i) []) (id (gen_counit_mem_cells lam [] i [])) :=
    Presented.cellOf_eq_cell _
  rw [h1, A.counit_eq_cell]
  exact (substFunctor_map₂_cell _ _ _ _ _ _).trans
    (cell_congr (subst_substEx_gen_counit _ lam [] i []))

/-- The functor from `A₁` to `A` sends zero to zero. -/
theorem A1_toA_map₂_zero {a b : A1 k α Q} (f g : a ⟶ b) :
    (A1.toA k α Q h).map₂ (0 : f ⟶ g) = 0 :=
  (congrArg (A1.toA k α Q h).map₂ (cell_zero f g).symm).trans
    ((substFunctor_map₂_cell _ _ _ f g _).trans ((cell_congr (map_zero _)).trans (cell_zero _ _)))

/-- The functor from `A₁` to `A` sends a multiple of the identity of `E_i 1_λ` to the same
multiple of the identity of `E_i 1_λ`. -/
theorem A1_toA_map₂_smul_id_E (r : k) (i : I) (lam : X) :
    (A1.toA k α Q h).map₂ (r • 𝟙 (A1.E k α Q i lam (lam + α i) rfl)) =
      r • 𝟙 (A.E k α h Q i lam (lam + α i) rfl) :=
  (congrArg (A1.toA k α Q h).map₂ (cell_smul r (one_mem_cells _ _))).trans
    ((substFunctor_map₂_cell _ _ _ _ _ _).trans
      ((cell_congr (by rw [map_smul, map_one])).trans (cell_smul r (one_mem_cells _ _)).symm))

end Functor

section RankOne

/-- In `A₁` for `sl₂` two different weights are joined by a 1-morphism: `E` goes from `0` to
`2`. -/
theorem A1_exists_ne_and_nonempty_hom :
    ∃ a b : A1 ℚ (fun _ : Unit => (2 : ℤ)) (fun _ _ => 0), a ≠ b ∧ Nonempty (a ⟶ b) :=
  ⟨A1.obj ℚ (fun _ : Unit => (2 : ℤ)) (fun _ _ => 0) 0,
    A1.obj ℚ (fun _ : Unit => (2 : ℤ)) (fun _ _ => 0) (0 + 2),
    fun e => absurd (congrArg PresentedBicategory.as e) (by decide),
    ⟨A1.E ℚ (fun _ : Unit => (2 : ℤ)) (fun _ _ => 0) () 0 (0 + 2) rfl⟩⟩

/-- In `A₁` for `sl₂` over the rational numbers (one index, weights `ℤ`, `α = 2`, `Q = 0`), the
identity of `E 1_{-1}` is not zero: its image in `A` is not. -/
theorem A1_id_ne_zero :
    𝟙 (A1.E ℚ (fun _ : Unit => (2 : ℤ)) (fun _ _ => 0) () (-1) (-1 + (2 : ℤ)) rfl) ≠ 0 := by
  intro h0
  have h1 := A1_toA_map₂_smul_id_E ℚ (fun _ : Unit => (2 : ℤ)) (fun _ _ => 0)
    (fun _ => AddMonoidHom.id ℤ) 1 () (-1)
  rw [one_smul, one_smul, h0, A1_toA_map₂_zero] at h1
  exact A_id_ne_zero h1.symm

/-- In `A₁` for `sl₂` over the rational numbers, the dot on `E 1_{-1}` is not a scalar multiple
of the identity: its image in `A` is not. -/
theorem A1_dot_ne_smul_id (r : ℚ) :
    A1.dot ℚ (fun _ : Unit => (2 : ℤ)) (fun _ _ => 0) () (-1) ≠ r • 𝟙 _ := by
  intro h0
  have h1 := A1_toA_map₂_smul_id_E ℚ (fun _ : Unit => (2 : ℤ)) (fun _ _ => 0)
    (fun _ => AddMonoidHom.id ℤ) r () (-1)
  rw [← h0, A1_toA_map₂_dot] at h1
  exact A_dot_ne_smul_id r h1

/-- For `sl₂`, only the empty word is supported on the single weight `1`: every letter leaves
it. -/
theorem eq_nil_of_supported_one {b : ℤ} {x : List (Letter Unit)}
    (hx : Supported (act fun _ : Unit => (2 : ℤ)) {(1 : ℤ)} b x) : x = [] := by
  induction x with
  | nil => rfl
  | cons l w ih =>
    exfalso
    obtain ⟨h1, h2⟩ := hx
    have hw := ih h2
    subst hw
    have hb : b = 1 := h2
    subst hb
    obtain ⟨e, i⟩ := l
    rcases Int.units_eq_one_or e with rfl | rfl <;>
    simp [wordAct, act] at h1

/-- For `sl₂` over the rational numbers, at the weight `1 = -1 + 2`, where `⟨h, 1⟩ = 1 > 0`: in
`A₁` the counit `ε : E F 1_1 → 1_1` has no right inverse.  The linear form that is `1` on the
identity of `1_1` and `0` on every 2-morphism through a non-empty word respects the relations of
`A₁`. -/
theorem A1_not_exists_comp_counit_eq_id :
    ¬ ∃ φ : 𝟙 (A1.obj ℚ (fun _ : Unit => (2 : ℤ)) (fun _ _ => 0) (-1 + 2)) ⟶
        A1.F ℚ (fun _ : Unit => (2 : ℤ)) (fun _ _ => 0) () (-1 + 2) (-1)
            (add_sub_cancel_right (-1) 2) ≫
          A1.E ℚ (fun _ : Unit => (2 : ℤ)) (fun _ _ => 0) () (-1) (-1 + 2) rfl,
      φ ≫ A1.counit ℚ (fun _ : Unit => (2 : ℤ)) (fun _ _ => 0) () (-1 + 2) = 𝟙 _ := by
  rintro ⟨φ, hφ⟩
  have hR : ∀ (b : ℤ) (x y : List (Letter Unit))
      (ρ : PreCell ℚ (Letter Unit) (Gen Unit ℤ PEmpty)),
      ρ ∈ coreRel ℚ (fun _ : Unit => (2 : ℤ)) (fun _ _ => 0) b x y →
      ρ ∈ cells ℚ (act fun _ : Unit => (2 : ℤ)) (Gen.reg (PEmpty.elim : PEmpty → ℤ))
        (Gen.dom PEmpty.elim) (Gen.cod PEmpty.elim) b x y →
      Supported (act fun _ : Unit => (2 : ℤ)) {(1 : ℤ)} b x →
      Supported (act fun _ : Unit => (2 : ℤ)) {(1 : ℤ)} b y →
      charHom (act fun _ : Unit => (2 : ℤ)) (Gen.dom PEmpty.elim) (Gen.cod PEmpty.elim)
        {(1 : ℤ)} (fun _ => (0 : ℚ)) b ρ = 0 := by
    intro b x y ρ hρ _ hx _
    have hnil := eq_nil_of_supported_one hx
    subst hnil
    rcases hρ with ⟨i, j, h, -⟩ | ⟨i, j, -, h, -⟩ | ⟨i, j, -, h, -⟩ | ⟨i, h, -⟩ | ⟨i, h, -⟩ |
      ⟨i, j, l, -, h, -⟩ | ⟨i, j, h, -⟩ | ⟨i, h, -⟩ | ⟨i, h, -⟩ <;>
    exact absurd h (by simp)
  have h1 := congrArg (character hR _ _) hφ
  have hcomp := character_comp hR φ
    (A1.counit ℚ (fun _ : Unit => (2 : ℤ)) (fun _ _ => 0) () (-1 + 2))
  have hid := character_id hR
    (f := 𝟙 (A1.obj ℚ (fun _ : Unit => (2 : ℤ)) (fun _ _ => 0) (-1 + 2)))
    (show ((-1 : ℤ) + 2) ∈ ({1} : Set ℤ) from rfl)
  have h2 : character hR _ _
      (A1.counit ℚ (fun _ : Unit => (2 : ℤ)) (fun _ _ => 0) () (-1 + 2)) = 0 := by
    refine character_eq_zero hR (fun hs => ?_) _
    exact List.cons_ne_nil ((1 : ℤˣ), ()) [((-1 : ℤˣ), ())] (eq_nil_of_supported_one hs.1)
  exact one_ne_zero (hid.symm.trans (h1.symm.trans (hcomp.trans (mul_eq_zero_of_right _ h2))))

/-- `A₁` is not `A`: for `sl₂` over the rational numbers, at the same weight `1 = -1 + 2`, the
counit `ε : E F 1_1 → 1_1` of `A` has a right inverse, as the inversion of `ρ_{s,1}` demands,
whereas that of `A₁` has none (`A1_not_exists_comp_counit_eq_id`). -/
theorem A_exists_comp_counit_eq_id_sl2 :
    ∃ φ : 𝟙 (A.obj ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
          (-1 + 2)) ⟶
        A.F ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0) () (-1 + 2)
            (-1) (add_sub_cancel_right (-1) 2) ≫
          A.E ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0) () (-1)
            (-1 + 2) rfl,
      φ ≫ A.counit ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0) ()
        (-1 + 2) = 𝟙 _ :=
  A_exists_comp_counit_eq_id ℚ (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
    (fun _ _ => 0) () (-1) (by decide)

end RankOne

end Sanity

end KacMoody
