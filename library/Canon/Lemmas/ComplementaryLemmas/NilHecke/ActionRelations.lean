import Canon.Lemmas.ComplementaryLemmas.NilHecke.RankCondition
import Canon.RepresentationTheory.Categorification.TwoKacMoody.Representation.Simple

/-!
# The relations between the operators of the action of `sl₂` on `L̃(-n)`

On the induction functors between the algebras `H_{i,n}` the operators `x` and `τ` are
multiplications from the right by elements of the nil affine Hecke algebra, so they satisfy its
relations. Data with `x = 0` and `τ = 0` do not.
-/

noncomputable section

open CategoryTheory TensorProduct QuiverHecke

namespace ComplementaryLemmas.TildeAction

universe u v

open ModuleCat

section Ind

variable {A B C D : Type u} [Ring A] [Ring B] [Ring C] [Ring D]
  (f : A →+* B) (g : B →+* C) (h : C →+* D)

theorem ind2RightMul_indMk (c : C) (hc : ∀ a, g (f a) * c = c * g (f a)) (M : ModuleCat.{u} A)
    (b : C) (m : M) : ((ind2RightMul f g c hc).app M).hom (indMk g _ b (indMk f M 1 m)) =
      indMk g _ (b * c) (indMk f M 1 m) := by
  have h1 := indMk_smul g ((ind f).obj M) 1 b (indMk f M 1 m)
  rw [mul_one] at h1
  refine (congrArg (ind2RightMulApp f g c hc M).hom h1.symm).trans ?_
  refine (map_smul (ind2RightMulApp f g c hc M).hom b _).trans ?_
  rw [ind2RightMulApp_spec f g c hc M m]
  exact indMk_smul g _ c b _

theorem ind_map_indRightMul_indMk (c : B) (hc : ∀ a, f a * c = c * f a) (M : ModuleCat.{u} A)
    (b : C) (m : M) :
    ((ind g).map ((indRightMul f c hc).app M)).hom (indMk g _ b (indMk f M 1 m)) =
      indMk g _ (b * g c) (indMk f M 1 m) := by
  have h0 := indRightMul_indMk f c hc M 1 m
  have h1 := indMk_smul f M 1 c m
  rw [one_mul] at h0
  rw [mul_one] at h1
  exact (ind_map_indMk g ((indRightMul f c hc).app M) b (indMk f M 1 m)).trans
    ((congrArg (indMk g _ b) (h0.trans h1.symm)).trans
      (indMk_balance g ((ind f).obj M) b c (indMk f M 1 m)).symm)

theorem ind_map_ind2RightMul_indMk (c : C) (hc : ∀ a, g (f a) * c = c * g (f a))
    (M : ModuleCat.{u} A) (b : D) (m : M) :
    ((ind h).map ((ind2RightMul f g c hc).app M)).hom
        (indMk h _ b (indMk g _ 1 (indMk f M 1 m))) =
      indMk h _ (b * h c) (indMk g _ 1 (indMk f M 1 m)) := by
  have h0 := ind2RightMul_indMk f g c hc M 1 m
  have h1 := indMk_smul g ((ind f).obj M) 1 c (indMk f M 1 m)
  rw [one_mul] at h0
  rw [mul_one] at h1
  exact (ind_map_indMk h ((ind2RightMul f g c hc).app M) b _).trans
    ((congrArg (indMk h _ b) (h0.trans h1.symm)).trans
      (indMk_balance h ((ind g).obj ((ind f).obj M)) b c _).symm)

theorem ind3_hom_ext {M : ModuleCat.{u} A} {N : ModuleCat.{u} D}
    {φ ψ : (ind h).obj ((ind g).obj ((ind f).obj M)) ⟶ N}
    (H : ∀ m, φ.hom (indMk h _ 1 (indMk g _ 1 (indMk f M 1 m))) =
      ψ.hom (indMk h _ 1 (indMk g _ 1 (indMk f M 1 m)))) : φ = ψ :=
  (indHomEquiv h _ N).injective (ind2_hom_ext f g H)

theorem indMk_zero_left (M : ModuleCat.{u} A) (m : M) : indMk f M 0 m = 0 := by
  rw [indMk, TensorProduct.zero_tmul, Submodule.Quotient.mk_zero]

theorem indMk_sub_left (M : ModuleCat.{u} A) (b b' : B) (m : M) :
    indMk f M (b - b') m = indMk f M b m - indMk f M b' m := by
  rw [indMk, TensorProduct.sub_tmul, Submodule.Quotient.mk_sub]
  rfl

theorem indMk_neg_left (M : ModuleCat.{u} A) (b : B) (m : M) :
    indMk f M (-b) m = -indMk f M b m := by
  rw [indMk, TensorProduct.neg_tmul, Submodule.Quotient.mk_neg]
  rfl

/-- Multiplication by an element of square zero has square zero. -/
theorem ind2RightMul_comp_self (c : C) (hc : ∀ a, g (f a) * c = c * g (f a)) (h0 : c * c = 0) :
    ind2RightMul f g c hc ≫ ind2RightMul f g c hc = 0 := by
  ext M : 2
  refine ind2_hom_ext f g fun m => ?_
  refine (congrArg ((ind2RightMul f g c hc).app M).hom (ind2RightMul_indMk f g c hc M 1 m)).trans
    ((ind2RightMul_indMk f g c hc M _ m).trans ?_)
  rw [one_mul, h0]
  exact indMk_zero_left g _ _

/-- Two inductions in a row do not kill the module of rank one. -/
theorem id_ind2_ne_zero [Nontrivial C] : 𝟙 ((ind g).obj ((ind f).obj (ModuleCat.of A A))) ≠ 0 := by
  intro h0
  let u : ModuleCat.of A A ⟶
      (ModuleCat.restrictScalars f).obj ((ModuleCat.restrictScalars g).obj (ModuleCat.of C C)) :=
    ModuleCat.ofHom (Y := (ModuleCat.restrictScalars f).obj
      ((ModuleCat.restrictScalars g).obj (ModuleCat.of C C)))
    { toFun a := (g (f a) : C)
      map_add' a b := by rw [map_add, map_add]; rfl
      map_smul' a b := by rw [smul_eq_mul, map_mul, map_mul]; rfl }
  have key (v : (ind g).obj ((ind f).obj (ModuleCat.of A A)) ⟶ ModuleCat.of C C) : v = 0 := by
    rw [← Category.id_comp v, h0, Limits.zero_comp]
  have hu : u = 0 := (indHomEquiv f _ _).symm.injective
    ((indHomEquiv g _ _).symm.injective ((key _).trans (key _).symm))
  have h1 : (g (f 1) : C) = 0 := congrArg (fun v => v.hom (1 : A)) hu
  rw [map_one, map_one] at h1
  exact one_ne_zero h1

section Dot

variable (c : C) (hc : ∀ a, g (f a) * c = c * g (f a)) (x : B) (hx : ∀ a, f a * x = x * f a)
  (y : C) (hy : ∀ b, g b * y = y * g b) (M : ModuleCat.{u} A) (m : M)

theorem last_then_two : ((ind2RightMul f g c hc).app M).hom
    (((indRightMul g y hy).app ((ind f).obj M)).hom (indMk g _ 1 (indMk f M 1 m))) =
      indMk g _ (y * c) (indMk f M 1 m) := by
  refine (congrArg ((ind2RightMul f g c hc).app M).hom
    (indRightMul_indMk g y hy ((ind f).obj M) 1 (indMk f M 1 m))).trans ?_
  rw [one_mul]
  exact ind2RightMul_indMk f g c hc M y m

theorem two_then_last : ((indRightMul g y hy).app ((ind f).obj M)).hom
    (((ind2RightMul f g c hc).app M).hom (indMk g _ 1 (indMk f M 1 m))) =
      indMk g _ (c * y) (indMk f M 1 m) := by
  refine (congrArg ((indRightMul g y hy).app ((ind f).obj M)).hom
    (ind2RightMul_indMk f g c hc M 1 m)).trans ?_
  rw [one_mul]
  exact indRightMul_indMk g y hy ((ind f).obj M) c (indMk f M 1 m)

theorem first_then_two : ((ind2RightMul f g c hc).app M).hom
    (((ind g).map ((indRightMul f x hx).app M)).hom (indMk g _ 1 (indMk f M 1 m))) =
      indMk g _ (g x * c) (indMk f M 1 m) := by
  refine (congrArg ((ind2RightMul f g c hc).app M).hom
    (ind_map_indRightMul_indMk f g x hx M 1 m)).trans ?_
  rw [one_mul]
  exact ind2RightMul_indMk f g c hc M (g x) m

theorem two_then_first : ((ind g).map ((indRightMul f x hx).app M)).hom
    (((ind2RightMul f g c hc).app M).hom (indMk g _ 1 (indMk f M 1 m))) =
      indMk g _ (c * g x) (indMk f M 1 m) := by
  refine (congrArg ((ind g).map ((indRightMul f x hx).app M)).hom
    (ind2RightMul_indMk f g c hc M 1 m)).trans ?_
  rw [one_mul]
  exact ind_map_indRightMul_indMk f g x hx M c m

omit M m

theorem dot_last (h1 : y * c - c * g x = 1) :
    Functor.whiskerLeft (ind f) (indRightMul g y hy) ≫ ind2RightMul f g c hc -
      ind2RightMul f g c hc ≫ Functor.whiskerRight (indRightMul f x hx) (ind g) = 𝟙 _ := by
  ext M : 2
  refine ind2_hom_ext f g fun m => ?_
  refine (congrArg₂ (fun u v : IndObj g ((ind f).obj M) => u - v)
    (last_then_two f g c hc y hy M m) (two_then_first f g c hc x hx M m)).trans ?_
  refine (indMk_sub_left g _ _ _ _).symm.trans ?_
  rw [h1]
  rfl

theorem dot_first (h1 : g x * c - c * y = -1) :
    Functor.whiskerRight (indRightMul f x hx) (ind g) ≫ ind2RightMul f g c hc -
      ind2RightMul f g c hc ≫ Functor.whiskerLeft (ind f) (indRightMul g y hy) = -𝟙 _ := by
  ext M : 2
  refine ind2_hom_ext f g fun m => ?_
  refine (congrArg₂ (fun u v : IndObj g ((ind f).obj M) => u - v)
    (first_then_two f g c hc x hx M m) (two_then_last f g c hc y hy M m)).trans ?_
  refine (indMk_sub_left g _ _ _ _).symm.trans ?_
  rw [h1]
  exact indMk_neg_left g _ _ _

end Dot

end Ind

section NilHecke

variable (k : Type u) [CommRing k] (n : ℕ)

open NilAffineHecke

theorem T_mul_self (j : ℕ) (hj : j < n - 1) : T k n j * T k n j = 0 := by
  have h := hull_rel k n (Rel.quad ⟨j, hj⟩ fun _ => ())
  rw [T, dif_pos hj]
  simpa [Hull.gen, evalMul] using h

theorem T_braid (j : ℕ) (hj : j + 1 < n - 1) :
    T k n j * T k n (j + 1) * T k n j = T k n (j + 1) * T k n j * T k n (j + 1) := by
  have h := hull_rel k n (Rel.braid ⟨j, by omega⟩ ⟨j + 1, hj⟩ (fun _ => ()) rfl)
  rw [T, T, dif_pos hj, dif_pos (show j < n - 1 by omega)]
  simp only [map_sub, map_mul, if_true, Matrix.zero_apply, braidRHS, MvPolynomial.support_zero,
    Finset.sum_empty, map_zero] at h
  exact (sub_eq_zero.1 h).symm

theorem dot_mul_T (j : ℕ) (hj : j < n - 1) :
    dot k n ⟨j + 1, by omega⟩ * T k n j - T k n j * dot k n ⟨j, by omega⟩ = 1 := by
  have h := cross_dot_lft k n ⟨j, hj⟩
  rw [T, dif_pos hj]
  exact sub_eq_iff_eq_add'.2 (by rw [← sub_eq_iff_eq_add]; exact h.symm)

theorem dot_mul_T' (j : ℕ) (hj : j < n - 1) :
    dot k n ⟨j, by omega⟩ * T k n j - T k n j * dot k n ⟨j + 1, by omega⟩ = -1 := by
  have h := cross_dot_rgt k n ⟨j, hj⟩
  rw [T, dif_pos hj]
  refine sub_eq_iff_eq_add'.2 ?_
  rw [← sub_eq_add_neg, eq_sub_iff_add_eq]
  exact h.symm

end NilHecke

section Action

open TwoKacMoody

variable (k : Type u) [CommRing k] [IsDomain k] (n : ℕ)

omit [IsDomain k] in
theorem coe_xElt (i : ℕ) (hi : i < n) :
    (Tilde.xElt k n i : NilAffineHecke k n) = NilAffineHecke.dot k n ⟨i, hi⟩ := by
  rw [Tilde.xElt, dif_pos hi]
  change NilAffineHecke.poly k n (MvPolynomial.X ⟨i, hi⟩) = _
  rw [NilAffineHecke.poly_eq_ev, NilAffineHecke.ev_X]

variable {k n} in
/-- The element `b ⊗ 1 ⊗ 1 ⊗ m` of `E³ M`. -/
def tripleMk (i : ℕ) (M : ModuleCat.{u} (NilAffineHecke.parabolic k n i))
    (b : Tilde.Par k n (i + 1 + 1 + 1)) (m : M) :
    ((tildeAction k n).ind i ⋙ (tildeAction k n).ind (i + 1) ⋙
      (tildeAction k n).ind (i + 1 + 1)).obj M :=
  indMk (Tilde.incl k n (i + 1 + 1)) _ b
    (indMk (Tilde.incl k n (i + 1)) _ 1 (indMk (Tilde.incl k n i) M 1 m))

theorem tauFirst_tripleMk (i : ℕ) (M : ModuleCat.{u} (NilAffineHecke.parabolic k n i))
    (b : Tilde.Par k n (i + 1 + 1 + 1)) (m : M) :
    (((tildeAction k n).tauFirst i).app M).hom (tripleMk i M b m) =
      tripleMk i M (b * Tilde.incl k n (i + 1 + 1) (Tilde.tauElt k n i)) m :=
  ind_map_ind2RightMul_indMk (Tilde.incl k n i) (Tilde.incl k n (i + 1))
    (Tilde.incl k n (i + 1 + 1)) (Tilde.tauElt k n i) (Tilde.tauElt_comm k n i) M b m

theorem tauLast_tripleMk (i : ℕ) (M : ModuleCat.{u} (NilAffineHecke.parabolic k n i))
    (b : Tilde.Par k n (i + 1 + 1 + 1)) (m : M) :
    (((tildeAction k n).tauLast i).app M).hom (tripleMk i M b m) =
      tripleMk i M (b * Tilde.tauElt k n (i + 1)) m :=
  ind2RightMul_indMk (Tilde.incl k n (i + 1)) (Tilde.incl k n (i + 1 + 1))
    (Tilde.tauElt k n (i + 1)) (Tilde.tauElt_comm k n (i + 1)) ((ind (Tilde.incl k n i)).obj M) b
    (indMk (Tilde.incl k n i) M 1 m)

theorem braid {i : ℕ} (hi : i + 2 < n) :
    (tildeAction k n).tauFirst i ≫ (tildeAction k n).tauLast i ≫ (tildeAction k n).tauFirst i =
      (tildeAction k n).tauLast i ≫ (tildeAction k n).tauFirst i ≫ (tildeAction k n).tauLast i := by
  ext M : 2
  refine ind3_hom_ext (Tilde.incl k n i) (Tilde.incl k n (i + 1)) (Tilde.incl k n (i + 1 + 1))
    fun m => ?_
  change (((tildeAction k n).tauFirst i).app M).hom ((((tildeAction k n).tauLast i).app M).hom
      ((((tildeAction k n).tauFirst i).app M).hom (tripleMk i M 1 m))) =
    (((tildeAction k n).tauLast i).app M).hom ((((tildeAction k n).tauFirst i).app M).hom
      ((((tildeAction k n).tauLast i).app M).hom (tripleMk i M 1 m)))
  rw [tauFirst_tripleMk, tauLast_tripleMk, tauFirst_tripleMk, tauLast_tripleMk, tauFirst_tripleMk,
    tauLast_tripleMk, one_mul, one_mul]
  exact congrArg (fun b => tripleMk i M b m) (Subtype.ext (T_braid k n i (by omega)))

/-- The operators of the source satisfy the relations of the nil affine Hecke algebra. -/
theorem isNilHecke_tildeAction : (tildeAction k n).IsNilHecke where
  tau_comp_tau {i} hi := ind2RightMul_comp_self _ _ _ _ (Subtype.ext (T_mul_self k n i (by omega)))
  braid := braid k n
  dot_last {i} hi := dot_last _ _ _ (Tilde.tauElt_comm k n i) _ (Tilde.xElt_comm k n i) _
    (Tilde.xElt_comm k n (i + 1)) (Subtype.ext (by
      have := dot_mul_T k n i (by omega)
      rw [← coe_xElt k n (i + 1) (by omega), ← coe_xElt k n i (by omega)] at this
      exact this))
  dot_first {i} hi := dot_first _ _ _ (Tilde.tauElt_comm k n i) _ (Tilde.xElt_comm k n i) _
    (Tilde.xElt_comm k n (i + 1)) (Subtype.ext (by
      have := dot_mul_T' k n i (by omega)
      rw [← coe_xElt k n (i + 1) (by omega), ← coe_xElt k n i (by omega)] at this
      exact this))

/-- The relations are a condition: the data with both operators zero do not satisfy them. -/
theorem exists_not_isNilHecke (hn : 1 < n) : ∃ A : TildeAction.{u} k n, ¬ A.IsNilHecke := by
  have : Nontrivial (Tilde.Par k n (0 + 1 + 1)) :=
    nontrivial_of_invariantBasisNumber (NilAffineHecke.parabolic k n (0 + 1 + 1))
  refine ⟨{ tildeAction k n with x := fun _ => 0, tau := fun _ => 0 }, fun h => ?_⟩
  have h0 := h.dot_last (i := 0) hn
  rw [Limits.comp_zero, Limits.zero_comp, sub_zero] at h0
  exact id_ind2_ne_zero (Tilde.incl k n 0) (Tilde.incl k n (0 + 1))
    (congrArg (fun τ => τ.app (ModuleCat.of _ (Tilde.Par k n 0))) h0).symm

end Action

end ComplementaryLemmas.TildeAction
