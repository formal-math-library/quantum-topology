/-
Tests for the 2-Kac–Moody algebra of a root datum.
-/
import Canon.KacMoody.RootDatumAlgebra
import Canon.KacMoody.RightDualCrossing.Sanity
import Canon.LinearAlgebra.RootSystem.RootDatumOfType.Sanity
import Canon.Lemmas.KacMoody.RankOneCounit

/-!
# Tests for the 2-Kac–Moody algebra of a root datum

The generating 1-morphisms and 2-morphisms of `Matrix.RootDatumOfType.twoKacMoodyAlgebra` are
written `KacMoody.Presented.E`, `KacMoody.Presented.F`, `KacMoody.Presented.dot`,
`KacMoody.Presented.cross`, `KacMoody.Presented.unit` and `KacMoody.Presented.counit`; the
object of the weight `lam` is `twoKacMoodyAlgebra.obj D k Q lam`, which is
`PresentedBicategory.mk lam`, and `twoKacMoodyAlgebra.word f` is the word of a 1-morphism.

* The root datum: the 2-category is `KacMoody.A` for the simple roots and the pairings with the
  simple coroots, and these take the values `⟨αₛ^∨, α_t⟩ = a_st` that the statements about
  `KacMoody.A` assume.
* Objects and 1-morphisms: every object is a weight exactly once; the 1-morphisms from `λ` to
  `λ'` are the words of weight `λ' - λ`, with `Eₛ` of weight `αₛ` and `Fₛ` of weight `-αₛ`; if
  `a_ss ≠ 0` no weight has `Eₛ` as an endomorphism; composition concatenates the words.
* The 2-morphisms of `B₁`: `Fₛ` is right adjoint to `Eₛ`; the nil Hecke relation between a dot
  and a crossing of two strands of the same colour; the square of `τ_ss` is zero when
  `Q_ss = 0`; `τ_st` followed by `τ_ts` is `Q_st` in the dots of the two strands.
* The inverted 2-morphisms: the 2-Kac–Moody algebra receives a strict 2-functor from
  `KacMoody.A1`, the identity on weights and words, that sends `σ_st` to an isomorphism for
  `s ≠ t`, and `σ_ss 1_μ` to an isomorphism when `⟨αₛ^∨, μ⟩ = 0`; in the language of the
  bicategory, `σ_st` is invertible in the same cases; when `⟨αₛ^∨, μ⟩ = 1` the pair `(σ_ss, εₛ)`
  has an inverse; when `⟨αₛ^∨, μ⟩ > 0` the counit `εₛ` at `μ` has a right inverse, in particular
  at `μ = αₛ` when `a_ss = 2`, and when `⟨αₛ^∨, λ⟩ < 0` the unit `ηₛ` at `λ` has a left inverse.
* The root datum of `SL₂` on the lattices `ℤ`, `ℤ`: the counit at the weight `1`, where
  `⟨α^∨, 1⟩ = 1`, has a right inverse, and in `KacMoody.A1` it has none; the counit at the weight
  `-1`, where `⟨α^∨, -1⟩ = -1`, has no right inverse; and for the datum with simple coroot `0`
  the counit at the weight `1` has none.
* The two-dimensional representation of `SL₂` gives linear forms on the 2-morphisms that are
  multiplicative for vertical composition and take prescribed values on the generators; so the
  identity of `E 1_{-1}` is not zero and the dot is not a scalar.
-/

namespace KacMoody.RootDatumAlgebraSanity

universe u v w

open CategoryTheory PresentedBicategory Bicategory

open Matrix.RootDatumOfType.twoKacMoodyAlgebra (obj word)

section General

variable {I : Type u} {X : Type v} {Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
  {C : Matrix I I ℤ} (D : C.RootDatumOfType X Y) (k : Type w) [CommRing k]
  (Q : I → I → MvPolynomial (Fin 2) k)

/-! ### The root datum -/

/-- The 2-Kac–Moody algebra of a root datum is Rouquier's 2-category `KacMoody.A` for the simple
roots `αₛ` and the additive maps `λ ↦ ⟨αₛ^∨, λ⟩`. -/
theorem twoKacMoodyAlgebra_eq :
    D.twoKacMoodyAlgebra k Q =
      KacMoody.A k D.root (fun s => (D.pairing (D.coroot s)).toAddMonoidHom) Q :=
  rfl

/-- The simple roots and the pairings with the simple coroots of a root datum of type `C`
satisfy `⟨αₛ^∨, α_t⟩ = a_st`, the hypothesis under which the statements about `KacMoody.A` for a
Cartan datum are made. -/
theorem corootPairing_root (s t : I) : D.corootPairing s (D.root t) = C s t :=
  D.pairing_coroot_root s t

/-! ### Objects and 1-morphisms -/

/-- The objects of the 2-Kac–Moody algebra are the weights: every object is the object of
exactly one weight. -/
theorem obj_bijective : Function.Bijective (obj D k Q) :=
  ⟨fun _ _ e => congrArg PresentedBicategory.as e, fun a => ⟨a.as, rfl⟩⟩

/-- `Hom(λ, λ') = h⁻¹(λ' - λ)`: the 1-morphisms of the 2-Kac–Moody algebra from the weight `λ`
to the weight `μ` are the words in the letters `Eₛ = (1, s)` and `Fₛ = (-1, s)` of weight
`μ - λ`, the weight of a word being the sum of the simple roots `αₛ` over its letters `Eₛ` minus
the sum of the `αₛ` over its letters `Fₛ`. -/
theorem exists_hom_word_eq_iff (lam mu : X) (w : List (Letter I)) :
    (∃ f : obj D k Q lam ⟶ obj D k Q mu, word f = w) ↔
      mu - lam = (w.map fun l => ((l.1 : ℤˣ) : ℤ) • D.root l.2).sum :=
  KacMoody.Sanity.A_exists_hom_val_eq_iff k D.root D.corootPairing Q lam mu w

/-- If the diagonal entry `a_ss` of the matrix is not zero, as for a Cartan matrix, then `Eₛ`
is not a 1-morphism from a weight to itself: the simple root `αₛ` is not zero. -/
theorem not_exists_hom_word_eq_E (s : I) (hs : C s s ≠ 0) (lam : X) :
    ¬ ∃ f : obj D k Q lam ⟶ obj D k Q lam, word f = [(1, s)] := by
  rw [exists_hom_word_eq_iff]
  intro h0
  have h1 : D.root s = 0 := by simpa using h0.symm
  exact hs (by rw [← D.pairing_coroot_root, h1, map_zero])

/-- The generating 1-morphism `Eₛ 1_λ`, from `λ` to `λ + αₛ`, is the word with the single letter
`(1, s)`, and `Fₛ 1_{λ + αₛ}`, from `λ + αₛ` to `λ`, the word with the single letter `(-1, s)`. -/
theorem word_E_and_word_F (s : I) (lam : X) :
    word (Presented.E s lam : obj D k Q lam ⟶ obj D k Q (lam + D.root s)) = [(1, s)] ∧
      word (Presented.F s lam : obj D k Q (lam + D.root s) ⟶ obj D k Q lam) = [(-1, s)] :=
  ⟨rfl, rfl⟩

/-- The generating 1-morphism `Eₛ 1_λ` of the 2-Kac–Moody algebra, from the weight `λ` to the
weight `λ + αₛ`. -/
abbrev E (s : I) (lam : X) : obj D k Q lam ⟶ obj D k Q (lam + D.root s) :=
  Presented.E s lam

/-- The generating 1-morphism `Fₛ 1_{λ + αₛ}` of the 2-Kac–Moody algebra, from the weight
`λ + αₛ` to the weight `λ`. -/
abbrev F (s : I) (lam : X) : obj D k Q (lam + D.root s) ⟶ obj D k Q lam :=
  Presented.F s lam

/-- The 1-morphisms are composed by the tensor product of `B₁`: the word of a composite is the
word of the second 1-morphism followed by the word of the first, and the word of an identity is
empty. -/
theorem word_comp_and_word_id {a b c : D.twoKacMoodyAlgebra k Q} (f : a ⟶ b) (g : b ⟶ c) :
    word (f ≫ g) = word g ++ word f ∧ word (𝟙 a) = [] :=
  ⟨rfl, rfl⟩

/-! ### The 2-morphisms of `B₁` -/

/-- `Fₛ` is right dual to `Eₛ`: in the 2-Kac–Moody algebra `Fₛ 1_{λ + αₛ}` is right adjoint to
`Eₛ 1_λ`, with the unit `ηₛ` and the counit `εₛ`. -/
noncomputable def adjunction (s : I) (lam : X) :
    Bicategory.Adjunction (E D k Q s lam) (F D k Q s lam) where
  unit := Presented.unit s lam
  counit := Presented.counit s lam
  left_triangle :=
    KacMoody.Sanity.left_triangle (Q := Q) (fun _ _ _ => Set.subset_union_left) s lam
  right_triangle :=
    KacMoody.Sanity.right_triangle (Q := Q) (fun _ _ _ => Set.subset_union_left) s lam

/-- Relation (a) of `B` for `s = t`, the nil Hecke relation: on `Eₛ Eₛ 1_λ`, a dot on the left
strand before the crossing `τ_ss` minus a dot on the right strand after it is the identity
(read through the right unitor, which removes the identity 1-morphism at the end of the target
of the crossing). -/
theorem dot_comp_cross_self (s : I) (lam : X) :
    ((Presented.E s lam ◁ Presented.dot s (lam + D.root s)) ≫ Presented.cross s s lam -
      (Presented.cross s s lam : (_ : (mk lam : D.twoKacMoodyAlgebra k Q) ⟶ _) ⟶ _) ≫
        ((Presented.dot s lam ▷ Presented.E s (lam + D.root s)) ▷ eqToHom _)) ≫ (ρ_ _).hom =
      𝟙 (E D k Q s lam ≫ E D k Q s (lam + D.root s)) :=
  KacMoody.Sanity.dot_comp_cross_self (Q := Q) (fun _ _ _ => Set.subset_union_left) s lam

/-- Relation (c) of `B` for `s = t` under the source's condition `Q s s = 0`: the square of the
crossing `τ_ss` is zero. -/
theorem cross_comp_cross_self (s : I) (hQ : Q s s = 0) (lam : X) :
    Presented.cross s s lam ≫ (ρ_ (E D k Q s lam ≫ E D k Q s (lam + D.root s))).hom ≫
      Presented.cross s s lam = 0 :=
  KacMoody.Sanity.cross_comp_cross_self (Q := Q) (fun _ _ _ => Set.subset_union_left) s hQ lam

/-- Relation (c) of `B`, `τ_st ∘ τ_ts = Q_st(E_t xₛ, x_t Eₛ)`: the crossing `τ_ts` followed by
the crossing `τ_st` is the polynomial `Q s t` in the dot on the strand `Eₛ` (first variable) and
the dot on the strand `E_t` (second variable), as an endomorphism of `E_t Eₛ 1_λ`. -/
theorem cross_comp_cross (s t : I) (lam : X) :
    (Presented.cross t s lam : (_ : (mk lam : D.twoKacMoodyAlgebra k Q) ⟶ _) ⟶ _) ≫
        (Presented.cross s t lam ▷ eqToHom _) ≫
        eqToHom (show ((Presented.E s lam ≫ Presented.E t (lam + D.root s)) ≫ eqToHom _) ≫
            eqToHom _ = Presented.E s lam ≫ Presented.E t (lam + D.root s) from
          Subtype.ext (by simp)) =
      ∑ m ∈ (Q s t).support, (Q s t).coeff m •
        (End.of (X := E D k Q s lam ≫ E D k Q t (lam + D.root s))
            (Presented.dot s lam ▷ Presented.E t (lam + D.root s)) ^ m 0 *
          End.of (Presented.E s lam ◁ Presented.dot t (lam + D.root s)) ^ m 1) :=
  KacMoody.Sanity.cross_comp_cross (Q := Q) (fun _ _ _ => Set.subset_union_left) t s lam

/-! ### The inverted 2-morphisms -/

/-- The strict 2-functor from Rouquier's 2-category `KacMoody.A1` for the simple roots of the
root datum to its 2-Kac–Moody algebra, which is built from `A₁` by adjoining inverses. -/
noncomputable abbrev ofA1 : StrictPseudofunctor (A1 k D.root Q) (D.twoKacMoodyAlgebra k Q) :=
  A1.toA k D.root Q D.corootPairing

/-- The 2-functor from `A₁` to the 2-Kac–Moody algebra is the identity on the weights. -/
theorem ofA1_obj (lam : X) : (ofA1 D k Q).obj (mk lam) = mk lam :=
  rfl

/-- The 2-functor from `A₁` to the 2-Kac–Moody algebra is the identity on the words. -/
theorem ofA1_map_val {a b : A1 k D.root Q} (f : a ⟶ b) : ((ofA1 D k Q).map f).1 = f.1 :=
  rfl

/-- The 2-Kac–Moody algebra inverts `σ_st` for `s ≠ t`: the image of the 2-morphism
`KacMoody.A1.sigma` of `A₁` is an isomorphism. -/
theorem isIso_ofA1_map₂_sigma (s t : I) (hst : s ≠ t) (mu nu : X)
    (hw : mu + D.root s - D.root t = nu) :
    IsIso ((ofA1 D k Q).map₂ (A1.sigma k D.root Q s t mu nu hw)) :=
  A1.isIso_toA_map₂_sigma k D.root D.corootPairing Q s t hst mu nu hw

/-- The 2-Kac–Moody algebra inverts `ρ_{s,μ}`, which is `σ_ss 1_μ` alone when `⟨αₛ^∨, μ⟩ = 0`:
the image of the 2-morphism `KacMoody.A1.sigma` of `A₁` is an isomorphism. -/
theorem isIso_ofA1_map₂_sigma_self (s : I) (mu : X) (hd : D.pairing (D.coroot s) mu = 0) :
    IsIso ((ofA1 D k Q).map₂
      (A1.sigma k D.root Q s s mu mu (add_sub_cancel_right mu (D.root s)))) :=
  A1.isIso_toA_map₂_sigma_self k D.root D.corootPairing Q s mu hd

/-- In the language of the bicategory: the composite `σ_st` of the unit `η_t`, the crossing
`τ_ts` and the counit `ε_t`, from `Eₛ F_t 1_{λ + α_t}` to `F_t Eₛ 1_{λ + α_t}`, is invertible for
`s ≠ t`. -/
theorem isIso_sideways (s t : I) (hst : s ≠ t) (lam : X) :
    IsIso (C := obj D k Q (lam + D.root t) ⟶ obj D k Q (lam + D.root s))
      (KacMoody.Sanity.sideways s t lam) :=
  KacMoody.Sanity.isIso_sideways_of_invRel (fun _ _ _ => Set.subset_union_right) s t hst lam

/-- In the language of the bicategory: at a weight `μ = λ + αₛ` with `⟨αₛ^∨, μ⟩ = 0` the
composite `σ_ss`, which is `ρ_{s,μ}` there, is invertible. -/
theorem isIso_sideways_self (s : I) (lam : X)
    (hd : D.pairing (D.coroot s) (lam + D.root s) = 0) :
    IsIso (C := obj D k Q (lam + D.root s) ⟶ obj D k Q (lam + D.root s))
      (KacMoody.Sanity.sideways s s lam) :=
  KacMoody.Sanity.isIso_sideways_self_of_invRel (fun _ _ _ => Set.subset_union_right) s lam hd

/-- When `⟨αₛ^∨, μ⟩ > 0` for `μ = λ + αₛ`, the counit `εₛ` from `Eₛ Fₛ 1_μ` to `1_μ` has a right
inverse: the first of the `⟨αₛ^∨, μ⟩` copies of `1_μ` that the inverse of `ρ_{s,μ}` splits off
`Eₛ Fₛ 1_μ`. -/
theorem exists_comp_counit_eq_id (s : I) (lam : X)
    (hd : 0 < D.pairing (D.coroot s) (lam + D.root s)) :
    ∃ φ : 𝟙 (obj D k Q (lam + D.root s)) ⟶ Presented.F s lam ≫ Presented.E s lam,
      φ ≫ Presented.counit s lam = 𝟙 _ :=
  KacMoody.Sanity.exists_comp_counit_eq_id (fun _ _ _ => Set.subset_union_right) s lam hd

/-- For a diagonal entry `a_ss = 2`, as in a Cartan matrix, the counit `εₛ` at the weight `αₛ`
has a right inverse: there `⟨αₛ^∨, αₛ⟩ = 2 > 0`. -/
theorem exists_comp_counit_eq_id_of_diag (s : I) (hs : C s s = 2) :
    ∃ φ : 𝟙 (obj D k Q (0 + D.root s)) ⟶ Presented.F s 0 ≫ Presented.E s 0,
      φ ≫ Presented.counit s 0 = 𝟙 _ :=
  exists_comp_counit_eq_id D k Q s 0 (by rw [zero_add, D.pairing_coroot_root, hs]; norm_num)

/-- When `⟨αₛ^∨, λ⟩ < 0`, the unit `ηₛ` from `1_λ` to `Fₛ Eₛ 1_λ` has a left inverse: the first
of the `-⟨αₛ^∨, λ⟩` copies of `1_λ` that the inverse of `ρ_{s,λ}` splits off `Fₛ Eₛ 1_λ`. -/
theorem exists_unit_comp_eq_id (s : I) (lam : X) (hd : D.pairing (D.coroot s) lam < 0) :
    ∃ χ : Presented.E s lam ≫ Presented.F s lam ⟶ 𝟙 (obj D k Q lam),
      Presented.unit s lam ≫ χ = 𝟙 _ :=
  KacMoody.Sanity.exists_unit_comp_eq_id (fun _ _ _ => Set.subset_union_right) s lam hd

/-- When `⟨αₛ^∨, μ⟩ = 1` for `μ = λ + αₛ`, the map `ρ_{s,μ} = (σ_ss, εₛ)` from `Eₛ Fₛ 1_μ` to
the sum of `Fₛ Eₛ 1_μ` and `1_μ` has an inverse `(ψ, φ)`. -/
theorem exists_sideways_decomposition (s : I) (lam : X)
    (hd : D.pairing (D.coroot s) (lam + D.root s) = 1) :
    ∃ (ψ : ((Presented.E s (lam + D.root s) ≫
          eqToHom (congrArg PresentedBicategory.mk (add_right_comm lam (D.root s) (D.root s)))) ≫
          Presented.F s (lam + D.root s) :
          (mk (lam + D.root s) : D.twoKacMoodyAlgebra k Q) ⟶ mk (lam + D.root s)) ⟶
        Presented.F s lam ≫ Presented.E s lam)
      (φ : 𝟙 _ ⟶ Presented.F s lam ≫ Presented.E s lam),
      KacMoody.Sanity.sideways s s lam ≫ ψ + Presented.counit s lam ≫ φ = 𝟙 _ ∧
        ψ ≫ KacMoody.Sanity.sideways s s lam = 𝟙 _ ∧ ψ ≫ Presented.counit s lam = 0 ∧
        φ ≫ KacMoody.Sanity.sideways s s lam = 0 ∧
        φ ≫ Presented.counit s lam = 𝟙 (𝟙 (obj D k Q (lam + D.root s))) :=
  KacMoody.Sanity.exists_sideways_decomposition_of_invRel s lam hd

end General

section RankOne

open Matrix.RootDatumOfType (ofInt)

/-- The root datum `ofInt 2 1` with one index is the root datum of `SL₂`: the lattices `ℤ` and
`ℤ` paired by the product, the simple root `2` and the simple coroot `1`. -/
theorem ofInt_two_one_eq_sl2 :
    (ofInt 2 1).pairing = Matrix.RootDatumOfType.Sanity.sl2.pairing ∧
      (ofInt 2 1).root () = Matrix.RootDatumOfType.Sanity.sl2.root 0 ∧
      (ofInt 2 1).coroot () = Matrix.RootDatumOfType.Sanity.sl2.coroot 0 :=
  ⟨rfl, rfl, rfl⟩

/-- For the root datum of `SL₂` over the rational numbers, the counit `ε : E F 1_1 → 1_1` at the
weight `1 = -1 + α`, where `⟨α^∨, 1⟩ = 1 > 0`, has a right inverse. -/
theorem exists_comp_counit_eq_id_sl2 :
    ∃ φ : 𝟙 (obj (ofInt 2 1) ℚ (fun _ _ => 0) (-1 + (ofInt 2 1).root ())) ⟶
        Presented.F () (-1) ≫ Presented.E () (-1),
      φ ≫ Presented.counit () (-1) = 𝟙 _ :=
  exists_comp_counit_eq_id (ofInt 2 1) ℚ (fun _ _ => 0) () (-1) (by decide)

/-- The inverses are needed: for `SL₂` over the rational numbers, the counit `ε : E F 1_1 → 1_1`
of Rouquier's 2-category `A₁`, in which nothing is inverted, has no right inverse, whereas the
counit of the 2-Kac–Moody algebra has one (`exists_comp_counit_eq_id_sl2`). -/
theorem A1_not_exists_comp_counit_eq_id_sl2 :
    ¬ ∃ φ : 𝟙 (A1.obj ℚ (ofInt 2 1).root (fun _ _ => 0) (-1 + 2)) ⟶
        A1.F ℚ (ofInt 2 1).root (fun _ _ => 0) () (-1 + 2) (-1) (add_sub_cancel_right (-1) 2) ≫
          A1.E ℚ (ofInt 2 1).root (fun _ _ => 0) () (-1) (-1 + 2) rfl,
      φ ≫ A1.counit ℚ (ofInt 2 1).root (fun _ _ => 0) () (-1 + 2) = 𝟙 _ :=
  KacMoody.Sanity.A1_not_exists_comp_counit_eq_id

/-- The sign of the pairing matters.  For the root datum of `SL₂` over the rational numbers,
the counit `ε : E F 1_{-1} → 1_{-1}` at the weight `-1 = -3 + α`, where `⟨α^∨, -1⟩ = -1 < 0`,
has no right inverse: there the copy of `1_{-1}` splits off `F E 1_{-1}`, not off
`E F 1_{-1}`. -/
theorem not_exists_comp_counit_eq_id_sl2 :
    ¬ ∃ φ : 𝟙 (obj (ofInt 2 1) ℚ (fun _ _ => 0) (-3 + (ofInt 2 1).root ())) ⟶
        Presented.F () (-3) ≫ Presented.E () (-3),
      φ ≫ Presented.counit () (-3) = 𝟙 _ :=
  KacMoody.RankOne.not_exists_comp_counit_eq_id (fun _ _ => 0) rfl
    (funext fun _ => AddMonoidHom.ext fun x => one_mul x)

/-- The pairing with the simple coroot matters.  For the root datum on the lattices `ℤ`, `ℤ`
with simple root `2` and simple coroot `0`, of the type of the matrix `(0)`, the counit
`ε : E F 1_1 → 1_1` at the weight `1 = -1 + α`, where `⟨α^∨, 1⟩ = 0`, has no right inverse:
there `ρ` is the crossing `σ` alone. -/
theorem not_exists_comp_counit_eq_id_of_coroot_eq_zero :
    ¬ ∃ φ : 𝟙 (obj (ofInt 2 0) ℚ (fun _ _ => 0) (-1 + (ofInt 2 0).root ())) ⟶
        Presented.F () (-1) ≫ Presented.E () (-1),
      φ ≫ Presented.counit () (-1) = 𝟙 _ :=
  KacMoody.RankOne.not_exists_comp_counit_eq_id_of_apply_one_eq_zero (fun _ _ => 0) rfl rfl

/-- **The two-dimensional representation of `SL₂` as a model.** For the root datum of `SL₂`,
any `Q` and any scalar `ξ`, there are linear forms on the 2-morphisms of the 2-Kac–Moody algebra
that are multiplicative for vertical composition and send the identity of `E 1_{-1}` to `1`, the
dot on `E 1_{-1}` to `ξ` and the unit `η` at the weight `-1` to `1`. -/
theorem exists_multiplicative_sl2 (k : Type) [CommRing k]
    (Q : Unit → Unit → MvPolynomial (Fin 2) k) (ξ : k) :
    ∃ ev : ∀ {a b : (ofInt 2 1).twoKacMoodyAlgebra k Q} {f g : a ⟶ b}, (f ⟶ g) →ₗ[k] k,
      (∀ {a b : (ofInt 2 1).twoKacMoodyAlgebra k Q} {f g f' : a ⟶ b} (η : f ⟶ g)
        (θ : g ⟶ f'), ev (η ≫ θ) = ev η * ev θ) ∧
      ev (𝟙 (Presented.E () (-1) : (mk (-1) : (ofInt 2 1).twoKacMoodyAlgebra k Q) ⟶
        mk (-1 + (ofInt 2 1).root ()))) = 1 ∧
      ev (Presented.dot () (-1) :
        (Presented.E () (-1) : (mk (-1) : (ofInt 2 1).twoKacMoodyAlgebra k Q) ⟶ _) ⟶ _) = ξ ∧
      ev (Presented.unit () (-1) : 𝟙 (mk (-1) : (ofInt 2 1).twoKacMoodyAlgebra k Q) ⟶ _) = 1 :=
  KacMoody.RankOne.exists_multiplicative Q ξ rfl
    (funext fun _ => AddMonoidHom.ext fun x => one_mul x)

/-- In the 2-Kac–Moody algebra of the root datum of `SL₂` over the rational numbers, the
identity of `E 1_{-1}` is not zero. -/
theorem id_ne_zero_sl2 :
    𝟙 (E (ofInt 2 1) ℚ (fun _ _ => 0) () (-1)) ≠ 0 := by
  obtain ⟨ev, -, hE, -⟩ := exists_multiplicative_sl2 ℚ (fun _ _ => 0) 0
  have hz : ∀ {a b : (ofInt 2 1).twoKacMoodyAlgebra ℚ fun _ _ => 0} {f g : a ⟶ b},
      ev (0 : f ⟶ g) = 0 := map_zero _
  intro h0
  exact one_ne_zero (hE.symm.trans ((congrArg ev h0).trans hz))

/-- In the 2-Kac–Moody algebra of the root datum of `SL₂` over the rational numbers, the dot on
`E 1_{-1}` is not a scalar multiple of the identity. -/
theorem dot_ne_smul_id_sl2 (r : ℚ) :
    Presented.dot () (-1) ≠ r • 𝟙 (E (ofInt 2 1) ℚ (fun _ _ => 0) () (-1)) := by
  obtain ⟨ev, -, hE, hdot, -⟩ := exists_multiplicative_sl2 ℚ (fun _ _ => 0) (r + 1)
  have hs : ∀ {a b : (ofInt 2 1).twoKacMoodyAlgebra ℚ fun _ _ => 0} {f g : a ⟶ b} (c : ℚ)
      (η : f ⟶ g), ev (c • η) = c • ev η := fun c η => map_smul _ c η
  intro h0
  have h1 : r + 1 = r • (1 : ℚ) :=
    hdot.symm.trans ((congrArg ev h0).trans ((hs r _).trans (congrArg (r • ·) hE)))
  simp at h1

end RankOne

end KacMoody.RootDatumAlgebraSanity
