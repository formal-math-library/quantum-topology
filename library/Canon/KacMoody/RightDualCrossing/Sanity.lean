/-
Tests for the crossing 2-morphisms `σ_st` and the maps `ρ_{s,μ}` of Rouquier's 2-category `A₁`.
-/
import Canon.KacMoody.RightDualCrossing
import Canon.KacMoody.RightDual.Sanity
import Canon.Lemmas.KacMoody.Brundan.Subst
import Canon.Lemmas.KacMoody.SidewaysCrossing

/-!
# Tests for the 2-morphisms `σ_st` and `ρ_{s,μ}` of `A₁`

The tests use the 1-morphisms `KacMoody.A1.E`, `KacMoody.A1.F`, the generating 2-morphisms
`KacMoody.A1.dot`, `KacMoody.A1.unit`, `KacMoody.A1.counit` and the functor `KacMoody.A1.toA`
to Rouquier's 2-Kac–Moody algebra of `Canon/KacMoody/RightDual/Sanity.lean`.

* The 1-morphisms `E_s F_t 1_μ` and `F_t E_s 1_μ` are the composites of the generating
  1-morphisms.
* The crossing `σ_st 1_μ` is the class of the diagram `KacMoody.sigma` that enters the
  relations of `KacMoody.A`, and never the value zero of an ill-formed diagram; it is the
  composite `(F_t E_s ε_t) ∘ (F_t τ_ts F_t) ∘ (η_t E_s F_t)` in the language of the bicategory;
  its image in `KacMoody.A` is invertible for `s ≠ t`, and for `s = t` at the weights `μ` with
  `⟨h_s, μ⟩ = 0`.
* The tensor product of the two-dimensional representations of the factors of `sl₂ × sl₂` as a
  model of `A₁`: multiplicative linear forms on the 2-morphisms that send `σ_st`, `s ≠ t`, to
  the scalar of the crossing `τ_ts` and not to that of `τ_st`; so `σ_st` is not zero.
* The matrix `ρ_{s,μ}`: its source has `max(0, -⟨h_s, μ⟩)` copies of `1_μ` and its target
  `max(0, ⟨h_s, μ⟩)`, so one of them is a single 1-morphism; its components are `σ_ss`, the
  counit preceded by dots on the strand `E_s` and the unit followed by dots on the strand
  `E_s`, in the language of the bicategory, and they are the classes of the diagrams that the
  relations `KacMoody.invRel` of `KacMoody.A` invert; in the two-colour model the component
  with `i` dots has the scalar `ξ^i`, so components with different numbers of dots differ.
-/

namespace KacMoody.A1

universe u v w

open CategoryTheory PresentedBicategory Bicategory

section General

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)
  (Q : I → I → MvPolynomial (Fin 2) k)

/-- The crossing `τ_{st,λ}` of `A₁`, from `E_s E_t 1_λ` to `E_t E_s 1_λ`, with both composites
ending at the weight `λ + α_t + α_s`. -/
noncomputable def tau (s t : I) (lam : X) :
    E k α Q t lam (lam + α t) rfl ≫ E k α Q s (lam + α t) (lam + α t + α s) rfl ⟶
      E k α Q s lam (lam + α s) rfl ≫
        E k α Q t (lam + α s) (lam + α t + α s) (add_right_comm lam (α s) (α t)) :=
  Presented.cellOf _ _ (gen k α lam [] (Gen.cross s t) [])

/-- The counit `ε_{s,λ + α_s}` of `A₁`, from `E_s F_s 1_{λ + α_s}` to the identity, with the
weight `λ` between the two strands named. -/
noncomputable def eps (s : I) (lam : X) :
    F k α Q s (lam + α s) lam (add_sub_cancel_right lam (α s)) ≫ E k α Q s lam (lam + α s) rfl ⟶
      𝟙 (obj k α Q (lam + α s)) :=
  counit k α Q s (lam + α s)

/-- `E_s F_t 1_μ` is `F_t 1_μ` followed by `E_s 1_{μ - α_t}`. -/
theorem EF_eq_comp (s t : I) (mu nu : X) (hw : mu + α s - α t = nu) :
    EF k α Q s t mu nu hw =
      F k α Q t mu (mu - α t) rfl ≫ E k α Q s (mu - α t) nu (by rw [← hw]; abel) :=
  rfl

/-- `F_t E_s 1_μ` is `E_s 1_μ` followed by `F_t 1_{μ + α_s}`. -/
theorem FE_eq_comp (s t : I) (mu nu : X) (hw : mu + α s - α t = nu) :
    FE k α Q s t mu nu hw = E k α Q s mu (mu + α s) rfl ≫ F k α Q t (mu + α s) nu hw :=
  rfl

/-- The crossing `σ_st 1_μ` is the class of the diagram `KacMoody.sigma` over the weight `μ`:
the value zero of `KacMoody.Presented.cellOf` is not taken. This is the diagram that the
relations `KacMoody.invRel` of Rouquier's 2-Kac–Moody algebra invert. -/
theorem sigma_eq_cell (s t : I) (mu nu : X) (hw : mu + α s - α t = nu) :
    sigma k α Q s t mu nu hw =
      cell (EF k α Q s t mu nu hw) (FE k α Q s t mu nu hw) (KacMoody.sigma k α mu s t)
        (id (sigma_mem_cells (regEx := PEmpty.elim) (domEx := PEmpty.elim)
          (codEx := PEmpty.elim) mu s t)) :=
  Presented.cellOf_eq_cell _

/-- The crossing `σ_st 1_μ`, at the weight `μ = λ + α_t`, is the composite
`(F_t E_s ε_t) ∘ (F_t τ_ts F_t) ∘ (η_t E_s F_t)` in the language of the bicategory: the unit of
`t` at `λ + α_s` whiskered by `E_s F_t`, then the crossing `τ_ts` at `λ` whiskered by `F_t` on
both sides, then the counit of `t` at `λ + α_t` whiskered by `F_t E_s`, with the associators
and unitors that the composite needs. -/
theorem sigma_eq_comp (s t : I) (lam : X) :
    (ρ_ (F k α Q t (lam + α t) lam (add_sub_cancel_right lam (α t)) ≫
          E k α Q s lam (lam + α s) rfl)).inv ≫
        ((F k α Q t (lam + α t) lam (add_sub_cancel_right lam (α t)) ≫
          E k α Q s lam (lam + α s) rfl) ◁ unit k α Q t (lam + α s)) ⊗≫
        (F k α Q t (lam + α t) lam (add_sub_cancel_right lam (α t)) ◁ tau k α Q t s lam ▷
          F k α Q t (lam + α s + α t) (lam + α s) (add_sub_cancel_right (lam + α s) (α t))) ⊗≫
        (eps k α Q t lam ▷
          (E k α Q s (lam + α t) (lam + α s + α t) (add_right_comm lam (α t) (α s)) ≫
            F k α Q t (lam + α s + α t) (lam + α s)
              (add_sub_cancel_right (lam + α s) (α t)))) ≫ (λ_ _).hom =
      sigma k α Q s t (lam + α t) (lam + α s) (by abel) :=
  sideways_comp_eq_cell s t lam _ _ _ _ _ _

end General

section ToA

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)
  (h : I → X →+ ℤ) (Q : I → I → MvPolynomial (Fin 2) k)

/-- The functor from `A₁` to `A` sends the class of the diagram of `σ_st` to the class of the
same diagram. -/
theorem toA_map₂_sigma (s t : I) (mu nu : X) (hw : mu + α s - α t = nu) :
    (toA k α Q h).map₂ (sigma k α Q s t mu nu hw) =
      cell ((toA k α Q h).map (EF k α Q s t mu nu hw)) ((toA k α Q h).map (FE k α Q s t mu nu hw))
        (KacMoody.sigma k α mu s t)
        (id (sigma_mem_cells (regEx := invReg h) (domEx := invDom h) (codEx := invCod h)
          mu s t)) := by
  rw [sigma_eq_cell]
  exact (substFunctor_map₂_cell _ _ _ _ _ _).trans (cell_congr (subst_substEx_sigma _ _ _ _))

/-- The image in `A` of the crossing `σ_st` of two different indices is invertible: these are
2-morphisms that `A` inverts. -/
theorem isIso_toA_map₂_sigma (s t : I) (hst : s ≠ t) (mu nu : X) (hw : mu + α s - α t = nu) :
    IsIso ((toA k α Q h).map₂ (sigma k α Q s t mu nu hw)) := by
  rw [toA_map₂_sigma]
  exact isIso_cell_sigma_of_ne (fun _ _ _ => Set.subset_union_right) hst rfl rfl _

/-- The image in `A` of the crossing `σ_ss 1_μ` at a weight `μ` with `⟨h_s, μ⟩ = 0` is
invertible: there the map `ρ_{s,μ}` that `A` inverts is `σ_ss` alone. -/
theorem isIso_toA_map₂_sigma_self (s : I) (mu : X) (hd : h s mu = 0) :
    IsIso ((toA k α Q h).map₂ (sigma k α Q s s mu mu (add_sub_cancel_right mu (α s)))) := by
  rw [toA_map₂_sigma]
  exact isIso_cell_sigma_self (fun _ _ _ => Set.subset_union_right) hd rfl rfl _

end ToA

section TwoColour

open TwoColour

/-- In the two-colour model of `A₁` for `sl₂ × sl₂`, the crossing `σ_ij` of two different
colours over the weight `(-1, -1) + α_j` has the scalar `s j i` of the crossing `τ_ji` that it
contains, and not the scalar `s i j` of `τ_ij`. -/
theorem characterCore_sigma (k : Type) [Field k] (ξ : Bool → k) (s : Bool → Bool → k) (t : k)
    (hs : s false true * s true false = t) (i j : Bool) (hij : i ≠ j) :
    characterCore ξ s t hs _ _
      (sigma k root (Q t) i j ((-1, -1) + root j) ((-1, -1) + root i) (by abel)) = s j i := by
  rw [sigma_eq_cell]
  exact (characterCore_cell ξ s t hs (supported_EF i j hij) (supported_FE i j hij) _).trans
    (charHom_sigma ξ s _ _ _ i j hij)

/-- The crossing `σ_st` of two different colours is not zero in `A₁` when the parameter `t` of
the matrix `Q` is not zero: a multiplicative linear form on the 2-morphisms does not vanish
on it. -/
theorem sigma_ne_zero (k : Type) [Field k] (t : k) (ht : t ≠ 0) :
    sigma k root (Q t) false true ((-1, -1) + root true) ((-1, -1) + root false) (by abel) ≠
      0 := fun h0 => by
  have h1 := characterCore_sigma k (fun _ => 0) (fun i _ => if i then t else 1) t (by simp)
    false true (by simp)
  rw [h0] at h1
  exact ht (by simpa using ((characterCore_zero _ _ t _ _ _).symm.trans h1).symm)

end TwoColour

section Rho

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)
  (h : I → X →+ ℤ) (Q : I → I → MvPolynomial (Fin 2) k)

/-- The dot on the strand `E_s 1_λ`, with the weight `μ = λ + α_s` at which the strand ends
named. -/
noncomputable def dotTo (s : I) (lam mu : X) (hw : lam + α s = mu) :
    E k α Q s lam mu hw ⟶ E k α Q s lam mu hw :=
  Presented.cellOf _ _ (gen k α lam [] (Gen.dot s) [])

/-- With the target `λ + α_s`, the dot `dotTo` is the dot `x_{s,λ}` of `A₁`. -/
theorem dotTo_eq_dot (s : I) (lam : X) : dotTo k α Q s lam (lam + α s) rfl = dot k α Q s lam :=
  rfl

/-- The shape of the matrix `ρ_{s,μ}`, with `n = ⟨h_s, μ⟩`: it has `max(0, -n) + 1` rows and
`max(0, n) + 1` columns; one row is `E_s F_s 1_μ`, one column is `F_s E_s 1_μ`, and the entry
there is the crossing `σ_ss`; the other rows and columns are copies of `1_μ`, and the entries
that lie neither in that row nor in that column are zero. -/
theorem rho_shape (s : I) (mu : X) :
    Fintype.card (rhoSource k α h Q s mu).ι = (-h s mu).toNat + 1 ∧
      Fintype.card (rhoTarget k α h Q s mu).ι = (h s mu).toNat + 1 ∧
      ∃ (a : (rhoSource k α h Q s mu).ι) (b : (rhoTarget k α h Q s mu).ι)
        (ha : (rhoSource k α h Q s mu).X a = EF k α Q s s mu mu (add_sub_cancel_right mu (α s)))
        (hb : (rhoTarget k α h Q s mu).X b = FE k α Q s s mu mu (add_sub_cancel_right mu (α s))),
        rho k α h Q s mu a b =
            eqToHom ha ≫ sigma k α Q s s mu mu (add_sub_cancel_right mu (α s)) ≫
              eqToHom hb.symm ∧
          (∀ a', a' ≠ a → (rhoSource k α h Q s mu).X a' = 𝟙 (PresentedBicategory.mk mu)) ∧
          (∀ b', b' ≠ b → (rhoTarget k α h Q s mu).X b' = 𝟙 (PresentedBicategory.mk mu)) ∧
          ∀ a' b', a' ≠ a → b' ≠ b → rho k α h Q s mu a' b' = 0 := by
  refine ⟨(Fintype.card_option).trans (congrArg (· + 1) (Fintype.card_fin _)),
    (Fintype.card_option).trans (congrArg (· + 1) (Fintype.card_fin _)), none, none, rfl, rfl,
    ?_, fun a' ha' => ?_, fun b' hb' => ?_, fun a' b' ha' hb' => ?_⟩
  · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  · cases a' with
    | none => exact absurd rfl ha'
    | some j => rfl
  · cases b' with
    | none => exact absurd rfl hb'
    | some i => rfl
  · cases a' with
    | none => exact absurd rfl ha'
    | some j =>
      cases b' with
      | none => exact absurd rfl hb'
      | some i => rfl

/-- The entry of `ρ_{s,μ}` from `E_s F_s 1_μ` to `F_s E_s 1_μ` is the crossing `σ_ss`. With
`n = ⟨h_s, μ⟩`, the matrix has this row alone for `n ≥ 0` and this column alone for `n ≤ 0`,
so for `n = 0` it is `σ_ss` alone. -/
theorem rho_none_none (s : I) (mu : X) :
    rho k α h Q s mu none none = sigma k α Q s s mu mu (add_sub_cancel_right mu (α s)) ∧
      (0 ≤ h s mu → ∀ a : (rhoSource k α h Q s mu).ι, a = none) ∧
      (h s mu ≤ 0 → ∀ b : (rhoTarget k α h Q s mu).ι, b = none) := by
  refine ⟨rfl, fun hn a => ?_, fun hn b => ?_⟩
  · cases a with
    | none => rfl
    | some j => exact absurd j.2 (by simp [Int.toNat_of_nonpos (neg_nonpos.2 hn)])
  · cases b with
    | none => rfl
    | some i => exact absurd i.2 (by simp [Int.toNat_of_nonpos hn])

/-- The components of `ρ_{s,μ}` between two copies of `1_μ` are zero; there are none, since
not both `⟨h_s, μ⟩` and `-⟨h_s, μ⟩` are positive. -/
theorem rho_some_some (s : I) (mu : X) (j : Fin (-h s mu).toNat) (i : Fin (h s mu).toNat) :
    rho k α h Q s mu (some j) (some i) = 0 ∧ IsEmpty (Fin (-h s mu).toNat × Fin (h s mu).toNat) :=
  ⟨rfl, ⟨fun p => by have h1 := p.1.2; have h2 := p.2.2; omega⟩⟩

/-- The component of `ρ_{s,μ}` from `E_s F_s 1_μ` to the `i`-th copy of `1_μ` is the class of
the diagram with `i` dots on the strand `E_s` and then the counit, over the weight `μ`: the
diagram of the relations `KacMoody.invRel`, and not the value zero of an ill-formed diagram. -/
theorem rho_none_some_eq_cell (s : I) (mu : X) (i : Fin (h s mu).toNat) :
    rho k α h Q s mu none (some i) =
      cell (EF k α Q s s mu mu (add_sub_cancel_right mu (α s))) (𝟙 (obj k α Q mu))
        (gen k α mu [] (Gen.dot s) [(-1, s)] ^ (i : ℕ) * gen k α mu [] (Gen.counit s) [])
        (id (mul_mem_cells (pow_mem_cells (gen_dot_mem_cells mu [] s [(-1, s)]) i)
          (gen_counit_mem_cells mu [] s []))) :=
  Presented.cellOf_eq_cell _

/-- The component of `ρ_{s,μ}` from the `j`-th copy of `1_μ` to `F_s E_s 1_μ` is the class of
the diagram with the unit and then `j` dots on the strand `E_s`, over the weight `μ`: the
diagram of the relations `KacMoody.invRel`, and not the value zero of an ill-formed diagram. -/
theorem rho_some_none_eq_cell (s : I) (mu : X) (j : Fin (-h s mu).toNat) :
    rho k α h Q s mu (some j) none =
      cell (𝟙 (obj k α Q mu)) (FE k α Q s s mu mu (add_sub_cancel_right mu (α s)))
        (gen k α mu [] (Gen.unit s) [] * gen k α mu [(-1, s)] (Gen.dot s) [] ^ (j : ℕ))
        (id (mul_mem_cells (gen_unit_mem_cells mu [] s [])
          (pow_mem_cells (gen_dot_mem_cells mu [(-1, s)] s []) j))) :=
  Presented.cellOf_eq_cell _

/-- The component of `ρ_{s,μ}` from `E_s F_s 1_μ` to the `i`-th copy of `1_μ` is
`ε_s ∘ (x_s^i F_s)` in the language of the bicategory: the `i`-th power of the dot on
`E_s 1_{μ - α_s}`, whiskered by `F_s 1_μ`, followed by the counit `ε_{s,μ}`. -/
theorem rho_none_some (s : I) (mu : X) (i : Fin (h s mu).toNat) :
    F k α Q s mu (mu - α s) rfl ◁
        (End.of (dotTo k α Q s (mu - α s) mu (sub_add_cancel mu (α s))) ^ (i : ℕ)) ≫
          counit k α Q s mu =
      (rho k α h Q s mu none (some i) :
        EF k α Q s s mu mu (add_sub_cancel_right mu (α s)) ⟶ 𝟙 (mk mu)) :=
  whiskerLeft_dot_pow_comp_counit_eq_cellOf s _ _ i

/-- The component of `ρ_{s,μ}` from the `j`-th copy of `1_μ` to `F_s E_s 1_μ` is
`(F_s x_s^j) ∘ η_s` in the language of the bicategory: the unit `η_{s,μ}` followed by the
`j`-th power of the dot on `E_s 1_μ`, whiskered by `F_s 1_{μ + α_s}`. -/
theorem rho_some_none (s : I) (mu : X) (j : Fin (-h s mu).toNat) :
    unit k α Q s mu ≫ (End.of (dot k α Q s mu) ^ (j : ℕ)) ▷
        F k α Q s (mu + α s) mu (add_sub_cancel_right mu (α s)) =
      (rho k α h Q s mu (some j) none :
        𝟙 (mk mu) ⟶ FE k α Q s s mu mu (add_sub_cancel_right mu (α s))) :=
  unit_comp_dot_pow_whiskerRight_eq_cellOf s _ _ j

end Rho

section TwoColourRho

open TwoColour

/-- In the two-colour model of `A₁` for `sl₂ × sl₂`, with any additive maps `h` for the
pairings: the component of `ρ_{c,μ}` into the `i`-th copy of `1_μ`, at the weight
`μ = (-1, -1) + α_c`, has the scalar `ξ c ^ i` of its `i` dots. -/
theorem characterCore_rho_none_some (k : Type) [Field k] (ξ : Bool → k) (s : Bool → Bool → k)
    (t : k) (hs : s false true * s true false = t) (h : Bool → ℤ × ℤ →+ ℤ) (c : Bool)
    (i : Fin (h c ((-1, -1) + root c)).toNat) :
    characterCore ξ s t hs _ _ (rho k root h (Q t) c ((-1, -1) + root c) none (some i)) =
      ξ c ^ (i : ℕ) := by
  rw [rho_none_some_eq_cell]
  exact (characterCore_cell ξ s t hs (supported_EF_self c) (supported_nil_add_root c) _).trans
    (charHom_dot_pow_mul_counit ξ s _ _ _ c i)

/-- In the two-colour model of `A₁` for `sl₂ × sl₂`, with any additive maps `h` for the
pairings: the component of `ρ_{c,μ}` on the `j`-th copy of `1_μ`, at the weight `μ = (-1, -1)`,
has the scalar `ξ c ^ j` of its `j` dots. -/
theorem characterCore_rho_some_none (k : Type) [Field k] (ξ : Bool → k) (s : Bool → Bool → k)
    (t : k) (hs : s false true * s true false = t) (h : Bool → ℤ × ℤ →+ ℤ) (c : Bool)
    (j : Fin (-h c (-1, -1)).toNat) :
    characterCore ξ s t hs _ _ (rho k root h (Q t) c (-1, -1) (some j) none) = ξ c ^ (j : ℕ) := by
  rw [rho_some_none_eq_cell]
  exact (characterCore_cell ξ s t hs supported_nil_neg_one (supported_FE_self c) _).trans
    (charHom_unit_mul_dot_pow ξ s _ _ _ c j)

/-- The dots matter: over the rational numbers, where `⟨h_c, μ⟩ ≥ 2`, the component of
`ρ_{c,μ}` with one dot is not the component without dots. -/
theorem rho_none_some_one_ne (h : Bool → ℤ × ℤ →+ ℤ) (c : Bool)
    (hn : 2 ≤ h c ((-1, -1) + root c)) :
    rho ℚ root h (Q 1) c ((-1, -1) + root c) none (some ⟨1, by omega⟩) ≠
      rho ℚ root h (Q 1) c ((-1, -1) + root c) none (some ⟨0, by omega⟩) := fun h0 => by
  have h1 := characterCore_rho_none_some ℚ (fun _ => 2) (fun _ _ => 1) 1 (one_mul 1) h c
    ⟨1, by omega⟩
  have h2 := characterCore_rho_none_some ℚ (fun _ => 2) (fun _ _ => 1) 1 (one_mul 1) h c
    ⟨0, by omega⟩
  have h3 := congrArg (characterCore (fun _ => (2 : ℚ)) (fun _ _ => 1) 1 (one_mul 1)
    (EF ℚ root (Q 1) c c ((-1, -1) + root c) ((-1, -1) + root c)
      (add_sub_cancel_right _ (root c))) (𝟙 (PresentedBicategory.mk ((-1, -1) + root c)))) h0
  have h4 : (2 : ℚ) ^ 1 = 2 ^ 0 := h1.symm.trans (h3.trans h2)
  norm_num at h4

end TwoColourRho

end KacMoody.A1
