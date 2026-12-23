import Canon.AlgebraicTopology.Spectrum.Synthetic.AdamsSpectralSequence

universe w u

open CategoryTheory MonoidalCategory Limits Pretriangulated

noncomputable section

namespace SSet.SyntheticSpectra

variable {Sp : SSet.{u}} [Preadditive (hoFunctor.obj Sp)] [HasZeroObject (hoFunctor.obj Sp)]
  [HasShift (hoFunctor.obj Sp) ℤ] [∀ n : ℤ, (shiftFunctor (hoFunctor.obj Sp) n).Additive]
  [Pretriangulated (hoFunctor.obj Sp)] [MonoidalCategory (hoFunctor.obj Sp)]
  [SymmetricCategory (hoFunctor.obj Sp)] [MonoidalPreadditive (hoFunctor.obj Sp)]
  [(curriedTensor (hoFunctor.obj Sp)).CommShift₂Int]
  [NatTrans.CommShift (leftUnitorNatIso (hoFunctor.obj Sp)).hom ℤ]
  {H : hoFunctor.obj Sp} (S : SyntheticSpectra.{w} Sp H)

/-- The `λ^k` triangle is distinguished (it is a chosen cofibre triangle).
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, Notation 4.1.
Catalogue: ht-not-the-maps-n-n-m-n-m-between-mod-cofibers-of-synthetic-spectra. -/
theorem modLambdaPowTriangle_mem (k : ℕ) (X : hoFunctor.obj S.carrier) :
    S.modLambdaPowTriangle k X ∈ distTriang _ :=
  (distinguished_cocone_triangle _).choose_spec.choose_spec.choose_spec

/-- `νX/λ^0 = 0`: `λ^0` is invertible, so its cofibre vanishes.
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, Notation 4.1.
Catalogue: ht-not-the-maps-n-n-m-n-m-between-mod-cofibers-of-synthetic-spectra. -/
theorem modLambdaPow_zero_isZero (X : hoFunctor.obj S.carrier) : IsZero (S.modLambdaPow 0 X) :=
  (Triangle.isZero₃_iff_isIso₁ _ (S.modLambdaPowTriangle_mem 0 X)).2 (by
    exact Iso.isIso_hom ((S.lambdaPowSourceIso 0 X).symm ≪≫ Iso.refl _))

/-- `νX/λ^1` is the mod-`λ` cofibre `X/λ` of `Synthetic.Basic`.
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, Notation 4.1.
Catalogue: ht-not-the-maps-n-n-m-n-m-between-mod-cofibers-of-synthetic-spectra. -/
theorem modLambdaPow_one_iso (X : hoFunctor.obj S.carrier) :
    Nonempty (S.modLambdaPow 1 X ≅ S.modLambda X) := by
  have h1 : S.lambdaPow 1 X = S.lambdaSmash X := by
    change _ ◁ 𝟙 X ≫ S.lambdaSmash X = _
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]
  obtain ⟨e, -, -⟩ := exists_iso_of_arrow_iso _ _ (S.modLambdaPowTriangle_mem 1 X)
    (distinguished_cocone_triangle (S.lambdaSmash X)).choose_spec.choose_spec.choose_spec
    (Arrow.isoMk (S.lambdaPowSourceIso 1 X).symm (Iso.refl _)
      ((congrArg (fun f => (S.lambdaPowSourceIso 1 X).inv ≫ f) h1.symm).trans
        (Category.comp_id _).symm) :
      Arrow.mk (S.modLambdaPowTriangle 1 X).mor₁ ≅ Arrow.mk (S.modLambdaTriangle X).mor₁)
  exact ⟨Triangle.π₃.mapIso e⟩

/-- When `hSyn_H` is triangulated, the maps `λ_n, ρ_{n,m}, δ_{n,m}` exist (TR 4).
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, Notation 4.1.
Catalogue: ht-not-the-maps-n-n-m-n-m-between-mod-cofibers-of-synthetic-spectra. -/
theorem modLambdaOctahedron_nonempty [IsTriangulated (hoFunctor.obj S.carrier)] (n k : ℕ)
    (X : hoFunctor.obj S.carrier) : Nonempty (S.ModLambdaOctahedron n k X) :=
  ⟨Triangulated.someOctahedron _ _ _ _⟩

namespace ModLambdaOctahedron

variable {S} {n k : ℕ} {X : hoFunctor.obj S.carrier} (o : S.ModLambdaOctahedron n k X)

/-- `Σ^{0,-n}νX/λ^{m-n} →λ_n νX/λ^m →ρ νX/λ^n →δ Σ^{1,-n}νX/λ^{m-n}` is distinguished.
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, Notation 4.1.
Catalogue: ht-not-the-maps-n-n-m-n-m-between-mod-cofibers-of-synthetic-spectra. -/
theorem triangle_mem : Triangle.mk o.lambdaN o.rho (S.modLambdaDelta n k X) ∈ distTriang _ :=
  o.mem

/-- `ρ_{n,m}` is the reduction: `ρ ∘ (νX → νX/λ^m) = (νX → νX/λ^n)`.
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, Notation 4.1.
Catalogue: ht-not-the-maps-n-n-m-n-m-between-mod-cofibers-of-synthetic-spectra. -/
theorem reduction_comp_rho :
    (S.modLambdaPowCompTriangle n k X).mor₂ ≫ o.rho = (S.modLambdaPowTriangle n X).mor₂ :=
  o.comm₃

end ModLambdaOctahedron

end SSet.SyntheticSpectra

namespace CategoryTheory.ExactCouple

variable (X : ExactCouple.{w})

/-- For `w ≤ t` the `(s, t, w)` piece of `E₂ ⊗ F₂[λ]` is `E₂^{s,t}` (spanned by `λ^{t-w}`);
in particular a class of `E₂^{s,t}` sits in tridegree `(s, t, t)`.
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, Remark 3.7.
Catalogue: ht-not-third-grading-convention-for-the-synthetic-adams-e2-page. -/
theorem syntheticE2_addEquiv_of_le (s t w : ℤ) (h : w ≤ t) :
    Nonempty (X.syntheticE2 s t w ≃+ X.page 2 s (s - t)) := by
  have : Unique {j : ℕ // t - j = w} :=
    { default := ⟨(t - w).toNat, by omega⟩
      uniq := fun j => Subtype.ext (show j.1 = (t - w).toNat by have := j.2; omega) }
  exact ⟨DirectSum.id (X.page 2 s (s - t)) {j : ℕ // t - j = w}⟩

/-- The `(s, t, w)` piece of `E₂ ⊗ F₂[λ]` vanishes for `w > t` (no negative powers of `λ`).
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, Remark 3.7.
Catalogue: ht-not-third-grading-convention-for-the-synthetic-adams-e2-page. -/
theorem syntheticE2_subsingleton_of_lt (s t w : ℤ) (h : t < w) :
    Subsingleton (X.syntheticE2 s t w) :=
  ⟨fun a b => DFinsupp.ext fun j => absurd j.2 (by omega)⟩

/-- `λ` kills no nonzero class: `λ · x ≠ 0` for `0 ≠ x ∈ E₂^{s,t}` in tridegree `(s, t, t)`.
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, Remark 3.7.
Catalogue: ht-not-third-grading-convention-for-the-synthetic-adams-e2-page. -/
theorem syntheticE2LambdaMul_of_ne_zero (s t : ℤ) (x : X.page 2 s (s - t)) (hx : x ≠ 0) :
    X.syntheticE2LambdaMul s t t
      (DirectSum.of (fun _ => X.page 2 s (s - t)) ⟨0, by simp⟩ x) ≠ 0 := by
  rw [syntheticE2LambdaMul, DirectSum.toAddMonoid_of]
  exact fun h0 => hx (DirectSum.of_injective
    (β := fun _ : {j : ℕ // t - j = t - 1} => X.page 2 s (s - t)) _ (h0.trans (map_zero _).symm))

/-- A quotient of the zero subgroup is trivial.
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, Notation 3.13.
Catalogue: ht-not-degenerate-subscript-convention-for-z-n-b-m. -/
theorem subsingleton_quotient_of_eq_bot {G : Type*} [AddCommGroup G] (A B : AddSubgroup G)
    (h : A = ⊥) : Subsingleton (A ⧸ B.addSubgroupOf A) := by
  subst h
  refine ⟨fun a b => ?_⟩
  refine QuotientAddGroup.induction_on a fun x => QuotientAddGroup.induction_on b fun y => ?_
  exact congrArg _
    (Subtype.ext ((AddSubgroup.mem_bot.1 x.2).trans (AddSubgroup.mem_bot.1 y.2).symm))

/-- `Z_n/B_m = 0` for `n ≤ 0` (e.g. `E_∞(νX/λ^r) = 0` for `t - w ≥ r`).
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, Notation 3.13.
Catalogue: ht-not-degenerate-subscript-convention-for-z-n-b-m. -/
theorem cyclesModBoundariesE2_subsingleton_of_nonpos_left (n : WithTop ℤ) (hn : n ≤ 0)
    (m s k : ℤ) : Subsingleton (X.cyclesModBoundariesE2 n m s k) :=
  subsingleton_quotient_of_eq_bot _ _ (if_neg fun h => absurd h.1 (not_lt.2 hn))

/-- `Z_n/B_m = 0` for `m ≤ 0` (e.g. `E_∞(νX) = 0` for `t < w`).
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, Notation 3.13.
Catalogue: ht-not-degenerate-subscript-convention-for-z-n-b-m. -/
theorem cyclesModBoundariesE2_subsingleton_of_nonpos_right (n : WithTop ℤ) (m : ℤ) (hm : m ≤ 0)
    (s k : ℤ) : Subsingleton (X.cyclesModBoundariesE2 n m s k) :=
  subsingleton_quotient_of_eq_bot _ _ (if_neg fun h => absurd h.2 (not_lt.2 hm))

/-- `B_1 = 0` in `E₂`.
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, Notation 3.10.
Catalogue: ht-not-degenerate-subscript-convention-for-z-n-b-m. -/
theorem syntheticBoundariesE2_one (s k : ℤ) : X.boundariesE2 (1 : ℤ).toNat s k = ⊥ :=
  QuotientAddGroup.map_mk'_self _

/-- `Z_∞/B_1 = Z_∞` (the convention is inactive for `n = ∞`, `m = 1`).
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, Notation 3.13.
Catalogue: ht-not-degenerate-subscript-convention-for-z-n-b-m. -/
theorem cyclesModBoundariesE2_top_one (s k : ℤ) :
    Nonempty (X.cyclesModBoundariesE2 ⊤ 1 s k ≃+ X.cyclesE2Infty s k) := by
  have hZ : X.truncCyclesE2 ⊤ 1 s k = X.cyclesE2Infty s k := if_pos ⟨WithTop.coe_lt_top 0, one_pos⟩
  unfold cyclesModBoundariesE2
  rw [syntheticBoundariesE2_one, AddSubgroup.bot_addSubgroupOf, hZ]
  exact ⟨QuotientAddGroup.quotientBot⟩

/-- `Z_1/B_1 = E₂` (the convention is inactive for `n = m = 1`).
See more: Lin–Wang–Xu, On the last Kervaire invariant problem, Notation 3.13.
Catalogue: ht-not-degenerate-subscript-convention-for-z-n-b-m. -/
theorem cyclesModBoundariesE2_one_one (s k : ℤ) :
    Nonempty (X.cyclesModBoundariesE2 1 1 s k ≃+ X.page 2 s k) := by
  have hZ : X.truncCyclesE2 1 1 s k = ⊤ := by
    rw [truncCyclesE2, if_pos (show (0 : WithTop ℤ) < 1 ∧ (0 : ℤ) < 1 from
      ⟨WithTop.coe_lt_coe.2 one_pos, one_pos⟩)]
    change ((X.cyclesE1 1 s k).addSubgroupOf (X.cyclesE1 1 s k)).map
      (QuotientAddGroup.mk' ((X.boundariesE1 1 s k).addSubgroupOf (X.cyclesE1 1 s k))) = ⊤
    rw [AddSubgroup.addSubgroupOf_self,
      AddSubgroup.map_top_of_surjective _ (QuotientAddGroup.mk'_surjective _)]
  unfold cyclesModBoundariesE2
  rw [syntheticBoundariesE2_one, AddSubgroup.bot_addSubgroupOf, hZ]
  exact ⟨QuotientAddGroup.quotientBot.trans AddSubgroup.topEquiv⟩

end CategoryTheory.ExactCouple
