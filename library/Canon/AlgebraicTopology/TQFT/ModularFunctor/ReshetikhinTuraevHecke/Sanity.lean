import Canon.AlgebraicTopology.TQFT.ModularFunctor.ReshetikhinTuraevHecke
import Canon.Homfly.SUNSkein.Sanity
import Canon.Homfly.YoungIdempotent.Sanity
import Canon.Lemmas.ComplementaryLemmas.ExtendedWenzl.CouponRetract
import Canon.Lemmas.ComplementaryLemmas.ExtendedWenzl.Crossing
import Canon.Lemmas.ComplementaryLemmas.ExtendedWenzl.Parameter
import Canon.Published.Hecke.WenzlMatrix.Sanity

/-!
# Tests for the extension of Wenzl's isomorphism

* The elements `e_i` are idempotents that fix the coupon.
* For `l = 0` the extension is the given isomorphism.
* For `N = 2`, `K = 1` and the empty diagram there is an isomorphism, and each has exactly one
  extension to the diagram with two columns. The spaces have dimension one there, and all `e_i` are
  the identity on both sides, the one between the columns too.
* There is no isomorphism onto the module of a row of two cells.
-/

noncomputable section

namespace ExtendedWenzlSanity

open BraidRep CategoryTheory HeckeAlgebra Homfly Published.Hecke Published.Young YoungDiagram
open ComplementaryLemmas MonoidalCategory

variable {N K : ℕ}

/-- No coupon is put beside a morphism for `l = 0`. -/
theorem besideCopies_zero {C : Type*} [Category C] [MonoidalCategory C] {X Y : C} {n : ℕ}
    (c : tensorPow X N ⟶ 𝟙_ C) (f : tensorPow X n ⟶ Y) : besideCopies c 0 f = f := by
  change (λ_ (tensorPow X n)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ f) ≫ (λ_ Y).hom = f
  simp

/-- For `l = 0` the extension is the given isomorphism. -/
theorem extension_zero {hK : 1 ≤ K} {μ : YoungDiagram} {hμ : μ ∈ admissible N K}
    {Ψ : SkeinWenzlIsomorphism N K μ.cells.card μ μ} (Φ : ExtendedWenzlIsomorphism hK hμ Ψ 0)
    (f : PointHom N K μ.cells.card μ) (t : AdmissibleTableau N (N + K) μ μ.cells.card) :
    Φ.toLinearEquiv f (admissibleColumnsFirst hK t) = Ψ.toLinearEquiv f t := by
  have h := congrFun (Φ.map_besideCopies f) (admissibleColumnsFirst hK t)
  rwa [(admissibleColumnsFirst_injective hK).extend_apply, besideCopies_zero] at h

/-- The crossing relation of the upward point. -/
theorem crossing (N K : ℕ) :
    (↑((andersenUenoParameter N K)⁻¹)⁻¹ : ℂ) • (β_ (levelPoint N K) (levelPoint N K)).hom -
        (↑(andersenUenoParameter N K)⁻¹ : ℂ) • (β_ (levelPoint N K) (levelPoint N K)).inv =
      ((↑(andersenUenoParameter N K ^ N) : ℂ) - ↑(andersenUenoParameter N K ^ N)⁻¹) •
        𝟙 (levelPoint N K ⊗ levelPoint N K) :=
  crossing_upwardPoint _ _

/-- An element with the quadratic relation gives an idempotent. -/
theorem idem {A : Type*} [Ring A] [Algebra ℂ A] {g : A} {p : ℂ} (hp : p ≠ 0) (hq : p ^ 2 + 1 ≠ 0)
    (h : g * g = (p - p⁻¹) • g + 1) :
    ((p ^ 2 + 1)⁻¹ • (p ^ 2 • 1 - p • g)) * ((p ^ 2 + 1)⁻¹ • (p ^ 2 • 1 - p • g)) =
      (p ^ 2 + 1)⁻¹ • (p ^ 2 • 1 - p • g) := by
  simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h]
  match_scalars <;> field_simp <;> ring

/-- The crossing `σ_i`, as an element of the algebra of endomorphisms. -/
abbrev crossingEnd (N K n : ℕ) (i : Fin (n - 1)) : End (tensorPow (levelPoint N K) n) :=
  End.of (rep (levelPoint N K) n (Braid.BraidGroup.σ i)).hom

/-- The elements `e_i` in terms of the generator `p σ_i`. -/
theorem levelIdempotent_eq (n : ℕ) (i : Fin (n - 1)) :
    let p : ℂ := andersenUenoParameter N K
    levelIdempotent N K n i = (((p ^ N) ^ 2 + 1)⁻¹ •
      ((p ^ N) ^ 2 • 1 - p ^ N • (p • crossingEnd N K n i)) : End _) := by
  intro p
  rw [smul_smul, ← pow_succ, ← pow_mul, mul_comm N 2]
  rfl

/-- The elements `e_i` are idempotents. -/
theorem levelIdempotent_comp_self (hN : 2 ≤ N) (hK : 1 ≤ K) (n : ℕ) (i : Fin (n - 1)) :
    levelIdempotent N K n i ≫ levelIdempotent N K n i = levelIdempotent N K n i := by
  have hp : (andersenUenoParameter N K : ℂ) ≠ 0 := Units.ne_zero _
  have h := quadratic_rep _ _ (levelPoint N K) (crossing N K) n i
  simp only [inv_inv, map_one, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val] at h
  rw [levelIdempotent_eq]
  refine idem (pow_ne_zero _ hp) ?_ h
  rw [← pow_mul, mul_comm N 2]
  exact parameter_pow_add_one_ne_zero hN hK

/-- The elements `e_i` fix the antisymmetriser. -/
theorem levelIdempotent_comp_antisymmetriser (hN : 2 ≤ N) (hK : 1 ≤ K) (n : ℕ) (i : Fin (n - 1)) :
    levelIdempotent N K n i ≫ antisymmetriser (andersenUenoParameter N K)⁻¹
        (andersenUenoParameter N K ^ N) (levelPoint N K) n =
      antisymmetriser (andersenUenoParameter N K)⁻¹
        (andersenUenoParameter N K ^ N) (levelPoint N K) n := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    have hp : (andersenUenoParameter N K : ℂ) ≠ 0 := Units.ne_zero _
    have hq : ((andersenUenoParameter N K : ℂ) ^ N) ^ 2 + 1 ≠ 0 := by
      rw [← pow_mul, mul_comm N 2]
      exact parameter_pow_add_one_ne_zero hN hK
    have h := (YoungIdempotentTest.antisymmetriser_crossing _ _ (levelPoint N K) (crossing N K)
      m i).2
    rw [levelIdempotent_eq]
    set g := antisymmetriser (andersenUenoParameter N K)⁻¹ (andersenUenoParameter N K ^ N)
      (levelPoint N K) (m + 1)
    change g * _ = g
    rw [mul_smul_comm, mul_sub, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_one,
      show g * crossingEnd N K (m + 1) i = _ from h]
    simp only [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
    match_scalars
    field_simp
    ring

/-- The coupon is antisymmetric: the elements `e_i` fix it. -/
theorem levelIdempotent_comp_coupon (hN : 2 ≤ N) (hK : 1 ≤ K) (i : Fin (N - 1)) :
    levelIdempotent N K N i ≫ coupon _ _ = coupon _ _ := by
  have h := couponBack_comp_coupon hN hK (x := (andersenUenoParameter N K)⁻¹)
    (s := andersenUenoParameter N K ^ N) (inv_pow _ _)
    (isPrimitiveRoot_parameter (by omega) K).inv
  have h1 : coupon (andersenUenoParameter N K)⁻¹ (andersenUenoParameter N K ^ N) =
      antisymmetriser (andersenUenoParameter N K)⁻¹ (andersenUenoParameter N K ^ N)
        (levelPoint N K) N ≫ coupon _ _ := by
    rw [← coupon_comp_couponBack, Category.assoc, h, Category.comp_id]
  rw [h1, ← Category.assoc]
  exact congrArg (· ≫ _) (levelIdempotent_comp_antisymmetriser hN hK N i)

/-- If the braiding of an object with itself is a multiple of the identity, then so are the
crossings in its tensor powers. -/
theorem gen_eq_smul {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] {X : C} {c : ℂ}
    (h : (β_ X X).hom = c • 𝟙 _) : ∀ (n : ℕ) (i : Fin n), (gen X n i).hom = c • 𝟙 _
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero =>
      change (braidFirst X (tensorPow X n)).hom = _
      rw [braidFirst_hom, h, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
        Linear.comp_smul, Category.id_comp, Iso.inv_hom_id]
      rfl
    | succ j =>
      change X ◁ (gen X n j).hom = _
      rw [gen_eq_smul h, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id]
      rfl

/-- A vector from a multiple of a sum. -/
theorem eq_smul_of_smul_add {V : Type*} [AddCommGroup V] [Module ℂ V] {u w : V} {a b : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (h : a • (u + b • w) = u) : w = (b⁻¹ * (a⁻¹ - 1)) • u := by
  have h1 : u + b • w = a⁻¹ • u := by rw [← smul_right_injective V ha |>.eq_iff, h]; simp [ha]
  rw [mul_smul, sub_smul, ← h1, one_smul, add_sub_cancel_left, inv_smul_smul₀ hb]

/-- For `N = 2`, `K = 1` the crossing of two upward points is a multiple of the identity. -/
theorem braiding_two_one : (β_ (levelPoint 2 1) (levelPoint 2 1)).hom =
    (-((andersenUenoParameter 2 1 : ℂ) ^ 3)⁻¹) • 𝟙 _ := by
  have hp : (andersenUenoParameter 2 1 : ℂ) ≠ 0 := Units.ne_zero _
  have hq := parameter_pow_add_one_ne_zero (N := 2) (K := 1) le_rfl le_rfl
  have h := (YoungIdempotentTest.antisymmetriser_two _ _ (levelPoint 2 1)).symm.trans
    (antisymmetriser_two_eq_one (x := (andersenUenoParameter 2 1)⁻¹)
      (s := andersenUenoParameter 2 1 ^ 2) (inv_pow _ _)
      (isPrimitiveRoot_parameter two_ne_zero 1).inv)
  have h1 : (braidFirst (levelPoint 2 1) (𝟙_ _)).hom =
      (-((andersenUenoParameter 2 1 : ℂ) ^ 3)⁻¹) • 𝟙 _ := by
    simp only [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mul] at h
    have h2 : (andersenUenoParameter 2 1 : ℂ) ^ 2 + ((andersenUenoParameter 2 1 : ℂ) ^ 2)⁻¹ ≠ 0 :=
      fun h2 => hq (by field_simp at h2; linear_combination h2)
    refine (eq_smul_of_smul_add (div_ne_zero (pow_ne_zero _ hp) h2)
      (neg_ne_zero.2 (inv_ne_zero (mul_ne_zero (inv_ne_zero hp) (pow_ne_zero _ hp)))) h).trans
        (congrArg (· • 𝟙 _) ?_)
    field_simp
    ring
  rw [braidFirst_hom, MonoidalCategory.whiskerRight_id] at h1
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
    Iso.inv_hom_id, Category.comp_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp] using
      congrArg (fun f => (ρ_ _).inv ≫ (α_ _ _ _).hom ≫ f ≫ (α_ _ _ _).inv ≫ (ρ_ _).hom) h1

/-- For `N = 2`, `K = 1` the elements `e_i` are the identity. -/
theorem levelIdempotent_two_one (n : ℕ) (i : Fin (n - 1)) :
    levelIdempotent 2 1 n i = 𝟙 _ := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    have hp : (andersenUenoParameter 2 1 : ℂ) ≠ 0 := Units.ne_zero _
    have hq := parameter_pow_add_one_ne_zero (N := 2) (K := 1) le_rfl le_rfl
    rw [levelIdempotent, rep_σ, gen_eq_smul braiding_two_one]
    match_scalars
    field_simp
    ring

/-- The empty diagram belongs to the level `K = 1` for `N = 2`. -/
theorem bot_mem : (⊥ : YoungDiagram) ∈ admissible 2 1 :=
  ⟨by rw [rowLen_eq_card]; decide, by rw [colLen_eq_card]; decide⟩

/-- The diagram with two columns of height `2`. -/
abbrev square : YoungDiagram := attachColumns 2 2 ⊥ bot_mem.2.le

/-- The empty diagram has one tableau, and the square one that is admissible for `K = 1`. -/
theorem card_tableaux :
    Fintype.card (AdmissibleTableau 2 3 ⊥ 0) = 1 ∧
      Fintype.card (AdmissibleTableau 2 3 square 4) = 1 := by
  constructor <;>
  · rw [Fintype.card_congr (Equiv.subtypeEquivRight fun t =>
      AdmissibleTableauSanity.isAdmissible_iff t)]
    decide +kernel

/-- The positions of consecutive numbers in the tableau of the square. -/
theorem content_square (i : Fin 3) (t : AdmissibleTableau 2 3 square 4) :
    content (t.1.1.symm i.castSucc) - content (t.1.1.symm i.succ) = if i = 1 then -2 else 1 := by
  revert i t
  simp only [Subtype.forall, AdmissibleTableauSanity.isAdmissible_iff]
  decide +kernel

/-- On the module of the square Wenzl's matrices are the identity for `K = 1`. -/
theorem wenzlMatrix_square (i : Fin 3) : wenzlMatrix 2 3 square 4 i = 1 := by
  have h2 : wenzlCoefficient 3 2 = 0 := by
    rw [wenzlCoefficient, show ((2 : ℤ) + 1 : ℝ) * Real.pi / (3 : ℕ) = Real.pi by push_cast; ring,
      Real.sin_pi, zero_div]
  have h := wenzlCoefficient_add_neg (r := 3) (by norm_num) (d := 2) (by decide)
  rw [h2, zero_add] at h
  have := Fintype.card_le_one_iff_subsingleton.1 card_tableaux.2.le
  ext s t
  rw [Subsingleton.elim s t, Matrix.one_apply_eq, wenzlMatrix, if_pos rfl]
  refine (congrArg (wenzlCoefficient 3) (content_square i t)).trans ?_
  split_ifs
  exacts [h, (WenzlMatrixSanity.wenzlCoefficient_one_neg_one (by norm_num)).1]

/-- The morphisms from an object to a simple one that is isomorphic to it. -/
theorem nonempty_equiv_hom {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] {A B : C}
    (u : A ≅ B) (h0 : 𝟙 B ≠ 0) (h1 : ∀ f : B ⟶ B, ∃ c : ℂ, f = c • 𝟙 B) :
    Nonempty ((A ⟶ B) ≃ₗ[ℂ] ℂ) := by
  refine ⟨(LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℂ (A ⟶ B) u.hom)
    ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun f => ?_⟩).symm⟩
  · have h2 := congrArg (u.inv ≫ ·) (show c • u.hom = 0 from hc)
    rw [Linear.comp_smul, Iso.inv_hom_id, Limits.comp_zero] at h2
    exact (smul_eq_zero.1 h2).resolve_right h0
  · obtain ⟨c, hc⟩ := h1 (u.inv ≫ f)
    refine ⟨c, (show c • u.hom = f from ?_)⟩
    rw [← Category.comp_id u.hom, ← Linear.comp_smul, ← hc, Iso.hom_inv_id_assoc]

/-- For `N = 2`, `K = 1` the space `H(0, ∅)` is isomorphic to Wenzl's module of the empty
diagram. -/
theorem nonempty_skeinWenzlIsomorphism_bot :
    Nonempty (SkeinWenzlIsomorphism 2 1 (⊥ : YoungDiagram).cells.card ⊥ ⊥) := by
  obtain ⟨h0, h1⟩ := SUNSkeinCategory.exists_smul_id_young (N := 2) (K := 1) le_rfl le_rfl
    (s := andersenUenoParameter 2 1 ^ 2) (inv_pow _ _)
      (isPrimitiveRoot_parameter two_ne_zero 1).inv bot_mem
  obtain ⟨e⟩ := nonempty_equiv_hom (eqToIso (SUNSkeinCategory.Test.young_bot (k := ℂ) (N := 2)
    (andersenUenoParameter 2 1)⁻¹ (andersenUenoParameter 2 1 ^ 2)).symm) h0 h1
  have : Unique (AdmissibleTableau 2 (2 + 1) ⊥ (⊥ : YoungDiagram).cells.card) :=
    (Fintype.card_eq_one_iff_nonempty_unique.1 card_tableaux.1).some
  exact ⟨⟨(show PointHom 2 1 (⊥ : YoungDiagram).cells.card ⊥ ≃ₗ[ℂ] ℂ from e) ≪≫ₗ
    (LinearEquiv.funUnique _ ℂ ℂ).symm, fun i => i.elim0⟩⟩

/-- For `N = 2`, `K = 1` and the empty diagram there is an isomorphism onto Wenzl's module, and each
has exactly one extension to four points. -/
theorem existsUnique_extension (hμ : (⊥ : YoungDiagram) ∈ admissible 2 1) :
    Nonempty (SkeinWenzlIsomorphism 2 1 (⊥ : YoungDiagram).cells.card ⊥ ⊥) ∧
      ∀ Ψ : SkeinWenzlIsomorphism 2 1 (⊥ : YoungDiagram).cells.card ⊥ ⊥,
        Nonempty (Unique (ExtendedWenzlIsomorphism le_rfl hμ Ψ 2)) := by
  have hx := (isPrimitiveRoot_parameter two_ne_zero 1).inv
  constructor
  · exact nonempty_skeinWenzlIsomorphism_bot
  · intro Ψ
    have := isIso_coupon (x := (andersenUenoParameter 2 1)⁻¹) (s := andersenUenoParameter 2 1 ^ 2)
      (inv_pow _ _) hx
    let e : PointHom 2 1 (⊥ : YoungDiagram).cells.card ⊥ ≃ₗ[ℂ]
        PointHom 2 1 ((⊥ : YoungDiagram).cells.card + 2 * 2) ⊥ :=
      Linear.homCongr ℂ (asIso (besideCopies (coupon _ _) 2 (𝟙 _))).symm (Iso.refl _)
    have he (f) : e f = besideCopies (coupon _ _) 2 f :=
      (Category.comp_id _).trans (besideCopies_eq_comp _ 2 _ f).symm
    let b : AdmissibleTableau 2 (2 + 1) ⊥ (⊥ : YoungDiagram).cells.card ≃
        AdmissibleTableau 2 (2 + 1) square ((⊥ : YoungDiagram).cells.card + 2 * 2) :=
      Equiv.ofBijective (admissibleColumnsFirst le_rfl)
        ((Fintype.bijective_iff_injective_and_card _).2
          ⟨admissibleColumnsFirst_injective _, card_tableaux.1.trans card_tableaux.2.symm⟩)
    let Φ : PointHom 2 1 ((⊥ : YoungDiagram).cells.card + 2 * 2) ⊥ ≃ₗ[ℂ]
        (AdmissibleTableau 2 (2 + 1) square ((⊥ : YoungDiagram).cells.card + 2 * 2) → ℂ) :=
      e.symm ≪≫ₗ Ψ.toLinearEquiv ≪≫ₗ LinearEquiv.funCongrLeft ℂ ℂ b.symm
    have hΦ (f) : Φ (besideCopies (coupon _ _) 2 f) =
        Function.extend (admissibleColumnsFirst le_rfl) (Ψ.toLinearEquiv f) 0 := by
      funext t
      obtain ⟨u, rfl⟩ := b.surjective t
      change _ = Function.extend _ _ _ (admissibleColumnsFirst le_rfl u)
      rw [(admissibleColumnsFirst_injective _).extend_apply, ← he]
      change Ψ.toLinearEquiv (e.symm (e f)) (b.symm (b u)) = _
      rw [e.symm_apply_apply, b.symm_apply_apply]
    refine ⟨⟨⟨⟨⟨Φ, fun i f => ?_⟩, hΦ⟩⟩, fun ⟨⟨Φ', _⟩, hΦ'⟩ => ?_⟩⟩
    · have h : wenzlMatrix 2 (2 + 1) square ((⊥ : YoungDiagram).cells.card + 2 * 2) i = 1 :=
        wenzlMatrix_square i
      rw [levelIdempotent_two_one, Category.id_comp, h,
        Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one, Matrix.one_mulVec]
    · obtain rfl : Φ' = Φ := by
        refine LinearEquiv.ext fun g => ?_
        obtain ⟨f, rfl⟩ := e.surjective g
        rw [he, hΦ, hΦ']
      rfl

/-- For `N = 2`, `K = 1` the space `H(2, ∅)` is not isomorphic to Wenzl's module of the row of two
cells, which is zero. -/
theorem isEmpty_skeinWenzlIsomorphism_row :
    IsEmpty (SkeinWenzlIsomorphism 2 1 2 ⊥ (ofRowLens [2] (by decide))) := by
  refine ⟨fun Ψ => ?_⟩
  have hx := (isPrimitiveRoot_parameter two_ne_zero 1).inv
  have : IsEmpty (AdmissibleTableau 2 (2 + 1) (ofRowLens [2] (by decide)) 2) :=
    Fintype.card_eq_zero_iff.1 AdmissibleTableauSanity.card_domino.1
  have hs : Subsingleton (PointHom 2 1 2 ⊥) := Ψ.toLinearEquiv.toEquiv.subsingleton
  have := isIso_coupon (x := (andersenUenoParameter 2 1)⁻¹) (s := andersenUenoParameter 2 1 ^ 2)
    (inv_pow _ _) hx
  let u := asIso (coupon (N := 2) (andersenUenoParameter 2 1)⁻¹ (andersenUenoParameter 2 1 ^ 2)) ≪≫
    eqToIso (SUNSkeinCategory.Test.young_bot (k := ℂ) (N := 2) _ _).symm
  refine (SUNSkeinCategory.exists_smul_id_young (N := 2) (K := 1) le_rfl le_rfl
    (s := andersenUenoParameter 2 1 ^ 2) (inv_pow _ _) hx bot_mem).1 ?_
  rw [← u.inv_hom_id, show u.hom = 0 from hs.elim _ _, Limits.comp_zero]

end ExtendedWenzlSanity

end
