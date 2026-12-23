import Canon.AlgebraicTopology.KTheory.Connective.Cohomology
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Localization.Construction

universe w v u v₁ u₁

open CategoryTheory MonoidalCategory Limits Pretriangulated

namespace CohomologySanity

section Fiber

variable {J : Type u₁} [Category.{v₁} J] {X Y : J ⥤ PointedTopCat.{u}}

/-- Over a point (`Y(d) = ∗`) the homotopy fibre is `X(d)`.
Catalogue: ht-def-homotopy-fiber-2. -/
theorem diagramHomotopyFiber_over_point (f : X ⟶ Y) (d : J) [Subsingleton (Y.obj d).right] :
    Nonempty (((PointedTopCat.diagramHomotopyFiber f).obj d).right ≃ₜ (X.obj d).right) :=
  ⟨{ toFun := ContinuousMap.homotopyFiberProj (f.app d).right.hom (X.obj d).pt
     invFun := fun x => (⟨(ContinuousMap.const _ ((f.app d).right.hom (X.obj d).pt), x), rfl,
        Subsingleton.elim _ _⟩ : (f.app d).right.hom.HomotopyFiber (X.obj d).pt)
     left_inv := fun _ => Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => Subsingleton.elim _ _)
        rfl)
     right_inv := fun _ => rfl
     continuous_toFun := (ContinuousMap.homotopyFiberProj _ _).continuous
     continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk _ }⟩

/-- For `X(d) = ∗` the homotopy fibre of `∗ → Y(d)` is the loop space `ΩY(d)`.
Catalogue: ht-def-homotopy-fiber-2. -/
theorem diagramHomotopyFiber_of_point (f : X ⟶ Y) (d : J) [Subsingleton (X.obj d).right] :
    Nonempty (Path ((f.app d).right.hom (X.obj d).pt) ((f.app d).right.hom (X.obj d).pt) ≃
      ((PointedTopCat.diagramHomotopyFiber f).obj d).right) :=
  ⟨{ toFun := ContinuousMap.homotopyFiberIncl (f.app d).right.hom (X.obj d).pt
     invFun := fun (p : (f.app d).right.hom.HomotopyFiber (X.obj d).pt) =>
        ⟨p.1.1, p.2.1, p.2.2.trans (congrArg _ (Subsingleton.elim _ _))⟩
     left_inv := fun _ => Path.ext rfl
     right_inv := fun _ => Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _)) }⟩

end Fiber

section Covers

open SymmetricSpectrum.HomotopySetting

variable {C : Type u} [Category.{v} C] {S : SymmetricSpectrum.HomotopySetting.{w} C}
  {D : Type u₁} [Category.{v₁} D] {L : C ⥤ D} [L.IsLocalization S.stableEquivalence]

/-- The lift of `g` composed with the cover map is `g`.
Catalogue: ht-con-connective-covers-of-real-k-theory-bo-bso-bspin. -/
theorem lift_toSelf {n : ℤ} {X Y : D} (c : S.ConnectedCover L n X)
    (hY : S.IsConnectedBelow L n Y) (g : Y ⟶ X) : c.lift hY g ≫ c.toSelf = g :=
  (Equiv.ofBijective _ (c.isConnectiveCover.2 Y fun k hk => hY k (by omega))).apply_symm_apply g

/-- Characterisation: `X` is `(n-1)`-connected iff `π_k X = 0` for every `k < n`.
Catalogue: ht-con-connective-covers-of-real-k-theory-bo-bso-bspin. -/
theorem isConnectedBelow_iff (n : ℤ) (X : D) : S.IsConnectedBelow L n X ↔
    ∀ k : ℤ, k ≤ n - 1 → IsZero ((S.trueHomotopyLift L k).obj X) :=
  ⟨fun h k hk => h k (by omega), fun h k hk => h k (by omega)⟩

/-- Characterisation: two `(n-1)`-connected covers of `X` are isomorphic over `X`.
Catalogue: ht-con-connective-covers-of-real-k-theory-bo-bso-bspin. -/
theorem connectedCover_unique {n : ℤ} {X : D} (c c' : S.ConnectedCover L n X) :
    ∃ e : c.cover ≅ c'.cover, e.hom ≫ c'.toSelf = c.toSelf := by
  refine ⟨⟨c'.lift c.isConnectiveCover.1 c.toSelf, c.lift c'.isConnectiveCover.1 c'.toSelf, ?_, ?_⟩,
    lift_toSelf c' c.isConnectiveCover.1 c.toSelf⟩
  · apply (c.isConnectiveCover.2 _ c.isConnectiveCover.1).1
    simp only [Category.assoc, lift_toSelf, Category.id_comp]
  · apply (c'.isConnectiveCover.2 _ c'.isConnectiveCover.1).1
    simp only [Category.assoc, lift_toSelf, Category.id_comp]

/-- Degenerate: an `(n-1)`-connected `X` is its own `(n-1)`-connected cover.
Catalogue: ht-con-connective-covers-of-real-k-theory-bo-bso-bspin. -/
theorem nonempty_connectedCover_self {n : ℤ} {X : D} (hX : S.IsConnectedBelow L n X) :
    Nonempty (S.ConnectedCover L n X) :=
  ⟨⟨X, 𝟙 X, hX, fun _ _ => by simp only [Category.comp_id]; exact Function.bijective_id⟩⟩

/-- A `ConnectedCover` is exactly an object with a map satisfying the library's
`IsConnectiveCover` (agreement with ht-def-connective-cover-2).
Catalogue: ht-con-connective-covers-of-real-k-theory-bo-bso-bspin. -/
theorem nonempty_connectedCover_iff {n : ℤ} {X : D} : Nonempty (S.ConnectedCover L n X) ↔
    ∃ (X' : D) (q : X' ⟶ X), S.IsConnectiveCover L n q :=
  ⟨fun ⟨c⟩ => ⟨c.cover, c.toSelf, c.isConnectiveCover⟩, fun ⟨X', q, h⟩ => ⟨⟨X', q, h⟩⟩⟩

end Covers

section KTheory

open SymmetricSpectrum.HomotopySetting SSet.SymmetricSpectrum

variable {D : Type u₁} [Category.{v₁} D]
  {S : SymmetricSpectrum.HomotopySetting.{w} SSet.SymmetricSpectrum.{0}}
  {L : SSet.SymmetricSpectrum.{0} ⥤ D} [L.IsLocalization S.stableEquivalence]

/-- Characterisation: `bspin` is 3-connected, `π₃ bspin = 0`.
Catalogue: ht-con-connective-covers-of-real-k-theory-bo-bso-bspin. -/
theorem bspin_pi_three (T : RealKTheoryCovers S L) :
    IsZero ((S.trueHomotopyLift L 3).obj T.bspin.cover) :=
  T.bspin.isConnectiveCover.1 3 (by norm_num)

/-- Characterisation: the tower `bspin → bso → bo → ko` commutes with the cover maps.
Catalogue: ht-con-connective-covers-of-real-k-theory-bo-bso-bspin. -/
theorem tower_comp (T : RealKTheoryCovers S L) :
    T.bspinToBso ≫ T.bsoToBo ≫ T.bo.toSelf = T.bspin.toSelf := by
  have h₁ : T.bsoToBo ≫ T.bo.toSelf = T.bso.toSelf := lift_toSelf _ _ _
  have h₂ : T.bspinToBso ≫ T.bso.toSelf = T.bspin.toSelf := lift_toSelf _ _ _
  rw [h₁, h₂]

/-- Characterisation: `bstring` is 7-connected, `π₇ bstring = 0`.
Catalogue: ht-def-bstring-ko-8-the-7-connected-cover-of-real-k-theory. -/
theorem bstring_pi_seven (b : BString S L) : IsZero ((S.trueHomotopyLift L 7).obj b.cover) :=
  b.isConnectiveCover.1 7 (by norm_num)

/-- Characterisation: `bstring → bspin → ko` is the cover map of `bstring`.
Catalogue: ht-def-bstring-ko-8-the-7-connected-cover-of-real-k-theory. -/
theorem bstringToBspin_toSelf (T : RealKTheoryCovers S L) (b : BString S L) :
    T.bstringToBspin b ≫ T.bspin.toSelf = b.toSelf :=
  lift_toSelf _ _ _

end KTheory

section Cofiber

open SymmetricSpectrum.HomotopySetting SSet.SymmetricSpectrum

variable {D : Type u₁} [Category.{v₁} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {S : SymmetricSpectrum.HomotopySetting.{w} SSet.SymmetricSpectrum.{0}}
  {L : SSet.SymmetricSpectrum.{0} ⥤ D} [L.IsLocalization S.stableEquivalence]
  {e : S.susp ⋙ L ≅ L ⋙ shiftFunctor D (1 : ℤ)}

/-- Characterisation: `bu → ku → HZ` composes to zero.
Catalogue: ht-con-cofiber-sequence-bu-ku-hz-and-the-induced-cohomology-short-e. -/
theorem bu_comp_j (Q : KuCofiberSequence S L e) : Q.bu.toSelf ≫ Q.j = 0 :=
  comp_distTriang_mor_zero₁₂ _ Q.distinguished

/-- Characterisation: `ku → HZ → Σbu` composes to zero.
Catalogue: ht-con-cofiber-sequence-bu-ku-hz-and-the-induced-cohomology-short-e. -/
theorem j_comp_k (Q : KuCofiberSequence S L e) : Q.j ≫ Q.k = 0 :=
  comp_distTriang_mor_zero₂₃ _ Q.distinguished

/-- Characterisation: `bu` is 1-connected, `π₁ bu = 0`.
Catalogue: ht-con-cofiber-sequence-bu-ku-hz-and-the-induced-cohomology-short-e. -/
theorem bu_pi_one (Q : KuCofiberSequence S L e) :
    IsZero ((S.trueHomotopyLift L 1).obj Q.bu.cover) :=
  Q.bu.isConnectiveCover.1 1 (by norm_num)

end Cofiber

section EOne

open SteenrodAlgebra

/-- `-x = x` in the mod 2 Steenrod algebra (characteristic 2). -/
theorem neg_two (x : SteenrodAlgebra 2) : -x = x := by
  refine neg_eq_of_add_eq_zero_left ?_
  rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 from rfl, zero_smul]

/-- `β² = 0` (`Sq¹Sq¹ = 0`, the Adem relation `P¹P¹ = 2P²` at `p = 2`). -/
theorem bockstein_sq : bockstein 2 * bockstein 2 = 0 := by
  have h : bockstein 2 = power 2 1 := RingQuot.mkAlgHom_rel (ZMod 2) (AdemRel.bockstein_two rfl)
  rw [h]
  simp only [power, ← map_mul]
  rw [RingQuot.mkAlgHom_rel (ZMod 2) (AdemRel.adem_two 1 1 rfl one_pos (by norm_num))]
  simp only [Nat.reduceDiv, zero_add, Finset.range_one, tsub_self, zero_tsub, Nat.reduceAdd,
    Finset.sum_singleton, mul_zero, tsub_zero, Nat.choose_succ_self, Nat.cast_zero, zero_smul,
    map_zero]

/-- The Milnor primitives `Q₀ = Sq¹` and `Q₁ = [Sq², Sq¹]` commute. -/
theorem q0_commute_q1 : Commute (milnorPrimitive 2 0) (milnorPrimitive 2 1) := by
  show bockstein 2 * (powerGenerator 2 0 * bockstein 2 - bockstein 2 * powerGenerator 2 0) =
    (powerGenerator 2 0 * bockstein 2 - bockstein 2 * powerGenerator 2 0) * bockstein 2
  have h₁ : bockstein 2 * bockstein 2 * powerGenerator 2 0 = 0 := by rw [bockstein_sq, zero_mul]
  have h₂ : powerGenerator 2 0 * bockstein 2 * bockstein 2 = 0 := by
    rw [mul_assoc, bockstein_sq, mul_zero]
  simp only [mul_sub, sub_mul, ← mul_assoc, h₁, h₂, sub_zero, zero_sub, neg_two]

/-- Characterisation: `Q₁ = [Sq², Sq¹] ∈ E(1)`.
Catalogue: ht-def-e-1-the-exterior-subalgebra-on-the-first-two-milnor-primitiv. -/
theorem milnorPrimitive_one_mem_eOne : milnorPrimitive 2 1 ∈ eOne :=
  Algebra.subset_adjoin ⟨⟨1, by norm_num⟩, rfl⟩

/-- Characterisation: `E(1) ⊂ A(1)`.
Catalogue: ht-def-e-1-the-exterior-subalgebra-on-the-first-two-milnor-primitiv. -/
theorem eOne_le_aOne : eOne ≤ finiteSubalgebra 2 1 := by
  have h0 : milnorPrimitive 2 0 ∈ finiteSubalgebra 2 1 :=
    Algebra.subset_adjoin (Set.mem_insert _ _)
  have hg : powerGenerator 2 0 ∈ finiteSubalgebra 2 1 :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨0, rfl⟩)
  refine Algebra.adjoin_le ?_
  rintro _ ⟨i, rfl⟩
  fin_cases i
  exacts [h0, Subalgebra.sub_mem _ (Subalgebra.mul_mem _ hg h0) (Subalgebra.mul_mem _ h0 hg)]

/-- Characterisation: `E(1)` is commutative (unlike `A(1)`, where `Sq¹Sq² ≠ Sq²Sq¹`).
Catalogue: ht-def-e-1-the-exterior-subalgebra-on-the-first-two-milnor-primitiv. -/
theorem eOne_commute {x y : SteenrodAlgebra 2} (hx : x ∈ eOne) (hy : y ∈ eOne) : Commute x y := by
  have gen : ∀ a ∈ Set.range (fun i : Fin 2 => milnorPrimitive 2 i),
      ∀ b ∈ Set.range (fun i : Fin 2 => milnorPrimitive 2 i), Commute a b := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    fin_cases i <;> fin_cases j
    exacts [Commute.refl _, q0_commute_q1, q0_commute_q1.symm, Commute.refl _]
  exact Algebra.commute_of_mem_adjoin_of_forall_mem_commute hy fun b hb =>
    (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hx fun c hc => gen b hb c hc).symm

/-- `E(1)_* → 𝔽₂[ε]`, `ξ_{j+1} ↦ ε` and the other `ξᵢ ↦ 0`, for `j ≤ 1`. -/
noncomputable def evalEps (j : ℕ) (hj : j ≤ 1) : DualTwo.EOneDual →+* DualNumber (ZMod 2) :=
  Ideal.Quotient.lift _ (MvPolynomial.eval₂Hom (algebraMap (ZMod 2) _)
      fun n => if n = j then DualNumber.eps else 0) fun a ha =>
    RingHom.mem_ker.mp (Ideal.span_le.mpr (by
      rintro _ ⟨i, e, he, rfl⟩
      obtain ⟨k, hk⟩ : ∃ k, (i : ℕ) = k + 1 := ⟨(i : ℕ) - 1, (Nat.succ_pred_eq_of_pos i.pos).symm⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, map_pow]
      simp only [hk] at he ⊢
      simp only [DualTwo.xi, milnorXi, id, MvPolynomial.eval₂Hom_X']
      split_ifs with hkj
      · subst hkj
        rw [if_pos (by omega)] at he
        obtain rfl : e = 1 := by exact_mod_cast he.symm
        rw [pow_one, pow_two, DualNumber.eps_mul_eps]
      · exact zero_pow (pow_ne_zero _ two_ne_zero)) ha)

/-- `evalEps j` sends the class of `ξ_{j+1}` to `ε`. -/
theorem evalEps_xi (j : ℕ) (hj : j ≤ 1) :
    evalEps j hj (Ideal.Quotient.mk _ (MvPolynomial.X j)) = DualNumber.eps := by
  simp only [evalEps, Ideal.Quotient.lift_mk, MvPolynomial.eval₂Hom_X', ↓reduceIte]

/-- `ε ≠ 0` in the dual numbers over `𝔽₂`. -/
theorem eps_ne_zero : (DualNumber.eps : DualNumber (ZMod 2)) ≠ 0 := fun h => by
  have h' := congrArg TrivSqZeroExt.snd h
  simp only [DualNumber.snd_eps, TrivSqZeroExt.snd_zero, one_ne_zero] at h'

/-- Characterisation: `ξ₁² = 0` in `E(1)_*` (it is `ξ₁⁴` that vanishes in `A(1)_*`).
Catalogue: ht-def-e-1-the-exterior-subalgebra-on-the-first-two-milnor-primitiv. -/
theorem xi_one_sq : (Ideal.Quotient.mk _ (DualTwo.xi 1) : DualTwo.EOneDual) ^ 2 = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span ⟨1, 1, by simp, by simp⟩

/-- Non-degeneracy: `ξ₁ ≠ 0` in `E(1)_*`.
Catalogue: ht-def-e-1-the-exterior-subalgebra-on-the-first-two-milnor-primitiv. -/
theorem xi_one_ne_zero : (Ideal.Quotient.mk _ (DualTwo.xi 1) : DualTwo.EOneDual) ≠ 0 := fun h =>
  eps_ne_zero ((evalEps_xi 0 (by norm_num)).symm.trans ((congrArg (evalEps 0 _) h).trans
    (map_zero _)))

/-- Non-degeneracy: `ξ₂ ≠ 0` in `E(1)_*` (so `E(1)_* ≠ E(0)_*`).
Catalogue: ht-def-e-1-the-exterior-subalgebra-on-the-first-two-milnor-primitiv. -/
theorem xi_two_ne_zero : (Ideal.Quotient.mk _ (DualTwo.xi 2) : DualTwo.EOneDual) ≠ 0 := fun h =>
  eps_ne_zero ((evalEps_xi 1 le_rfl).symm.trans ((congrArg (evalEps 1 _) h).trans (map_zero _)))

end EOne

section G

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  {K : ConnectiveKTheory} {S : SymmetricSpectrum.HomotopySetting.{w} OrthogonalSpectrum.{0}}
  {γ : OrthogonalSpectrum.{0} ⥤ C} [γ.IsLocalization S.stableEquivalence]
  {sphereIso : γ.obj S.sphere ≅ 𝟙_ C} {suspIso : S.susp ⋙ γ ≅ γ ⋙ shiftFunctor C (1 : ℤ)} {H : C}
  {A : K.AdamsTower S γ sphereIso suspIso H}

/-- Degenerate: at `σ = 1` there is no `G_σ` as a fibre (the source sets `G₁ := ksp`).
Catalogue: ht-con-the-spectra-g-as-homotopy-fibers-of-ku-hz. -/
theorem isEmpty_gSpectrum_one : IsEmpty (A.GSpectrum 1) :=
  ⟨fun G => by have := G.two_le; omega⟩

/-- Characterisation: `G_σ → ku_σ → Σ²HZ` composes to zero.
Catalogue: ht-con-the-spectra-g-as-homotopy-fibers-of-ku-hz. -/
theorem ι_comp_ψ {σ : ℕ} (G : A.GSpectrum σ) : G.ι ≫ G.ψ = 0 :=
  comp_distTriang_mor_zero₁₂ _ G.distinguished

/-- Characterisation: `π₂(G_σ) → π₂(ku_σ)` is zero, since `π₂(ψ_σ)` is injective.
Catalogue: ht-con-the-spectra-g-as-homotopy-fibers-of-ku-hz. -/
theorem pi_two_ι {σ : ℕ} (G : A.GSpectrum σ) (f : (𝟙_ C)⟦(2 : ℤ)⟧ ⟶ G.obj) : f ≫ G.ι = 0 :=
  G.bijective_π₂.1 (by simp only [Category.assoc, ι_comp_ψ, comp_zero, zero_comp])

end G

noncomputable section Degenerate

open SymmetricSpectrum SSet.SymmetricSpectrum ZeroObject CartesianMonoidalCategory

/-- The zero symmetric spectrum, the point `∗` in every level. -/
def zeroSpectrum : SSet.SymmetricSpectrum.{0} where
  X _ := 𝟙_ SSet
  base _ := 𝟙 _
  act _ := 1
  act_base _ _ := rfl
  σ _ := toUnit _
  σ_base _ := toUnit_unique _ _
  σ_boundary _ := toUnit_unique _ _
  equivariant _ _ _ _ _ _ _ := rfl

/-- The map `0 → E`, the basepoints. -/
def fromZero (E : SSet.SymmetricSpectrum.{0}) : zeroSpectrum ⟶ E where
  app n := E.base n
  base _ := Category.id_comp _
  act n γ := (E.act_base n γ).symm
  σ n := (E.σ_base n).symm

/-- The map `E → 0`. -/
def toZero (E : SSet.SymmetricSpectrum.{0}) : E ⟶ zeroSpectrum where
  app _ := toUnit _
  base _ := toUnit_unique _ _
  act _ _ := toUnit_unique _ _
  σ _ := toUnit_unique _ _

/-- `fromZero E` is the only map `0 → E`. -/
theorem fromZero_unique {E : SSet.SymmetricSpectrum.{0}} (f : zeroSpectrum ⟶ E) :
    f = fromZero E :=
  SSet.SymmetricSpectrum.Hom.ext (funext fun n =>
    show f.app n = E.base n from (Category.id_comp (f.app n)).symm.trans (f.base n))

/-- `toZero E` is the only map `E → 0`. -/
theorem toZero_unique {E : SSet.SymmetricSpectrum.{0}} (f : E ⟶ zeroSpectrum) : f = toZero E :=
  SSet.SymmetricSpectrum.Hom.ext (funext fun _ => toUnit_unique _ _)

/-- The trivial group `0`. -/
abbrev pt : AddCommGrpCat.{0} := AddCommGrpCat.of PUnit

/-- Every four-arrow sequence `0 → 0 → 0 → 0 → 0` of trivial groups is exact. -/
theorem exact_pt (a : pt ⟶ pt) (b : pt ⟶ pt) (c : pt ⟶ pt) (d : pt ⟶ pt) :
    (ComposableArrows.mk₄ a b c d).Exact := by
  have h₂ : ∀ (a b : pt ⟶ pt), (ComposableArrows.mk₂ a b).Exact := fun a b =>
    ComposableArrows.exact₂_mk _ (AddCommGrpCat.ext fun _ => rfl)
      ((ShortComplex.ab_exact_iff _).2 fun _ _ => ⟨0, rfl⟩)
  exact ComposableArrows.exact_of_δ₀ (h₂ a b) (ComposableArrows.exact_of_δ₀ (h₂ b c) (h₂ c d))

/-- Degenerate: the homotopy setting on `Sp_sS` in which every map is a stable equivalence, all
naive groups are `0`, `Q`, `S¹ ∧ −`, `Ω` are the identity, and `F_m Sⁿ`, `𝕊`, fibres and cones
are the zero spectrum. -/
def trivialSetting : HomotopySetting.{0} SSet.SymmetricSpectrum.{0} where
  naive _ := (Functor.const _).obj pt
  stableEquivalence := ⊤
  IsOmegaSpectrum _ := True
  hasTwoOutOfThreeProperty := inferInstance
  stableEquivalence_of_isIso_naive _ _ := trivial
  Q := 𝟭 _
  η := 𝟙 _
  isOmegaSpectrum_Q _ := trivial
  stableEquivalence_η _ := trivial
  stableEquivalence_Q _ _ := trivial
  isIso_naive _ _ _ _ _ _ _ := (inferInstance : IsIso (𝟙 pt))
  susp := 𝟭 _
  loop := 𝟭 _
  adj := Adjunction.id
  stableEquivalence_susp _ _ := trivial
  stableEquivalence_loop _ _ := trivial
  stableEquivalence_unit _ := trivial
  isOmegaSpectrum_loop _ := trivial
  naiveSusp _ := { app := fun _ => 𝟙 pt }
  naiveLoop _ := Iso.refl _
  naiveSusp_comp_naiveLoop_inv_app _ _ := AddCommGrpCat.ext fun _ => rfl
  free _ _ := zeroSpectrum
  freeClass _ _ _ _ := (0 : PUnit)
  freeClass_comp _ _ _ _ _ _ := rfl
  freeClass_surjective _ _ X _ _ := ⟨fromZero X, rfl⟩
  sphere := zeroSpectrum
  sphereIso := Iso.refl _
  fiber := (Functor.const _).obj zeroSpectrum
  fiberIncl := { app := fun f => toZero f.right, naturality := fun _ _ _ =>
    (toZero_unique _).trans (toZero_unique _).symm }
  fiberProj := { app := fun f => fromZero f.left, naturality := fun _ _ _ =>
    (fromZero_unique _).trans (fromZero_unique _).symm }
  exact_naive_fiber _ _ _ _ := exact_pt _ _ _ _
  stableEquivalence_fiber_map _ _ _ := trivial
  isOmegaSpectrum_fiber _ _ := trivial
  cone := (Functor.const _).obj zeroSpectrum
  coneIncl := { app := fun f => toZero f.right, naturality := fun _ _ _ =>
    (toZero_unique _).trans (toZero_unique _).symm }
  coneProj := { app := fun f => fromZero f.left, naturality := fun _ _ _ =>
    (fromZero_unique _).trans (fromZero_unique _).symm }
  exact_naive_cone _ _ _ _ := exact_pt _ _ _ _
  stableEquivalence_cone_map _ _ _ := trivial
  fiberToLoopCone := 𝟙 _
  stableEquivalence_fiberToLoopCone _ := trivial
  map_fiberIncl_comp_fiberToLoopCone _ _ := AddCommGrpCat.ext fun _ => rfl
  map_fiberToLoopCone_comp_loop_map_coneProj _ _ := AddCommGrpCat.ext fun _ => rfl

/-- The homotopy category of complexes of modules over the zero ring, a pretriangulated
category in which every object is zero. -/
abbrev ZeroTri : Type 1 := HomotopyCategory (ModuleCat.{0} PUnit.{1}) (ComplexShape.up ℤ)

/-- Every module over the zero ring is a subsingleton. -/
instance (M : ModuleCat.{0} PUnit.{1}) : Subsingleton M := Module.subsingleton PUnit.{1} M

/-- In `ZeroTri` there is at most one morphism between any two objects. -/
instance (x y : ZeroTri) : Subsingleton (x ⟶ y) := ⟨fun f g => by
  obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective (X := x.as) (Y := y.as) f
  obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective (X := x.as) (Y := y.as) g
  congr 1
  ext i m
  exact Subsingleton.elim _ _⟩

/-- The iso between any two objects of `ZeroTri`. -/
def zeroTriIso (x y : ZeroTri) : x ≅ y := ⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- The constant functor `Sp_sS → ZeroTri` at `0`. -/
def zeroFunctor : SSet.SymmetricSpectrum.{0} ⥤ ZeroTri := (Functor.const _).obj 0

/-- The class of all maps of `Sp_sS`. -/
abbrev allMaps : MorphismProperty SSet.SymmetricSpectrum.{0} := ⊤

/-- In the localization at all maps, `Q X → Q 0 → Q X` is the identity. -/
theorem Q_toZero_fromZero (X : SSet.SymmetricSpectrum.{0}) :
    allMaps.Q.map (toZero X) ≫ allMaps.Q.map (fromZero X) = 𝟙 _ := by
  have : IsIso (allMaps.Q.map (toZero X)) := Localization.inverts allMaps.Q allMaps _ trivial
  have h : allMaps.Q.map (fromZero X) ≫ allMaps.Q.map (toZero X) = 𝟙 _ := by
    rw [← Functor.map_comp, toZero_unique (fromZero X ≫ toZero X), ← toZero_unique (𝟙 _),
      CategoryTheory.Functor.map_id]
  rw [IsIso.eq_inv_of_inv_hom_id h, IsIso.hom_inv_id]

instance (E : Type*) [Category E] (e : E) :
    Localization.Lifting allMaps.Q allMaps ((Functor.const _).obj e) ((Functor.const _).obj e) :=
  ⟨NatIso.ofComponents fun _ => Iso.refl _⟩

/-- `Q 0` in the localization. -/
abbrev qZero : allMaps.Localization := allMaps.Q.obj zeroSpectrum

/-- `Q X → Q 0`, natural on the localization. -/
def toQZero : 𝟭 allMaps.Localization ⟶ (Functor.const _).obj qZero :=
  Localization.liftNatTrans allMaps.Q allMaps allMaps.Q
    ((Functor.const SSet.SymmetricSpectrum.{0}).obj qZero) _ _
    { app := fun X => allMaps.Q.map (toZero X)
      naturality := fun _ _ f => by
        exact ((allMaps.Q.map_comp _ _).symm.trans (congrArg allMaps.Q.map (toZero_unique _))).trans
          (Category.comp_id _).symm }

/-- `Q 0 → Q X`, natural on the localization. -/
def fromQZero : (Functor.const _).obj qZero ⟶ 𝟭 allMaps.Localization :=
  Localization.liftNatTrans allMaps.Q allMaps
    ((Functor.const SSet.SymmetricSpectrum.{0}).obj qZero) allMaps.Q _ _
    { app := fun X => allMaps.Q.map (fromZero X)
      naturality := fun _ _ f => by
        exact (Category.id_comp _).trans ((congrArg allMaps.Q.map (fromZero_unique _)).symm.trans
          (allMaps.Q.map_comp _ _)) }

/-- The localization of `Sp_sS` at all maps is equivalent to `ZeroTri`. -/
def allMapsEquiv : allMaps.Localization ≌ ZeroTri :=
  CategoryTheory.Equivalence.mk ((Functor.const _).obj 0) ((Functor.const _).obj qZero)
    { hom := toQZero
      inv := fromQZero
      hom_inv_id := Localization.natTrans_ext allMaps.Q allMaps fun X => by
        simp only [Functor.id_obj, toQZero, fromQZero, NatTrans.comp_app, Functor.comp_obj,
          Functor.const_obj_obj, Localization.liftNatTrans_app, Localization.Lifting.id_iso,
          Functor.rightUnitor_hom_app, Category.id_comp, Functor.rightUnitor_inv_app,
          Category.comp_id, Category.assoc, Iso.inv_hom_id_app_assoc, Q_toZero_fromZero,
          NatTrans.id_app]
      inv_hom_id := Localization.natTrans_ext allMaps.Q allMaps fun X => by
        simp only [toQZero, fromQZero, NatTrans.comp_app, Localization.liftNatTrans_app,
          Category.assoc, Functor.id_obj, Functor.const_obj_obj, NatTrans.id_app]
        rw [Iso.inv_hom_id_app_assoc, ← CategoryTheory.Functor.map_comp_assoc,
          show fromZero X ≫ toZero X = 𝟙 _ from (toZero_unique _).trans (toZero_unique _).symm,
          CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_app]
        rfl }
    (NatIso.ofComponents (fun _ => zeroTriIso _ _) fun _ => Subsingleton.elim _ _)

instance : zeroFunctor.IsLocalization trivialSetting.stableEquivalence :=
  Functor.IsLocalization.of_equivalence_target allMaps.Q allMaps zeroFunctor allMapsEquiv
    (NatIso.ofComponents (fun _ => zeroTriIso _ _) fun _ => Subsingleton.elim _ _)

open HomotopySetting in
/-- In the trivial setting every true homotopy group of every object of `ZeroTri` is `0`. -/
theorem isZero_trueHomotopyLift (k : ℤ) (X : ZeroTri) :
    IsZero ((trivialSetting.trueHomotopyLift zeroFunctor k).obj X) :=
  IsZero.of_iso (AddCommGrpCat.isZero_of_subsingleton pt)
    ((trivialSetting.trueHomotopyLift zeroFunctor k).mapIso (zeroTriIso X (zeroFunctor.obj
      zeroSpectrum)) ≪≫ (Localization.Lifting.iso zeroFunctor trivialSetting.stableEquivalence
        (trivialSetting.trueHomotopy k) (trivialSetting.trueHomotopyLift zeroFunctor k)).app _)

open HomotopySetting in
/-- In the trivial setting every `X` is its own `(n-1)`-connected cover. -/
def trivialCover (n : ℤ) (X : ZeroTri) : trivialSetting.ConnectedCover zeroFunctor n X :=
  ⟨X, 𝟙 X, fun k _ => isZero_trueHomotopyLift k X,
    fun _ _ => ⟨fun _ _ _ => Subsingleton.elim _ _, fun g => ⟨g, Subsingleton.elim _ _⟩⟩⟩

open HomotopySetting in
/-- Degenerate: the covers `bo`, `bso`, `bspin` in the trivial setting (every map a stable
equivalence, `SHC` replaced by the zero category `ZeroTri`), each `ko` itself. -/
def degenerateRealKTheoryCovers : RealKTheoryCovers trivialSetting zeroFunctor :=
  ⟨trivialCover 1 _, trivialCover 2 _, trivialCover 4 _⟩

/-- `S¹ ∧ −` and `[1]` agree on the zero category. -/
def zeroSuspIso : trivialSetting.susp ⋙ zeroFunctor ≅ zeroFunctor ⋙ shiftFunctor ZeroTri (1 : ℤ) :=
  NatIso.ofComponents (fun _ => zeroTriIso _ _) fun _ => Subsingleton.elim _ _

open HomotopySetting in
/-- Degenerate: `bu → ku → HZ → Σbu` in the trivial setting, where every object is zero: `bu = ku`
and the triangle is the contractible one. -/
def degenerateKuCofiberSequence : KuCofiberSequence trivialSetting zeroFunctor zeroSuspIso where
  bu := trivialCover 2 _
  j := 0
  k := 0
  distinguished := isomorphic_distinguished _ (contractible_distinguished _) _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (zeroTriIso _ _) (Subsingleton.elim _ _)
      (Subsingleton.elim _ _) (Subsingleton.elim _ _))

end Degenerate

end CohomologySanity
