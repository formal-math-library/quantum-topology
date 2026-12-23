import Canon.AlgebraicGeometry.AffineGrassmannian.DeterminantLine
import Mathlib.Algebra.Category.ModuleCat.Basic

open CategoryTheory

namespace DeterminantLineSanity

open AlgebraicGeometry.BeilinsonDrinfeldGrassmannian

/-- A test datum on `ℤ` in `Type`, all pullbacks the identity: `Δ^*`-isomorphism `x ↦ x + 2`,
factorization isomorphism `x ↦ x + 3`. -/
def shiftLine : FactorizationLineBundle (𝟭 Type) (𝟭 Type) (𝟭 Type) where
  lineX := ℤ
  lineXX := ℤ
  diagIso := (Equiv.addRight (2 : ℤ)).toIso
  offDiagIso := (Equiv.addRight (3 : ℤ)).toIso

/-- The identity `f_ρ^*` (for `ρ = id`), with identity compatibilities. -/
def idData : FactorizationLineBundle.PullbackData (𝟭 Type) (𝟭 Type) (𝟭 Type) (𝟭 Type) (𝟭 Type)
    (𝟭 Type) where
  f₁ := 𝟭 Type
  f₂ := 𝟭 Type
  f₂' := 𝟭 Type
  diagComm := Iso.refl _
  restrComm := Iso.refl _
  boxSqComm := Iso.refl _

/-- The translation `x ↦ x + 1`, a non-identity automorphism of `shiftLine` (it commutes with
both shifts). -/
def shiftAut : FactorizationLineBundle.Hom shiftLine shiftLine where
  homX := (Equiv.addRight (1 : ℤ)).toIso.hom
  homXX := (Equiv.addRight (1 : ℤ)).toIso.hom
  diag_comm := by
    ext (x : ℤ)
    change (x + 1) + 2 = (x + 2) + 1
    ring
  offDiag_comm := by
    ext (x : ℤ)
    change (x + 1) + 3 = (x + 3) + 1
    ring

/-- The pulled-back `Δ^* f^* L_{X²} ≅ f^* L_X` is the pullback of the given one (`0 ↦ 2`).
Catalogue: rt-con-line-bundles-gr-g-x-i-representation-via-pullback-determinan. -/
theorem pullback_diagIso_shift :
    (FactorizationLineBundle.pullback idData shiftLine).diagIso.hom (0 : ℤ) = (2 : ℤ) := rfl

/-- The pulled-back factorization isomorphism is the pullback of the given one (`0 ↦ 3`).
Catalogue: rt-con-line-bundles-gr-g-x-i-representation-via-pullback-determinan. -/
theorem pullback_offDiagIso_shift :
    (FactorizationLineBundle.pullback idData shiftLine).offDiagIso.hom (0 : ℤ) = (3 : ℤ) := rfl

/-- Multiplication by a unit `c`, a natural automorphism of the identity of `ℚ`-modules. -/
def scaleIso (c : ℚˣ) : 𝟭 (ModuleCat.{0} ℚ) ⋙ 𝟭 _ ≅ 𝟭 _ ⋙ 𝟭 _ :=
  NatIso.ofComponents (fun _ => (LinearEquiv.smulOfUnit c).toModuleIso) fun f => by
    ext x
    change (c : ℚ) • f.hom x = f.hom ((c : ℚ) • x)
    exact (map_smul _ _ _).symm

/-- A pullback datum on `ℚ`-modules, all functors the identity, whose compatibility with `Δ^*`
is multiplication by `2` (not the identity). -/
def scaleData : FactorizationLineBundle.PullbackData (𝟭 (ModuleCat.{0} ℚ)) (𝟭 (ModuleCat.{0} ℚ))
    (𝟭 (ModuleCat.{0} ℚ)) (𝟭 (ModuleCat.{0} ℚ)) (𝟭 (ModuleCat.{0} ℚ)) (𝟭 (ModuleCat.{0} ℚ)) where
  f₁ := 𝟭 _
  f₂ := 𝟭 _
  f₂' := 𝟭 _
  diagComm := scaleIso (Units.mk0 2 two_ne_zero)
  restrComm := Iso.refl _
  boxSqComm := Iso.refl _

/-- A test datum on `ℚ`: `Δ^*`-isomorphism `x ↦ 3x`, factorization isomorphism the identity. -/
def scaleLine : FactorizationLineBundle (𝟭 (ModuleCat.{0} ℚ)) (𝟭 (ModuleCat.{0} ℚ))
    (𝟭 (ModuleCat.{0} ℚ)) where
  lineX := ModuleCat.of ℚ ℚ
  lineXX := ModuleCat.of ℚ ℚ
  diagIso := (LinearEquiv.smulOfUnit (Units.mk0 (3 : ℚ) three_ne_zero)).toModuleIso
  offDiagIso := Iso.refl _

/-- Along a pullback datum with `Δ^* f^* ≅ f^* Δ^*` multiplication by `2`, the pulled-back
`Δ^* f^* L_{X²} ≅ f^* L_X` is the inverse compatibility followed by `f^*` of the given one:
`1 ↦ 3/2` (not `6`, nor `3`).
Catalogue: rt-con-line-bundles-gr-g-x-i-representation-via-pullback-determinan. -/
theorem pullback_diagIso_scale :
    (FactorizationLineBundle.pullback scaleData scaleLine).diagIso.hom.hom (1 : ℚ) =
      (3 / 2 : ℚ) := by
  change (3 : ℚ) • ((2 : ℚ)⁻¹ • (1 : ℚ)) = 3 / 2
  norm_num

/-- Non-instance: with `j^*` constant at `∅` and `L ↦ c^*(L ⊠ L)` constant at a point, there is no
factorization line bundle (no isomorphism `∅ ≅ pt`).
Catalogue: rt-con-line-bundles-gr-g-x-i-representation-via-pullback-determinan. -/
theorem isEmpty_factorizationLineBundle :
    IsEmpty (FactorizationLineBundle (𝟭 (Type)) ((Functor.const (Type)).obj PEmpty)
      ((Functor.const (Type)).obj PUnit)) :=
  ⟨fun L => (L.offDiagIso.inv PUnit.unit : PEmpty).elim⟩

/-- Non-instance: `(𝟙, x ↦ x + 1)` on `shiftLine` is not a morphism of factorization line bundles,
since it breaks the square with `Δ^* L_{X²} ≅ L_X` (`0 ↦ 3` one way, `0 ↦ 2` the other).
Catalogue: rt-con-line-bundles-gr-g-x-i-representation-via-pullback-determinan. -/
theorem not_exists_hom_id_shift :
    ¬ ∃ f : shiftLine ⟶ shiftLine,
      f.homX = 𝟙 (ℤ : Type) ∧ f.homXX = (Equiv.addRight (1 : ℤ)).toIso.hom := by
  rintro ⟨f, hX, hXX⟩
  have h := ConcreteCategory.congr_hom f.diag_comm (0 : ℤ)
  rw [hX, hXX] at h
  change ((0 : ℤ) + 1) + 2 = 0 + 2 at h
  omega

section Functoriality

variable {D₁ D₂ D₂' C₁ C₂ C₂' E₁ E₂ E₂' : Type*} [Category D₁] [Category D₂] [Category D₂']
  [Category C₁] [Category C₂] [Category C₂'] [Category E₁] [Category E₂] [Category E₂']
  {diagD : D₂ ⥤ D₁} {restrD : D₂ ⥤ D₂'} {boxSqD : D₁ ⥤ D₂'}
  {diagC : C₂ ⥤ C₁} {restrC : C₂ ⥤ C₂'} {boxSqC : C₁ ⥤ C₂'}
  {diagE : E₂ ⥤ E₁} {restrE : E₂ ⥤ E₂'} {boxSqE : E₁ ⥤ E₂'}

/-- Functoriality along `G → H → GL_n`: the pullback along a composite datum is the iterated
pullback, with identity components compatible with both isomorphisms.
Catalogue: rt-con-line-bundles-gr-g-x-i-representation-via-pullback-determinan. -/
theorem nonempty_pullback_comp_iso
    (φ : FactorizationLineBundle.PullbackData diagD restrD boxSqD diagC restrC boxSqC)
    (ψ : FactorizationLineBundle.PullbackData diagC restrC boxSqC diagE restrE boxSqE)
    (L : FactorizationLineBundle diagD restrD boxSqD) :
    Nonempty (FactorizationLineBundle.pullback (φ.comp ψ) L ≅
      FactorizationLineBundle.pullback ψ (FactorizationLineBundle.pullback φ L)) :=
  ⟨{ hom := { homX := 𝟙 _, homXX := 𝟙 _
              diag_comm := by
                simp [FactorizationLineBundle.pullback, FactorizationLineBundle.PullbackData.comp]
              offDiag_comm := by
                simp [FactorizationLineBundle.pullback, FactorizationLineBundle.PullbackData.comp] }
     inv := { homX := 𝟙 _, homXX := 𝟙 _
              diag_comm := by
                simp [FactorizationLineBundle.pullback, FactorizationLineBundle.PullbackData.comp]
              offDiag_comm := by
                simp [FactorizationLineBundle.pullback, FactorizationLineBundle.PullbackData.comp] }
     hom_inv_id := FactorizationLineBundle.hom_ext (Category.comp_id _) (Category.comp_id _)
     inv_hom_id := FactorizationLineBundle.hom_ext (Category.comp_id _) (Category.comp_id _) }⟩

/-- Pullback along the identity datum is the identity, with identity components.
Catalogue: rt-con-line-bundles-gr-g-x-i-representation-via-pullback-determinan. -/
theorem nonempty_pullback_id_iso (L : FactorizationLineBundle diagC restrC boxSqC) :
    Nonempty (FactorizationLineBundle.pullback
      (FactorizationLineBundle.PullbackData.id diagC restrC boxSqC) L ≅ L) :=
  ⟨{ hom := { homX := 𝟙 _, homXX := 𝟙 _
              diag_comm := by
                simp [FactorizationLineBundle.pullback, FactorizationLineBundle.PullbackData.id]
              offDiag_comm := by
                simp [FactorizationLineBundle.pullback, FactorizationLineBundle.PullbackData.id] }
     inv := { homX := 𝟙 _, homXX := 𝟙 _
              diag_comm := by
                simp [FactorizationLineBundle.pullback, FactorizationLineBundle.PullbackData.id]
              offDiag_comm := by
                simp [FactorizationLineBundle.pullback, FactorizationLineBundle.PullbackData.id] }
     hom_inv_id := FactorizationLineBundle.hom_ext (Category.comp_id _) (Category.comp_id _)
     inv_hom_id := FactorizationLineBundle.hom_ext (Category.comp_id _) (Category.comp_id _) }⟩

end Functoriality

/-- Multiplication `ℤ × ℤ → ℤ` is a perfect pairing. -/
instance : (LinearMap.mul ℤ ℤ).IsPerfPair :=
  .mk ⟨fun a b h => by simpa using LinearMap.congr_fun h 1,
      fun f => ⟨f 1, LinearMap.ext_ring (by simp)⟩⟩
    ⟨fun a b h => by simpa using LinearMap.congr_fun h 1,
      fun f => ⟨f 1, LinearMap.ext_ring (by simp)⟩⟩

/-- The roots `±2` of `SL₂` on the weight lattice `ℤ`. -/
def sl2Root : Fin 2 ↪ ℤ := ⟨![2, -2], by intro a b h; fin_cases a <;> fin_cases b <;> simp_all⟩

/-- The coroots `±1` of `SL₂` on the coweight lattice `ℤ`. -/
def sl2Coroot : Fin 2 ↪ ℤ := ⟨![1, -1], by intro a b h; fin_cases a <;> fin_cases b <;> simp_all⟩

/-- The roots of `SL₂` as a vector. -/
@[simp] lemma sl2Root_apply (i : Fin 2) : sl2Root i = ![2, -2] i := rfl

/-- The coroots of `SL₂` as a vector. -/
@[simp] lemma sl2Coroot_apply (i : Fin 2) : sl2Coroot i = ![1, -1] i := rfl

/-- The root datum of `SL₂`: `X = Y = ℤ`, roots `±2`, coroots `±1`. -/
def sl2 : RootDatum (Fin 2) ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  root := sl2Root
  coroot := sl2Coroot
  root_coroot_two i := by fin_cases i <;> simp
  reflectionPerm _ := Equiv.swap 0 1
  reflectionPerm_root i j := by
    fin_cases i <;> fin_cases j <;> simp
  reflectionPerm_coroot i j := by
    fin_cases i <;> fin_cases j <;> simp

/-- Weight multiplicities `c` on the weights in `s`, `0` elsewhere. -/
def uniformMult (s : Finset ℤ) (c : ℕ) (μ : ℤ) : ℕ := if μ ∈ s then c else 0

/-- The `SL₂` sum at either coroot, for weight spaces `ℚ^{m μ}` supported in `s`. -/
lemma finsum_sl2 (s : Finset ℤ) (c : ℕ) (i : Fin 2) :
    ∑ᶠ μ, (Module.finrank ℚ (Fin (uniformMult s c μ) → ℚ) : ℤ) *
      sl2.toLinearMap μ (sl2.coroot i) ^ 2 = ∑ μ ∈ s, (uniformMult s c μ : ℤ) * μ ^ 2 := by
  rw [finsum_eq_sum_of_support_subset _ (s := s) ?_]
  · refine Finset.sum_congr rfl fun μ _ => ?_
    fin_cases i <;> simp [sl2]
  · intro μ hμ
    by_contra h
    refine (Function.mem_support.mp hμ) ?_
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, uniformMult,
      if_neg (show μ ∉ s by simpa using h)]
    simp

/-- The standard representation of `SL₂` (weights `±1`) has Dynkin index `1`.
Catalogue: rt-def-dynkin-index. -/
theorem dynkinIndex_sl2_standard :
    RootPairing.dynkinIndex sl2 ℚ (fun μ => Fin (uniformMult {1, -1} 1 μ) → ℚ) = 1 := by
  unfold RootPairing.dynkinIndex
  simp_rw [finsum_sl2, ciInf_const]
  decide

/-- The adjoint representation of `SL₂` (weights `2, 0, -2`) has Dynkin index `4 = 2h^∨`.
Catalogue: rt-def-dynkin-index. -/
theorem dynkinIndex_sl2_adjoint :
    RootPairing.dynkinIndex sl2 ℚ (fun μ => Fin (uniformMult {2, 0, -2} 1 μ) → ℚ) = 4 := by
  unfold RootPairing.dynkinIndex
  simp_rw [finsum_sl2, ciInf_const]
  decide

/-- The trivial representation (weight `0`) has Dynkin index `0`.
Catalogue: rt-def-dynkin-index. -/
theorem dynkinIndex_sl2_trivial :
    RootPairing.dynkinIndex sl2 ℚ (fun μ => Fin (uniformMult {0} 1 μ) → ℚ) = 0 := by
  unfold RootPairing.dynkinIndex
  simp_rw [finsum_sl2, ciInf_const]
  decide

/-- `std ⊕ std` (weights `±1`, each twice) has Dynkin index `2`: multiplicities count.
Catalogue: rt-def-dynkin-index. -/
theorem dynkinIndex_sl2_standard_sq :
    RootPairing.dynkinIndex sl2 ℚ (fun μ => Fin (uniformMult {1, -1} 2 μ) → ℚ) = 2 := by
  unfold RootPairing.dynkinIndex
  simp_rw [finsum_sl2, ciInf_const]
  decide

/-- The pairing `X^*(T) × X_*(T) → ℤ` of `Sp₄`: the dot product on `ℤ²`. -/
def sp4Pairing : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun x y => x 0 * y 0 + x 1 * y 1)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- The dot product on `ℤ²` is a perfect pairing. -/
instance : sp4Pairing.IsPerfPair := by
  refine .of_bijective _ ⟨fun x y h => ?_, fun f => ⟨![f (Pi.single 0 1), f (Pi.single 1 1)], ?_⟩⟩
  · have h0 := LinearMap.congr_fun h (Pi.single 0 1)
    have h1 := LinearMap.congr_fun h (Pi.single 1 1)
    simp [sp4Pairing] at h0 h1
    funext i; fin_cases i <;> simpa
  · refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
    fin_cases i <;> simp [sp4Pairing]

/-- The roots of `C₂`: `±2εᵢ` (long) and `±(ε₁ - ε₂)`, `±(ε₁ + ε₂)` (short). -/
def c2Root : Fin 8 ↪ (Fin 2 → ℤ) :=
  ⟨![![2, 0], ![-2, 0], ![0, 2], ![0, -2], ![1, -1], ![-1, 1], ![1, 1], ![-1, -1]], by decide⟩

/-- The coroots of `C₂`: `±εᵢ^*` (the short coroots, of the long roots), `±(ε₁^* ∓ ε₂^*)`. -/
def c2Coroot : Fin 8 ↪ (Fin 2 → ℤ) :=
  ⟨![![1, 0], ![-1, 0], ![0, 1], ![0, -1], ![1, -1], ![-1, 1], ![1, 1], ![-1, -1]], by decide⟩

/-- The reflection `s_i` of `C₂` on the indices of the roots. -/
def c2PermFun : Fin 8 → Fin 8 → Fin 8 :=
  ![![1, 0, 2, 3, 7, 6, 5, 4], ![1, 0, 2, 3, 7, 6, 5, 4], ![0, 1, 3, 2, 6, 7, 4, 5],
    ![0, 1, 3, 2, 6, 7, 4, 5], ![2, 3, 0, 1, 5, 4, 6, 7], ![2, 3, 0, 1, 5, 4, 6, 7],
    ![3, 2, 1, 0, 4, 5, 7, 6], ![3, 2, 1, 0, 4, 5, 7, 6]]

/-- Each reflection of `C₂` is an involution on the indices of the roots. -/
lemma c2PermFun_involutive : ∀ i j, c2PermFun i (c2PermFun i j) = j := by decide

/-- The root datum of `Sp₄` (type `C₂`): `X^*(T) = X_*(T) = ℤ²`. -/
def sp4 : RootDatum (Fin 8) (Fin 2 → ℤ) (Fin 2 → ℤ) where
  toLinearMap := sp4Pairing
  root := c2Root
  coroot := c2Coroot
  root_coroot_two i := by revert i; decide
  reflectionPerm i := Function.Involutive.toPerm (c2PermFun i) (c2PermFun_involutive i)
  reflectionPerm_root i j := by revert i j; decide
  reflectionPerm_coroot i j := by revert i j; decide

/-- The weights `±ε₁, ±ε₂` of the standard representation of `Sp₄`. -/
def sp4StdWeights : Finset (Fin 2 → ℤ) := {![1, 0], ![-1, 0], ![0, 1], ![0, -1]}

/-- The weight multiplicities of the standard representation of `Sp₄`. -/
def sp4StdMult (μ : Fin 2 → ℤ) : ℕ := if μ ∈ sp4StdWeights then 1 else 0

/-- The `Sp₄` sums of the standard representation at the eight coroots: `2` at the short coroots
`±εᵢ^*`, `4` at the long ones. -/
lemma finsum_sp4_standard (i : Fin 8) :
    ∑ᶠ μ, (Module.finrank ℚ (Fin (sp4StdMult μ) → ℚ) : ℤ) *
      sp4.toLinearMap μ (sp4.coroot i) ^ 2 = ![2, 2, 2, 2, 4, 4, 4, 4] i := by
  rw [finsum_eq_sum_of_support_subset _ (s := sp4StdWeights) ?_]
  · simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    fin_cases i <;> rfl
  · intro μ hμ
    by_contra h
    refine (Function.mem_support.mp hμ) ?_
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, sp4StdMult,
      if_neg (show μ ∉ sp4StdWeights by simpa using h)]
    simp

/-- Test (Zhu, Remark 2.4.3: `d = 1` for the standard representation of `Sp_{2n}`): the
standard representation of `Sp₄` (weights `±ε₁, ±ε₂`) has Dynkin index `1`. The sums at the
coroots are `2` and `4`: the minimum gives `1`, the maximum would give `2`.
Catalogue: rt-def-dynkin-index. -/
theorem dynkinIndex_sp4_standard :
    RootPairing.dynkinIndex sp4 ℚ (fun μ => Fin (sp4StdMult μ) → ℚ) = 1 := by
  unfold RootPairing.dynkinIndex
  simp_rw [finsum_sp4_standard]
  have : (⨅ i, (![2, 2, 2, 2, 4, 4, 4, 4] : Fin 8 → ℤ) i) = 2 :=
    le_antisymm (ciInf_le (Set.finite_range _).bddBelow 0)
      (le_ciInf fun i => by fin_cases i <;> decide)
  rw [this]
  rfl

open LinearMap.BilinForm

section
variable {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W] (B : LinearMap.BilinForm R W)

/-- On the trivial torsor `F = SO(W)`, every `w ∈ W` is the value at `1` of a section of `W_F`,
the orbit map `g ↦ g w`.
Catalogue: rt-con-rank-n-bundle-wf-associated-son-torsor-f-canonical-determina. -/
theorem exists_section_trivialTorsor (w : W) :
    ∃ s ∈ associatedModule B (specialOrthogonalGroup B), s 1 = w :=
  ⟨fun g => (g : W ≃ₗ[R] W) w, fun _ _ => rfl, rfl⟩

/-- On a torsor, a section of `W_F` is determined by its value at any point.
Catalogue: rt-con-rank-n-bundle-wf-associated-son-torsor-f-canonical-determina. -/
theorem associatedEval_injective (F : Type*) [MulAction (specialOrthogonalGroup B) F]
    [MulAction.IsPretransitive (specialOrthogonalGroup B) F] (f : F) :
    Function.Injective (associatedEval B F f) := by
  intro s t h
  have h' : s.1 f = t.1 f := h
  refine Subtype.ext (funext fun f' => ?_)
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (specialOrthogonalGroup B) f f'
  rw [s.2 g f, t.2 g f, h']

/-- On a torsor, `(s, t)_F = B(s(f), t(f))` at every point `f`: the form does not depend on the
point (`SO(W)` preserves `B`).
Catalogue: rt-con-rank-n-bundle-wf-associated-son-torsor-f-canonical-determina. -/
theorem associatedForm_apply (F : Type*) [MulAction (specialOrthogonalGroup B) F]
    [MulAction.IsPretransitive (specialOrthogonalGroup B) F] [Nonempty F]
    (s t : associatedModule B F) (f : F) : associatedForm B F s t = B (s.1 f) (t.1 f) := by
  obtain ⟨g, rfl⟩ :=
    MulAction.exists_smul_eq (specialOrthogonalGroup B) (Classical.arbitrary F) f
  rw [s.2 g, t.2 g, g.2.1]
  rfl

/-- On a one-point `F`, the determinant map sends `s₁ ∧ ⋯ ∧ sₙ` to `s₁(f) ∧ ⋯ ∧ sₙ(f)`.
Catalogue: rt-con-rank-n-bundle-wf-associated-son-torsor-f-canonical-determina. -/
theorem associatedDet_ιMulti (F : Type*) [MulAction (specialOrthogonalGroup B) F]
    [Subsingleton F] [Nonempty F] (f : F) (v : Fin (Module.finrank R W) → associatedModule B F) :
    associatedDet B F (exteriorPower.ιMulti R _ v) =
      exteriorPower.ιMulti R (Module.finrank R W) (fun j => (v j).1 f) := by
  rw [Subsingleton.elim f (Classical.arbitrary F)]
  exact exteriorPower.map_apply_ιMulti _ _

end

/-- `-1` is an isometry of `(x, y) ↦ xy` on `ℚ` of determinant `-1`, so not in `SO`.
Catalogue: rt-con-rank-n-bundle-wf-associated-son-torsor-f-canonical-determina. -/
theorem neg_not_mem_specialOrthogonalGroup :
    LinearEquiv.neg ℚ ∉ specialOrthogonalGroup (LinearMap.mul ℚ ℚ) := by
  rintro ⟨-, h⟩
  have h' := congrArg Units.val h
  rw [LinearEquiv.coe_det, Units.val_one] at h'
  have hneg : ((LinearEquiv.neg ℚ : ℚ ≃ₗ[ℚ] ℚ) : ℚ →ₗ[ℚ] ℚ) = (-1 : ℚ) • LinearMap.id := by
    ext
    simp
  rw [hneg, LinearMap.det_smul, LinearMap.det_id, Module.finrank_self] at h'
  norm_num at h'

end DeterminantLineSanity
