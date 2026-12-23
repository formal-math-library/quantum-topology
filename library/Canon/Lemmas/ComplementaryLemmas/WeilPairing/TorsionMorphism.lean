import Canon.Lemmas.ClassicalLanglands.Mukai.Dual.PoincareBundle
import Canon.Lemmas.ClassicalLanglands.Mukai.TranslationKernel

/-!
# Torsion morphisms to an abelian variety are constant

Let `g : X → A` be a morphism from a proper integral scheme to an abelian variety in characteristic
zero, with `g^n = 1` for some `n ≠ 0`. For a line bundle `L` on `A` the class of
`g^*L ⊗ (g⁻¹)^*L` is killed by `n`, by the theorem of the cube. If `L` is the ideal of the
complement of an affine open, the powers of this line bundle map to the structure sheaf, so `g` goes
to that affine open and is constant.

## Main results

* `ComplementaryLemmas.WeilPairing.pairing_mul_right`: the theorem of the cube.
* `ComplementaryLemmas.WeilPairing.apply_eq_of_pow_eq_one`: torsion morphisms are constant.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj GrpObj AlgebraicGeometry
  AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Autoduality

noncomputable section

namespace ComplementaryLemmas.WeilPairing

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Cosection

variable {X : Scheme.{u}} {x₀ : X}

/-- A map to the structure sheaf from a line bundle of class `c` that is not zero at `x₀`. -/
def HasCosection (x₀ : X) (c : X.LineClass) : Prop :=
  ∃ (L : X.Modules) (hL : L.IsInvertible) (σ : L ⟶ structureModule X), LineClass.mk L hL = c ∧
    ∃ (U : X.Opens) (m : Γ(L, U)), x₀ ∈ X.basicOpen (funApp σ U m)

/-- The maps to the structure sheaf multiply. -/
theorem HasCosection.mul {c d : X.LineClass} (hc : HasCosection x₀ c) (hd : HasCosection x₀ d) :
    HasCosection x₀ (c * d) := by
  obtain ⟨L, hL, σ, rfl, U, l, hl⟩ := hc
  obtain ⟨M, hM, τ, rfl, V, m, hm⟩ := hd
  refine ⟨Scheme.Modules.tensorObj L M, hL.tensorObj hM,
    tensorMap σ τ ≫ (tensorUnitIso _).hom, rfl, U ⊓ V,
    tmul (L.res inf_le_left l) (M.res inf_le_right m), ?_⟩
  have h : funApp (tensorMap σ τ ≫ (tensorUnitIso (structureModule X)).hom) (U ⊓ V)
      (tmul (L.res inf_le_left l) (M.res inf_le_right m)) =
        funApp σ (U ⊓ V) (L.res inf_le_left l) * funApp τ (U ⊓ V) (M.res inf_le_right m) := by
    refine (congrArg ((tensorUnitIso (structureModule X)).hom.app (U ⊓ V))
      (ClassicalLanglands.CurveBridge.tensorMap_app_tmul σ τ _ _)).trans ?_
    exact tensorUnitHom_tmul _ _
  rw [h, Scheme.basicOpen_mul]
  have h₁ : funApp σ (U ⊓ V) (L.res inf_le_left l) =
      X.presheaf.map (homOfLE inf_le_left).op (funApp σ U l) :=
    (resRing_funApp σ inf_le_left l).symm
  have h₂ : funApp τ (U ⊓ V) (M.res inf_le_right m) =
      X.presheaf.map (homOfLE inf_le_right).op (funApp τ V m) :=
    (resRing_funApp τ inf_le_right m).symm
  have hx : x₀ ∈ U ⊓ V := ⟨X.basicOpen_le _ hl, X.basicOpen_le _ hm⟩
  rw [h₁, h₂, Scheme.basicOpen_res, Scheme.basicOpen_res]
  exact ⟨⟨hx, hl⟩, ⟨hx, hm⟩⟩

/-- The structure sheaf maps to itself. -/
theorem HasCosection.one : HasCosection x₀ (1 : X.LineClass) :=
  ⟨_, isInvertible_unit X, 𝟙 _, rfl, ⊤, (1 : Γ(X, ⊤)), by
    change x₀ ∈ X.basicOpen 1
    rw [Scheme.basicOpen_of_isUnit _ isUnit_one]
    trivial⟩

theorem HasCosection.pow {c : X.LineClass} (hc : HasCosection x₀ c) (n : ℕ) :
    HasCosection x₀ (c ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact .one
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hc

end Cosection

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {A : Over (Spec (CommRingCat.of k))}
  [GrpObj A] [IsAbelianVariety A] [IsCommMonObj A]

/-- **Theorem of the cube**: the pairing of a class is additive. -/
theorem pairing_mul_right (Λ : A.left.LineClass) {S : Over (Spec (CommRingCat.of k))}
    (a b b' : S ⟶ A) : pairing Λ a (b * b') = pairing Λ a b * pairing Λ a b' := by
  obtain ⟨B, q, grp, comm, P, -, hmon, -, -, hT, hP⟩ := exists_poincareBundle Λ
    (1 : Unit →* (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ A)) (fun _ _ _ => rfl) fun g => by
      have h1 : (GrpObj.mulRight ((1 : Unit →* (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ A)) g)).hom =
          𝟙 A := by
        rw [mulRight_hom_eq, MonoidHom.one_apply, MonObj.comp_one, _root_.mul_one]
      rw [h1]
      exact LineClass.pullback_id Λ
  have h (c : S ⟶ A) : pairing Λ a c = classAt P a (c ≫ q) := by
    have := congrArg (LineClass.along (lift a c)) hP
    rw [along_classAt, along_pairing, lift_fst, lift_snd, lift_snd_assoc] at this
    exact this.symm
  rw [h, h, h, MonObj.mul_comp]
  exact RigidifiedLineBundle.IsTensorLaw.classAt_mul_right hT a _ _


omit [IsAlgClosed k] [CharZero k] [GrpObj A] [IsAbelianVariety A] [IsCommMonObj A] in
theorem along_one_eq_one [GrpObj A] (Λ : A.left.LineClass)
    {S : Over (Spec (CommRingCat.of k))} : LineClass.along (1 : S ⟶ A) Λ = 1 := by
  rw [Hom.one_def, along_toUnit_comp]

theorem pairing_pow_right (Λ : A.left.LineClass) {S : Over (Spec (CommRingCat.of k))}
    (a b : S ⟶ A) (n : ℕ) : pairing Λ a (b ^ n) = pairing Λ a b ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pairing, _root_.mul_one, along_one_eq_one, _root_.mul_one,
      div_self']
  | succ n ih => rw [pow_succ, pow_succ, pairing_mul_right, ih]

/-- **A torsion morphism from a proper integral scheme is constant**, if it sends one point to the
origin. -/
theorem apply_eq_of_pow_eq_one {X : Over (Spec (CommRingCat.of k))} [IsIntegral X.left]
    [IsProper X.hom] {g : X ⟶ A} {n : ℕ} (hn : n ≠ 0) (hg : g ^ n = 1) {x₀ : X.left}
    (hx₀ : g.left x₀ = (η[A]).left (IsLocalRing.closedPoint k)) (x : X.left) :
    g.left x = g.left x₀ := by
  have := IsAbelianVariety.isIntegral A
  have := IsAbelianVariety.smooth A
  obtain ⟨U, hU, he, -⟩ := exists_isAffineOpen_mem_and_subset
    (show (η[A]).left (IsLocalRing.closedPoint k) ∈ (⊤ : A.left.Opens) from trivial)
  have : Nonempty U := ⟨⟨_, he⟩⟩
  have hL := hU.isInvertible_toModule_vanishingIdeal_compl A.hom
  let J := IdealSheafData.vanishingIdeal
    (⟨(U : Set A.left)ᶜ, U.isOpen.isClosed_compl⟩ : TopologicalSpace.Closeds A.left)
  let Λ : A.left.LineClass := LineClass.mk J.toModule hL
  have hJ (y : A.left) : y ∈ U ↔ y ∉ J.support := by
    have : (J.support : Set A.left) = (U : Set A.left)ᶜ :=
      IdealSheafData.coe_support_vanishingIdeal _
    change y ∈ U ↔ y ∉ (J.support : Set A.left)
    rw [this, Set.mem_compl_iff, not_not, SetLike.mem_coe]
  have hginv : (g⁻¹).left x₀ = (η[A]).left (IsLocalRing.closedPoint k) := by
    rw [Hom.inv_def, Over.comp_left, Scheme.Hom.comp_apply, hx₀, ← Scheme.Hom.comp_apply,
      ← Over.comp_left, IsMonHom.one_hom]
  have hcos (f : X ⟶ A) (hf : f.left x₀ = (η[A]).left (IsLocalRing.closedPoint k)) :
      HasCosection x₀ (LineClass.along f Λ) :=
    ⟨_, hL.pullback f.left, J.pullbackCosection f.left, rfl,
      J.exists_mem_basicOpen_pullbackCosection f.left ((hJ _).1 (hf ▸ he))⟩
  let c := LineClass.along g Λ * LineClass.along g⁻¹ Λ
  have hc : c ^ n = 1 := by
    have h := pairing_pow_right Λ g g⁻¹ n
    rw [inv_pow, hg, inv_one, pairing, pairing, _root_.mul_one, mul_inv_cancel, along_one_eq_one,
      _root_.mul_one, div_self', one_div, inv_pow, eq_comm, inv_eq_one] at h
    exact h
  obtain ⟨M, hM, τ, hMc, hτ⟩ :=
    (hcos g⁻¹ hginv).mul (((hcos g hx₀).mul (hcos g⁻¹ hginv)).pow (n - 1))
  have hgM : LineClass.mk _ ((hL.pullback g.left).tensorObj hM) = 1 := by
    change LineClass.along g Λ * LineClass.mk M hM = 1
    rw [hMc, ← _root_.mul_assoc, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn)]
    exact hc
  obtain ⟨e⟩ := LineClass.mk_eq_one_iff.1 hgM
  have key (y : X.left) : g.left y ∈ U := (hJ _).2 fun hy => by
    obtain ⟨V, m, hm⟩ := exists_mem_basicOpen_of_tensorObj_iso_unit X.hom
      (J.pullbackCosection g.left) τ e
      (J.exists_mem_basicOpen_pullbackCosection g.left ((hJ _).1 (hx₀ ▸ he))) hτ y
    exact J.notMem_basicOpen_pullbackCosection g.left hy V m hm
  have : IsAffine U := hU
  have hrange : Set.range g.left ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    exact key y
  have := apply_eq_of_isAffine_of_universallyClosed X.hom (IsOpenImmersion.lift U.ι g.left hrange)
    x x₀
  simpa only [← Scheme.Hom.comp_apply, IsOpenImmersion.lift_fac] using congrArg U.ι this

end ComplementaryLemmas.WeilPairing
