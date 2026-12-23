/-
Tests for framed local systems, their isomorphisms, monodromy, transport and limits.
-/
import Canon.FockGoncharov.HigherTeichmuller.FramedLocalSystem
import Canon.FockGoncharov.HigherTeichmuller.Flag.Sanity
import Canon.Lemmas.ComparisonTheorems.FramedModuli.Limit
import Canon.Lemmas.ComparisonTheorems.FramedModuli.Surface
import Canon.Lemmas.FockGoncharov.Atlas.CoordinateLimit
import Canon.Lemmas.FockGoncharov.ConstantSystem
import Canon.Lemmas.FockGoncharov.CrossRatioChart
import Canon.Lemmas.FockGoncharov.MarkedDiscLimit
import Canon.Lemmas.FockGoncharov.ModuliLimit
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Instances.Matrix

/-!
# Tests for framed local systems

The real examples are the plane less two points with trivial transport and two flags, the circle
with a shift for each turn, and the punctured plane, where the flag at the puncture is the one line
that the monodromy fixes.

Limits are those of the moduli space with its quotient topology: this is a theorem on closed
surfaces with punctures (`isLimit_iff_tendsto_framedRep`) and on the disc with marked points
(`isLimit_iff_tendsto_configuration`).  Systems in general position converge precisely when their
Fock–Goncharov coordinates do (`isLimit_iff_tendsto_coordinates`).  Copies of one system converge to
nothing else if its monodromy is irreducible (`isIsomorphic_of_isLimit_irreducible`) or if it is the
trivial system with one flag (`isIsomorphic_of_isLimit_equalFlags`), while a unipotent monodromy
degenerates to the trivial one (`isLimit_unipotent`).
-/

namespace FockGoncharov.FramedLocalSystemSanity

open CategoryTheory Filter Topology Matrix
open scoped MatrixGroups

universe u v

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M}

/-- Transport is multiplicative along paths, the later path on the left. -/
theorem transport_trans (L : FramedLocalSystem K m P) {x y z : ↥((P : Set M)ᶜ)} (γ : Path x y)
    (δ : Path y z) :
    transport L.localSystem (γ.trans δ) =
      transport L.localSystem δ * transport L.localSystem γ :=
  L.localSystem.map_comp (FundamentalGroupoid.fromPath ⟦γ⟧) (FundamentalGroupoid.fromPath ⟦δ⟧)

/-- The constant path has trivial transport. -/
theorem transport_refl (L : FramedLocalSystem K m P) (x : ↥((P : Set M)ᶜ)) :
    transport L.localSystem (Path.refl x) = 1 :=
  L.localSystem.map_id ⟨x⟩

/-- Transport does not read the names of the ends. -/
theorem transport_cast {X : Type*} [TopologicalSpace X] {G : Type*} [Group G]
    (ρ : FundamentalGroupoid X ⥤ SingleObj G) {x y x' y' : X} (γ : Path x y) (hx : x' = x)
    (hy : y' = y) : transport ρ (γ.cast hx hy) = transport ρ γ := by
  subst hx hy
  rfl

/-- The monodromy of a loop is its transport. -/
theorem monodromy_fromPath (L : FramedLocalSystem K m P) (x : ↥((P : Set M)ᶜ)) (γ : Path x x) :
    L.monodromy x (FundamentalGroup.fromPath ⟦γ⟧) = transport L.localSystem γ :=
  rfl

/-- The monodromy of the constant system is trivial. -/
theorem monodromy_constantSystem (F : P → Flag K m) (x : ↥((P : Set M)ᶜ))
    (γ : FundamentalGroup ↥((P : Set M)ᶜ) x) : (constantSystem F).monodromy x γ = 1 :=
  rfl

/-- The identity is an isomorphism. -/
theorem isIsomorphism_one (L : FramedLocalSystem K m P) : L.IsIsomorphism L 1 :=
  ⟨fun x y γ => by simp, fun p => Eventually.of_forall fun z => by simp⟩

/-- Isomorphisms can be inverted. -/
theorem isIsomorphism_inv {L L' : FramedLocalSystem K m P} {η : ↥((P : Set M)ᶜ) → PGL(m, K)}
    (h : L.IsIsomorphism L' η) : L'.IsIsomorphism L η⁻¹ :=
  ⟨fun x y γ => by simp [h.1 x y γ, mul_assoc],
    fun p => (h.2 p).mono fun z hz => by simp [hz]⟩

/-- Isomorphisms compose. -/
theorem isIsomorphism_mul {L L' L'' : FramedLocalSystem K m P}
    {η ζ : ↥((P : Set M)ᶜ) → PGL(m, K)} (h : L.IsIsomorphism L' η)
    (h' : L'.IsIsomorphism L'' ζ) : L.IsIsomorphism L'' (ζ * η) :=
  ⟨fun x y γ => by simp [h.1 x y γ, h'.1 x y γ, mul_assoc],
    fun p => ((h.2 p).and (h'.2 p)).mono fun z hz => by simp [hz.1, hz.2, mul_smul]⟩

/-- Constant systems with flags moved by one element are isomorphic. -/
theorem isIsomorphic_constant_smul (F : P → Flag K m) (A : PGL(m, K)) :
    (constantSystem F).IsIsomorphic (constantSystem fun p => A • F p) :=
  ⟨fun _ => A, fun x y γ => by simp, fun p => Eventually.of_forall fun z => rfl⟩

/-- Isomorphic systems have conjugate monodromy. -/
theorem monodromy_conj {L L' : FramedLocalSystem K m P} {η : ↥((P : Set M)ᶜ) → PGL(m, K)}
    (h : L.IsIsomorphism L' η) (x : ↥((P : Set M)ᶜ)) (γ : FundamentalGroup ↥((P : Set M)ᶜ) x) :
    L'.monodromy x γ = η x * L.monodromy x γ * (η x)⁻¹ :=
  Quotient.inductionOn γ fun γ => h.1 x x γ

/-- On a connected complement an isomorphism of constant systems is constant, so it moves all
the flags by one element. -/
theorem exists_smul_of_isIsomorphic [PathConnectedSpace ↥((P : Set M)ᶜ)]
    [∀ p : P, NeBot (comap (Subtype.val : ↥((P : Set M)ᶜ) → M) (𝓝 (p : M)))]
    {F F' : P → Flag K m} (h : (constantSystem F).IsIsomorphic (constantSystem F')) :
    ∃ A : PGL(m, K), ∀ p, F' p = A • F p := by
  obtain ⟨η, hη, hflag⟩ := h
  obtain ⟨x₀⟩ := (inferInstance : Nonempty ↥((P : Set M)ᶜ))
  refine ⟨η x₀, fun p => ?_⟩
  obtain ⟨z, hz⟩ := (hflag p).exists
  have := hη x₀ z (PathConnectedSpace.somePath x₀ z)
  simp only [transport_constantSystem, mul_one] at this
  rw [show η x₀ = η z from (mul_inv_eq_one.1 this.symm).symm]
  exact hz

section Plane

/-- The plane less `0` and `1`. -/
noncomputable abbrev twoPoints : Finset ℂ := {0, 1}

instance : PathConnectedSpace ↥((twoPoints : Set ℂ)ᶜ) :=
  isPathConnected_iff_pathConnectedSpace.1
    ((twoPoints.finite_toSet.countable).isPathConnected_compl_of_one_lt_rank (by simp))

instance (p : twoPoints) :
    NeBot (comap (Subtype.val : ↥((twoPoints : Set ℂ)ᶜ) → ℂ) (𝓝 (p : ℂ))) :=
  mem_closure_iff_comap_neBot.1
    (((twoPoints.finite_toSet.countable).dense_compl ℂ) (p : ℂ))

/-- The line `∞`. -/
noncomputable def infinity : Flag ℂ 2 :=
  ((1 : GL (Fin 2) ℂ) : Flag ℂ 2)

/-- The line `0`. -/
noncomputable def zero : Flag ℂ 2 :=
  ((GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp [det_fin_two]) : GL (Fin 2) ℂ) :
    Flag ℂ 2)

theorem infinity_ne_zero : infinity ≠ zero :=
  FlagSanity.mk_ne_of_column (by simp [GeneralLinearGroup.mkOfDetNeZero])

/-- A real example: the flag `∞` at the puncture `0` and the flag `0` at the puncture `1`. -/
noncomputable def twoFlags : FramedLocalSystem ℂ 2 twoPoints :=
  constantSystem fun p => if (p : ℂ) = 0 then infinity else zero

/-- The system with one flag at both punctures is not isomorphic to it, though both have trivial
local systems. -/
theorem not_isIsomorphic_equalFlags :
    ¬ (constantSystem fun _ : twoPoints => infinity).IsIsomorphic twoFlags := by
  intro h
  obtain ⟨A, hA⟩ := exists_smul_of_isIsomorphic h
  have h0 := hA ⟨0, by simp⟩
  have h1 := hA ⟨1, by simp⟩
  simp only [↓reduceIte, one_ne_zero] at h0 h1
  exact infinity_ne_zero (h0.trans h1.symm)

/-- The reflection exchanging the two punctures. -/
noncomputable def reflect : ℂ ≃ₜ ℂ where
  toFun z := 1 - z
  invFun z := 1 - z
  left_inv z := by ring
  right_inv z := by ring

theorem reflect_mem_iff (x : ℂ) : reflect x ∈ twoPoints ↔ x ∈ twoPoints := by
  show (1 - x) ∈ ({0, 1} : Finset ℂ) ↔ _
  simp only [twoPoints, Finset.mem_insert, Finset.mem_singleton]
  constructor <;> rintro (h | h)
  · exact Or.inr (by linear_combination -h)
  · exact Or.inl (by linear_combination -h)
  · exact Or.inr (by linear_combination -h)
  · exact Or.inl (by linear_combination -h)

/-- Transport by the reflection moves the flag of the puncture `1` to the puncture `0`. -/
theorem pushforward_twoFlags (x : ↥((twoPoints : Set ℂ)ᶜ)) :
    (twoFlags.pushforward reflect reflect_mem_iff).flag ⟨0, by simp⟩ x = zero := by
  show (if reflect.symm 0 = (0 : ℂ) then infinity else zero) = zero
  simp [reflect]

end Plane

/-- Transport by a homeomorphism carries the transport along a path to its image. -/
theorem transport_pushforward (L : FramedLocalSystem K m P) (h : M ≃ₜ M)
    (hP : ∀ x, h x ∈ P ↔ x ∈ P) {x y : ↥((P : Set M)ᶜ)} (γ : Path x y) :
    transport (L.pushforward h hP).localSystem γ =
      transport L.localSystem
        (γ.map (FramedLocalSystem.restrictHomeomorph h hP).symm.continuous) :=
  rfl

/-- Transport by the identity does nothing to the flags. -/
theorem pushforward_refl_flag (L : FramedLocalSystem K m P) (p : P) (x : ↥((P : Set M)ᶜ)) :
    (L.pushforward (Homeomorph.refl M) fun _ => Iff.rfl).flag p x = L.flag p x :=
  rfl

/-- The trivial change of trivialisation is an isomorphism only between systems whose flags agree
near the punctures. -/
theorem flag_eq_of_isIsomorphism_one :
    ∀ {M : Type} [TopologicalSpace M] {P : Finset M} (L L' : FramedLocalSystem ℂ 2 P),
      L.IsIsomorphism L' 1 →
      ∀ p : P, ∀ᶠ z in comap Subtype.val (𝓝 (p : M)), L'.flag p z = L.flag p z :=
  fun _ _ h p => (h.2 p).mono fun _ hz => hz.trans (one_smul _ _)

/-- Moving the transports and all the flags by one element gives an isomorphic system. -/
theorem isIsomorphic_of_smul :
    ∀ {M : Type} [TopologicalSpace M] {P : Finset M} (L L' : FramedLocalSystem ℂ 2 P)
      (A : PGL(2, ℂ)),
      (∀ (x y : ↥((P : Set M)ᶜ)) (γ : Path x y),
        transport L'.localSystem γ = A * transport L.localSystem γ * A⁻¹) →
      (∀ p z, L'.flag p z = A • L.flag p z) → L.IsIsomorphic L' :=
  fun _ _ A hT hF => ⟨fun _ => A, hT, fun p => Eventually.of_forall fun z => hF p z⟩

/-- Transport by `h` carries the flag at `p` to the puncture `h p`. -/
theorem pushforward_flag_image :
    ∀ {M : Type} [TopologicalSpace M] {P : Finset M} (L : FramedLocalSystem ℂ 2 P)
      (h : M ≃ₜ M) (hP : ∀ x, h x ∈ P ↔ x ∈ P) (p : P) (x : ↥((P : Set M)ᶜ)),
      (L.pushforward h hP).flag ⟨h p, (hP p).2 p.2⟩
        (FramedLocalSystem.restrictHomeomorph h hP x) = L.flag p x := fun L h hP p x => by
  show L.flag _ _ = L.flag p x
  congr 1
  · exact Subtype.ext (h.symm_apply_apply p)
  · exact (FramedLocalSystem.restrictHomeomorph h hP).symm_apply_apply x

section Circle

/-- The circle, as a surface without punctures. -/
abbrev CircleComplement : Type := ↥(((∅ : Finset Circle) : Set Circle)ᶜ)

/-- The circle is its own complement. -/
noncomputable def circleHomeomorph : Circle ≃ₜ CircleComplement where
  toFun z := ⟨z, by simp⟩
  invFun z := z.1

instance : PathConnectedSpace CircleComplement :=
  circleHomeomorph.surjective.pathConnectedSpace circleHomeomorph.continuous

/-- The unipotent matrices, as a copy of the additive complex numbers. -/
noncomputable def shift : Multiplicative ℝ →* PGL(2, ℂ) :=
  ProjGenLinGroup.mk.comp
    { toFun := fun t => GeneralLinearGroup.mkOfDetNeZero !![1, (t.toAdd : ℂ); 0, 1]
        (by simp [det_fin_two])
      map_one' := Units.ext (by simp [GeneralLinearGroup.mkOfDetNeZero, Matrix.one_fin_two])
      map_mul' := fun s t => Units.ext (by
        simp [GeneralLinearGroup.mkOfDetNeZero, add_comm]) }

theorem shift_injective : Function.Injective shift := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro t ht
  have h := ht
  simp only [MonoidHom.mem_ker, shift, MonoidHom.comp_apply, ProjGenLinGroup.mk_eq_one] at h
  rw [GeneralLinearGroup.center_eq_range_scalar] at h
  obtain ⟨u, hu⟩ := h
  have := congrArg (fun A : GL (Fin 2) ℂ => (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1) hu
  simp [GeneralLinearGroup.mkOfDetNeZero] at this
  exact Subgroup.mem_bot.2 (toAdd_eq_zero.1 (by exact_mod_cast this.symm))

/-- A point of the circle. -/
noncomputable def circlePoint : CircleComplement := circleHomeomorph (Circle.exp 0)

/-- The winding number, times `s`, as a shift. -/
noncomputable def windingHom (s : ℝ) : FundamentalGroup CircleComplement circlePoint →* PGL(2, ℂ) :=
  shift.comp <| (AddMonoidHom.toMultiplicative
      ((AddMonoidHom.mulLeft s).comp (AddSubgroup.zmultiples (2 * Real.pi)).subtype)).comp
    ((MonoidHom.fromOpposite (MonoidHom.id (Multiplicative (AddSubgroup.zmultiples (2 * Real.pi))))
      fun a b => mul_comm a b).comp
    ((Circle.isAddQuotientCoveringMap_exp.homeomorph_comp
      circleHomeomorph).fundamentalGroupToMulOpposite ⟨0, rfl⟩))

/-- The parallel transport on the circle which is a shift for each turn. -/
noncomputable def windingFunctor (s : ℝ) :
    FundamentalGroupoid CircleComplement ⥤ SingleObj PGL(2, ℂ) where
  obj _ := SingleObj.star _
  map {x y} f := windingHom s
    (FundamentalGroupoid.fromPath ⟦PathConnectedSpace.somePath circlePoint x.as⟧ ≫ f ≫
      CategoryTheory.inv
        (FundamentalGroupoid.fromPath ⟦PathConnectedSpace.somePath circlePoint y.as⟧))
  map_id x := by
    rw [Category.id_comp, IsIso.hom_inv_id]
    exact map_one _
  map_comp {x y z} f g := by
    refine Eq.trans ?_ (map_mul (windingHom s) _ _)
    congr 1
    simp [End.mul_def]

/-- The circle with parallel transport the winding number. -/
noncomputable def windingSystem : FramedLocalSystem ℂ 2 (∅ : Finset Circle) where
  localSystem := windingFunctor 1
  flag p := absurd p.2 (Finset.notMem_empty _)
  flag_flat p := absurd p.2 (Finset.notMem_empty _)

/-- Some loop has winding number one: its transport is the shift by `2π s`. -/
theorem exists_transport_windingFunctor (s : ℝ) :
    ∃ γ : Path circlePoint circlePoint,
      transport (windingFunctor s) γ = shift (Multiplicative.ofAdd (s * (2 * Real.pi))) := by
  let hp := Circle.isAddQuotientCoveringMap_exp.homeomorph_comp circleHomeomorph
  obtain ⟨δ, hδ⟩ := hp.fundamentalGroupToMulOpposite_surjective (x := circlePoint) ⟨0, rfl⟩
    (MulOpposite.op (Multiplicative.ofAdd
      (⟨2 * Real.pi, AddSubgroup.mem_zmultiples _⟩ : AddSubgroup.zmultiples (2 * Real.pi))))
  let p := FundamentalGroupoid.fromPath ⟦PathConnectedSpace.somePath circlePoint circlePoint⟧
  obtain ⟨γ, hγ⟩ := Quotient.exists_rep (CategoryTheory.inv p ≫ δ ≫ p)
  refine ⟨γ, ?_⟩
  show (windingFunctor s).map (FundamentalGroupoid.fromPath ⟦γ⟧) = _
  rw [show FundamentalGroupoid.fromPath ⟦γ⟧ = CategoryTheory.inv p ≫ δ ≫ p from hγ]
  show windingHom s (p ≫ (CategoryTheory.inv p ≫ δ ≫ p) ≫ CategoryTheory.inv p) = _
  rw [show p ≫ (CategoryTheory.inv p ≫ δ ≫ p) ≫ CategoryTheory.inv p = δ by simp]
  simp only [windingHom, MonoidHom.comp_apply]
  rw [hδ]
  rfl

theorem shift_two_pi_ne_one : shift (Multiplicative.ofAdd (1 * (2 * Real.pi))) ≠ 1 := by
  rw [one_mul, ← map_one shift, shift_injective.ne_iff]
  exact fun e => Real.two_pi_pos.ne' (congrArg Multiplicative.toAdd e)

/-- A local system with nontrivial monodromy: a loop around the circle is sent to a shift. -/
theorem exists_monodromy_ne_one :
    ∃ (L : FramedLocalSystem ℂ 2 (∅ : Finset Circle)) (x : ↥(((∅ : Finset Circle) : Set Circle)ᶜ))
      (γ : FundamentalGroup ↥(((∅ : Finset Circle) : Set Circle)ᶜ) x), L.monodromy x γ ≠ 1 := by
  obtain ⟨γ, hγ⟩ := exists_transport_windingFunctor 1
  refine ⟨windingSystem, circlePoint, FundamentalGroup.fromPath ⟦γ⟧, ?_⟩
  rw [monodromy_fromPath]
  exact hγ.trans_ne shift_two_pi_ne_one

end Circle

section PuncturedPlane

/-- The plane less `0`. -/
abbrev PuncturedPlane : Type := ↥((({0} : Finset ℂ) : Set ℂ)ᶜ)

theorem norm_pos_of_punctured (z : PuncturedPlane) : 0 < ‖(z : ℂ)‖ :=
  norm_pos_iff.2 (by simpa using z.2)

/-- The radial projection onto the circle. -/
noncomputable def radial : C(PuncturedPlane, CircleComplement) where
  toFun z := circleHomeomorph ⟨(z : ℂ) / (‖(z : ℂ)‖ : ℂ), by
    simp [Submonoid.unitSphere, (norm_pos_of_punctured z).ne']⟩
  continuous_toFun := by
    refine circleHomeomorph.continuous.comp (Continuous.subtype_mk ?_ _)
    exact continuous_subtype_val.div
      (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_subtype_val))
      fun z => Complex.ofReal_ne_zero.2 (norm_pos_of_punctured z).ne'

/-- The circle of radius `r`. -/
noncomputable def scaled (r : ℝ) (hr : 0 < r) : C(CircleComplement, PuncturedPlane) where
  toFun z := ⟨(r : ℂ) * ((z.1 : Circle) : ℂ), by
    simp [hr.ne']⟩
  continuous_toFun := Continuous.subtype_mk (continuous_const.mul
    ((continuous_induced_dom (f := fun z : Circle => (z : ℂ))).comp continuous_subtype_val)) _

/-- The radial projection undoes the scaling. -/
theorem radial_scaled (r : ℝ) (hr : 0 < r) (z : CircleComplement) :
    radial (scaled r hr z) = z := by
  refine Subtype.ext (Subtype.ext ?_)
  show (r : ℂ) * ((z.1 : Circle) : ℂ) / (‖(r : ℂ) * ((z.1 : Circle) : ℂ)‖ : ℂ) = _
  simp [abs_of_pos hr, hr.ne', Circle.norm_coe]

theorem scaled_radial (z : PuncturedPlane) :
    scaled ‖(z : ℂ)‖ (norm_pos_of_punctured z) (radial z) = z := by
  refine Subtype.ext ?_
  show (‖(z : ℂ)‖ : ℂ) * ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) = z
  exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_pos_of_punctured z).ne')

theorem norm_scaled (r : ℝ) (hr : 0 < r) (z : CircleComplement) :
    ‖(scaled r hr z : ℂ)‖ = r := by
  show ‖(r : ℂ) * ((z.1 : Circle) : ℂ)‖ = r
  simp [abs_of_pos hr, Circle.norm_coe]

/-- The shifts fix the line `∞`. -/
theorem shift_smul_infinity (t : Multiplicative ℝ) : shift t • infinity = infinity := by
  show ProjGenLinGroup.mk _ • ((1 : GL (Fin 2) ℂ) : Flag ℂ 2) = _
  rw [FlagSanity.mk_smul_mk, infinity, FlagSanity.flag_two_eq_iff]
  simp [GeneralLinearGroup.mkOfDetNeZero]

/-- The line `∞` is the only one that a shift other than the identity fixes. -/
theorem eq_infinity_of_shift_smul {t : Multiplicative ℝ} (ht : t.toAdd ≠ 0) {G : Flag ℂ 2}
    (h : shift t • G = G) : G = infinity := by
  induction G using QuotientGroup.induction_on with
  | H g =>
    change ProjGenLinGroup.mk _ • (g : Flag ℂ 2) = _ at h
    rw [FlagSanity.mk_smul_mk, FlagSanity.flag_two_eq_iff] at h
    simp [GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two] at h
    rw [infinity, FlagSanity.flag_two_eq_iff]
    have h2 : ((t.toAdd : ℝ) : ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 ^ 2 = 0 := by
      linear_combination h
    have h3 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 :=
      pow_eq_zero_iff two_ne_zero |>.1
        ((mul_eq_zero.1 h2).resolve_left (Complex.ofReal_ne_zero.2 ht))
    simp [h3]

/-- The punctured plane with a shift by `2π s` for each turn and the flag `∞` at the puncture. -/
noncomputable def puncturedSystem (s : ℝ) : FramedLocalSystem ℂ 2 ({0} : Finset ℂ) where
  localSystem := FundamentalGroupoid.map radial ⋙ windingFunctor s
  flag _ _ := infinity
  flag_flat _ := ⟨Set.univ, univ_mem, fun _ _ _ _ => (shift_smul_infinity _).symm⟩

/-- Some loop of radius `r` has as monodromy the shift by `2π s`. -/
theorem exists_transport_puncturedSystem (s r : ℝ) (hr : 0 < r) :
    ∃ γ : Path (scaled r hr circlePoint) (scaled r hr circlePoint),
      (∀ t, ‖(γ t : ℂ)‖ = r) ∧ transport (puncturedSystem s).localSystem γ =
        shift (Multiplicative.ofAdd (s * (2 * Real.pi))) := by
  obtain ⟨γ, hγ⟩ := exists_transport_windingFunctor s
  refine ⟨γ.map (map_continuous (scaled r hr)), fun t => norm_scaled r hr _, hγ ▸ ?_⟩
  have e : ((γ.map (map_continuous (scaled r hr))).map radial.continuous).cast
      (radial_scaled r hr circlePoint).symm (radial_scaled r hr circlePoint).symm = γ :=
    Path.ext (funext fun t => radial_scaled r hr (γ t))
  conv_rhs => rw [← e, transport_cast]
  rfl

/-- A real example of the source's kind: small loops around the puncture have non-trivial
monodromy, and they fix the flag of the framing. -/
theorem puncturedSystem_small_loop {r : ℝ} (hr : 0 < r) :
    ∃ γ : FundamentalGroup PuncturedPlane (scaled r hr circlePoint),
      (puncturedSystem 1).monodromy (scaled r hr circlePoint) γ =
          shift (Multiplicative.ofAdd (2 * Real.pi)) ∧
        (puncturedSystem 1).monodromy (scaled r hr circlePoint) γ ≠ 1 ∧
        (puncturedSystem 1).monodromy (scaled r hr circlePoint) γ •
            (puncturedSystem 1).flag ⟨0, by simp⟩ (scaled r hr circlePoint) =
          (puncturedSystem 1).flag ⟨0, by simp⟩ (scaled r hr circlePoint) := by
  obtain ⟨γ, -, hγ⟩ := exists_transport_puncturedSystem 1 r hr
  refine ⟨FundamentalGroup.fromPath ⟦γ⟧, ?_⟩
  rw [monodromy_fromPath, hγ]
  exact ⟨by rw [one_mul], shift_two_pi_ne_one, shift_smul_infinity _⟩

/-- A flag that the monodromy does not fix is no framing: on this local system the flag near the
puncture is the fixed line `∞`, for every framing. -/
theorem puncturedSystem_framing (L : FramedLocalSystem ℂ 2 ({0} : Finset ℂ))
    (hL : L.localSystem = (puncturedSystem 1).localSystem) :
    ∀ᶠ z in comap Subtype.val (𝓝 (0 : ℂ)), L.flag ⟨0, by simp⟩ z = infinity := by
  obtain ⟨U, hU, hflat⟩ := L.flag_flat ⟨0, by simp⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hz : ∀ᶠ z : PuncturedPlane in comap Subtype.val (𝓝 (0 : ℂ)), ‖(z : ℂ)‖ < ε :=
    Filter.Eventually.mono (preimage_mem_comap (Metric.ball_mem_nhds (0 : ℂ) hε))
      fun z hz => by simpa [PuncturedPlane] using hz
  refine hz.mono fun z hz => ?_
  set r := ‖(z : ℂ)‖ with hrdef
  have hr := norm_pos_of_punctured z
  obtain ⟨γ, hγr, hγ⟩ := exists_transport_puncturedSystem 1 r hr
  have hbase : L.flag ⟨0, by simp⟩ (scaled r hr circlePoint) = infinity := by
    have h := hflat _ _ γ fun t => hball (by simp [hγr t, hz])
    rw [hL, hγ] at h
    exact eq_infinity_of_shift_smul (by simp [Real.pi_pos.ne']) h.symm
  let δ : Path (scaled r hr circlePoint) z :=
    ((PathConnectedSpace.somePath circlePoint (radial z)).map
      (map_continuous (scaled r hr))).cast rfl (scaled_radial z).symm
  have h := hflat _ _ δ fun t => hball (by
    show (scaled r hr _ : ℂ) ∈ Metric.ball (0 : ℂ) ε
    simp [norm_scaled r hr, hz])
  rw [hbase, hL] at h
  exact h.trans (shift_smul_infinity _)

/-- A non-example: the line `0` near the puncture frames this local system in no way. -/
theorem not_framing_zero (L : FramedLocalSystem ℂ 2 ({0} : Finset ℂ))
    (hL : L.localSystem = (puncturedSystem 1).localSystem) :
    ¬ ∀ᶠ z in comap Subtype.val (𝓝 (0 : ℂ)), L.flag ⟨0, by simp⟩ z = zero := by
  intro h
  have : NeBot (comap (Subtype.val : PuncturedPlane → ℂ) (𝓝 (0 : ℂ))) :=
    mem_closure_iff_comap_neBot.1 (((Finset.finite_toSet _).countable).dense_compl ℂ 0)
  obtain ⟨z, hz, hz'⟩ := (h.and (puncturedSystem_framing L hL)).exists
  exact infinity_ne_zero (hz'.symm.trans hz)

/-- A small shift is near the identity. -/
theorem tendsto_shift (a : ℝ) :
    Tendsto (fun k : ℕ => quotClass (shift (Multiplicative.ofAdd ((1 / ((k : ℝ) + 1)) * a))))
      atTop (𝓝 (quotClass 1)) := by
  refine (QuotientGroup.continuous_mk.tendsto _).comp (tendsto_units_of_tendsto_val ?_)
  have ht : Tendsto (fun k : ℕ => ((1 / ((k : ℝ) + 1) * a : ℝ) : ℂ)) atTop (𝓝 0) := by
    rw [← Complex.ofReal_zero]
    exact (Complex.continuous_ofReal.tendsto _).comp
      (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const a)
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  fin_cases i <;> fin_cases j <;>
    first
      | simp [GeneralLinearGroup.mkOfDetNeZero]; done
      | simpa [GeneralLinearGroup.mkOfDetNeZero] using ht

end PuncturedPlane

/-- Every change of trivialisation carries a framed local system to an isomorphic one. -/
theorem exists_isIsomorphism :
    ∀ {M : Type} [TopologicalSpace M] {P : Finset M} (L : FramedLocalSystem ℂ 2 P)
      (η : ↥((P : Set M)ᶜ) → PGL(2, ℂ)), ∃ L', L.IsIsomorphism L' η := fun L η =>
  ⟨L.moved η, FramedLocalSystem.isIsomorphism_moved L η⟩

/-- Only the germ at the puncture is flat: on the line less `0`, a field of flags that changes
beyond `1` is a framing, with trivial transport between two different flags. -/
theorem exists_framing_not_globally_flat :
    ∃ (L : FramedLocalSystem ℂ 2 ({0} : Finset ℝ)) (x y : ↥((({0} : Finset ℝ) : Set ℝ)ᶜ))
      (γ : Path x y), transport L.localSystem γ = 1 ∧
        L.flag ⟨0, by simp⟩ x ≠ L.flag ⟨0, by simp⟩ y := by
  classical
  let L : FramedLocalSystem ℂ 2 ({0} : Finset ℝ) :=
    { localSystem := (Functor.const _).obj (SingleObj.star _)
      flag := fun _ z => if (z : ℝ) < 1 then infinity else zero
      flag_flat := fun p => by
        obtain ⟨p, hp⟩ := p
        obtain rfl := Finset.mem_singleton.1 hp
        refine ⟨Set.Iio 1, Iio_mem_nhds one_pos, fun x y γ hγ => ?_⟩
        have hx : (x : ℝ) < 1 := by simpa using hγ 0
        have hy : (y : ℝ) < 1 := by simpa using hγ 1
        show (if (y : ℝ) < 1 then infinity else zero) = _
        rw [if_pos hy, if_pos hx]
        exact (one_smul _ _).symm }
  let γ : Path (⟨1 / 2, by simp⟩ : ↥((({0} : Finset ℝ) : Set ℝ)ᶜ)) ⟨2, by simp⟩ :=
    { toFun := fun t => ⟨1 / 2 + (t : ℝ) * (3 / 2), by
        have := t.2.1
        simp only [Finset.coe_singleton, Set.mem_compl_iff, Set.mem_singleton_iff]
        nlinarith⟩
      continuous_toFun := Continuous.subtype_mk (by fun_prop) fun t => by
        have := t.2.1
        simp only [Finset.coe_singleton, Set.mem_compl_iff, Set.mem_singleton_iff]
        nlinarith
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by norm_num) }
  refine ⟨L, _, _, γ, rfl, ?_⟩
  show (if (1 / 2 : ℝ) < 1 then infinity else zero) ≠ (if (2 : ℝ) < 1 then infinity else zero)
  rw [if_pos (by norm_num), if_neg (by norm_num)]
  exact infinity_ne_zero

/-- Transporting twice is transporting by the composite. -/
theorem pushforward_trans (L : FramedLocalSystem K m P) (h k : M ≃ₜ M)
    (hP : ∀ x, h x ∈ P ↔ x ∈ P) (kP : ∀ x, k x ∈ P ↔ x ∈ P) :
    ((L.pushforward h hP).pushforward k kP).IsIsomorphism
      (L.pushforward (h.trans k) fun x => (kP (h x)).trans (hP x)) 1 :=
  ⟨fun x y γ => by
    simp only [Pi.one_apply, one_mul, inv_one, mul_one]
    rfl, fun p => Eventually.of_forall fun z => (one_smul _ _).symm⟩

/-- A continuous family of homeomorphisms preserving the punctures moves a system to isomorphic
ones: isotopic homeomorphisms act alike. -/
theorem pushforward_isotopic [T1Space M] (L : FramedLocalSystem K m P) (h₀ h₁ : M ≃ₜ M)
    (hP₀ : ∀ x, h₀ x ∈ P ↔ x ∈ P) (hP₁ : ∀ x, h₁ x ∈ P ↔ x ∈ P) (G : C(unitInterval × M, M))
    (hG : ∀ t x, G (t, x) ∈ P ↔ x ∈ P) (hG₀ : ∀ x, G (0, x) = h₀.symm x)
    (hG₁ : ∀ x, G (1, x) = h₁.symm x) :
    (L.pushforward h₀ hP₀).IsIsomorphic (L.pushforward h₁ hP₁) := by
  let s₀ : C(↥((P : Set M)ᶜ), ↥((P : Set M)ᶜ)) :=
    (FramedLocalSystem.restrictHomeomorph h₀ hP₀).symm
  let s₁ : C(↥((P : Set M)ᶜ), ↥((P : Set M)ᶜ)) :=
    (FramedLocalSystem.restrictHomeomorph h₁ hP₁).symm
  let H : s₀.Homotopy s₁ :=
    { toFun := fun q => ⟨G (q.1, (q.2 : M)), fun e => q.2.2 ((hG q.1 q.2).1 e)⟩
      continuous_toFun := (G.continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := fun x => Subtype.ext (hG₀ x)
      map_one_left := fun x => Subtype.ext (hG₁ x) }
  refine ⟨fun z => transport L.localSystem (H.evalAt z), fun x y γ => ?_, fun p => ?_⟩
  · show transport L.localSystem (γ.map s₁.continuous) =
      _ * transport L.localSystem (γ.map s₀.continuous) * _
    rw [eq_mul_inv_iff_mul_eq, ← transport_trans, ← transport_trans]
    show L.localSystem.map _ = L.localSystem.map _
    exact congrArg _ (Quotient.sound (Path.Homotopic.map_trans_evalAt H γ).symm)
  · have hconst : ∀ t, G (t, (p : M)) = G (0, (p : M)) := fun t => by
      have : Fintype ↥(P : Set M) := P.finite_toSet.fintype
      let g : unitInterval → ↥(P : Set M) := fun t => ⟨G (t, p), (hG t p).2 p.2⟩
      have hg : Continuous g :=
        ((G.continuous.comp (continuous_id.prodMk continuous_const))).subtype_mk _
      exact congrArg Subtype.val (PreconnectedSpace.constant inferInstance hg (x := t) (y := 0))
    obtain ⟨U, hU, hflat⟩ := L.flag_flat ⟨h₀.symm p, (hP₀ _).1 (by simp)⟩
    have hnear : ∀ᶠ x in 𝓝 (p : M), ∀ t ∈ (Set.univ : Set unitInterval), G (t, x) ∈ U := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun t _ => ?_
      have : G (t, (p : M)) = h₀.symm p := (hconst t).trans (hG₀ p)
      exact (G.continuous.comp continuous_swap).continuousAt.preimage_mem_nhds
        (show U ∈ 𝓝 (G (t, (p : M))) from this ▸ hU)
    refine (hnear.comap Subtype.val).mono fun z hz => ?_
    have e := hflat _ _ (H.evalAt z) fun t => hz t (Set.mem_univ _)
    have hq : (⟨h₁.symm p, (hP₁ _).1 (by simp)⟩ : P) = ⟨h₀.symm p, (hP₀ _).1 (by simp)⟩ :=
      Subtype.ext ((hG₁ p).symm.trans ((hconst 1).trans (hG₀ p)))
    show L.flag ⟨h₁.symm p, _⟩ _ = _ • L.flag ⟨h₀.symm p, _⟩ _
    rw [hq]
    exact e

section Rotation

/-- The punctures `1, i, -1, -i`. -/
noncomputable abbrev fourPoints : Finset ℂ := {1, Complex.I, -1, -Complex.I}

/-- The quarter turn of the plane. -/
noncomputable def quarterTurn : ℂ ≃ₜ ℂ :=
  Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero

theorem quarterTurn_mem_iff (x : ℂ) : quarterTurn x ∈ fourPoints ↔ x ∈ fourPoints := by
  have hI := Complex.I_mul_I
  show Complex.I * x ∈ ({1, Complex.I, -1, -Complex.I} : Finset ℂ) ↔ _
  simp only [fourPoints, Finset.mem_insert, Finset.mem_singleton]
  constructor <;> rintro (h | h | h | h)
  · exact Or.inr (Or.inr (Or.inr (by linear_combination (-Complex.I) * h + x * hI)))
  · exact Or.inl (by linear_combination (-Complex.I) * h + (x - 1) * hI)
  · exact Or.inr (Or.inl (by linear_combination (-Complex.I) * h + x * hI))
  · exact Or.inr (Or.inr (Or.inl (by linear_combination (-Complex.I) * h + (x + 1) * hI)))
  · exact Or.inr (Or.inl (by rw [h, mul_one]))
  · exact Or.inr (Or.inr (Or.inl (by rw [h, hI])))
  · exact Or.inr (Or.inr (Or.inr (by rw [h, mul_neg_one])))
  · exact Or.inl (by rw [h, mul_neg, hI, neg_neg])

open Classical in
/-- The line `0` at the puncture `1` and the line `∞` at the other three. -/
noncomputable def oneMarked : FramedLocalSystem ℂ 2 fourPoints :=
  constantSystem fun p => if (p : ℂ) = 1 then zero else infinity

/-- The quarter turn carries the marked puncture forward, from `1` to `i` and not to `-i`. -/
theorem pushforward_quarterTurn (x : ↥((fourPoints : Set ℂ)ᶜ)) :
    (oneMarked.pushforward quarterTurn quarterTurn_mem_iff).flag ⟨Complex.I, by simp⟩ x = zero ∧
      (oneMarked.pushforward quarterTurn quarterTurn_mem_iff).flag ⟨-Complex.I, by simp⟩ x =
        infinity := by
  have h1 : quarterTurn.symm Complex.I = 1 :=
    quarterTurn.symm_apply_eq.2 (by simp [quarterTurn])
  have h2 : quarterTurn.symm (-Complex.I) = -1 :=
    quarterTurn.symm_apply_eq.2 (by simp [quarterTurn])
  constructor
  · show (if quarterTurn.symm Complex.I = 1 then zero else infinity) = zero
    rw [h1, if_pos rfl]
  · show (if quarterTurn.symm (-Complex.I) = 1 then zero else infinity) = infinity
    rw [h2, if_neg (by norm_num)]

end Rotation

section Limits

/-- Convergence is one of isomorphism classes: the members and the limit may be replaced by
isomorphic systems. -/
theorem isLimit_of_isIsomorphic :
    ∀ {m : ℕ} {M : Type} [TopologicalSpace M] {P : Finset M}
      {Lseq Lseq' : ℕ → FramedLocalSystem ℂ m P} {L L' : FramedLocalSystem ℂ m P},
      (∀ k, (Lseq' k).IsIsomorphic (Lseq k)) → L.IsIsomorphic L' →
      FramedLocalSystem.IsLimit Lseq L → FramedLocalSystem.IsLimit Lseq' L' :=
  fun hseq hL h => h.of_isIsomorphic (fun k => (hseq k).symm) hL

/-- A constant sequence converges. -/
theorem isLimit_const {P : Finset M} (L : FramedLocalSystem ℂ m P) :
    FramedLocalSystem.IsLimit (fun _ => L) L :=
  ⟨fun _ => L, fun _ => ⟨1, fun x y γ => by simp, fun p => Eventually.of_forall fun z => by simp⟩,
    fun _ _ _ => tendsto_const_nhds, fun p =>
      let ⟨U, hU, hflat⟩ := L.flag_flat p
      ⟨U, hU, fun _ => hflat, fun _ _ => tendsto_const_nhds⟩⟩

/-- Systems with framings that are flat everywhere converge with their transports and flags. -/
theorem isLimit_of_tendsto {P : Finset M} {Lseq : ℕ → FramedLocalSystem ℂ m P}
    {L : FramedLocalSystem ℂ m P}
    (hflat : ∀ k p (x y : ↥((P : Set M)ᶜ)) (γ : Path x y),
      (Lseq k).flag p y = transport (Lseq k).localSystem γ • (Lseq k).flag p x)
    (htr : ∀ (x y : ↥((P : Set M)ᶜ)) (γ : Path x y), Tendsto
      (fun k => quotClass (transport (Lseq k).localSystem γ)) atTop
      (𝓝 (quotClass (transport L.localSystem γ))))
    (hflag : ∀ p z, Tendsto (fun k => (Lseq k).flag p z) atTop (𝓝 (L.flag p z))) :
    FramedLocalSystem.IsLimit Lseq L :=
  ⟨Lseq, fun k => ⟨1, fun x y γ => by simp, fun p => Eventually.of_forall fun z => by simp⟩, htr,
    fun p => ⟨Set.univ, univ_mem, fun k x y γ _ => hflat k p x y γ, fun z _ => hflag p z⟩⟩

/-- Constant systems converge when their flags converge. -/
theorem isLimit_constant {P : Finset M} {F : ℕ → P → Flag ℂ m} {F' : P → Flag ℂ m}
    (h : ∀ p, Tendsto (fun k => F k p) atTop (𝓝 (F' p))) :
    FramedLocalSystem.IsLimit (fun k => constantSystem (F k)) (constantSystem F') :=
  isLimit_of_tendsto (fun _ _ _ _ _ => (one_smul _ _).symm) (fun _ _ _ => tendsto_const_nhds)
    fun p _ => h p

/-- The trace of the monodromy along a loop, squared and divided by the determinant, is continuous
along limits. -/
theorem tendsto_trace_of_isLimit :
    ∀ {M : Type} [TopologicalSpace M] {P : Finset M} (Lseq : ℕ → FramedLocalSystem ℂ 2 P)
      (L : FramedLocalSystem ℂ 2 P), FramedLocalSystem.IsLimit Lseq L →
      ∀ (x : ↥((P : Set M)ᶜ)) (γ : Path x x) (B : ℕ → GL (Fin 2) ℂ) (A : GL (Fin 2) ℂ),
        (∀ k, transport (Lseq k).localSystem γ = ProjGenLinGroup.mk (B k)) →
        transport L.localSystem γ = ProjGenLinGroup.mk A →
        Tendsto (fun k => (B k : Matrix (Fin 2) (Fin 2) ℂ).trace ^ 2 /
          (B k : Matrix (Fin 2) (Fin 2) ℂ).det) atTop
          (𝓝 ((A : Matrix (Fin 2) (Fin 2) ℂ).trace ^ 2 / (A : Matrix (Fin 2) (Fin 2) ℂ).det)) := by
  rintro M _ P Lseq L ⟨L', hL', htr, -⟩ x γ B A hB hA
  choose η hη using hL'
  let f : GL (Fin 2) ℂ → ℂ := fun g =>
    (g : Matrix (Fin 2) (Fin 2) ℂ).trace ^ 2 / (g : Matrix (Fin 2) (Fin 2) ℂ).det
  have hf : Continuous f := by
    refine Continuous.div ?_ ?_ fun g => ((isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
    · exact (Units.continuous_val.matrix_trace).pow 2
    · exact Units.continuous_val.matrix_det
  have hconj : ∀ a g : GL (Fin 2) ℂ, f (a * g * a⁻¹) = f g := fun a g => by
    simp only [f, Units.val_mul]
    rw [Matrix.trace_mul_cycle, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, det_mul,
      det_mul, mul_comm, ← mul_assoc, ← det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      det_one, one_mul]
  have hscalar : ∀ (g : GL (Fin 2) ℂ) (u : ℂˣ), f (g * GeneralLinearGroup.scalar (Fin 2) u) = f g :=
    fun g u => by
      have hu : (u : ℂ) ≠ 0 := u.ne_zero
      have e : (g * GeneralLinearGroup.scalar (Fin 2) u).val = (u : ℂ) • g.val := by
        rw [Units.val_mul, GeneralLinearGroup.coe_scalar, scalar_apply, ← smul_one_eq_diagonal,
          Matrix.mul_smul, Matrix.mul_one]
      simp only [f, e, trace_smul, det_smul, Fintype.card_fin, smul_eq_mul, mul_pow]
      exact mul_div_mul_left _ _ (pow_ne_zero 2 hu)
  let F : GL (Fin 2) ℂ ⧸ Subgroup.center (GL (Fin 2) ℂ) → ℂ := Quotient.lift f fun a b h => by
    have h' := QuotientGroup.leftRel_apply.1 h
    rw [GeneralLinearGroup.center_eq_range_scalar] at h'
    obtain ⟨u, hu⟩ := h'
    rw [← hscalar a u, hu, mul_inv_cancel_left]
  have hF : Continuous F := (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 hf
  have h : Tendsto (fun k => F (quotClass (transport (L' k).localSystem γ))) atTop
      (𝓝 (F (quotClass (transport L.localSystem γ)))) := (hF.tendsto _).comp (htr x x γ)
  rw [hA] at h
  refine h.congr fun k => ?_
  obtain ⟨a, ha⟩ := ProjGenLinGroup.mk_surjective (η k x)
  show F (quotClass (transport (L' k).localSystem γ)) = f (B k)
  rw [(hη k).1 x x γ, hB, ← ha, ← hconj a (B k)]
  rfl

/-- Two points of a disc around a puncture that holds no other puncture are joined in it. -/
theorem exists_path_ball {P : Finset ℂ} {p : ℂ} {ε : ℝ} (hp : p ∈ P)
    (hε : ∀ q ∈ P, q ∈ Metric.ball p ε → q = p) (x y : ↥((P : Set ℂ)ᶜ))
    (hx : (x : ℂ) ∈ Metric.ball p ε) (hy : (y : ℂ) ∈ Metric.ball p ε) :
    ∃ γ : Path x y, ∀ t, (γ t : ℂ) ∈ Metric.ball p ε := by
  have hx0 : (x : ℂ) - p ≠ 0 := sub_ne_zero.2 fun h => x.2 (h ▸ hp)
  have hy0 : (y : ℂ) - p ≠ 0 := sub_ne_zero.2 fun h => y.2 (h ▸ hp)
  have hε0 : 0 < ε := (norm_pos_iff.2 hx0).trans (by simpa [dist_eq_norm] using hx)
  let f : unitInterval → ℂ := fun t =>
    (1 - (t : ℝ)) * Complex.log (x - p) + (t : ℝ) * Complex.log (y - p)
  have hf : ∀ t, ‖Complex.exp (f t)‖ < ε := fun t => by
    rw [Complex.norm_exp, ← Real.lt_log_iff_exp_lt hε0]
    have e : (f t).re = (1 - (t : ℝ)) * Real.log ‖(x : ℂ) - p‖ + t * Real.log ‖(y : ℂ) - p‖ := by
      have : f t = ((1 - (t : ℝ) : ℝ) : ℂ) * Complex.log (x - p) +
          ((t : ℝ) : ℂ) * Complex.log (y - p) := by simp [f]
      rw [this, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.log_re,
        Complex.log_re]
    rw [e]
    exact convex_Iio (Real.log ε)
      (Set.mem_Iio.2 (Real.log_lt_log (norm_pos_iff.2 hx0) (by simpa [dist_eq_norm] using hx)))
      (Set.mem_Iio.2 (Real.log_lt_log (norm_pos_iff.2 hy0) (by simpa [dist_eq_norm] using hy)))
      (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)
  have hmem : ∀ t, p + Complex.exp (f t) ∈ Metric.ball p ε := fun t => by
    simpa [dist_eq_norm] using hf t
  refine ⟨{ toFun := fun t => ⟨p + Complex.exp (f t), fun h => Complex.exp_ne_zero (f t)
              (by simpa using hε _ h (hmem t))⟩
            continuous_toFun := Continuous.subtype_mk (by fun_prop) _
            source' := Subtype.ext (by simp [f, Complex.exp_log hx0])
            target' := Subtype.ext (by simp [f, Complex.exp_log hy0]) }, hmem⟩

/-- Every neighbourhood of a puncture of the plane holds a disc with no other puncture. -/
theorem exists_ball_subset {P : Finset ℂ} {p : ℂ} {U : Set ℂ} (hU : U ∈ 𝓝 p) :
    ∃ ε > 0, Metric.ball p ε ⊆ U ∧ ∀ q ∈ P, q ∈ Metric.ball p ε → q = p := by
  have h : U ∩ ((P.erase p : Finset ℂ) : Set ℂ)ᶜ ∈ 𝓝 p :=
    inter_mem hU ((P.erase p).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp))
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 h
  refine ⟨ε, hε, hb.trans Set.inter_subset_left, fun q hq hqb => ?_⟩
  by_contra hne
  exact (hb hqb).2 (by simp [hne, hq])

/-- A sequence whose members are all isomorphic to the trivial system with one flag at all
punctures converges only to systems isomorphic to it. -/
theorem isIsomorphic_of_isLimit_equalFlags :
    ∀ {m : ℕ} {P : Finset ℂ} (A L : FramedLocalSystem ℂ m P) (F : Flag ℂ m)
      (Lseq : ℕ → FramedLocalSystem ℂ m P),
      (∀ (x y : ↥((P : Set ℂ)ᶜ)) (γ : Path x y), transport A.localSystem γ = 1) →
      (∀ p z, A.flag p z = F) → (∀ k, (Lseq k).IsIsomorphic A) →
      FramedLocalSystem.IsLimit Lseq L → L.IsIsomorphic A := by
  rintro m P A L F Lseq hA hF hiso ⟨L', hL', htr, hfl⟩
  have := t2Space_projGenLinGroup (m := m)
  have := t2Space_flag (m := m)
  choose η hη using hL'
  choose ζ hζ using hiso
  -- the systems `L' k` in terms of one change of trivialisation
  let θ : ℕ → ↥((P : Set ℂ)ᶜ) → PGL(m, ℂ) := fun k x => η k x * (ζ k x)⁻¹
  have hT : ∀ k (x y : ↥((P : Set ℂ)ᶜ)) (γ : Path x y),
      transport (L' k).localSystem γ = θ k y * (θ k x)⁻¹ := fun k x y γ => by
    have h := (hζ k).1 x y γ
    rw [hA, eq_comm, mul_inv_eq_one] at h
    have h' : transport (Lseq k).localSystem γ = (ζ k y)⁻¹ * ζ k x := by rw [← h]; group
    rw [(hη k).1 x y γ, h']
    simp only [θ]
    group
  have hθ : ∀ k (p : P), ∀ᶠ z in comap Subtype.val (𝓝 (p : ℂ)), (L' k).flag p z = θ k z • F :=
    fun k p => by
      filter_upwards [(hη k).2 p, (hζ k).2 p] with z h h'
      rw [h, ← hF p z, h', mul_smul, inv_smul_smul]
  have hN : ∀ p : ℂ, NeBot (comap (Subtype.val : ↥((P : Set ℂ)ᶜ) → ℂ) (𝓝 p)) := fun p =>
    mem_closure_iff_comap_neBot.1 ((P.finite_toSet.countable).dense_compl ℂ p)
  -- near each puncture the flags are those of the change of trivialisation
  have hflag : ∀ p : P, ∃ U ∈ 𝓝 (p : ℂ), ∀ z : ↥((P : Set ℂ)ᶜ), (z : ℂ) ∈ U →
      Tendsto (fun k => θ k z • F) atTop (𝓝 (L.flag p z)) := fun p => by
    obtain ⟨U, hU, hflat, hlim⟩ := hfl p
    obtain ⟨ε, hε, hεU, hεP⟩ := exists_ball_subset (P := P) hU
    refine ⟨Metric.ball p ε, Metric.ball_mem_nhds _ hε, fun z hz => ?_⟩
    refine (hlim z (hεU hz)).congr fun k => ?_
    obtain ⟨w, hw, hwε⟩ := ((hθ k p).and (preimage_mem_comap (Metric.ball_mem_nhds _ hε))).exists
    obtain ⟨γ, hγ⟩ := exists_path_ball p.2 hεP w z hwε hz
    rw [hflat k w z γ fun t => hεU (hγ t), hw, hT, smul_smul, inv_mul_cancel_right]
  -- the transport of the limit reads the ends of a path alone
  have : PathConnectedSpace ↥((P : Set ℂ)ᶜ) := isPathConnected_iff_pathConnectedSpace.1
    ((P.finite_toSet.countable).isPathConnected_compl_of_one_lt_rank (by simp))
  obtain ⟨o⟩ : Nonempty ↥((P : Set ℂ)ᶜ) := inferInstance
  have hL : ∀ {x y : ↥((P : Set ℂ)ᶜ)} (γ δ : Path x y),
      transport L.localSystem γ = transport L.localSystem δ := fun {x y} γ δ => by
    have h : ∀ ε : Path x y, Tendsto (fun k => quotClass (θ k y * (θ k x)⁻¹)) atTop
        (𝓝 (quotClass (transport L.localSystem ε))) := fun ε =>
      (htr x y ε).congr fun k => congrArg quotClass (hT k x y ε)
    exact show quotClass _ = quotClass _ from tendsto_nhds_unique (h γ) (h δ)
  let τ : ↥((P : Set ℂ)ᶜ) → PGL(m, ℂ) := fun x =>
    transport L.localSystem (PathConnectedSpace.somePath o x)
  have hτ : ∀ {x y : ↥((P : Set ℂ)ᶜ)} (γ : Path x y), transport L.localSystem γ = τ y * (τ x)⁻¹ :=
    fun {x y} γ => by
      rw [eq_mul_inv_iff_mul_eq]
      exact (transport_trans L _ γ).symm.trans (hL _ _)
  -- its flags are those of one flag
  obtain ⟨G, hG⟩ : ∃ G : Flag ℂ m, ∀ p : P, ∀ᶠ z in comap Subtype.val (𝓝 (p : ℂ)),
      L.flag p z = τ z • G := by
    rcases isEmpty_or_nonempty P with h | ⟨⟨q⟩⟩
    · exact ⟨F, fun p => isEmptyElim p⟩
    obtain ⟨V, hV, hlimV⟩ := hflag q
    obtain ⟨w, hw⟩ := (hN q).nonempty_of_mem (preimage_mem_comap hV)
    refine ⟨(τ w)⁻¹ • L.flag q w, fun p => ?_⟩
    obtain ⟨U, hU, hlimU⟩ := hflag p
    refine Filter.mem_of_superset (preimage_mem_comap hU) fun z hz => ?_
    have h1 := (continuous_quotient_smul (m := m)).tendsto
      (quotClass (transport L.localSystem (PathConnectedSpace.somePath w z)), L.flag q w) |>.comp
      ((htr _ _ (PathConnectedSpace.somePath w z)).prodMk_nhds (hlimV w hw))
    have e := tendsto_nhds_unique (hlimU z hz) (h1.congr fun k => by
      show transport (L' k).localSystem (PathConnectedSpace.somePath w z) • θ k w • F = _
      rw [hT, smul_smul, inv_mul_cancel_right])
    show L.flag p z = τ z • (τ w)⁻¹ • L.flag q w
    rw [e, smul_smul, ← hτ (PathConnectedSpace.somePath w z)]
    rfl
  obtain ⟨a, ha⟩ : ∃ a : PGL(m, ℂ), a • G = F := by
    induction F using QuotientGroup.induction_on with
    | H f =>
      induction G using QuotientGroup.induction_on with
      | H g =>
        refine ⟨ProjGenLinGroup.mk (f * g⁻¹), ?_⟩
        rw [FlagSanity.mk_smul_mk, inv_mul_cancel_right]
  refine ⟨fun x => a * (τ x)⁻¹, fun x y γ => ?_, fun p => ?_⟩
  · rw [hA, hτ γ]
    group
  · filter_upwards [hG p] with z hz
    rw [hF, hz, mul_smul, inv_smul_smul, ha]

/-- Copies of a system with irreducible monodromy on the plane less some points converge to nothing
else. -/
theorem isIsomorphic_of_isLimit_irreducible {P : Finset ℂ} (hm : 0 < m)
    {A L : FramedLocalSystem ℂ m P} {Lseq : ℕ → FramedLocalSystem ℂ m P} (x₀ : ↥((P : Set ℂ)ᶜ))
    (hA : ∀ W : Submodule ℂ (Fin m → ℂ), (∀ (γ : Path x₀ x₀) (g : GL (Fin m) ℂ),
      ProjGenLinGroup.mk g = transport A.localSystem γ → ∀ v ∈ W, g.val *ᵥ v ∈ W) →
        W = ⊥ ∨ W = ⊤)
    (hiso : ∀ k, (Lseq k).IsIsomorphic A) (h : FramedLocalSystem.IsLimit Lseq L) :
    L.IsIsomorphic A := by
  have : PathConnectedSpace ↥((P : Set ℂ)ᶜ) := isPathConnected_iff_pathConnectedSpace.1
    ((P.finite_toSet.countable).isPathConnected_compl_of_one_lt_rank (by simp))
  refine (h.isIsomorphic_of_forall hm (fun p U hU => ?_) (fun k => (hiso k).symm) x₀ hA).symm
  obtain ⟨ε, hε, hεU, hεP⟩ := exists_ball_subset (P := P) hU
  refine ⟨_, Metric.ball_mem_nhds _ hε, fun x y hx hy => ?_⟩
  obtain ⟨γ, hγ⟩ := exists_path_ball p.2 hεP x y hx hy
  exact ⟨γ, fun t => hεU (hγ t)⟩

/-- On the closed disc with marked points on its circle, where framed local systems are
configurations of flags, convergence is that of the quotient topology. -/
theorem isLimit_iff_tendsto_configuration {P : Finset Disc} (hP : ∀ p ∈ P, ‖(p : ℂ)‖ = 1)
    (F : ℕ → P → Flag ℂ m) (G : P → Flag ℂ m) :
    FramedLocalSystem.IsLimit (fun k => constantSystem (F k)) (constantSystem G) ↔
      Tendsto (fun k => (⟦F k⟧ : MulAction.orbitRel.Quotient PGL(m, ℂ) (P → Flag ℂ m))) atTop
        (𝓝 ⟦G⟧) := by
  have := Fact.mk hP
  have : ContinuousConstSMul PGL(m, ℂ) (P → Flag ℂ m) := ⟨fun a => continuous_pi fun p =>
    (FurtherNotions.MarkedDisc.continuous_const_smul_flag a).comp (continuous_apply p)⟩
  have : FirstCountableTopology (Matrix (Fin m) (Fin m) ℂ) :=
    inferInstanceAs (FirstCountableTopology (Fin m → Fin m → ℂ))
  have : FirstCountableTopology (Matrix (Fin m) (Fin m) ℂ)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isInducing.firstCountableTopology
  have : FirstCountableTopology (GL (Fin m) ℂ) :=
    Units.isEmbedding_embedProduct.firstCountableTopology
  have hq := MulAction.isOpenQuotientMap_quotientMk (Γ := PGL(m, ℂ)) (T := P → Flag ℂ m)
  simp only [FurtherNotions.MarkedDisc.isLimit_iff, FurtherNotions.MarkedDisc.centreFlag_constantSystem]
  constructor
  · rintro ⟨a, ha⟩
    exact ((hq.continuous.tendsto G).comp (tendsto_pi_nhds.2 ha)).congr fun k =>
      Quotient.sound ⟨a k, rfl⟩
  · intro h
    obtain ⟨H, hH, hlim⟩ := LowerHemicontinuousAt.exists_seq_tendsto
      (isOpenMap_iff_lowerHemicontinuous.1 hq.isOpenMap ⟦G⟧) h (y₀ := G) rfl
    have ha : ∀ k, ∃ a : PGL(m, ℂ), H k ∈ MulAction.orbit PGL(m, ℂ) (F k) → a • F k = H k :=
      fun k => by_cases (fun ⟨a, ha⟩ => ⟨a, fun _ => ha⟩) fun e => ⟨1, fun h => absurd h e⟩
    choose a ha using ha
    refine ⟨a, fun p => ((tendsto_pi_nhds.1 hlim) p).congr' ?_⟩
    filter_upwards [hH] with k hk
    rw [← ha k (Quotient.exact hk), Pi.smul_apply]

open ComparisonTheorems.FramedModuli in
/-- **Convergence is that of the moduli space.**  On a closed surface less finitely many points a
framed local system is, up to isomorphism, an orbit of `PGL_m(ℂ)` on the framed representations of
the fundamental group: homomorphisms with a flag for each puncture, fixed by the loops round it.  A
sequence of systems converges exactly when these orbits converge in the quotient topology. -/
theorem isLimit_iff_tendsto_framedRep {g : ℕ} (hM : Surface.IsOfType M g 0 0)
    (x₀ : ↥((P : Set M)ᶜ)) :
    Nonempty (Discs P x₀) ∧ ∀ D : Discs P x₀,
      (∀ L : FramedLocalSystem ℂ m P, ∃! r : FramedRep D m, IsRepOf L r) ∧
      (∀ r : FramedRep D m, ∃ L, IsRepOf L r) ∧
      (∀ (L L' : FramedLocalSystem ℂ m P) (r r' : FramedRep D m), IsRepOf L r → IsRepOf L' r' →
        (L.IsIsomorphic L' ↔ ∃ a : PGL(m, ℂ), a • r = r')) ∧
      ∀ (Lseq : ℕ → FramedLocalSystem ℂ m P) (L : FramedLocalSystem ℂ m P)
        (s : ℕ → FramedRep D m) (r : FramedRep D m), (∀ k, IsRepOf (Lseq k) (s k)) →
        IsRepOf L r → (FramedLocalSystem.IsLimit Lseq L ↔ Tendsto
          (fun k => (⟦s k⟧ : MulAction.orbitRel.Quotient PGL(m, ℂ) (FramedRep D m))) atTop
            (𝓝 ⟦r⟧)) := by
  have := pathConnectedSpace_compl hM P
  have := countable_fundamentalGroup hM x₀
  exact ⟨nonempty_discs hM x₀, fun D => ⟨existsUnique_isRepOf D, exists_isRepOf_eq,
    fun _ _ _ _ => isIsomorphic_iff, fun _ _ _ _ => isLimit_iff⟩⟩

/-- In the coordinates of an ideal triangulation, in which framed local systems in general position
are the points of a torus up to isomorphism, convergence is that of the torus. -/
theorem isLimit_iff_tendsto_coordinates [CompactSpace M] [T2Space M] {F E : Type*}
    {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E} {σ : E → F × Fin 3} (hm : 0 < m)
    (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e) (hmate : ∀ q, ∃ q', T.IsMate q q')
    {Lseq : ℕ → FramedLocalSystem ℂ m P} {L : FramedLocalSystem ℂ m P}
    {xs : ℕ → ChartIndex F E m → ℂ} {x : ChartIndex F E m → ℂ}
    (hxs : ∀ k, HasCoordinates T σ (Lseq k) (xs k)) (hx : HasCoordinates T σ L x) :
    FramedLocalSystem.IsLimit Lseq L ↔ Tendsto xs atTop (𝓝 x) :=
  FockGoncharov.isLimit_iff_tendsto_coordinates hm hσ hmate hxs hx

/-- With a line at each of four marked points of the disc the moduli space has one parameter, the
cross-ratio: no isomorphism class comes near every system. -/
theorem exists_not_isLimit (A : FramedLocalSystem ℂ 2 FourLineModel.punctures) :
    ∃ L, ∀ Lseq : ℕ → FramedLocalSystem ℂ 2 FourLineModel.punctures,
      (∀ k, (Lseq k).IsIsomorphic A) → ¬ FramedLocalSystem.IsLimit Lseq L :=
  (FourLineModel.exists_not_isLimit A).imp fun _ h Lseq hiso => h Lseq fun k =>
    let ⟨_, hη⟩ := hiso k
    ⟨_, isIsomorphism_inv hη⟩

/-- A non-example: no sequence of systems isomorphic to that with the line `∞` at both punctures
converges to the system with the lines `∞` and `0`. -/
theorem not_isLimit_twoFlags {Lseq : ℕ → FramedLocalSystem ℂ 2 twoPoints}
    (h : ∀ k, (Lseq k).IsIsomorphic (constantSystem fun _ => infinity)) :
    ¬ FramedLocalSystem.IsLimit Lseq twoFlags := fun hlim => by
  obtain ⟨η, hη⟩ := isIsomorphic_of_isLimit_equalFlags (constantSystem fun _ => infinity) twoFlags
    infinity Lseq (fun _ _ _ => rfl) (fun _ _ => rfl) h hlim
  exact not_isIsomorphic_equalFlags ⟨η⁻¹, isIsomorphism_inv hη⟩

/-- The transport of the punctured plane along a path is linear in the shift per turn. -/
theorem exists_transport_linear {x y : PuncturedPlane} (γ : Path x y) :
    ∃ a : ℝ, ∀ s : ℝ, transport (puncturedSystem s).localSystem γ =
      shift (Multiplicative.ofAdd (s * a)) :=
  ⟨_, fun _ => rfl⟩

/-- With transports that change: systems with monodromy a shift by `2π / (k + 1)` converge to the
system with trivial transport. -/
theorem isLimit_punctured :
    FramedLocalSystem.IsLimit (fun k : ℕ => puncturedSystem (1 / ((k : ℝ) + 1)))
      (constantSystem fun _ => infinity) := by
  refine isLimit_of_tendsto (fun _ _ _ _ _ => (shift_smul_infinity _).symm) (fun x y γ => ?_)
    fun _ _ => tendsto_const_nhds
  obtain ⟨a, ha⟩ := exists_transport_linear γ
  exact (tendsto_shift a).congr fun k => congrArg quotClass (ha _).symm

/-- **The moduli space is not separated**: a unipotent monodromy degenerates to the trivial one, so
the constant sequence converges to a system that is not isomorphic to its members. -/
theorem isLimit_unipotent :
    FramedLocalSystem.IsLimit (fun _ => puncturedSystem 1) (constantSystem fun _ => infinity) ∧
      ¬ (puncturedSystem 1).IsIsomorphic (constantSystem fun _ => infinity) := by
  refine ⟨isLimit_of_isIsomorphic (fun k => ?_) ⟨1, isIsomorphism_one _⟩ isLimit_punctured, ?_⟩
  · have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    generalize 1 / ((k : ℝ) + 1) = s at hk
    have hs : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk.ne'
    let d : GL (Fin 2) ℂ := GeneralLinearGroup.mkOfDetNeZero !![(s : ℂ), 0; 0, 1]
      (by simpa [det_fin_two] using hs)
    refine ⟨fun _ => ProjGenLinGroup.mk d, fun x y γ => ?_,
      fun p => Eventually.of_forall fun z => ?_⟩
    · obtain ⟨a, ha⟩ := exists_transport_linear γ
      rw [ha, ha, eq_mul_inv_iff_mul_eq]
      show ProjGenLinGroup.mk _ = ProjGenLinGroup.mk _
      refine congrArg _ (Units.ext ?_)
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [d, GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two]
    · show infinity = ProjGenLinGroup.mk d • ((1 : GL (Fin 2) ℂ) : Flag ℂ 2)
      rw [FlagSanity.mk_smul_mk, infinity, FlagSanity.flag_two_eq_iff]
      simp [d, GeneralLinearGroup.mkOfDetNeZero]
  · rintro ⟨η, hη, -⟩
    obtain ⟨γ, -, hγ⟩ := exists_transport_puncturedSystem 1 1 one_pos
    have h := hη _ _ γ
    rw [transport_constantSystem, hγ, eq_comm, mul_inv_eq_one, mul_eq_left] at h
    exact shift_two_pi_ne_one h

end Limits

section SpecialPoint

/-- The closed upper half plane. -/
abbrev HalfPlane : Type := {z : ℂ // 0 ≤ z.im}

/-- Its marked point `0`, on the boundary. -/
noncomputable abbrev special : Finset HalfPlane := {⟨0, le_rfl⟩}

/-- The complement of a special point of the half plane is simply connected. -/
theorem simplyConnectedSpace_compl : SimplyConnectedSpace ↥((special : Set HalfPlane)ᶜ) := by
  let s : Set ℂ := {z | 0 ≤ z.im ∧ z ≠ 0}
  have hs : StarConvex ℝ Complex.I s := by
    intro z hz a b ha hb hab
    refine ⟨by simpa using add_nonneg ha (mul_nonneg hb hz.1), fun h0 => ?_⟩
    have him := congrArg Complex.im h0
    simp at him
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp [show b = 1 by linarith] at h0
      exact hz.2 h0
    · nlinarith [hz.1]
  have : ContractibleSpace s := hs.contractibleSpace ⟨Complex.I, by simp [s]⟩
  let e : ↥((special : Set HalfPlane)ᶜ) ≃ₜ s :=
    { toFun z := ⟨z.1.1, z.1.2, fun h => z.2 (by simp [special, Subtype.ext_iff, h])⟩
      invFun z := ⟨⟨z.1, z.2.1⟩, by simpa [special, Subtype.ext_iff] using z.2.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact e.toHomotopyEquiv.simplyConnectedSpace

/-- **At a special point the flag is arbitrary**: whatever the local system, any flag at any point
near it is that of a framing. -/
theorem exists_flag_specialPoint (L : FramedLocalSystem K m special)
    (x : ↥((special : Set HalfPlane)ᶜ)) (G : Flag K m) :
    ∃ L' : FramedLocalSystem K m special,
      L'.localSystem = L.localSystem ∧ ∀ p, L'.flag p x = G := by
  have := simplyConnectedSpace_compl
  let c : ∀ y : ↥((special : Set HalfPlane)ᶜ), Path x y := fun y => PathConnectedSpace.somePath x y
  have htr : ∀ {y z : ↥((special : Set HalfPlane)ᶜ)} (γ δ : Path y z),
      transport L.localSystem γ = transport L.localSystem δ := fun γ δ => by
    rw [transport, transport, Quotient.sound (SimplyConnectedSpace.paths_homotopic γ δ)]
  refine ⟨⟨L.localSystem, fun _ y => transport L.localSystem (c y) • G,
    fun p => ⟨Set.univ, univ_mem, fun y z γ _ => ?_⟩⟩, rfl, fun p => ?_⟩
  · rw [← mul_smul, ← transport_trans, htr (c z) ((c y).trans γ)]
  · show transport L.localSystem (c x) • G = G
    rw [htr (c x) (Path.refl x), transport_refl, one_smul]

end SpecialPoint

/-- The framing is invariant under the monodromy: near a puncture every small loop carries the flag
at its base point to itself. -/
theorem exists_monodromy_smul_flag :
    ∀ {M : Type} [TopologicalSpace M] {P : Finset M} (L : FramedLocalSystem ℂ 2 P) (p : P),
      ∃ U ∈ 𝓝 (p : M), ∀ (x : ↥((P : Set M)ᶜ)) (γ : Path x x), (∀ t, (γ t : M) ∈ U) →
        L.monodromy x (FundamentalGroup.fromPath ⟦γ⟧) • L.flag p x = L.flag p x := fun L p => by
  obtain ⟨U, hU, hflat⟩ := L.flag_flat p
  exact ⟨U, hU, fun x γ hγ => (hflat x x γ hγ).symm⟩

/-- On a simply connected surface without punctures all framed local systems are isomorphic. -/
theorem isIsomorphic_of_simplyConnected :
    ∀ {M : Type} [TopologicalSpace M] [SimplyConnectedSpace ↥(((∅ : Finset M) : Set M)ᶜ)]
      (L L' : FramedLocalSystem ℂ 2 (∅ : Finset M)), L.IsIsomorphic L' := fun {M} _ _ L L' => by
  have : Nonempty ↥(((∅ : Finset M) : Set M)ᶜ) := PathConnectedSpace.nonempty
  let o : ↥(((∅ : Finset M) : Set M)ᶜ) := Classical.arbitrary _
  have key : ∀ (N : FramedLocalSystem ℂ 2 (∅ : Finset M)) (x y : ↥(((∅ : Finset M) : Set M)ᶜ))
      (γ : Path x y), transport N.localSystem γ =
        transport N.localSystem (PathConnectedSpace.somePath o y) *
          (transport N.localSystem (PathConnectedSpace.somePath o x))⁻¹ := fun N x y γ => by
    rw [eq_mul_inv_iff_mul_eq]
    refine (N.localSystem.map_comp (FundamentalGroupoid.fromPath ⟦PathConnectedSpace.somePath o x⟧)
      (FundamentalGroupoid.fromPath ⟦γ⟧)).symm.trans (congrArg N.localSystem.map ?_)
    exact Subsingleton.elim (α := Path.Homotopic.Quotient _ _) _ _
  refine ⟨fun x => transport L'.localSystem (PathConnectedSpace.somePath o x) *
    (transport L.localSystem (PathConnectedSpace.somePath o x))⁻¹, fun x y γ => ?_,
    fun p => absurd p.2 (Finset.notMem_empty _)⟩
  rw [key L', key L]
  group

end FockGoncharov.FramedLocalSystemSanity
