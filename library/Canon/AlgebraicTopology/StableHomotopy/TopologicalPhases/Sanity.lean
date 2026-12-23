import Canon.AlgebraicTopology.StableHomotopy.Preadditive
import Canon.AlgebraicTopology.StableHomotopy.ReflectionComparison.AndersonSpectrum.Sanity
import Canon.AlgebraicTopology.StableHomotopy.TopologicalPhases
import Canon.Lemmas.StableHomotopy.HomotopyGroupCommGrpAdditive
import Canon.Lemmas.StableHomotopy.IntegerShift
import Canon.Lemmas.StableHomotopy.StemCharacter

/-!
# Tests for the group of topological phases

* For the sphere spectrum `S` the group `[S, Σ^{n+1} Iℤ(1)]` is trivial when `n = 0`, and it is the
  group of characters of the stable stem `π_n S` when `n` is positive: for `n = 1` it is not trivial.
* The group `TP_n(H) = [MTH, Σ^{n+1} Iℤ(1)]` does not depend on the model of `Iℤ(1)`, nor on that
  of `Σ^{n+1} Iℤ(1)`.
* It is computed from the groups `π_n MTH` and `π_{n+1} MTH` by the exact sequence (5.17) of
  Freed–Hopkins; the phases of finite order are those that are trivial on `π_{n+1} MTH`. When both
  groups are torsion groups, the phases are the characters of `π_n MTH`: a cyclic group of
  order `16`, as that of the four-dimensional `Pin⁺` manifolds, has sixteen phases. When `π_n MTH`
  is trivial and `π_{n+1} MTH` is infinite cyclic, the phases are the integers. These values rest
  on Serre's theorem that the positive stable stems are torsion groups.
* A phase is trivial on the homotopy groups of `MTH` in the degree `n` and in those above `n + 1`.
* Restriction along the stabilisation maps `Σᵐ MTH_m → MTH` is additive and compatible with the maps
  `Σᵐ MTH_m → Σᵐ⁺¹ MTH_{m+1}`.
-/

namespace SequentialSpectrum

open FurtherNotions.TheorySpaces

/-- The group `[S, Σ^{n+1} Iℤ(1)]` of the sphere spectrum `S` is the homotopy group of the Anderson
dual in the degree `-n - 1`. -/
theorem nonempty_addEquiv_phases_sphereSpectrum (n : ℕ) :
    Nonempty (sphereSpectrum.{0}.phases n ≃+
      Additive (andersonDual.homotopyGroup (-(n : ℤ) - 1))) := by
  obtain ⟨a⟩ := nonempty_mulEquiv_homotopyGroup_iterate_suspension andersonDual (n + 1)
    (-(n : ℤ) - 1)
  obtain ⟨c⟩ := nonempty_mulEquiv_homotopyGroup_of_eq (suspension^[n + 1] andersonDual)
    (show (0 : ℤ) = -(n : ℤ) - 1 + (n + 1 : ℕ) by push_cast; ring)
  let e : sphereSpectrum.{0}.phases n ≃+
      Additive ((suspension^[n + 1] andersonDual).homotopyGroup 0) :=
    { (sphereHomotopyClassesEquiv (suspension^[n + 1] andersonDual)).trans Additive.ofMul with
      map_add' := fun φ ψ => congrArg Additive.ofMul (sphereHomotopyClassesEquiv_add φ ψ) }
  exact ⟨e.trans (MulEquiv.toAdditive (c.trans a))⟩

/-- The sphere spectrum has no phases in dimension `0`. -/
theorem subsingleton_phases_sphereSpectrum_zero : Subsingleton (sphereSpectrum.{0}.phases 0) := by
  obtain ⟨e⟩ := nonempty_addEquiv_phases_sphereSpectrum 0
  have := FurtherNotions.AndersonSpectrumSanity.subsingleton_andersonDual
    (k := -((0 : ℕ) : ℤ) - 1) (by simp) (by simp)
  exact e.toEquiv.subsingleton

/-- The phases of the sphere spectrum in a positive dimension `n` are the characters of the stable
stem `π_n S`. -/
theorem nonempty_addEquiv_phases_sphereSpectrum_of_pos {n : ℕ} (hn : 1 ≤ n) :
    Nonempty (sphereSpectrum.{0}.phases n ≃+
      Additive (sphereSpectrum.{0}.homotopyGroup n →* ℂˣ)) := by
  obtain ⟨e⟩ := nonempty_addEquiv_phases_sphereSpectrum n
  obtain ⟨c⟩ := FurtherNotions.AndersonSpectrumSanity.nonempty_mulEquiv_andersonDual hn
  exact ⟨e.trans (MulEquiv.toAdditive (H := sphereSpectrum.{0}.homotopyGroup n →* ℂˣ) c)⟩

/-- The sphere spectrum has a non-trivial phase in dimension `1`. -/
theorem nontrivial_phases_sphereSpectrum_one : Nontrivial (sphereSpectrum.{0}.phases 1) := by
  obtain ⟨e⟩ := nonempty_addEquiv_phases_sphereSpectrum 1
  have h := FurtherNotions.AndersonSpectrumSanity.nontrivial_andersonDual
  have h' : Nontrivial (andersonDual.homotopyGroup (-((1 : ℕ) : ℤ) - 1)) := h
  exact e.toEquiv.nontrivial

end SequentialSpectrum

namespace SymmetryType.Stabilization

open CategoryTheory SequentialSpectrum FurtherNotions.TheorySpaces

variable {n : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType n H}
  (T : S.Stabilization) {J : SequentialSpectrum.{0}}

/-- The iterated suspension of the iterated loop spectrum of a spectrum is isomorphic to the
spectrum in the homotopy category. -/
theorem nonempty_iso_iterate_suspension_loop (a : ℕ) (Y : SequentialSpectrum.{0}) :
    Nonempty (toHomotopyCategory.obj
      (SequentialSpectrum.suspension^[a] (SequentialSpectrum.loop^[a] Y)) ≅
        toHomotopyCategory.obj Y) := by
  induction a generalizing Y with
  | zero => exact ⟨Iso.refl _⟩
  | succ a ih =>
    obtain ⟨i⟩ := ih Y.loop
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
    have hc : IsIso (toHomotopyCategory.map Y.loopCounit) :=
      weakEquivalences.Q_inverts _ (weakEquivalences_loopCounit _)
    exact ⟨hoSuspension.mapIso i ≪≫ @asIso _ _ _ _ _ hc⟩

/-- Two isomorphic objects of the homotopy category of spectra receive isomorphic groups of
classes of maps from the stable Madsen–Tillmann spectrum. -/
theorem nonempty_addEquiv_of_iso {A B : HomotopyCategory.{0}} (i : A ≅ B) :
    Nonempty ((toHomotopyCategory.obj T.madsenTillmann ⟶ A) ≃+
      (toHomotopyCategory.obj T.madsenTillmann ⟶ B)) :=
  ⟨{  toFun := fun φ => φ ≫ i.hom
      invFun := fun ψ => ψ ≫ i.inv
      left_inv := fun φ => (Category.assoc φ i.hom i.inv).trans
        ((congrArg (φ ≫ ·) i.hom_inv_id).trans (Category.comp_id φ))
      right_inv := fun ψ => (Category.assoc ψ i.inv i.hom).trans
        ((congrArg (ψ ≫ ·) i.inv_hom_id).trans (Category.comp_id ψ))
      map_add' := fun φ ψ => Preadditive.add_comp _ _ _ φ ψ i.hom }⟩

/-- The iterated loop spectrum `Ωᵃ K` of a spectrum `K` that is `Σᵐ Iℤ(1)` is `Σ^{m-a} Iℤ(1)`. -/
theorem _root_.SequentialSpectrum.IsAndersonDual.iterate_loop {K : SequentialSpectrum.{0}} {m : ℤ}
    (h : K.IsAndersonDual m) (a : ℕ) :
    (SequentialSpectrum.loop^[a] K).IsAndersonDual (m - a) := by
  induction a with
  | zero => simpa using h
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    have h1 := ih.loop
    have e : m - (a : ℤ) - 1 = m - ((a + 1 : ℕ) : ℤ) := by push_cast; ring
    rwa [e] at h1

/-- The group of topological phases does not depend on the model of the Anderson dual: a spectrum
`J` that is `Iℤ(1)` by its description as a property gives an isomorphic group. -/
theorem nonempty_addEquiv_topologicalPhases (hJ : J.IsAndersonDual 0) :
    Nonempty (T.topologicalPhases ≃+
      HomotopyClasses T.madsenTillmann (SequentialSpectrum.suspension^[n + 1] J)) := by
  obtain ⟨e⟩ := nonempty_iso_andersonDual hJ
  obtain ⟨i⟩ := nonempty_iso_iterate_suspension e.symm (n + 1)
  exact nonempty_addEquiv_of_iso T i

/-- The group of topological phases may be formed from every spectrum `K` that is the suspended
Anderson dual `Σ^{n+1} Iℤ(1)`: it is the group `[MTH, K]`. -/
theorem nonempty_addEquiv_topologicalPhases_of_isAndersonDual {K : SequentialSpectrum.{0}}
    (hK : K.IsAndersonDual ((n : ℤ) + 1)) :
    Nonempty (T.topologicalPhases ≃+ HomotopyClasses T.madsenTillmann K) := by
  have hJ := hK.iterate_loop (n + 1)
  have e : (n : ℤ) + 1 - ((n + 1 : ℕ) : ℤ) = 0 := by push_cast; ring
  rw [e] at hJ
  obtain ⟨i⟩ := nonempty_iso_iterate_suspension_loop (n + 1) K
  obtain ⟨a⟩ := nonempty_addEquiv_topologicalPhases T hJ
  obtain ⟨b⟩ := nonempty_addEquiv_of_iso T i
  exact ⟨a.trans b⟩

section Values

variable (hS : ∀ j : ℕ, 0 < j → IsMulTorsion (sphereSpectrum.{0}.homotopyGroup j))

include hS

/-- The spectrum `Σ^{n+1} Iℤ(1)` has the property that describes it, by Serre's theorem. -/
theorem isAndersonDual_iterate_suspension_andersonDual (n : ℕ) :
    (SequentialSpectrum.suspension^[n + 1] andersonDual).IsAndersonDual ((n : ℤ) + 1) := by
  have h := FurtherNotions.AndersonSpectrumSanity.isAndersonDual_suspension hS (n + 1)
  have e : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
  rwa [e] at h

/-- **The exact sequence (5.17) for the phases**, by Serre's theorem: every homomorphism
`π_{n+1} MTH → ℤ(1)` is that of a phase, and the phases that are trivial on `π_{n+1} MTH` are those
given by the characters of `π_n MTH`, where the exponentials of homomorphisms `π_n MTH → ℂ` give the
phase zero. -/
theorem exists_exact_topologicalPhases :
    ∃ (κ : (SequentialSpectrum.suspension^[n + 1] andersonDual).homotopyGroup (n + 1) →*
          Multiplicative ℂ)
      (Φ : (T.madsenTillmann.homotopyGroup n →* ℂˣ) →* Multiplicative T.topologicalPhases),
      Function.Injective κ ∧ Set.range κ = {a | Complex.exp (Multiplicative.toAdd a) = 1} ∧
      (∀ χ : T.madsenTillmann.homotopyGroup (n + 1) →* Multiplicative ℂ,
        (∀ b, Complex.exp (Multiplicative.toAdd (χ b)) = 1) →
          ∃ φ : T.topologicalPhases, ∀ b, κ (((hoHomotopyGroupCommGrp (n + 1)).map φ).hom b) = χ b) ∧
      (∀ φ : T.topologicalPhases, ((hoHomotopyGroupCommGrp (n + 1)).map φ).hom = 1 ↔
        ∃ c, Φ c = Multiplicative.ofAdd φ) ∧
      ∀ c, Φ c = 1 ↔ ∃ a : T.madsenTillmann.homotopyGroup n →* Multiplicative ℂ,
        ∀ b, (c b : ℂ) = Complex.exp (Multiplicative.toAdd (a b)) := by
  have hK := isAndersonDual_iterate_suspension_andersonDual hS n
  obtain ⟨κ, hκ, hrange, honto⟩ := hK.exists_homotopyClasses_eq
  have key : ∀ k : ℤ, k = (n : ℤ) + 1 - 1 →
      ∃ Φ : (T.madsenTillmann.homotopyGroup k →* ℂˣ) →* Multiplicative T.topologicalPhases,
        (∀ φ : T.topologicalPhases, ((hoHomotopyGroupCommGrp (n + 1)).map φ).hom = 1 ↔
          ∃ c, Φ c = Multiplicative.ofAdd φ) ∧
        ∀ c, Φ c = 1 ↔ ∃ a : T.madsenTillmann.homotopyGroup k →* Multiplicative ℂ,
          ∀ b, (c b : ℂ) = Complex.exp (Multiplicative.toAdd (a b)) := by
    rintro k rfl
    obtain ⟨Φ, h1, h2, -⟩ := hK.exists_exact
    exact ⟨Φ T.madsenTillmann, fun φ => h2 _ φ, fun c => h1 _ c⟩
  obtain ⟨Φ, h1, h2⟩ := key n (by ring)
  refine ⟨κ, Φ, hκ, hrange, fun χ hχ => ?_, h1, h2⟩
  obtain ⟨g, hg⟩ := honto T.madsenTillmann χ hχ
  exact ⟨g, fun b => DFunLike.congr_fun hg b⟩

/-- When `π_n MTH` and `π_{n+1} MTH` are torsion groups, the phases are the characters of
`π_n MTH`. -/
theorem nonempty_addEquiv_character (h0 : IsMulTorsion (T.madsenTillmann.homotopyGroup n))
    (h1 : IsMulTorsion (T.madsenTillmann.homotopyGroup (n + 1))) :
    Nonempty (T.topologicalPhases ≃+ Additive (T.madsenTillmann.homotopyGroup n →* ℂˣ)) := by
  obtain ⟨κ, Φ, hκ, -, -, hΦ, hΦ'⟩ := exists_exact_topologicalPhases T hS
  have tors {G : Type} [CommGroup G] (hG : IsMulTorsion G) (a : G →* Multiplicative ℂ) (x : G) :
      a x = 1 := by
    obtain ⟨k, hk, hx⟩ := isOfFinOrder_iff_pow_eq_one.1 (hG x)
    have h := (map_pow a x k).symm.trans ((congrArg a hx).trans (map_one a))
    have h' : (k : ℂ) * Multiplicative.toAdd (a x) = 0 := by
      simpa [nsmul_eq_mul] using congrArg Multiplicative.toAdd h
    exact Multiplicative.toAdd.injective ((mul_eq_zero.1 h').resolve_left
      (Nat.cast_ne_zero.2 hk.ne'))
  have hbij : Function.Bijective Φ := by
    refine ⟨(injective_iff_map_eq_one Φ).2 fun c hc => ?_, fun φ => ?_⟩
    · obtain ⟨a, ha⟩ := (hΦ' c).1 hc
      refine MonoidHom.ext fun b => Units.ext ((ha b).trans ?_)
      rw [tors h0 a b]
      exact Complex.exp_zero
    · refine (hΦ (Multiplicative.toAdd φ)).1 (MonoidHom.ext fun b => hκ ?_)
      exact (tors h1 (κ.comp ((hoHomotopyGroupCommGrp (n + 1)).map
        (Multiplicative.toAdd φ)).hom) b).trans (map_one κ).symm
  exact ⟨(MulEquiv.toAdditive (MulEquiv.ofBijective Φ hbij)).symm⟩

/-- When `π_n MTH` is finite and `π_{n+1} MTH` is a torsion group, there are as many phases as
elements of `π_n MTH`, and they form an isomorphic group. -/
theorem nonempty_addEquiv_of_finite [Finite (T.madsenTillmann.homotopyGroup n)]
    (h1 : IsMulTorsion (T.madsenTillmann.homotopyGroup (n + 1))) :
    Nonempty (T.topologicalPhases ≃+ Additive (T.madsenTillmann.homotopyGroup n)) := by
  obtain ⟨a⟩ := nonempty_addEquiv_character T hS (fun x => isOfFinOrder_of_finite x) h1
  have : NeZero ((Monoid.exponent (T.madsenTillmann.homotopyGroup n) : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨b⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity
    (T.madsenTillmann.homotopyGroup n) ℂ
  exact ⟨a.trans (MulEquiv.toAdditive b)⟩

/-- When `π_n MTH` is trivial and `π_{n+1} MTH` is infinite cyclic, the phases are the integers. -/
theorem nonempty_addEquiv_int [Subsingleton (T.madsenTillmann.homotopyGroup n)]
    (e : T.madsenTillmann.homotopyGroup (n + 1) ≃* Multiplicative ℤ) :
    Nonempty (T.topologicalPhases ≃+ ℤ) := by
  obtain ⟨κ, Φ, hκ, hrange, honto, hΦ, -⟩ := exists_exact_topologicalPhases T hS
  obtain ⟨a⟩ := (isAndersonDual_iterate_suspension_andersonDual hS n).nonempty_mulEquiv_int
  let b₀ := e.symm (Multiplicative.ofAdd 1)
  have hgen (b : T.madsenTillmann.homotopyGroup (n + 1)) :
      b = b₀ ^ Multiplicative.toAdd (e b) := e.injective <| by
    rw [map_zpow, e.apply_symm_apply, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
  let f : T.topologicalPhases →+ Additive
      ((SequentialSpectrum.suspension^[n + 1] andersonDual).homotopyGroup (n + 1)) :=
    AddMonoidHom.mk' (fun φ => Additive.ofMul (((hoHomotopyGroupCommGrp (n + 1)).map φ).hom b₀))
      fun φ ψ => hoHomotopyGroupCommGrp_map_add (n + 1)
        (φ : toHomotopyCategory.obj T.madsenTillmann ⟶
          toHomotopyCategory.obj (SequentialSpectrum.suspension^[n + 1] andersonDual)) ψ b₀
  have hf : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_zero f).2 fun φ hφ => ?_, fun y => ?_⟩
    · let g : T.madsenTillmann.homotopyGroup (n + 1) →*
          (SequentialSpectrum.suspension^[n + 1] andersonDual).homotopyGroup (n + 1) :=
        ((hoHomotopyGroupCommGrp (n + 1)).map φ).hom
      have hg : g b₀ = 1 := congrArg Additive.toMul hφ
      obtain ⟨c, hc⟩ := (hΦ φ).1 (MonoidHom.ext fun b => (congrArg g (hgen b)).trans
        ((map_zpow g b₀ _).trans ((congrArg (· ^ _) hg).trans (one_zpow _))))
      rw [Subsingleton.elim c 1, map_one] at hc
      exact (Multiplicative.ofAdd.injective hc).symm
    · obtain ⟨φ, hφ⟩ := honto (κ.comp ((zpowersHom _ y.toMul).comp e.toMonoidHom)) fun b =>
        hrange.subset ⟨_, rfl⟩
      refine ⟨φ, Additive.toMul.injective (hκ ((hφ b₀).trans (congrArg κ ?_)))⟩
      show y.toMul ^ Multiplicative.toAdd (e b₀) = y.toMul
      rw [e.apply_symm_apply, toAdd_ofAdd, zpow_one]
  exact ⟨(AddEquiv.ofBijective f hf).trans (MulEquiv.toAdditive a)⟩

end Values

/-- The sum of two topological phases induces the product of the induced homomorphisms
`π_k (MTH) → π_k (Σ^{n+1} Iℤ(1))`, in every degree `k`. -/
theorem hoHomotopyGroupCommGrp_map_add_topologicalPhases (k : ℤ) (φ ψ : T.topologicalPhases)
    (x : T.madsenTillmann.homotopyGroup k) :
    ((hoHomotopyGroupCommGrp k).map (φ + ψ)).hom x =
      ((hoHomotopyGroupCommGrp k).map φ).hom x * ((hoHomotopyGroupCommGrp k).map ψ).hom x :=
  hoHomotopyGroupCommGrp_map_add k φ ψ x

/-- A topological phase induces the trivial homomorphism on the group `π_k (MTH)` for `k = n` and
for `k > n + 1`: the spectrum `Σ^{n+1} Iℤ(1)` has no homotopy in these degrees. -/
theorem hoHomotopyGroupCommGrp_map_topologicalPhases_eq_one (φ : T.topologicalPhases) (k : ℤ)
    (hk : k = n ∨ (n : ℤ) + 1 < k) (x : T.madsenTillmann.homotopyGroup k) :
    ((hoHomotopyGroupCommGrp k).map φ).hom x = 1 := by
  obtain ⟨c⟩ := nonempty_mulEquiv_homotopyGroup_of_eq
    (SequentialSpectrum.suspension^[n + 1] andersonDual)
    (show k = k - (n + 1 : ℕ) + (n + 1 : ℕ) by ring)
  obtain ⟨e⟩ := nonempty_mulEquiv_homotopyGroup_iterate_suspension andersonDual (n + 1)
    (k - (n + 1 : ℕ))
  have := FurtherNotions.AndersonSpectrumSanity.subsingleton_andersonDual
    (k := k - (n + 1 : ℕ)) (by push_cast; omega) (by push_cast; omega)
  exact @Subsingleton.elim _ (c.trans e).toEquiv.subsingleton _ _

/-- Restriction of topological phases along the stabilisation map `Σᵐ MTH_m → MTH`, to classes
of maps out of the suspended Madsen–Tillmann spectrum of one level `m = n + k`, is additive. -/
theorem map_stabilization_comp_add (k : ℕ) (φ ψ : T.topologicalPhases) :
    toHomotopyCategory.map (T.stabilization k) ≫ (φ + ψ) =
      toHomotopyCategory.map (T.stabilization k) ≫ φ +
        toHomotopyCategory.map (T.stabilization k) ≫ ψ :=
  Preadditive.comp_add _ _ _ _ φ ψ

/-- The restrictions of a topological phase to the levels `Σᵐ MTH_m` are compatible with the
stabilisation maps `Σᵐ MTH_m → Σᵐ⁺¹ MTH_{m+1}`. -/
theorem map_suspensionMap_comp_map_stabilization_comp (k : ℕ) (φ : T.topologicalPhases) :
    toHomotopyCategory.map (T.suspensionMap k) ≫
        toHomotopyCategory.map (T.stabilization (k + 1)) ≫ φ =
      toHomotopyCategory.map (T.stabilization k) ≫ φ :=
  (Category.assoc _ _ _).symm.trans
    (congrArg (fun f => f ≫ (φ : toHomotopyCategory.obj T.madsenTillmann ⟶
        toHomotopyCategory.obj (SequentialSpectrum.suspension^[n + 1] andersonDual)))
      ((toHomotopyCategory.map_comp _ _).symm.trans
        (congrArg toHomotopyCategory.map (SequentialSpectrum.colimitIncl_comp
          T.madsenTillmannSuspension T.suspensionMap k))))

end SymmetryType.Stabilization
