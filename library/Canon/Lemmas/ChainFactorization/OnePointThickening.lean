/-
A field theory with a differential on the category with one object.
-/
import Canon.Lemmas.ChainFactorization.OnePointModules
import Canon.Lemmas.ChainFactorization.ClosedSector.Tensor

/-!
# The regular module thickened by a contractible square-zero ideal

The module `thick` is `ℚ` with an acyclic ideal `ℚ ⟶ ℚ` of degrees one and zero adjoined, on which
the product is zero.  It is a field theory, and the inclusion of the regular module is a
quasi-isomorphism that is no isomorphism.

## Main results

* `ChainFactorization.OnePoint.isHSplit_thick`, `ChainFactorization.OnePoint.isUnital_thick`.
* `ChainFactorization.OnePoint.quasiIso_inclusion`: the inclusion is a quasi-isomorphism.
-/

noncomputable section

namespace ChainFactorization

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory
open scoped TensorProduct

namespace OnePoint

/-- Numbers with a pair of numbers. -/
abbrev Triple : Type := ℚ × (ℚ × ℚ)

/-- The grading: the unit in degree zero, the pair in degrees zero and one. -/
def tripleDeg (n : ℤ) : Submodule ℚ Triple := (deg n).prod (pairDeg n)

/-- Membership in the pieces of the triple. -/
theorem mem_tripleDeg {n : ℤ} {x : Triple} :
    x ∈ tripleDeg n ↔ (n = 0 ∨ x.1 = 0) ∧ (n = 0 ∨ x.2.1 = 0) ∧ (n = 1 ∨ x.2.2 = 0) := by
  simp [tripleDeg, pairDeg, Submodule.mem_prod, mem_deg, sub_eq_zero]

/-- The part of degree zero. -/
def part0 : Triple →ₗ[ℚ] tripleDeg 0 :=
  ((LinearMap.fst ℚ ℚ (ℚ × ℚ)).prod
      ((LinearMap.inl ℚ ℚ ℚ) ∘ₗ (LinearMap.fst ℚ ℚ ℚ) ∘ₗ LinearMap.snd ℚ ℚ (ℚ × ℚ))).codRestrict
    (tripleDeg 0) fun _ => mem_tripleDeg.2 ⟨Or.inl rfl, Or.inl rfl, Or.inr rfl⟩

/-- The part of degree one. -/
def part1 : Triple →ₗ[ℚ] tripleDeg 1 :=
  ((0 : Triple →ₗ[ℚ] ℚ).prod
      ((LinearMap.inr ℚ ℚ ℚ) ∘ₗ (LinearMap.snd ℚ ℚ ℚ) ∘ₗ LinearMap.snd ℚ ℚ (ℚ × ℚ))).codRestrict
    (tripleDeg 1) fun _ => mem_tripleDeg.2 ⟨Or.inr rfl, Or.inr rfl, Or.inl rfl⟩

/-- The decomposition of the triple into its pieces. -/
@[instance_reducible]
def tripleDecomposition : DirectSum.Decomposition tripleDeg :=
  DirectSum.Decomposition.ofLinearMap _
    (DirectSum.lof ℚ ℤ (fun n => tripleDeg n) 0 ∘ₗ part0 +
      DirectSum.lof ℚ ℤ (fun n => tripleDeg n) 1 ∘ₗ part1)
    (by ext <;> simp [part0, part1])
    (by
      refine DirectSum.linearMap_ext ℚ fun i => LinearMap.ext fun z => ?_
      obtain ⟨⟨a, u, v⟩, hz⟩ := z
      obtain ⟨ha, hu, hv⟩ := mem_tripleDeg.1 hz
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.add_apply,
        DirectSum.coeLinearMap_lof]
      rcases eq_or_ne i 0 with rfl | h0
      · obtain rfl : v = 0 := hv.resolve_left (by norm_num)
        have e1 : part1 ((a, u, 0) : Triple) = 0 := Subtype.ext (by simp [part1])
        have e0 : part0 ((a, u, 0) : Triple) = ⟨(a, u, 0), hz⟩ := rfl
        rw [e0, e1, map_zero, add_zero]
      · obtain rfl : a = 0 := ha.resolve_left h0
        obtain rfl : u = 0 := hu.resolve_left h0
        have e0 : part0 ((0, 0, v) : Triple) = 0 := Subtype.ext (by simp [part0])
        rw [e0, map_zero, zero_add]
        rcases eq_or_ne i 1 with rfl | h1
        · exact congrArg _ (Subtype.ext rfl)
        · obtain rfl : v = 0 := hv.resolve_left h1
          rw [show part1 ((0, 0, 0) : Triple) = 0 from map_zero part1,
            show (⟨(0, 0, 0), hz⟩ : tripleDeg i) = 0 from rfl, map_zero, map_zero])

/-- The differential: the element of degree one goes to that of degree zero. -/
def tripleD : Triple →ₗ[ℚ] Triple :=
  (0 : Triple →ₗ[ℚ] ℚ).prod
    ((LinearMap.inl ℚ ℚ ℚ) ∘ₗ (LinearMap.snd ℚ ℚ ℚ) ∘ₗ LinearMap.snd ℚ ℚ (ℚ × ℚ))

/-- The square-zero product. -/
def tripleMul : Triple →ₗ[ℚ] Triple →ₗ[ℚ] Triple :=
  LinearMap.mk₂ ℚ (fun x y => (x.1 * y.1, x.1 • y.2 + y.1 • x.2))
    (fun x x' y => by ext <;> simp <;> ring) (fun r x y => by ext <;> simp <;> ring)
    (fun x y y' => by ext <;> simp <;> ring) (fun r x y => by ext <;> simp <;> ring)

/-- The regular module thickened by the contractible ideal. -/
def thick : LeftModule.{0, 0, 0, 0} ℚ OnePoint where
  obj _ := ModuleCat.of ℚ Triple
  deg _ := tripleDeg
  decomposition _ := tripleDecomposition
  d _ := tripleD
  d_mem := fun {_ p x} h => by
    obtain ⟨-, -, hv⟩ := mem_tripleDeg.1 (show (show Triple from x) ∈ tripleDeg p from h)
    refine mem_tripleDeg.2 ⟨Or.inr rfl, ?_, Or.inr rfl⟩
    rcases hv with rfl | hv
    · exact Or.inl rfl
    · exact Or.inr hv
  d_d _ := rfl
  act := LinearMap.lsmul ℚ Triple
  act_mem := by
    intro _ _ p q φ x hφ hx
    obtain rfl | rfl := (mem_deg.1 hφ : p = 0 ∨ φ = (0 : ℚ))
    · rw [add_zero]; exact Submodule.smul_mem _ _ hx
    · show (0 : ℚ) • (x : Triple) ∈ tripleDeg _
      rw [zero_smul]; exact zero_mem _
  d_act := by
    intro _ _ p φ x hφ
    refine (show ∀ (a : ℚ) (y : Triple), a ∈ deg p → tripleD (a • y) =
      (0 : ℚ) • y + p.negOnePow • (a • tripleD y) from fun a y h => ?_) φ x hφ
    rcases mem_deg.1 h with rfl | rfl <;> simp
  act_id x := one_smul ℚ (x : Triple)
  act_comp φ ψ x := (show ∀ (a b : ℚ) (y : Triple), (a * b) • y = b • (a • y) from
    fun a b y => by rw [smul_smul, mul_comm]) φ ψ x
  μ _ _ := TensorProduct.lift tripleMul
  μ_mem := by
    intro _ _ p q x y hx hy
    refine (show ∀ x y : Triple, x ∈ tripleDeg p → y ∈ tripleDeg q →
      tripleMul x y ∈ tripleDeg (p + q) from fun x y hx hy => ?_) x y hx hy
    obtain ⟨a, u, v⟩ := x
    obtain ⟨b, u', v'⟩ := y
    obtain ⟨ha, hu, hv⟩ := mem_tripleDeg.1 hx
    obtain ⟨hb, hu', hv'⟩ := mem_tripleDeg.1 hy
    refine mem_tripleDeg.2 ⟨?_, ?_, ?_⟩ <;> simp only [tripleMul, LinearMap.mk₂_apply] <;>
      rcases ha with rfl | ha <;> rcases hb with rfl | hb <;> simp_all <;> tauto
  d_μ := by
    intro _ _ p x y hx
    refine (show ∀ x y : Triple, x ∈ tripleDeg p → tripleD (tripleMul x y) =
      tripleMul (tripleD x) y + p.negOnePow • tripleMul x (tripleD y) from
        fun x y hx => ?_) x y hx
    obtain ⟨a, u, v⟩ := x
    obtain ⟨b, u', v'⟩ := y
    obtain ⟨ha, -, -⟩ := mem_tripleDeg.1 hx
    rcases ha with rfl | ha
    · ext <;> simp [tripleMul, tripleD]
      ring
    · simp only at ha
      subst ha
      ext <;> simp [tripleMul, tripleD]
  μ_act := by
    intro _ _ _ _ p q f g x y _ hg
    refine (show ∀ (a b : ℚ) (x y : Triple), b ∈ deg q → tripleMul (a • x) (b • y) =
      (p * q).negOnePow • ((a * b) • tripleMul x y) from fun a b x y h => ?_) f g x y hg
    rcases mem_deg.1 h with rfl | rfl
    · simp only [map_smul, LinearMap.smul_apply, smul_smul, mul_zero, Int.negOnePow_zero, one_smul]
      rw [mul_comm]
    · simp
  μ_assoc x y z := (show ∀ x y z : Triple, (1 : ℚ) • tripleMul (tripleMul x y) z =
      tripleMul x (tripleMul y z) from fun x y z => by
    ext <;> simp [tripleMul] <;> ring) x y z
  μ_braiding := by
    intro _ _ p q x y hx hy
    refine (show ∀ x y : Triple, x ∈ tripleDeg p → y ∈ tripleDeg q → (1 : ℚ) • tripleMul x y =
      (p * q).negOnePow • tripleMul y x from fun x y hx hy => ?_) x y hx hy
    obtain ⟨a, u, v⟩ := x
    obtain ⟨b, u', v'⟩ := y
    obtain ⟨ha, -, -⟩ := mem_tripleDeg.1 hx
    obtain ⟨hb, -, -⟩ := mem_tripleDeg.1 hy
    rcases ha with rfl | ha
    · rw [zero_mul, Int.negOnePow_zero, one_smul, one_smul]
      ext <;> simp [tripleMul] <;> ring
    · rcases hb with rfl | hb
      · rw [mul_zero, Int.negOnePow_zero, one_smul, one_smul]
        ext <;> simp [tripleMul] <;> ring
      · simp only at ha hb
        subst ha hb
        ext <;> simp [tripleMul]

/-- The inclusion of the regular module. -/
def inclusion : regular ⟶ thick :=
  { app := fun _ => LinearMap.inl ℚ ℚ (ℚ × ℚ)
    app_mem := fun {_ p x} hx => mem_tripleDeg.2
      ⟨mem_deg.1 (show (show ℚ from x) ∈ deg p from hx), Or.inr rfl, Or.inr rfl⟩
    d_app := fun x => by
      show ((0 : ℚ), ((0 : ℚ), (0 : ℚ))) = tripleD ((show ℚ from x), 0, 0)
      simp [tripleD]
    app_act := fun φ x => (show ∀ a b : ℚ, ((a * b, 0) : Triple) = a • ((b, 0) : Triple) from
      fun a b => by ext <;> simp) φ x
    app_μ := fun x y => (show ∀ a b : ℚ, ((a * b, 0) : Triple) =
      tripleMul ((a, 0) : Triple) ((b, 0) : Triple) from
      fun a b => by ext <;> simp [tripleMul]) x y }

/-- The inclusion is a quasi-isomorphism. -/
theorem isHomologyIso_inl :
    IsHomologyIso (0 : ℚ →ₗ[ℚ] ℚ) tripleD (LinearMap.inl ℚ ℚ (ℚ × ℚ)) := by
  refine ⟨LinearMap.ext fun x => ?_, fun x _ hr => ?_, fun z hz => ?_⟩
  · ext <;> simp [tripleD]
  · obtain ⟨y, hy⟩ := hr
    exact ⟨0, by simpa [tripleD] using congrArg Prod.fst hy⟩
  · obtain ⟨a, u, v⟩ := z
    have hv : v = 0 := by simpa [tripleD] using hz
    subst hv
    exact ⟨a, rfl, (0, 0, u), by simp [tripleD]⟩

/-- The inclusion is a quasi-isomorphism of modules. -/
theorem quasiIso_inclusion : quasiIso inclusion := fun _ => isHomologyIso_inl

/-- The inclusion is not surjective. -/
theorem not_surjective_inclusion :
    ¬ Function.Surjective (inclusion.app OnePoint.pt) := fun h => by
  obtain ⟨x, hx⟩ := h (((0 : ℚ), ((0 : ℚ), (1 : ℚ))) : Triple)
  exact zero_ne_one (show (0 : ℚ) = 1 from congrArg (fun t : Triple => t.2.2) hx)

/-- The thickened module is unital up to homology. -/
theorem isUnital_thick : HasUnitHomology thick OnePoint.pt := by
  refine ⟨(((1 : ℚ), (0 : ℚ × ℚ)) : Triple), mem_tripleDeg.2 ⟨Or.inl rfl, Or.inr rfl, Or.inr rfl⟩,
    ?_⟩
  have e : LinearMap.toSpanSingleton ℚ Triple (1, 0) = LinearMap.inl ℚ ℚ (ℚ × ℚ) := by
    ext <;> simp
  show IsHomologyIso (0 : ℚ →ₗ[ℚ] ℚ) tripleD (LinearMap.toSpanSingleton ℚ Triple (1, 0))
  rw [e]
  exact isHomologyIso_inl

/-- The thickened module is h-split, by the Künneth theorem for the inclusion. -/
theorem isHSplit_thick : IsHSplit thick := fun a a' => by
  let := thick.decomposition a
  let εA : ℚ →ₗ[ℚ] ℚ := degreeSign regular.toComplexFamily a
  let εA' : Triple →ₗ[ℚ] Triple := degreeSign thick.toComplexFamily a
  have hsign : ∀ {n : ℤ} {x : Triple}, x ∈ tripleDeg n → εA' x = n.negOnePow • x :=
    fun hx => degreeSign_apply thick.toComplexFamily hx
  have hid : εA = LinearMap.id := by
    refine LinearMap.ext fun (x : ℚ) => ?_
    exact (degreeSign_apply regular.toComplexFamily
      (show x ∈ deg 0 from mem_deg.2 (Or.inl rfl))).trans
      (show (0 : ℤ).negOnePow • x = x by rw [Int.negOnePow_zero, one_smul])
  have hparts : ∀ x : Triple, x = ((part0 x : Triple)) + (part1 x : Triple) := fun x => by
    obtain ⟨p, q, r⟩ := x
    ext <;> simp [part0, part1]
  have hε : ∀ x : Triple, εA' x = (x.1, x.2.1, -x.2.2) := fun x => by
    conv_lhs => rw [hparts x]
    rw [map_add, hsign (part0 x).2, hsign (part1 x).2, Int.negOnePow_zero, one_smul,
      Int.negOnePow_one, Units.smul_def]
    ext <;> simp [part0, part1]
  have key := IsHomologyIso.tensorMap (dA := (0 : ℚ →ₗ[ℚ] ℚ)) (dA' := tripleD)
    (dB := (0 : ℚ →ₗ[ℚ] ℚ)) (dB' := tripleD) (εA := εA) (εA' := εA')
    (f := LinearMap.inl ℚ ℚ (ℚ × ℚ)) (g := LinearMap.inl ℚ ℚ (ℚ × ℚ))
    (LinearMap.zero_comp _) (LinearMap.ext fun x => by ext <;> simp [tripleD])
    (LinearMap.zero_comp _) (LinearMap.ext fun x => by ext <;> simp [tripleD])
    (by simp) (LinearMap.ext fun x => by simp [hε, tripleD])
    (LinearMap.ext fun x => by simp [hε])
    (LinearMap.ext fun x => by ext <;> simp [hε, hid]) isHomologyIso_inl isHomologyIso_inl
  refine IsHomologyIso.of_comp_right ?_ key ?_
  · refine TensorProduct.ext' fun x y => ?_
    induction x using DirectSum.Decomposition.inductionOn (ℳ := thick.deg a) with
    | zero => simp
    | add x x' hx hx' =>
      simp only [LinearMap.comp_apply, TensorProduct.add_tmul, map_add] at hx hx' ⊢
      rw [hx, hx']
    | @homogeneous n g =>
      obtain ⟨g, hg⟩ := g
      simp only [LinearMap.comp_apply, tensorD_tmul _ _ hg, Units.smul_def, map_add, map_zsmul,
        thick.d_μ y hg]
  · have hr := isHSplit_regular a a'
    have e : thick.μ a a' ∘ₗ TensorProduct.map (LinearMap.inl ℚ ℚ (ℚ × ℚ))
        (LinearMap.inl ℚ ℚ (ℚ × ℚ)) = LinearMap.inl ℚ ℚ (ℚ × ℚ) ∘ₗ regular.μ a a' :=
      TensorProduct.ext' fun x y => (inclusion.app_μ x y).symm
    exact Eq.mpr (congrArg (IsHomologyIso _ _) e) (hr.comp isHomologyIso_inl)

end OnePoint

end ChainFactorization

end
