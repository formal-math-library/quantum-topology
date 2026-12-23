import Canon.AlgebraicGeometry.Spectral.Moduli.Deformation
import Canon.InfinityCat.ClassifyingDiagram.Sanity
import Canon.Lemmas.ComplementaryLemmas.Spectral.FamilyPoints
import Canon.Lemmas.ComplementaryLemmas.Spectral.ZeroPDivisible
import Canon.Lemmas.ComplementaryLemmas.WeierstrassModuli.Fibred
import Canon.Lemmas.ComplementaryLemmas.WeierstrassModuli.Gluing
import Canon.Lemmas.ComplementaryLemmas.WeierstrassModuli.HomGluing
import Canon.Lemmas.ComplementaryLemmas.WeierstrassModuli.NonfreeLineBundle
import Canon.Lemmas.InfinityCat.CoherentQuasiHorn
import Canon.Lemmas.InfinityCat.CoreKanComplex
import Mathlib.Algebra.DualNumber
import Mathlib.CategoryTheory.FiberedCategory.Fibered
import Mathlib.Tactic.NormNum.Basic

universe u

open CategoryTheory Opposite Simplicial TensorProduct
open scoped CommAlgCat

namespace ComplementaryLemmas.WeierstrassModuli

open WeierstrassCurve LineBundle

section

variable {R : Type u} [CommRing R]

/-- The equation with the coefficients `aᵢ eⁱ`, for a section `e` of a line bundle. -/
def twist {L : Type u} [AddCommGroup L] [Module R L] (e : L) (W : WeierstrassCurve R) :
    WeierstrassCurve (SymmetricAlgebra R L) where
  a₁ := W.a₁ • SymmetricAlgebra.ι R L e ^ 1
  a₂ := W.a₂ • SymmetricAlgebra.ι R L e ^ 2
  a₃ := W.a₃ • SymmetricAlgebra.ι R L e ^ 3
  a₄ := W.a₄ • SymmetricAlgebra.ι R L e ^ 4
  a₆ := W.a₆ • SymmetricAlgebra.ι R L e ^ 6

theorem smul_pow_mem {L : Type u} [AddCommGroup L] [Module R L] (e : L) (a : R) (n : ℕ) :
    a • SymmetricAlgebra.ι R L e ^ n ∈ power R L n :=
  Submodule.smul_mem _ _ (Submodule.pow_mem_pow _ (LinearMap.mem_range_self _ e) n)

theorem map_twist {S L M : Type u} [CommRing S] [AddCommGroup L] [AddCommGroup M] [Module R L]
    [Module S M] {f : R →+* S} {g : L →+ M} (h : ∀ r x, g (r • x) = f r • g x) (e : L)
    (W : WeierstrassCurve R) :
    (twist e W).map (LineBundle.map f g h) = twist (g e) (W.map f) := by
  ext <;> simp [twist, WeierstrassCurve.map, Algebra.smul_def]

/-- The homogeneous form of a coordinate change. -/
def twistChange (C : VariableChange R) : VariableChange (SymmetricAlgebra R R) where
  u := 1
  r := ((C.u⁻¹ : Rˣ).1 ^ 2 * C.r) • SymmetricAlgebra.ι R R 1 ^ 2
  s := ((C.u⁻¹ : Rˣ).1 * C.s) • SymmetricAlgebra.ι R R 1 ^ 1
  t := ((C.u⁻¹ : Rˣ).1 ^ 3 * C.t) • SymmetricAlgebra.ι R R 1 ^ 3

theorem twistChange_smul (C : VariableChange R) (W : WeierstrassCurve R) :
    twistChange C • twist (C.u⁻¹ : Rˣ).1 W = twist (1 : R) (C • W) := by
  have h : SymmetricAlgebra.ι R R (C.u⁻¹ : Rˣ).1 =
      algebraMap R _ (C.u⁻¹ : Rˣ).1 * SymmetricAlgebra.ι R R 1 := by
    rw [← Algebra.smul_def, ← map_smul, smul_eq_mul, mul_one]
  ext <;> simp only [twistChange, twist, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, h, Algebra.smul_def, map_mul, map_add, map_sub, map_pow,
    inv_one, Units.val_one, map_ofNat] <;> ring

theorem exists_change_iff {S : Type u} [CommRing S] (f : R →+* S) (W : WeierstrassCurve R)
    (W' : WeierstrassCurve S) :
    (∃ (g : R →+ S) (h : ∀ r x, g (r • x) = f r • g x) (C : VariableChange (SymmetricAlgebra S S)),
      Submodule.span S (Set.range g) = ⊤ ∧
      C ∈ changes S S ∧
        C • (twist (1 : R) W).map (LineBundle.map f g h) = twist (1 : S) W') ↔
      ∃ C : VariableChange S, C • W.map f = W' := by
  constructor
  · rintro ⟨g, h, C, hg, -, hW⟩
    have hu : IsUnit (g 1) := by
      refine Ideal.span_singleton_eq_top.1 (top_unique (hg.ge.trans (Submodule.span_le.2 ?_)))
      rintro _ ⟨x, rfl⟩
      have hx := h x 1
      rw [smul_eq_mul, mul_one] at hx
      exact hx ▸ Submodule.smul_mem _ _ (Ideal.mem_span_singleton_self _)
    let ev : SymmetricAlgebra S S →+* S := (SymmetricAlgebra.lift LinearMap.id).toRingHom
    have hev (e : S) (V : WeierstrassCurve S) : (twist e V).map ev =
        ⟨e * V.a₁, e ^ 2 * V.a₂, e ^ 3 * V.a₃, e ^ 4 * V.a₄, e ^ 6 * V.a₆⟩ := by
      ext <;> simp [twist, ev, mul_comm]
    refine ⟨C.map ev * ⟨hu.unit⁻¹, 0, 0, 0⟩, ?_⟩
    have h1 := congrArg (WeierstrassCurve.map · ev) hW
    simp only [← map_variableChange, map_twist, hev] at h1
    rw [mul_smul]
    refine Eq.trans (congrArg _ ?_) (h1.trans ?_)
    · ext <;> simp [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
        variableChange_a₆]
    · ext <;> simp
  · rintro ⟨C, rfl⟩
    refine ⟨(AddMonoidHom.mulLeft (C.u⁻¹ : Sˣ).1).comp f.toAddMonoidHom, fun r x => ?_,
      twistChange C, ?_, ⟨rfl, smul_pow_mem _ _ _, smul_pow_mem _ _ _, smul_pow_mem _ _ _⟩, ?_⟩
    · simp [mul_left_comm]
    · refine (Ideal.eq_top_iff_one _).2 ?_
      have h : C.u⁻¹.1 ∈ Ideal.span (Set.range fun x : R => C.u⁻¹.1 * f x) :=
        Ideal.subset_span ⟨1, by simp⟩
      exact C.u.mul_inv ▸ Ideal.mul_mem_left _ C.u.1 h
    · rw [← twistChange_smul, map_twist]
      simp

end

/-- The family of a Weierstrass curve over `R`: the line bundle is trivial. -/
def ofCurve (R : CommRingCat.{u}) (W : WeierstrassCurve R) : Family.{u} where
  R := R
  L := ModuleCat.of R R
  invertible := inferInstanceAs (Module.Invertible R R)
  W := twist (1 : R) W
  mem_power := ⟨smul_pow_mem _ _ _, smul_pow_mem _ _ _, smul_pow_mem _ _ _, smul_pow_mem _ _ _,
    smul_pow_mem _ _ _⟩

/-- The maps between the families of two curves over `f : R → S` are the coordinate changes over
`S`. -/
theorem exists_hom_iff {R S : CommRingCat.{u}} (f : R ⟶ S) (W : WeierstrassCurve R)
    (W' : WeierstrassCurve S) : (∃ φ : ofCurve S W' ⟶ ofCurve R W, Family.Hom.ring φ = f) ↔
      ∃ C : VariableChange S, C • W.map f.hom = W' := by
  rw [← exists_change_iff]
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨φ.line, φ.line_smul, φ.change, φ.span_line, φ.change_mem, φ.smul_map⟩
  · rintro ⟨g, h, C, hg, hC, hW⟩
    exact ⟨⟨f, g, h, hg, C, hC, hW⟩, rfl⟩

theorem exists_smul_pow {R : Type u} [CommRing R] {n : ℕ} {a : SymmetricAlgebra R R}
    (ha : a ∈ power R R n) : ∃ c : R, a = c • SymmetricAlgebra.ι R R 1 ^ n := by
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r => exact ⟨r, by rw [pow_zero, Algebra.algebraMap_eq_smul_one]⟩
  | add x y i _ _ hx hy =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨d, rfl⟩ := hy
    exact ⟨c + d, (add_smul _ _ _).symm⟩
  | mem_mul m hm i x _ hx =>
    obtain ⟨y, rfl⟩ := hm
    obtain ⟨c, rfl⟩ := hx
    refine ⟨y * c, ?_⟩
    rw [pow_succ', mul_smul_comm, mul_comm y, mul_smul, ← smul_mul_assoc y, ← map_smul, smul_eq_mul,
      mul_one]

/-- A family whose line bundle is trivial has a Weierstrass equation over its base ring. -/
theorem exists_ofCurve (X : Family.{u}) {S : CommRingCat.{u}} (f : X.R ⟶ S) (g : X.L →+ S)
    (h : ∀ r x, g (r • x) = f.hom r • g x) (hg : Submodule.span S (Set.range g) = ⊤) :
    ∃ (W : WeierstrassCurve S) (φ : ofCurve S W ⟶ X), φ.ring = f := by
  obtain ⟨h1, h2, h3, h4, h6⟩ := X.mem_power
  obtain ⟨c1, hc1⟩ := exists_smul_pow (map_mem h h1)
  obtain ⟨c2, hc2⟩ := exists_smul_pow (map_mem h h2)
  obtain ⟨c3, hc3⟩ := exists_smul_pow (map_mem h h3)
  obtain ⟨c4, hc4⟩ := exists_smul_pow (map_mem h h4)
  obtain ⟨c6, hc6⟩ := exists_smul_pow (map_mem h h6)
  exact ⟨⟨c1, c2, c3, c4, c6⟩, ⟨f, g, h, hg, 1, one_mem _, (one_smul _ _).trans
    (WeierstrassCurve.ext hc1 hc2 hc3 hc4 hc6)⟩, rfl⟩

/-- Locally on `Spec R`, each family comes from a Weierstrass curve. -/
theorem exists_finset_ofCurve (X : Family.{u}) : ∃ s : Finset X.R, Ideal.span (s : Set X.R) = ⊤ ∧
    ∀ r ∈ s, ∃ (W : WeierstrassCurve (CommRingCat.of (Localization.Away r)))
      (φ : ofCurve _ W ⟶ X), φ.ring = CommRingCat.ofHom (algebraMap _ _) := by
  have := X.invertible
  obtain ⟨s, hs, h⟩ := Module.Invertible.exists_finset_free_localization X.R X.L
  refine ⟨s, hs, fun r hr => ?_⟩
  have := h r hr
  obtain ⟨e⟩ := Module.Invertible.free_iff_linearEquiv.1 this
  let m := LocalizedModule.mkLinearMap (.powers r) X.L
  refine exists_ofCurve X _ (e.toAddMonoidHom.comp m.toAddMonoidHom) (fun a x => ?_) ?_
  · change e (m (a • x)) = algebraMap X.R (Localization.Away r) a • e (m x)
    rw [map_smul, ← algebraMap_smul (Localization.Away r), map_smul]
  · have h1 := span_eq_top_of_isLocalizedModule (Localization.Away r) (.powers r) m
      (v := Set.univ) Submodule.span_univ
    have h2 := congrArg (Submodule.map e.toLinearMap) h1
    rw [Submodule.map_span, Submodule.map_top, LinearEquiv.range, Set.image_univ] at h2
    rw [← h2, ← Set.range_comp]
    rfl

/-- A family with a Weierstrass equation over its base ring has a trivial line bundle. -/
theorem free_of_hom_ofCurve {X : Family.{u}} {W : WeierstrassCurve X.R} (φ : ofCurve X.R W ⟶ X)
    (hφ : φ.ring = 𝟙 X.R) : Module.Free X.R X.L := by
  have := X.invertible
  let l : X.L →+ X.R := φ.line
  have h (r : X.R) (x : X.L) : l (r • x) = r • l x := (φ.line_smul r x).trans (by rw [hφ]; rfl)
  let g : X.L →ₗ[X.R] X.R := { l with map_smul' := h }
  have hg : Function.Surjective g := by
    refine LinearMap.range_eq_top.1 (top_unique (φ.span_line.ge.trans (Submodule.span_le.2 ?_)))
    rintro _ ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  exact .of_equiv (LinearEquiv.ofBijective g (Module.Invertible.bijective_of_surjective hg)).symm

/-- The discriminant is a section of `L^{⊗12}`. -/
theorem Δ_mem_power (X : Family.{u}) : X.W.Δ ∈ power X.R X.L 12 := by
  obtain ⟨h1, h2, h3, h4, h6⟩ := X.mem_power
  have hz (n : ℤ) {m : ℕ} {a : SymmetricAlgebra X.R X.L} (ha : a ∈ power X.R X.L m) :
      n * a ∈ power X.R X.L m := by
    rw [← zsmul_eq_mul]
    exact zsmul_mem ha n
  have b2 : X.W.b₂ ∈ power X.R X.L 2 := by
    convert add_mem (mul_mem_power h1 h1) (hz 4 h2) using 1
    simp [b₂, sq]
  have b4 : X.W.b₄ ∈ power X.R X.L 4 := by
    convert add_mem (hz 2 h4) (mul_mem_power h1 h3) using 1
    simp [b₄]
  have b6 : X.W.b₆ ∈ power X.R X.L 6 := by
    convert add_mem (mul_mem_power h3 h3) (hz 4 h6) using 1
    simp [b₆, sq]
  have b8 : X.W.b₈ ∈ power X.R X.L 8 := by
    have k1 : _ ∈ power X.R X.L 8 := mul_mem_power (mul_mem_power h1 h1) h6
    have k2 : _ ∈ power X.R X.L 8 := hz 4 (mul_mem_power h2 h6)
    have k3 : _ ∈ power X.R X.L 8 := mul_mem_power (mul_mem_power h1 h3) h4
    have k4 : _ ∈ power X.R X.L 8 := mul_mem_power h2 (mul_mem_power h3 h3)
    have k5 : _ ∈ power X.R X.L 8 := mul_mem_power h4 h4
    convert sub_mem (add_mem (sub_mem (add_mem k1 k2) k3) k4) k5 using 1
    simp only [b₈, Int.cast_ofNat]
    ring
  have k1 : _ ∈ power X.R X.L 12 := mul_mem_power (mul_mem_power b2 b2) b8
  have k2 : _ ∈ power X.R X.L 12 := hz 8 (mul_mem_power (mul_mem_power b4 b4) b4)
  have k3 : _ ∈ power X.R X.L 12 := hz 27 (mul_mem_power b6 b6)
  have k4 : _ ∈ power X.R X.L 12 := hz 9 (mul_mem_power (mul_mem_power b2 b4) b6)
  convert add_mem (sub_mem (sub_mem (neg_mem k1) k2) k3) k4 using 1
  simp only [Δ, Int.cast_ofNat]
  ring

/-- Every map of families is strongly cartesian: `M_weier` is fibred in groupoids. -/
theorem isStronglyCartesian {X Y : moduliStack.{u}.obj} (φ : Y ⟶ X) :
    moduliStack.p.IsStronglyCartesian (moduliStack.p.map φ) φ where
  toIsHomLift := .map φ
  universal_property' {Z} k ψ hψ := by
    have hr : ψ.ring = φ.ring ≫ k.unop :=
      (congrArg Quiver.Hom.unop
      (IsHomLift.eq_of_isHomLift moduliStack.p (k ≫ moduliStack.p.map φ) ψ)).symm
    have := X.invertible
    have := Y.invertible
    obtain ⟨q, ⟨hq, hqp⟩, huniq⟩ := existsUnique_line φ.line_smul φ.span_line k.unop.hom ψ.line
      fun r x => by rw [ψ.line_smul, hr]; rfl
    have hmap : (LineBundle.map k.unop.hom q hq).comp
        (LineBundle.map φ.ring.hom φ.line φ.line_smul) =
          LineBundle.map ψ.ring.hom ψ.line ψ.line_smul :=
      hom_ext (fun r => by simp [hr]) fun x => by simp [← hqp]
    let χ : Z ⟶ Y := {
      ring := k.unop
      line := q
      line_smul := hq
      span_line := top_unique (ψ.span_line.ge.trans (Submodule.span_mono (by
        rintro _ ⟨x, rfl⟩
        exact ⟨φ.line x, DFunLike.congr_fun hqp x⟩)))
      change := ψ.change * (φ.change.map (LineBundle.map k.unop.hom q hq))⁻¹
      change_mem := mul_mem ψ.change_mem (inv_mem (map_mem_changes hq φ.change_mem))
      smul_map := by
        rw [← φ.smul_map, ← map_variableChange, mul_smul, inv_smul_smul, WeierstrassCurve.map_map,
          hmap, ψ.smul_map] }
    refine ⟨χ, ⟨.map χ, Family.Hom.ext hr.symm hqp (inv_mul_cancel_right _ _)⟩, ?_⟩
    rintro χ' ⟨hχ, hχφ⟩
    have hk : χ'.ring = k.unop :=
      (congrArg Quiver.Hom.unop (IsHomLift.eq_of_isHomLift moduliStack.p k χ')).symm
    have hl : χ'.line = q := huniq _ ⟨fun s y => by rw [χ'.line_smul, hk],
      congrArg Family.Hom.line hχφ⟩
    have hm : LineBundle.map χ'.ring.hom χ'.line χ'.line_smul = LineBundle.map k.unop.hom q hq :=
      hom_ext (fun r => by simp [hk]) fun x => by simp [hl]
    have hc := congrArg Family.Hom.change hχφ
    change χ'.change * φ.change.map (LineBundle.map _ _ χ'.line_smul) = ψ.change at hc
    exact Family.Hom.ext hk hl (eq_mul_inv_of_mul_eq (hm ▸ hc))

/-- `M_weier` is a fibred category: families of Weierstrass curves can be pulled back. -/
theorem isFibered_moduliStack : moduliStack.{u}.p.IsFibered := by
  refine .of_exists_isStronglyCartesian fun X S f => ?_
  let := f.unop.hom.toAlgebra
  have := X.invertible
  let g : X.L →+ S.unop ⊗[X.R] X.L := (TensorProduct.mk X.R S.unop X.L 1).toAddMonoidHom
  have hg (s : S.unop) (x : X.L) : s ⊗ₜ[X.R] x = s • g x := by
    change _ = s • ((1 : S.unop) ⊗ₜ[X.R] x)
    rw [smul_tmul', smul_eq_mul, mul_one]
  have h (r : X.R) (x : X.L) : g (r • x) = f.unop.hom r • g x := by
    rw [← hg]
    exact (smul_tmul r (1 : S.unop) x).symm.trans (by rw [Algebra.smul_def, mul_one]; rfl)
  let Y : Family.{u} := {
    R := S.unop
    L := ModuleCat.of S.unop (S.unop ⊗[X.R] X.L)
    invertible := inferInstanceAs (Module.Invertible S.unop (S.unop ⊗[X.R] X.L))
    W := X.W.map (LineBundle.map f.unop.hom g h)
    mem_power := ⟨map_mem h X.mem_power.1, map_mem h X.mem_power.2.1, map_mem h X.mem_power.2.2.1,
      map_mem h X.mem_power.2.2.2.1, map_mem h X.mem_power.2.2.2.2⟩ }
  let φ : Y ⟶ X := {
    ring := f.unop
    line := g
    line_smul := h
    span_line := by
      refine Submodule.eq_top_iff'.2 fun y => ?_
      induction y using TensorProduct.induction_on with
      | zero => exact zero_mem _
      | tmul s x => exact hg s x ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
      | add y z hy hz => exact add_mem hy hz
    change := 1
    change_mem := one_mem _
    smul_map := one_smul _ _ }
  exact ⟨Y, φ, isStronglyCartesian φ⟩

end ComplementaryLemmas.WeierstrassModuli

namespace AlgebraicGeometry.Spectral.DeformationSanity

open ComplementaryLemmas.WeierstrassModuli (ofCurve exists_hom_iff)

section PDivisible

open ComplementaryLemmas EInfinityRingSpace InfinityCat SSet

variable {P : Operad.EInfinityPair.{u}} {R : EInfinityRingSpace P} (R₀ : R.Pi0Ring) (p : ℕ)
  [Fact p.Prime]

/-- `M_BT(R)` is a space.
Catalogue: ht-def-moduli-stack-of-p-divisible-groups. -/
theorem kanComplex_pDivisibleModuli : KanComplex (pDivisibleModuli R₀ p) :=
  have : Quasicategory (pDivisibleGroups R₀ p) := (isLocalization_toLocalizedNerve _).1
  kanComplex_core_of_innerHorns _

/-- Every edge of `M_BT(R)` (a map of p-divisible groups) is invertible.
Catalogue: ht-def-moduli-stack-of-p-divisible-groups. -/
theorem nonempty_invStruct_pDivisibleModuli {x y : (pDivisibleModuli R₀ p) _⦋0⦌} (e : Edge x y) :
    Nonempty e.InvStruct :=
  have := kanComplex_pDivisibleModuli R₀ p
  (nonempty_invStruct_of_kanComplex e).map fun I => I.ofEq rfl

variable {R₀ p}

/-- The point of `M_BT(R)` that a p-divisible group over `R` gives. -/
noncomputable def moduliPoint (F : ObjectProperty.FullSubcategory (IsPDivisibleGroup R₀ p)) :
    (pDivisibleModuli R₀ p) _⦋0⦌ :=
  ⟨(toLocalizedNerve (pDivisibleGroupEquivalences R₀ p)).app _ (nerveEquiv.symm (op F)),
    ClassifyingDiagramSanity.core_obj_zero (pDivisibleGroups R₀ p) ▸ trivial⟩

/-- Every point of `M_BT(R)` is joined to one of these.
Catalogue: ht-def-moduli-stack-of-p-divisible-groups. -/
theorem exists_edge_moduliPoint (x : (pDivisibleModuli R₀ p) _⦋0⦌) :
    ∃ F, Nonempty (Edge (moduliPoint F) x) := by
  obtain ⟨F, e, he⟩ := exists_isInvertibleEdge_localizedNerve x.1
  exact ⟨F.unop, ⟨Edge.mk ⟨e.edge, (ClassifyingDiagramSanity.mem_core_obj_one_iff _ _).2
    (isInvertibleEdge_of_edge_eq (f := e) rfl he)⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)⟩⟩

/-- If two p-divisible groups over `R` are joined by a path in `M_BT(R)`, then they have the same
ordinary p-divisible group over `π₀R`.
Catalogue: ht-def-moduli-stack-of-p-divisible-groups. -/
theorem nonempty_iso_of_edge {F F' : ObjectProperty.FullSubcategory (IsPDivisibleGroup R₀ p)}
    (e : Edge (moduliPoint F) (moduliPoint F')) :
    Nonempty ((familyPoints R₀ p).obj (op F.obj) ≅ (familyPoints R₀ p).obj (op F'.obj)) :=
  nonempty_iso_of_localizedNerve _ (isInvertedBy_familyPoints R₀ p) (e := e.map (core _).ι)
    (isInvertibleEdge_of_edge_eq (f := Edge.mk' e.edge.1) rfl
      ((ClassifyingDiagramSanity.mem_core_obj_one_iff _ _).1 e.edge.2))

variable (R₀ p) in
/-- Over a nonzero ring spectrum `ℚ_p/ℤ_p` and zero are different points of `M_BT(R)`.
Catalogue: ht-def-moduli-stack-of-p-divisible-groups. -/
theorem isEmpty_edge_constant [Nontrivial R₀.ring] :
    IsEmpty (Edge (moduliPoint ⟨_, isPDivisibleGroup_constantTorsion R₀ p⟩)
      (moduliPoint ⟨_, isPDivisibleGroup_zeroTorsion R₀ p⟩)) :=
  ⟨fun e => (nonempty_iso_of_edge e).elim (isEmpty_iso_zeroTorsion R₀ p).false⟩

end PDivisible

/-- The cuspidal cubic `y² = x³` over `ℚ` (`Δ = 0`). -/
def cusp : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, 0⟩

/-- The elliptic curve `y² = x³ - x` over `ℚ` (`Δ = 64`). -/
def smoothCurve : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩

/-- Two Weierstrass curves over `R` are related by a map of `M_weier` over the identity of `Spec R`
exactly when a coordinate change carries one to the other (the fibre is the action groupoid).
Catalogue: ht-def-moduli-stack-of-weierstrass-curves. -/
theorem exists_hom_over_id_iff (R : CommRingCat.{u}) (W W' : WeierstrassCurve R) :
    (∃ f : ofCurve R W' ⟶ ofCurve R W, WeierstrassCurve.Family.Hom.ring f = 𝟙 R) ↔
      ∃ C : WeierstrassCurve.VariableChange R, C • W = W' :=
  exists_hom_iff (𝟙 R) W W'

/-- No map of `M_weier` joins the cuspidal cubic `y² = x³` to the elliptic curve `y² = x³ - x`
over `ℚ`: coordinate changes and base change preserve `Δ = 0`.
Catalogue: ht-def-moduli-stack-of-weierstrass-curves. -/
theorem isEmpty_hom_cusp_smoothCurve :
    IsEmpty (ofCurve (CommRingCat.of ℚ) cusp ⟶ ofCurve (CommRingCat.of ℚ) smoothCurve) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨C, hC⟩ := (exists_hom_iff _ _ _).1 ⟨f, rfl⟩
  have h := congr_arg WeierstrassCurve.Δ hC
  have h₁ : smoothCurve.Δ = 64 := by
    norm_num [smoothCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  have h₀ : cusp.Δ = 0 := by
    norm_num [cusp, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num [WeierstrassCurve.variableChange_Δ, WeierstrassCurve.map_Δ, h₁, h₀] at h

/-- The universal Weierstrass curve `y² + a₁xy + a₃y = x³ + a₂x² + a₄x + a₆` over
`ℤ[a₁, a₂, a₃, a₄, a₆]`, whose spectrum is the atlas of `M_weier`.
Catalogue: ht-def-moduli-stack-of-weierstrass-curves. -/
noncomputable def universalFamily : WeierstrassCurve.Family.{0} :=
  ofCurve (CommRingCat.of (MvPolynomial (Fin 5) ℤ)) ⟨.X 0, .X 1, .X 2, .X 3, .X 4⟩

/-- The ring map `ℤ[a₁, a₂, a₃, a₄, a₆] → ℚ` evaluating at `(0, 0, 0, -1, 0)`, the
coefficients of `y² = x³ - x`. -/
noncomputable def smoothCurveEval : CommRingCat.of (MvPolynomial (Fin 5) ℤ) ⟶ CommRingCat.of ℚ :=
  CommRingCat.ofHom (MvPolynomial.eval₂Hom (Int.castRingHom ℚ) ![0, 0, 0, -1, 0])

/-- The elliptic curve `y² = x³ - x` over `ℚ` is the pull-back of the universal Weierstrass curve
along `(a₁, a₂, a₃, a₄, a₆) ↦ (0, 0, 0, -1, 0)`.
Catalogue: ht-def-moduli-stack-of-weierstrass-curves. -/
theorem exists_smoothCurveClassifyingHom :
    ∃ f : ofCurve (CommRingCat.of ℚ) smoothCurve ⟶ universalFamily,
      WeierstrassCurve.Family.Hom.ring f = smoothCurveEval := by
  refine (exists_hom_iff smoothCurveEval _ _).2 ⟨1, ?_⟩
  rw [one_smul]
  ext <;> simp [smoothCurveEval, smoothCurve]

/-- The invariant differentials of a family need not be free: over `ℤ[√-5]` they can be the ideal
`(2, 1 + √-5)`.
Catalogue: ht-def-moduli-stack-of-weierstrass-curves. -/
theorem exists_not_free : ∃ X : WeierstrassCurve.Family.{0}, ¬ Module.Free X.R X.L := by
  obtain ⟨L, _, _, hL, hfree⟩ := ComplementaryLemmas.NonfreeLineBundle.exists_invertible_not_free
  exact ⟨⟨.of (ℤ√(-5)), .of _ L, ⟨0, 0, 0, 0, 0⟩, zero_mem _, zero_mem _, zero_mem _, zero_mem _,
    zero_mem _⟩, hfree⟩

/-- Descent of curves: if `r` and `s` generate the unit ideal of `R`, two objects of `M_weier` over
`R_r` and `R_s` with a common restriction to `R_rs` are restrictions of an object over `R`.
Catalogue: ht-def-moduli-stack-of-weierstrass-curves. -/
theorem exists_moduliStack_glue {R : CommRingCat.{u}} {r s : R} (hrs : IsCoprime r s)
    {X Y Z : WeierstrassCurve.Family.{u}} {x : R ⟶ X.R} {y : R ⟶ Y.R} (a : Z ⟶ X) (b : Z ⟶ Y)
    (hab : x ≫ a.ring = y ≫ b.ring) (hx : letI := x.hom.toAlgebra; IsLocalization.Away r X.R)
    (hy : letI := y.hom.toAlgebra; IsLocalization.Away s Y.R)
    (hz : letI := (x ≫ a.ring).hom.toAlgebra; IsLocalization.Away (r * s) Z.R) :
    ∃ (G : WeierstrassCurve.moduliStack.{u}.obj) (α : X ⟶ G) (β : Y ⟶ G),
      WeierstrassCurve.moduliStack.p.IsHomLift x.op α ∧
        WeierstrassCurve.moduliStack.p.IsHomLift y.op β ∧ a ≫ α = b ≫ β :=
  ComplementaryLemmas.WeierstrassModuli.exists_glue hrs a b hab hx hy hz

/-- Descent of maps: a map out of an object `G` of `M_weier` over `R` is the same as maps out of its
restrictions to `R_r` and `R_s` that agree over `R_rs`.
Catalogue: ht-def-moduli-stack-of-weierstrass-curves. -/
theorem existsUnique_moduliStack_hom {G H X Y Z : WeierstrassCurve.moduliStack.{u}.obj}
    {a : Z ⟶ X} {b : Z ⟶ Y} {α : X ⟶ G} {β : Y ⟶ G} (h : a ≫ α = b ≫ β) {r s : G.R}
    (hrs : IsCoprime r s) (hx : letI := α.ring.hom.toAlgebra; IsLocalization.Away r X.R)
    (hy : letI := β.ring.hom.toAlgebra; IsLocalization.Away s Y.R)
    (hz : letI := (α.ring ≫ a.ring).hom.toAlgebra; IsLocalization.Away (r * s) Z.R)
    {φ : X ⟶ H} {ψ : Y ⟶ H} (hφψ : a ≫ φ = b ≫ ψ) : ∃! χ : G ⟶ H, α ≫ χ = φ ∧ β ≫ χ = ψ :=
  ComplementaryLemmas.WeierstrassModuli.existsUnique_desc h hrs hx hy hz hφψ

section NatKer

variable {C : Type*} [Category C] {F G : C ⥤ AddCommGrpCat.{u}} (α : F ⟶ G)

/-- The inclusion `natKer α ⟶ F` of the pointwise kernel. -/
def natKerι : AddCommGrpCat.natKer α ⟶ F where
  app _ := AddCommGrpCat.ofHom (AddSubgroup.subtype _)
  naturality _ _ _ := rfl

/-- `natKer α` with its inclusion, as a kernel fork of `α`. -/
def natKerFork : Limits.KernelFork α :=
  Limits.KernelFork.ofι (natKerι α) (by ext c x; exact x.2)

/-- The pointwise kernel is a kernel in the functor category `C ⥤ AddCommGrpCat`. -/
def natKerIsLimit : Limits.IsLimit (natKerFork α) :=
  Limits.Fork.IsLimit.mk _
    (fun s => {
      app c := AddCommGrpCat.ofHom ((s.ι.app c).hom.codRestrict _ fun x => by
        have h := congr_arg (fun t : s.pt ⟶ G => (t.app c).hom x) (Limits.KernelFork.condition s)
        simp only [NatTrans.comp_app, NatTrans.app_zero, AddCommGrpCat.hom_comp,
          AddCommGrpCat.hom_zero, AddMonoidHom.comp_apply, AddMonoidHom.zero_apply] at h
        exact AddMonoidHom.mem_ker.2 h)
      naturality _ _ f := by
        ext x
        apply Subtype.ext
        exact congr_arg (fun t => t.hom x) (s.ι.naturality f) })
    (fun _ => rfl)
    (fun s m h => by
      ext c x
      apply Subtype.ext
      exact congr_arg (fun t : s.pt ⟶ F => (t.app c).hom x) h)

/-- The pointwise kernel `natKer α` is Mathlib's kernel `Limits.kernel α` in the functor category
`C ⥤ AddCommGrpCat` (abelian, `functorCategoryAbelian`).
Catalogue: ht-def-invariant-differentials-of-an-abelian-variety. -/
noncomputable def natKerIsoKernel : AddCommGrpCat.natKer α ≅ Limits.kernel α :=
  (natKerIsLimit α).conePointUniqueUpToIso (Limits.limit.isLimit _)

/-- `natKer α ≅ Limits.kernel α`: the library's pointwise kernel agrees with Mathlib's.
Catalogue: ht-def-invariant-differentials-of-an-abelian-variety. -/
theorem nonempty_natKer_iso_kernel : Nonempty (AddCommGrpCat.natKer α ≅ Limits.kernel α) :=
  ⟨natKerIsoKernel α⟩

end NatKer

section DualNumber

variable (R : Type u) [CommRing R]

/-- `R ⊕ R` (with the scoped `CommAlgCat.moduleOp`) and `DualNumber R` (with Mathlib's
`Semiring.toOppositeModule`) are the same `R`-algebra; the identity on carriers. -/
def sqZeroExtFunctorObjAlgEquivDualNumber :
    CommAlgCat.sqZeroExtFunctor.obj (ModuleCat.of R R) ≃ₐ[R] DualNumber R where
  toFun x := ((TrivSqZeroExt.fst x, TrivSqZeroExt.snd x) : TrivSqZeroExt R R)
  invFun x := ((TrivSqZeroExt.fst x, TrivSqZeroExt.snd x) : TrivSqZeroExt R (ModuleCat.of R R))
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · rfl
    · change x.fst * y.snd + y.fst * x.snd = x.fst * y.snd + x.snd * y.fst
      rw [mul_comm y.fst]
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The bridge across the instance diamond of the module docstring: `sqZeroExtFunctor` at `R` is
`R[ε] = DualNumber R`, as an `R`-algebra (not definitionally: the right `R`-actions differ).
Catalogue: ht-def-invariant-differentials-of-an-abelian-variety. -/
def sqZeroExtFunctorObjIsoDualNumber :
    CommAlgCat.sqZeroExtFunctor.obj (ModuleCat.of R R) ≅ CommAlgCat.of R (DualNumber R) :=
  CommAlgCat.isoMk (sqZeroExtFunctorObjAlgEquivDualNumber R)

/-- `R ⊕ R ≅ R[ε]` as commutative `R`-algebras.
Catalogue: ht-def-invariant-differentials-of-an-abelian-variety. -/
theorem nonempty_sqZeroExtFunctor_obj_iso_dualNumber :
    Nonempty (CommAlgCat.sqZeroExtFunctor.obj (ModuleCat.of R R) ≅
      CommAlgCat.of R (DualNumber R)) :=
  ⟨sqZeroExtFunctorObjIsoDualNumber R⟩

end DualNumber

variable {R : Type u} [CommRing R]

/-- The additive group `G_a`, `A ↦ (A, +)`. -/
def additiveGroup (R : Type u) [CommRing R] : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u} where
  obj A := AddCommGrpCat.of A
  map f := AddCommGrpCat.ofHom f.hom.toRingHom.toAddMonoidHom
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- The trivial group functor `A ↦ 0`, the points of `Spec R`. -/
abbrev trivialGroup (R : Type u) [CommRing R] : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u} :=
  (Functor.const _).obj (AddCommGrpCat.of PUnit.{u + 1})

/-- `G_a` with `ω = R`: `Hom_R(R, M) ≅ ker(R ⊕ M → R)`, `g ↦ (0, g 1)`, naturally in
`M`. -/
def invariantDifferentialsAdditiveGroup (R : Type u) [CommRing R] :
    CommAlgCat.InvariantDifferentials (additiveGroup R) :=
  ⟨ModuleCat.of R R, NatIso.ofComponents (fun M => AddEquiv.toAddCommGrpIso
    { toFun := fun g => ⟨TrivSqZeroExt.inr (ModuleCat.Hom.hom (g : ModuleCat.of R R ⟶ M) 1),
        TrivSqZeroExt.fst_inr R (ModuleCat.Hom.hom (g : ModuleCat.of R R ⟶ M) 1)⟩
      invFun := fun x => ModuleCat.ofHom (LinearMap.toSpanSingleton R M x.1.snd)
      left_inv := fun g => ModuleCat.hom_ext (LinearMap.ext_ring (by simp))
      right_inv := fun x => Subtype.ext (TrivSqZeroExt.ext
        ((TrivSqZeroExt.fst_inr _ _).trans (AddMonoidHom.mem_ker.1 x.2).symm) (by simp))
      map_add' := fun g h => Subtype.ext (by
        change TrivSqZeroExt.inr (ModuleCat.Hom.hom g 1 + ModuleCat.Hom.hom h 1) =
          TrivSqZeroExt.inr (ModuleCat.Hom.hom g 1) + TrivSqZeroExt.inr (ModuleCat.Hom.hom h 1)
        rw [TrivSqZeroExt.inr_add]
        rfl) })
    fun {M M'} f => AddCommGrpCat.ext fun g => Subtype.ext
      (TrivSqZeroExt.map_inr (ModuleCat.Hom.hom f)
        (ModuleCat.Hom.hom (g : ModuleCat.of R R ⟶ M) 1)).symm⟩

/-- The additive group `G_a` has invariant differentials (`ω = R`), so
`nonempty_cotangent_iso_additiveGroup` and `finrank_cotangent_additiveGroup_int` are not vacuous.
Catalogue: ht-def-invariant-differentials-of-an-abelian-variety. -/
theorem nonempty_invariantDifferentials_additiveGroup :
    Nonempty (CommAlgCat.InvariantDifferentials (additiveGroup R)) :=
  ⟨invariantDifferentialsAdditiveGroup R⟩

/-- The trivial group (`Spec R`) with `ω = 0`: `Hom_R(0, M) = 0 = ker(0 → 0)`. -/
def invariantDifferentialsTrivialGroup (R : Type u) [CommRing R] :
    CommAlgCat.InvariantDifferentials (trivialGroup R) where
  cotangent := ModuleCat.of R PUnit.{u + 1}
  corepresents := NatIso.ofComponents (fun M => AddEquiv.toAddCommGrpIso
    { toFun := fun _ => 0
      invFun := fun _ => 0
      left_inv := fun g => ModuleCat.hom_ext (LinearMap.ext fun x => by
        obtain rfl : x = 0 := Subsingleton.elim _ _
        exact (map_zero (ModuleCat.Hom.hom g)).symm)
      right_inv := fun _ => Subtype.ext (Subsingleton.elim (α := PUnit.{u + 1}) _ _)
      map_add' := fun _ _ => (add_zero 0).symm })
    fun _ => AddCommGrpCat.ext fun _ => Subtype.ext (Subsingleton.elim (α := PUnit.{u + 1}) _ _)

/-- The degenerate witness: the trivial group over `ℤ` (`Spec ℤ`, dimension zero), `ω = 0`.
Catalogue: ht-def-invariant-differentials-of-an-abelian-variety. -/
def invariantDifferentialsTrivialGroupInt : CommAlgCat.InvariantDifferentials (trivialGroup ℤ) :=
  invariantDifferentialsTrivialGroup ℤ

/-- The trivial group functor has invariant differentials (`ω = 0`), so the next proposition is not
vacuous.
Catalogue: ht-def-invariant-differentials-of-an-abelian-variety. -/
theorem nonempty_invariantDifferentials_trivialGroup :
    Nonempty (CommAlgCat.InvariantDifferentials (trivialGroup R)) :=
  ⟨invariantDifferentialsTrivialGroup R⟩

/-- The trivial group (`Spec R`, dimension zero) has `ω = 0`.
Catalogue: ht-def-invariant-differentials-of-an-abelian-variety. -/
theorem subsingleton_cotangent_trivialGroup
    (D : CommAlgCat.InvariantDifferentials (trivialGroup R)) : Subsingleton D.cotangent := by
  have h : (𝟙 D.cotangent : D.cotangent ⟶ D.cotangent) = 0 :=
    (D.corepresents.app D.cotangent).addCommGroupIsoToAddEquiv.injective
      (Subtype.ext (Subsingleton.elim (α := PUnit.{u + 1}) _ _))
  have hx : ∀ z : D.cotangent, z = 0 := fun z => by
    simpa using congr_arg (fun g : D.cotangent ⟶ D.cotangent => g.hom z) h
  exact ⟨fun x y => by rw [hx x, hx y]⟩

/-- `ω` is determined up to isomorphism by the group (Yoneda).
Catalogue: ht-def-invariant-differentials-of-an-abelian-variety. -/
theorem nonempty_iso_cotangent {Y : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u}}
    (D D' : CommAlgCat.InvariantDifferentials Y) : Nonempty (D.cotangent ≅ D'.cotangent) :=
  ⟨((Functor.FullyFaithful.ofFullyFaithful preadditiveCoyoneda).preimageIso
    (D.corepresents ≪≫ D'.corepresents.symm)).unop.symm⟩

/-- The additive group `G_a` (dimension one) has `ω ≅ R`: every `InvariantDifferentials` structure
for `G_a` has module isomorphic to `R`. `G_a` is not an abelian variety.
Catalogue: ht-def-invariant-differentials-of-an-abelian-variety. -/
theorem nonempty_cotangent_iso_additiveGroup
    (D : CommAlgCat.InvariantDifferentials (additiveGroup R)) :
    Nonempty (D.cotangent ≅ ModuleCat.of R R) :=
  nonempty_iso_cotangent D (invariantDifferentialsAdditiveGroup R)

/-- The additive group `G_a` over `ℤ` (relative dimension one) has `ω` free of rank one:
`finrank ℤ ω = 1` for every `InvariantDifferentials` structure on `G_a` over `ℤ`. It is the affine
rank-one analogue of the fact that an elliptic curve over a field has one-dimensional `ω`.
Catalogue: ht-def-invariant-differentials-of-an-abelian-variety. -/
theorem finrank_cotangent_additiveGroup_int
    (D : CommAlgCat.InvariantDifferentials (additiveGroup ℤ)) :
    Module.finrank ℤ D.cotangent = 1 := by
  obtain ⟨e⟩ := nonempty_cotangent_iso_additiveGroup D
  rw [e.toLinearEquiv.finrank_eq]
  exact Module.finrank_self ℤ

/-- `E_0 = 0`: for `N = 0` the map `Y(A ⊕ (A ⊗_R 0)) → Y(A)` is injective, so its fibre vanishes.
Catalogue: ht-con-e-n-functor. -/
theorem subsingleton_sqZeroFibre_zero (Y : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u})
    (A : CommAlgCat.{u} R) :
    Subsingleton ((CommAlgCat.sqZeroFibre Y (ModuleCat.of R PUnit.{u + 1})).obj A) := by
  let N := ModuleCat.of R PUnit.{u + 1}
  let t : A ⟶ (CommAlgCat.sqZeroBaseChange N).obj A :=
    CommAlgCat.ofHom Algebra.TensorProduct.includeLeft
  have ht : (CommAlgCat.sqZeroRetraction N).app A ≫ t = 𝟙 _ := by
    apply CommAlgCat.hom_ext
    apply Algebra.TensorProduct.ext
    · apply AlgHom.ext
      intro a
      change (a * Algebra.ofId R A (TrivSqZeroExt.fst (1 : TrivSqZeroExt R N))) ⊗ₜ[R]
        (1 : TrivSqZeroExt R N) = a ⊗ₜ[R] (1 : TrivSqZeroExt R N)
      rw [TrivSqZeroExt.fst_one, map_one, mul_one]
    · apply AlgHom.ext
      intro x
      change (1 * Algebra.ofId R A x.fst) ⊗ₜ[R] (1 : TrivSqZeroExt R N) = (1 : A) ⊗ₜ[R] x
      rw [one_mul, Algebra.ofId_apply, Algebra.TensorProduct.tmul_one_eq_one_tmul,
        TrivSqZeroExt.algebraMap_eq_inl]
      congr 1
  have key : ∀ z : (CommAlgCat.sqZeroFibre Y N).obj A, z = 0 := fun z => by
    have hz : (Y.map ((CommAlgCat.sqZeroRetraction N).app A)).hom z.1 = 0 := z.2
    have h₁ := congr_arg (fun g => (Y.map g).hom z.1) ht
    simp only [Functor.map_comp, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply, hz,
      map_zero] at h₁
    exact Subtype.ext ((congr_arg (fun g => AddCommGrpCat.Hom.hom g z.1) (Y.map_id _)).symm.trans
      h₁.symm)
  exact ⟨fun x y => by rw [key x, key y]⟩

/-- For `G_a` over `ℤ` and `N = ℤ`, `E_N(ℤ) ≠ 0`: it contains `ε = 1 ⊗ (0, 1)`, the tangent vector
of `ℤ[ε]/ε²`.
Catalogue: ht-con-e-n-functor. -/
theorem exists_ne_zero_sqZeroFibre_additiveGroup :
    ∃ x : (CommAlgCat.sqZeroFibre (additiveGroup ℤ) (ModuleCat.of ℤ ℤ)).obj (CommAlgCat.of ℤ ℤ),
      x ≠ 0 := by
  refine ⟨⟨(1 : ℤ) ⊗ₜ[ℤ] (TrivSqZeroExt.inr (1 : ℤ) : TrivSqZeroExt ℤ (ModuleCat.of ℤ ℤ)), ?_⟩, ?_⟩
  · show (1 : ℤ) * Algebra.ofId ℤ ℤ
      (TrivSqZeroExt.fst (TrivSqZeroExt.inr (1 : ℤ) : TrivSqZeroExt ℤ (ModuleCat.of ℤ ℤ))) = 0
    simp
  · intro h
    have h₂ : (1 : ℤ) ⊗ₜ[ℤ] (TrivSqZeroExt.inr (1 : ℤ) : TrivSqZeroExt ℤ (ModuleCat.of ℤ ℤ)) = 0 :=
      congr_arg Subtype.val h
    have h' := congr_arg (fun z => TrivSqZeroExt.snd
      (Algebra.TensorProduct.lid ℤ (TrivSqZeroExt ℤ (ModuleCat.of ℤ ℤ)) z)) h₂
    simp [Algebra.TensorProduct.lid_tmul] at h'

end AlgebraicGeometry.Spectral.DeformationSanity
