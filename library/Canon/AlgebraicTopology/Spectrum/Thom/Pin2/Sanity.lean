import Canon.AlgebraicTopology.Spectrum.Thom.Pin2
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Canon.Topology.VectorBundle.Classical.DoubleCover

universe w v u

open CategoryTheory Limits Pretriangulated

noncomputable section

namespace Quaternion

/-- The quaternion `j`. -/
def sanityJQuat : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

/-- `j` as an element of Pin(2). -/
def sanityPin2J : pin2 := ⟨⟨sanityJQuat, by
  have a1 : sanityJQuat.re = 0 := rfl
  have a2 : sanityJQuat.imI = 0 := rfl
  have a3 : sanityJQuat.imJ = 1 := rfl
  have a4 : sanityJQuat.imK = 0 := rfl
  exact Unitary.mem_iff.2 ⟨(by ext <;> simp [re_mul, imI_mul, imJ_mul, imK_mul, a1, a2, a3, a4]),
    (by ext <;> simp [re_mul, imI_mul, imJ_mul, imK_mul, a1, a2, a3, a4])⟩⟩, Or.inr ⟨rfl, rfl⟩⟩

/-- Degenerate: `S(H⁰)` is empty. Catalogue: ht-con-classifying-space-of-a-compact-lie-group. -/
theorem unitSphereH_zero_isEmpty : IsEmpty (unitSphereH 0).V :=
  ⟨fun x => by simpa using (x : {x : Fin 0 → ℍ[ℝ] // ∑ i, ‖x i‖ ^ 2 = 1}).2⟩

/-- `Pin(2)` acts freely on `S(Hⁿ)`. Catalogue: ht-con-classifying-space-of-a-compact-lie-group. -/
theorem unitSphereH_free (n : ℕ) (q : pin2) (x : {x : Fin n → ℍ[ℝ] // ∑ i, ‖x i‖ ^ 2 = 1})
    (h : TopCat.Hom.hom ((unitSphereH n).ρ q) x = x) : q = 1 := by
  obtain ⟨i, hi⟩ : ∃ i, x.1 i ≠ 0 := by
    by_contra hc
    simp only [not_exists, ne_eq, not_not] at hc
    have := x.2
    simp [hc] at this
  have h1 : (q : ℍ[ℝ]) * x.1 i = x.1 i :=
    congrArg (fun y : {x : Fin n → ℍ[ℝ] // ∑ i, ‖x i‖ ^ 2 = 1} => y.1 i) h
  exact Subtype.ext (Subtype.ext (mul_right_cancel₀ hi (h1.trans (one_mul _).symm)))

/-- `ℍ^ℕ ∖ 0` with `Pin(2)` acting by left multiplication on each coordinate (free). -/
def sanityNzSpace : Action TopCat.{0} pin2 where
  V := TopCat.of {x : ℕ → ℍ[ℝ] // x ≠ 0}
  ρ :=
    { toFun q := TopCat.ofHom ⟨fun x => ⟨fun i => (q : ℍ[ℝ]) * x.1 i, fun h => x.2 (funext fun i =>
          (mul_eq_zero.1 (congrFun h i)).resolve_left (by
            intro h0; have := CStarRing.norm_coe_unitary (q : unitary ℍ[ℝ]); simp_all))⟩,
        Continuous.subtype_mk (continuous_pi fun i => (continuous_const.mul
          ((continuous_apply i).comp continuous_subtype_val) : Continuous fun y :
            {y : ℕ → ℍ[ℝ] // y ≠ 0} => (q : ℍ[ℝ]) * y.1 i)) _⟩
      map_one' := TopCat.ext fun x => Subtype.ext (funext fun i => one_mul (x.1 i))
      map_mul' q r := TopCat.ext fun x => Subtype.ext (funext fun i => mul_assoc _ _ (x.1 i)) }

/-- The equivariant map `S(Hⁿ) → ℍ^ℕ ∖ 0`, extending by zero. -/
def sanityToNz (n : ℕ) : unitSphereH n ⟶ sanityNzSpace where
  hom := TopCat.ofHom ⟨fun x => ⟨fun i => if h : i < n then x.1 ⟨i, h⟩ else 0, fun h0 => by
      have := x.2
      have hz : ∀ i : Fin n, x.1 i = 0 := fun i => by simpa [i.2] using congrFun h0 i
      simp [hz] at this⟩,
    Continuous.subtype_mk (continuous_pi fun i => by
      by_cases h : i < n
      · simp only [h, dif_pos]; exact (continuous_apply _).comp continuous_subtype_val
      · simp only [h, dif_neg, not_false_eq_true]; exact continuous_const) _⟩
  comm q := by
    ext x
    refine Subtype.ext (funext fun i => ?_)
    change (if h : i < n then (q : ℍ[ℝ]) * x.1 ⟨i, h⟩ else 0) =
      (q : ℍ[ℝ]) * (if h : i < n then x.1 ⟨i, h⟩ else 0)
    split_ifs <;> simp only [mul_zero]

/-- The cocone `S(Hⁿ) → ℍ^ℕ ∖ 0` under the sequence defining `S(∞H)`. -/
def sanityNzCocone : Cocone (Functor.ofSequence unitSphereHIncl) where
  pt := sanityNzSpace
  ι := NatTrans.ofSequence sanityToNz fun n => by
    ext x
    rw [Functor.ofSequence_map_homOfLE_succ]
    refine Subtype.ext (funext fun i => ?_)
    change (if h : i < n + 1 then (Fin.snoc x.1 0 : Fin (n + 1) → ℍ[ℝ]) ⟨i, h⟩ else 0) =
      (if h : i < n then x.1 ⟨i, h⟩ else 0)
    rcases lt_trichotomy i n with h | rfl | h
    · rw [dif_pos (by omega), dif_pos h]
      exact Fin.snoc_castSucc (α := fun _ => ℍ[ℝ]) (p := x.1) (x := 0) ⟨i, h⟩
    · rw [dif_pos (by omega), dif_neg (lt_irrefl _)]
      exact Fin.snoc_last (α := fun _ => ℍ[ℝ]) (p := x.1) (x := 0)
    · rw [dif_neg (by omega), dif_neg (by omega)]

/-- The colimit injections `S(Hⁿ) → S(∞H)` are injective.
Catalogue: ht-con-classifying-space-of-a-compact-lie-group. -/
theorem pin2UniversalSpace_ι_injective (n : ℕ) :
    Function.Injective (colimit.ι (Functor.ofSequence unitSphereHIncl) n).hom := by
  intro x y h
  have h' := congrArg (colimit.desc _ sanityNzCocone).hom h
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Action.comp_hom,
    colimit.ι_desc] at h'
  change (sanityToNz n).hom x = (sanityToNz n).hom y at h'
  refine Subtype.ext (funext fun i => ?_)
  have := congrArg (fun z : {x : ℕ → ℍ[ℝ] // x ≠ 0} => z.1 i.1) h'
  change (if h : i.1 < n then x.1 ⟨i.1, h⟩ else 0) =
    (if h : i.1 < n then y.1 ⟨i.1, h⟩ else 0) at this
  rwa [dif_pos i.2, dif_pos i.2] at this

/-- `S(∞H)` is nonempty (while `S(H⁰)` is empty).
Catalogue: ht-con-classifying-space-of-a-compact-lie-group. -/
theorem pin2UniversalSpace_nonempty : Nonempty pin2UniversalSpace.V :=
  ⟨(colimit.ι (Functor.ofSequence unitSphereHIncl) 1).hom ⟨fun _ => 1, by simp⟩⟩

/-- `Pin(2)` acts freely on `S(∞H)`.
Catalogue: ht-con-classifying-space-of-a-compact-lie-group. -/
theorem pin2UniversalSpace_free (q : pin2) (x : pin2UniversalSpace.V)
    (h : TopCat.Hom.hom (pin2UniversalSpace.ρ q) x = x) : q = 1 := by
  let f := colimit.desc _ sanityNzCocone
  have hf : TopCat.Hom.hom (sanityNzSpace.ρ q) (f.hom x) = f.hom x :=
    (ConcreteCategory.congr_hom (f.comm q) x).symm.trans (congrArg f.hom h)
  obtain ⟨i, hi⟩ : ∃ i, (f.hom x).1 i ≠ 0 := by
    by_contra hc; push Not at hc; exact (f.hom x).2 (funext hc)
  have h1 : (q : ℍ[ℝ]) * (f.hom x).1 i = (f.hom x).1 i := congrArg (fun y => y.1 i) hf
  exact Subtype.ext (Subtype.ext (mul_right_cancel₀ hi (h1.trans (one_mul _).symm)))

/-- `ρ(gh)x = ρ(g)(ρ(h)x)`. -/
theorem sanityρ_mul_apply {G : Type} [Monoid G] (X : Action TopCat.{0} G) (g h : G) (x : X.V) :
    (X.ρ (g * h)).hom x = (X.ρ g).hom ((X.ρ h).hom x) := by
  rw [map_mul]; rfl

/-- `ρ(1)x = x`. -/
theorem sanityρ_one_apply {G : Type} [Monoid G] (X : Action TopCat.{0} G) (x : X.V) :
    (X.ρ 1).hom x = x := by
  rw [map_one]; rfl

/-- The class of `x` in `X/G`. -/
def sanityOrbitMk {G : Type} [Group G] (X : Action TopCat.{0} G) (x : X.V) :
    Action.orbitSpace.obj X :=
  Quot.mk _ x

/-- Two points have the same class in `X/G` iff they lie in one orbit. -/
theorem sanityOrbitMk_eq_iff {G : Type} [Group G] (X : Action TopCat.{0} G) (x y : X.V) :
    sanityOrbitMk X x = sanityOrbitMk X y ↔ ∃ g, (X.ρ g).hom x = y := by
  constructor
  · intro h
    have h' := Quot.eqvGen_exact h
    clear h
    induction h' with
    | rel a b hab => exact hab
    | refl a => exact ⟨1, sanityρ_one_apply X a⟩
    | symm a b _ ih =>
      obtain ⟨g, hg⟩ := ih
      exact ⟨g⁻¹, by rw [← hg, ← sanityρ_mul_apply, inv_mul_cancel, sanityρ_one_apply]⟩
    | trans a b c _ _ ih₁ ih₂ =>
      obtain ⟨g, rfl⟩ := ih₁
      obtain ⟨k, rfl⟩ := ih₂
      exact ⟨k * g, sanityρ_mul_apply X k g a⟩
  · rintro ⟨g, rfl⟩
    exact Quot.sound ⟨g, rfl⟩

/-- `EPin(2) → BPin(2)` is surjective.
Catalogue: ht-con-classifying-space-of-a-compact-lie-group. -/
theorem pin2UniversalProj_surjective : Function.Surjective pin2UniversalProj := fun p =>
  Quot.ind (β := fun p => ∃ x, pin2UniversalProj x = p) (fun x => ⟨x, rfl⟩) p

/-- The fibres of `EPin(2) → BPin(2)` are the `Pin(2)`-orbits.
Catalogue: ht-con-classifying-space-of-a-compact-lie-group. -/
theorem pin2UniversalProj_eq_iff (x y : pin2UniversalSpace.V) :
    pin2UniversalProj x = pin2UniversalProj y ↔
      ∃ q : pin2, (pin2UniversalSpace.ρ q).hom x = y :=
  sanityOrbitMk_eq_iff pin2UniversalSpace x y

/-- `j` acts on the fibre `R̃` of `λ` by `-1`.
Catalogue: ht-con-line-bundle-lambda-over-bpin-2-and-its-c2-equivariant-model. -/
theorem pin2SignSpace_j :
    @Eq ℝ (TopCat.Hom.hom (pin2SignSpace.ρ sanityPin2J) (1 : ℝ)) (-1) := by
  change pin2Sign sanityPin2J 1 = -1
  simp [pin2Sign, sanityPin2J, sanityJQuat]

/-- `j ∉ S¹`, so `Pin(2)/S¹ = C₂` acts nontrivially on `BS¹`.
Catalogue: ht-con-line-bundle-lambda-over-bpin-2-and-its-c2-equivariant-model. -/
theorem pin2J_not_mem_pin2Circle : sanityPin2J ∉ pin2Circle := fun h => by
  have h' : (1 : ℝ) = 0 ∧ (0 : ℝ) = 0 := h
  exact one_ne_zero h'.1

open MonoidalCategory in
/-- The point `[x, t]` of `λ`. -/
def sanityLinePt (x : pin2UniversalSpace.V) (t : ℝ) : pin2LineBundle :=
  sanityOrbitMk (pin2UniversalSpace ⊗ pin2SignSpace) (x, t)

/-- `λ → BPin(2)` is surjective.
Catalogue: ht-con-line-bundle-lambda-over-bpin-2-and-its-c2-equivariant-model. -/
theorem pin2LineBundleProj_surjective : Function.Surjective pin2LineBundleProj := fun p => by
  obtain ⟨x, rfl⟩ := pin2UniversalProj_surjective p
  exact ⟨sanityLinePt x 0, rfl⟩

/-- The fibre of `λ` over `[x]` is `ℝ`: `t ↦ [x, t]` is a bijection onto it.
Catalogue: ht-con-line-bundle-lambda-over-bpin-2-and-its-c2-equivariant-model. -/
theorem pin2LineBundle_fibre (x : pin2UniversalSpace.V) :
    Function.Bijective (fun t : ℝ => (⟨sanityLinePt x t, rfl⟩ :
      {p : pin2LineBundle // pin2LineBundleProj p = pin2UniversalProj x})) := by
  constructor
  · intro t t' h
    obtain ⟨q, hq⟩ := (sanityOrbitMk_eq_iff _ _ _).1 (congrArg Subtype.val h)
    have h1 : (pin2UniversalSpace.ρ q).hom x = x := congrArg Prod.fst hq
    have h2 : (pin2SignSpace.ρ q).hom t = t' := congrArg Prod.snd hq
    obtain rfl := pin2UniversalSpace_free q x h1
    rw [← h2]
    exact (sanityρ_one_apply pin2SignSpace t).symm
  · rintro ⟨p, hp⟩
    induction p using Quot.ind with
    | mk a =>
      obtain ⟨q, hq⟩ := (sanityOrbitMk_eq_iff _ a.1 x).1 hp
      refine ⟨(pin2SignSpace.ρ q).hom a.2, Subtype.ext ?_⟩
      change sanityOrbitMk _ (x, _) = sanityOrbitMk _ a
      rw [← hq]
      exact (Quot.sound ⟨q, rfl⟩).symm

open MonoidalCategory in
/-- The fibre coordinate `t ↦ [x, t]` is `ℝ`-linear for the fibrewise operations of `λ`:
`[x, s] + [x, t] = [x, s + t]` and `c · [x, t] = [x, c t]`, for every representative `x`.
Catalogue: ht-con-line-bundle-lambda-over-bpin-2-and-its-c2-equivariant-model. -/
theorem pin2LineBundle_mk_linear (x : pin2UniversalSpace.V) (c s t : ℝ) :
    pin2LineBundleAdd (sanityLinePt x s) (sanityLinePt x t) rfl = sanityLinePt x (s + t) ∧
      pin2LineBundleSMul c (sanityLinePt x t) = sanityLinePt x (c * t) := by
  refine ⟨?_, rfl⟩
  unfold pin2LineBundleAdd
  generalize_proofs hE
  obtain ⟨g, hg⟩ := (sanityOrbitMk_eq_iff (pin2UniversalSpace ⊗ pin2SignSpace) _ (x, s)).1
    (Quot.out_eq (sanityLinePt x s))
  obtain ⟨g', hg'⟩ := (sanityOrbitMk_eq_iff (pin2UniversalSpace ⊗ pin2SignSpace) _ (x, t)).1
    (Quot.out_eq (sanityLinePt x t))
  have hq := hE.choose_spec
  have hg1 : (pin2UniversalSpace.ρ g).hom (Quot.out (sanityLinePt x s)).1 = x :=
    congrArg Prod.fst hg
  have hg2 : pin2Sign g (Quot.out (sanityLinePt x s)).2 = s := congrArg Prod.snd hg
  have hg'1 : (pin2UniversalSpace.ρ g').hom (Quot.out (sanityLinePt x t)).1 = x :=
    congrArg Prod.fst hg'
  have hg'2 : pin2Sign g' (Quot.out (sanityLinePt x t)).2 = t := congrArg Prod.snd hg'
  have hfree : g * hE.choose = g' := by
    have h : (pin2UniversalSpace.ρ (g'⁻¹ * (g * hE.choose))).hom (Quot.out (sanityLinePt x t)).1 =
        (Quot.out (sanityLinePt x t)).1 := by
      have e := congrArg (pin2UniversalSpace.ρ g'⁻¹).hom hg'1
      rw [← sanityρ_mul_apply, inv_mul_cancel, sanityρ_one_apply] at e
      rw [sanityρ_mul_apply, sanityρ_mul_apply, hq, hg1]
      exact e.symm
    exact (inv_mul_eq_one.1 (pin2UniversalSpace_free _ _ h)).symm
  refine Quot.sound ⟨g, Prod.ext hg1 ?_⟩
  change pin2Sign g (_ + pin2Sign hE.choose _) = s + t
  rw [map_add, hg2]
  refine congrArg (s + ·) ?_
  have hm := LinearMap.congr_fun (map_mul pin2Sign g hE.choose) (Quot.out (sanityLinePt x t)).2
  rw [hfree] at hm
  exact hm.symm.trans hg'2

/-- The zero section of `λ` sends `[x]` to `[x, 0]`.
Catalogue: ht-con-line-bundle-lambda-over-bpin-2-and-its-c2-equivariant-model. -/
theorem pin2LineBundleZero_mk (x : pin2UniversalSpace.V) :
    pin2LineBundleZero (pin2UniversalProj x) = sanityLinePt x 0 :=
  rfl

/-- The point `S¹x` of `BS¹`. -/
def sanityCircleMk (x : pin2UniversalSpace.V) : pin2CircleClassifyingSpace :=
  sanityOrbitMk ((Action.res TopCat.{0} pin2Circle.subtype).obj pin2UniversalSpace) x

/-- `S¹x = S¹y` iff `y = sx` for some `s ∈ S¹`. -/
theorem sanityCircleMk_eq_iff (x y : pin2UniversalSpace.V) :
    sanityCircleMk x = sanityCircleMk y ↔
      ∃ s : pin2Circle, (pin2UniversalSpace.ρ s).hom x = y :=
  sanityOrbitMk_eq_iff ((Action.res TopCat.{0} pin2Circle.subtype).obj pin2UniversalSpace) x y

/-- The residual action on a representative, `[q] · S¹x = S¹qx`. -/
theorem sanityResidual_mk (q : pin2) (x : pin2UniversalSpace.V) :
    (pin2CircleResidualAction.ρ (q : pin2 ⧸ pin2Circle)).hom (sanityCircleMk x) =
      sanityCircleMk ((pin2UniversalSpace.ρ q).hom x) :=
  rfl

/-- Every point of `BS¹` is some `S¹x`. -/
theorem sanityCircleMk_surjective : Function.Surjective sanityCircleMk := fun a =>
  Quot.ind (β := fun a => ∃ x, sanityCircleMk x = a) (fun x => ⟨x, rfl⟩) a

/-- `Pin(2) = S¹ ∪ jS¹`. -/
theorem sanity_mem_circle_or (q : pin2) : q ∈ pin2Circle ∨ sanityPin2J⁻¹ * q ∈ pin2Circle := by
  rcases q.2 with h | ⟨h1, h2⟩
  · exact Or.inl h
  · refine Or.inr ?_
    change (star sanityJQuat * ((q : unitary ℍ[ℝ]) : ℍ[ℝ])).imJ = 0 ∧
      (star sanityJQuat * ((q : unitary ℍ[ℝ]) : ℍ[ℝ])).imK = 0
    have a1 : sanityJQuat.re = 0 := rfl
    have a2 : sanityJQuat.imI = 0 := rfl
    simp [imJ_mul, imK_mul, a1, a2, h1, h2]

/-- `BS¹ → BPin(2)` is surjective.
Catalogue: ht-con-line-bundle-lambda-over-bpin-2-and-its-c2-equivariant-model. -/
theorem pin2CircleToClassifyingSpace_surjective :
    Function.Surjective pin2CircleToClassifyingSpace := fun p => by
  obtain ⟨x, rfl⟩ := pin2UniversalProj_surjective p
  exact ⟨sanityCircleMk x, rfl⟩

/-- The residual action of `C₂ = Pin(2)/S¹` on `BS¹` is free.
Catalogue: ht-con-line-bundle-lambda-over-bpin-2-and-its-c2-equivariant-model. -/
theorem pin2CircleResidualAction_free (g : pin2 ⧸ pin2Circle) (a : pin2CircleClassifyingSpace)
    (h : (pin2CircleResidualAction.ρ g).hom a = a) : g = 1 := by
  induction g using QuotientGroup.induction_on with
  | H q =>
    obtain ⟨x, rfl⟩ := sanityCircleMk_surjective a
    rw [sanityResidual_mk] at h
    obtain ⟨s, hs⟩ := (sanityCircleMk_eq_iff _ x).1 h
    have hx := pin2UniversalSpace_free _ x ((sanityρ_mul_apply _ _ _ x).trans hs)
    rw [QuotientGroup.eq_one_iff, eq_inv_of_mul_eq_one_right hx]
    exact inv_mem s.2

/-- The fibres of `BS¹ → BPin(2)` are the orbits of the residual `C₂`-action.
Catalogue: ht-con-line-bundle-lambda-over-bpin-2-and-its-c2-equivariant-model. -/
theorem pin2CircleToClassifyingSpace_eq_iff (a b : pin2CircleClassifyingSpace) :
    pin2CircleToClassifyingSpace a = pin2CircleToClassifyingSpace b ↔
      ∃ g : pin2 ⧸ pin2Circle, (pin2CircleResidualAction.ρ g).hom a = b := by
  obtain ⟨x, rfl⟩ := sanityCircleMk_surjective a
  obtain ⟨y, rfl⟩ := sanityCircleMk_surjective b
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨q, hq⟩ := (pin2UniversalProj_eq_iff x y).1 h
    exact ⟨q, (sanityResidual_mk q x).trans (congrArg sanityCircleMk hq)⟩
  · rintro ⟨g, hg⟩
    induction g using QuotientGroup.induction_on with
    | H q =>
      rw [sanityResidual_mk] at hg
      obtain ⟨s, hs⟩ := (sanityCircleMk_eq_iff _ y).1 hg
      exact (pin2UniversalProj_eq_iff x y).2 ⟨s * q, (sanityρ_mul_apply _ _ _ x).trans hs⟩

/-- `BS¹ → BPin(2)` has two-point fibres `{S¹x, S¹jx}`.
Catalogue: ht-con-line-bundle-lambda-over-bpin-2-and-its-c2-equivariant-model. -/
theorem pin2CircleToClassifyingSpace_two_point_fibres (a : pin2CircleClassifyingSpace) :
    ∃ b, b ≠ a ∧ ∀ c, pin2CircleToClassifyingSpace c = pin2CircleToClassifyingSpace a ↔
      c = a ∨ c = b := by
  let J : pin2 ⧸ pin2Circle := sanityPin2J
  refine ⟨(pin2CircleResidualAction.ρ J).hom a, fun h => ?_, fun c => ⟨fun h => ?_, ?_⟩⟩
  · exact pin2J_not_mem_pin2Circle
      ((QuotientGroup.eq_one_iff _).1 (pin2CircleResidualAction_free J a h))
  · obtain ⟨g, rfl⟩ := (pin2CircleToClassifyingSpace_eq_iff a c).1 h.symm
    induction g using QuotientGroup.induction_on with
    | H q =>
      rcases sanity_mem_circle_or q with hq | hq
      · left
        rw [(QuotientGroup.eq_one_iff q).2 hq, map_one]
        rfl
      · right
        have hJ : J = (q : pin2 ⧸ pin2Circle) := QuotientGroup.eq.2 hq
        rw [hJ]
  · rintro (rfl | rfl)
    · rfl
    · exact ((pin2CircleToClassifyingSpace_eq_iff a _).2 ⟨J, rfl⟩).symm

/-- In the line bundle of a map `p`, `[w] = -[u]` for `u ≠ w` over one point. -/
theorem sanityDCL_single_swap {X B : Type*} (p : X → B) (b : B) (u w : p ⁻¹' {b}) (h : u ≠ w)
    (r : ℝ) : (Submodule.Quotient.mk (Finsupp.single u r) : Bundle.DoubleCoverLine p b) =
      Submodule.Quotient.mk (Finsupp.single w (-r)) := by
  refine (Submodule.Quotient.eq _).2 ?_
  have e : Finsupp.single u r - Finsupp.single w (-r) =
      r • (Finsupp.single u 1 + Finsupp.single w 1) := by
    rw [sub_eq_add_neg, ← Finsupp.single_neg, neg_neg]
    simp only [smul_add, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, h, rfl⟩)

/-- `(x', -t)` and `(x, t)` have one class in the line bundle of a double cover when
`x' ≠ x` lie over one point. -/
theorem sanityDCL_mk_swap {X B : Type*} (p : X → B) (x x' : X) (h : p x' = p x) (hne : x' ≠ x)
    (t : ℝ) : Bundle.DoubleCoverLine.mk p (x', -t) = Bundle.DoubleCoverLine.mk p (x, t) := by
  have key : ∀ (b : B) (y : p ⁻¹' {b}) (s : ℝ), Bundle.DoubleCoverLine.mk p (y.1, s) =
      (⟨b, Submodule.Quotient.mk (Finsupp.single y s)⟩ :
        Bundle.TotalSpace ℝ (Bundle.DoubleCoverLine p)) := by
    rintro b ⟨y, hy⟩ s
    obtain rfl : p y = b := hy
    rfl
  rw [key (p x) ⟨x', h⟩, key (p x) ⟨x, rfl⟩]
  refine Bundle.TotalSpace.mk_inj.2 ((Submodule.Quotient.eq _).2 ?_)
  have e : Finsupp.single (⟨x', h⟩ : p ⁻¹' {p x}) (-t) - Finsupp.single ⟨x, rfl⟩ t =
      (-t) • (Finsupp.single (⟨x', h⟩ : p ⁻¹' {p x}) 1 + Finsupp.single ⟨x, rfl⟩ 1) := by
    rw [sub_eq_add_neg, ← Finsupp.single_neg]
    simp only [smul_add, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨_, _, fun e => hne (congrArg Subtype.val e), rfl⟩)

/-- Over a point with exactly two preimages `a ≠ a'`, `t ↦ t • [a]` is onto the fibre. -/
theorem sanityDCL_mk_surj {X B : Type*} (p : X → B) (a a' : X) (hne : a' ≠ a)
    (hfib : ∀ c, p c = p a ↔ c = a ∨ c = a') (v : Bundle.DoubleCoverLine p (p a)) :
    ∃ t : ℝ, (⟨p a, v⟩ : Bundle.TotalSpace ℝ (Bundle.DoubleCoverLine p)) =
      Bundle.DoubleCoverLine.mk p (a, t) := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  suffices ∃ t : ℝ, (Submodule.Quotient.mk f : Bundle.DoubleCoverLine p (p a)) =
      Submodule.Quotient.mk (Finsupp.single (⟨a, rfl⟩ : p ⁻¹' {p a}) t) by
    obtain ⟨t, ht⟩ := this
    exact ⟨t, Bundle.TotalSpace.mk_inj.2 ht⟩
  induction f using Finsupp.induction_linear with
  | zero => exact ⟨0, by rw [Finsupp.single_zero]⟩
  | add f g hf hg =>
    obtain ⟨s, hs⟩ := hf
    obtain ⟨t, ht⟩ := hg
    refine ⟨s + t, ?_⟩
    rw [Submodule.Quotient.mk_add, hs, ht, Finsupp.single_add, Submodule.Quotient.mk_add]
  | single u r =>
    rcases (hfib u.1).1 u.2 with hu | hu
    · exact ⟨r, by rw [show u = ⟨a, rfl⟩ from Subtype.ext hu]⟩
    · refine ⟨-r, sanityDCL_single_swap p _ _ _ (fun e => hne ?_) r⟩
      rw [← hu]; exact congrArg Subtype.val e

/-- Over a point with exactly two preimages `a ≠ a'`, `t ↦ t • [a]` is injective. -/
theorem sanityDCL_mk_inj {X B : Type*} (p : X → B) (a a' : X) (hne : a' ≠ a)
    (hfib : ∀ c, p c = p a ↔ c = a ∨ c = a') (s t : ℝ)
    (h : Bundle.DoubleCoverLine.mk p (a, s) = Bundle.DoubleCoverLine.mk p (a, t)) : s = t := by
  have h' : (Submodule.Quotient.mk (Finsupp.single (⟨a, rfl⟩ : p ⁻¹' {p a}) s) :
      Bundle.DoubleCoverLine p (p a)) = Submodule.Quotient.mk (Finsupp.single ⟨a, rfl⟩ t) :=
    (Bundle.TotalSpace.mk_inj (F := ℝ) (E := Bundle.DoubleCoverLine p)).1 h
  have hm := (Submodule.Quotient.eq _).1 h'
  let A : p ⁻¹' {p a} := ⟨a, rfl⟩
  let A' : p ⁻¹' {p a} := ⟨a', (hfib a').2 (Or.inr rfl)⟩
  let φ : (p ⁻¹' {p a} →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.lapply A - Finsupp.lapply A'
  have hAA : A ≠ A' := fun e => hne (congrArg Subtype.val e).symm
  have hker : Bundle.doubleCoverRelations p (p a) ≤ LinearMap.ker φ := by
    refine Submodule.span_le.2 ?_
    rintro v ⟨u, w, huw, rfl⟩
    have hu : u = A ∨ u = A' :=
      ((hfib u.1).1 u.2).imp (fun e => Subtype.ext e) (fun e => Subtype.ext e)
    have hw : w = A ∨ w = A' :=
      ((hfib w.1).1 w.2).imp (fun e => Subtype.ext e) (fun e => Subtype.ext e)
    change φ _ = 0
    rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
    · exact absurd rfl huw
    · simp only [LinearMap.sub_apply, Finsupp.lapply_apply, Finsupp.coe_add, Pi.add_apply,
        Finsupp.single_eq_same, ne_eq, hAA, not_false_eq_true, Finsupp.single_eq_of_ne, add_zero,
        hAA.symm, zero_add, sub_self, φ]
    · simp only [LinearMap.sub_apply, Finsupp.lapply_apply, Finsupp.coe_add, Pi.add_apply, ne_eq,
        hAA, not_false_eq_true, Finsupp.single_eq_of_ne, Finsupp.single_eq_same, zero_add, hAA.symm,
        add_zero, sub_self, φ]
    · exact absurd rfl huw
  have h0 := hker hm
  rw [LinearMap.mem_ker] at h0
  change (Finsupp.single A s - Finsupp.single A t) A -
    (Finsupp.single A s - Finsupp.single A t) A' = 0 at h0
  simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same] at h0
  rw [Finsupp.single_eq_of_ne' hAA, Finsupp.single_eq_of_ne' hAA] at h0
  linarith

/-- `R̃` is trivial on `S¹`. -/
theorem sanitySign_circle (s : pin2) (hs : s ∈ pin2Circle) (t : ℝ) : pin2Sign s t = t := by
  obtain ⟨h1, h2⟩ := hs
  have hn := congrArg (fun a : ℍ[ℝ] => a.re)
    (Unitary.star_mul_self_of_mem (s : unitary ℍ[ℝ]).2)
  simp only [re_mul, re_star, imI_star, imJ_star, imK_star, re_one] at hn
  change ((((s : unitary ℍ[ℝ]) : ℍ[ℝ]).re ^ 2 + ((s : unitary ℍ[ℝ]) : ℍ[ℝ]).imI ^ 2 -
    ((s : unitary ℍ[ℝ]) : ℍ[ℝ]).imJ ^ 2 - ((s : unitary ℍ[ℝ]) : ℍ[ℝ]).imK ^ 2) •
      (1 : ℝ →ₗ[ℝ] ℝ)) t = t
  have h1' : ((s : unitary ℍ[ℝ]) : ℍ[ℝ]).imJ = 0 := h1
  have h2' : ((s : unitary ℍ[ℝ]) : ℍ[ℝ]).imK = 0 := h2
  rw [LinearMap.smul_apply, Module.End.one_apply, h1', h2', smul_eq_mul]
  have : ((s : unitary ℍ[ℝ]) : ℍ[ℝ]).re ^ 2 + ((s : unitary ℍ[ℝ]) : ℍ[ℝ]).imI ^ 2 = 1 := by
    rw [h1', h2'] at hn; nlinarith [hn]
  rw [this]; ring

/-- `R̃` is `-1` on `jS¹`. -/
theorem sanitySign_not_circle (q : pin2) (hq : q ∉ pin2Circle) (t : ℝ) : pin2Sign q t = -t := by
  rcases sanity_mem_circle_or q with h | h
  · exact absurd h hq
  · have e : q = sanityPin2J * (sanityPin2J⁻¹ * q) := (mul_inv_cancel_left _ _).symm
    rw [e, map_mul, Module.End.mul_apply, sanitySign_circle _ h]
    have hj := pin2SignSpace_j
    change pin2Sign sanityPin2J 1 = -1 at hj
    have : pin2Sign sanityPin2J t = t • pin2Sign sanityPin2J 1 := by
      rw [← LinearMap.map_smul, smul_eq_mul, mul_one]
    rw [this, hj, smul_eq_mul, mul_neg_one]

/-- `(S¹x, t)` and `(S¹qx, q·t)` have one class in the line bundle of `BS¹ → BPin(2)`. -/
theorem sanityLambdaToDCL_wd (x : pin2UniversalSpace.V) (t : ℝ) (q : pin2) :
    Bundle.DoubleCoverLine.mk ⇑pin2CircleToClassifyingSpace (sanityCircleMk x, t) =
      Bundle.DoubleCoverLine.mk ⇑pin2CircleToClassifyingSpace
        (sanityCircleMk ((pin2UniversalSpace.ρ q).hom x), pin2Sign q t) := by
  by_cases hc : q ∈ pin2Circle
  · rw [sanitySign_circle q hc, (sanityCircleMk_eq_iff _ _).2 ⟨⟨q, hc⟩, rfl⟩]
  · rw [sanitySign_not_circle q hc]
    refine (sanityDCL_mk_swap _ _ _ ?_ ?_ t).symm
    · exact ((pin2UniversalProj_eq_iff x _).2 ⟨q, rfl⟩).symm
    · intro he
      obtain ⟨s, hs⟩ := (sanityCircleMk_eq_iff _ _).1 he
      have hx := pin2UniversalSpace_free _ x ((sanityρ_mul_apply _ _ _ x).trans hs)
      exact hc (by rw [eq_inv_of_mul_eq_one_right hx]; exact inv_mem s.2)

/-- The map `λ → ξ`, `[x, t] ↦ t • [S¹x]`, into the line bundle `ξ` of the double cover
`BS¹ → BPin(2)`. -/
def sanityLambdaToDCL :
    pin2LineBundle → Bundle.TotalSpace ℝ (Bundle.DoubleCoverLine ⇑pin2CircleToClassifyingSpace) :=
  Quot.lift (fun a : pin2UniversalSpace.V × ℝ =>
      Bundle.DoubleCoverLine.mk ⇑pin2CircleToClassifyingSpace (sanityCircleMk a.1, a.2)) (by
    rintro ⟨x, t⟩ ⟨y, s⟩ ⟨q, hq⟩
    have h1 : (pin2UniversalSpace.ρ q).hom x = y := congrArg Prod.fst hq
    have h2 : pin2Sign q t = s := congrArg Prod.snd hq
    subst h1 h2
    exact sanityLambdaToDCL_wd x t q)

/-- `EPin(2) → BS¹` is continuous. -/
theorem sanityCircleMk_continuous :
    Continuous (sanityCircleMk : pin2UniversalSpace.V → pin2CircleClassifyingSpace) :=
  continuous_quot_mk

/-- `λ → ξ` is continuous. -/
theorem sanityLambdaToDCL_continuous : Continuous sanityLambdaToDCL := by
  refine continuous_quot_lift _ ?_
  have hc : Continuous (fun a : pin2UniversalSpace.V × ℝ =>
      ((sanityCircleMk a.1 : pin2CircleClassifyingSpace), a.2)) :=
    (sanityCircleMk_continuous.comp continuous_fst).prodMk continuous_snd
  exact (continuous_coinduced_rng
    (f := Bundle.DoubleCoverLine.mk ⇑pin2CircleToClassifyingSpace)).comp hc

/-- `λ → ξ` lies over `BPin(2)`. -/
theorem sanityLambdaToDCL_proj (z : pin2LineBundle) :
    (sanityLambdaToDCL z).proj = pin2LineBundleProj z :=
  Quot.ind (β := fun z => (sanityLambdaToDCL z).proj = pin2LineBundleProj z) (fun _ => rfl) z

/-- `λ → ξ` is injective. -/
theorem sanityLambdaToDCL_injective : Function.Injective sanityLambdaToDCL := by
  intro z z' h
  obtain ⟨⟨x, s⟩, rfl⟩ := Quot.exists_rep z
  have hp : pin2LineBundleProj z' = pin2UniversalProj x :=
    ((sanityLambdaToDCL_proj z').symm.trans (congrArg Bundle.TotalSpace.proj h).symm).trans rfl
  obtain ⟨t, ht⟩ := (pin2LineBundle_fibre x).2 ⟨z', hp⟩
  have ht' : sanityLinePt x t = z' := congrArg Subtype.val ht
  subst ht'
  obtain ⟨a', hne, hfib⟩ := pin2CircleToClassifyingSpace_two_point_fibres (sanityCircleMk x)
  have hst := sanityDCL_mk_inj ⇑pin2CircleToClassifyingSpace (sanityCircleMk x) a' hne hfib s t h
  subst hst
  rfl

/-- `λ → ξ` is surjective. -/
theorem sanityLambdaToDCL_surjective : Function.Surjective sanityLambdaToDCL := by
  rintro ⟨b, v⟩
  obtain ⟨x, rfl⟩ := pin2UniversalProj_surjective b
  obtain ⟨a', hne, hfib⟩ := pin2CircleToClassifyingSpace_two_point_fibres (sanityCircleMk x)
  obtain ⟨t, ht⟩ := sanityDCL_mk_surj ⇑pin2CircleToClassifyingSpace (sanityCircleMk x) a' hne hfib v
  exact ⟨sanityLinePt x t, ht.symm⟩

/-- The inverse `ξ → λ` on classes, `(S¹x, t) ↦ [x, t]`. -/
def sanityDCLToLambda (a : pin2CircleClassifyingSpace × ℝ) : pin2LineBundle :=
  Quot.lift (fun x : pin2UniversalSpace.V => sanityLinePt x a.2) (by
    rintro x y ⟨s, rfl⟩
    refine Quot.sound ⟨s.1, Prod.ext rfl ?_⟩
    exact sanitySign_circle s.1 s.2 a.2) a.1

/-- `(S¹x, t) ↦ [x, t]` is continuous on `BS¹ × ℝ`. -/
theorem sanityDCLToLambda_continuous : Continuous sanityDCLToLambda := by
  refine Topology.IsQuotientMap.continuous_lift_prod_left
    (f := (sanityCircleMk : pin2UniversalSpace.V → pin2CircleClassifyingSpace))
    isQuotientMap_quot_mk ?_
  exact continuous_quot_mk.comp (continuous_fst.prodMk continuous_snd)

/-- `λ → ξ` undoes `(S¹x, t) ↦ [x, t]`. -/
theorem sanityLambdaToDCL_DCLToLambda (a : pin2CircleClassifyingSpace × ℝ) :
    sanityLambdaToDCL (sanityDCLToLambda a) =
      Bundle.DoubleCoverLine.mk ⇑pin2CircleToClassifyingSpace a := by
  obtain ⟨a, t⟩ := a
  obtain ⟨x, rfl⟩ := sanityCircleMk_surjective a
  rfl

/-- `λ ≅ ξ` as spaces. -/
def sanityLambdaHomeomorph :
    pin2LineBundle ≃ₜ
      Bundle.TotalSpace ℝ (Bundle.DoubleCoverLine ⇑pin2CircleToClassifyingSpace) where
  toEquiv := Equiv.ofBijective sanityLambdaToDCL
    ⟨sanityLambdaToDCL_injective, sanityLambdaToDCL_surjective⟩
  continuous_toFun := sanityLambdaToDCL_continuous
  continuous_invFun := by
    refine continuous_coinduced_dom.2 ?_
    have e : (Equiv.ofBijective sanityLambdaToDCL
        ⟨sanityLambdaToDCL_injective, sanityLambdaToDCL_surjective⟩).symm ∘
        Bundle.DoubleCoverLine.mk ⇑pin2CircleToClassifyingSpace = sanityDCLToLambda := by
      funext a
      exact (Equiv.symm_apply_eq _).2 (sanityLambdaToDCL_DCLToLambda a).symm
    have hc : Continuous ((Equiv.ofBijective sanityLambdaToDCL
        ⟨sanityLambdaToDCL_injective, sanityLambdaToDCL_surjective⟩).symm ∘
        Bundle.DoubleCoverLine.mk ⇑pin2CircleToClassifyingSpace) := by
      rw [e]; exact sanityDCLToLambda_continuous
    exact hc

/-- `λ = S(∞H) ×_{Pin(2)} R̃` is, over `BPin(2)`, fibrewise-linearly homeomorphic to the line bundle
`ξ = (BS¹ × ℝ)/((a, t) ~ (a', -t))` of the double cover `BS¹ → BPin(2)`
(`Bundle.DoubleCoverLine`): there is a homeomorphism of total spaces commuting with the
projections, sending the zero section to zero and the fibrewise scalar action and addition of `λ`
to those of the fibres of `ξ`: the two definitions of `λ` on p. 15 agree as spaces over
`BPin(2)` with fibrewise linear structure. Not claimed: local triviality of either, nor
`BS¹ ≅ ℂP^∞` with the action (2.1).
Catalogue: ht-con-line-bundle-lambda-over-bpin-2-and-its-c2-equivariant-model. -/
theorem pin2LineBundle_homeomorph_doubleCoverLine :
    ∃ e : pin2LineBundle ≃ₜ
        Bundle.TotalSpace ℝ (Bundle.DoubleCoverLine ⇑pin2CircleToClassifyingSpace),
      (∀ z, (e z).proj = pin2LineBundleProj z) ∧
      (∀ b, e (pin2LineBundleZero b) = ⟨b, 0⟩) ∧
      (∀ (c : ℝ) z, ∃ b, ∃ u : Bundle.DoubleCoverLine ⇑pin2CircleToClassifyingSpace b,
        e z = ⟨b, u⟩ ∧ e (pin2LineBundleSMul c z) = ⟨b, c • u⟩) ∧
      (∀ z z' (h : pin2LineBundleProj z = pin2LineBundleProj z'), ∃ b,
        ∃ u v : Bundle.DoubleCoverLine ⇑pin2CircleToClassifyingSpace b,
        e z = ⟨b, u⟩ ∧ e z' = ⟨b, v⟩ ∧ e (pin2LineBundleAdd z z' h) = ⟨b, u + v⟩) := by
  refine ⟨sanityLambdaHomeomorph, sanityLambdaToDCL_proj, ?_, ?_, ?_⟩
  · intro b
    obtain ⟨x, rfl⟩ := pin2UniversalProj_surjective b
    refine (Bundle.TotalSpace.mk_inj (F := ℝ)).2 ?_
    change Submodule.Quotient.mk (Finsupp.single _ (0 : ℝ)) = _
    rw [Finsupp.single_zero, Submodule.Quotient.mk_zero]
    rfl
  · intro c z
    obtain ⟨⟨x, t⟩, rfl⟩ := Quot.exists_rep z
    refine ⟨_, _, rfl, (Bundle.TotalSpace.mk_inj (F := ℝ)).2 ?_⟩
    have e := (congrArg (Submodule.Quotient.mk (p := Bundle.doubleCoverRelations
      ⇑pin2CircleToClassifyingSpace (pin2CircleToClassifyingSpace (sanityCircleMk x))))
      (Finsupp.smul_single c (⟨sanityCircleMk x, rfl⟩ : ⇑pin2CircleToClassifyingSpace ⁻¹'
        {pin2CircleToClassifyingSpace (sanityCircleMk x)}) (show ℝ from t))).symm.trans
      (Submodule.Quotient.mk_smul _ c _)
    rw [smul_eq_mul] at e
    exact e
  · intro z z' h
    obtain ⟨⟨x, s⟩, rfl⟩ := Quot.exists_rep z
    obtain ⟨t, ht⟩ := (pin2LineBundle_fibre x).2 ⟨z', h.symm⟩
    have ht' : sanityLinePt x t = z' := congrArg Subtype.val ht
    subst ht'
    refine ⟨_, _, _, rfl, rfl, ?_⟩
    have hadd := (pin2LineBundle_mk_linear x 0 s t).1
    change sanityLambdaToDCL (pin2LineBundleAdd (sanityLinePt x s) (sanityLinePt x t) h) = _
    rw [hadd]
    refine (Bundle.TotalSpace.mk_inj (F := ℝ)).2 ?_
    exact (congrArg (Submodule.Quotient.mk (p := Bundle.doubleCoverRelations
      ⇑pin2CircleToClassifyingSpace (pin2CircleToClassifyingSpace (sanityCircleMk x))))
      (Finsupp.single_add (⟨sanityCircleMk x, rfl⟩ : ⇑pin2CircleToClassifyingSpace ⁻¹'
        {pin2CircleToClassifyingSpace (sanityCircleMk x)}) (show ℝ from s) t)).trans
      (Submodule.Quotient.mk_add _)

/-- The cells of `X(0) = Σ^∞_+BPin(2)`: dimensions 0, 2 and 4, none in dimension 3.
Catalogue: ht-not-subquotient-notation-x-m-b-a-2. -/
theorem pin2ThomCellDim_zero : pin2ThomCellDim 0 0 ∧ pin2ThomCellDim 0 2 ∧
    ¬ pin2ThomCellDim 0 3 ∧ pin2ThomCellDim 0 4 := by
  unfold pin2ThomCellDim; omega

/-- The bottom cell of `X(m)` is in dimension `-m`.
Catalogue: ht-not-subquotient-notation-x-m-b-a-2. -/
theorem pin2ThomCellDim_bottom (m : ℤ) : pin2ThomCellDim m (-m) ∧ ¬ pin2ThomCellDim m (-m - 1) := by
  unfold pin2ThomCellDim; omega

/-- `h(1,0,l)` for `l = -1, 0, 1, 2` is `-2, 0, 1, 1`.
Catalogue: ht-def-the-cell-shifting-function-h-m-n-l. -/
theorem cellShift_one_zero : cellShift 1 0 ((-1 : ℤ) : WithTop ℤ) = ((-2 : ℤ) : WithTop ℤ) ∧
    cellShift 1 0 ((0 : ℤ) : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) ∧
    cellShift 1 0 ((1 : ℤ) : WithTop ℤ) = ((1 : ℤ) : WithTop ℤ) ∧
    cellShift 1 0 ((2 : ℤ) : WithTop ℤ) = ((1 : ℤ) : WithTop ℤ) := by
  decide

/-- `h(3,0,0) = -2`: the steps run from `X(3)` down to `X(0)`.
Catalogue: ht-def-the-cell-shifting-function-h-m-n-l. -/
theorem cellShift_three_zero : cellShift 3 0 ((0 : ℤ) : WithTop ℤ) = ((-2 : ℤ) : WithTop ℤ) := by
  decide

/-- `h(m,n,∞) = ∞`. Catalogue: ht-def-the-cell-shifting-function-h-m-n-l. -/
theorem cellShift_top (m n : ℕ) : cellShift m n ⊤ = ⊤ := by
  induction m with
  | zero => rfl
  | succ m ih => simp [cellShift, cellShiftStep, ih]

/-- For `k ≥ 1` both locks are cells of `X(8k+3)`.
Catalogue: ht-not-first-lock-and-second-lock-cells-of-x-8k-3. -/
theorem lockDims_cells (k : ℕ) (hk : 1 ≤ k) :
    pin2ThomCellDim (8 * (k : ℤ) + 3) (firstLockDim k) ∧
      pin2ThomCellDim (8 * (k : ℤ) + 3) (secondLockDim k) := by
  unfold pin2ThomCellDim firstLockDim secondLockDim; omega

/-- Degenerate: for `k = 0` the first lock lies below the bottom cell of `X(3)`.
Catalogue: ht-not-first-lock-and-second-lock-cells-of-x-8k-3. -/
theorem firstLockDim_zero : ¬ pin2ThomCellDim 3 (firstLockDim 0) := by
  unfold pin2ThomCellDim firstLockDim; omega

/-- A group isomorphic to `𝔽₂` is not zero. -/
theorem sanity_not_subsingleton_of_addEquiv {A : Type*} [AddCommGroup A] (e : A ≃+ ZMod 2) :
    ¬ Subsingleton A :=
  fun _ => zero_ne_one (e.symm.injective (Subsingleton.elim _ _))

/-- An isomorphism of abelian groups is injective. -/
theorem sanity_iso_injective {A B : AddCommGrpCat.{w}} (e : A ≅ B) :
    Function.Injective e.hom.hom := fun x y h => by
  simpa using congrArg e.inv.hom h

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {H : ℤ → D ⥤ AddCommGrpCat.{w}}
  {S : TopCat.{0} ⥤ D}

/-- The homotopy category `K(𝔽₂)` of cochain complexes of `𝔽₂`-vector spaces. -/
abbrev SanityKF2 : Type 1 := HomotopyCategory (ModuleCat.{0} (ZMod 2)) (ComplexShape.up ℤ)

/-- Mod-2 homology `H_k X = H^{-k}(X)` on `K(𝔽₂)`, as abelian groups. -/
abbrev sanityHomologyF2 (k : ℤ) : SanityKF2 ⥤ AddCommGrpCat.{0} :=
  HomotopyCategory.homologyFunctor (ModuleCat.{0} (ZMod 2)) (ComplexShape.up ℤ) (-k) ⋙
    forget₂ (ModuleCat.{0} (ZMod 2)) AddCommGrpCat

end Quaternion
