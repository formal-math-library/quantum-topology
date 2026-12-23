import Canon.AlgebraicGeometry.Spectral.Moduli.Deformation
import Canon.Lemmas.ComplementaryLemmas.WeierstrassModuli.Cover
import Mathlib.CategoryTheory.FiberedCategory.HomLift

/-!
# Weierstrass curves glue

Weierstrass curves over the two parts of an open cover of `Spec R` that are isomorphic over the
intersection come from a Weierstrass curve over `R`.
-/

universe u

open CategoryTheory WeierstrassCurve

noncomputable section

namespace ComplementaryLemmas.LineBundle

section Power

variable {R S L M : Type u} [CommRing R] [CommRing S] [AddCommGroup L] [AddCommGroup M]
  [Module R L] [Module S M] {f : R →+* S} {g : L →+ M} {t : R} (h : ∀ r x, g (r • x) = f r • g x)

theorem map_smul_of_semilinear (r : R) (a : SymmetricAlgebra R L) :
    map f g h (r • a) = f r • map f g h a := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_algebraMap]

/-- The tensor powers of a localization are localizations: denominators. -/
theorem IsAway.exists_power (hf : IsAway f t f.toAddMonoidHom) (hg : IsAway f t g) {n : ℕ}
    {z : SymmetricAlgebra S M} (hz : z ∈ power S M n) :
    ∃ (k : ℕ), ∃ w ∈ power R L n, f t ^ k • z = map f g h w := by
  induction hz using Submodule.pow_induction_on_left' with
  | algebraMap s =>
    obtain ⟨k, a, ha⟩ := hf.surj s
    refine ⟨k, algebraMap R _ a, Submodule.algebraMap_mem a, ?_⟩
    rw [map_algebraMap, Algebra.smul_def, ← map_mul]
    exact congrArg _ ha
  | add x y n _ _ hx hy =>
    obtain ⟨i, a, ha, hxa⟩ := hx
    obtain ⟨j, b, hb, hyb⟩ := hy
    refine ⟨i + j, t ^ j • a + t ^ i • b, add_mem (Submodule.smul_mem _ _ ha)
      (Submodule.smul_mem _ _ hb), ?_⟩
    rw [map_add, map_smul_of_semilinear, map_smul_of_semilinear, map_pow, map_pow, ← hxa, ← hyb,
      smul_smul, smul_smul, ← pow_add, ← pow_add, add_comm j i, smul_add]
  | mem_mul m hm n x _ hx =>
    obtain ⟨m, rfl⟩ := hm
    obtain ⟨i, a, ha, hxa⟩ := hx
    obtain ⟨j, b, hb⟩ := hg.surj m
    refine ⟨j + i, SymmetricAlgebra.ι R L b * a, ?_, ?_⟩
    · rw [power, pow_succ']
      exact Submodule.mul_mem_mul ⟨b, rfl⟩ ha
    · rw [map_mul, map_ι, ← hb, ← hxa, map_smul, smul_mul_smul_comm, pow_add]

/-- The tensor powers of a localization are localizations: torsion. -/
theorem IsAway.exists_smul_eq_zero [Module.Invertible R L] [Module.Invertible S M]
    (hf : IsAway f t f.toAddMonoidHom) (hg : Submodule.span S (Set.range g) = ⊤)
    {w : SymmetricAlgebra R L} (hw : map f g h w = 0) : ∃ k : ℕ, t ^ k • w = 0 := by
  let := f.toAlgebra
  have := hf.isLocalization
  let A := SymmetricAlgebra R L
  let T := Localization.Away (algebraMap R A t)
  have ht : IsUnit ((algebraMap A T).comp (algebraMap R A) t) :=
    IsLocalization.Away.algebraMap_isUnit (algebraMap R A t)
  let k : S →+* T := IsLocalization.Away.lift t ht
  have hk (r : R) : k (f r) = algebraMap A T (algebraMap R A r) :=
    IsLocalization.Away.lift_eq t ht r
  let p : L →+ T := (algebraMap A T).toAddMonoidHom.comp (SymmetricAlgebra.ι R L).toAddMonoidHom
  have hp (r : R) (x : L) : p (r • x) = k (f r) • p x := by
    change algebraMap A T (SymmetricAlgebra.ι R L (r • x)) = _ * algebraMap A T _
    rw [hk, map_smul, Algebra.smul_def, map_mul]
    rfl
  obtain ⟨q, ⟨hq, hqp⟩, -⟩ := existsUnique_line h hg k p hp
  let := k.toAlgebra
  let Q : M →ₗ[S] T := { q with map_smul' := fun s y => (hq s y).trans (Algebra.smul_def s _).symm }
  have key : (SymmetricAlgebra.lift Q).toRingHom.comp (map f g h) = algebraMap A T := by
    refine hom_ext (fun r => ?_) fun x => ?_
    · rw [RingHom.comp_apply, map_algebraMap]
      exact ((SymmetricAlgebra.lift Q).commutes _).trans (hk r)
    · rw [RingHom.comp_apply, map_ι]
      exact (SymmetricAlgebra.lift_ι_apply Q _).trans (DFunLike.congr_fun hqp x)
  have h0 : algebraMap A T w = 0 := by
    rw [← key, RingHom.comp_apply, hw, map_zero]
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.map_eq_zero_iff
    (Submonoid.powers (algebraMap R A t)) T w).1 h0
  refine ⟨k, ?_⟩
  rw [Algebra.smul_def, map_pow]
  exact hk

/-- The map of tensor powers that a semilinear map induces. -/
def powerMap (n : ℕ) : power R L n →+ power S M n where
  toFun w := ⟨map f g h w, map_mem h w.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

theorem powerMap_smul (n : ℕ) (r : R) (w : power R L n) :
    powerMap h n (r • w) = f r • powerMap h n w :=
  Subtype.ext (map_smul_of_semilinear h r _)

theorem IsAway.powerMap [Module.Invertible R L] [Module.Invertible S M]
    (hf : IsAway f t f.toAddMonoidHom) (hg : IsAway f t g) (n : ℕ) : IsAway f t (powerMap h n) := by
  refine ⟨hg.isUnit, fun m => ?_, fun l hl => ?_⟩
  · obtain ⟨k, w, hw, hm⟩ := hf.exists_power h hg m.2
    exact ⟨k, ⟨w, hw⟩, Subtype.ext hm⟩
  · obtain ⟨k, hk⟩ := hf.exists_smul_eq_zero h hg.span_eq_top (congrArg Subtype.val hl)
    exact ⟨k, Subtype.ext hk⟩

end Power

section Changes

variable {R L : Type u} [CommRing R] [AddCommGroup L] [Module R L]

/-- A homogeneous coordinate change keeps a Weierstrass equation homogeneous. -/
theorem smul_mem_power {C : VariableChange (SymmetricAlgebra R L)} (hC : C ∈ changes R L)
    {W : WeierstrassCurve (SymmetricAlgebra R L)}
    (hW : W.a₁ ∈ power R L 1 ∧ W.a₂ ∈ power R L 2 ∧ W.a₃ ∈ power R L 3 ∧ W.a₄ ∈ power R L 4 ∧
      W.a₆ ∈ power R L 6) :
    (C • W).a₁ ∈ power R L 1 ∧ (C • W).a₂ ∈ power R L 2 ∧ (C • W).a₃ ∈ power R L 3 ∧
      (C • W).a₄ ∈ power R L 4 ∧ (C • W).a₆ ∈ power R L 6 := by
  obtain ⟨hu, hs, hr, ht⟩ := hC
  obtain ⟨h1, h2, h3, h4, h6⟩ := hW
  have two {n : ℕ} {x : SymmetricAlgebra R L} (h : x ∈ power R L n) : 2 * x ∈ power R L n :=
    two_mul x ▸ add_mem h h
  have three {n : ℕ} {x : SymmetricAlgebra R L} (h : x ∈ power R L n) : 3 * x ∈ power R L n := by
    have h3 : 3 * x = 2 * x + x := by ring
    exact h3 ▸ add_mem (two h) h
  have hss := mul_mem_power hs hs
  have hrr := mul_mem_power hr hr
  have hst := mul_mem_power hs ht
  rw [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄, variableChange_a₆,
    hu]
  simp only [inv_one, Units.val_one, one_pow, one_mul]
  refine ⟨add_mem h1 (two hs), ?_, ?_, ?_, ?_⟩
  · rw [pow_two]
    exact sub_mem (add_mem (sub_mem h2 (mul_mem_power hs h1)) (three hr)) hss
  · exact add_mem (add_mem h3 (mul_mem_power hr h1)) (two ht)
  · rw [pow_two, mul_assoc 2 C.r, mul_assoc 2 C.s]
    exact sub_mem (add_mem (sub_mem (add_mem (sub_mem h4 (mul_mem_power hs h3))
      (two (mul_mem_power hr h2))) (mul_mem_power (add_mem ht (mul_mem_power hr hs)) h1))
      (three hrr)) (two hst)
  · rw [pow_two, pow_two, pow_succ, pow_two]
    exact sub_mem (sub_mem (sub_mem (add_mem (add_mem (add_mem h6 (mul_mem_power hr h4))
      (mul_mem_power hrr h2)) (mul_mem_power hrr hr)) (mul_mem_power ht h3)) (mul_mem_power ht ht))
      (mul_mem_power (mul_mem_power hr ht) h1)

end Changes

section Square

variable {R A B C L P Q N : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [AddCommGroup L] [AddCommGroup P] [AddCommGroup Q] [AddCommGroup N] [Module R L] [Module A P]
  [Module B Q] [Module C N] {f₁ : R →+* A} {f₂ : R →+* B} {g₁ : A →+* C} {g₂ : B →+* C} {r s : R}
  {α : L →+ P} {β : L →+ Q} {p : P →+ N} {q : Q →+ N}

/-- The tensor powers of a square of line bundles. -/
theorem IsCoverSquare.powerMap [Module.Invertible R L] [Module.Invertible A P]
    [Module.Invertible B Q] [Module.Invertible C N] (h : IsCoverSquare f₁ f₂ g₁ g₂ r s α β p q)
    (hsq : IsCoverSquare f₁ f₂ g₁ g₂ r s f₁.toAddMonoidHom f₂.toAddMonoidHom g₁.toAddMonoidHom
      g₂.toAddMonoidHom)
    (hR : g₁.comp f₁ = g₂.comp f₂) (n : ℕ) :
    IsCoverSquare f₁ f₂ g₁ g₂ r s (powerMap h.smul_α n) (powerMap h.smul_β n) (powerMap h.smul_p n)
      (powerMap h.smul_q n) where
  comm := by
    have h1 : (map g₁ p h.smul_p).comp (map f₁ α h.smul_α) =
        (map g₂ q h.smul_q).comp (map f₂ β h.smul_β) := by
      refine hom_ext (fun c => ?_) fun x => ?_
      · rw [RingHom.comp_apply, RingHom.comp_apply, map_algebraMap, map_algebraMap, map_algebraMap,
          map_algebraMap]
        exact congrArg _ (DFunLike.congr_fun hR c)
      · rw [RingHom.comp_apply, RingHom.comp_apply, map_ι, map_ι, map_ι, map_ι]
        exact congrArg _ (DFunLike.congr_fun h.comm x)
    exact AddMonoidHom.ext fun w => Subtype.ext (DFunLike.congr_fun h1 w.1)
  smul_α := powerMap_smul h.smul_α n
  smul_β := powerMap_smul h.smul_β n
  smul_p := powerMap_smul h.smul_p n
  smul_q := powerMap_smul h.smul_q n
  away_α := hsq.away_α.powerMap h.smul_α h.away_α n
  away_β := hsq.away_β.powerMap h.smul_β h.away_β n
  away_p := hsq.away_p.powerMap h.smul_p h.away_p n
  away_q := hsq.away_q.powerMap h.smul_q h.away_q n

/-- A coordinate change over the intersection comes from changes over the two parts. -/
theorem IsCoverSquare.exists_changes [Module.Invertible R L] [Module.Invertible A P]
    [Module.Invertible B Q] [Module.Invertible C N] (h : IsCoverSquare f₁ f₂ g₁ g₂ r s α β p q)
    (hsq : IsCoverSquare f₁ f₂ g₁ g₂ r s f₁.toAddMonoidHom f₂.toAddMonoidHom g₁.toAddMonoidHom
      g₂.toAddMonoidHom)
    (hR : g₁.comp f₁ = g₂.comp f₂) (hrs : IsCoprime r s) {X : VariableChange (SymmetricAlgebra C N)}
    (hX : X ∈ changes C N) : ∃ D ∈ changes A P, ∃ E ∈ changes B Q,
      X * D.map (map g₁ p h.smul_p) = E.map (map g₂ q h.smul_q) := by
  have H (n : ℕ) {z : SymmetricAlgebra C N} (hz : z ∈ power C N n) :
      ∃ u ∈ power A P n, ∃ v ∈ power B Q n,
        z + map g₁ p h.smul_p u = map g₂ q h.smul_q v := by
    have h1 := h.powerMap hsq hR n
    obtain ⟨u, v, huv⟩ := exists_add hR hrs h1.away_p h1.away_q h1.smul_p h1.smul_q ⟨z, hz⟩
    refine ⟨-u.1, neg_mem u.2, v.1, v.2, ?_⟩
    have h2 : z = map g₁ p h.smul_p u.1 + map g₂ q h.smul_q v.1 := congrArg Subtype.val huv
    rw [h2, map_neg, add_neg_cancel_comm]
  obtain ⟨hu, hs, hr, ht⟩ := hX
  obtain ⟨s₁, hs₁, s₂, hs₂, hs'⟩ := H 1 hs
  obtain ⟨r₁, hr₁, r₂, hr₂, hr'⟩ := H 2 hr
  obtain ⟨t₁, ht₁, t₂, ht₂, ht'⟩ := H 3 (add_mem ht (mul_mem_power hr (map_mem h.smul_p hs₁)))
  refine ⟨⟨1, r₁, s₁, t₁⟩, ⟨rfl, hs₁, hr₁, ht₁⟩, ⟨1, r₂, s₂, t₂⟩, ⟨rfl, hs₂, hr₂, ht₂⟩, ?_⟩
  rw [VariableChange.mul_def]
  simp only [VariableChange.map, hu, map_one, Units.val_one, one_pow, mul_one, one_mul, ← hs',
    ← hr', ← ht']

end Square

end ComplementaryLemmas.LineBundle


namespace ComplementaryLemmas.WeierstrassModuli

open LineBundle

attribute [local instance] Family.invertible

/-- Families over the two parts of an open cover of `Spec R` glue when they agree on the
intersection. -/
theorem exists_glue {R : CommRingCat.{u}} {r s : R} (hrs : IsCoprime r s) {X Y Z : Family.{u}}
    {x : R ⟶ X.R} {y : R ⟶ Y.R} (a : Z ⟶ X) (b : Z ⟶ Y) (hab : x ≫ a.ring = y ≫ b.ring)
    (hx : letI := x.hom.toAlgebra; IsLocalization.Away r X.R)
    (hy : letI := y.hom.toAlgebra; IsLocalization.Away s Y.R)
    (hz : letI := (x ≫ a.ring).hom.toAlgebra; IsLocalization.Away (r * s) Z.R) :
    ∃ (G : moduliStack.{u}.obj) (α : X ⟶ G) (β : Y ⟶ G), moduliStack.p.IsHomLift x.op α ∧
      moduliStack.p.IsHomLift y.op β ∧ a ≫ α = b ≫ β := by
  have hR : a.ring.hom.comp x.hom = b.ring.hom.comp y.hom := congrArg CommRingCat.Hom.hom hab
  have h1 : IsAway x.hom r x.hom.toAddMonoidHom := isAway_of_isLocalization hx
  have h2 : IsAway y.hom s y.hom.toAddMonoidHom := isAway_of_isLocalization hy
  have h3 : IsAway (a.ring.hom.comp x.hom) (r * s) (a.ring.hom.comp x.hom).toAddMonoidHom :=
    isAway_of_isLocalization hz
  have h4 : IsAway (b.ring.hom.comp y.hom) (s * r) (b.ring.hom.comp y.hom).toAddMonoidHom :=
    hR ▸ mul_comm r s ▸ h3
  have hsq : IsCoverSquare x.hom y.hom a.ring.hom b.ring.hom r s x.hom.toAddMonoidHom
      y.hom.toAddMonoidHom a.ring.hom.toAddMonoidHom b.ring.hom.toAddMonoidHom :=
    ⟨AddMonoidHom.ext fun c => DFunLike.congr_fun hR c, map_mul x.hom, map_mul y.hom,
      map_mul a.ring.hom, map_mul b.ring.hom, h1, h2, h1.of_comp h3, h2.of_comp h4⟩
  have ha : IsAway a.ring.hom (x.hom s) a.line := hsq.away_p.line a.line_smul a.span_line
  have hb : IsAway b.ring.hom (y.hom r) b.line := hsq.away_q.line b.line_smul b.span_line
  obtain ⟨L, α, β, h⟩ := exists_isCoverSquare hsq hR a.line_smul b.line_smul ha hb
  have := h.invertible hsq hR hrs
  obtain ⟨D, hD, E, hE, hDE⟩ := h.exists_changes hsq hR hrs
    (mul_mem (inv_mem b.change_mem) a.change_mem)
  have hDE' : a.change * D.map (map a.ring.hom a.line a.line_smul) =
      b.change * E.map (map b.ring.hom b.line b.line_smul) := by
    rw [← hDE, mul_assoc, mul_inv_cancel_left]
  let U := D⁻¹ • X.W
  let V := E⁻¹ • Y.W
  have hU := smul_mem_power (inv_mem hD) X.mem_power
  have hV := smul_mem_power (inv_mem hE) Y.mem_power
  have hUV : U.map (map a.ring.hom a.line a.line_smul) =
      V.map (map b.ring.hom b.line b.line_smul) := by
    have hXU : X.W = D • U := (smul_inv_smul D X.W).symm
    have hYV : Y.W = E • V := (smul_inv_smul E Y.W).symm
    refine smul_left_cancel (a.change * D.map (map a.ring.hom a.line a.line_smul)) ?_
    rw [mul_smul, WeierstrassCurve.map_variableChange, ← hXU, a.smul_map, hDE', mul_smul,
      WeierstrassCurve.map_variableChange, ← hYV, b.smul_map]
  have H {n : ℕ} {u : SymmetricAlgebra X.R X.L} (hu : u ∈ power X.R X.L n)
      {v : SymmetricAlgebra Y.R Y.L} (hv : v ∈ power Y.R Y.L n)
      (huv : map a.ring.hom a.line a.line_smul u = map b.ring.hom b.line b.line_smul v) :
      ∃ w ∈ power R L n, map x.hom α h.smul_α w = u ∧ map y.hom β h.smul_β w = v := by
    obtain ⟨w, hwu, hwv⟩ := (h.powerMap hsq hR n).exists_glue hR hrs (u := ⟨u, hu⟩) (v := ⟨v, hv⟩)
      (Subtype.ext huv)
    exact ⟨w, w.2, congrArg Subtype.val hwu, congrArg Subtype.val hwv⟩
  obtain ⟨w₁, h₁, hU₁, hV₁⟩ := H hU.1 hV.1 (congrArg WeierstrassCurve.a₁ hUV)
  obtain ⟨w₂, h₂, hU₂, hV₂⟩ := H hU.2.1 hV.2.1 (congrArg WeierstrassCurve.a₂ hUV)
  obtain ⟨w₃, h₃, hU₃, hV₃⟩ := H hU.2.2.1 hV.2.2.1 (congrArg WeierstrassCurve.a₃ hUV)
  obtain ⟨w₄, h₄, hU₄, hV₄⟩ := H hU.2.2.2.1 hV.2.2.2.1 (congrArg WeierstrassCurve.a₄ hUV)
  obtain ⟨w₆, h₆, hU₆, hV₆⟩ := H hU.2.2.2.2 hV.2.2.2.2 (congrArg WeierstrassCurve.a₆ hUV)
  let G : Family.{u} := ⟨R, L, ⟨w₁, w₂, w₃, w₄, w₆⟩, h₁, h₂, h₃, h₄, h₆⟩
  let α' : X ⟶ G := ⟨x, α, h.smul_α, h.away_α.span_eq_top, D, hD, by
    have h0 : G.W.map (map x.hom α h.smul_α) = U := WeierstrassCurve.ext hU₁ hU₂ hU₃ hU₄ hU₆
    rw [h0, smul_inv_smul]⟩
  let β' : Y ⟶ G := ⟨y, β, h.smul_β, h.away_β.span_eq_top, E, hE, by
    have h0 : G.W.map (map y.hom β h.smul_β) = V := WeierstrassCurve.ext hV₁ hV₂ hV₃ hV₄ hV₆
    rw [h0, smul_inv_smul]⟩
  exact ⟨G, α', β', .map α', .map β', Family.Hom.ext hab h.comm hDE'⟩

end ComplementaryLemmas.WeierstrassModuli
