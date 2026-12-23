import Canon.DerivedGeometry.DifferentialOperatorSheaf
import Canon.Lemmas.DerivedGeometry.OperatorOrder
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Differential operators on affine opens

On an affine open a differential operator is determined by its action on the functions on the
whole open, and a derivation of these functions extends to all smaller opens.
-/

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra

/-- The basic opens inside `W` of an affine open `W₀ ⊇ W` cover `W`. -/
lemma le_iSup_basicOpen {W₀ W : X.left.Opens} (hW₀ : IsAffineOpen W₀) (hW : W ≤ W₀) :
    W ≤ iSup fun f : {f : Γ(X.left, W₀) // X.left.basicOpen f ≤ W} => X.left.basicOpen f.1 := by
  intro x hx
  obtain ⟨f, hf, hxf⟩ := hW₀.exists_basicOpen_le ⟨x, hx⟩ (hW hx)
  exact Opens.mem_iSup.2 ⟨⟨f, hf⟩, hxf⟩

/-- On a basic open of an affine open every section is a quotient by a power of the function. -/
lemma exists_mul_pow_eq {W₀ : X.left.Opens} (hW₀ : IsAffineOpen W₀) (f : Γ(X.left, W₀))
    (s : Γ(X.left, X.left.basicOpen f)) :
    ∃ (a : Γ(X.left, W₀)) (N : ℕ), s * restrictSections X (X.left.basicOpen_le f) f ^ N =
      restrictSections X (X.left.basicOpen_le f) a := by
  have := hW₀.isLocalization_basicOpen f
  obtain ⟨⟨a, _, N, rfl⟩, h⟩ := IsLocalization.surj (Submonoid.powers f) s
  exact ⟨a, N, (congrArg (s * ·) (map_pow (restrictSections X (X.left.basicOpen_le f)) f N)).symm.trans h⟩

lemma isUnit_restrict_self {W₀ : X.left.Opens} (hW₀ : IsAffineOpen W₀) (f : Γ(X.left, W₀)) :
    IsUnit (restrictSections X (X.left.basicOpen_le f) f) := by
  have := hW₀.isLocalization_basicOpen f
  exact IsLocalization.Away.algebraMap_isUnit f

/-- An operator which is zero on the functions of an affine open vanishes on its basic opens on
which its order is bounded. -/
lemma eq_zero_basicOpen {W₀ : X.left.Opens} (hW₀ : IsAffineOpen W₀) (f : Γ(X.left, W₀)) (n : ℕ) :
    ∀ P : differentialOperatorsOn X W₀, P.1 ⟨W₀, le_rfl⟩ = 0 →
      IsDifferentialOperatorLE Γ(X.left, X.left.basicOpen f) n
        (P.1 ⟨X.left.basicOpen f, X.left.basicOpen_le f⟩) →
      P.1 ⟨X.left.basicOpen f, X.left.basicOpen_le f⟩ = 0 := by
  induction n with
  | zero =>
    intro P hP hn
    ext s
    obtain ⟨a, N, hs⟩ := exists_mul_pow_eq hW₀ f s
    have h1 := P.2.1 ⟨W₀, le_rfl⟩ ⟨_, X.left.basicOpen_le f⟩ (X.left.basicOpen_le f) a
    rw [hP, LinearMap.zero_apply, map_zero, ← hs, mul_comm] at h1
    exact ((isUnit_restrict_self hW₀ f).pow N).mul_right_eq_zero.1 ((hn _ s).symm.trans h1.symm)
  | succ n ih =>
    intro P hP hn
    ext s
    obtain ⟨a, N, hs⟩ := exists_mul_pow_eq hW₀ f s
    have h1 := P.2.1 ⟨W₀, le_rfl⟩ ⟨_, X.left.basicOpen_le f⟩ (X.left.basicOpen_le f) a
    rw [hP, LinearMap.zero_apply, map_zero] at h1
    have h0 := ih (P * mulOn X W₀ (f ^ N) - mulOn X W₀ (f ^ N) * P) (by
      ext t
      change P.1 ⟨W₀, le_rfl⟩ (restrictSections X le_rfl (f ^ N) * t) -
        restrictSections X le_rfl (f ^ N) * P.1 ⟨W₀, le_rfl⟩ t = 0
      simp [hP]) (hn (restrictSections X (X.left.basicOpen_le f) (f ^ N)))
    have h2 := DFunLike.congr_fun h0 s
    change P.1 _ (restrictSections X _ (f ^ N) * s) -
      restrictSections X _ (f ^ N) * P.1 _ s = 0 at h2
    rw [map_pow, mul_comm, hs, ← h1, zero_sub, neg_eq_zero] at h2
    exact ((isUnit_restrict_self hW₀ f).pow N).mul_right_eq_zero.1 h2

/-- A differential operator on an affine open is determined by its action on the functions on the
whole open. -/
theorem differentialOperatorsOn_ext {W₀ : X.left.Opens} (hW₀ : IsAffineOpen W₀)
    {P Q : differentialOperatorsOn X W₀}
    (h : P.1 ⟨W₀, le_rfl⟩ = Q.1 ⟨W₀, le_rfl⟩) : P = Q := by
  rw [← sub_eq_zero]
  refine Subtype.ext (funext fun W => LinearMap.ext fun s => ?_)
  have hzero : (P - Q).1 ⟨W₀, le_rfl⟩ = 0 := sub_eq_zero.2 h
  generalize P - Q = R at hzero ⊢
  change R.1 W s = 0
  refine eq_of_restrictSections_eq X (fun i : {f : Γ(X.left, W₀) //
      X.left.basicOpen f ≤ W.1 ∧ ∃ n, IsDifferentialOperatorLE Γ(X.left, X.left.basicOpen f) n
        (R.1 ⟨_, X.left.basicOpen_le f⟩)} => X.left.basicOpen i.1)
    (fun i => i.2.1) (fun x hx => ?_) _ _ fun i => ?_
  · obtain ⟨V, hxV, n, hn⟩ := R.2.2 x (W.2 hx)
    obtain ⟨f, hf, hxf⟩ := hW₀.exists_basicOpen_le (V := W.1 ⊓ V) ⟨x, hx, hxV⟩ (W.2 hx)
    exact Opens.mem_iSup.2
      ⟨⟨f, hf.trans inf_le_left, n, hn ⟨_, X.left.basicOpen_le f⟩ (hf.trans inf_le_right)⟩, hxf⟩
  · obtain ⟨f, hfW, n, hn⟩ := i
    refine ((R.2.1 W ⟨_, X.left.basicOpen_le f⟩ hfW s).trans ?_).trans (map_zero _).symm
    exact (DFunLike.congr_fun (eq_zero_basicOpen hW₀ f n R hzero hn) (restrictSections X hfW s) :)

section Extension

variable {W₀ : X.left.Opens} (hW₀ : IsAffineOpen W₀) (D : Derivation k Γ(X.left, W₀) Γ(X.left, W₀))

/-- `a ↦ (a, D a)` into the dual numbers of the functions on a smaller open. -/
noncomputable def dualNumberHom (f : Γ(X.left, W₀)) :
    Γ(X.left, W₀) →+* TrivSqZeroExt Γ(X.left, X.left.basicOpen f) Γ(X.left, X.left.basicOpen f)
    where
  toFun a := .inl (restrictSections X (X.left.basicOpen_le f) a) +
    .inr (restrictSections X (X.left.basicOpen_le f) (D a))
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp [Derivation.leibniz]; ring
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

include hW₀ in
/-- A derivation of the functions on an affine open extends to each basic open. -/
lemma exists_extension_basicOpen (f : Γ(X.left, W₀)) :
    ∃ E : Derivation k Γ(X.left, X.left.basicOpen f) Γ(X.left, X.left.basicOpen f),
      ∀ a, E (restrictSections X (X.left.basicOpen_le f) a) =
        restrictSections X (X.left.basicOpen_le f) (D a) := by
  have := hW₀.isLocalization_basicOpen f
  let B := Γ(X.left, X.left.basicOpen f)
  have hu : ∀ y : Submonoid.powers f, IsUnit (dualNumberHom D f y) := by
    rintro ⟨_, N, rfl⟩
    rw [map_pow]
    refine (TrivSqZeroExt.isUnit_iff_isUnit_fst.2 ?_).pow N
    simpa [dualNumberHom] using isUnit_restrict_self hW₀ f
  let L : B →+* TrivSqZeroExt B B := IsLocalization.lift hu
  have hL : ∀ a, L (restrictSections X (X.left.basicOpen_le f) a) = dualNumberHom D f a :=
    fun a => IsLocalization.lift_eq hu a
  have hfst : ∀ b, (L b).fst = b := by
    have : (TrivSqZeroExt.fstHom B B B).toRingHom.comp L = RingHom.id B :=
      IsLocalization.ringHom_ext (Submonoid.powers f) (RingHom.ext fun a => by
        change (L (restrictSections X _ a)).fst = _
        rw [hL]; simp [dualNumberHom]; rfl)
    exact RingHom.congr_fun this
  have hc : ∀ c : k, (L (algebraMap k Γ(X.left, X.left.basicOpen f) c)).snd = 0 := fun c => by
    rw [← (restrictSections X (X.left.basicOpen_le f)).commutes, hL]
    simp [dualNumberHom]
  refine ⟨Derivation.mk'
    { toFun := fun b => (L b).snd
      map_add' := fun a b => by simp
      map_smul' := fun c b => by
        simp only [Algebra.smul_def, map_mul, TrivSqZeroExt.snd_mul, hc, hfst]
        simp } fun a b => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, TrivSqZeroExt.snd_mul, hfst]
    simp [mul_comm], fun a => ?_⟩
  change (L _).snd = _
  rw [hL]
  simp [dualNumberHom]

include hW₀ in
/-- A derivation of the functions on an affine open is the action of an operator satisfying the
Leibniz rule on every smaller open. -/
theorem exists_extension : ∃ P : differentialOperatorsOn X W₀,
    (∀ (W : {V : X.left.Opens // V ≤ W₀}) (a b : Γ(X.left, W.1)),
      P.1 W (a * b) = a * P.1 W b + b * P.1 W a) ∧ ∀ a, P.1 ⟨W₀, le_rfl⟩ a = D a := by
  choose E hE using exists_extension_basicOpen hW₀ D
  have hEE : ∀ (f g : Γ(X.left, W₀)) (h : X.left.basicOpen g ≤ X.left.basicOpen f)
      (b : Γ(X.left, X.left.basicOpen f)),
      restrictSections X h (E f b) = E g (restrictSections X h b) := by
    intro f g h b
    obtain ⟨a, N, hb⟩ := exists_mul_pow_eq hW₀ f b
    have hu : IsUnit (restrictSections X h (restrictSections X (X.left.basicOpen_le f) f) ^ N) :=
      ((isUnit_restrict_self hW₀ f).map (restrictSections X h)).pow N
    have e1 := congrArg (fun t => restrictSections X h (E f t)) hb
    have e2 := congrArg (fun t => E g (restrictSections X h t)) hb
    simp only [Derivation.leibniz, ← map_pow, hE, map_add, map_mul,
      restrictSections_restrictSections, smul_eq_mul] at e1 e2
    refine hu.mul_left_cancel ?_
    simp only [← map_pow, restrictSections_restrictSections] at e1 e2 ⊢
    linear_combination e1 - e2
  have hglue : ∀ (W : {V : X.left.Opens // V ≤ W₀}) (s : Γ(X.left, W.1)),
      ∃! t : Γ(X.left, W.1), ∀ (f : Γ(X.left, W₀)) (h : X.left.basicOpen f ≤ W.1),
        restrictSections X h t = E f (restrictSections X h s) := by
    intro W s
    let U := fun f : {f : Γ(X.left, W₀) // X.left.basicOpen f ≤ W.1} => X.left.basicOpen f.1
    obtain ⟨t, ht, hu⟩ := X.left.sheaf.existsUnique_gluing' U W.1 (fun i => homOfLE i.2)
      (le_iSup_basicOpen hW₀ W.2) (fun i => E i.1 (restrictSections X i.2 s)) fun i j => by
        have e : X.left.basicOpen (i.1 * j.1) = U i ⊓ U j := X.left.basicOpen_mul i.1 j.1
        change restrictSections X (inf_le_left : U i ⊓ U j ≤ U i) _ =
          restrictSections X (inf_le_right : U i ⊓ U j ≤ U j) _
        refine eq_of_restrictSections_eq X (fun _ : PUnit => X.left.basicOpen (i.1 * j.1))
          (fun _ => e.le) (e.ge.trans (le_iSup (fun _ : PUnit => _) PUnit.unit)) _ _ fun _ => ?_
        rw [restrictSections_restrictSections, restrictSections_restrictSections, hEE, hEE,
          restrictSections_restrictSections, restrictSections_restrictSections]
    exact ⟨t, fun f h => ht ⟨f, h⟩, fun y hy => hu y fun i => hy i.1 i.2⟩
  choose g hg hgu using hglue
  have hleib : ∀ W a b, g W (a * b) = a * g W b + b * g W a := fun W a b =>
    (hgu W _ _ fun f h => by simp [hg W a f h, hg W b f h, Derivation.leibniz]).symm
  let P : SectionwiseEnd X W₀ := fun W =>
    { toFun := g W
      map_add' := fun a b => (hgu W _ _ fun f h => by simp [hg W a f h, hg W b f h]).symm
      map_smul' := fun c a => (hgu W _ _ fun f h => by simp [hg W a f h]).symm }
  have hP : IsLocalOperator X W₀ P :=
    ⟨fun W W' h s => hgu W' _ _ fun f hf => by
      change restrictSections X hf (restrictSections X h (g W s)) =
        E f (restrictSections X hf (restrictSections X h s))
      rw [restrictSections_restrictSections, restrictSections_restrictSections,
        hg W s f (hf.trans h)],
      fun x _ => ⟨⊤, trivial, 1, fun W _ => Derivation.isDifferentialOperatorLE_one
        (Derivation.mk' (P W) fun a b => (hleib W a b).trans rfl)⟩⟩
  refine ⟨⟨P, hP⟩, hleib, fun a => (hgu ⟨W₀, le_rfl⟩ a (D a) fun f h => ?_).symm⟩
  exact (hE f a).symm

end Extension

end DerivedGeometry
