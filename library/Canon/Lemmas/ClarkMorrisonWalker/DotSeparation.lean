/-
A disc and a dotted disc are independent, and only the relation of two dots sets two dots to zero.
-/
import Canon.Lemmas.ClarkMorrisonWalker.ClosedSpan
import Canon.Lemmas.ClarkMorrisonWalker.ConnectedSurfaces
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic

/-!
# One dot and two dots

Over the Gaussian integers at `ω = i` the disc and the disc with one dot in a ball are independent
modulo the relations.  The evaluation with values in `R` in which a dot squares to `t` kills, at
`ω = 1`, every local relation except that of two dots, to which it gives `t`; over `ℤ[t]` no value
of it is forgotten, so the relation of two dots follows from none of the others.

## Main results

* `ClarkMorrisonWalker.DotSeparation.smul_disc_add_smul_dottedDisc_eq_zero_iff`.
* `ClarkMorrisonWalker.DotSeparation.squareValue_relation`,
  `ClarkMorrisonWalker.DotSeparation.squareValue_twoDots_ne_zero`.
-/

noncomputable section

namespace ClarkMorrisonWalker.DotSeparation

open CategoryTheory Sum LocalPicture

/-- A disc with `e` dots glued on one with `d` dots is a sphere with `d + e` dots. -/
theorem ofSurface_connected_comp_disc {R : Type} [CommRing R] {ω : Rˣ} (d e : ℕ)
    [IsEmpty (EndMark DisorientedSmoothing.empty
      (DisorientedSmoothing.empty.disjointUnion (DisorientedSmoothing.ofCircles Unit)))] :
    (DisCob.ofSurface (Handle.connected DisorientedSmoothing.empty
        (DisorientedSmoothing.empty.disjointUnion (DisorientedSmoothing.ofCircles Unit)) 0 d) :
          (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶ _) ≫
      DisCob.ofSurface ((disc.withDots fun _ => e).insertPicture DisorientedSmoothing.empty) =
      DisCob.ofSurface (Handle.connected DisorientedSmoothing.empty DisorientedSmoothing.empty 0
        (d + e)) := by
  have hS : IsEmpty DisorientedSmoothing.empty.Source := inferInstanceAs (IsEmpty PEmpty)
  have hK : IsEmpty DisorientedSmoothing.empty.Sink := inferInstanceAs (IsEmpty PEmpty)
  let _ : Fintype (disc.withDots fun _ => e).Region := (inferInstance : Fintype Unit)
  have : IsEmpty (disc.withDots fun _ => e).Seam := inferInstanceAs (IsEmpty PEmpty)
  exact SplitSlide.ofSurface_comp (Handle.glue_isHomeomorphic (S := DisorientedSmoothing.empty)
    (T := DisorientedSmoothing.empty) (disc.withDots fun _ => e) (fun r => ⟨r, rfl⟩) 0 0 d (d + e)
    (by show 2 * (0 : ℤ) + Nat.card Unit = 2 * 0 + ∑ _r : Unit, (1 : ℤ)
        simp)
    (by show d + e = d + ∑ _r : Unit, e
        simp))

/-- **A disc and a dotted disc are independent** over the Gaussian integers at `ω = i`. -/
theorem smul_disc_add_smul_dottedDisc_eq_zero_iff (a b : GaussianInt) :
    a • (DisCob.ofSurface ((disc.withDots fun _ => 0).insertPicture DisorientedSmoothing.empty) :
        (DisCob.of _ : DisCob GaussianInt gaussianI) ⟶ DisCob.of DisorientedSmoothing.empty) +
      b • DisCob.ofSurface ((disc.withDots fun _ => 1).insertPicture DisorientedSmoothing.empty) =
        0 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h.1, h.2]⟩
  have hS : IsEmpty DisorientedSmoothing.empty.Source := inferInstanceAs (IsEmpty PEmpty)
  have hK : IsEmpty DisorientedSmoothing.empty.Sink := inferInstanceAs (IsEmpty PEmpty)
  have hM : IsEmpty (EndMark DisorientedSmoothing.empty
      (DisorientedSmoothing.empty.disjointUnion (DisorientedSmoothing.ofCircles Unit))) :=
    ⟨fun m => m.elim (fun m => m.elim PEmpty.elim PEmpty.elim) fun m =>
      m.elim (fun m => m.elim PEmpty.elim PEmpty.elim) fun m => m.elim PEmpty.elim PEmpty.elim⟩
  have key : ∀ d, a • (DisCob.ofSurface (Handle.connected DisorientedSmoothing.empty
        DisorientedSmoothing.empty 0 d) :
          (DisCob.of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ⟶ _) +
      b • DisCob.ofSurface (Handle.connected DisorientedSmoothing.empty
        DisorientedSmoothing.empty 0 (d + 1)) = 0 := fun d => by
    have := congrArg (fun z => (DisCob.ofSurface (Handle.connected DisorientedSmoothing.empty
        (DisorientedSmoothing.empty.disjointUnion (DisorientedSmoothing.ofCircles Unit)) 0 d) :
          (DisCob.of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ⟶ _) ≫ z) h
    simpa only [Preadditive.comp_add, Linear.comp_smul, Limits.comp_zero,
      ofSurface_connected_comp_disc, add_zero] using this
  have hb : b = 0 := by
    have h0 := key 0
    rw [DisCob.ofSurface_eq_zero_of_degree_ne_zero, smul_zero, zero_add,
      Handle.ofSurface_dottedSphere] at h0
    · exact (DisCob.smul_id_empty_eq_zero_iff b).1 h0
    · have : IsEmpty {m : EndMark DisorientedSmoothing.empty DisorientedSmoothing.empty //
          m.isEntry = true} := ⟨fun m => isEmptyElim m.1⟩
      simp [DisorientedSurface.degree, DisorientedSurface.eulerChar, Handle.connected,
        finsum_eq_sum_of_fintype]
  refine ⟨(DisCob.smul_id_empty_eq_zero_iff a).1 ?_, hb⟩
  have h1 := key 1
  rwa [hb, zero_smul, add_zero, Handle.ofSurface_dottedSphere] at h1

variable {R : Type} [CommRing R] (t : R)

/-- The value of a sphere with `n` dots when a dot squares to `t`. -/
def sphereValue (n : ℕ) : R :=
  if Odd n then t ^ (n / 2) else 0

/-- The value at `ω = 1` of a picture when a dot squares to `t`: the product over its components,
seams forgotten, each taken for a sphere with the dots on it and those of the discs that cap its
circles without marks, `d c` on the disc at `c`.  The genus is not looked at. -/
def squareValue {M : DisorientedSmoothing} (d : M.Circle → ℕ)
    (Y : DisorientedSurface M DisorientedSmoothing.empty) : R :=
  ∏ᶠ k, sphereValue t (Y.dotsOn k + fiberSum d (fun c => Y.compOf (Y.regionOf (inl c))) k)

/-- A connected picture has the value of one sphere with all the dots. -/
theorem squareValue_of_connected {M : DisorientedSmoothing} (d : M.Circle → ℕ)
    (Y : DisorientedSurface M DisorientedSmoothing.empty) (r₀ : Y.Region)
    (h : ∀ r, Y.compOf r = Y.compOf r₀) :
    squareValue t d Y = sphereValue t (∑ᶠ r, Y.dots r + ∑ᶠ c, d c) := by
  let _ : Unique Y.Component := ⟨⟨Y.compOf r₀⟩, Quot.ind h⟩
  rw [squareValue, finprod_unique]
  simp only [DisorientedSurface.dotsOn, fiberSum, eq_iff_true_of_subsingleton, if_true]

/-- Discs capped by discs are spheres of their own. -/
theorem squareValue_discs {C : Type} [Fintype C] (u : C → ℕ)
    (d : (DisorientedSmoothing.ofCircles C).Circle → ℕ) :
    squareValue t d ((discs C).withDots u) = ∏ c, sphereValue t (u c + d c) := by
  let e : C ≃ ((discs C).withDots u).Component :=
    ⟨Quot.mk _, Quot.lift id fun _ _ h => h.choose.elim, fun _ => rfl, Quot.ind fun _ => rfl⟩
  rw [← finprod_eq_prod_of_fintype]
  refine (finprod_eq_of_bijective e e.bijective fun c => congrArg (sphereValue t) ?_).symm
  exact (congrArg₂ (· + ·) (DisorientedSurface.fiberSum_equiv_self' u e c)
    (DisorientedSurface.fiberSum_equiv_self' d e c)).symm

/-- A disc with a closed seam, capped by a disc, is one sphere. -/
theorem squareValue_seamDisc (i : Bool) (u : Bool → ℕ)
    (d : (DisorientedSmoothing.ofCircles Unit).Circle → ℕ) :
    squareValue t d ((seamDisc i).withDots u) = sphereValue t (u true + u false + d ()) := by
  have h : ((seamDisc i).withDots u).compOf (true == i) =
      ((seamDisc i).withDots u).compOf (false == i) := Quot.sound ⟨(), rfl, rfl⟩
  rw [squareValue_of_connected t d ((seamDisc i).withDots u) true fun r => by
    cases i <;> cases r <;> first | rfl | exact h | exact h.symm]
  refine congrArg (sphereValue t) (congrArg₂ (· + ·) ?_ (finsum_unique (α := Unit) d))
  exact (finsum_eq_sum_of_fintype (α := Bool) u).trans (Fintype.sum_bool u)

/-- The two ways of moving a dot over a cut add up to the value of the joined component. -/
theorem sphereValue_add_add (a b : ℕ) :
    sphereValue t (a + b) =
      sphereValue t (a + 1) * sphereValue t b + sphereValue t a * sphereValue t (b + 1) := by
  have h : ∀ n, ¬ Odd (2 * n) := fun n => Nat.not_odd_iff_even.2 (even_two_mul n)
  rcases Nat.even_or_odd' a with ⟨k, rfl | rfl⟩ <;> rcases Nat.even_or_odd' b with ⟨l,
      rfl | rfl⟩ <;>
    simp [sphereValue, parity_simps, h, ← pow_add] <;>
    congr 1 <;> omega

/-- The evaluation gives two dots in a disc, capped by a dotted disc, the value `t`. -/
theorem squareValue_twoDots :
    squareValue t (fun _ => 1) (disc.withDots fun _ => 2) = t := by
  refine (squareValue_discs t (C := Unit) (fun _ => 2) fun _ => 1).trans ?_
  simp [sphereValue, show Odd 3 by decide]

/-- **Every relation but that of two dots holds when a dot squares to `t`**, at `ω = 1`. -/
theorem squareValue_relation {r : LocalCombination R} (hr : r ∈ localRelations R 1)
    (hne : r ≠ ⟨DisorientedSmoothing.ofCircles Unit,
      Finsupp.single (disc.withDots fun _ => 2) 1⟩) (d : r.1.Circle → ℕ) :
    (r.2.sum fun Y a => a * squareValue t d Y) = 0 := by
  have hsub : ∀ {M : DisorientedSmoothing} (e : M.Circle → ℕ)
      (u v : DisorientedSurface M DisorientedSmoothing.empty →₀ R),
      ((u - v).sum fun Y a => a * squareValue t e Y) =
        (u.sum fun Y a => a * squareValue t e Y) - v.sum fun Y a => a * squareValue t e Y :=
    fun _ _ _ => Finsupp.sum_sub_index fun _ _ _ => sub_mul _ _ _
  have one : ∀ {M : DisorientedSmoothing} (e : M.Circle → ℕ)
      (Y : DisorientedSurface M DisorientedSmoothing.empty) (a : R),
      ((Finsupp.single Y a).sum fun Y a => a * squareValue t e Y) = a * squareValue t e Y :=
    fun _ _ _ => Finsupp.sum_single_index (zero_mul _)
  have hC : IsEmpty DisorientedSmoothing.empty.Circle := inferInstanceAs (IsEmpty PEmpty)
  have hs : ∀ n (e : DisorientedSmoothing.empty.Circle → ℕ),
      squareValue t e (sphere.withDots fun _ => n) = sphereValue t n := fun n e => by
    rw [squareValue_of_connected t e (sphere.withDots fun _ => n) () fun _ => rfl,
      finsum_of_isEmpty e]
    exact congrArg (sphereValue t) (finsum_unique (α := Unit) fun _ => n)
  have hd : ∀ e : (DisorientedSmoothing.ofCircles Unit).Circle → ℕ,
      squareValue t e disc = sphereValue t (e ()) := fun e =>
    (squareValue_discs t (C := Unit) (fun _ => 0) e).trans (by simp)
  have hi : ∀ i (e : (DisorientedSmoothing.ofCircles Unit).Circle → ℕ),
      squareValue t e (seamDisc i) = sphereValue t (e ()) := fun i e =>
    (squareValue_seamDisc t i (fun _ => 0) e).trans (by simp)
  have hf : ∀ z, facingSeams.compOf none = facingSeams.compOf (some z) :=
    fun z => Quot.sound ⟨z, rfl, rfl⟩
  have ht : ∀ z, turnedSeams.compOf (some z) = turnedSeams.compOf none :=
    fun z => Quot.sound ⟨z, rfl, rfl⟩
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [hsub, one]
  · exact (congrArg (1 * ·) (hs 0 d)).trans (by simp [sphereValue])
  · have : IsEmpty (DisorientedSurface.product DisorientedSmoothing.empty).Component :=
      ⟨Quot.ind fun r => r.elim PEmpty.elim fun r => r.1.elim⟩
    rw [hs, squareValue, finprod_of_isEmpty]
    simp [sphereValue]
  · exact absurd rfl hne
  · have hp : ∀ u : Bool → ℕ, squareValue t d (discPair.withDots u) =
        ∏ c, sphereValue t (u c + d c) := fun u => squareValue_discs t (C := Bool) u d
    have hb : squareValue t d tube = sphereValue t (d true + d false) := by
      rw [squareValue_of_connected t d tube () fun _ => rfl]
      refine congrArg (sphereValue t) ((congrArg (· + _) (finsum_zero (α := Unit))).trans ?_)
      exact (zero_add _).trans ((finsum_eq_sum_of_fintype (α := Bool) d).trans (Fintype.sum_bool d))
    rw [hp, hp, hb, sphereValue_add_add]
    simp [add_comm]
  · rw [hi, hd, Units.val_one, sub_self]
  · rw [hi, hd, inv_one, Units.val_one, sub_self]
  · rw [squareValue_of_connected t d facingSeams none (Option.rec rfl fun z => (hf z).symm),
      squareValue_of_connected t d turnedSeams none (Option.rec rfl ht), inv_one, Units.val_one]
    exact sub_self _
  · rw [squareValue_seamDisc, squareValue_seamDisc]
    simp
  · rw [squareValue_seamDisc, squareValue_seamDisc]
    simp

/-- Over `ℤ[t]` the value of two dots is not zero, so their relation follows from none of the
others. -/
theorem squareValue_twoDots_ne_zero :
    squareValue (Polynomial.X : Polynomial ℤ) (fun _ => 1) (disc.withDots fun _ => 2) ≠ 0 := by
  rw [squareValue_twoDots]
  exact Polynomial.X_ne_zero

end ClarkMorrisonWalker.DotSeparation
