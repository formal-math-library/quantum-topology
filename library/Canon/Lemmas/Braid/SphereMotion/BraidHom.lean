/-
The braid group maps onto the mapping classes of the plane with marked points.
-/
import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.Braid.DiscMotion.BraidGroupHom
import Canon.Lemmas.Braid.SphereMotion.FullTwist

/-!
# The braid group and the marked sphere

Half twists of letters of one sign satisfy the braid relations up to isotopy, so they give a
homomorphism from the braid group to the classes of the homeomorphisms of the sphere that fix `∞`
and map `0, …, n - 1` onto themselves.  Its values are the classes of those isotopic to the
identity, and it kills the `n`-th power of `σ₀ ⋯ σ_{n-2}`.

## Main definitions

* `Braid.SphereMotion.letterClass b i`: the class of the half twist of the letter `(i, b)`.

## Main results

* `Braid.SphereMotion.exists_braidGroup_hom`: the homomorphism.
-/

open Set Filter Topology OnePoint ConfigurationSpace
open scoped unitInterval

namespace Braid

namespace SphereMotion

variable {n : ℕ}

/-- A following isotopy of a path follows the path with renamed ends. -/
theorem Follows.cast {a b a' b' : Tuples n} {γ : Path a b} {A : I → OnePoint ℂ ≃ₜ OnePoint ℂ}
    (hA : Follows A γ) (ha : a' = a) (hb : b' = b) : Follows A (γ.cast ha hb) :=
  ⟨hA.continuous, hA.zero, hA.infty, fun t k => by subst ha; exact hA.apply t k⟩

/-- Twists about points at distance at least `7 / 4` commute. -/
theorem twist_comm {c d : ℂ} (h : 7 / 4 ≤ ‖c - d‖) (φ ψ : ℝ) (p : ℂ) :
    Straighten.twist c φ (Straighten.twist d ψ p) =
      Straighten.twist d ψ (Straighten.twist c φ p) := by
  rcases le_total (7 / 8) ‖p - d‖ with hd | hd
  · rcases le_total (7 / 8) ‖p - c‖ with hc | hc
    · rw [Straighten.twist_of_le ψ hd, Straighten.twist_of_le φ hc, Straighten.twist_of_le ψ hd]
    · have h1 : 7 / 8 ≤ ‖Straighten.twist c φ p - d‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub c (Straighten.twist c φ p) d
        rw [norm_sub_rev c (Straighten.twist c φ p), Straighten.norm_twist_sub] at this
        linarith
      rw [Straighten.twist_of_le ψ hd, Straighten.twist_of_le ψ h1]
  · have h1 : ∀ q : ℂ, ‖q - d‖ ≤ 7 / 8 → 7 / 8 ≤ ‖q - c‖ := fun q hq => by
      have := norm_sub_le_norm_sub_add_norm_sub c q d
      rw [norm_sub_rev c q] at this
      linarith
    rw [Straighten.twist_of_le φ (h1 p hd),
      Straighten.twist_of_le φ (h1 _ (by rwa [Straighten.norm_twist_sub]))]

/-- The class of the half twist of the letter `(i, b)`. -/
noncomputable def letterClass (b : Bool) (i : Fin (n - 1)) :
    ↥(planeGroup (natPoints n)) ⧸ Homeomorph.isotopicToOne (planeGroup (natPoints n)) :=
  QuotientGroup.mk ⟨letterSphere (i, b), letterSphere_mem_planeGroup _⟩

/-- Classes of half twists whose indices differ by at least two commute. -/
theorem letterClass_comm (b : Bool) (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) :
    letterClass b i * letterClass b j = letterClass b j * letterClass b i := by
  rw [letterClass, letterClass, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
  refine congrArg _ (Subtype.ext (Homeomorph.ext fun x => ?_))
  induction x using OnePoint.rec with
  | infty => rfl
  | coe p =>
    refine congrArg ((↑) : ℂ → OnePoint ℂ) (twist_comm ?_ _ _ p)
    have hij : (i.val : ℝ) + 2 ≤ j.val := by exact_mod_cast h
    rw [show Straighten.centre (i, b) - Straighten.centre (j, b) =
        (((i.val : ℝ) - j.val : ℝ) : ℂ) by simp [Straighten.centre],
      Complex.norm_real, Real.norm_eq_abs, le_abs]
    exact Or.inr (by linarith)

/-- Classes of neighbouring half twists satisfy the braid relation. -/
theorem letterClass_braid (b : Bool) (i j : Fin (n - 1)) (h : i.val + 1 = j.val) :
    letterClass b i * letterClass b j * letterClass b i =
      letterClass b j * letterClass b i * letterClass b j := by
  have e := stdConf_adjSwap_braid n i j h 1
  have hfi := follows_rotPath i (!b) (1 : Equiv.Perm (Fin n))
  have hl := hfi.trans ((follows_rotPath j (!b) _).trans (follows_rotPath i (!b)
    (BraidGroup.adjSwap n j * (BraidGroup.adjSwap n i * 1))))
  have hfj := follows_rotPath j (!b) (1 : Equiv.Perm (Fin n))
  have hr := (hfj.trans ((follows_rotPath i (!b) _).trans (follows_rotPath j (!b)
    (BraidGroup.adjSwap n i * (BraidGroup.adjSwap n j * 1))))).cast rfl
      (congrArg (toPlane n) e)
  have hh : Path.Homotopic _ _ :=
    Path.Homotopic.map (rotPath_braid_homotopic n i j h (!b) 1 e) (toPlane n)
  rw [Path.map_trans, Path.map_trans] at hh
  have h1 := hl.isotopicThrough_of_homotopic hr (hh.trans (by
    rw [show ∀ {x y y' : DiscConf n} (p : Path x y) (he : y' = y),
      (p.cast rfl he).map (toPlane n).continuous =
        (p.map (toPlane n).continuous).cast rfl (congrArg (toPlane n) he) from
      fun p he => Path.ext (funext fun t => rfl), Path.map_trans, Path.map_trans]))
    (range_natConf _) (range_natConf _)
  have e1 : projIcc (0 : ℝ) 1 zero_le_one (2 - 1 : ℝ) = 1 := projIcc_of_right_le _ (by norm_num)
  have e2 : projIcc (0 : ℝ) 1 zero_le_one (2 : ℝ) = 1 := projIcc_of_right_le _ (by norm_num)
  have e3 : ∀ k : Fin (n - 1), twistSphere (Straighten.centre (k, b))
      (bif !b then Real.pi else -Real.pi) = letterSphere (k, b) := fun k => by
    have h := twistSphere_one k (!b)
    rwa [Set.Icc.coe_one, mul_one, Bool.not_not] at h
  simp only [Bool.not_not, Set.Icc.coe_one, mul_one, e1, e2, e3] at h1
  have hm : ∀ k, letterSphere (k, b) ∈ planeGroup (natPoints n) := fun k =>
    letterSphere_mem_planeGroup (k, b)
  have h2 := (Homeomorph.mk_eq_mk_iff_isotopicThrough
    (f := (⟨_, mul_mem (hm i) (mul_mem (hm j) (hm i))⟩ : planeGroup (natPoints n)))
    (g := ⟨_, mul_mem (hm j) (mul_mem (hm i) (hm j))⟩)).2 h1
  simpa [letterClass, mul_assoc, ← QuotientGroup.mk_mul] using h2

/-- **The braid group maps onto the classes of the marked plane.**  For each sign there is a
homomorphism from the braid group to the classes of the homeomorphisms of the sphere fixing `∞`
and preserving `0, …, n - 1` that sends `σ i` to the class of the half twist; the class of every
such homeomorphism isotopic to the identity is a value, and the full twist goes to `1`. -/
theorem exists_braidGroup_hom (n : ℕ) (b : Bool) :
    ∃ φ : BraidGroup n →*
        ↥(planeGroup (natPoints n)) ⧸ Homeomorph.isotopicToOne (planeGroup (natPoints n)),
      (∀ i, φ (BraidGroup.σ i) = letterClass b i) ∧
      (∀ g : planeGroup (natPoints n),
        (g : OnePoint ℂ ≃ₜ OnePoint ℂ).IsotopicB (Homeomorph.refl _) →
        ∃ β, φ β = QuotientGroup.mk g) ∧
      φ (((List.finRange (n - 1)).map BraidGroup.σ).prod ^ n) = 1 := by
  refine ⟨BraidGroup.lift (letterClass b) (letterClass_comm b) (letterClass_braid b),
    fun i => BraidGroup.lift_σ _ _ _ i, fun g hg => ?_, ?_⟩
  · obtain ⟨w, hw⟩ := exists_wordSphere_isotopic hg g.2
    suffices hmem : ∀ (u : OnePoint ℂ ≃ₜ OnePoint ℂ)
        (hu : u ∈ Subgroup.closure (range (letterSphere (n := n)))),
        ∃ β, BraidGroup.lift (letterClass b) (letterClass_comm b) (letterClass_braid b) β =
          (QuotientGroup.mk ⟨u, (mem_closure_letterSphere hu).1⟩ :
            ↥(planeGroup (natPoints n)) ⧸ Homeomorph.isotopicToOne _) by
      obtain ⟨β, hβ⟩ := hmem _ (wordSphere_mem_closure w)
      exact ⟨β, hβ.trans ((Homeomorph.mk_eq_mk_iff_isotopicThrough).2 hw).symm⟩
    intro u hu
    induction hu using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨⟨i, c⟩, rfl⟩ := hx
      by_cases hc : c = b
      · subst hc
        exact ⟨BraidGroup.σ i, BraidGroup.lift_σ _ _ _ i⟩
      · obtain rfl : c = !b := by cases c <;> cases b <;> simp at hc ⊢
        refine ⟨(BraidGroup.σ i)⁻¹, ?_⟩
        rw [map_inv, BraidGroup.lift_σ, letterClass, ← QuotientGroup.mk_inv]
        exact congrArg _ (Subtype.ext (letterSphere_not i b).symm)
    | one => exact ⟨1, map_one _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨β, hβ⟩ := hx
      obtain ⟨β', hβ'⟩ := hy
      refine ⟨β * β', ?_⟩
      rw [map_mul, hβ, hβ', ← QuotientGroup.mk_mul]
      rfl
    | inv x _ hx =>
      obtain ⟨β, hβ⟩ := hx
      refine ⟨β⁻¹, ?_⟩
      rw [map_inv, hβ, ← QuotientGroup.mk_inv]
      rfl
  · have hprod : ∀ l : List (Fin (n - 1)),
        ∃ hl : (l.map fun i => letterSphere (i, b)).prod ∈ planeGroup (natPoints n),
          BraidGroup.lift (letterClass b) (letterClass_comm b) (letterClass_braid b)
            (l.map BraidGroup.σ).prod = QuotientGroup.mk ⟨_, hl⟩ := by
      intro l
      induction l with
      | nil => exact ⟨one_mem _, map_one _⟩
      | cons i l ih =>
        obtain ⟨hl, he⟩ := ih
        refine ⟨by simpa using mul_mem (letterSphere_mem_planeGroup (i, b)) hl, ?_⟩
        rw [List.map_cons, List.prod_cons, map_mul, BraidGroup.lift_σ, he, letterClass,
          ← QuotientGroup.mk_mul]
        exact congrArg _ (Subtype.ext (by simp))
    obtain ⟨hl, he⟩ := hprod (List.finRange (n - 1))
    rw [map_pow, he, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff,
      Homeomorph.mem_isotopicToOne]
    exact isotopicThrough_prod_letterSphere_pow n b

end SphereMotion

end Braid
