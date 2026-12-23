/-
The link Floer complex of two great circles on the Riemann sphere.
-/
import Canon.FloerAnalysis.Domain
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.Lemmas.HeegaardFloer.ComplexTransport
import Canon.Lemmas.HeegaardFloer.SphereComplex

/-!
# Two great circles on the Riemann sphere

The real line with `∞` and the unit circle cut the Riemann sphere into four bigons.  With two pairs
of basepoints they are a Heegaard diagram of the unknot or of the unlink, in the first symmetric
product.  The file has the two generators, the counts of disks of the hat complex for the complex
structure of the sphere, and the Maslov index and the multiplicities of all classes of Whitney
disks.
-/

open FloerAnalysis HeegaardFloer SphereMaslov

open scoped Manifold ContDiff

namespace ComparisonTheorems.LinkGrading.TwoCircles

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace
  Canon.Models.RiemannSphereOnePoint.sphere_isManifold
  Canon.Models.RiemannSphereOnePoint.sphere_riemannSurface
  SphereMaslov.powerCharted SphereMaslov.power_isManifold SphereMaslov.power_isManifold_real

/-! ### The generators -/

/-- The two circles meet in `-1` and `1`. -/
theorem mem_inter_iff {x : Fin 1 → OnePoint ℂ} :
    x ∈ torus.model qS realCircle ∩ torus.model qS SphereMaslov.unitCircle ↔
      x = pt (-1) ∨ x = pt 1 := by
  rw [Set.mem_inter_iff, FirstPower.mem_torus_model_iff, FirstPower.mem_torus_model_iff,
    mem_both_iff, or_comm]
  exact or_congr
    ⟨fun h => funext fun k => by rw [Subsingleton.elim k 0, h], fun h => congrFun h 0⟩
    ⟨fun h => funext fun k => by rw [Subsingleton.elim k 0, h], fun h => congrFun h 0⟩

/-- The points of the two tori in the power of the sphere, carried to its symmetric product. -/
noncomputable abbrev toSym : ↥(torus.model qS realCircle ∩ torus.model qS SphereMaslov.unitCircle) ≃
    ↥(torus realCircle ∩ torus SphereMaslov.unitCircle) :=
  ComplexTransport.generatorEquiv (FirstPower.symmDiffeomorph (OnePoint ℂ)).toEquiv
    (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) realCircle SphereMaslov.unitCircle

/-- The generator `-1`. -/
noncomputable abbrev left : ↥(torus realCircle ∩ torus SphereMaslov.unitCircle) :=
  toSym ⟨pt (-1), mem_inter_iff.2 (Or.inl rfl)⟩

/-- The generator `1`. -/
noncomputable abbrev right : ↥(torus realCircle ∩ torus SphereMaslov.unitCircle) :=
  toSym ⟨pt 1, mem_inter_iff.2 (Or.inr rfl)⟩

/-- The two generators differ. -/
theorem left_ne_right : left ≠ right := fun h => by
  have h' := OnePoint.coe_eq_coe.1 (congrFun (congrArg Subtype.val (toSym.injective h)) 0)
  norm_num at h'

/-- There are no other generators. -/
theorem eq_left_or_eq_right (x : ↥(torus realCircle ∩ torus SphereMaslov.unitCircle)) :
    x = left ∨ x = right := by
  obtain ⟨x, rfl⟩ := toSym.surjective x
  exact (mem_inter_iff.1 x.2).imp (fun h => congrArg toSym (Subtype.ext h))
    fun h => congrArg toSym (Subtype.ext h)

open Classical in
/-- The function with the value `0` at `1` and `-1` at `-1`. -/
noncomputable def grade (x : ↥(torus realCircle ∩ torus SphereMaslov.unitCircle)) : ℤ :=
  if x = right then 0 else -1

/-- The generator `1` has grade `0`. -/
theorem grade_right : grade right = 0 := if_pos rfl

/-- The generator `-1` has grade `-1`. -/
theorem grade_left : grade left = -1 := if_neg left_ne_right

/-! ### The classes of Whitney disks -/

/-- The point `p` lies off the two circles, in the bigon number `j`: `0` and `1` are the upper and
the lower half of the unit disc, `2` and `3` those of its outside. -/
abbrev InBigon (j : Fin 4) (p : ℂ) : Prop :=
  p.im ≠ 0 ∧ ‖p‖ ≠ 1 ∧ SameRegion (regionPoint j) p

/-- Every bigon has a point. -/
theorem inBigon_regionPoint (j : Fin 4) : InBigon j (regionPoint j) :=
  ⟨im_regionPoint_ne_zero j, norm_regionPoint_ne_one j, sameRegion_regionPoint_iff.2 rfl⟩

/-- Every class of Whitney disks has four numbers, one for each bigon: every multiplicity at a point
of the bigon `j` is the number `n j`, and every Maslov index is the sum of the four.  They are tied
to the ends of the class: a function that is one less at `-1` than at `1` drops along the class by
`n 1 + n 2 - n 0 - n 3`. -/
theorem exists_numbers (x y : ↥(torus realCircle ∩ torus SphereMaslov.unitCircle))
    (φ : WhitneyClass (torus realCircle) (torus SphereMaslov.unitCircle)
      (x : SymmetricProductSpace (OnePoint ℂ) 1) y) :
    ∃ n : Fin 4 → ℤ, (∀ μ, IsMaslovIndex realCircle SphereMaslov.unitCircle φ μ → μ = ∑ i, n i) ∧
      (∀ (j : Fin 4) (p : ℂ), InBigon j p → ∀ m : ℤ,
        IsClassMultiplicity realCircle SphereMaslov.unitCircle (p : OnePoint ℂ) φ m → m = n j) ∧
      ∀ M : ↥(torus realCircle ∩ torus SphereMaslov.unitCircle) → ℤ, M left = M right - 1 →
        M x - M y = n 1 + n 2 - n 0 - n 3 := by
  obtain ⟨x, rfl⟩ := toSym.surjective x
  obtain ⟨y, rfl⟩ := toSym.surjective y
  obtain ⟨ψ, rfl⟩ := (MaslovTransport.classEquiv
    (FirstPower.symmDiffeomorph (OnePoint ℂ)).toHomeomorph
    (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) realCircle SphereMaslov.unitCircle
    (x : Fin 1 → OnePoint ℂ) y).surjective φ
  induction ψ using Quot.ind with
  | _ u =>
    choose n hn using fun i => exists_turns (im_regionPoint_ne_zero i)
      (norm_regionPoint_ne_one i) u.2
    refine ⟨n, fun μ hμ => ?_, fun j p hp m hm => ?_, fun M hM => ?_⟩
    · exact (hasClassMaslovIndex_mk_iff u.2 hn μ).1
        ((ComplexTransport.hasClassMaslovIndex_classEquiv_iff
          (FirstPower.symmDiffeomorph (OnePoint ℂ))
          (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) realCircle SphereMaslov.unitCircle
          _ μ).1 hμ)
    · exact eq_turns_of_hasClassMultiplicity u.2 hp.1 hp.2.1 hp.2.2 (hn j)
        ((ComplexTransport.hasClassMultiplicity_classEquiv_iff
          (FirstPower.symmDiffeomorph (OnePoint ℂ)).toHomeomorph
          (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) realCircle SphereMaslov.unitCircle p
          _ m).1 hm)
    · have key : ∀ a b : ℝ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → (x : Fin 1 → OnePoint ℂ) = pt a →
          (y : Fin 1 → OnePoint ℂ) = pt b → b - a = 2 * ((n 0 + n 3 - n 1 - n 2 : ℤ) : ℝ) :=
        fun a b ha hb hxa hyb => sub_eq_two_mul_turns u.2 ha hb hxa hyb hn
      have hval : ∀ v : ↥(torus.model qS realCircle ∩ torus.model qS SphereMaslov.unitCircle),
          ∃ a : ℤ, (a = 1 ∨ a = -1) ∧ (v : Fin 1 → OnePoint ℂ) = pt ((a : ℝ) : ℂ) ∧
            2 * M (toSym v) = 2 * M right + a - 1 := fun v => by
        rcases mem_inter_iff.1 v.2 with h | h
        · obtain rfl : v = ⟨pt (-1), mem_inter_iff.2 (Or.inl rfl)⟩ := Subtype.ext h
          exact ⟨-1, Or.inr rfl, by simp, by rw [hM]; ring⟩
        · obtain rfl : v = ⟨pt 1, mem_inter_iff.2 (Or.inr rfl)⟩ := Subtype.ext h
          exact ⟨1, Or.inl rfl, by simp, by ring⟩
      obtain ⟨a, ha, hxa, hMx⟩ := hval x
      obtain ⟨b, hb, hyb, hMy⟩ := hval y
      have h1 := key a b (by exact_mod_cast ha) (by exact_mod_cast hb) hxa hyb
      have h2 : b - a = 2 * (n 0 + n 3 - n 1 - n 2) := by exact_mod_cast h1
      linarith

/-- The classes of the bigons `0` and `3` go from `-1` to `1`.  They have Maslov index one,
multiplicity one at the points of the bigon and zero at those of the others. -/
theorem exists_bigon {i : Fin 4} (hi : i = 0 ∨ i = 3) :
    ∃ φ : WhitneyClass (torus realCircle) (torus SphereMaslov.unitCircle)
      (left : SymmetricProductSpace (OnePoint ℂ) 1) right,
    IsMaslovIndex realCircle SphereMaslov.unitCircle φ 1 ∧ ∀ (j : Fin 4) (p : ℂ), InBigon j p →
      IsClassMultiplicity realCircle SphereMaslov.unitCircle (p : OnePoint ℂ) φ
        (if j = i then 1 else 0) := by
  have h : IsWhitneyDisk (torus.model qS realCircle) (torus.model qS SphereMaslov.unitCircle)
      (pt (-1)) (pt 1) (bigon i) := by
    rcases hi with rfl | rfl
    · simpa [corner] using isWhitneyDisk_bigon 0
    · simpa [corner] using isWhitneyDisk_bigon 3
  refine ⟨MaslovTransport.classEquiv (FirstPower.symmDiffeomorph (OnePoint ℂ)).toHomeomorph
    (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) realCircle SphereMaslov.unitCircle _ _
    (SphereMaslov.bigonClass i h), ?_, fun j p hp => ?_⟩
  · exact (ComplexTransport.hasClassMaslovIndex_classEquiv_iff
      (FirstPower.symmDiffeomorph (OnePoint ℂ))
      (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) realCircle SphereMaslov.unitCircle _ 1).2
      ((SphereMaslov.hasClassMaslovIndex_bigonClass_iff h 1).2 rfl)
  · exact (ComplexTransport.hasClassMultiplicity_classEquiv_iff
      (FirstPower.symmDiffeomorph (OnePoint ℂ)).toHomeomorph
      (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) realCircle SphereMaslov.unitCircle p _
      _).2 ((SphereMaslov.hasClassMultiplicity_bigonClass_iff h hp.1 hp.2.1 hp.2.2 _).2 rfl)

/-! ### The counts of disks -/

/-- A family of points of the plane as a family of points of the sphere. -/
abbrev onSphere {l : ℕ} (p : Fin l → ℂ) : Fin l → OnePoint ℂ := fun i => (p i : OnePoint ℂ)

/-- The complex structure of the first symmetric product of the sphere. -/
noncomputable abbrev symJ : ℝ → ∀ x : SymmetricProductSpace (OnePoint ℂ) 1,
    TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x :=
  fun _ _ => (Complex.I • ContinuousLinearMap.id ℂ (Fin 1 → ℂ)).restrictScalars ℝ

variable {k : ℕ} {w z : Fin k → ℂ} {f g : Fin k → Fin 4}

/-- The number modulo two of the disks of index one from `x` to `y` that avoid the basepoints. -/
noncomputable abbrev hatCount (w z : Fin k → ℂ)
    (x y : ↥(torus realCircle ∩ torus SphereMaslov.unitCircle)) : ZMod 2 :=
  ∑ᶠ φ ∈ {φ : WhitneyClass (torus realCircle) (torus SphereMaslov.unitCircle)
      (x : SymmetricProductSpace (OnePoint ℂ) 1) y |
        (∀ μ, IsMaslovIndex realCircle SphereMaslov.unitCircle φ μ ↔ μ = 1) ∧
          IsWFree realCircle SphereMaslov.unitCircle (onSphere w) φ ∧
            IsWFree realCircle SphereMaslov.unitCircle (onSphere z) φ},
    ((unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) symJ (torus realCircle) (torus SphereMaslov.unitCircle)
      x y φ).ncard : ZMod 2)

/-- The count in the power of the sphere. -/
theorem hatCount_toSym
    (x y : ↥(torus.model qS realCircle ∩ torus.model qS SphereMaslov.unitCircle)) :
    hatCount w z (toSym x) (toSym y) =
      diskCount qS realCircle SphereMaslov.unitCircle sphereJ (x : Fin 1 → OnePoint ℂ)
        (y : Fin 1 → OnePoint ℂ) fun φ =>
          (∀ μ, HasClassMaslovIndex qS realCircle SphereMaslov.unitCircle φ μ → μ = 1) ∧
            (∀ i n, HasClassMultiplicity qS realCircle SphereMaslov.unitCircle (onSphere w i) φ n ↔
              n = 0) ∧
            ∀ i n, HasClassMultiplicity qS realCircle SphereMaslov.unitCircle (onSphere z i) φ n ↔
              n = 0 := by
  rw [← ComplexTransport.diskCount_classEquiv (FirstPower.symmDiffeomorph (OnePoint ℂ))
      (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) realCircle SphereMaslov.unitCircle
      (ModuliTransport.intertwines_smul_I _) (x : Fin 1 → OnePoint ℂ) (y : Fin 1 → OnePoint ℂ)
      (P' := fun φ => (∀ μ, IsMaslovIndex realCircle SphereMaslov.unitCircle φ μ → μ = 1) ∧
        IsWFree realCircle SphereMaslov.unitCircle (onSphere w) φ ∧
          IsWFree realCircle SphereMaslov.unitCircle (onSphere z) φ) fun φ => ?_]
  · rw [hatCount, finsum_mem_def]
    refine finsum_congr fun φ => ?_
    rw [Set.indicator]
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact absurd ⟨(h₁.1 1).2 rfl, fun μ => (h₁.1 μ).1, h₁.2⟩ h₂
    · exact absurd ⟨fun μ => ⟨h₂.2.1 μ, fun e => e ▸ h₂.1⟩, h₂.2.2⟩ h₁
    · rfl
  · have hμ := ComplexTransport.hasClassMaslovIndex_classEquiv_iff
      (FirstPower.symmDiffeomorph (OnePoint ℂ))
      (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) realCircle SphereMaslov.unitCircle φ
    have hn := fun p => ComplexTransport.hasClassMultiplicity_classEquiv_iff
      (FirstPower.symmDiffeomorph (OnePoint ℂ)).toHomeomorph
      (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) realCircle SphereMaslov.unitCircle p φ
    exact and_congr (forall_congr' fun μ => imp_congr (hμ μ) Iff.rfl)
      (and_congr (forall₂_congr fun i n => iff_congr (hn _ n) Iff.rfl)
        (forall₂_congr fun i n => iff_congr (hn _ n) Iff.rfl))

/-- No disk from a generator to itself is counted. -/
theorem hatCount_self (x : ↥(torus realCircle ∩ torus SphereMaslov.unitCircle)) :
    hatCount w z x x = 0 := by
  obtain ⟨x, rfl⟩ := toSym.surjective x
  exact (hatCount_toSym x x).trans (diskCount_self _)

/-- When the basepoints `w_m` and `z_m` lie in the bigons `f m` and `g m`, the bigon `i` avoids all
basepoints exactly when `i` is none of the `f m` and `g m`. -/
theorem avoids_iff (hw : ∀ m, InBigon (f m) (w m)) (hz : ∀ m, InBigon (g m) (z m))
    {x y : Fin 1 → OnePoint ℂ} {i : Fin 4} (h : IsWhitneyDisk (torus.model qS realCircle)
      (torus.model qS SphereMaslov.unitCircle) x y (bigon i)) :
    ((∀ μ, HasClassMaslovIndex qS realCircle SphereMaslov.unitCircle (SphereMaslov.bigonClass i h)
          μ → μ = 1) ∧
      (∀ m n, HasClassMultiplicity qS realCircle SphereMaslov.unitCircle (onSphere w m)
        (SphereMaslov.bigonClass i h) n ↔ n = 0) ∧
      ∀ m n, HasClassMultiplicity qS realCircle SphereMaslov.unitCircle (onSphere z m)
        (SphereMaslov.bigonClass i h) n ↔ n = 0) ↔ ∀ m, f m ≠ i ∧ g m ≠ i := by
  have key : ∀ (a : Prop) [Decidable a], (∀ n : ℤ, n = (if a then 1 else 0) ↔ n = 0) ↔ ¬ a :=
    fun a _ => ⟨fun hn ha => by simpa [ha] using hn 1, fun ha n => by rw [if_neg ha]⟩
  rw [and_iff_right fun μ hμ => (SphereMaslov.hasClassMaslovIndex_bigonClass_iff h μ).1 hμ,
    forall_and]
  refine and_congr (forall_congr' fun m => ?_) (forall_congr' fun m => ?_)
  · simp only [SphereMaslov.hasClassMultiplicity_bigonClass_iff h (hw m).1 (hw m).2.1 (hw m).2.2,
      key, ne_eq]
  · simp only [SphereMaslov.hasClassMultiplicity_bigonClass_iff h (hz m).1 (hz m).2.1 (hz m).2.2,
      key, ne_eq]

/-- The disks from `-1` to `1` are the bigons `0` and `3`. -/
theorem hatCount_left_right (hw : ∀ m, InBigon (f m) (w m)) (hz : ∀ m, InBigon (g m) (z m)) :
    hatCount w z left right =
      (if ∀ m, f m ≠ 0 ∧ g m ≠ 0 then 1 else 0) + if ∀ m, f m ≠ 3 ∧ g m ≠ 3 then 1 else 0 := by
  classical
  have h0 : IsWhitneyDisk (torus.model qS realCircle) (torus.model qS SphereMaslov.unitCircle)
      (pt (-1)) (pt 1) (bigon 0) := by simpa [corner] using isWhitneyDisk_bigon 0
  have h3 : IsWhitneyDisk (torus.model qS realCircle) (torus.model qS SphereMaslov.unitCircle)
      (pt (-1)) (pt 1) (bigon 3) := by simpa [corner] using isWhitneyDisk_bigon 3
  refine (hatCount_toSym _ _).trans ((diskCount_eq_add (i := 0) (j := 3) (by decide) h0 h3
    (fun i hi => eq_or_eq_of_pt_corner hi.symm) _).trans ?_)
  simp only [avoids_iff hw hz]

/-- The disks from `1` to `-1` are the bigons `1` and `2`. -/
theorem hatCount_right_left (hw : ∀ m, InBigon (f m) (w m)) (hz : ∀ m, InBigon (g m) (z m)) :
    hatCount w z right left =
      (if ∀ m, f m ≠ 1 ∧ g m ≠ 1 then 1 else 0) + if ∀ m, f m ≠ 2 ∧ g m ≠ 2 then 1 else 0 := by
  classical
  have h1 : IsWhitneyDisk (torus.model qS realCircle) (torus.model qS SphereMaslov.unitCircle)
      (pt 1) (pt (-1)) (bigon 1) := by simpa [corner] using isWhitneyDisk_bigon 1
  have h2 : IsWhitneyDisk (torus.model qS realCircle) (torus.model qS SphereMaslov.unitCircle)
      (pt 1) (pt (-1)) (bigon 2) := by simpa [corner] using isWhitneyDisk_bigon 2
  refine (hatCount_toSym _ _).trans ((diskCount_eq_add (i := 1) (j := 2) (by decide) h1 h2
    (fun i hi => eq_or_eq_of_pt_corner_one hi.symm) _).trans ?_)
  simp only [avoids_iff hw hz]

end ComparisonTheorems.LinkGrading.TwoCircles
